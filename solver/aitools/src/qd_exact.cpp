// qd_exact — exhaustive bounded-weight search for nontrivial logical operators
// of one CSS sector, written as a small constraint solver.
//
// Problem: given sparse parity checks H, find z with H z = 0, L z != 0 and
// wt(z) <= W, or prove that none exists (then d > W for this sector).
//
// Method (a DPLL-style solver for parity constraints with a weight budget):
//   * every qubit is FREE, IN or OUT; every check tracks its parity over IN
//     qubits and its number of FREE qubits;
//   * unit propagation to a fixpoint: an odd check with one FREE qubit forces it
//     IN, an even check with one FREE qubit forces it OUT, an odd check with no
//     FREE qubit is a conflict;
//   * binary branching (q IN | q OUT) on a qubit of the odd check with the
//     fewest FREE qubits;
//   * a set-packing lower bound on the number of additional qubits;
//   * root symmetry reduction: one start per orbit of the supplied (verified)
//     qubit permutations, earlier orbits forced OUT;
//   * the tree is cut at a shallow depth into tasks that a thread pool drains.
//
// Completeness: let U be a minimum-weight nontrivial operator with wt(U) <= W,
// moved by a symmetry so that its smallest-representative orbit is hit at the
// representative.  The node (IN subset of U, OUT disjoint from U) is preserved
// by propagation and by exactly one branch; no bound can reject it; and a
// zero-syndrome IN set that is a proper subset of U would contradict
// minimality.  Hence the search reaches U (or stops earlier on another witness).
//
// Input: the sector problem file described in qd_common.hpp.
// Output: one JSON object on stdout.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

#include "qd_common.hpp"

using Clock = std::chrono::steady_clock;

struct Problem {
  int n = 0, m = 0, k = 0, kwords = 0, max_row = 0, max_col = 0;
  std::vector<int> chk_off, chk_idx;  // check -> qubits (CSR)
  std::vector<int> q_off, q_idx;      // qubit -> checks (CSR)
  std::vector<uint64_t> label;        // n * kwords, logical-test membership per qubit
  std::vector<int> orbit_rep;         // smallest qubit index in the symmetry orbit
  std::vector<int> roots;             // sorted orbit representatives
};

struct Decision {
  int q;
  uint8_t value;  // 1 = IN, 2 = OUT
};

struct Task {
  int root;
  std::vector<Decision> path;
};

struct Shared {
  std::atomic<int> cutoff{0};
  std::atomic<bool> stop{false};
  std::atomic<bool> timed_out{false};
  bool optimize = false;
  Clock::time_point deadline;
  std::mutex mu;
  std::vector<int> witness;
  int witness_weight = -1;
  std::atomic<uint64_t> nodes{0};
  std::atomic<uint64_t> codewords{0};
};

struct Searcher {
  const Problem &P;
  Shared &S;
  std::vector<uint8_t> st, par;
  std::vector<int> nfree, upos, ulist, trail, queue, mark;
  std::vector<std::vector<int>> bucket;
  std::vector<Decision> decisions;
  std::vector<Task> *sink = nullptr;
  int split = INT_MAX, in_depth = 0, current_root = -1;
  int stamp = 0, weight = 0, W = 0;
  uint64_t nodes = 0, codewords = 0;
  bool halted = false;

  Searcher(const Problem &p, Shared &s)
      : P(p), S(s), st(p.n, 0), par(p.m, 0), nfree(p.m, 0), upos(p.m, -1), mark(p.n, 0),
        bucket(p.max_row + 1) {
    W = S.cutoff.load();
  }

  void reset() {
    std::fill(st.begin(), st.end(), 0);
    std::fill(par.begin(), par.end(), 0);
    std::fill(upos.begin(), upos.end(), -1);
    for (int c = 0; c < P.m; c++) nfree[c] = P.chk_off[c + 1] - P.chk_off[c];
    ulist.clear();
    trail.clear();
    queue.clear();
    decisions.clear();
    weight = 0;
    in_depth = 0;
  }

  inline void set_unsat(int c, bool on) {
    if (on) {
      upos[c] = (int)ulist.size();
      ulist.push_back(c);
    } else {
      int p = upos[c], last = ulist.back();
      ulist[p] = last;
      upos[last] = p;
      ulist.pop_back();
      upos[c] = -1;
    }
  }

  inline void assign_in(int q) {
    st[q] = 1;
    ++weight;
    trail.push_back(q);
    for (int e = P.q_off[q]; e < P.q_off[q + 1]; e++) {
      int c = P.q_idx[e];
      par[c] ^= 1;
      --nfree[c];
      set_unsat(c, par[c]);
      queue.push_back(c);
    }
  }

  inline void assign_out(int q) {
    st[q] = 2;
    trail.push_back(q);
    for (int e = P.q_off[q]; e < P.q_off[q + 1]; e++) {
      int c = P.q_idx[e];
      --nfree[c];
      queue.push_back(c);
    }
  }

  void undo(size_t mark_size) {
    while (trail.size() > mark_size) {
      int q = trail.back();
      trail.pop_back();
      if (st[q] == 1) {
        --weight;
        for (int e = P.q_off[q]; e < P.q_off[q + 1]; e++) {
          int c = P.q_idx[e];
          par[c] ^= 1;
          ++nfree[c];
          set_unsat(c, par[c]);
        }
      } else {
        for (int e = P.q_off[q]; e < P.q_off[q + 1]; e++) ++nfree[P.q_idx[e]];
      }
      st[q] = 0;
    }
  }

  inline int free_qubit(int c) const {
    for (int e = P.chk_off[c]; e < P.chk_off[c + 1]; e++)
      if (st[P.chk_idx[e]] == 0) return P.chk_idx[e];
    return -1;
  }

  bool propagate() {
    while (!queue.empty()) {
      int c = queue.back();
      queue.pop_back();
      int f = nfree[c];
      if (par[c]) {
        if (f == 0 || (f == 1 && weight >= W)) {
          queue.clear();
          return false;
        }
        if (f == 1) assign_in(free_qubit(c));
      } else if (f == 1) {
        assign_out(free_qubit(c));
      }
    }
    return true;
  }

  // Lower bound on the number of further qubits; also picks the branching check.
  bool bound(int &branch_check) {
    int budget = W - weight;
    int u = (int)ulist.size();
    if (budget <= 0 || (long long)u > (long long)budget * P.max_col) return false;
    int lo = INT_MAX, hi = 0;
    for (int c : ulist) {
      int f = nfree[c];
      bucket[f].push_back(c);
      lo = std::min(lo, f);
      hi = std::max(hi, f);
    }
    branch_check = -1;
    int packed = 0;
    bool ok = true;
    ++stamp;
    for (int f = lo; f <= hi; f++) {
      auto &list = bucket[f];
      if (ok)
        for (int c : list) {
          if (branch_check < 0 || (f == nfree[branch_check] && c < branch_check)) branch_check = c;
          bool disjoint = true;
          for (int e = P.chk_off[c]; e < P.chk_off[c + 1]; e++) {
            int q = P.chk_idx[e];
            if (st[q] == 0 && mark[q] == stamp) {
              disjoint = false;
              break;
            }
          }
          if (!disjoint) continue;
          for (int e = P.chk_off[c]; e < P.chk_off[c + 1]; e++) {
            int q = P.chk_idx[e];
            if (st[q] == 0) mark[q] = stamp;
          }
          if (++packed > budget) {
            ok = false;
            break;
          }
        }
      list.clear();
    }
    return ok;
  }

  // Branch on the free qubit of the check that touches the most odd checks.
  int pick(int c) const {
    int best = -1, best_score = -1;
    for (int e = P.chk_off[c]; e < P.chk_off[c + 1]; e++) {
      int q = P.chk_idx[e];
      if (st[q] != 0) continue;
      int score = 0;
      for (int a = P.q_off[q]; a < P.q_off[q + 1]; a++) score += par[P.q_idx[a]];
      if (score > best_score) {
        best_score = score;
        best = q;
      }
    }
    return best;
  }

  void poll() {
    W = S.cutoff.load(std::memory_order_relaxed);
    if (S.stop.load(std::memory_order_relaxed)) halted = true;
    else if (Clock::now() > S.deadline) {
      S.timed_out = true;
      S.stop = true;
      halted = true;
    }
  }

  void leaf() {
    ++codewords;
    uint64_t any = 0;
    for (int w = 0; w < P.kwords && !any; w++) {
      uint64_t acc = 0;
      for (int q : trail)
        if (st[q] == 1) acc ^= P.label[(size_t)q * P.kwords + w];
      any |= acc;
    }
    if (!any) return;  // a stabilizer: nothing below it can be a minimum-weight logical
    std::lock_guard<std::mutex> lock(S.mu);
    if (weight > S.cutoff.load()) return;
    S.witness.clear();
    for (int q : trail)
      if (st[q] == 1) S.witness.push_back(q);
    S.witness_weight = weight;
    if (S.optimize) {
      S.cutoff = weight - 1;
      W = weight - 1;
    } else {
      S.stop = true;
      halted = true;
    }
  }

  void search() {
    size_t t0 = trail.size(), d0 = decisions.size();
    int depth0 = in_depth;
    for (;;) {
      if ((++nodes & 2047) == 0) poll();
      if (halted) break;
      if (ulist.empty()) {
        leaf();
        break;
      }
      int c;
      if (!bound(c)) break;
      if (in_depth >= split) {
        sink->push_back(Task{current_root, decisions});
        break;
      }
      int q = pick(c);
      size_t t1 = trail.size();
      decisions.push_back({q, 1});
      ++in_depth;
      assign_in(q);
      if (propagate()) search();
      undo(t1);
      --in_depth;
      decisions.pop_back();
      if (halted) break;
      decisions.push_back({q, 2});
      assign_out(q);
      if (!propagate()) break;
    }
    undo(t0);
    decisions.resize(d0);
    in_depth = depth0;
  }

  bool open_root(int root) {
    reset();
    current_root = root;
    for (int q = 0; q < P.n; q++)
      if (P.orbit_rep[q] < root) assign_out(q);
    assign_in(root);
    return propagate();
  }

  void run_root(int root) {
    poll();
    if (halted || W < 1) return;
    if (open_root(root)) search();
  }

  void run_task(const Task &task) {
    poll();
    if (halted || W < 1) return;
    if (!open_root(task.root)) return;
    for (const Decision &d : task.path) {
      if (st[d.q] != 0) return;  // cannot happen: replay is deterministic
      if (d.value == 1) {
        if (weight >= W) return;
        assign_in(d.q);
      } else {
        assign_out(d.q);
      }
      if (!propagate()) return;
    }
    search();
  }
};

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: qd_exact INPUT CUTOFF [--threads T] [--time SECONDS] [--optimize] [--split D]\n");
    return 2;
  }
  int threads = 1, split = -1;
  double seconds = 1e18;
  Shared S;
  for (int i = 3; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--threads" && i + 1 < argc) threads = std::max(1, atoi(argv[++i]));
    else if (a == "--time" && i + 1 < argc) seconds = atof(argv[++i]);
    else if (a == "--split" && i + 1 < argc) split = atoi(argv[++i]);
    else if (a == "--optimize") S.optimize = true;
    else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
  }
  int cutoff = atoi(argv[2]);
  Sparse sparse;
  if (!read_problem(argv[1], sparse)) return 2;
  auto prep_started = Clock::now();
  BitMat tests = logical_tests(sparse, std::string(argv[1]) + ".tests");
  double prep_seconds = std::chrono::duration<double>(Clock::now() - prep_started).count();
  Problem P;
  P.n = sparse.n;
  P.m = (int)sparse.checks.size();
  P.k = tests.rows;
  const std::vector<std::vector<int>> &checks = sparse.checks;
  const std::vector<std::vector<int>> &perms = sparse.perms;

  // CSR adjacency.
  std::vector<int> degree(P.n, 0);
  P.chk_off.assign(P.m + 1, 0);
  for (int c = 0; c < P.m; c++) {
    P.chk_off[c + 1] = P.chk_off[c] + (int)checks[c].size();
    P.max_row = std::max(P.max_row, (int)checks[c].size());
    for (int q : checks[c]) degree[q]++;
  }
  P.chk_idx.resize(P.chk_off[P.m]);
  P.q_off.assign(P.n + 1, 0);
  for (int q = 0; q < P.n; q++) {
    P.q_off[q + 1] = P.q_off[q] + degree[q];
    P.max_col = std::max(P.max_col, degree[q]);
  }
  P.q_idx.resize(P.q_off[P.n]);
  std::vector<int> fill(P.q_off.begin(), P.q_off.end() - 1);
  for (int c = 0; c < P.m; c++)
    for (size_t j = 0; j < checks[c].size(); j++) {
      int q = checks[c][j];
      P.chk_idx[P.chk_off[c] + j] = q;
      P.q_idx[fill[q]++] = c;
    }
  P.max_col = std::max(P.max_col, 1);
  P.kwords = std::max(1, (P.k + 63) / 64);
  P.label.assign((size_t)P.n * P.kwords, 0);
  for (int i = 0; i < P.k; i++)
    for (int q = 0; q < P.n; q++)
      if (tests.get(i, q)) P.label[(size_t)q * P.kwords + i / 64] ^= 1ULL << (i % 64);

  // Orbits of the supplied permutations (union-find, smallest index as representative).
  std::vector<int> parent(P.n);
  std::iota(parent.begin(), parent.end(), 0);
  auto find = [&](int x) {
    while (parent[x] != x) x = parent[x] = parent[parent[x]];
    return x;
  };
  for (auto &perm : perms)
    for (int q = 0; q < P.n; q++) {
      int a = find(q), b = find(perm[q]);
      if (a != b) parent[std::max(a, b)] = std::min(a, b);
    }
  P.orbit_rep.resize(P.n);
  for (int q = 0; q < P.n; q++) {
    P.orbit_rep[q] = find(q);
    if (P.orbit_rep[q] == q && degree[q] >= 0) P.roots.push_back(q);
  }

  S.cutoff = cutoff;
  auto started = Clock::now();
  S.deadline = seconds > 1e17 ? Clock::time_point::max()
                              : started + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));

  // Phase 1: cut the tree into tasks at a shallow depth.
  std::vector<Task> tasks;
  uint64_t prefix_nodes = 0;
  int depth = split >= 0 ? split : 1;
  for (;;) {
    tasks.clear();
    Searcher gen(P, S);
    gen.split = depth;
    gen.sink = &tasks;
    for (int root : P.roots) {
      gen.run_root(root);
      if (gen.halted) break;
    }
    prefix_nodes += gen.nodes;
    S.codewords += gen.codewords;
    if (split >= 0 || S.stop || tasks.empty() || (int)tasks.size() >= 64 * threads || depth >= 12) break;
    depth++;
  }

  // Phase 2: drain the tasks.
  std::atomic<size_t> next{0};
  auto worker = [&]() {
    Searcher searcher(P, S);
    for (;;) {
      size_t i = next.fetch_add(1);
      if (i >= tasks.size() || S.stop.load()) break;
      searcher.run_task(tasks[i]);
      if (searcher.halted) break;
    }
    S.nodes += searcher.nodes;
    S.codewords += searcher.codewords;
  };
  if (!S.stop && !tasks.empty()) {
    std::vector<std::thread> pool;
    int count = std::min<size_t>(threads, tasks.size());
    for (int t = 0; t < count; t++) pool.emplace_back(worker);
    for (auto &t : pool) t.join();
  }
  double elapsed = std::chrono::duration<double>(Clock::now() - started).count();

  const char *status;
  if (S.timed_out) status = S.witness_weight >= 0 ? "WITNESS_TIMEOUT" : "TIMEOUT";
  else if (S.witness_weight >= 0) status = S.optimize ? "OPTIMAL" : "WITNESS";
  else status = "EXCLUDED";
  printf("{\"status\": \"%s\", \"cutoff\": %d, \"n\": %d, \"k\": %d, \"roots\": %zu, \"tasks\": %zu, "
         "\"split_depth\": %d, \"threads\": %d, \"nodes\": %llu, \"codewords_seen\": %llu, \"seconds\": %.4f, "
         "\"prep_seconds\": %.4f",
         status, cutoff, P.n, P.k, P.roots.size(), tasks.size(), depth, threads,
         (unsigned long long)(S.nodes.load() + prefix_nodes), (unsigned long long)S.codewords.load(), elapsed,
         prep_seconds);
  if (S.witness_weight >= 0) {
    std::sort(S.witness.begin(), S.witness.end());
    printf(", \"weight\": %d, \"witness\": [", S.witness_weight);
    for (size_t i = 0; i < S.witness.size(); i++) printf("%s%d", i ? ", " : "", S.witness[i]);
    printf("]");
  }
  printf("}\n");
  return 0;
}
