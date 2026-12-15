// search_skeleton.cpp — scaffolding for your own exhaustive search.  It contains NO search.
//
// What it gives you:
//   * loading a sector file written by `kit export code.json --sector S -o S.txt`
//       (n mc ms / mc check rows / ms stabilizer rows; each row: count then qubit indices);
//   * is_nontrivial(support): zero syndrome on every check AND outside the stabilizer row space;
//   * a thread pool over "roots" with a shared stop flag and a place to record a witness;
//   * the one-line JSON result that certify.sh must print last.
// What you must write: search_root().  Design it around the structure of YOUR code.
//
//   g++ -O3 -march=native -std=c++17 -pthread -o search search_skeleton.cpp
//   ./search S.txt CUTOFF [THREADS]
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>

struct Problem {
  int n = 0, words = 0;
  std::vector<std::vector<int>> checks, stabs;   // sparse rows
  std::vector<std::vector<int>> checks_of;       // qubit -> checks containing it
  std::vector<uint64_t> basis;                   // echelon basis of the stabilizer row space
  std::vector<int> owner;                        // lowest set bit -> basis row, or -1
};

static bool load(const char *path, Problem &p) {
  FILE *f = fopen(path, "r");
  if (!f) return false;
  int mc, ms;
  if (fscanf(f, "%d %d %d", &p.n, &mc, &ms) != 3) return false;
  auto read = [&](std::vector<std::vector<int>> &rows, int count) {
    rows.assign(count, {});
    for (auto &row : rows) {
      int len;
      if (fscanf(f, "%d", &len) != 1) return false;
      row.resize(len);
      for (int &q : row)
        if (fscanf(f, "%d", &q) != 1) return false;
    }
    return true;
  };
  bool ok = read(p.checks, mc) && read(p.stabs, ms);
  fclose(f);
  if (!ok) return false;
  p.checks_of.assign(p.n, {});
  for (int c = 0; c < mc; c++)
    for (int q : p.checks[c]) p.checks_of[q].push_back(c);
  p.words = (p.n + 63) / 64;
  p.owner.assign(p.n, -1);
  std::vector<uint64_t> v(p.words);
  for (auto &row : p.stabs) {  // Gaussian elimination keyed by lowest set bit
    std::fill(v.begin(), v.end(), 0);
    for (int q : row) v[q >> 6] ^= 1ULL << (q & 63);
    for (int w = 0; w < p.words;) {
      if (!v[w]) { w++; continue; }
      int lead = w * 64 + __builtin_ctzll(v[w]);
      if (p.owner[lead] < 0) {
        p.owner[lead] = (int)(p.basis.size() / p.words);
        p.basis.insert(p.basis.end(), v.begin(), v.end());
        break;
      }
      const uint64_t *b = p.basis.data() + (size_t)p.owner[lead] * p.words;
      for (int x = w; x < p.words; x++) v[x] ^= b[x];
    }
  }
  return true;
}

// True iff `support` commutes with every check and is NOT a product of stabilizers.
static bool is_nontrivial(const Problem &p, const std::vector<int> &support) {
  std::vector<uint64_t> v(p.words, 0);
  for (int q : support) v[q >> 6] ^= 1ULL << (q & 63);
  for (auto &row : p.checks) {
    int parity = 0;
    for (int q : row) parity ^= (int)(v[q >> 6] >> (q & 63) & 1);
    if (parity) return false;  // detectable
  }
  for (int w = 0; w < p.words;) {
    if (!v[w]) { w++; continue; }
    int lead = w * 64 + __builtin_ctzll(v[w]);
    if (p.owner[lead] < 0) return true;  // not in the stabilizer span
    const uint64_t *b = p.basis.data() + (size_t)p.owner[lead] * p.words;
    for (int x = w; x < p.words; x++) v[x] ^= b[x];
  }
  return false;  // reduced to zero: a stabilizer
}

struct Shared {
  std::atomic<bool> found{false};
  std::mutex mu;
  std::vector<int> witness;
  void report(const std::vector<int> &support) {
    std::lock_guard<std::mutex> lock(mu);
    if (!found.exchange(true)) witness = support;
  }
};

// Independent qubit-by-qubit search. All qubits are roots; no grid or symmetry is used.
struct Generic {
    const Problem& p;
    Shared& shared;
    int max_degree = 0;
    std::vector<unsigned char> forbidden, odd;
    std::vector<int> selected;
    int unsatisfied = 0;
    unsigned long long nodes = 0;

    Generic(const Problem& problem, Shared& result)
        : p(problem), shared(result), forbidden(p.n), odd(p.checks.size()) {
        for (const auto& incident : p.checks_of)
            max_degree = std::max(max_degree, (int)incident.size());
    }

    void toggle(int q) {
        for (int c : p.checks_of[q]) {
            odd[c] ^= 1;
            unsatisfied += odd[c] ? 1 : -1;
        }
    }

    void visit(int root, int remaining) {
        ++nodes;
        if (shared.found.load(std::memory_order_relaxed)) return;
        if (!unsatisfied) {
            if (is_nontrivial(p, selected)) shared.report(selected);
            return; // A proper nonempty closed subset cannot occur in a minimum logical.
        }
        if (unsatisfied > max_degree * remaining) return;
        int pivot = -1;
        for (int q : selected) {
            for (int c : p.checks_of[q]) if (odd[c]) {pivot = c; break;}
            if (pivot >= 0) break;
        }
        std::vector<int> tried;
        for (int q : p.checks[pivot]) {
            if (q <= root || forbidden[q]) continue;
            forbidden[q] = 1;
            tried.push_back(q);
            selected.push_back(q);
            toggle(q);
            visit(root, remaining - 1);
            toggle(q);
            selected.pop_back();
        }
        // An odd check needs at least one more qubit; branch on its first included option.
        for (int q : tried) forbidden[q] = 0;
    }

    void root(int q, int cutoff) {
        if (cutoff < 1) return;
        selected.push_back(q);
        toggle(q);
        visit(q, cutoff - 1);
        toggle(q);
        selected.pop_back();
    }
};

#include <omp.h>
int main(int argc, char** argv) {
    if (argc != 3) return 1;
    Problem p;
    if (!load(argv[1], p)) return 2;
    const int cutoff = std::atoi(argv[2]);
    Shared shared;
    unsigned long long nodes = 0;
    #pragma omp parallel reduction(+:nodes)
    {
        Generic search(p, shared);
        #pragma omp for schedule(dynamic,8)
        for (int q = 0; q < p.n; ++q)
            if (!shared.found.load(std::memory_order_relaxed)) search.root(q, cutoff);
        nodes += search.nodes;
    }
    std::fprintf(stderr, "generic nodes %llu\n", nodes);
    if (shared.found) {
        std::sort(shared.witness.begin(), shared.witness.end());
        std::printf("{\"status\": \"WITNESS\", \"weight\": %zu, \"support\": [", shared.witness.size());
        for (size_t i = 0; i < shared.witness.size(); ++i)
            std::printf("%s%d", i ? ", " : "", shared.witness[i]);
        std::printf("]}\n");
    } else {
        std::printf("{\"status\": \"EXCLUDED\"}\n");
    }
}
