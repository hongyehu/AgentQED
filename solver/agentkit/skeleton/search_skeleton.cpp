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

// ---------------------------------------------------------------------------------------
// YOUR SEARCH.  Enumerate every candidate support of weight <= cutoff that belongs to this
// root, call is_nontrivial() on each undetectable one, and shared.report() a nontrivial one.
// Return early when shared.found is set.  The search must be COMPLETE for its root:
// an "EXCLUDED" verdict is only as good as your argument that nothing was skipped.
// ---------------------------------------------------------------------------------------
static void search_root(const Problem &p, int root, int cutoff, Shared &shared) {
  (void)p; (void)root; (void)cutoff; (void)shared;
  fprintf(stderr, "search_root() is not implemented\n");
  abort();
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s SECTOR.txt CUTOFF [THREADS]\n", argv[0]); return 2; }
  Problem p;
  if (!load(argv[1], p)) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
  int cutoff = atoi(argv[2]);
  int threads = argc > 3 ? atoi(argv[3]) : (int)std::thread::hardware_concurrency();
  std::vector<int> roots;  // e.g. one representative per symmetry orbit of whatever you root at
  for (int q = 0; q < p.n; q++) roots.push_back(q);
  Shared shared;
  std::atomic<size_t> next{0};
  std::vector<std::thread> pool;
  for (int t = 0; t < std::max(1, threads); t++)
    pool.emplace_back([&]() {
      for (size_t i; (i = next.fetch_add(1)) < roots.size() && !shared.found.load();)
        search_root(p, roots[i], cutoff, shared);
    });
  for (auto &t : pool) t.join();
  if (shared.found) {
    std::sort(shared.witness.begin(), shared.witness.end());
    printf("{\"status\": \"WITNESS\", \"weight\": %zu, \"support\": [", shared.witness.size());
    for (size_t i = 0; i < shared.witness.size(); i++) printf("%s%d", i ? ", " : "", shared.witness[i]);
    printf("]}\n");
  } else {
    printf("{\"status\": \"EXCLUDED\", \"cutoff\": %d}\n", cutoff);
  }
  return 0;
}
