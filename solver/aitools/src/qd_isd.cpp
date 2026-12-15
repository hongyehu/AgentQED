// qd_isd — randomized information-set search for low-weight nontrivial logical
// operators of one CSS sector (an upper bound on the sector distance).
//
// The kernel of the checks is kept as a generator matrix in reduced form with
// respect to a random information set.  Every row is then a codeword with a
// single 1 inside the information set, so any codeword meeting the set exactly
// once appears as a row.  The set is walked by random single-column exchanges
// (one pivot step each) and every modified row is weighed.  Each row carries a
// k-bit label L·row, so "nontrivial" is a nonzero label.
//
// This is the classical information-set-decoding idea (Prange 1962, Leon 1988,
// Canteaut-Chabaud 1998; used for quantum codes by Pryadko et al.'s QDistRnd).
// It proves nothing about lower bounds.
//
// Input: same text file as qd_exact (permutations are ignored).
// Output: one JSON object on stdout.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>

#include "qd_common.hpp"

using Clock = std::chrono::steady_clock;

struct Rng {
  uint64_t s[2];
  explicit Rng(uint64_t seed) {
    auto mix = [&seed]() {
      uint64_t z = (seed += 0x9E3779B97F4A7C15ULL);
      z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
      z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
      return z ^ (z >> 31);
    };
    s[0] = mix();
    s[1] = mix();
  }
  inline uint64_t next() {
    uint64_t a = s[0], b = s[1];
    s[0] = b;
    a ^= a << 23;
    s[1] = a ^ b ^ (a >> 17) ^ (b >> 26);
    return s[1] + b;
  }
  inline uint32_t below(uint32_t bound) { return (uint32_t)(((next() >> 32) * (uint64_t)bound) >> 32); }
};

struct Shared {
  std::mutex mu;
  std::atomic<int> best{1 << 30};
  std::atomic<bool> stop{false};
  std::vector<int> witness;
  std::set<std::vector<int>> distinct;
  uint64_t hits = 0;
  int target = 0;
  std::atomic<uint64_t> steps{0};
};

struct Matrix {
  int rows = 0, n = 0, k = 0, w1 = 0, w2 = 0, width = 0;
  std::vector<uint64_t> data;
  inline uint64_t *row(int i) { return data.data() + (size_t)i * width; }
  inline const uint64_t *row(int i) const { return data.data() + (size_t)i * width; }
};

static void report(Shared &S, const Matrix &M, const uint64_t *row, int weight) {
  std::lock_guard<std::mutex> lock(S.mu);
  int best = S.best.load();
  if (weight > best) return;
  std::vector<int> support;
  for (int j = 0; j < M.n; j++)
    if (row[j >> 6] >> (j & 63) & 1) support.push_back(j);
  if (weight < best) {
    S.best = weight;
    S.witness = support;
    S.distinct.clear();
    S.hits = 0;
  }
  S.hits++;
  if (S.distinct.size() < 4096) S.distinct.insert(support);
  if (weight <= S.target) S.stop = true;
}

static inline bool labelled(const Matrix &M, const uint64_t *row) {
  for (int w = M.w1; w < M.width; w++)
    if (row[w]) return true;
  return false;
}

static void worker(const Matrix &base, Shared &S, uint64_t seed, Clock::time_point deadline) {
  Matrix M = base;
  Rng rng(seed);
  const int R = M.rows, n = M.n, W = M.width, W1 = M.w1;
  std::vector<int> order(n), pivot_of_row(R, -1), row_of_col(n, -1), hit;
  for (int j = 0; j < n; j++) order[j] = j;
  for (int j = n - 1; j > 0; j--) std::swap(order[j], order[rng.below(j + 1)]);
  // Reduce with respect to a random information set.
  std::vector<char> used(R, 0);
  int placed = 0;
  for (int idx = 0; idx < n && placed < R; idx++) {
    int col = order[idx], word = col >> 6;
    uint64_t bit = 1ULL << (col & 63);
    int p = -1;
    for (int i = 0; i < R; i++)
      if (!used[i] && (M.row(i)[word] & bit)) { p = i; break; }
    if (p < 0) continue;
    used[p] = 1;
    placed++;
    pivot_of_row[p] = col;
    row_of_col[col] = p;
    const uint64_t *src = M.row(p);
    for (int i = 0; i < R; i++)
      if (i != p && (M.row(i)[word] & bit)) {
        uint64_t *dst = M.row(i);
        for (int w = 0; w < W; w++) dst[w] ^= src[w];
      }
  }
  auto weigh = [&](const uint64_t *row) {
    int total = 0;
    for (int w = 0; w < W1; w++) total += __builtin_popcountll(row[w]);
    return total;
  };
  for (int i = 0; i < R; i++) {
    const uint64_t *row = M.row(i);
    if (!labelled(M, row)) continue;
    int weight = weigh(row);
    if (weight <= S.best.load(std::memory_order_relaxed)) report(S, M, row, weight);
  }
  uint64_t steps = 0;
  while (!S.stop.load(std::memory_order_relaxed)) {
    if ((++steps & 255) == 0) {
      if (Clock::now() > deadline) break;
      S.steps += 256;
    }
    int col = (int)rng.below(n);
    if (row_of_col[col] >= 0) continue;
    int word = col >> 6;
    uint64_t bit = 1ULL << (col & 63);
    hit.clear();
    for (int i = 0; i < R; i++)
      if (M.row(i)[word] & bit) hit.push_back(i);
    if (hit.empty()) continue;
    int p = hit[rng.below((uint32_t)hit.size())];
    const uint64_t *src = M.row(p);
    int best = S.best.load(std::memory_order_relaxed);
    for (int i : hit) {
      if (i == p) continue;
      uint64_t *dst = M.row(i);
      int weight = 0;
      for (int w = 0; w < W1; w++) {
        uint64_t x = dst[w] ^ src[w];
        dst[w] = x;
        weight += __builtin_popcountll(x);
      }
      uint64_t label = 0;
      for (int w = W1; w < W; w++) {
        dst[w] ^= src[w];
        label |= dst[w];
      }
      if (label && weight <= best) {
        report(S, M, dst, weight);
        best = S.best.load(std::memory_order_relaxed);
      }
    }
    row_of_col[pivot_of_row[p]] = -1;
    pivot_of_row[p] = col;
    row_of_col[col] = p;
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: qd_isd INPUT [--threads T] [--time SECONDS] [--target WEIGHT] [--seed S]\n");
    return 2;
  }
  int threads = 1;
  double seconds = 10;
  uint64_t seed = 12345;
  Shared S;
  for (int i = 2; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--threads" && i + 1 < argc) threads = std::max(1, atoi(argv[++i]));
    else if (a == "--time" && i + 1 < argc) seconds = atof(argv[++i]);
    else if (a == "--target" && i + 1 < argc) S.target = atoi(argv[++i]);
    else if (a == "--seed" && i + 1 < argc) seed = strtoull(argv[++i], nullptr, 10);
    else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
  }
  Sparse sparse;
  if (!read_problem(argv[1], sparse)) return 2;
  auto started = Clock::now();
  int n = sparse.n;
  BitMat tests = logical_tests(sparse, std::string(argv[1]) + ".tests");
  int k = tests.rows, w1 = (n + 63) / 64;
  BitMat h = dense(sparse.checks, n);
  BitMat ker = kernel_of(h);
  Matrix M;
  M.n = n;
  M.k = k;
  M.w1 = w1;
  M.w2 = std::max(1, (k + 63) / 64);
  M.width = M.w1 + M.w2;
  M.rows = ker.rows;
  M.data.assign((size_t)M.rows * M.width, 0);
  // Labels: bit i of the label is the parity of the row on logical test i.
  for (int j = 0; j < M.rows; j++) {
    uint64_t *row = M.row(j);
    memcpy(row, ker.row(j), (size_t)w1 * 8);
    for (int i = 0; i < k; i++) {
      uint64_t acc = 0;
      const uint64_t *t = tests.row(i);
      for (int w = 0; w < w1; w++) acc ^= row[w] & t[w];
      if (__builtin_popcountll(acc) & 1) row[w1 + (i >> 6)] ^= 1ULL << (i & 63);
    }
  }
  double setup = std::chrono::duration<double>(Clock::now() - started).count();

  auto deadline = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
  if (k > 0 && M.rows > 0) {
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; t++) pool.emplace_back(worker, std::cref(M), std::ref(S), seed * 1000003ULL + t, deadline);
    for (auto &t : pool) t.join();
  }
  double elapsed = std::chrono::duration<double>(Clock::now() - started).count();
  int best = S.best.load();
  printf("{\"n\": %d, \"k\": %d, \"kernel_dim\": %d, \"threads\": %d, \"steps\": %llu, \"setup_seconds\": %.3f, "
         "\"seconds\": %.3f",
         n, k, M.rows, threads, (unsigned long long)S.steps.load(), setup, elapsed);
  if (best < (1 << 30)) {
    printf(", \"weight\": %d, \"hits\": %llu, \"distinct_minimum_words\": %zu, \"witness\": [", best,
           (unsigned long long)S.hits, S.distinct.size());
    for (size_t i = 0; i < S.witness.size(); i++) printf("%s%d", i ? ", " : "", S.witness[i]);
    printf("]");
  } else {
    printf(", \"weight\": null");
  }
  printf("}\n");
  return 0;
}
