// Shared pieces of the qd native tools: problem file parsing and dense GF(2)
// linear algebra (ranks, kernels, logical-test rows).
//
// Problem file (text), one CSS sector:
//   n mc ms g
//   mc rows  "cnt i1 i2 ..."   checks H        (an operator z must satisfy H z = 0)
//   ms rows  "cnt i1 i2 ..."   stabilizers S   (z is trivial iff z in rowspace(S))
//   g  rows  n integers        qubit permutations preserving both row spaces
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unistd.h>
#include <vector>

struct Sparse {
  int n = 0;
  std::vector<std::vector<int>> checks, stabs, perms;
};

static bool read_rows(FILE *f, int count, std::vector<std::vector<int>> &rows, int n) {
  rows.assign(count, {});
  for (int i = 0; i < count; i++) {
    int len;
    if (fscanf(f, "%d", &len) != 1 || len < 0) return false;
    rows[i].resize(len);
    for (int j = 0; j < len; j++)
      if (fscanf(f, "%d", &rows[i][j]) != 1 || rows[i][j] < 0 || rows[i][j] >= n) return false;
  }
  return true;
}

static bool read_problem(const char *path, Sparse &out) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); return false; }
  int mc, ms, g;
  bool ok = fscanf(f, "%d %d %d %d", &out.n, &mc, &ms, &g) == 4 && out.n > 0 && mc >= 0 && ms >= 0 && g >= 0 &&
            read_rows(f, mc, out.checks, out.n) && read_rows(f, ms, out.stabs, out.n);
  if (ok) {
    out.perms.assign(g, std::vector<int>(out.n));
    for (auto &perm : out.perms)
      for (int &image : perm)
        if (fscanf(f, "%d", &image) != 1 || image < 0 || image >= out.n) ok = false;
  }
  fclose(f);
  if (!ok) fprintf(stderr, "malformed problem file %s\n", path);
  return ok;
}

struct BitMat {
  int rows = 0, n = 0, w = 0;
  std::vector<uint64_t> a;
  BitMat() {}
  BitMat(int r, int cols) : rows(r), n(cols), w((cols + 63) / 64), a((size_t)r * ((cols + 63) / 64), 0) {}
  inline uint64_t *row(int i) { return a.data() + (size_t)i * w; }
  inline const uint64_t *row(int i) const { return a.data() + (size_t)i * w; }
  inline bool get(int i, int j) const { return row(i)[j >> 6] >> (j & 63) & 1; }
};

static BitMat dense(const std::vector<std::vector<int>> &rows, int n) {
  BitMat m((int)rows.size(), n);
  for (size_t i = 0; i < rows.size(); i++)
    for (int q : rows[i]) m.row((int)i)[q >> 6] ^= 1ULL << (q & 63);
  return m;
}

// Echelon basis keyed by the lowest set bit of each stored vector.
struct Echelon {
  int n, w, count = 0;
  std::vector<int> owner;
  std::vector<uint64_t> store;
  explicit Echelon(int cols) : n(cols), w((cols + 63) / 64), owner(cols, -1) {}
  // Reduce v in place; returns its lowest set bit, or -1 when it reduces to zero.
  int reduce(uint64_t *v) const {
    int word = 0;
    for (;;) {
      while (word < w && v[word] == 0) word++;
      if (word == w) return -1;
      int lead = word * 64 + __builtin_ctzll(v[word]);
      int o = owner[lead];
      if (o < 0) return lead;
      const uint64_t *p = store.data() + (size_t)o * w;
      for (int i = word; i < w; i++) v[i] ^= p[i];
    }
  }
  bool add(const uint64_t *v) {
    std::vector<uint64_t> tmp(v, v + w);
    int lead = reduce(tmp.data());
    if (lead < 0) return false;
    owner[lead] = count++;
    store.insert(store.end(), tmp.begin(), tmp.end());
    return true;
  }
  bool contains(const uint64_t *v) const {
    std::vector<uint64_t> tmp(v, v + w);
    return reduce(tmp.data()) < 0;
  }
};

static int rank_of(const BitMat &m, Echelon *keep = nullptr) {
  Echelon local(m.n);
  Echelon &e = keep ? *keep : local;
  for (int i = 0; i < m.rows; i++) e.add(m.row(i));
  return e.count;
}

// Gauss-Jordan; returns the pivot columns (rows 0..rank-1 are the reduced rows).
static std::vector<int> rref(BitMat &m) {
  std::vector<int> pivots;
  int rank = 0;
  for (int col = 0; col < m.n && rank < m.rows; col++) {
    int word = col >> 6;
    uint64_t bit = 1ULL << (col & 63);
    int p = -1;
    for (int i = rank; i < m.rows; i++)
      if (m.row(i)[word] & bit) { p = i; break; }
    if (p < 0) continue;
    if (p != rank) std::swap_ranges(m.row(p), m.row(p) + m.w, m.row(rank));
    const uint64_t *src = m.row(rank);
    for (int i = 0; i < m.rows; i++)
      if (i != rank && (m.row(i)[word] & bit)) {
        uint64_t *dst = m.row(i);
        for (int x = word; x < m.w; x++) dst[x] ^= src[x];
      }
    pivots.push_back(col);
    rank++;
  }
  return pivots;
}

// Basis of the kernel of m (m is destroyed).
static BitMat kernel_of(BitMat &m) {
  std::vector<int> pivots = rref(m);
  std::vector<char> is_pivot(m.n, 0);
  for (int c : pivots) is_pivot[c] = 1;
  BitMat k(m.n - (int)pivots.size(), m.n);
  int r = 0;
  for (int col = 0; col < m.n; col++) {
    if (is_pivot[col]) continue;
    uint64_t *row = k.row(r++);
    row[col >> 6] ^= 1ULL << (col & 63);
    for (size_t i = 0; i < pivots.size(); i++)
      if (m.get((int)i, col)) row[pivots[i] >> 6] ^= 1ULL << (pivots[i] & 63);
  }
  return k;
}

// Rows L (in ker S, independent modulo rowspace H) such that, for z in ker H,
//   z is a nontrivial logical operator  <=>  L z != 0.
// Results are cached next to the problem file because the elimination is the
// expensive part for large codes.
static BitMat logical_tests(const Sparse &p, const std::string &cache_path) {
  int n = p.n, w = (n + 63) / 64;
  if (!cache_path.empty()) {
    if (FILE *f = fopen(cache_path.c_str(), "rb")) {
      int header[2];
      if (fread(header, sizeof(int), 2, f) == 2 && header[0] == n && header[1] >= 0) {
        BitMat t(header[1], n);
        if (fread(t.a.data(), 8, t.a.size(), f) == t.a.size()) { fclose(f); return t; }
      }
      fclose(f);
    }
  }
  BitMat s = dense(p.stabs, n);
  BitMat ker = kernel_of(s);
  Echelon e(n);
  BitMat h = dense(p.checks, n);
  rank_of(h, &e);
  std::vector<uint64_t> out;
  int k = 0;
  for (int i = 0; i < ker.rows; i++)
    if (e.add(ker.row(i))) {
      out.insert(out.end(), ker.row(i), ker.row(i) + w);
      k++;
    }
  BitMat t(k, n);
  t.a = out;
  if (!cache_path.empty()) {
    std::string tmp = cache_path + ".tmp" + std::to_string((long)getpid());
    if (FILE *f = fopen(tmp.c_str(), "wb")) {
      int header[2] = {n, k};
      bool ok = fwrite(header, sizeof(int), 2, f) == 2 && fwrite(t.a.data(), 8, t.a.size(), f) == t.a.size();
      fclose(f);
      if (ok) rename(tmp.c_str(), cache_path.c_str());
      else remove(tmp.c_str());
    }
  }
  return t;
}
