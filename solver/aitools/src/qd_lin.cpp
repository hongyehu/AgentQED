// qd_lin — exact GF(2) facts about one CSS sector problem file:
// ranks, k, even-weight flags, and (optionally) verification of supports.
//   qd_lin INPUT [--verify FILE]     FILE: one support per line, "cnt i1 i2 ..."
#include "qd_common.hpp"

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: qd_lin INPUT [--verify FILE]\n"); return 2; }
  Sparse p;
  if (!read_problem(argv[1], p)) return 2;
  int n = p.n, w = (n + 63) / 64;
  BitMat h = dense(p.checks, n), s = dense(p.stabs, n);
  Echelon eh(n), es(n);
  int rh = rank_of(h, &eh), rs = rank_of(s, &es);
  std::vector<uint64_t> ones(w, 0);
  for (int j = 0; j < n; j++) ones[j >> 6] |= 1ULL << (j & 63);
  bool commute = true;
  for (int i = 0; i < h.rows && commute; i++)
    for (int j = 0; j < s.rows; j++) {
      uint64_t acc = 0;
      for (int x = 0; x < w; x++) acc ^= h.row(i)[x] & s.row(j)[x];
      if (__builtin_popcountll(acc) & 1) { commute = false; break; }
    }
  printf("{\"n\": %d, \"rank_checks\": %d, \"rank_stabilizers\": %d, \"k\": %d, \"commute\": %s, "
         "\"checks_even_only\": %s, \"stabilizers_even_only\": %s",
         n, rh, rs, n - rh - rs, commute ? "true" : "false", eh.contains(ones.data()) ? "true" : "false",
         es.contains(ones.data()) ? "true" : "false");
  for (int i = 2; i + 1 < argc; i++)
    if (!strcmp(argv[i], "--verify")) {
      FILE *f = fopen(argv[i + 1], "r");
      if (!f) { perror(argv[i + 1]); return 2; }
      printf(", \"verify\": [");
      int len, first = 1;
      while (fscanf(f, "%d", &len) == 1) {
        std::vector<uint64_t> v(w, 0);
        bool valid = len > 0;
        for (int j = 0; j < len; j++) {
          int q;
          if (fscanf(f, "%d", &q) != 1 || q < 0 || q >= n) { valid = false; break; }
          v[q >> 6] ^= 1ULL << (q & 63);
        }
        int weight = 0;
        for (int x = 0; x < w; x++) weight += __builtin_popcountll(v[x]);
        bool zero_syndrome = valid;
        for (int r = 0; r < h.rows && zero_syndrome; r++) {
          uint64_t acc = 0;
          for (int x = 0; x < w; x++) acc ^= h.row(r)[x] & v[x];
          if (__builtin_popcountll(acc) & 1) zero_syndrome = false;
        }
        bool trivial = es.contains(v.data());
        printf("%s{\"weight\": %d, \"zero_syndrome\": %s, \"in_stabilizer_span\": %s, \"nontrivial_logical\": %s}",
               first ? "" : ", ", weight, zero_syndrome ? "true" : "false", trivial ? "true" : "false",
               (valid && weight > 0 && zero_syndrome && !trivial) ? "true" : "false");
        first = 0;
      }
      fclose(f);
      printf("]");
    }
  printf("}\n");
  return 0;
}
