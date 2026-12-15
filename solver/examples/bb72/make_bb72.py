#!/usr/bin/env python3
"""Write the check matrices of the [[72,12,6]] bivariate bicycle code (Bravyi et al., Nature 627, 778 (2024))
as dense 0/1 text files hx.txt and hz.txt — the kind of input a user of the solver starts from.

    l = m = 6,  x = S_l ⊗ I_m,  y = I_l ⊗ S_m,  A = x^3 + y + y^2,  B = y^3 + x + x^2,
    H_X = [A | B],  H_Z = [B^T | A^T]   (36 x 72 each; qubits 0..35 left block, 36..71 right block)
"""
from pathlib import Path

L, M = 6, 6


def monomial(a, b):
    """Permutation matrix of x^a y^b on Z_L x Z_M, as a dict row -> column."""
    return {i * M + j: ((i + a) % L) * M + (j + b) % M for i in range(L) for j in range(M)}


def matrix(terms):
    size = L * M
    out = [[0] * size for _ in range(size)]
    for a, b in terms:
        for row, col in monomial(a, b).items():
            out[row][col] ^= 1
    return out


def transpose(mat):
    return [list(col) for col in zip(*mat)]


A = matrix([(3, 0), (0, 1), (0, 2)])
B = matrix([(0, 3), (1, 0), (2, 0)])
hx = [ra + rb for ra, rb in zip(A, B)]
hz = [rb + ra for rb, ra in zip(transpose(B), transpose(A))]
here = Path(__file__).resolve().parent
for name, mat in (("hx.txt", hx), ("hz.txt", hz)):
    (here / name).write_text("".join(" ".join(map(str, row)) + "\n" for row in mat))
print("wrote hx.txt and hz.txt (36 x 72 each)")
