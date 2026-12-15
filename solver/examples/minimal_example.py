#!/usr/bin/env python3
"""Minimal example: give the solver two check matrices, choose an agent, get the distance.

    cd solver
    python3 examples/minimal_example.py --agent claude      # or --agent codex; --agent selftest needs n <= 30

The run reads the memory (../memory: what the paper's 30 runs learned), and when it finishes the agent's
note and programs are filed there as a new entry, so the next run starts from them.
"""
import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))  # the solver folder

from agentdist import solve_code  # noqa: E402


def bb72():
    """H_X and H_Z of the [[72,12,6]] bivariate bicycle code as dense 0/1 lists (any 0/1 matrix type works)."""
    l = m = 6

    def mono(a, b):
        mat = [[0] * 36 for _ in range(36)]
        for i in range(l):
            for j in range(m):
                mat[i * m + j][((i + a) % l) * m + (j + b) % m] = 1
        return mat

    def add(*mats):
        return [[sum(vals) % 2 for vals in zip(*rows)] for rows in zip(*mats)]

    A = add(mono(3, 0), mono(0, 1), mono(0, 2))
    B = add(mono(0, 3), mono(1, 0), mono(2, 0))
    T = lambda mat: [list(col) for col in zip(*mat)]  # noqa: E731
    hx = [ra + rb for ra, rb in zip(A, B)]
    hz = [rb + ra for rb, ra in zip(T(B), T(A))]
    return hx, hz


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--agent", default="codex", choices=["codex", "claude"])
    parser.add_argument("--budget", type=float, default=20, help="minutes")
    parser.add_argument("--threads", type=int, default=8)
    args = parser.parse_args()
    hx, hz = bb72()
    summary = solve_code(hx, hz, name="bb72", agent=args.agent, budget_min=args.budget, threads=args.threads)
    answer = summary["answer"]
    if answer["exact"]:
        print(f"\nd = {answer['d']}  (lower bound: {summary['trust']})")
    else:
        print(f"\n{answer['d_lower']} <= d <= {answer['d_upper']}")
    print(f"report: {summary['report']}\nmemory entry: {summary['memory']['filed_as']}")


if __name__ == "__main__":
    main()
