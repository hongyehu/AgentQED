"""Construct syzygies by unwrapping the two check polynomials at different cyclic origins."""
import json
import math
import sys
from itertools import product

def divrem(p, q):
    d = 0
    while p and p.bit_length() >= q.bit_length():
        shift = p.bit_length() - q.bit_length()
        d ^= 1 << shift
        p ^= q << shift
    return d, p

def gcd(p, q):
    while q:
        p, q = q, divrem(p, q)[1]
    return p

def positions(p):
    while p:
        bit = p & -p
        yield bit.bit_length() - 1
        p ^= bit

def construct(code, sector):
    n = code['n'] // 2
    checks, stabs = (code['hx'], code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    assert all(sorted((q//n*n+(q+i)%n for q in checks[0])) == sorted(row)
               for i,row in enumerate(checks))
    basis = {}
    def reduce_word(w):
        while w and w.bit_length() in basis:
            w ^= basis[w.bit_length()]
        return w
    for row in stabs:
        w = reduce_word(sum(1<<q for q in row))
        if w: basis[w.bit_length()] = w
    offsets = [[(-q)%n for q in checks[0] if q//n==block] for block in range(2)]
    best = n*2+1
    answer = None
    for k in range(1,n):
        if math.gcd(k,n) != 1: continue
        inv = pow(k,-1,n)
        exps = [[k*t%n for t in half] for half in offsets]
        for a,b in product(*exps):
            A,B = [sum(1<<((t-offset)%n) for t in E) for E,offset in zip(exps,[a,b])]
            D = gcd(A,B)
            if D==1: continue
            u,v = divrem(B,D)[0],divrem(A,D)[0]
            weight = u.bit_count()+v.bit_count()
            if weight>=best: continue
            # A and B were shifted independently. Undo the two monomial units in the cycle equation.
            S = sorted([((t-a)*inv)%n for t in positions(u)] +
                       [n+((t-b)*inv)%n for t in positions(v)])
            if reduce_word(sum(1<<q for q in S)):
                best, answer = weight,S
    return answer

if __name__=='__main__':
    with open(sys.argv[1]) as stream:
        support = construct(json.load(stream),sys.argv[2])
    print(json.dumps(support))
