"""Verify the cyclic product presentation and read its shifts and stabilizer space."""
import json
from pathlib import Path

def transpose(q,m=45):
    f,t=divmod(q,m)
    if f<81:return m*(9*(f%9)+f//9)+t
    f-=81
    return m*(81+5*(f%5)+f//5)+t

def reduce(v,bs):
    while v and v.bit_length() in bs:v ^=bs[v.bit_length()]
    return v

def geometry(path,sector):
    c=json.loads(Path(path).read_text()); m=c['n']//106
    assert m==45 and c['n']==106*m and sector in ('X','Z')
    h,s=(c['hx'],c['hz']) if sector=='Z' else (c['hz'],c['hx'])
    norm=(lambda q:q) if sector=='Z' else transpose
    h={tuple(sorted(map(norm,row))) for row in h}
    s={tuple(sorted(map(norm,row))) for row in s}
    A=[]
    for r in range(5):
        ref,=[row for row in h if row[0]==0 and (row[9]//m-81)//5==r]
        A.append([q%m for q in ref[:9]])
    expected={tuple([m*(9*i+j)+(t+A[r][i])%m for i in range(9)]+
                    [m*(81+5*r+u)+(t-A[u][j])%m for u in range(5)])
              for r in range(5) for j in range(9) for t in range(m)}
    assert h==expected
    full={tuple(sorted(map(transpose,row))) for row in h}
    assert s<=full
    bs={}
    for row in s:
        b=reduce(sum(1<<q for q in row),bs)
        if b:bs[b.bit_length()]=b
    return m,A,s,full,bs,norm

def pure_support(mask,m,side,j):
    if side=='U':return [45*(9*i+j)+t for i in range(9) for t in range(45) if mask>>(i*m+t%m)&1]
    return [45*(81+5*j+i)+t for i in range(5) for t in range(45) if mask>>(i*m+t%m)&1]

def factor(A,m):
    return [[i*m+(t+a)%m for i,a in enumerate(row)] for row in A for t in range(m)]
