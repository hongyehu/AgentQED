"""Construct independent cyclic selector spaces as summands of GF(2)[x]/(x^91+1)."""
import sys,itertools
M=91
def divmod2(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        e=a.bit_length()-b.bit_length();q^=1<<e;a^=b<<e
    return q,a
def poly(exps):return sum(1<<i for i in exps)
factors=[[1,0],[3,1,0],[3,2,0],[12,8,6,5,4,3,0],[12,9,8,7,6,4,0],[12,10,9,1,0],[12,11,3,2,0],[12,11,9,6,5,4,3,1,0],[12,11,9,8,7,6,3,1,0],[12,11,10,9,8,7,6,5,4,3,2,1,0]]
def write(path,which):
    with open(path,'w') as f:
        print(len(which),file=f)
        for i in which:
            h=poly(factors[i]);v,rem=divmod2((1<<M)+1,h);assert not rem
            print(factors[i][0], v%(1<<64), v>>64,file=f)
if __name__=='__main__':write(sys.argv[1],list(map(int,sys.argv[2:])))
