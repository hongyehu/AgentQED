"""Translation orbits of codimension-two flats on primary-check positions in GF(2)^11."""
import sys,collections,itertools,json
def planes(m=89):
    red=(1<<11)|(1<<7)|(1<<6)|3
    v=[1]
    for i in range(m):
        x=v[-1]<<1;v.append(x^red if x>>11 else x)
    assert v[-1]==1 and len(set(v[:-1]))==m;v=v[:-1]
    allbits=(1<<m)-1
    chars=[sum(((a&x).bit_count()%2)<<j for j,x in enumerate(v)) for a in range(2048)]
    assert len(set(chars))==2048
    index={z:i for i,z in enumerate(chars)}
    move=lambda z:((z<<1)&allbits)|(z>>(m-1))
    nxt=[index[move(z)] for z in chars]
    seen=set()
    for a in range(1,2048):
        for b in range(a+1,2048):
            if a^b<b:continue
            key=(a<<11)+b
            if key in seen:continue
            x,y=a,b
            for j in range(m):
                k,l,_=sorted((x,y,x^y));seen.add((k<<11)+l);x=nxt[x];y=nxt[y]
            assert x==a and y==b
            yield [int(((chars[a]>>j)&1)+2*((chars[b]>>j)&1)) for j in range(m)]
def export(path):
    hist=collections.Counter();n=0
    with open(path,'w') as f:
        for classes in planes():
            n+=1;hist.update(classes.count(h) for h in range(4));print(''.join(str(i) for i in classes),file=f)
    print(n,sorted(hist.items()))
if __name__=='__main__':export(sys.argv[1])
