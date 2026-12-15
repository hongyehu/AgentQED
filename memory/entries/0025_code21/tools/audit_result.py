"""Independently check a support using binary echelon reduction and verify the sector exchange."""
import json,sys,subprocess
from detail import detail
def rem(v,basis):
    while v:
        p=v.bit_length()-1
        if p not in basis:return v
        v^=basis[p]
    return 0
def test(c,sec,s):
    h=c['hx' if sec=='Z' else 'hz'];st=c['h'+sec.lower()];n=c['n']
    assert len(set(s))==len(s) and all(isinstance(q,int) and 0<=q<n for q in s)
    x=sum(1<<q for q in s);bits=lambda r:sum(1<<q for q in r)
    assert all((x&bits(r)).bit_count()%2==0 for r in h)
    b={}
    for row in st:
        y=rem(bits(row),b)
        if y:b[y.bit_length()-1]=y
    assert rem(x,b)
def run():
    c=json.load(open('code.json'));sym=json.load(open('sym.json'));detail(c,sym)
    a=json.load(open('answer.json'));s=a['witness_support'];sec=a['witness_sector'];assert a['d_upper']==len(s)
    for side,v in [(sec,s),('X' if sec=='Z' else 'Z',[sym['exchange'][q] for q in s])]:
        test(c,side,v);out=json.loads(subprocess.check_output(['kit','verify','code.json','--sector',side,'--support',','.join(map(str,v))]))
        assert out['nontrivial_logical'] and out['weight']==len(v);print(out)
    for side in 'XZ':
        ctrl=json.load(open(f'control_{side}.json'))
        for prefix in ['positive','flatcontrol']:
            y=json.load(open(f'{prefix}_{side}.json'));test(ctrl,side,y['support']);assert y['weight']==len(y['support'])==12
if __name__=='__main__':run()
