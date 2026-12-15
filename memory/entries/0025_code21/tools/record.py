"""Commit a verified improvement and audit both sides of the exchange."""
import json,subprocess,sys,os
from detail import detail
def record(candidate=None,cutoff=None):
    c=json.load(open('code.json'));a=json.load(open('answer.json'))
    if candidate:
        s=json.load(open(candidate));sector='Z'
        if isinstance(s,dict):s=s['support']
        if len(s)<a['d_upper']:
            result=json.loads(subprocess.check_output(['kit','verify','code.json','--sector',sector,'--support',','.join(map(str,s))]))
            assert result['nontrivial_logical'] and result['weight']==len(s)
            a.update(d_upper=len(s),witness_sector=sector,witness_support=sorted(s),best_guess=len(s))
            print('verified upper',len(s))
    if cutoff is not None:
        assert json.load(open(f'out_{cutoff}.json'))=={'status':'EXCLUDED'}
        detail(c,json.load(open('sym.json')))
        a['d_lower']=max(a['d_lower'],2*(cutoff//2+1))
    assert a['d_lower']<=a['d_upper']
    a['method']='The four check classes partition the twelve cyclic fibres. An exhaustive search through weight '+str(a['d_lower']-2)+' bounded the pair count in each cyclic prefix and packed disjoint odd parity checks. Even weight and an independently verified sector exchange give the lower bound for both sectors. The upper witness was independently checked with kit verify.'
    json.dump(a,open('answer.tmp','w'),indent=2);os.replace('answer.tmp','answer.json');print(a['d_lower'],a['d_upper'])
if __name__=='__main__':record(sys.argv[1] or None,int(sys.argv[2]) if len(sys.argv)>2 else None)
