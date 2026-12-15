"""Aggregate only verified complete flat-orbit ranges for the declared cutoff."""
import hashlib,json,subprocess,sys,tempfile,os
from pathlib import Path
from prep_cert import prepare
from flat_geometry import export
from detail import detail
from audit_result import test
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def audit(W,save=True):
    assert W in [28,30]
    c=json.load(open('code.json'));sym=json.load(open('sym.json'));detail(c,sym)
    m=89
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);prepare(c,'Z',d/'fresh.dat');export(d/'flat',d/'hyper')
        assert digest(d/'fresh.dat')==digest('Z.dat') and digest(d/'flat')==digest('flats.dat')
    kinds=['small_distinct','zero','one','two']+(['large_triples'] if W==30 else [])
    cover={k:bytearray(31372) for k in kinds}
    used=[];stats={'seconds':0,'blocks':0,'probes':0,'matches':0}
    for folder in ['proof28','proof30']:
        if not Path(folder).exists():continue
        for p in sorted(Path(folder).glob('*.json')):
            r=json.loads(p.read_text());v=r.get('verdict',{})
            if v.get('status')!='EXCLUDED':continue
            old=r.get('mode')=='flat'
            if old:
                if r['inputs']!=[digest('Z.dat'),digest('flats.dat'),digest('./flatsearch')]:raise ValueError(p)
                if r['cut']!=28 or r['extra']<W:continue
                kind='small_distinct'
            else:
                if 'style' not in r or r['floor']!=0:continue
                cv=f"cover{r['t']}_{r['maxsize']}.dat"
                if r['inputs']!=[digest('Z.dat'),digest('flats.dat'),digest(cv),digest(r['executable'])]:raise ValueError(p)
                if r['cap']<W or ('bonus' in r and r['bonus']['upper']<=W):continue
                kind={0:'small_distinct',10:'zero',11:'one',12:'two',6:'large_triples',7:'large_triples'}.get(r['style'])
                if kind not in kinds:continue
                need={'zero':W//2,'one':W//2-1,'two':W//2-2,'small_distinct':11,'large_triples':12}[kind]
                if r['t']<need:continue
            i,j=r['start'],r['end'];assert 0<=i<j<=31372
            import re
            mt=re.search(r'flat jobs (\d+) subblocks (\d+) pair probes (\d+) hash matches (\d+)',r['stats'])
            assert mt and int(mt[1])==j-i,(p,r['stats'])
            cover[kind][i:j]=bytes([1])*(j-i);used.append(str(p));stats['seconds']+=r['seconds']
            for h,key in enumerate(['blocks','probes','matches'],2):stats[key]+=int(mt[h])
    counts={k:sum(v) for k,v in cover.items()};print('orbit coverage',counts,stats)
    if min(counts.values())!=31372:return False
    if save:
        a=json.load(open('answer.json'));test(c,a['witness_sector'],a['witness_support'])
        assert a['d_upper']>=W+2
        a['d_lower']=max(a['d_lower'],W+2);a['certified']=False
        a['method']='Pairing qubits in a covering class embeds their row positions in an 11-dimensional binary space. An exhaustive affine-subspace cover excluded every logical through weight '+str(W)+', using Gaussian elimination inside each erased block and exact matching of events outside it. Even weight and a verified sector exchange extend the lower bound to both sectors. The weight-'+str(a['d_upper'])+' witness was found by an outside-event syndrome match and independently verified.'
        f=Path('answer.audit.tmp');f.write_text(json.dumps(a,indent=2));f.replace('answer.json')
        Path(f'certificate_{W}.json').write_text(json.dumps({'cutoff':W,'coverage':counts,'statistics':stats,'records':used}))
    return True
if __name__=='__main__':sys.exit(0 if audit(int(sys.argv[1])) else 2)
