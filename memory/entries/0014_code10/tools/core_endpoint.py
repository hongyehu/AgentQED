"""Exercise every branch-pruning rule on the endpoint, preferring a verified component."""
import collections
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from pairs import find_pair
from prepare import prepare

DRIVER=r'''
#define main complete_search_main
#include "search.cpp"
#undef main
int main(int argc,char** argv){
    if(argc!=3)return 2;W=atoi(argv[1]);init();
    ifstream f(argv[2]);int g,q;f>>g;
    vector<int> seed(g);for(int& x:seed)f>>x;
    preferred.assign(n,0);while(f>>q)preferred[q]=1;
    Tree t;t.seedG=g;
    for(int x:seed){if(!t.legal(x)||t.makesShortCycle(x))return 3;t.add(x);}
    t.grow();if(!found)return 4;
    cerr<<"root polygon "<<g<<" nodes "<<t.visits<<"\n";
    sort(witness.begin(),witness.end());
    cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
    for(size_t i=0;i<witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";
}
'''

def seed_for(code,sector,a,period):
    active=set(a);adj=collections.defaultdict(set)
    for row in code['hz' if sector=='X' else 'hx']:
        pair=active.intersection(row)
        if pair:
            i,j=pair;adj[i].add(j);adj[j].add(i)
    best=None
    for i in a:
        for j in adj[i]:
            parent={i:None};queue=[i]
            for x in queue:
                for y in adj[x]:
                    if (x==i and y==j) or y in parent:continue
                    parent[y]=x;queue.append(y)
                if j in parent:break
            if j not in parent:continue
            path=[];v=j
            while v is not None:path.append(v);v=parent[v]
            if best is None or len(path)<len(best):best=path
    candidates=[]
    for p in (best,best[::-1]):
        for i,x in enumerate(p):
            if x//period!=min(best)//period:continue
            def shift(q):return q//period*period+(q%period-x%period)%period
            candidates.append(([shift(q) for q in p[i:]+p[:i]],[shift(q) for q in a]))
    return min(candidates)

def main():
    here=Path(__file__).resolve().parent
    path=Path(sys.argv[1]).resolve();code=json.loads(path.read_text());report={}
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);src=tmp/'endpoint.cpp';src.write_text(DRIVER)
        subprocess.run(['g++','-w','-I',str(here),'-std=c++17','-O3','-fopenmp','-march=native',str(src),'-o',str(tmp/'endpoint')],check=True)
        for s in ['X','Z']:
            support=find_pair(code,s,32);assert support is not None
            dat=tmp/'sector.dat';prepare(code,s,dat)
            period=int(dat.read_text().splitlines()[0].split()[3])
            seed,ordered=seed_for(code,s,support,period)
            guide=tmp/'guide';guide.write_text(' '.join(map(str,[len(seed)]+seed+ordered)))
            with dat.open() as f:
                out=subprocess.check_output([tmp/'endpoint',str(len(support)),guide],stdin=f,text=True)
            result=json.loads(out)
            v=json.loads(subprocess.check_output(['kit','verify',path,'--sector',s,'--support',','.join(map(str,result['support']))]))
            assert v['nontrivial_logical'] and v['weight']<=32
            report[s]={'root_length':len(seed),'verification':v}
    print(json.dumps(report))
if __name__=='__main__':main()
