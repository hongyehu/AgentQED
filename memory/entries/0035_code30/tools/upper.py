"""Find a light logical by shortening to random small collections of whole patches."""
from algebra import *
import subprocess

def find(c,sector,target,trials=16000):
    R,S,C,T,G=setup(c,sector)
    rng=random.Random(17)
    for _ in range(trials):
        k=rng.choice([5,6,6,7]);layer=rng.randrange(2)
        if k>len(G[layer]):continue
        K=kernel(sum(rng.sample(G[layer],k),[]),C)
        logical=[v for v in K if red(v,T)]
        if not logical:continue
        stabilizers=[v for v in K if not red(v,T)]
        for directions in (stabilizers,K):
            rng.shuffle(directions)
            for x in logical:
                for _ in range(3):
                    for v in directions:
                        if (x^v).bit_count()<x.bit_count() and red(x^v,T):x^=v
                if x.bit_count()<=target:return list(bits(x))
    return None

if __name__=='__main__':
    path,sector,target=sys.argv[1:4];support=find(json.load(open(path)),sector,int(target))
    if support is None:
        print(json.dumps({'status':'NO_CANDIDATE'}))
    else:
        verdict=json.loads(subprocess.check_output(['kit','verify',path,'--sector',sector,'--support',','.join(map(str,support))]))
        assert verdict['nontrivial_logical']
        print(json.dumps({'status':'WITNESS','weight':len(support),'support':support}))
