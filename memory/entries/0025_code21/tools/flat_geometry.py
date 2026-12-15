"""Build the verified translation orbits used in the erasure-cover proof."""
from flats import planes
import sys
def export(flat_path,hyper_path):
    hypers=set();canonical={}
    def rotate_min(bits):
        if bits not in canonical:
            orbit=[bits[i:]+bits[:i] for i in range(89)];s=min(orbit)
            for a in orbit:canonical[a]=s
        return canonical[bits]
    count=0
    with open(flat_path,'w') as fp:
        for row in planes():
            count+=1;fp.write(''.join(map(str,row))+'\n')
            for a in (1,2,3):
                v=''.join(str((a&h).bit_count()%2) for h in row)
                hypers.add(rotate_min(v));hypers.add(rotate_min(v.translate(str.maketrans('01','10'))))
    assert count*89*6==2047*2046 and len(hypers)*89==4094
    with open(hyper_path,'w') as fp:fp.writelines(s+'\n' for s in sorted(hypers,key=lambda s:(s.count('1'),s)))
if __name__=='__main__':export(*sys.argv[1:])
