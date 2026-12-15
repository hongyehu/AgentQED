from pathlib import Path
import subprocess
s=Path('vcross.cpp').read_text();s=s[:s.index('int main(int argc')]
s+='''int main(){mt19937_64 rng(10399);for(int j=0;j<100;j++){alignas(64)L a[8],b[8],lo[8],hi[8];
for(int z=0;z<8;z++){a[z]=rng();b[z]=rng()&((1u<<27)-1);}VB x{_mm512_load_si512(a),_mm512_load_si512(b)};
for(int k=0;k<M;k++){auto y=vr(x,k);_mm512_store_si512(lo,y.l);_mm512_store_si512(hi,y.h);
for(int z=0;z<8;z++)assert((L(lo[z])|(B(hi[z])<<64))==rot(L(a[z])|(B(b[z])<<64),k));}}
cout<<"72800 packed rotations matched scalar arithmetic\\n";}'''
Path('rotation_check.cpp').write_text(s)
subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp','rotation_check.cpp','-o','rotation_check'],check=True)
subprocess.run(['./rotation_check'],check=True)
