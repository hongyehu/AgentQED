#include <bits/stdc++.h>
#include <omp.h>
using namespace std;using U=uint64_t;using V=array<U,15>;
int p,n,cap,trials;
struct Model{int j[15][3],s[15][3];} M[2];
struct F{int k;V u{},v{};};
int pc(U x){return __builtin_popcountll(x);}U rot(U x,int d){return (x<<(d&63))|(x>>((-d)&63));}
U mul(U x,U y){U r=0;if(pc(x)>pc(y))swap(x,y);while(x){r^=rot(y,__builtin_ctzll(x));x&=x-1;}return r;}
U table[450][8][256]; bool isX;
void labels(char sector){
 isX=sector=='X';vector<U> tag(28800);ifstream f(string("labels")+sector+".bin",ios::binary);
 f.read((char*)tag.data(),tag.size()*sizeof(U));if(!f)abort();ifstream mp("offsets.map");
 for(int cell=0;cell<450;cell++){int off;mp>>off;
  for(int j=0;j<8;j++)for(int x=1;x<256;x++)table[cell][j][x]=table[cell][j][x&(x-1)]^tag[cell*64+((off+j*8+__builtin_ctz(x))&63)];
 }
}
U maskR;int R,repeat;vector<U> kernels;
U fold(U x){if(R==64)return x;U y=0;while(x){y^=x&maskR;x>>=R;}return y;}
U full(U x){U out=x;for(int t=R;t<64;t*=2)out|=out<<t;return out;}
U circ(U u,U v){return fold(mul(u,v));}
U tagat(int c,U v){U z=0;for(int k=0;v;k++,v>>=8)z^=table[c][k][v&255];return z;}
struct PartOpt {int w,extra,choice,other;U tag;};
PartOpt opt(int i,U v,const V&src,bool first,int maxWeight){
 int cost[16]{};U ht[16]{};int nc=kernels.size();
 for(int j=0;j<15;j++)if(src[j]){
  int block=first?(isX?0:1):(isX?1:0);
  int cell=block*225+(first?15*i+j:15*j+i);
  for(int h=0;h<nc;h++){if(cost[h]>maxWeight)continue;U x=circ(v^kernels[h],src[j]);cost[h]+=repeat*pc(x);ht[h]^=tagat(cell,full(x));}
 }
 int win=min_element(cost,cost+nc)-cost;PartOpt z{cost[win],100000,win,0,ht[win]};
 for(int h=0;h<nc;h++)if(ht[h]!=z.tag && cost[h]-z.w<z.extra){z.extra=cost[h]-z.w;z.other=h;}return z;
}
int main(int argc,char**argv){p=atoi(argv[1]);R=atoi(argv[2]);repeat=64/R;labels(argv[3][0]);maskR=R==64?~U(0):(U(1)<<R)-1;
 for(int m=0;m<(1<<p);m++){U k=0;for(int t=0;t<R;t++)if(m>>(t%p)&1)k|=U(1)<<t;kernels.push_back(k);}
 int nA,nB,cap,x;for(int j=0;j<180;j++)cin>>x;cin>>nA>>nB>>cap;
 vector<F> part[2];for(int h=0;h<2;h++){
  set<tuple<int,V,V>> seen;
  for(int j=0;j<(h?nB:nA);j++){F f;cin>>f.k;for(U&x:f.u){cin>>x;x=fold(x);}for(U&x:f.v){cin>>x;x=fold(x);U best=x;for(U k:kernels)best=min(best,x^k);x=best;}
   f.k%=R/p;if(seen.emplace(f.k,f.u,f.v).second)part[h].push_back(f);
  }
 }
 atomic<int> best{isX?174:180};cerr<<"r "<<R<<" pools "<<part[0].size()<<" "<<part[1].size()<<endl;
 #pragma omp parallel for schedule(dynamic,1)
 for(int ia=0;ia<int(part[0].size());ia++){auto&a=part[0][ia];
  for(auto&b:part[1])if(a.k==b.k){
   int total=0,extra=99999,idx=-1;U ht=0;array<PartOpt,30> opts{};
   for(int t=0;t<30&&total<best;t++){
    auto o=t<15?opt(t,a.v[t],b.u,true,best-total):opt(t-15,b.v[t-15],a.u,false,best-total);
    total+=o.w;ht^=o.tag;opts[t]=o;if(o.extra<extra){extra=o.extra;idx=t;}
   }
   if(total>=best)continue;
   if(!ht){total+=extra;if(total>=best)continue;opts[idx].choice=opts[idx].other;}
   #pragma omp critical
   if(total<best){
    V av=a.v,bv=b.v;for(int j=0;j<15;j++){av[j]^=kernels[opts[j].choice];bv[j]^=kernels[opts[j+15].choice];}
    int no=0;vector<int> S;ifstream ofs("offsets.map");
    for(int h=0;h<2;h++)for(int i=0;i<15;i++)for(int j=0;j<15;j++){int shift;ofs>>shift;bool flip=(h!=0)^isX;
     U y=rot(full(circ(flip?av[i]:a.u[i],flip?b.u[j]:bv[j])),shift);
     for(;y;y&=y-1)S.push_back((h*225+i*15+j)*64+__builtin_ctzll(y));
    }
    if(S.size()!=size_t(total))abort();best=total;cout<<total;for(int q:S)cout<<" "<<q;cout<<endl;
   }
  }
 }
}
