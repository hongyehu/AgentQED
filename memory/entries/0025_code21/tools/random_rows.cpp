// Upper-bound search. Random main rows, four pairs outside, sampled XOR buckets.
#include <array>
#include <vector>
#include <algorithm>
#include <random>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <atomic>
#include <chrono>
#include <omp.h>
using namespace std;
using U=uint64_t;
template<size_t N> using V=array<U,N>;
template<int N> int top(const array<U,N>&v){for(int i=N-1;i>=0;i--)if(v[i]) return 64*i+63-__builtin_clzll(v[i]);return -1;}
template<size_t N> void add(V<N>&a,const V<N>&b){for(size_t i=0;i<N;i++)a[i]^=b[i];}
template<size_t N> V<N> sum(V<N>a,const V<N>&b){add(a,b);return a;}
template<size_t N> void flip(V<N>&v,int b){v[b>>6]^=1ULL<<(b&63);}
template<size_t N> int weight(const V<N>&v){int n=0;for(U x:v)n+=__builtin_popcountll(x);return n;}
struct System{
 array<array<int,12>,89> row;
 array<V<5>,1068> H{};
 array<V<17>,1068> stab{};
 bool logical(V<17>v)const{for(;;){int k=top<17>(v);if(k<0)return false;if(!stab[k][k/64])return true;add(v,stab[k]);}}
};
struct State{ V<5>s{}; V<5>v{}; };
struct Pair{U key;V<5>v;int a,b,r;};
struct Slot{U key;int head;unsigned stamp;};
struct Node{short a,b;int next;};
atomic<bool> done(false);atomic<long long> probes(0),matches(0),blocks(0);
void trial(const System&sy,int B,int thin,int bound,mt19937_64&rng,vector<int> seeded={}){
 array<int,89> rows;iota(rows.begin(),rows.end(),0);shuffle(rows.begin(),rows.end(),rng);
 if(!seeded.empty()){int k=0;for(int r:seeded){auto it=find(rows.begin()+k,rows.end(),r);swap(*it,rows[k++]);}}
 array<State,267> piv{};array<char,267> used{};vector<V<5>> ker;
 array<int,288> where{};
 for(int r=0;r<B;r++)for(int j=0;j<12;j++){
   int p=sy.row[rows[r]][j];where[12*r+j]=p;if(!j)continue;
   State a;a.s=sum(sy.H[p],sy.H[where[12*r]]);flip(a.v,12*r);flip(a.v,12*r+j);
   for(;;){int k=top<5>(a.s);if(k<0){ker.push_back(a.v);break;}if(!used[k]){piv[k]=a;used[k]=1;break;}add(a.s,piv[k].s);add(a.v,piv[k].v);}
 }
 if(ker.size()>12)return;
 V<5> frozen;frozen.fill(~U(0));for(const auto&v:ker)for(int h=0;h<5;h++)frozen[h]&=~v[h];
 vector<V<5>> shifts(1); for(auto&v:ker){int sz=shifts.size();for(int i=0;i<sz;i++)shifts.push_back(sum(shifts[i],v));}
 U mask[267];for(auto&v:mask)v=rng();
 vector<Pair> ev;ev.reserve(5000);
 constexpr int bits=9,D=1<<bits;array<vector<short>,D> group;
 for(int rr=B;rr<89;rr++){
   int row=rows[rr];U tag[12];V<5> correction[12]{};
   for(int j=0;j<12;j++){
     auto a=sy.H[sy.row[row][j]];U h=0;
     for(;;){int k=top<5>(a);if(k<0)break;if(used[k]){add(a,piv[k].s);add(correction[j],piv[k].v);}else{h^=mask[k];flip(a,k);}}
     tag[j]=h;
   }
   for(int j=0;j<12;j++)for(int l=0;l<j;l++){
     U h=tag[j]^tag[l];group[h&(D-1)].push_back(ev.size());
     ev.push_back({h,sum(correction[j],correction[l]),sy.row[row][j],sy.row[row][l],row});
   }
 }
 // A true quartet has three pairings; sampling their XOR buckets affects only discovery probability.
 vector<int> buckets(D);iota(buckets.begin(),buckets.end(),0);shuffle(buckets.begin(),buckets.end(),rng);
 constexpr int S=65536; vector<Slot> ht(S);vector<Node> chain;chain.reserve(28000);long long visits=0,hit=0;
 auto combine=[&](int i,int j,int k,int l){
   auto &a=ev[i],&b=ev[j],&c=ev[k],&d=ev[l];
   if(a.r==c.r||a.r==d.r||b.r==c.r||b.r==d.r)return;
   V<5> v=sum(a.v,b.v);add(v,c.v);add(v,d.v);
   int fixed=0;for(int h=0;h<5;h++)fixed+=__builtin_popcountll(v[h]&frozen[h]);if(fixed>bound-8)return;
   for(auto&delta:shifts){auto u=sum(v,delta);int w=8+weight(u);if(w>bound)continue;
     V<17> phys{};V<5> syndrome{};for(auto e:{i,j,k,l})for(int q:{ev[e].a,ev[e].b}){flip(phys,q);add(syndrome,sy.H[q]);}
     for(int h=0;h<5;h++){U z=u[h];while(z){int bit=__builtin_ctzll(z);z&=z-1;int q=where[64*h+bit];flip(phys,q);add(syndrome,sy.H[q]);}}
     if(top<5>(syndrome)>=0||!sy.logical(phys))continue;
     if(!done.exchange(true)){
       cout<<"{\"status\":\"WITNESS\",\"weight\":"<<w<<",\"support\":[";bool first=true;
       for(int q=0;q<1068;q++)if(phys[q>>6]>>(q&63)&1){if(!first)cout<<',';first=false;cout<<q;}cout<<"]}"<<endl;
     }return;
   }
 };
 // Pairs with distinct row labels cannot cancel physically. Cache-sized hash tables join each bucket.
 for(unsigned t=1;t<=unsigned(thin)&&!done;t++){
   if(hit>3000000)break;int b=buckets[t-1];chain.clear();
   auto insert=[&](int i,int j){if(hit>3000000||chain.size()>=45000||ev[i].r==ev[j].r)return;visits++;U h=ev[i].key^ev[j].key;
      unsigned s=(h*0x9e3779b97f4a7c15ULL)>>(64-16);
      while(ht[s].stamp==t&&ht[s].key!=h)s=(s+1)&(S-1);
      if(ht[s].stamp!=t){ht[s]={h,-1,t};}
      else for(int pos=ht[s].head;pos>=0;pos=chain[pos].next){hit++;combine(i,j,chain[pos].a,chain[pos].b);}
      chain.push_back({(short)i,(short)j,ht[s].head});ht[s].head=int(chain.size()-1);
   };
   for(int x=0;x<D;x++){int y=x^b;if(y<x)continue;
     if(y==x){auto&g=group[x];for(size_t i=0;i<g.size();i++)for(size_t j=0;j<i;j++)insert(g[i],g[j]);}
     else for(int i:group[x])for(int j:group[y])insert(i,j);
   }
 }
 blocks++;probes+=visits;matches+=hit;
}
int main(int argc,char**argv){
 if(argc<7||argc>8)return 2;
 ifstream in(argv[1]);int n,h,z;in>>n>>h>>z;if(n!=1068||h!=356)return 2;
 int B=atoi(argv[2]),thin=atoi(argv[3]),count=atoi(argv[4]),bound=atoi(argv[5]);U seed=strtoull(argv[6],nullptr,10);
 if(B>24||B<12||thin<1||thin>512)return 2;
 vector<vector<int>> all(h+z);for(auto&r:all){int k;in>>k;r.resize(k);for(auto&q:r)in>>q;}if(!in)return 2;
 array<System,4> sys{};
 for(int c=0;c<4;c++){
   auto &s=sys[c];for(int i=0;i<89;i++){if(all[89*c+i].size()!=12)return 2;copy_n(all[89*c+i].begin(),12,s.row[i].begin());}
   int k=0;for(int i=0;i<h;i++)if(i/89!=c){for(int q:all[i])flip(s.H[q],k);k++;}
   for(int i=h;i<h+z;i++){V<17> v{};for(auto q:all[i])flip(v,q);
     for(;;){int p=top<17>(v);if(p<0)break;if(!s.stab[p][p/64]){s.stab[p]=v;break;}add(v,s.stab[p]);}}
 }
 vector<int> wr;if(argc==8){ifstream f(argv[7]);int q;while(f>>q)wr.push_back(q);}
 auto begin=chrono::steady_clock::now();
 #pragma omp parallel for schedule(dynamic,4)
 for(int i=0;i<count;i++){if(done)continue;mt19937_64 rng(seed+0x9e3779b97f4a7c15ULL*U(i+1));int c=rng()%4;vector<int> core;
   if(!wr.empty()){vector<int> pairrows;vector<char> selected(1068);for(auto q:wr)selected[q]=1;
     for(int r=0;r<89;r++){int hits=0;for(int q:sys[c].row[r])hits+=selected[q];if(hits)core.push_back(r);if(hits==2)pairrows.push_back(r);}
     if(pairrows.size()<4)continue;shuffle(pairrows.begin(),pairrows.end(),rng);
     for(int k=0;k<4;k++)core.erase(find(core.begin(),core.end(),pairrows[k]));
   }
   trial(sys[c],B,thin,bound,rng,core);
 }
 cerr<<"upper-only blocks "<<blocks<<" pair probes "<<probes<<" matches "<<matches<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<'\n';
 if(!done)cout<<"{\"status\":\"NO_SAMPLED_WITNESS\"}"<<endl;
}
