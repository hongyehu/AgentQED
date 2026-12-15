#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
int weight(V x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
struct Word{
 array<U,4> v{};
 void flip(int q){v[q/64]^=U(1)<<(q%64);}
 bool bit(int q)const{return (v[q/64]>>(q%64))&1;}
 void add(const Word& a){for(int i=0;i<4;i++)v[i]^=a.v[i];}
};
struct Triple{V x;int i,j,k;};
int main(int argc,char**argv){
 if(argc<4)return 1;
 int target=atoi(argv[1]),trials=atoi(argv[2]),seed=atoi(argv[3]);
 int n,mc,ms;cin>>n>>mc>>ms;if(mc>128||n>256)return 2;
 vector<V> column(n);
 for(int c=0;c<mc;c++){int m;cin>>m;for(int j=0,q;j<m;j++){cin>>q;column[q]^=V(1)<<c;}}
 vector<Word> st(n);
 for(int c=0;c<ms;c++){int m;cin>>m;Word w;for(int j=0,q;j<m;j++){cin>>q;w.flip(q);}
 for(int i=0;i<n;i++)if(w.bit(i)){if(!st[i].bit(i)){st[i]=w;break;}w.add(st[i]);}}
 atomic<bool> found=false;atomic<int> done=0;
 #pragma omp parallel for schedule(dynamic,1)
 for(int trial=0;trial<trials;trial++){
  if(found.load(memory_order_relaxed))continue;
  mt19937 rng(seed+trial); vector<int> order(n);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
  vector<int> piv,freepos;vector<V> repr;
  V basis[128]{}, coeff[128]{};
  for(int q:order){
   V a=column[q],z=0;
   for(int c=0;c<mc;c++)if((a>>c)&1){
    if(!basis[c]){basis[c]=a;coeff[c]=z^(V(1)<<piv.size());piv.push_back(q);break;}
    a^=basis[c];z^=coeff[c];
   }
   if(!a){freepos.push_back(q);repr.push_back(z);}
  }
  // Randomly distribute the cyclic-block coordinates between two information lists.
  vector<int> f(freepos.size());iota(f.begin(),f.end(),0);shuffle(f.begin(),f.end(),rng);
  int bits=18;int mask=(1<<bits)-1;
  vector<vector<Triple>> bucket(1<<bits);
  int h=f.size()/2;
  for(int i=0;i<h;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
   V a=repr[f[i]]^repr[f[j]]^repr[f[k]];bucket[U(a)&mask].push_back({a,f[i],f[j],f[k]});}
  for(int i=h;i<(int)f.size()&&!found;i++)for(int j=h;j<i;j++)for(int k=h;k<j;k++){
   V b=repr[f[i]]^repr[f[j]]^repr[f[k]];
   for(auto &t:bucket[U(b)&mask]){
    V rem=b^t.x;if(weight(rem)>target-6)continue;
    Word word;for(int idx:{f[i],f[j],f[k],t.i,t.j,t.k})word.flip(freepos[idx]);
    for(int a=0;a<(int)piv.size();a++)if((rem>>a)&1)word.flip(piv[a]);
    Word test=word;bool logical=false;
    for(int q=0;q<n;q++)if(test.bit(q)){if(!st[q].bit(q)){logical=true;break;}test.add(st[q]);}
    if(logical){
     #pragma omp critical
     if(!found){found=true;cout<<"[";bool first=true;for(int q=0;q<n;q++)if(word.bit(q)){cout<<(first?"":",")<<q;first=false;}cout<<"]"<<endl;}
    }
   }
  }
  done++;
 }
 cerr<<"trials started "<<done<<" target "<<target<<"\n";return found?0:3;
}
