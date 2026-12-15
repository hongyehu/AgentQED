#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
using V=array<U,7>;
inline void add(V &a,const V &b,int nw){for(int i=0;i<nw;i++)a[i]^=b[i];}
inline int wt(const V &a,int nw){int w=0;for(int i=0;i<nw;i++)w+=__builtin_popcountll(a[i]);return w;}
int main(int argc,char**argv){
 int n,h,iters=atoi(argv[2]),start=atoi(argv[3]);ifstream in(argv[1]);in>>n>>h;int nw=(n+63)/64;
 vector<vector<int>> rows(h);
 for(auto &r:rows){int k;in>>k;r.resize(k);for(auto &q:r)in>>q;} atomic<int> best{start};
 #pragma omp parallel
 {
 mt19937_64 gen(123456789+omp_get_thread_num());vector<int> order(n),ip(n);iota(order.begin(),order.end(),0);
 #pragma omp for schedule(dynamic,1)
 for(int it=0;it<iters;it++){
 shuffle(order.begin(),order.end(),gen);for(int q=0;q<n;q++)ip[order[q]]=q;
 vector<V> H(h);for(int a=0;a<h;a++)for(int q:rows[a])H[a][ip[q]/64]|=1ULL<<(ip[q]%64);
 int r=0;vector<int> piv,freec;
 for(int q=0;q<n;q++){
 int idx=r;while(idx<h && !(H[idx][q/64]>>(q%64)&1))idx++;
 if(idx==h){freec.push_back(q);continue;}
 swap(H[r],H[idx]);for(int i=0;i<h;i++)if(i!=r && (H[i][q/64]>>(q%64)&1))add(H[i],H[r],nw);piv.push_back(q);r++;}
 if(freec.empty())continue;
 vector<V> b(freec.size());
 for(int i=0;i<(int)b.size();i++){int q=freec[i];b[i][q/64]|=1ULL<<(q%64);for(int j=0;j<r;j++)if(H[j][q/64]>>(q%64)&1)b[i][piv[j]/64]|=1ULL<<(piv[j]%64);}
 auto test=[&](const V& v){int w=wt(v,nw);if(w>=best.load(memory_order_relaxed))return;
 #pragma omp critical(output)
 if(w<best){best=w;cout<<w;for(int i=0;i<n;i++)if(v[i/64]>>(i%64)&1)cout<<" "<<order[i];cout<<endl;}};
 // Every low-weight linear combination is a factor codeword; this is only a witness search.
 for(int i=0;i<(int)b.size();i++){test(b[i]);for(int j=0;j<i;j++){V v=b[i];add(v,b[j],nw);test(v);}}
 // Stern collisions on sparse information coordinates and a random set of pivot positions.
 if(n>60){
 shuffle(piv.begin(),piv.end(),gen);shuffle(b.begin(),b.end(),gen);
 int K=b.size(),half=K/2,L=n>180?15:10;vector<int> pb(K),head(1<<L,-1);
 for(int i=0;i<K;i++)for(int j=0;j<L;j++)if(b[i][piv[j]/64]>>(piv[j]%64)&1)pb[i]|=1<<j;
 struct Item{int i,j,k,next;};vector<Item> items;items.reserve(half*half*half/6);
 for(int i=0;i<half;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
 if(j==i && j!=k)continue;int a=pb[i]^(i!=j?pb[j]:0)^(j!=k?pb[k]:0);
 items.push_back({i,j,k,head[a]});head[a]=(int)items.size()-1;}
 for(int i=half;i<K;i++)for(int j=half;j<=i;j++)for(int k=half;k<=j;k++){
 if(j==i && j!=k)continue;int a=pb[i]^(i!=j?pb[j]:0)^(j!=k?pb[k]:0);
 if(head[a]<0)continue;V v=b[i];if(i!=j)add(v,b[j],nw);if(j!=k)add(v,b[k],nw);
 for(int z=head[a];z!=-1;z=items[z].next){auto e=items[z];V w=v;add(w,b[e.i],nw);if(e.i!=e.j)add(w,b[e.j],nw);if(e.j!=e.k)add(w,b[e.k],nw);test(w);}}
 }
 }
 }
}
