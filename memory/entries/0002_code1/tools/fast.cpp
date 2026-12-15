#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <vector>
#include <omp.h>
using namespace std;
#ifndef LIFT
#define LIFT 32
#endif
#ifndef CAPACITY
#define CAPACITY 64
#endif
constexpr int L=LIFT, N=512*L, P=64*L, A=8, V=16*L, F=CAPACITY;
constexpr int side=8*L;
static_assert(N<=65536);
struct Edge {uint16_t q,u,v;};
Edge grid[A][P];
int inc[A][V][8],deg[A][V];
vector<array<uint16_t,8>> sr;
int rootStep;
uint64_t basis[N][N/64];
int sq[N][3],nsq[N];

uint8_t maskU[P][side],maskV[P][side];
uint16_t dist[A][V][V];
char sec;
int W;
atomic<bool> found(false);
mutex outlock;
void init(const char* filename){
 FILE*f=fopen(filename,"rb");assert(f);
 uint32_t header[3];assert(fread(header,sizeof(header),1,f)==1);
 assert(header[0]==N && header[2]>=1 && L%header[2]==0);
 rootStep=header[2];sr.resize(header[1]);
 assert(fread(grid,sizeof(grid),1,f)==1);
 assert(fread(sr.data(),sizeof(sr[0]),sr.size(),f)==sr.size());
 fclose(f);
 for(int a=0;a<A;a++)for(int p=0;p<P;p++){
  auto e=grid[a][p];
  for(int v:{int(e.u),int(e.v)}){assert(deg[a][v]<8);inc[a][v][deg[a][v]++]=p;}
 }
 for(int a=0;a<A;a++){
  for(int v=0;v<V;v++){
   for(int p:inc[a][v])for(int q:inc[a][v]){
    if(v<side)maskU[p][q%side]|=1<<a;
    else maskV[p][(q/side)*L+q%L]|=1<<a;
   }
  }
  for(int t=0;t<V;t++){
   auto ds=dist[a][t];fill_n(ds,V,UINT16_MAX);
   int que[V],head=0,tail=0;que[tail++]=t;ds[t]=0;
   while(head<tail){
    int v=que[head++];for(int p:inc[a][v]){
     auto e=grid[a][p];int w=e.u^e.v^v;
     if(ds[w]>ds[v]+1){que[tail++]=w;ds[w]=ds[v]+1;}
    }
   }
  }
 }
 for(int i=0;i<(int)sr.size();i++){
  uint64_t v[N/64]={};
  for(int q:sr[i]){v[q/64]|=1ULL<<(q%64);assert(nsq[q]<3);sq[q][nsq[q]++]=i;}
  for(int j=N/64-1;j>=0;j--)while(v[j]){
   int hi=63-__builtin_clzll(v[j]),p=64*j+hi;
   if(!basis[p][j]){memcpy(basis[p],v,8*(j+1));goto done;}
   for(int k=0;k<=j;k++)v[k]^=basis[p][k];
  }done:;
 }
}
// The caller has enforced all check parities. A nonzero echelon remainder is logical.
void candidate(const int* data,int n){
 uint64_t v[N/64]={};for(int i=0;i<n;i++){int q=data[i];v[q/64]^=1ULL<<(q%64);}
 for(int j=N/64-1;j>=0;j--)while(v[j]){
  int p=64*j+63-__builtin_clzll(v[j]);
  if(!basis[p][j]){
   lock_guard<mutex> g(outlock);
   if(!found){
    char fn[]="hitX";fn[3]=sec;
    FILE*f=fopen(fn,"w");fprintf(f,"[");
    for(int i=0;i<n;i++)fprintf(f,"%s%d",i?",":"",data[i]);
    fprintf(f,"]\n");fclose(f);found=true;printf("witness %d\n",n);fflush(stdout);
   }
   return;
  }
  for(int k=0;k<=j;k++)v[k]^=basis[p][k];
 }
}
struct Count {uint64_t pair=0,cyc=0,sub=0,ans=0;};
struct DoubleLayer{
 int a,b;
 int row[2*V][8],checks[P][4],nsel=0,sel[F];
 int status[P]={},par[2*V]={},un[4]={};
 void setup(int i,int j){
  a=i;b=j;
  for(int v=0;v<V;v++){
   copy_n(inc[a][v],8,row[v]);copy_n(inc[b][v],8,row[V+v]);
  }
  for(int p=0;p<P;p++){
   auto e=grid[a][p],f=grid[b][p];
   checks[p][0]=e.u;checks[p][1]=e.v;checks[p][2]=V+f.u;checks[p][3]=V+f.v;
  }
 }
 void flip(int p){
  for(int k=0;k<4;k++){int v=checks[p][k];par[v]^=1;un[k]+=par[v]?1:-1;}
 }
 void rec(int rem,Count& count){
  count.pair++;
  int maxodd=*max_element(un,un+4);
  // One pair fixes at most one odd check in each of the four vertex classes.
  if(maxodd>rem||found.load(memory_order_relaxed))return;
  // A minimum logical contains no proper nonempty kernel support (split it off).
  if(!maxodd){
   int z[2*F];for(int i=0;i<nsel;i++){z[2*i]=grid[a][sel[i]].q;z[2*i+1]=grid[b][sel[i]].q;}
   count.ans++;candidate(z,2*nsel);return;
  }
  // Only checks neighboring a selected pair can be odd.
  int best=-1,opts[8],nopt=9;
  // A class with rem odd checks must cancel one at every remaining step.
  int tight=0;for(int k=0;k<4;k++)if(un[k]==rem)tight|=1<<k;
  for(int i=nsel-1;i>=0;i--)for(int c:checks[sel[i]])if(par[c]){
   int n=0,op[8];
   for(int p:row[c])if(!status[p]){
    bool ok=true;for(int k=0;k<4;k++)if((tight&(1<<k))&&!par[checks[p][k]]){ok=false;break;}
    if(ok)op[n++]=p;
   }
   if(!n)return;
   if(n<nopt){best=c;nopt=n;copy_n(op,n,opts);}
  }
  assert(best>=0);
  // Partition by first included option. Earlier sibling options stay forbidden.
  for(int i=0;i<nopt;i++){
   int p=opts[i];status[p]=1;sel[nsel++]=p;flip(p);rec(rem-1,count);flip(p);--nsel;
  }
  for(int i=0;i<nopt;i++)status[opts[i]]=0;
 }
 void root(int base,Count& count){
  for(int p=0;p<base;p++)status[p]=1;
  status[base]=1;sel[nsel++]=base;flip(base);rec(W/2-1,count);flip(base);--nsel;
  fill(status,status+base+1,0);
 }
};
struct Cycles{
 bool used[A][P]={},odd[P]={};
 uint8_t occ[P]={};
 int pos[P],ul[F],nu=0,sel[F],nsel=0;
 vector<uint8_t> sc=vector<uint8_t>(sr.size());
 int shortest=0;
 Count count;
 void toggle(int p){
  if(odd[p]){int i=pos[p];int q=ul[--nu];ul[i]=q;pos[q]=i;}
  else {pos[p]=nu;ul[nu++]=p;}
  odd[p]=!odd[p];
 }
 bool push(int a,int p){
  int q=grid[a][p].q;
  occ[p]|=1<<a;used[a][p]=true;sel[nsel++]=q;toggle(p);
  bool ok=true;
  // Flipping a weight-8 stabilizer met more than four times gives a lighter logical.
  for(int i=0;i<nsq[q];i++)if(++sc[sq[q][i]]>4)ok=false;
  return ok;
 }
 void pop(int a,int p){
  int q=grid[a][p].q;
  occ[p]^=1<<a;used[a][p]=false;--nsel;toggle(p);
  for(int i=0;i<nsq[q];i++)--sc[sq[q][i]];
 }
 struct Path{
  Cycles& s;int a,path[F],len=0;
  bool vis[V]={};
  int target,minLen,maxLen,baseFloor,orig;
  const uint16_t* hops; uint16_t cost[V];bool weighted=false;
  void calc(){
   // Start with ordinary distances, then allow any odd edge at zero cost.
   copy_n(hops,V,cost);
   int endpoints[2*F],np=0; bool mark[V]={};
   for(int i=0;i<s.nu;i++){
    int p=s.ul[i];auto e=grid[a][p];
    if(s.used[a][p]||p==orig)continue;
    for(auto v:{e.u,e.v})if(!mark[v]){mark[v]=true;endpoints[np++]=v;}
   }
   if(!np)return;
   int ds[2*F];
   for(int i=0;i<np;i++)ds[i]=hops[endpoints[i]];
   // Each improvement travels for free over an odd edge then via ordinary edges.
   bool changed=true;
   while(changed){
    changed=false;
    for(int i=0;i<s.nu;i++){
     int p=s.ul[i];if(s.used[a][p]||p==orig)continue;
     auto e=grid[a][p];int d=min(cost[e.u],cost[e.v]);cost[e.u]=cost[e.v]=d;
    }
    for(int i=0;i<np;i++){
     int v=endpoints[i],d=cost[v];if(d>=ds[i])continue;
     ds[i]=d;changed=true;
     auto dis=dist[a][v];for(int w=0;w<V;w++)cost[w]=min<int>(cost[w],d+dis[w]);
    }
   }
   weighted=true;
  }
  Path(Cycles& ss,int aa):s(ss),a(aa){}
  void rec(int v,int fresh){
   s.count.cyc++;
   // Every simple closing path obeys the BFS length and the relaxed fresh-edge cost.
   if(hops[v]>maxLen-len || (weighted && cost[v]>fresh))return;
   for(int p:inc[a][v]){
    if(p<baseFloor||s.used[a][p]||p==orig)continue;
    bool extra=!s.odd[p];
    if(fresh<extra)continue;
    auto e=grid[a][p];int next=e.u^e.v^v;
    if(next==target){
     if(len+1<minLen)continue;
     path[len++]=p;
     bool ok=true;
     for(int i=0;i<len;i++)if(!s.push(a,path[i]))ok=false;
     if(ok)s.sub();
     for(int i=len-1;i>=0;i--)s.pop(a,path[i]);
     --len;
    }else if(len+1<maxLen&&!vis[next]){
     vis[next]=true;path[len++]=p;rec(next,fresh-extra);--len;vis[next]=false;
    }
   }
  }
  void start(int p,int low,int high,int fresh,int base){
   if(high<low||s.used[a][p])return;
   orig=p;baseFloor=base; minLen=low;maxLen=high;
   auto e=grid[a][p];target=e.u;vis[e.v]=true;path[len++]=p;
   hops=dist[a][target];
   if(base==0&&s.nsel&&fresh>=3)calc();
   rec(e.v,fresh-!s.odd[p]);
  }
 };
 void sub(){
  count.sub++;
  if(found.load(memory_order_relaxed))return;
  int rem=W-nsel;
  // Each unpaired position needs a future occurrence.
  if(nu>rem)return;
  if(!nu){count.ans++;candidate(sel,nsel);return;}
  if(rem<shortest)return;
  int extra=rem-nu;
  // Each isolated mandatory endpoint needs a distinct additional edge on that side.
  if(extra<nu){
   int lostU=0,lostV=0;
   for(int i=0;i<nu;i++){
    int p=ul[i];unsigned av=~occ[p];bool u=false,v=false;
    for(int j=0;j<nu&&!(u&&v);j++)if(i!=j){
     int q=ul[j];int both=av&~occ[q];
     if(p/side==q/side && (both&maskU[p][q%side]))u=true;
     if((p/L)%8==(q/L)%8 && (both&maskV[p][q/side*L+q%L]))v=true;
    }
    lostU+=!u;lostV+=!v;
    if(lostU>extra||lostV>extra)return;
   }
  }
  // The entire residual support in one slice is determined by its cross syndrome.
  if(nu>=shortest){
   int z[F];copy_n(sel,nsel,z);
   for(int a=0;a<A;a++){
    uint64_t bits[(V+63)/64]={};bool ok=true;
    for(int i=0;i<nu;i++){
     int p=ul[i];if(used[a][p]){ok=false;break;}
     auto e=grid[a][p];bits[e.u/64]^=1ULL<<(e.u%64);bits[e.v/64]^=1ULL<<(e.v%64);z[nsel+i]=e.q;
    }
    if(ok&&all_of(bits,bits+(V+63)/64,[](auto x){return !x;})){count.ans++;candidate(z,nsel+nu);}
   }
  }
  // A residual consisting of a single cycle was covered by the one-slice test.
  if(rem<2*shortest)return;
  // Each currently even position used on the next simple cycle costs its edge and another occurrence.
  // No slice can hold more than half the support, since every position needs a partner outside.
  int p=ul[0],fresh=(rem-nu)/2,hi=min(W/2,rem-shortest);
  for(int a=0;a<A;a++)if(!used[a][p]){
   Path path(*this,a);path.start(p,shortest,hi,fresh,0);
  }
 }
 void root(int a,int p,int k){
  // Root at a shortest cycle of an edge-disjoint decomposition; all other cycles are at least k.
  shortest=k;
  Path path(*this,a);path.start(p,k,k,k,p);
 }
};
int main(int argc,char**argv){
 assert(argc==5);sec=argv[1][0];W=atoi(argv[2]);int mode=atoi(argv[3]);assert(W>=0 && W<F);
 init(argv[4]);
 double start=omp_get_wtime();
 if((mode&1) && W>=8){
  unsigned long long nodes=0,ans=0;
  #pragma omp parallel reduction(+:nodes,ans)
  {
   DoubleLayer d;
   Count count;
   #pragma omp for schedule(dynamic,1)
   for(int task=0;task<28*64*rootStep;task++){
    if(found.load(memory_order_relaxed))continue;
    int base=task/rootStep;int ab=base/64,i=0;while(ab>=7-i){ab-=7-i;i++;}
    d.setup(i,i+1+ab);d.root(base%64*L+task%rootStep,count);
   }
   nodes+=count.pair;ans+=count.ans;
  }
  printf("two layers nodes %llu candidates %llu secs %.3f\n",nodes,ans,omp_get_wtime()-start);fflush(stdout);
 }
 if(mode&2){
  unsigned long long nodes=0,sub=0,ans=0;
  #pragma omp parallel reduction(+:nodes,sub,ans)
  {
   Cycles s;
   #pragma omp for schedule(dynamic,1)
   for(int i=0;i<512*rootStep;i++){
    for(int k=4;k<=W/3&&!found.load(memory_order_relaxed);k+=2)s.root(i/rootStep/64,(i/rootStep%64)*L+i%rootStep,k);
   }
   nodes+=s.count.cyc;sub+=s.count.sub;ans+=s.count.ans;
  }
  printf("cycles nodes %llu sub %llu candidates %llu secs %.3f\n",nodes,sub,ans,omp_get_wtime()-start);fflush(stdout);
 }
 printf("%s %c %d %s\n",found?"WITNESS":"EXCLUDED",sec,W,mode==3?"ALL":"PART");
}
