// Find a common cyclic Hamming metric for two sparse lifted factor boundaries.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;using U=uint64_t;
int N,lim;U maskN;
struct Lift{int pat;vector<int> x,ds;};
vector<Lift> L[2];
struct P{int n,m,side,id;vector<array<int,3>> E;};
void trees(P&p){
 vector<int> parent(p.n),sz(p.n,1);iota(parent.begin(),parent.end(),0);
 auto root=[&](int q){while(parent[q]!=q)q=parent[q];return q;};
 for(auto[a,b,d]:p.E){int x=root(a),y=root(b);parent[x]=y;}
 int comps=0;for(int i=0;i<p.n;i++)comps+=parent[i]==i;
 iota(parent.begin(),parent.end(),0);vector<vector<pair<int,int>>> adj(p.n);
 set<vector<int>> seen;int samples=0;
 auto dfs=[&](auto&&self,int at,int need)->void{
   if(samples>=50000)return;
   if(!need){
    samples++;vector<int>x(p.n,-1),todo;
    for(int i=0;i<p.n;i++)if(x[i]<0){x[i]=0;todo={i};for(int h=0;h<todo.size();h++)for(auto[b,d]:adj[todo[h]])if(x[b]<0){x[b]=(x[todo[h]]+d)&(N-1);todo.push_back(b);}}
    vector<int>ds;for(auto[a,b,d]:p.E){int v=(x[a]-x[b]+d)&(N-1);if(v)ds.push_back(min(v,N-v));}
    sort(ds.begin(),ds.end());if(seen.insert(ds).second)L[p.side].push_back({p.id,x,ds});return;
   }
   for(int j=at;j+need<=p.m;j++){auto[a,b,d]=p.E[j];int u=root(a),v=root(b);if(u==v)continue;
    if(sz[u]<sz[v])swap(u,v);parent[v]=u;sz[u]+=sz[v];adj[a].push_back({b,d});adj[b].push_back({a,-d});
    self(self,j+1,need-1);adj[a].pop_back();adj[b].pop_back();sz[u]-=sz[v];parent[v]=v;if(samples>=50000)break;
   }
 };
 dfs(dfs,0,p.n-comps);
}
int main(int argc,char**argv){
 int np;cin>>N>>np;lim=atoi(argv[1]);maskN=N==64?~U(0):(U(1)<<N)-1;
 for(int i=0;i<np;i++){P p;cin>>p.side>>p.id>>p.n>>p.m;p.E.resize(p.m);for(auto &[a,b,d]:p.E)cin>>a>>b>>d;trees(p);}
 cerr<<"trees "<<L[0].size()<<" "<<L[1].size()<<"\n";if(L[0].empty()||L[1].empty())return 0;
 vector<int> shifts;for(int d=1;d<N/2;d++)if(gcd(N,d)<=lim)shifts.push_back(d);
 atomic<int> record{atoi(argv[2])};
 #pragma omp parallel for schedule(dynamic)
 for(int d:shifts){
  int g=gcd(N,d);unordered_set<U> done;
  auto check=[&](U y){
    int cnt[8]={};for(U b=y;b;b&=b-1)cnt[__builtin_ctzll(b)%g]++;
    for(int i=0;i<g;i++)if(!(cnt[i]&1))return;
    for(int seed=0;seed<(1<<(g-1));seed++){
      U f=0;
      for(int i=0;i<g;i++){
       int pos=i,v=seed>>i&1;
       do{if(v)f|=U(1)<<pos;int next=(pos+d)%N;v^=(pos+d>=N)^((y>>next)&1);pos=next;}while(pos!=i);
      }
      U t=(f^(f<<1)^((f>>(N-1))^1))&maskN;
      U key=t;for(int j=1;j<N;j++)key=min(key,((t<<j)|(t>>(N-j)))&maskN);
      if(!done.insert(key).second)continue;
      int D[33]={},minD=100;
      for(int i=1;i<=N/2;i++){
       U shifted=((f<<i)|((~f&maskN)>>(N-i)))&maskN;int a=__builtin_popcountll(f^shifted);D[i]=min(a,N-a);minD=min(minD,D[i]);
      }
      int costs[2][16],idx[2][16];fill(&costs[0][0],&costs[0][0]+32,10000);
      for(int k=0;k<2;k++)for(int j=0;j<L[k].size();j++){
       const auto &v=L[k][j];int w=v.x.size();if(v.ds.size()*minD>=costs[k][w])continue;
       int sum=0;for(int a:v.ds)sum+=D[a];if(sum<costs[k][w]){costs[k][w]=sum;idx[k][w]=j;}
      }
      for(int a=1;a<16;a++)for(int b=1;b<16;b++){int weight=a*costs[1][b]+b*costs[0][a];
       if(weight>0&&weight<record.load()){
        #pragma omp critical
        if(weight<record){record=weight;auto& u=L[0][idx[0][a]];auto& v=L[1][idx[1][b]];
          cout<<weight<<" "<<t<<" "<<u.pat<<" "<<v.pat;for(int x:u.x)cout<<" "<<x;for(int x:v.x)cout<<" "<<x;cout<<endl;}
       }
      }
    }
  };
  auto enumerate=[&](auto&&self,int start,int rem,U y)->void{
    if(!rem){check(y);return;}
    for(int j=start;j+rem<=N;j++)self(self,j+1,rem-1,y|(U(1)<<j));
  };
  // Translation anchors one derivative bit at zero; flipping the sign convention on this step is also allowed.
  for(int wt=g;wt<=lim;wt+=2){
    auto rec=[&](auto&&self,int start,int rem,U y)->void{
      if(!rem){check(y);check(maskN^y);return;}
      for(int j=start;j+rem<=N;j++)self(self,j+1,rem-1,y|(U(1)<<j));
    };rec(rec,1,wt-1,1);
  }
 }
}
