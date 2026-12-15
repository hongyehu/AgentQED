// Search with alternating paths in the three projections of a three-class permutation lift.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
int n,p,ms,order,W; vector<array<int,12>> rows,stabs;vector<array<int,3>> inc;
vector<int> perm,rep;vector<vector<U>> basis; atomic<bool> found{false};vector<int> answer;
// A two-color graph has one edge (a qubit) per matching block at each check.
struct Path {unsigned short q[3];};
struct PairGraph{
 int a,b;
 vector<int> start;vector<Path> paths;
 int key(int r,int s)const{return (r%(p))*p+(s%p);}
 // Tables are ordered by starting class a. Two-step paths use their own square arrays.
 vector<int> st2[2];vector<Path> pn2[2];
 void build(int x,int y){
  a=x;b=y;start.resize(p*p+1);
  for(int j=0;j<2;j++)st2[j].resize(p*p+1);
  for(int j=0;j<2;j++)for(int i=0;i<p;i++){
   int c=j?b:a,other=j?a:b;vector<vector<Path>> two(p),three(p);
   for(int q:rows[c*p+i]){
    int r=inc[q][other];
    if(!j)three[r%p].push_back({{(unsigned short)q,65535,65535}});
    for(int u:rows[r])if(q!=u){
     int s=inc[u][c];two[s%p].push_back({{(unsigned short)q,(unsigned short)u,65535}});
     if(!j)for(int v:rows[s])if(u!=v)three[inc[v][other]%p].push_back({{(unsigned short)q,(unsigned short)u,(unsigned short)v}});
    }
   }
   for(int h=0;h<p;h++){
    int k=i*p+h;st2[j][k]=pn2[j].size();pn2[j].insert(pn2[j].end(),two[h].begin(),two[h].end());
    if(!j){start[k]=paths.size();stable_sort(three[h].begin(),three[h].end(),[](const Path&l,const Path&r){return l.q[1]>r.q[1];});paths.insert(paths.end(),three[h].begin(),three[h].end());}
   }
  }
  start.back()=paths.size();for(int j=0;j<2;j++)st2[j].back()=pn2[j].size();
 }
} graphs[3];
bool logical(const vector<int>&s){
 vector<U> v((n+63)/64);for(int q:s)v[q/64]^=1ULL<<(q%64);
 for(int i=0;i<(int)v.size();i++)while(v[i]){
  int r=i*64+__builtin_ctzll(v[i]);if(basis[r].empty())return true;
  for(int k=i;k<(int)v.size();k++)v[k]^=basis[r][k];
 }return false;
}
void report(const vector<int>&s){
 if(!logical(s))return;
 #pragma omp critical(report)
 {if(!found){answer=s;found=true;}}
}
void init(){
 int mc;cin>>n>>mc>>ms>>order;p=mc/3;rows.resize(mc);stabs.resize(ms);inc.resize(n);basis.resize(n);
 for(int r=0;r<mc;r++)for(int &q:rows[r]){cin>>q;inc[q][r/p]=r;}
 for(auto &row:stabs){
  vector<U>v((n+63)/64);for(int&q:row){cin>>q;v[q/64]^=1ULL<<(q%64);}
  for(int i=0;i<(int)v.size();i++)while(v[i]){
   int k=i*64+__builtin_ctzll(v[i]);if(basis[k].empty()){basis[k]=move(v);goto nextrow;}
   for(int j=i;j<(int)v.size();j++)v[j]^=basis[k][j];
  }nextrow:;
 }
 perm.resize(p);rep.resize(n);
 for(int &q:perm)cin>>q;
 for(int q=0;q<n;q++){int t=q%p,m=t;for(int j=1;j<order;j++){t=perm[t];m=min(m,t);}rep[q]=q/p*p+m;}
 graphs[0].build(0,1);graphs[1].build(1,2);graphs[2].build(0,2);
}
struct Worker{
 vector<int>s,odd[3],index; vector<unsigned char> ban;
 long long nodes=0,segments=0;
 int root;
 Worker():index(3*p,-1),ban(n+1){}
 void flip(int r){
  auto&v=odd[r/p];int k=index[r];
  if(k<0){index[r]=v.size();v.push_back(r);}
  else{int z=v.back();v[k]=z;index[z]=k;v.pop_back();index[r]=-1;}
 }
 void add(int q){ban[q]++;s.push_back(q);for(int r:inc[q])flip(r);}
 void undo(){int q=s.back();s.pop_back();ban[q]--;for(int r:inc[q])flip(r);}
 inline bool ok(int q)const{return q>=root && !ban[q];}
 // Lower distances are exact through 3. A remaining even-subgraph completion pairs its odd endpoints by disjoint paths.
 int distance(const PairGraph&g,int r,int t)const{
  if(r/p==t/p){
   int j=r/p==g.b,k=g.key(r,t);
   for(int i=g.st2[j][k];i<g.st2[j][k+1];i++){auto e=g.pn2[j][i];if(ok(e.q[0])&&ok(e.q[1]))return 2;}
   return 4;
  }
  if(r/p==g.b)swap(r,t);int k=g.key(r,t);
  for(int i=g.start[k];i<g.start[k+1];i++){
   auto e=g.paths[i];if(!ok(e.q[0]))continue;
   if(e.q[1]==65535)return 1;
   if(ok(e.q[1])&&ok(e.q[2]))return 3;
  }
  return 5;
 }
 // A short path catalogue is exhaustive when all admissible endpoints are at distance at most three by the residual budget.
 void takepath(const Path&e,int len,int left){
  for(int j=0;j<len;j++)if(!ok(e.q[j]))return;
  for(int j=0;j<len;j++)add(e.q[j]);segments++;
  visit(left-len);
  for(int j=0;j<len;j++)undo();
 }
 void visit(int left){
  nodes++;if(found.load(memory_order_relaxed))return;
  int counts[3]={(int)odd[0].size(),(int)odd[1].size(),(int)odd[2].size()};
  int maxc=max({counts[0],counts[1],counts[2]});
  if(!maxc){report(s);return;}
  if(maxc>left)return; // One new qubit meets one row in each class.
  int bestAllowed=99,bestR=-1,bestG=-1;int bestScore=-99999;
  vector<pair<int,int>> ends;
  for(int z=0;z<3;z++){
   auto &g=graphs[z];int m=counts[g.a]+counts[g.b];
   if(!m)continue;
   vector<int> rr=odd[g.a];rr.insert(rr.end(),odd[g.b].begin(),odd[g.b].end());
   vector<int> dm(m*m),near(m,99);int sum=0;
   for(int i=0;i<m;i++)for(int j=0;j<i;j++){
    int d=distance(g,rr[i],rr[j]);dm[i*m+j]=dm[j*m+i]=d;
    near[i]=min(near[i],d);near[j]=min(near[j],d);
   }
   for(int v:near)sum+=v;
   if(sum>2*left)return; // Each matched path pays for its two endpoints' nearest distances.
   for(int i=0;i<m;i++){
    int options=0,lim=0,partners=0;
    for(int j=0;j<m;j++)if(i!=j){
     // Remove this pair. The other endpoints still need at least half of their summed nearest distances.
     int cap=left-(sum-near[i]-near[j]+1)/2;int d=dm[i*m+j];
     if(d>cap)continue;
     cap-=(cap-d)&1;lim=max(lim,cap);partners++;options+=min(cap,8);
    }
    if(!partners)return;
    int score=near[i]*8+m;
    if(lim<bestAllowed||(lim==bestAllowed&&score>bestScore)){
     bestAllowed=lim;bestR=rr[i];bestG=z;bestScore=score;ends.clear();
     if(lim<=3)for(int j=0;j<m;j++)if(i!=j){
      int cap=left-(sum-near[i]-near[j]+1)/2;
      if(dm[i*m+j]<=cap)ends.emplace_back(rr[j],cap);
     }
    }
   }
  }
  if(bestAllowed<=3){
   auto &g=graphs[bestG];
   for(auto [t,cap]:ends){
    int r=bestR;
    if(r/p==t/p){int j=r/p==g.b,k=g.key(r,t);for(int i=g.st2[j][k];i<g.st2[j][k+1];i++)takepath(g.pn2[j][i],2,left);}
    else{if(r/p==g.b)swap(r,t);int k=g.key(r,t);
     for(int i=g.start[k];i<g.start[k+1];i++){auto &e=g.paths[i];int len=e.q[1]==65535?1:3;if(len<=cap)takepath(e,len,left);}
    }
   }
   return;
  }
  int tried[12],nt=0;
  // Start the next alternating path at an odd endpoint; partition on its first selected incident edge.
  for(int q:rows[bestR])if(ok(q)){add(q);visit(left-1);undo();ban[q]++;tried[nt++]=q;}
  for(int i=0;i<nt;i++)ban[tried[i]]--;
 }
};
int main(int argc,char**argv){
 if(argc<2)return 2;W=atoi(argv[1]);init();W=min(n,W);W-=W%2;
 vector<array<int,2>> jobs;
 // Move the smallest occupied qubit orbit to its representative, then choose its partner in class zero.
 for(int r=0;r<n;r++)if(rep[r]==r)for(int q:rows[inc[r][0]])if(q>r)jobs.push_back({r,q});
 long long nodes=0,segments=0;double start=omp_get_wtime();
 #pragma omp parallel reduction(+:nodes,segments)
 {
  Worker worker;
  #pragma omp for schedule(dynamic,1)
  for(size_t i=0;i<jobs.size();i++)if(W>=2&&!found.load(memory_order_relaxed)){
   auto [r,q]=jobs[i];worker.root=r;worker.add(r);worker.add(q);worker.visit(W-2);worker.undo();worker.undo();
  }
  nodes+=worker.nodes;segments+=worker.segments;
 }
 cerr<<"nodes "<<nodes<<" path_extensions "<<segments<<" threads "<<omp_get_max_threads()<<" seconds "<<omp_get_wtime()-start<<"\n";
 if(found){sort(answer.begin(),answer.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<answer.size()<<",\"support\":[";for(int i=0;i<(int)answer.size();i++)cout<<(i?",":"")<<answer[i];cout<<"]}\n";}
 else cout<<"{\"status\":\"EXCLUDED\"}\n";
}
