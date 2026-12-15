// Complete shortest-polygon search for a degree-three affine CSS lift.
// Adapted from the polygon and parity-cut method in library case 0022_code18.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
int n,p,stabilizer_count,order,W; vector<array<int,12>> rows,stabs;vector<array<int,3>> inc;
vector<int> perm,orbit_minimum;vector<vector<U>> basis; atomic<bool> found{false};vector<int> answer;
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
 int mc;cin>>n>>mc>>stabilizer_count>>order; if(n>=65535 || n<=0)throw runtime_error("16-bit intersection table limit");p=mc/3;rows.resize(mc);stabs.resize(stabilizer_count);inc.resize(n);basis.resize(n);
 for(int r=0;r<mc;r++)for(int &q:rows[r]){cin>>q;inc[q][r/p]=r;}
 for(auto &row:stabs){
  vector<U>v((n+63)/64);for(int&q:row){cin>>q;v[q/64]^=1ULL<<(q%64);}
  for(int i=0;i<(int)v.size();i++)while(v[i]){
   int k=i*64+__builtin_ctzll(v[i]);if(basis[k].empty()){basis[k]=move(v);goto nextrow;}
   for(int j=i;j<(int)v.size();j++)v[j]^=basis[k][j];
  }nextrow:;
 }
 perm.resize(p);orbit_minimum.resize(n);
 for(int &q:perm)cin>>q;
 for(int q=0;q<n;q++){int t=q%p,m=t;for(int j=1;j<order;j++){t=perm[t];m=min(m,t);}orbit_minimum[q]=q/p*p+m;}

}

// Row masking uses the block number as the slot in every row.
using Mask=uint16_t;
const Mask FULL=4095;
struct Port {int c;Mask bit;};
vector<array<Port,3>> ports;
vector<vector<int>> inStab;
vector<array<int,33>> neighbors;
vector<vector<unsigned short>> intersect;
atomic<unsigned long long> visits(0),seeds(0);
int loJob=0,hiJob=INT_MAX,gmin=4,gmax=0;
int minimumPolygon=4;
struct Grow{
 vector<int> support, odd_checks,idx;
 vector<Mask> used, unavailable, reserved;vector<unsigned short> ban;
 vector<uint8_t> stabilizer_overlap;
 vector<int> touched,cutRows;
 int girth=0,row_limit=12; Mask allowed=FULL;unsigned long long nodes=0,seedCount=0;
 vector<U> member;
 array<U,64> adj{};
 Grow():idx(3*p,-1),used(3*p),unavailable(3*p),reserved(3*p),ban(n),stabilizer_overlap(stabilizer_count),member(3*p){}
 void forbid(int q,int delta){
  if(delta>0){if(ban[q]++)return;}else{if(--ban[q])return;}
  for(auto [r,b]:ports[q])unavailable[r]^=b;
 }
 void flip(int r){
  int j=idx[r];
  if(j<0){idx[r]=odd_checks.size();odd_checks.push_back(r);}
  else{int t=odd_checks.back();odd_checks[j]=t;idx[t]=j;odd_checks.pop_back();idx[r]=-1;}
 }
 void add(int q){
  forbid(q,1);int i=support.size();
  if(girth>4){
   U bit=U(1)<<i,near=0;for(auto [r,b]:ports[q]){near|=member[r];member[r]|=bit;}
   adj[i]=near;while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]|=bit;}
  }
  support.push_back(q);
  for(auto [r,b]:ports[q]){
   used[r]^=b;flip(r);
   if(__builtin_popcount(used[r])==row_limit)for(int v:rows[r])forbid(v,1);
  }
  // Six selected members of a weight-twelve stabilizer forbid a seventh in a minimum logical representative.
  for(int a:inStab[q])if(++stabilizer_overlap[a]==6)for(int v:stabs[a])forbid(v,1);
 }
 void undo(){
  int q=support.back();support.pop_back();
  for(int a:inStab[q])if(stabilizer_overlap[a]--==6)for(int v:stabs[a])forbid(v,-1);
  if(girth>4){
   int i=support.size();U bit=U(1)<<i,near=adj[i];
   for(auto [r,b]:ports[q])member[r]^=bit;
   while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]^=bit;}
  }
  for(auto [r,b]:ports[q]){
   if(__builtin_popcount(used[r])==row_limit)for(int v:rows[r])forbid(v,-1);
   used[r]^=b;flip(r);
  }
  forbid(q,-1);
 }
 U step(U u)const{U all=u;while(u){int j=__builtin_ctzll(u);u&=u-1;all|=adj[j];}return all;}
 bool shortCycle(int q)const{
  if(girth<=4)return false;
  auto [a,b,c]=inc[q];U pt[]={member[a],member[b],member[c]};
  for(int i=0;i<3;i++)if(pt[i])for(int j=i+1;j<3;j++)if(pt[j]){
   U l=pt[i],r=pt[j];for(int k=0;k<girth-3;k++){if(__builtin_popcountll(l)<__builtin_popcountll(r))l=step(l);else r=step(r);if(l&r)return true;}
  }return false;
 }
 void charge(int c){
  int bits=FULL & ~(unavailable[c]|reserved[c]);
  while(bits){int k=__builtin_ctz(bits);bits&=bits-1;
   for(auto [r,b]:ports[rows[c][k]]){
    if(!reserved[r])touched.push_back(r);
    reserved[r]|=b;
   }
  }
 }
 // XOR c with even neighboring row cuts until the sum contains no previously charged available qubit.
 bool cancel_charged(int c,int incoming,int depth){
  int bits=reserved[c]&~incoming;
  if(bits&&!depth)return false;
  if(cutRows.size()>120)return false;
  cutRows.push_back(c);
  while(bits){
   int k=__builtin_ctz(bits);bits&=bits-1;int q=rows[c][k];int b=1<<k;
   auto port=inc[q];int cl=c/p;int a=port[(cl+1)%3],z=port[(cl+2)%3];
   if(idx[a]<0 && !(reserved[a]&~b)){cutRows.push_back(a);continue;}
   if(idx[z]<0 && !(reserved[z]&~b)){cutRows.push_back(z);continue;}
   if(depth<=1)return false;
   auto restore=cutRows.size();
   if(idx[a]<0 && cancel_charged(a,b,depth-1))continue;cutRows.resize(restore);
   if(idx[z]<0 && cancel_charged(z,b,depth-1))continue;return false;
  }return true;
 }
 // Every disjoint odd parity equation costs one further qubit.
 bool impossible_by_packing(int left,int &pivot){
  int packed=0,score=999;int flags[3]={};allowed=FULL;
  for(int c:odd_checks){
   auto avail=FULL&~unavailable[c];int deg=__builtin_popcount(avail);if(!deg)return true;
   ++flags[c/p];
   if(deg<score){score=deg;pivot=c;}
  }
  // One qubit can repair at most one odd row of each class.
  if(max({flags[0],flags[1],flags[2]})>left)return true;
  // Odd rows in each color are disjoint. Crossing pairs can share at most one available qubit.
  int clashes=0,sz=odd_checks.size(); int shared[128]={};
  for(int i=0;i<sz;i++)for(int j=0;j<i;j++){int q=intersect[odd_checks[i]][odd_checks[j]];if(q!=65535&&!ban[q]){clashes++;if(sz<=128){shared[i]++;shared[j]++;}}}
  // Repairing h odd checks with one bit saves h-1 and contributes at least h-1 intersecting pairs.
  if(sz-clashes>left)return true;
  score=9999;
  for(int i=0;i<sz;i++){
   int c=odd_checks[i],v=16*__builtin_popcount(FULL&~unavailable[c])+(sz<=128?shared[i]:0);
   if(v<score){score=v;pivot=c;}
  }
  bool prune=false;
  for(int c:odd_checks)if(!reserved[c]){if(++packed>left){prune=true;break;}charge(c);}
  for(int depth=1;!prune && depth<=2;depth++)for(int c:odd_checks){
   cutRows.clear();if(!cancel_charged(c,0,depth))continue;
   if(++packed>left){prune=true;break;}
   for(int r:cutRows)charge(r);
  }
  if(!prune && packed==left){
   // A tight disjoint-cut packing forces every remaining bit into the union of the charged cuts.
   int best=99;
   for(int r:odd_checks){
    Mask mask=reserved[r]&~unavailable[r];int k=__builtin_popcount(mask);
    if(k<best){best=k;pivot=r;allowed=mask;}
   }
   if(!best)prune=true;
  }
  for(int r:touched)reserved[r]=0;touched.clear();return prune;
 }
 void grow(int left){
  nodes++;if(found.load(memory_order_relaxed))return;
  // A minimum logical has no proper nonempty closed subset.
  if(odd_checks.empty()){report(support);return;}
  int pivot=-1;
  if(int(odd_checks.size())>3*left||impossible_by_packing(left,pivot))return;
  Mask options=allowed&~unavailable[pivot],tried=0;
  while(options){int b=__builtin_ctz(options);options&=options-1;int q=rows[pivot][b];
   if(shortCycle(q))continue;
   add(q);grow(left-1);undo();forbid(q,1);tried|=1<<b;
  }
  while(tried){int b=__builtin_ctz(tried);tried&=tried-1;forbid(rows[pivot][b],-1);}
 }
 // Generate a shortest chordless polygon. Distances in the full graph can only underestimate the return length.
 void polygon(int head,int last,int first,const vector<unsigned char>&dist){
  int tail=support.back(),len=support.size();
  for(int c:inc[tail])if(c!=last)for(int q:rows[c]){
   if(q==tail||q==head||orbit_minimum[q]<head||ban[q]||len+max(1,(int)dist[q])>gmax)continue;
   bool close=false,bad=false;
   for(auto [r,b]:ports[q])if(c!=r && used[r]){
    if((used[r]&(1<<(head/p))) && rows[r][head/p]==head && __builtin_popcount(used[r])==1 && !close)close=true;
    else bad=true;
   }
   if(bad)continue;
   if(close){
    if(len+1<gmin||first>=q)continue;
    // Check-membership masks for girth pruning must be constructed for all seed qubits.
    auto seed=support;seed.push_back(q);while(!support.empty())undo();
    girth=(W<63)?seed.size():0;
    // A degree-d occupied check has d*(1+2+...+2^(floor(g/2)-1)) distinct variables in its girth tree.
    int tree=(1<<(seed.size()/2))-1;row_limit=min(12,2*(W/(2*tree)));
    for(int v:seed)add(v);
    seedCount++;grow(W-seed.size());
    while(!support.empty())undo();girth=0;row_limit=12;
    seed.pop_back();for(int v:seed)add(v);
   }else if(len+1<gmax){add(q);polygon(head,c,first,dist);undo();}
  }
 }
};
void geometry(){
 ports.resize(n);inStab.resize(n);neighbors.resize(n);
 intersect.assign(3*p,vector<unsigned short>(3*p,65535));
 for(int q=0;q<n;q++){int k=0;
  for(int i=0;i<3;i++){int c=inc[q][i];ports[q][i]={c,(Mask)(1<<(q/p))};
   for(int j=0;j<i;j++){int t=inc[q][j];if(intersect[c][t]!=65535)throw runtime_error("Tanner square");intersect[c][t]=intersect[t][c]=q;}
   for(int x:rows[c])if(x!=q)neighbors[q][k++]=x;
  }
 }
 // The family instance has no Tanner hexagon. Also support affine inputs which do have one.
 for(int r=0;r<3*p && minimumPolygon>3;r++)for(int q:rows[r])
  for(int t:inc[q])if(t!=r)for(int v:rows[t])if(v!=q)
   for(int u:inc[v])if(u!=r && u!=t && intersect[r][u]!=65535)minimumPolygon=3;
 gmin=minimumPolygon;
 for(int i=0;i<stabilizer_count;i++)for(int q:stabs[i])inStab[q].push_back(i);
}
// Try a regenerated minor first by running the same completion search on its erasure set.
// Failure only changes ordering, since the exhaustive polygon search follows.
bool replay_candidate(const char* filename) {
    if (!filename) return false;
    ifstream stream(filename);
    vector<char> eligible(n);
    vector<int> candidate;
    int q;
    while (stream >> q) {
        if (q < 0 || q >= n || eligible[q]) throw runtime_error("invalid candidate indices");
        eligible[q] = true;
        candidate.push_back(q);
    }
    if (candidate.empty() || int(candidate.size()) > W) return false;

    vector<int> shortest;
    for (int root : candidate) for (int a = 0; a < 3; ++a) {
        // Removing the root and joining two of its check neighbors gives a Tanner polygon.
        int start = inc[root][a];
        vector<int> parent(3*p,-1), parent_qubit(3*p,-1), queue{start};
        parent[start] = start;
        for (size_t i = 0; i < queue.size(); ++i) {
            int r = queue[i];
            for (int u : rows[r]) if (u != root && eligible[u]) {
                for (int t : inc[u]) if (parent[t] < 0) {
                    parent[t] = r;
                    parent_qubit[t] = u;
                    queue.push_back(t);
                }
            }
        }
        for (int b = a+1; b < 3; ++b) {
            int v = inc[root][b];
            if (parent[v] < 0) continue;
            vector<int> polygon{root};
            while (v != start) {
                polygon.push_back(parent_qubit[v]);
                v = parent[v];
            }
            if (shortest.empty() || polygon.size() < shortest.size()) shortest = polygon;
        }
    }
    if (shortest.empty()) return false;

    Grow worker;
    for (int i = 0; i < n; ++i) if (!eligible[i]) worker.forbid(i,1);
    worker.girth = W < 63 ? shortest.size() : 0;
    int tree = (1 << (shortest.size()/2)) - 1;
    worker.row_limit = min(12, 2*(W/(2*tree)));
    for (int u : shortest) {
        if (worker.ban[u]) return false;
        worker.add(u);
    }
    worker.grow(W-shortest.size());
    cerr << "candidate polygon " << shortest.size() << " completion nodes " << worker.nodes << "\n";
    return found;
}

int main(int argc,char**argv){
 if(argc<2)return 2;
 W=atoi(argv[1]);init();geometry();W=min(W,n);W-=W%2;
 for(int g=3;g<30;g++){
  long long s=(1LL<<(g/2))-1;
  if((g%2?1+3*s:2*s)>W)break;gmax=g;
 }
 // At 22, girth seven would give a cubic Moore graph. The trace contradiction is detailed in proof.md.
 if(W==22)gmax=min(6,gmax);
 if(argc>2)loJob=atoi(argv[2]);if(argc>3)hiJob=atoi(argv[3]);
 if(argc>4)gmin=atoi(argv[4]);if(argc>5)gmax=min(gmax,atoi(argv[5]));
 replay_candidate(getenv("POLYGON_CANDIDATE"));
 vector<int> roots;for(int q=0;q<n;q++)if(orbit_minimum[q]==q)roots.push_back(q);
 vector<vector<unsigned char>> distances(roots.size(),vector<unsigned char>(n,255));
 double tm=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<(int)roots.size();i++){auto &d=distances[i];int r=roots[i];vector<int>b{r};d[r]=0;
  for(size_t k=0;k<b.size();k++){int q=b[k];if(d[q]>gmax/2)continue;for(int t:neighbors[q])if(d[t]==255){d[t]=d[q]+1;b.push_back(t);}}
 }
 #pragma omp parallel
 {
  Grow t;
  #pragma omp for schedule(dynamic,1)
  for(int j=loJob;j<min(hiJob,(int)roots.size()*33);j++)if(!found && gmax>=gmin){
   int r=roots[j/33],q=neighbors[r][j%33];if(orbit_minimum[q]<r)continue;
   int row=inc[r][(j%33)/11];t.add(r);t.add(q);t.polygon(r,row,q,distances[j/33]);t.undo();t.undo();
  }
  visits+=t.nodes;seeds+=t.seedCount;
 }
 cerr<<"range "<<loJob<<" "<<min(hiJob,(int)roots.size()*33)<<" g "<<gmin<<".."<<gmax<<" seeds "<<seeds<<" nodes "<<visits<<" threads "<<omp_get_max_threads()<<" seconds "<<omp_get_wtime()-tm<<"\n";
 if(found){sort(answer.begin(),answer.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<answer.size()<<",\"support\":[";for(int i=0;i<(int)answer.size();i++)cout<<(i?",":"")<<answer[i];cout<<"]}\n";}
 else if(loJob==0&&hiJob>=int(roots.size())*33&&gmin==minimumPolygon&&argc<=5)cout<<"{\"status\":\"EXCLUDED\"}\n";
 else cout<<"{\"status\":\"RANGE_COMPLETE\"}\n";
}
