#ifndef MAXDEPTH
#define MAXDEPTH 4
#endif
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Triple=array<int,3>;
using Six=array<int,6>;
int n,mc,ms,moveCount,W,gmax;
vector<unsigned char> preferred;
vector<Six> rows,stab;
vector<Triple> col,ports;
vector<array<array<int,2>,6>> onward;
vector<vector<int>> neighbors;
vector<array<unsigned char,64>> blockRule;
vector<vector<pair<int,int>>> membership;
vector<int> stabHalf;
vector<vector<U>> echelon;

vector<vector<int>> seeds;
set<vector<int>> known;
atomic<bool> found{false};
vector<int> witness;
vector<vector<int>> translations;
vector<int> representative, toRepresentative;
atomic<unsigned long long> nodes{0}, jobs{0};
int specialHalf(int q){return q<n/2;}
void init(){
    cin>>n>>mc>>ms>>moveCount;rows.resize(mc);stab.resize(ms);col.resize(n);
    vector<int> deg(n);
    for(int i=0;i<mc;i++)for(int&q:rows[i]){cin>>q;col[q][deg[q]++]=i;}
    int words=(n+63)/64;echelon.resize(n);
    for(int i=0;i<ms;i++){
        vector<U> a(words);
        for(int&q:stab[i]){cin>>q;a[q/64]^=U(1)<<(q%64);}
        for(int j=0;j<n;j++)if(a[j/64]>>(j%64)&1){
            if(echelon[j].empty()){echelon[j]=a;break;}
            for(int k=j/64;k<words;k++)a[k]^=echelon[j][k];
        }
    }
    translations.assign(moveCount, vector<int>(n));
    representative.assign(n,n);
    toRepresentative.resize(n);
    for(int i=0;i<moveCount;i++)for(int q=0;q<n;q++){
        int &v=translations[i][q];cin>>v;
        if(v<representative[q]){
            representative[q]=v;
            toRepresentative[q]=i;
        }
    }
    membership.resize(n);blockRule.resize(ms);stabHalf.resize(ms);
    for(int i=0;i<ms;i++){
        for(int a=0;a<6;a++){int q=stab[i][a];membership[q].push_back({i,a});stabHalf[i]+=specialHalf(q);}
        for(int mask=0;mask<64;mask++){
            int bad=0;
            for(int j=0;j<6;j++)if(!(mask>>j&1)){
                int v=mask|(1<<j),k=__builtin_popcount(v),h=0;
                for(int t=0;t<6;t++)if(v>>t&1)h+=specialHalf(stab[i][t]);
                if(k>3||(k==3&&2*h>stabHalf[i]))bad|=1<<j;
            }
            blockRule[i][mask]=bad;
        }
    }
    ports.resize(n);onward.resize(mc);
    for(int q=0;q<n;q++){
        for(int j=0;j<3;j++){
            int c=col[q][j],b=find(rows[c].begin(),rows[c].end(),q)-rows[c].begin();
            ports[q][j]=8*c+b;
        }
        for(int j=0;j<3;j++)onward[col[q][j]][ports[q][j]%8]={ports[q][(j+1)%3],ports[q][(j+2)%3]};
    }
    neighbors.resize(n);
    for(int q=0;q<n;q++)for(int c:col[q])for(int u:rows[c])if(q!=u)neighbors[q].push_back(u);
}
bool nontrivial(const vector<int>&s){
    vector<U>x((n+63)/64);
    for(int q:s)x[q/64]|=U(1)<<(q%64);
    for(int j=0;j<n;j++)if(x[j/64]>>(j%64)&1){
        if(echelon[j].empty())return true;
        for(int k=j/64;k<int(x.size());k++)x[k]^=echelon[j][k];
    }
    return false;
}
void submit(const vector<int>&s){
    if(!nontrivial(s))return;
    #pragma omp critical
    if(!found){witness=s;found=true;}
}
vector<int> canonical(const vector<int>&p){
    int first=n;
    for(int q:p)first=min(first,representative[q]);
    vector<int> best;
    for(int q:p)if(representative[q]==first){
        // Each torus translation is free. An anchor fixes the unique move to its representative.
        const auto &perm=translations[toRepresentative[q]];
        vector<int> a;
        for(int v:p)a.push_back(perm[v]);
        sort(a.begin(),a.end());
        if(best.empty()||a<best)best=move(a);
    }
    return best;
}
// A shortest Tanner polygon is chordless, so every new vertex shares only its predecessor check, except when it closes the polygon.
void polygons(int root,vector<int>&p,vector<int>&counts,const vector<int>&dist,int lastCheck){
    int tail=p.back(),size=p.size();
    for(int c:col[tail])if(c!=lastCheck)for(int q:rows[c]){
        if(q==tail||q==root||representative[q]<root)continue;
        // The return arc must be at least the full-graph distance from q to the root.
        if(find(p.begin(),p.end(),q)!=p.end()||size+1+max(0,dist[q]-1)>gmax)continue;
        bool end=false,bad=false;
        for(int a:col[q])if(a!=c&&counts[a]){
            bool atRoot=find(col[root].begin(),col[root].end(),a)!=col[root].end();
            if(size<2||!atRoot||counts[a]!=1||end){bad=true;break;}
            end=true;
        }
        if(bad)continue;
        p.push_back(q);
        if(end){
            auto k=canonical(p);if(known.insert(k).second)seeds.push_back(move(k));
        }else if(size+1<gmax){
            for(int a:col[q])counts[a]++;
            polygons(root,p,counts,dist,c);
            for(int a:col[q])counts[a]--;
        }
        p.pop_back();
    }
}
void makeSeeds(){
    // Pair incidences at every occupied even check. The resulting simple cubic graph obeys the cubic Moore girth bound.
    for(int g=3;g<=n;g++){
        long long lb=g%2?1+3*((1LL<<(g/2))-1):2*((1LL<<(g/2))-1);
        if(lb>W)break;
        gmax=g;
    }
    if(gmax<3)return;
    for(int q=0;q<n;q++)if(representative[q]==q){
        vector<int>d(n,999),bfs{q};d[q]=0;
        for(size_t i=0;i<bfs.size();i++)for(int u:neighbors[bfs[i]])if(d[u]==999){d[u]=1+d[bfs[i]];bfs.push_back(u);}
        vector<int>p{q},cnt(mc);
        for(int a:col[q])cnt[a]=1;
        polygons(q,p,cnt,d,-1);
    }
}
// An optional, input-derived candidate changes ordering only. All roots and branches remain in the search.
void prioritize(const char* path){
    ifstream in(path);int q;vector<int> support;
    while(in>>q){if(q<0||q>=n)throw runtime_error("candidate index out of range");support.push_back(q);}
    if(support.empty())return;
    int shortest=n,chosen=-1;vector<unsigned char> mask(n);
    for(const auto &perm:translations){
        fill(mask.begin(),mask.end(),0);
        for(int u:support)mask[perm[u]]=1;
        for(int i=0;i<(int)seeds.size();i++)if((int)seeds[i].size()<shortest &&
            all_of(seeds[i].begin(),seeds[i].end(),[&](int v){return mask[v];})){
            shortest=seeds[i].size();chosen=i;preferred=mask;
        }
        if(shortest==3)break;
    }
    if(chosen>=0)swap(seeds[0],seeds[chosen]);
}
struct Tree{
    vector<int> s,odd,idx,ban,use;
    unsigned long long visits=0;
    unsigned long long mark=0;
    Tree():idx(mc,-1),ban(n),use(ms){}
    void flip(int c){
        if(idx[c]<0){idx[c]=odd.size();odd.push_back(c);}
        else{int p=idx[c],r=odd.back();odd[p]=r;idx[r]=p;odd.pop_back();idx[c]=-1;}
    }
    bool legal(int q)const{return ban[q]==0;}
    void change(int q){
        for(auto [i,j]:membership[q]){
            int old=use[i],next=old^(1<<j);use[i]=next;
            int before=blockRule[i][old],after=blockRule[i][next],diff=before^after;
            // A support majority in (weight,first-half weight) allows the stabilizer to shorten the ordered weight.
            while(diff){int h=__builtin_ctz(diff);diff&=diff-1;ban[stab[i][h]]+=(after>>h&1)?1:-1;}
        }
    }
    void add(int q){
        if(seedG>3){
            int i=s.size();U own=U(1)<<i,near=0;
            for(int c:col[q]){near|=members[c];members[c]|=own;}
            adj[i]=near;while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]|=own;}
        }
        ban[q]++;s.push_back(q);change(q);
        for(int c:col[q])flip(c);
    }
    void undo(){
        int q=s.back();s.pop_back();ban[q]--;change(q);
        if(seedG>3){
            int i=s.size();U own=U(1)<<i,near=adj[i];
            for(int c:col[q])members[c]^=own;
            while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]^=own;}
        }
        for(int c:col[q])flip(c);
    }
    // Port 8*c+j is incidence j of row c. Port 8*c+6 is the artificial incoming port at a cut root.
    // dirty marks allocated, individually admissible columns at each row. fail caches unsuccessful expansions for this node.
    vector<unsigned char> dirty=vector<unsigned char>(mc);
    vector<unsigned long long> fail=vector<unsigned long long>(8*mc);
    vector<unsigned long long> queried=vector<unsigned long long>(n);
    vector<unsigned char> cached=vector<unsigned char>(n);
    bool available(int q){
        if(!legal(q))return false;
        if(seedG<=3)return true;
        if(queried[q]!=mark){queried[q]=mark;cached[q]=!makesShortCycle(q);}
        return cached[q];
    }
    void allocate(int c){
        for(int j=0;j<6;j++)if(!(dirty[c]>>j&1)){
            int q=rows[c][j];if(!available(q))continue;
            for(int p:ports[q])dirty[p/8]|=1<<(p%8);
        }
    }
    // In the expansion tree every charged variable cancels between parent and child. All nonroot rows are even.
    bool clean(int p,int depth,int* list,int&count){
        int c=p/8, bits=dirty[c]&~(1<<(p%8));
        if(!bits){if(count>=150)return false;list[count++]=c;return true;}
        if(!depth||count>=150||fail[p]>=(mark<<4)+depth)return false;
        list[count++]=c;
        while(bits){
            int j=__builtin_ctz(bits);bits&=bits-1;
            auto [a,b]=onward[c][j];int da=dirty[a/8]&~(1<<(a%8)),db=dirty[b/8]&~(1<<(b%8));
            if(!da && idx[a/8]<0 && count<150){list[count++]=a/8;continue;}
            if(!db && idx[b/8]<0 && count<150){list[count++]=b/8;continue;}
            if(depth==1){fail[p]=max(fail[p],(mark<<4)+depth);return false;}
            if(__builtin_popcount((unsigned)da)>__builtin_popcount((unsigned)db))swap(a,b);
            int old=count;
            if(idx[a/8]<0&&clean(a,depth-1,list,count))continue;
            count=old;if(idx[b/8]<0&&clean(b,depth-1,list,count))continue;
            fail[p]=max(fail[p],(mark<<4)+depth);return false;
        }
        return true;
    }
    int bound(int left,int &pivot){
        ++mark;fill(dirty.begin(),dirty.end(),0);int lb=0,best=999;
        for(int c:odd){
            int avail=0,common=0;
            for(int q:rows[c])if(available(q)){
                avail++;for(int a:col[q])common+=(a!=c&&idx[a]>=0);
            }
            if(!avail)return left+1;
            int value=avail*8+common;if(value<best){best=value;pivot=c;}
            if(!dirty[c]){
                if(++lb>left)return lb;
                allocate(c);
            }
        }
        // Each successful parity cut requires a separate remaining qubit. Charging a superset only weakens subsequent cuts.
        for(int depth=1;depth<=MAXDEPTH;depth++){
            if(lb+int(odd.size())*(MAXDEPTH-depth+1)<=left)break;
            for(int c:odd){
                int list[152],count=0;
                if(!clean(c*8+6,depth,list,count))continue;
                if(++lb>left)return lb;
                for(int i=0;i<count;i++)allocate(list[i]);
            }
        }
        return lb;
    }
    int seedG=0;
    vector<U> members=vector<U>(mc),adj=vector<U>(max(1,W+1));
    U zone(U bits)const{
        U out=bits;while(bits){int i=__builtin_ctzll(bits);bits&=bits-1;out|=adj[i];}return out;
    }
    bool makesShortCycle(int q)const{
        if(seedG<=3)return false;
        auto [i,j,k]=col[q];U part[3]={members[i],members[j],members[k]};
        for(int a=0;a<3;a++)if(part[a])for(int b=a+1;b<3;b++)if(part[b]){
            // If the two old neighbors are at distance e, the new qubit forms a cycle on e+2 qubits.
            U from=part[a],to=part[b];int limit=seedG-3;
            for(int d=0;d<limit;d++){
                if(__builtin_popcountll(from)<__builtin_popcountll(to))from=zone(from);else to=zone(to);
                if(from&to)return true;
            }
        }
        return false;
    }
    int split=0;
    void grow(){
        visits++;
        if(found)return;
        // A proper undetectable subset of a minimum logical is either logical itself or removable as a stabilizer.
        if(odd.empty()){submit(s);return;}
        int left=W-s.size(),pivot=-1;
        // Each added qubit can cancel at most its three incident odd checks.
        if(int(odd.size())>3*left||bound(left,pivot)>left)return;
        // Partition the completions by their first available qubit at the frontier check of the embedded polygon.
        int tried[6],nt=0;
        Six candidates=rows[pivot];
        if(!preferred.empty())stable_partition(candidates.begin(),candidates.end(),[](int q){return preferred[q];});
        for(int q:candidates)if(legal(q)&&!makesShortCycle(q)){
            add(q);
            if(split && int(s.size())==split){
                Tree* child=new Tree(*this);child->split=0;child->visits=0;
                #pragma omp task firstprivate(child)
                {child->grow();nodes+=child->visits;delete child;}
            }else grow();
            undo();ban[q]++;tried[nt++]=q;
        }
        while(nt)ban[tried[--nt]]--;
    }
};
int main(int argc,char**argv){
    if(argc<2)return 2; W=atoi(argv[1]); init();W=max(0,min(W,n));W-=W%2;makeSeeds();if(argc>2)prioritize(argv[2]);
    cerr<<"Moore maximum polygon "<<gmax<<" polygon orbits "<<seeds.size()<<"\n";
    #pragma omp parallel
    {
        Tree t;
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<seeds.size();i++)if(!found){
            bool ok=true;t.seedG=W<63?seeds[i].size():0;
            for(int q:seeds[i]){if(!t.legal(q)){ok=false;break;}t.add(q);}
            if(ok){jobs++;t.split=(preferred.empty() && W>=22 && seeds[i].size()<=5)?8:0;t.grow();}
            while(!t.s.empty())t.undo();
        }
        nodes+=t.visits;
    }
    cerr<<"seeds admitted "<<jobs<<" nodes "<<nodes<<" cores "<<omp_get_max_threads()<<"\n";
    if(found){
        sort(witness.begin(),witness.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
        for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";
    }else cout<<"{\"status\":\"EXCLUDED\"}\n";
}
