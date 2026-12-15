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
// Test all combinations of local stabilizers meeting the proposed polygon in two or more positions.
// A strictly smaller (weight, first-block weight, fibre priority) of the seed also improves every extension.
struct Overlap {int other,point,back;};
vector<vector<Overlap>> stabNbr;
void pairInit(){
    stabNbr.resize(ms);
    for(int q=0;q<n;q++)for(auto [a,at]:membership[q])for(auto [b,bt]:membership[q])if(a!=b)stabNbr[a].push_back({b,q,0});
    for(int a=0;a<ms;a++)for(auto &e:stabNbr[a]){
        auto &z=stabNbr[e.other];
        e.back=find_if(z.begin(),z.end(),[&](auto f){return f.other==a;})-z.begin();
    }
}
int64_t priorityQ(int q){
    uint32_t x=q/64+17;x^=x>>16;x*=0x85ebca6bU;x^=x>>13;x*=0xc2b2ae35U;x^=x>>16;
    return x>>3;
}
bool localMinimum(const vector<int>& P,vector<vector<int>>& alts){
    vector<int> ss;
    for(int q:P)for(auto [s,j]:membership[q])ss.push_back(s);
    sort(ss.begin(),ss.end());vector<int> rows;
    for(int i=0,j;i<ss.size();i=j){
        for(j=i+1;j<ss.size()&&ss[j]==ss[i];++j){}
        if(j-i>=2)rows.push_back(ss[i]);
    }
    if(rows.size()>13)return true;
    vector<int> qs=P;
    for(int r:rows)for(int q:stab[r])qs.push_back(q);
    sort(qs.begin(),qs.end());qs.erase(unique(qs.begin(),qs.end()),qs.end());
    if(qs.size()>64)return true;
    auto bit=[&](int q){return U(1)<<(lower_bound(qs.begin(),qs.end(),q)-qs.begin());};
    U v=0,half=0;
    for(int q:P)v|=bit(q);
    for(int q:qs)if(specialHalf(q))half|=bit(q);
    U init=v;vector<U> masks;
    for(int r:rows){U h=0;for(int q:stab[r])h|=bit(q);masks.push_back(h);}
    int hi=__builtin_popcountll(v&half);int64_t pi=0;
    for(int q:P)pi+=priorityQ(q);
    for(int i=1;i<(1<<rows.size());i++){
        v^=masks[__builtin_ctz(i)];int w=__builtin_popcountll(v);if(w<P.size())return false;
        if(w!=P.size())continue;
        int h=__builtin_popcountll(v&half);if(h<hi)return false;if(h!=hi)continue;
        int64_t sum=0;for(U b=v;b;b&=b-1)sum+=priorityQ(qs[__builtin_ctzll(b)]);
        if(v==init)continue;
        vector<int> alt;for(U b=v;b;b&=b-1)alt.push_back(qs[__builtin_ctzll(b)]);
        // If the complement itself has a short cycle, it has girth at most that of the designated polygon.
        vector<int> verts=alt,used;
        for(int q:verts)for(int c:col[q])used.push_back(c);
        sort(used.begin(),used.end());used.erase(unique(used.begin(),used.end()),used.end());
        vector<int> dsu(verts.size()+used.size());iota(dsu.begin(),dsu.end(),0);
        auto rep=[&](int i){while(dsu[i]!=i)i=dsu[i];return i;};
        bool cyclic=false;
        for(int j=0;j<verts.size();j++)for(int c:col[verts[j]]){
           int h=verts.size()+int(lower_bound(used.begin(),used.end(),c)-used.begin());
           int a=rep(j),b=rep(h);if(a==b)cyclic=true;else dsu[a]=b;
        }
        if(cyclic && sum<pi)return false;
        if(alts.size()<4)alts.push_back(move(alt));
    }
    return true;
}
struct Tree{
    vector<int> saturated,satidx=vector<int>(ms,-1);
    vector<unsigned short> nearMask=vector<unsigned short>(ms);
    vector<unsigned char> inSupport=vector<unsigned char>(n),diffBits=vector<unsigned char>(n),chainRows=vector<unsigned char>(ms);
    bool pathImproves(int r,int parent,int depth,int gain,int wg){
        chainRows[r]=1;
        for(int q:stab[r]){
            int delta=(inSupport[q]?1:-1)*(diffBits[q]?-1:1);
            diffBits[q]^=1;gain+=delta;wg+=specialHalf(q)*delta;
        }
        bool bad=(gain>0 || (gain==0&&wg>0));
        // Adding neighboring checks along an unselected shared position often improves a neutral flip.
        if(!bad && depth && gain>=-2){
            for(int bits=nearMask[r];bits && !bad;bits&=bits-1){
                auto e=stabNbr[r][__builtin_ctz(bits)];
                if(!chainRows[e.other] && !inSupport[e.point])bad=pathImproves(e.other,r,depth-1,gain,wg);
            }
        }
        chainRows[r]=0;for(int q:stab[r])diffBits[q]^=1;
        return bad;
    }
    bool chainImproves(){
        for(int r:saturated)if(nearMask[r] && pathImproves(r,-1,5,0,0))return true;
        return false;
    }
    vector<int> s,odd,idx,ban,use;
    unsigned long long visits=0;
    unsigned long long mark=0;
    Tree():idx(mc,-1),ban(n),use(ms){}
    void flip(int c){
        if(idx[c]<0){idx[c]=odd.size();odd.push_back(c);}
        else{int p=idx[c],r=odd.back();odd[p]=r;idx[r]=p;odd.pop_back();idx[c]=-1;}
    }
    vector<Tree*> mirrors;
    bool legal(int q)const{
        if(ban[q])return false;
        for(Tree* t:mirrors)if(t->ban[q])return false;
        return true;
    }
    void change(int q){
        for(auto [i,j]:membership[q]){
            int old=use[i],next=old^(1<<j);use[i]=next;
            int wo=__builtin_popcount((unsigned)old),wn=__builtin_popcount((unsigned)next);
            if((wo>=2)!=(wn>=2))for(auto e:stabNbr[i])nearMask[e.other]^=1<<e.back;
            if(wo==3){int j=satidx[i],back=saturated.back();saturated[j]=back;satidx[back]=j;saturated.pop_back();satidx[i]=-1;}
            if(wn==3){satidx[i]=saturated.size();saturated.push_back(i);}
            int before=blockRule[i][old],after=blockRule[i][next],diff=before^after;
            // A support majority in (weight,first-half weight) allows the stabilizer to shorten the ordered weight.
            while(diff){int h=__builtin_ctz(diff);diff&=diff-1;ban[stab[i][h]]+=(after>>h&1)?1:-1;}
        }
    }
    void addBase(int q){
        if(seedG>3){
            int i=s.size();U own=U(1)<<i,near=0;
            for(int c:col[q]){near|=members[c];members[c]|=own;}
            adj[i]=near;while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]|=own;}
        }
        ban[q]++;s.push_back(q);inSupport[q]=1;change(q);
        for(int c:col[q])flip(c);
    }
    void undoBase(){
        int q=s.back();s.pop_back();ban[q]--;inSupport[q]=0;change(q);
        if(seedG>3){
            int i=s.size();U own=U(1)<<i,near=adj[i];
            for(int c:col[q])members[c]^=own;
            while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]^=own;}
        }
        for(int c:col[q])flip(c);
    }
    void add(int q){addBase(q);for(Tree* t:mirrors)t->addBase(q);}
    void undo(){undoBase();for(Tree* t:mirrors)t->undoBase();}
    // Port 8*c+j is incidence j of row c. Port 8*c+6 is the artificial incoming port at a cut root.
    // dirty marks allocated, individually admissible columns at each row. fail caches unsuccessful expansions for this node.
    vector<unsigned char> dirty=vector<unsigned char>(mc);
    vector<unsigned long long> fail=vector<unsigned long long>(8*mc);
    vector<unsigned long long> queried=vector<unsigned long long>(n);
    vector<unsigned char> cached=vector<unsigned char>(n);
    bool available(int q){
        if(!legal(q))return false;
        if(seedG<=3)return true;
        if(queried[q]!=mark){queried[q]=mark;cached[q]=!makesShortCycle(q)&&pairAllowed(q);}
        return cached[q];
    }
    vector<int> changedDirty;
    bool pairAllowed(int q)const {
        // Two intersecting weight-six stabilizers have a weight-ten sum. Its strict majority cannot be selected.
        for(auto [a,ai]:membership[q]){
            int ua=__builtin_popcount((unsigned)use[a])+1;if(ua<2)continue;
            for(int bits=nearMask[a];bits;bits&=bits-1){
                auto [b,p,back]=stabNbr[a][__builtin_ctz(bits)];
                if(p==q||inSupport[p])continue;
                int ub=__builtin_popcount((unsigned)use[b]);if(ua+ub<5)continue;
                if(ua+ub>5)return false;
                int half=stabHalf[a]+stabHalf[b]-2*specialHalf(p),selected=specialHalf(q);
                for(int k=0;k<6;k++)selected+=((use[a]>>k)&1)*specialHalf(stab[a][k])+((use[b]>>k)&1)*specialHalf(stab[b][k]);
                if(2*selected>half)return false;
            }
        }
        return true;
    }
    void allocate(int c){
        for(int j=0;j<6;j++)if(!(dirty[c]>>j&1)){
            int q=rows[c][j];if(!available(q))continue;
            for(int p:ports[q]){if(!dirty[p/8]) changedDirty.push_back(p/8);dirty[p/8]|=1<<(p%8);}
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
        ++mark;for(int c:changedDirty)dirty[c]=0;changedDirty.clear();int lb=0,best=999;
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
        if(makesLocalShortCycle(q))return true;
        for(Tree* t:mirrors)if(t->makesLocalShortCycle(q))return true;
        return false;
    }
    bool makesLocalShortCycle(int q)const{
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
        if(int(odd.size())>3*left||bound(left,pivot)>left||chainImproves())return;
        // Partition the completions by their first available qubit at the frontier check of the embedded polygon.
        int tried[6],nt=0;
        Six candidates=rows[pivot];
        if(!preferred.empty())stable_partition(candidates.begin(),candidates.end(),[](int q){return preferred[q];});
        for(int q:candidates)if(legal(q)&&!makesShortCycle(q)&&pairAllowed(q)){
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

#include "moore.hpp"
atomic<long long> stats[64][64], jobsper[64][64];
atomic<long long> mooreCalls{0},mooreCuts{0};
int main(int argc,char**argv){
    if(argc<2)return 2; W=atoi(argv[1]); init();pairInit();W=max(0,min(W,n));W-=W%2;makeSeeds();if(argc>2)prioritize(argv[2]);
    cerr<<"Moore maximum polygon "<<gmax<<" polygon orbits "<<seeds.size()<<"\n";
    #pragma omp parallel
    {
        Tree t;vector<unique_ptr<Tree>> spare;
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<seeds.size();i++)if(!found){
            bool ok=true;t.seedG=W<63?seeds[i].size():0;
            vector<vector<int>> alts;if(!localMinimum(seeds[i],alts))continue;
            for(int q:seeds[i]){if(!t.legal(q)){ok=false;break;}t.add(q);}
            if(ok){
                // Among minimum (weight,U-weight) representatives use one of least attainable girth.
                // Every equal-weight, equal-U replacement has at least this girth; all share the same future bits.
                for(int k=0;k<alts.size();k++){
                    if(k>=spare.size())spare.push_back(make_unique<Tree>());
                    auto* b=spare[k].get();b->seedG=t.seedG;
                    for(int q:alts[k]){
                        if(!b->legal(q)||b->makesShortCycle(q)){ok=false;break;}
                        b->addBase(q);
                    }
                    t.mirrors.push_back(b);
                    if(!ok)break;
                }
                bool cut=!ok;
                int pivot=0;
                if(!cut && !t.odd.empty() && t.bound(W-t.s.size(),pivot)>W-t.s.size())cut=true;
                if(!cut && W>=40 && W<63 && t.seedG>=6){
                    mooreCalls++;
                    int r=1;while(t.seedG*(1<<r)<=W)++r;
                    for(;r<=(t.seedG+1)/2&&!cut;++r){
                        Moore bounder(seeds[i],t);bounder.R=r;
                        cut=bounder.lower(W,r<=3?15:30)>W;
                    }
                }
                if(cut){mooreCuts++;}else{jobs++;t.split=0;auto pre=t.visits;t.grow();int j=count_if(seeds[i].begin(),seeds[i].end(),specialHalf);stats[seeds[i].size()][j]+=t.visits-pre;jobsper[seeds[i].size()][j]++;}
            }
            for(auto* b:t.mirrors)while(!b->s.empty())b->undoBase();
            t.mirrors.clear();while(!t.s.empty())t.undo();
        }
        nodes+=t.visits;
    }
    cerr<<"seeds admitted "<<jobs<<" nodes "<<nodes<<" cores "<<omp_get_max_threads()<<"\n";
    cerr<<"Moore trees "<<mooreCalls<<" cuts "<<mooreCuts<<endl;
    for(int i=0;i<16;i++)for(int j=0;j<=i;j++)if(stats[i][j])cerr<<i<<"/"<<j<<" jobs="<<jobsper[i][j]<<" nodes="<<stats[i][j]<<"\n";
    if(found){
        sort(witness.begin(),witness.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
        for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";
    }else cout<<"{\"status\":\"EXCLUDED\"}\n";
}
