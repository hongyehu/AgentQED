#ifndef MAXDEPTH
#define MAXDEPTH 4
#endif
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Four=array<int,4>;
using Ten=array<int,10>;
int n,mc,ms,m,W,cyclic,gmax;
vector<unsigned char> preferred;
vector<Ten> rows,stab;
vector<Four> col,ports;
vector<array<array<int,3>,10>> onward;
vector<vector<int>> neighbors;
vector<array<unsigned short,1024>> blockRule;
vector<vector<pair<int,int>>> membership;
vector<int> stabHalf;
vector<vector<U>> echelon;

vector<vector<int>> seeds;
set<vector<int>> known;
atomic<bool> found{false};
vector<int> witness;
atomic<unsigned long long> nodes{0}, jobs{0};
int specialHalf(int q){return q<n/2;}
void init(){
    cin>>n>>mc>>ms>>m>>cyclic;rows.resize(mc);stab.resize(ms);col.resize(n);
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
    membership.resize(n);blockRule.resize(ms);stabHalf.resize(ms);
    for(int i=0;i<ms;i++){
        for(int a=0;a<10;a++){int q=stab[i][a];membership[q].push_back({i,a});stabHalf[i]+=specialHalf(q);}
        for(int mask=0;mask<1024;mask++){
            int bad=0;
            for(int j=0;j<10;j++)if(!(mask>>j&1)){
                int v=mask|(1<<j),k=__builtin_popcount(v),h=0;
                for(int t=0;t<10;t++)if(v>>t&1)h+=specialHalf(stab[i][t]);
                if(k>5||(k==5&&2*h>stabHalf[i]))bad|=1<<j;
            }
            blockRule[i][mask]=bad;
        }
    }
    ports.resize(n);onward.resize(mc);
    for(int q=0;q<n;q++){
        for(int j=0;j<4;j++){
            int c=col[q][j],b=find(rows[c].begin(),rows[c].end(),q)-rows[c].begin();
            ports[q][j]=16*c+b;
        }
        for(int j=0;j<4;j++)onward[col[q][j]][ports[q][j]%16]={ports[q][(j+1)%4],ports[q][(j+2)%4],ports[q][(j+3)%4]};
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
    vector<int> best;int f=n;
    for(int q:p)f=min(f,q/m);
    for(int q:p)if(!cyclic||q/m==f){
        vector<int>a=p;
        if(cyclic)for(int &v:a)v=v/m*m+(v%m-q%m+m)%m;
        sort(a.begin(),a.end());if(best.empty()||a<best)best=a;
        if(!cyclic)break;
    }
    return best;
}
// A shortest Tanner polygon is chordless, so every new vertex shares only its predecessor check, except when it closes the polygon.
void polygons(int root,vector<int>&p,vector<int>&counts,const vector<int>&dist,int lastCheck){
    int tail=p.back(),size=p.size();
    for(int c:col[tail])if(c!=lastCheck)for(int q:rows[c]){
        if(q==tail||q==root||(cyclic?q/m<root/m:q<root))continue;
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
    // Pair incidences at every occupied even check. The resulting simple 4-regular graph obeys the degree-four Moore girth bound.
    for(int g=3;g<=n;g++){
        long long lb=g%2?1+2*((long long)pow(3,g/2)-1):((long long)pow(3,g/2)-1);
        if(lb>W)break;
        gmax=g;
    }
    if(gmax<3)return;
    for(int q=0;q<n;q++)if(!cyclic||q%m==0){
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
    for(int shift=0;shift<(cyclic?m:1);shift++){
        fill(mask.begin(),mask.end(),0);
        for(int u:support)mask[(u/m)*m+(u%m+shift)%m]=1;
        for(int i=0;i<(int)seeds.size();i++)if((int)seeds[i].size()<shortest &&
            all_of(seeds[i].begin(),seeds[i].end(),[&](int v){return mask[v];})){
            shortest=seeds[i].size();chosen=i;preferred=mask;
        }
        if(shortest==3)break;
    }
    if(chosen>=0)swap(seeds[0],seeds[chosen]);
}
struct Tree{
    vector<int> s,odd,idx,ban,use;array<int,4> classOdd{};
    unsigned long long visits=0;
    unsigned long long mark=0;
    Tree():idx(mc,-1),ban(n),use(ms){}
    void flip(int c){
        if(idx[c]<0){classOdd[c/(mc/4)]++;idx[c]=odd.size();odd.push_back(c);}
        else{classOdd[c/(mc/4)]--;int p=idx[c],r=odd.back();odd[p]=r;idx[r]=p;odd.pop_back();idx[c]=-1;}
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
    // Port 16*c+j is incidence j of row c. Port 16*c+10 is the artificial incoming port at a cut root.
    // dirty marks allocated, individually admissible columns at each row. fail caches unsuccessful expansions for this node.
    vector<unsigned short> dirty=vector<unsigned short>(mc);
    vector<unsigned long long> fail=vector<unsigned long long>(16*mc);
    vector<unsigned long long> queried=vector<unsigned long long>(n);
    vector<unsigned char> cached=vector<unsigned char>(n);
    bool available(int q){
        if(!legal(q))return false;
        if(seedG<=3)return true;
        if(queried[q]!=mark){queried[q]=mark;cached[q]=!makesShortCycle(q);}
        return cached[q];
    }
    void allocate(int c){
        for(int j=0;j<10;j++)if(!(dirty[c]>>j&1)){
            int q=rows[c][j];if(!available(q))continue;
            for(int p:ports[q])dirty[p/16]|=1<<(p%16);
        }
    }
    // In the expansion tree every charged variable cancels between parent and child. All nonroot rows are even.
    bool clean(int p,int depth,int* list,int&count){
        int c=p/16, bits=dirty[c]&~(1<<(p%16));
        if(!bits){if(count>=150)return false;list[count++]=c;return true;}
        if(!depth||count>=150||fail[p]>=(mark<<4)+depth)return false;
        list[count++]=c;
        while(bits){
            int j=__builtin_ctz(bits);bits&=bits-1;
            auto next=onward[c][j];bool done=false;
            for(int a:next)if(idx[a/16]<0 && !(dirty[a/16]&~(1<<(a%16))) && count<150){
                list[count++]=a/16;done=true;break;
            }
            if(done)continue;
            int old=count;
            if(depth>1)for(int a:next)if(idx[a/16]<0){
                count=old;if(clean(a,depth-1,list,count)){done=true;break;}
            }
            if(done)continue;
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
                if(!clean(c*16+10,depth,list,count))continue;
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
        auto [i,j,k,l]=col[q];U part[4]={members[i],members[j],members[k],members[l]};
        for(int a=0;a<4;a++)if(part[a])for(int b=a+1;b<4;b++)if(part[b]){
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
        // Each added qubit can cancel at most its four incident odd checks.
        if(*max_element(classOdd.begin(),classOdd.end())>left||bound(left,pivot)>left)return;
        // Partition the completions by their first available qubit at the frontier check of the embedded polygon.
        int tried[10],nt=0;
        Ten candidates=rows[pivot];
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
