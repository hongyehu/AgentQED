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
struct Triangle{int v,w,rank;};
vector<vector<Triangle>> triangles;
void indexTriangles(){
    map<vector<int>,int> id;
    for(int i=0;i<(int)seeds.size();i++)if(seeds[i].size()==3)id[seeds[i]]=i;
    triangles.resize(n);
    for(auto &entry:id)for(int t=0;t<(cyclic?m:1);t++){
        int a[3];
        for(int k=0;k<3;k++){int q=entry.first[k];a[k]=q/m*m+(q%m+t)%m;}
        for(int k=0;k<3;k++)triangles[a[k]].push_back({short(a[(k+1)%3]),short(a[(k+2)%3]),entry.second});
    }
}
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
int guideRoot=-1;
void prioritize(const char *path){
    ifstream file(path);vector<int> support;int q;
    while(file>>q){if(q<0||q>=n)throw runtime_error("bad candidate coordinate");support.push_back(q);}
    pair<int,int> best={INT_MAX,INT_MAX};vector<unsigned char> active(n);
    for(int t=0;t<(cyclic?m:1);t++){
        fill(active.begin(),active.end(),0);
        for(int v:support)active[v/m*m+(v%m+t)%m]=1;
        for(int i=0;i<int(seeds.size());i++){
            pair<int,int> key={int(seeds[i].size()),i};if(key>=best)continue;
            if(all_of(seeds[i].begin(),seeds[i].end(),[&](int v){return active[v];})){
                best=key;guideRoot=i;preferred=active;
            }
        }
    }
}
constexpr int NN=2048,MM=1024,WW=(NN+63)/64;
U randomLabel[MM];
struct Tree{
    vector<int> s;
    int seedG=0,seedID=-1;
    unsigned long long visits=0;
    short ban[NN]{},hit[NN]{},idx[MM],odd[MM],nodd=0,counts[4]{};
    unsigned short allowed[MM], overlap[MM]{},dirty[MM];
    U eligible[WW],multi[WW]{},triple[WW]{};
    bool selected[NN]{};
    U members[MM]{},adj[65]{};
    int split=0;
    Tree(){
        fill(idx,idx+mc,-1);fill(allowed,allowed+mc,1023);fill(eligible,eligible+WW,~U(0));
    }
    void block(int q,int delta){
        short old=ban[q];ban[q]+=delta;
        if((old==0) != (ban[q]==0)){
            for(int p:ports[q])allowed[p/16]^=1<<(p%16);
            eligible[q/64]^=U(1)<<(q%64);
        }
    }
    void change(int q,int delta){
        for(auto [i,j]:membership[q]){
            int old=overlap[i],next=old^(1<<j);overlap[i]=next;
            int before=blockRule[i][old],after=blockRule[i][next],diff=before^after;
            // Absent qubits that would violate minimum (total weight, first-half weight) are forbidden.
            while(diff){int h=__builtin_ctz(diff);diff&=diff-1;block(stab[i][h],(after>>h&1)?1:-1);}
        }
        if(seedG>=3)for(const auto& t:triangles[q])if(seedG>3||t.rank<seedID){
            if(selected[t.v])block(t.w,delta);
            if(selected[t.w])block(t.v,delta);
        }
    }
    void flip(int c){
        int delta;
        if(idx[c]<0){delta=1;idx[c]=nodd;odd[nodd++]=c;}
        else{delta=-1;int p=idx[c],r=odd[--nodd];odd[p]=r;idx[r]=p;idx[c]=-1;}
        counts[c/(mc/4)]+=delta;
        for(int q:rows[c]){
            int h=hit[q];hit[q]+=delta;int maxh=max(h,int(hit[q]));
            if(maxh==2)multi[q/64]^=U(1)<<(q%64);
            if(maxh==3)triple[q/64]^=U(1)<<(q%64);
        }
    }
    void add(int q){
        if(seedG>=5){
            int i=s.size();U own=U(1)<<i,near=0;
            for(int c:col[q]){near|=members[c];members[c]|=own;}
            adj[i]=near;while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]|=own;}
        }
        change(q,1);selected[q]=true;block(q,1);s.push_back(q);
        for(int c:col[q])flip(c);
    }
    void undo(){
        int q=s.back();s.pop_back();selected[q]=false;block(q,-1);change(q,-1);
        if(seedG>=5){
            int i=s.size();U own=U(1)<<i,near=adj[i];for(int c:col[q])members[c]^=own;
            while(near){int j=__builtin_ctzll(near);near&=near-1;adj[j]^=own;}
        }
        for(int c:col[q])flip(c);
    }
    U zone(U a)const{U x=a;while(a){int i=__builtin_ctzll(a);a&=a-1;x|=adj[i];}return x;}
    bool shortCycle(int q)const{
        if(seedG<5)return false;
        auto a=col[q];for(int i=0;i<4;i++)if(members[a[i]])for(int j=0;j<i;j++)if(members[a[j]]){
            U v=members[a[i]],u=members[a[j]];
            for(int d=0;d<seedG-3;d++){
                if(__builtin_popcountll(v)<__builtin_popcountll(u))v=zone(v);else u=zone(u);
                if(v&u)return true;
            }
        }
        return false;
    }
    void allocate(int c){
        int bits=allowed[c]&~dirty[c];
        while(bits){
            int j=__builtin_ctz(bits);bits&=bits-1;
            for(int p:ports[rows[c][j]])dirty[p/16]|=1<<(p%16);
        }
    }
    bool clean(int p,int depth,int *list,int& count){
        int c=p/16, bits=dirty[c]&~(1<<(p%16));if(count>=100)return false;
        list[count++]=c;
        while(bits){
            int j=__builtin_ctz(bits);bits&=bits-1;auto next=onward[c][j];bool done=false;
            for(int a:next)if(idx[a/16]<0 && !(dirty[a/16]&~(1<<(a%16))) && count<100){
                list[count++]=a/16;done=true;break;
            }
            if(done)continue;if(depth<=1)return false;
            int base=count;
            for(int a:next)if(idx[a/16]<0){
                count=base;
                if(clean(a,depth-1,list,count)){done=true;break;}
            }
            if(!done)return false;
        }
        return true;
    }
    // Every successful odd cut is disjoint from earlier cuts on the remaining admissible variables.
    // Solve on the already charged (erased) columns by degree-one parity propagation.
    // A conflicting zero row is an odd XOR of checks supported only on uncharged admissible columns.
    int erasureCut(bool allocateCut){
        unsigned short live[MM];unsigned char rhs[MM]={};
        int queue[2*MM],nq=0,at=0,which[NN],assigned[NN],np=0;
        memcpy(live,dirty,sizeof(live[0])*mc);for(int i=0;i<nodd;i++)rhs[odd[i]]=1;
        for(int i=0;i<mc;i++)if(live[i] && !(live[i]&(live[i]-1)))queue[nq++]=i;
        int conflict=-1;
        for(int i=0;i<nodd;i++)if(!live[odd[i]]){conflict=odd[i];break;}
        while(at<nq && conflict<0){
            int c=queue[at++],msk=live[c];if(!msk)continue;
            int q=rows[c][__builtin_ctz(msk)],one=rhs[c];which[q]=c;assigned[np++]=q;
            for(int p:ports[q]){
                int v=p/16;rhs[v]^=one;live[v]^=1<<(p%16);
                if(!(live[v]&(live[v]-1))){
                    if(live[v])queue[nq++]=v;
                    else if(rhs[v])conflict=v;
                }
            }
        }
        if(conflict<0)return 0;
        if(!allocateCut)return 1;
        // Reverse the elimination to obtain the exact odd cut. Blocked columns need no charge.
        U support[WW]={};
        auto sumRow=[&](int c){for(int q:rows[c])support[q/64]^=U(1)<<(q%64);};
        sumRow(conflict);
        for(int i=np-1;i>=0;i--){int q=assigned[i];if(support[q/64]>>(q%64)&1)sumRow(which[q]);}
        int weight=0;
        for(int i=0;i<(n+63)/64;i++){
            U word=support[i]&eligible[i];
            while(word){int q=i*64+__builtin_ctzll(word);word&=word-1;weight++;
                for(int p:ports[q])dirty[p/16]|=1<<(p%16);
            }
        }
        return weight?1:10000;
    }

    // Assign row labels annihilating all charged columns. Any correction must reproduce the residual hash using at most e uncharged qubits.
    bool fewExtra(int e){
        unsigned short live[MM];short queue[MM],which[NN],order[NN];int nq=0,head=0,np=0;
        U label[MM];memcpy(live,dirty,mc*2);
        for(int c=0;c<mc;c++)if(live[c] && !(live[c]&(live[c]-1)))queue[nq++]=c;
        while(head<nq){
            int c=queue[head++];int bits=live[c];if(!bits)continue;
            int q=rows[c][__builtin_ctz(bits)];which[np]=c;order[np++]=q;
            for(int p:ports[q]){
                int a=p/16;int newMask=(live[a]^=1<<(p%16));
                if(newMask && !(newMask&(newMask-1)))queue[nq++]=a;
            }
        }
        for(int c=0;c<mc;c++)label[c]=live[c]?0:randomLabel[c];
        for(int i=np-1;i>=0;i--){int c=which[i],q=order[i];auto a=col[q];
            label[c]^=label[a[0]]^label[a[1]]^label[a[2]]^label[a[3]];
        }
        U target=0;for(int i=0;i<nodd;i++)target^=label[odd[i]];if(!target)return true;
        if(!e)return false;
        U table[4096]={}; // Using only the hash-index bit for lookup makes collisions conservative.
        U bloom[64]={};
        for(int q=0;q<n;q++)if(!ban[q]){
            auto a=col[q];U x=label[a[0]]^label[a[1]]^label[a[2]]^label[a[3]];
            if(x==target)return true;
            if(e==2 && x){
                U y=x^target;int j=y&4095;
                if(bloom[j/64]>>(j%64)&1){
                    int k=j;
                    while(table[k]){if(table[k]==y)return true;k=(k+1)&4095;}
                }
                j=x&4095;bloom[j/64]|=U(1)<<(j%64);while(table[j]&&table[j]!=x)j=(j+1)&4095;table[j]=x;
            }
        }
        return false;
    }

    int pack(int left,int &pivot){
        memset(dirty,0,mc*sizeof(*dirty));int lb=0,best=999;
        for(int i=0;i<nodd;i++){
            int c=odd[i],opt=__builtin_popcount(allowed[c]);
            if(!opt)return left+1;
            if(opt<best){best=opt;pivot=c;}
            if(!dirty[c]){if(++lb>left)return lb;allocate(c);}
        }
        for(int d=1;d<=DEPTH;d++){
            bool progress=false;
            for(int i=0;i<nodd;i++){
                int list[104],count=0;
                if(!clean(odd[i]*16+10,d,list,count))continue;
                if(++lb>left)return lb;
                for(int j=0;j<count;j++)allocate(list[j]);progress=true;
            }
            if(lb+nodd*(DEPTH-d)<=left)break;
        }

        if(left-lb<=GAP){
            while(lb<=left){
                if(left-lb<=HGAP && !fewExtra(left-lb))return left+1;
                int gain=erasureCut(lb<left);if(!gain)break;lb+=gain;
            }
        }
        return lb;
    }
    // When no column hits more than two odd rows, the possible savings over one per odd row are at most a matching.
    int firstShared(int left,int &saving){
        int first=-1;int tcount=0;int maxSave=0;
        for(int i=0;i<(n+63)/64;i++){
            U a=eligible[i]&triple[i];
            if(a){first=i*64+__builtin_ctzll(a);return first;}
        }
        for(int i=0;i<(n+63)/64;i++){
            U a=eligible[i]&multi[i];
            if(a&&first<0)first=i*64+__builtin_ctzll(a);
            tcount+=__builtin_popcountll(a);
        }
        saving=tcount;return first;
    }
    void grow(){
        if(split && int(s.size())>=split){Tree *child=new Tree(*this);child->split=0;child->visits=0;
            #pragma omp task firstprivate(child)
            {child->grow();nodes+=child->visits;delete child;}return;
        }
        visits++;if(found)return;
        if(!nodd){submit(s);return;}
        int left=W-s.size(),pivot=odd[0];if(*max_element(counts,counts+4)>left)return;
        int savings=n,shared=firstShared(left,savings);
        if(nodd-savings>left)return;
        if(pack(left,pivot)>left)return;
        if(shared>=0 && nodd*4>=left*2){
            bool first=preferred.empty()||preferred[shared];
            if(!first){block(shared,1);grow();block(shared,-1);}
            if(!found&&!shortCycle(shared)){add(shared);grow();undo();}
            if(first&&!found){block(shared,1);grow();block(shared,-1);}return;
        }
        int mask=allowed[pivot],excluded=0;
        // Partition by first selected position at this odd check.
        while(mask){
            int choices=mask;
            if(!preferred.empty()){
                int favor=0;for(int k=0;k<10;k++)if(preferred[rows[pivot][k]])favor|=1<<k;
                if(mask&favor)choices=mask&favor;
            }
            int j=__builtin_ctz(choices);mask^=1<<j;int q=rows[pivot][j];
            if(shortCycle(q))continue;
            add(q);
            if(false){
                Tree *child=new Tree(*this);child->split=0;child->visits=0;
                #pragma omp task firstprivate(child)
                {child->grow();nodes+=child->visits;delete child;}
            }else grow();
            undo();block(q,1);excluded|=1<<j;
        }
        while(excluded){int j=__builtin_ctz(excluded);excluded&=excluded-1;block(rows[pivot][j],-1);}
    }
};
int main(int argc,char**argv){
    mt19937_64 hashGen(3947101);for(auto &v:randomLabel)v=hashGen();if(argc<2)return 2; W=atoi(argv[1]); init();W=max(0,min(W,n));W-=W%2;makeSeeds();indexTriangles();if(n>NN||mc>MM||ms>MM)throw runtime_error("input exceeds compiled sizes");
    if(argc>2)prioritize(argv[2]);
    int mod=getenv("SHARDS")?atoi(getenv("SHARDS")):1,part=getenv("SHARD")?atoi(getenv("SHARD")):0;
    int gfrom=getenv("GMIN")?atoi(getenv("GMIN")):0,gto=getenv("GMAX")?atoi(getenv("GMAX")):100;
    if(mod<1||part<0||part>=mod)throw runtime_error("invalid shard");
    cerr<<"shard "<<part<<"/"<<mod<<" lengths "<<gfrom<<".."<<gto<<"\n";
    cerr<<"Moore maximum polygon "<<gmax<<" polygon orbits "<<seeds.size()<<"\n";
    #pragma omp parallel
    {
        Tree t;
        #pragma omp for schedule(dynamic,1)
        for(size_t job=0;job<seeds.size();job++){
            size_t i=guideRoot<0?job:job==0?guideRoot:job==size_t(guideRoot)?0:job;
            if(found || i%mod!=part || int(seeds[i].size())<gfrom || int(seeds[i].size())>gto)continue;
            bool ok=true;t.seedID=i;t.seedG=W<63?seeds[i].size():0;
            for(int q:seeds[i]){if(t.ban[q]){ok=false;break;}t.add(q);}
            if(ok){jobs++;t.split=(preferred.empty() && W>=22 && seeds[i].size()<=5)?7:0;t.grow();}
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
