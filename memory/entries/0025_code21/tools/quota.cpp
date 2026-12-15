#ifndef MAXDEPTH
#define MAXDEPTH 4
#endif
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Four=array<int,4>;
using Row=array<int,12>;
int n,mc,ms,m,W,cyclic;
vector<unsigned char> preferred;
vector<Row> rows,stab;
vector<Four> col,ports;
vector<array<array<int,3>,12>> onward;
vector<vector<int>> neighbors;
vector<array<unsigned short,4096>> blockRule;
vector<vector<pair<int,int>>> membership;
vector<int> stabHalf;
vector<vector<U>> echelon;

struct Root {int row, mask;};
vector<Root> roots;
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
        for(int a=0;a<12;a++){int q=stab[i][a];membership[q].push_back({i,a});stabHalf[i]+=specialHalf(q);}
        for(int mask=0;mask<4096;mask++){
            int bad=0;
            for(int j=0;j<12;j++)if(!(mask>>j&1)){
                int v=mask|(1<<j),k=__builtin_popcount(v),h=0;
                for(int t=0;t<12;t++)if(v>>t&1)h+=specialHalf(stab[i][t]);
                if(k>6||(k==6&&2*h>stabHalf[i]))bad|=1<<j;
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
int unitStep=1,inverseStep=1,guideRoot=-1;
bool useQuota=false;
void makeRoots(){
    if(useQuota){unitStep=(m==127?56:1);while(unitStep*inverseStep%m!=1)inverseStep++;}
    int limit=useQuota?1:mc/4;
    for(int i=0;i<limit;i++)for(int mask=1;mask<4096;mask++){
        int w=__builtin_popcount(unsigned(mask));
        if(w<=W && w%2==0)roots.push_back({i,mask});
    }
}
void guide(const char* filename){
    ifstream f(filename);vector<int> original;int q;
    while(f>>q){if(q<0||q>=n)throw runtime_error("invalid guide");original.push_back(q);}
    for(int shift=0;shift<(useQuota?m:1);shift++){
        vector<unsigned char> active(n);for(int v:original)active[v/m*m+(v%m+shift)%m]=1;
        int first=0,mask=0;
        while(first<mc/4){
            for(int j=0;j<12;j++)if(active[rows[first][j]])mask|=1<<j;
            if(mask)break;first++;
        }
        if(useQuota){
            if(first)continue;
            int mass=0;bool ok=true;
            for(int j=1;j<m;j++){for(int v:rows[(j*unitStep)%m])mass+=active[v];if(mass*m>W*j){ok=false;break;}}
            if(!ok)continue;
        }
        for(int i=0;i<(int)roots.size();i++)if(roots[i].row==first && roots[i].mask==mask){
            preferred=active;guideRoot=i;return;
        }
    }
}
constexpr int NN=2048,MM=1024,WW=(NN+63)/64;
U randomLabel[MM];
struct Tree{
    vector<int> s;

    unsigned long long visits=0;
    short ban[NN]{},hit[NN]{},idx[MM],odd[MM],nodd=0,counts[4]{};
    unsigned short allowed[MM], overlap[MM]{},dirty[MM];
    U eligible[WW],multi[WW]{},triple[WW]{};
    bool selected[NN]{};

    int split=0,cut=0,K=0;short slack[128]{},level[256]{},actual[256]{};
    void initQuota(){
        K=W/2;cut=0;
        for(int i=0;i<K;i++)slack[i]=i;
        for(int j=1;j<m;j++){int t=(unitStep*j)%m;level[t]=K*j/m;actual[j]=t;}
        cut=(m+K-1)/K-1;
    }
    // Rotate immediately after a maximum of m*prefixPairs-totalPairs*time. Every subsequent prefix
    // has at most floor(K*time/m) pairs. A partially occupied row already costs ceil(count/2) pairs.
    void quotaChange(int q,int delta){
        int c=col[q][0],old=slice[c],next=old+delta;slice[c]=next;
        if(!c)return;
        bool charged=((min(old,next)&1)==0);
        int pos=level[c],prior=cut;
        if(charged){
            for(int i=pos;i<K;i++)slack[i]-=delta;
            int k=K-1;while(k>0&&slack[k])k--;
            cut=((k+1)*m+K-1)/K-1;
            // A saturated prefix can accept only the second member of an already reserved pair.
            for(int j=min(prior,cut)+1;j<=max(prior,cut);j++){int t=actual[j];
                if(t!=c && !(slice[t]&1))for(int v:rows[t])block(v,cut>prior?1:-1);
            }
        }
        int j=(int)((long long)c*inverseStep%m);
        int before=(!(old&1)&&j<=prior),after=(!(next&1)&&j<=cut);
        if(before!=after)for(int v:rows[c])block(v,after-before);
    }
    unsigned char slice[MM]{};
    Tree(){
        fill(idx,idx+mc,-1);fill(allowed,allowed+mc,4095);fill(eligible,eligible+WW,~U(0));
    }
    void block(int q,int delta){
        short old=ban[q];ban[q]+=delta;
        if((old==0) != (ban[q]==0)){
            for(int p:ports[q])allowed[p/16]^=1<<(p%16);
            eligible[q/64]^=U(1)<<(q%64);
        }
    }
    void change(int q,int delta){
        if(useQuota)quotaChange(q,delta);

        for(auto [i,j]:membership[q]){
            int old=overlap[i],next=old^(1<<j);overlap[i]=next;
            int before=blockRule[i][old],after=blockRule[i][next],diff=before^after;
            // Absent qubits that would violate minimum (total weight, first-half weight) are forbidden.
            while(diff){int h=__builtin_ctz(diff);diff&=diff-1;block(stab[i][h],(after>>h&1)?1:-1);}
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
        change(q,1);selected[q]=true;block(q,1);s.push_back(q);
        for(int c:col[q])flip(c);
    }
    void undo(){
        int q=s.back();s.pop_back();selected[q]=false;block(q,-1);change(q,-1);
        for(int c:col[q])flip(c);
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
                if(!clean(odd[i]*16+12,d,list,count))continue;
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
            bool includeFirst=preferred.empty()||preferred[shared];
            if(!includeFirst){block(shared,1);grow();block(shared,-1);}
            if(!found){add(shared);grow();undo();}
            if(includeFirst&&!found){block(shared,1);grow();block(shared,-1);}return;
        }
        int mask=allowed[pivot],excluded=0;
        // Partition by first selected position at this odd check.
        while(mask){
            int choices=mask;
            if(!preferred.empty()){
                int fav=0;for(int k=0;k<12;k++)if(preferred[rows[pivot][k]])fav|=1<<k;
                if(mask&fav)choices=mask&fav;
            }
            int j=__builtin_ctz(choices);mask^=1<<j;int q=rows[pivot][j];
            add(q);
            grow();
            undo();block(q,1);excluded|=1<<j;
        }
        while(excluded){int j=__builtin_ctz(excluded);excluded&=excluded-1;block(rows[pivot][j],-1);}
    }
};
int main(int argc,char**argv){
    if(argc<2)return 2;
    mt19937_64 hashGen(3947101);for(auto &v:randomLabel)v=hashGen();
    W=atoi(argv[1]);init();if(n>NN||mc>MM||ms>MM)throw runtime_error("input exceeds compiled dimensions");
    W=max(0,min(W,n));W-=W%2;
    useQuota=cyclic && m==mc/4 && m<=255 && W/2<128 && W>=2;
    // A rotation must advance the actual primary check index, in addition to preserving both supplied row sets.
    if(useQuota)for(int t=0;t<m;t++)for(int q:rows[t]){
        int next=q/m*m+(q%m+1)%m;
        if(col[next][0]!=(t+1)%m)useQuota=false;
    }
    makeRoots();if(argc>2)guide(argv[2]);
    const int parts=getenv("SHARDS")?atoi(getenv("SHARDS")):1,part=getenv("SHARD")?atoi(getenv("SHARD")):0;
    if(parts<1 || part<0 || part>=parts)throw runtime_error("invalid partition");
    #pragma omp parallel
    {
        Tree t;
        #pragma omp for schedule(dynamic,1)
        for(int job=0;job<(int)roots.size();job++){
            int i=guideRoot<0?job:job==0?guideRoot:job==guideRoot?0:job;
            if(found || i%parts!=part)continue;
            Root root=roots[i];int c=root.row;
            if(useQuota)t.initQuota();
            auto exclusions=[&](int delta){
                // The initial zero quota makes the first ceil(m/K)-1 rows after the origin empty.
                if(useQuota){for(int j=1;j<(m+t.K-1)/t.K;j++)for(int q:rows[j*unitStep%m])t.block(q,delta);}
                else for(int j=0;j<c;j++)for(int q:rows[j])t.block(q,delta);
                for(int j=0;j<12;j++)if(!(root.mask>>j&1))t.block(rows[c][j],delta);
            };
            exclusions(1);bool ok=true;
            for(int j=0;j<12;j++)if(root.mask>>j&1){int q=rows[c][j];if(t.ban[q]){ok=false;break;}t.add(q);}
            if(ok){jobs++;t.split=(preferred.empty()&&W>=22&&t.s.size()<7)?7:0;t.grow();}
            while(!t.s.empty())t.undo();exclusions(-1);
        }
        nodes+=t.visits;
    }
    cerr<<"cyclic prefix quotas "<<useQuota<<" partition "<<part<<"/"<<parts<<" roots "<<jobs
        <<" nodes "<<nodes<<" cores "<<omp_get_max_threads()<<"\n";
    if(found){
        sort(witness.begin(),witness.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
        for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";
    }else cout<<"{\"status\":\"EXCLUDED\"}\n";
}
