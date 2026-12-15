#ifndef MAXDEPTH
#define MAXDEPTH 4
#endif
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
using Triple=array<int,3>;
using Ten=array<int,10>;
int n,mc,ms,m,W,cyclic,gmax;
vector<unsigned char> preferred;
vector<Ten> rows,stab;
vector<Triple> col,ports;
vector<array<array<int,2>,10>> onward;
vector<vector<int>> neighbors;
array<array<unsigned short,1024>,11> blockRule{};
vector<vector<pair<int,int>>> membership;
vector<int> stabHalf;
vector<vector<U>> echelon;

atomic<bool> found{false};
vector<int> witness;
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
    membership.resize(n);stabHalf.resize(ms);
    for(int i=0;i<ms;i++){
        sort(stab[i].begin(),stab[i].end());
        for(int a=0;a<10;a++){int q=stab[i][a];membership[q].push_back({i,a});stabHalf[i]+=specialHalf(q);}
    }
    // Sorting the stabilizer rows places the preferred half first, so all rows share eleven tables.
    for(int h=0;h<=10;h++)for(int mask=0;mask<1024;mask++) {
        for(int j=0;j<10;j++)if(!(mask>>j&1)){
            int v=mask|(1<<j), k=__builtin_popcount(v);
            int hits=__builtin_popcount(v&((1<<h)-1));
            if(k>5||(k==5&&2*hits>h))blockRule[h][mask]|=1<<j;
        }
    }
    ports.resize(n);onward.resize(mc);
    for(int q=0;q<n;q++){
        for(int j=0;j<3;j++){
            int c=col[q][j],b=find(rows[c].begin(),rows[c].end(),q)-rows[c].begin();
            ports[q][j]=16*c+b;
        }
        for(int j=0;j<3;j++)onward[col[q][j]][ports[q][j]%16]={ports[q][(j+1)%3],ports[q][(j+2)%3]};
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
struct Tree{
    vector<int> s,odd,idx,ban,use;array<int,3> classOdd{};
    unsigned long long visits=0;
    unsigned long long mark=0;
    Tree():idx(mc,-1),ban(n),use(ms){}
    void flip(int c){
        if(idx[c]<0){classOdd[c/(mc/3)]++;idx[c]=odd.size();odd.push_back(c);}
        else{classOdd[c/(mc/3)]--;int p=idx[c],r=odd.back();odd[p]=r;idx[r]=p;odd.pop_back();idx[c]=-1;}
    }
    bool legal(int q)const{return ban[q]==0;}
    void change(int q){
        for(auto [i,j]:membership[q]){
            int old=use[i],next=old^(1<<j);use[i]=next;
            int before=blockRule[stabHalf[i]][old],after=blockRule[stabHalf[i]][next],diff=before^after;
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
        for(int todo=1023^dirty[c];todo;todo&=todo-1){int j=__builtin_ctz(todo);
            int q=rows[c][j];if(!available(q))continue;
            for(int p:ports[q]){int row=p/16;dirty[row]|=1<<(p%16);}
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
    bool rowsArePairs() const {
        // From a four-hit row, a cycle-free Tanner ball contains 4+8+16 qubits for g>=6.
        // At g>=7 its 32 distinct outward rows require at least ceil(32/3) more qubits.
        return (seedG>=6 && W<28) || (seedG>=7 && W<39) || (seedG>=8 && W<60);
    }
    vector<U> members=vector<U>(mc),adj=vector<U>(max(1,W+1));
    U zone(U bits)const{
        U out=bits;while(bits){int i=__builtin_ctzll(bits);bits&=bits-1;out|=adj[i];}return out;
    }
    bool makesShortCycle(int q)const{
        if(seedG<=3)return false;
        auto [i,j,k]=col[q];U part[3]={members[i],members[j],members[k]};
        if(rowsArePairs())for(U x:part)if(x&(x-1))return true;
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
    // After q is included, at most one packed odd cut flips. Newly odd rows
    // whose other columns lie outside the allocated union give disjoint extra cuts.
    bool withinChildBudget(int q,int bound,int left)const{
        int lb=bound;
        bool charged=false;
        for(int p:ports[q]){
            int mask=dirty[p/16],bit=1<<(p%16);
            charged|=bool(mask&bit);
            if(idx[p/16]<0 && !(mask&~bit))++lb;
        }
        return lb-int(charged)<left;
    }
    void grow(){
        visits++;
        if(found)return;
        // A proper undetectable subset of a minimum logical is either logical itself or removable as a stabilizer.
        if(odd.empty()){submit(s);return;}
        int left=W-s.size(),pivot=-1;
        // Each added qubit can cancel at most its three incident odd checks.
        if(*max_element(classOdd.begin(),classOdd.end())>left)return;
        int cuts=bound(left,pivot);
        if(cuts>left)return;

        // Partition the completions by their first available qubit at the frontier check of the embedded polygon.
        int tried[10],nt=0;
        Ten candidates=rows[pivot];
        if(!preferred.empty())stable_partition(candidates.begin(),candidates.end(),[](int q){return preferred[q];});
        int possible=0;
        for(int i=0;i<10;i++){
            int q=candidates[i];
            if(legal(q)&&!makesShortCycle(q)&&withinChildBudget(q,cuts,left))possible|=1<<i;
        }
        while(possible){
            int i=__builtin_ctz(possible);possible&=possible-1;
            int q=candidates[i];
            add(q);
            grow();
            undo();ban[q]++;tried[nt++]=q;
        }
        while(nt)ban[tried[--nt]]--;
    }
};

struct RootTask {int root,c,second;};
struct Enumerator {
    Tree& tree;
    vector<unsigned char> counts,selected;
    vector<int> path;
    unsigned long long seedsSeen[16]{};
    Enumerator(Tree& tree):tree(tree),counts(mc),selected(n){}
    bool canonical()const{
        // With the minimum fibre anchored at residue zero, one orientation and one translate suffice.
        if(path[1]>path.back())return false;
        if(!cyclic)return true;
        int root=path[0];
        for(int i=1;i<int(path.size());i++)if(path[i]/m==root/m){
            // Compare the lexicographically smaller traversal from this translated anchor.
            int t=path[i]%m, len=path.size();
            auto shifted=[&](int j){int q=path[(j+len)%len];return q/m*m+(q%m-t+m)%m;};
            int dir=shifted(i+1)<shifted(i-1)?1:-1;
            for(int j=1;j<len;j++){
                int a=shifted(int(i)+dir*j);
                if(a!=path[j]){if(a<path[j])return false;break;}
            }
        }
        return true;
    }
    void polygon(int previousCheck,const unsigned char* dist) {
        const int tail=path.back(),root=path.front(),size=path.size();
        for(int c:col[tail])if(c!=previousCheck)for(int q:rows[c]){
            if(q<root||selected[q]||size+max(1,int(dist[q]))>gmax)continue;
            bool end=false,bad=false;
            for(int a:col[q])if(a!=c&&counts[a]){
                bool atRoot=find(col[root].begin(),col[root].end(),a)!=col[root].end();
                if(size<2||!atRoot||counts[a]!=1||end){bad=true;break;}
                end=true;
            }
            if(bad)continue;
            path.push_back(q);
            if(end){
                if(canonical()){
                    int g=path.size();++seedsSeen[g];tree.seedG=W<63?g:0;
                    bool admitted=true;
                    for(int v:path){if(!tree.legal(v)){admitted=false;break;}tree.add(v);}
                    if(admitted)tree.grow();
                    while(!tree.s.empty())tree.undo();
                }
            }else if(size+1<gmax){
                selected[q]=1;for(int a:col[q])counts[a]++;
                polygon(c,dist);
                for(int a:col[q])counts[a]--;selected[q]=0;
            }
            path.pop_back();
            if(found.load(memory_order_relaxed))return;
        }
    }
    void run(const RootTask& t,const unsigned char* dist){
        path={t.root,t.second};
        for(int q:path){selected[q]=1;for(int a:col[q])counts[a]++;}
        polygon(t.c,dist);
        for(int q:path){selected[q]=0;for(int a:col[q])counts[a]--;}
    }
};
int main(int argc,char**argv){
    if(argc!=2 && argc!=4)return 2;
    int part=(argc==4?atoi(argv[2]):0),parts=(argc==4?atoi(argv[3]):1);
    if(parts<1 || part<0 || part>=parts)return 2;
    W=atoi(argv[1]);init();W=max(0,min(W,n));W-=W%2;
    // Pair the incidences at each even check. The resulting simple cubic graph has a cycle
    // by the Moore bound; a shortest Tanner cycle uses at most that many qubits.
    for(int g=3;g<16;g++){
        long long b=g%2?1+3*((1LL<<(g/2))-1):2*((1LL<<(g/2))-1);
        if(b>W)break;gmax=g;
    }
    if(W>=2*((1LL<<8)-1))throw runtime_error("cutoff exceeds polygon depth");
    vector<RootTask> tasks;
    vector<vector<unsigned char>> distances;
    int step=cyclic?m:1;
    for(int root=0;root<n && gmax>=3;root+=step){
        vector<unsigned char>d(n,255);vector<int> queue{root};d[root]=0;
        for(size_t i=0;i<queue.size();i++){
            int v=queue[i];if(d[v]>=gmax)continue;
            for(int u:neighbors[v])if(d[u]==255){d[u]=d[v]+1;queue.push_back(u);}
        }
        distances.push_back(move(d));
        for(int c:col[root])for(int q:rows[c])if(q>root)tasks.push_back({root,c,q});
    }
    double start=omp_get_wtime();unsigned long long counts[16]{}, nn=0;
    #pragma omp parallel reduction(+:counts[:16],nn)
    {
        Tree t;Enumerator e(t);
        #pragma omp for schedule(dynamic,1)
        for(size_t i=part;i<tasks.size();i+=parts)if(!found.load(memory_order_relaxed))e.run(tasks[i],distances[tasks[i].root/step].data());
        for(int g=0;g<16;g++)counts[g]+=e.seedsSeen[g];nn+=t.visits;
    }
    cerr<<"polygon orbits";for(int g=3;g<=gmax;g++)cerr<<" "<<g<<"="<<counts[g];
    cerr<<" nodes "<<nn<<" threads "<<omp_get_max_threads()<<" seconds "<<omp_get_wtime()-start<<"\n";
    if(found){
        sort(witness.begin(),witness.end());cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
        for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";
    }else if(parts==1)cout<<"{\"status\":\"EXCLUDED\"}\n";
    else cout<<"{\"status\":\"PART_EXCLUDED\",\"part\":"<<part<<",\"parts\":"<<parts<<"}\n";
}
