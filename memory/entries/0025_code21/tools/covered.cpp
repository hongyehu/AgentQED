// Outside an affine flat, enumerate one primary-check pair from each of its three other cosets.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int M=89, F=12, N=M*F, R=3*M, L=6, S=(R+63)/64;
template<int B>struct Bits{
    array<U,B>b{};
    void flip(int i){b[i/64]^=U(1)<<(i%64);}
    void add(const Bits& x){for(int j=0;j<B;j++)b[j]^=x.b[j];}
    void include(const Bits& x){for(int j=0;j<B;j++)b[j]|=x.b[j];}
    int weight()const{int w=0;for(U x:b)w+=__builtin_popcountll(x);return w;}
    int first()const{for(int j=0;j<B;j++)if(b[j])return 64*j+__builtin_ctzll(b[j]);return -1;}
    bool has(int i)const{return (b[i/64]>>(i%64))&1;}
    template<class Fn>void each(Fn f)const{for(int j=0;j<B;j++)for(U x=b[j];x;x&=x-1)f(j*64+__builtin_ctzll(x));}
};
using Syn=Bits<S>;using Local=Bits<L>;using Full=Bits<(N+63)/64>;
struct Entry{Syn s;Local w;};
struct Event{short a,b;U tag;};
struct Job{array<vector<int>,4> groups;int anchor;int id;};
int W,maxRows,physicalCutoff,repeatStyle;
vector<vector<U>> coverMasks(90);array<array<int,F>,4*M> rows;array<array<int,3>,N> inc;
array<Syn,N> single;array<U,R> tags;array<Full,N> stbasis;
vector<Job> jobs;atomic<bool> found(false);vector<int>witness;
struct Stats{long long blocks=0,pairs=0,matches=0,leaves=0;};
void check(const vector<int>&s){
    array<bool,4*M> parity{};Full x;
    for(int q:s)x.flip(q);
    if(x.weight()>physicalCutoff)return;
    for(int r=0;r<4*M;r++){bool b=false;for(int q:rows[r])b^=x.has(q);if(b)return;}
    Full z=x;
    for(int j=z.first();j>=0;j=z.first()){
        if(!stbasis[j].has(j))break;z.add(stbasis[j]);
    }
    if(z.first()<0)return;
    #pragma omp critical(answer)
    if(!found){x.each([](int q){witness.push_back(q);});found=true;}
}
struct Solver{
    Stats st;int limit;
    array<Entry,R> basis;array<bool,R> used;
    array<U,R> label;array<Local,R> repr;
    array<Local,N> qrep;
    vector<Local> kernel,suffix,words;
    vector<int> back,charged;
    vector<Event> e[3];vector<U> sig[3];vector<Local> erep[3];
    static constexpr int HT=4096;
    int bucket[HT],next[4096];
    alignas(64) U bloom[1024];
    void leaf(const Local& x,const array<int,6>&extra){
        if(x.weight()>limit)return;
        st.leaves++;vector<int> u;x.each([&](int j){u.push_back(back[j]);});
        for(int q:extra)if(q>=0)u.push_back(q);check(u);
    }
    void rec(int i,Local x,const array<int,6>&extra){
        int lb=0;for(int a=0;a<L;a++)lb+=__builtin_popcountll(x.b[a]&~suffix[i].b[a]);
        if(lb>limit)return;
        if(i==(int)kernel.size()){leaf(x,extra);return;}
        rec(i+1,x,extra);x.add(kernel[i]);rec(i+1,x,extra);
    }
    void candidate(int a,int i,int b,int j,int c,int k){
        st.matches++;
        const Local&u=erep[a][i];const Local&v=erep[b][j];const Local&w=erep[c][k];
        Local x;int lb=0;for(int t=0;t<L;t++){
            x.b[t]=u.b[t]^v.b[t]^w.b[t];
            lb+=__builtin_popcountll(x.b[t]&~suffix[0].b[t]);if(lb>limit)return;
        }
        array<int,6> ext{e[a][i].a,e[a][i].b,e[b][j].a,e[b][j].b,e[c][k].a,e[c][k].b};
        if(kernel.empty()){leaf(x,ext);return;}
        if(words.empty())rec(0,x,ext);
        else for(const auto&kw:words){auto y=x;y.add(kw);leaf(y,ext);}
    }
    void build(const vector<int>&block){
        back.clear();used.fill(false);kernel.clear();
        for(int r:block){
            int pos=back.size();for(int q:rows[r])back.push_back(q);
            for(int j=1;j<F;j++){
                Entry v;v.s=single[rows[r][0]];v.s.add(single[rows[r][j]]);
                v.w.flip(pos);v.w.flip(pos+j);
                for(;;){int k=v.s.first();if(k<0){kernel.push_back(v.w);break;}
                    if(!used[k]){used[k]=true;basis[k]=v;break;}v.s.add(basis[k].s);v.w.add(basis[k].w);}
            }
        }
        // Each label annihilates the entire erased even-row span. A hash collision triggers exact checking.
        for(int i=R-1;i>=0;i--){
            if(!used[i]){label[i]=tags[i];repr[i]=Local{};continue;}
            U z=0;Local w=basis[i].w;auto syn=basis[i].s;syn.flip(i);
            syn.each([&](int k){z^=label[k];w.add(repr[k]);});label[i]=z;repr[i]=w;
        }
        suffix.assign(kernel.size()+1,Local{});
        for(int i=(int)kernel.size()-1;i>=0;i--){suffix[i]=suffix[i+1];suffix[i].include(kernel[i]);}
        words.clear();
        if(!kernel.empty()&&kernel.size()<=10){words.push_back(Local{});for(auto&k:kernel){int n=words.size();for(int j=0;j<n;j++){auto v=words[j];v.add(k);words.push_back(v);}}}
    }
    void solve(const Job& job,const vector<int>&block){
        if(found)return;st.blocks++;build(block);int g=0;
        for(int i=0;i<4;i++)if(i!=job.anchor){
            e[g].clear();sig[g].clear();erep[g].clear();
            for(int r:job.groups[i]){
                U h[F];
                for(int j=0;j<F;j++){int q=rows[r][j];auto a=inc[q];h[j]=label[a[0]]^label[a[1]]^label[a[2]];
                    qrep[q]=repr[a[0]];qrep[q].add(repr[a[1]]);qrep[q].add(repr[a[2]]);}
                for(int j=1;j<F;j++)for(int k=0;k<j;k++){U z=h[j]^h[k];e[g].push_back({(short)rows[r][j],(short)rows[r][k],z});sig[g].push_back(z);Local v=qrep[rows[r][j]];v.add(qrep[rows[r][k]]);erep[g].push_back(v);}
            }
            g++;
        }
        // Scan two lists and query the third. Storing the largest list saves pair probes.
        int a=0,b=1,c=2;if(e[a].size()>e[c].size())swap(a,c);if(e[b].size()>e[c].size())swap(b,c);
        limit=physicalCutoff-6;
        auto scan=[&](int a,int b,int c){
            fill(bucket,bucket+HT,-1);memset(bloom,0,sizeof(bloom));
            if(e[c].size()>4096)throw runtime_error("hash chain overflow");
            for(int z=0;z<(int)e[c].size();z++){U h=sig[c][z];bloom[(h>>6)&1023]|=U(1)<<(h&63);
                int k=(h>>16)&(HT-1);next[z]=bucket[k];bucket[k]=z;}
            const U* right=sig[b].data();int nb=sig[b].size();
            st.pairs+=a==b?(long long)nb*(nb-1)/2:(long long)sig[a].size()*nb;
            for(int i=0;i<(int)sig[a].size();i++){U ai=sig[a][i];int bound=a==b?i:nb;
                for(int j=0;j<bound;j++){U h=ai^right[j];if(!(bloom[(h>>6)&1023]>>(h&63)&1))continue;
                    for(int z=bucket[(h>>16)&(HT-1)];z>=0;z=next[z])if(h==sig[c][z])candidate(a,i,b,j,c,z);
                }
            }
        };
        if(repeatStyle!=2)scan(a,b,c);
        if(repeatStyle)for(int d=0;d<3;d++)for(int z=0;z<3;z++)if(d!=z)scan(d,d,z);
    }
    void subblock(const Job&j,U mask){
        vector<int> v;while(mask){int i=__builtin_ctzll(mask);mask&=mask-1;v.push_back(j.groups[j.anchor][i]);}
        solve(j,v);
    }
    void groups(const Job&j,const vector<int>&v,int p,int left,vector<int>&block){
        if(!left){solve(j,block);return;}
        if(found || (int(v.size())-p+1)/2<left)return;
        groups(j,v,p+2,left,block);int n=block.size();block.push_back(v[p]);if(p+1<int(v.size()))block.push_back(v[p+1]);
        groups(j,v,p+2,left-1,block);block.resize(n);
    }
    void job(const Job&j){
        const auto&v=j.groups[j.anchor];
        if(int(v.size())<=maxRows){solve(j,v);return;}
        // At most K-3 main rows are occupied. Group rows in pairs and cover every choice of K-3 groups.
        int k=W/2-3;vector<int> block;int g=(v.size()+1)/2;
        if(k>maxRows/2 || k>=g)throw runtime_error("invalid grouped cover");
        groups(j,v,0,k,block);
    }
};
int main(int argc,char**argv){
    if(argc<10)return 2;ifstream in(argv[1]),flat(argv[2]);W=atoi(argv[3]);int start=atoi(argv[4]),end=atoi(argv[5]);maxRows=atoi(argv[6]);physicalCutoff=argc>7?atoi(argv[7]):W;if(physicalCutoff<W)throw runtime_error("weight cap below search cutoff");
    if(W<6||W>30||maxRows*F>L*64)throw runtime_error("unsupported cutoff");
    int n,mc,ms,m,cy;in>>n>>mc>>ms>>m>>cy;if(n!=N||mc!=4*M||m!=M||!cy)throw runtime_error("full row-shift symmetry required");
    for(int i=0;i<4*M;i++)for(int&q:rows[i]){in>>q;if(i>=M){inc[q][i/M-1]=i-M;single[q].flip(i-M);}}
    for(int i=0;i<ms;i++){Full v;for(int j=0,q;j<F;j++){in>>q;v.flip(q);}for(int k=v.first();k>=0;k=v.first()){
        if(!stbasis[k].has(k)){stbasis[k]=v;break;}v.add(stbasis[k]);}}
    mt19937_64 rng(2351980);for(U&x:tags)x=rng();string line;int id=0;
    while(flat>>line){if(line.size()!=M)throw runtime_error("bad flat");Job j;j.id=id;
        for(int r=0;r<M;r++)j.groups.at(line[r]-'0').push_back(r);
        for(int a=0;a<4;a++,id++)if(id>=start&&id<end){j.anchor=a;jobs.push_back(j);}
    }
    int tv,bv;repeatStyle=atoi(argv[9]);ifstream cf(argv[8]);cf>>tv>>bv;
    if(tv<W/2-3||bv!=maxRows)throw runtime_error("under-sized covering design");
    int size,nm;while(cf>>size>>nm){
        coverMasks.at(size).resize(nm);for(auto&z:coverMasks.at(size)){
            cf>>z;if(__builtin_popcountll(z)>maxRows||(z>>size))throw runtime_error("malformed covering block");
        }
    }
    struct Chunk{int i,l,h;};vector<Chunk> tasks;
    for(int i=0;i<(int)jobs.size();i++){
        int size=jobs[i].groups[jobs[i].anchor].size(),n=coverMasks[size].size();
        if(!n)throw runtime_error("missing design");
        for(int j=0;j<n;j+=16)tasks.push_back({i,j,min(n,j+16)});
    }
    long long blocks=0,pairs=0,matches=0,leaves=0;double t=omp_get_wtime();
    #pragma omp parallel reduction(+:blocks,pairs,matches,leaves)
    {
        auto solver=make_unique<Solver>();
        #pragma omp for schedule(dynamic,1)
        for(int h=0;h<(int)tasks.size();h++){
            auto t=tasks[h];const auto&j=jobs[t.i];auto&v=coverMasks[j.groups[j.anchor].size()];
            for(int k=t.l;k<t.h&&!found;k++)solver->subblock(j,v[k]);
        }
        blocks+=solver->st.blocks;pairs+=solver->st.pairs;matches+=solver->st.matches;leaves+=solver->st.leaves;
    }
    cerr<<"flat jobs "<<jobs.size()<<" subblocks "<<blocks<<" pair probes "<<pairs<<" hash matches "<<matches<<" verified candidates "<<leaves<<" seconds "<<omp_get_wtime()-t<<"\n";
    if(!found)cout<<"{\"status\":\"EXCLUDED\"}\n";else{cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";}
}
