// Outside an affine flat, enumerate one primary-check pair from each of its three other cosets.
#include <bits/stdc++.h>
#include <omp.h>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
constexpr int M=89, F=12, N=M*F, R=3*M, L=8, S=(R+63)/64;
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
int W,maxRows,physicalCutoff,repeatStyle,stopWeight,domainFloor;atomic<int> bestBonus(999);vector<int> bonus;
vector<vector<U>> coverMasks(90);array<array<int,F>,4*M> rows;array<array<int,3>,N> inc;
array<Syn,N> single;array<U,R> tags;array<Full,N> stbasis;
vector<Job> jobs;atomic<bool> found(false);vector<int>witness;
struct Stats{long long blocks=0,pairs=0,matches=0,leaves=0;};
void check(const vector<int>&s){
    array<bool,4*M> parity{};Full x;
    for(int q:s)x.flip(q);
    int weight=x.weight();if(weight>physicalCutoff || (weight>stopWeight && weight>=bestBonus.load(memory_order_relaxed)))return;
    for(int r=0;r<4*M;r++){bool b=false;for(int q:rows[r])b^=x.has(q);if(b)return;}
    Full z=x;
    for(int j=z.first();j>=0;j=z.first()){
        if(!stbasis[j].has(j))break;z.add(stbasis[j]);
    }
    if(z.first()<0)return;
    #pragma omp critical(answer)
    {
        if(weight<=stopWeight && !found){x.each([](int q){witness.push_back(q);});found=true;}
        if(weight<bestBonus){bonus.clear();x.each([](int q){bonus.push_back(q);});bestBonus=weight;}
    }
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
    void leaf(const Local& x,const array<int,8>&extra){
        if(x.weight()>limit)return;
        st.leaves++;vector<int> u;x.each([&](int j){u.push_back(back[j]);});
        for(int q:extra)if(q>=0)u.push_back(q);check(u);
    }
    void rec(int i,Local x,const array<int,8>&extra){
        int lb=0;for(int a=0;a<L;a++)lb+=__builtin_popcountll(x.b[a]&~suffix[i].b[a]);
        if(lb>limit)return;
        if(i==(int)kernel.size()){leaf(x,extra);return;}
        rec(i+1,x,extra);x.add(kernel[i]);rec(i+1,x,extra);
    }
    void candidate(int a,int i,int b,int j,int c,int k){
        // After the t=11 distinct-coset proof through 30, a remaining distinct-coset word of weight 30
        // must use 12 different main rows. The two other necessary triples have simplex dual, hence distinct rows.
        bool singleOnly=repeatStyle==6;
        st.matches++;
        const Local&u=erep[a][i];const Local&v=erep[b][j];const Local&w=erep[c][k];
        Local x;int lb=0;
        if(singleOnly){
            for(int h=0;h<8;h+=4){
                auto load=[&](const Local&y){return _mm256_loadu_si256((const __m256i*)&y.b[h]);};
                __m256i z=_mm256_xor_si256(load(u),_mm256_xor_si256(load(v),load(w)));
                z=_mm256_andnot_si256(load(suffix[0]),z);
                const __m256i one=_mm256_set1_epi16(1);
                z=_mm256_and_si256(z,_mm256_sub_epi16(z,one));z=_mm256_and_si256(z,_mm256_sub_epi16(z,one));
                if(!_mm256_testz_si256(z,z))return;
            }
        }
        for(int t=0;t<L;t++){
            x.b[t]=u.b[t]^v.b[t]^w.b[t];
            lb+=__builtin_popcountll(x.b[t]&~suffix[0].b[t]);if(lb>limit)return;
        }
        array<int,8> ext{e[a][i].a,e[a][i].b,e[b][j].a,e[b][j].b,e[c][k].a,e[c][k].b,-1,-1};
        if(repeatStyle>=10 || a==b || b==c || a==c){
            for(int u=0;u<6;u++)for(int v=0;v<u;v++)if(ext[u]==ext[v])return;
        }
        if(kernel.empty()){leaf(x,ext);return;}
        if(words.empty())rec(0,x,ext);
        else for(const auto&kw:words){auto y=x;y.add(kw);leaf(y,ext);}
    }
    struct PairRec{U tag;short i,j;int next;};
    vector<PairRec> pp;vector<int> heads;
    array<array<vector<short>,256>,3> bins;
    void checkfour(int a,int i,int j,int b,int k,int c,int l){
        st.matches++;
        const Local&u=erep[a][i];const Local&v=erep[a][j];const Local&w=erep[b][k];const Local&z=erep[c][l];
        Local x;int lb=0;for(int t=0;t<L;t++){x.b[t]=u.b[t]^v.b[t]^w.b[t]^z.b[t];
            lb+=__builtin_popcountll(x.b[t]&~suffix[0].b[t]);if(lb>limit)return;}
        const Event&e1=e[a][i],&e2=e[a][j],&e3=e[b][k],&e4=e[c][l];
        array<int,8> ext{e1.a,e1.b,e2.a,e2.b,e3.a,e3.b,e4.a,e4.b};
        // Events in a true pairing have distinct physical endpoints.
        for(int p=0;p<8;p++)for(int q=0;q<p;q++)if(ext[p]==ext[q])return;
        if(kernel.empty()){leaf(x,ext);return;}
        if(words.empty())rec(0,x,ext);else for(const auto&kw:words){auto y=x;y.add(kw);leaf(y,ext);}
    }
    void four(int mode){
        for(int a=0;a<3;a++){for(auto&v:bins[a])v.clear();for(int j=0;j<(int)e[a].size();j++)bins[a][sig[a][j]&255].push_back(j);}
        for(int a=0;a<3;a++)for(int h=0;h<256;h++){
            pp.clear();
            for(int i=0;i<(int)e[a].size();i++){U ai=sig[a][i];for(int j:bins[a][(ai^h)&255]){
                if(j>=i)break;
                if(e[a][i].a==e[a][j].a||e[a][i].a==e[a][j].b||e[a][i].b==e[a][j].a||e[a][i].b==e[a][j].b)continue;
                pp.push_back({ai^sig[a][j],(short)i,(short)j,-1});
            }}
            if(pp.empty())continue;
            int ht=1;while(ht<(int)pp.size()*2)ht*=2;heads.assign(ht,-1);
            for(int j=0;j<(int)pp.size();j++){int slot=(pp[j].tag>>8)&(ht-1);pp[j].next=heads[slot];heads[slot]=j;}
            auto query=[&](int b,int c){
                for(int i=0;i<(int)e[b].size();i++){U bi=sig[b][i];for(int j:bins[c][(bi^h)&255]){
                    if(b==c && j>=i)break;U key=bi^sig[c][j];st.pairs++;
                    for(int k=heads[(key>>8)&(ht-1)];k>=0;k=pp[k].next)if(pp[k].tag==key && (b!=a || c!=a || pp[k].i<j))checkfour(a,pp[k].i,pp[k].j,b,i,c,j);
                }}
            };
            for(int b=0;b<3;b++)if(b!=a){
                if(b>a)query(b,b);
                if(mode>=2)query(a,b);
            }
            if(mode>=3 && mode!=6)query((a+1)%3,(a+2)%3);
            if(mode==6)query(a,a);
        }
    }
    void completions(Local x,array<int,8> ext){
        st.matches++;
        if(kernel.empty()){leaf(x,ext);return;}
        int lb=0;for(int i=0;i<L;i++)lb+=__builtin_popcountll(x.b[i]&~suffix[0].b[i]);
        if(lb>limit)return;
        if(words.empty())rec(0,x,ext);else for(const auto&kw:words){auto y=x;y.add(kw);leaf(y,ext);}
    }
    void build(const vector<int>&block){
        back.clear();used.fill(false);kernel.clear();
        for(int r:block){
            int pos=back.size();for(int q:rows[r])back.push_back(q);for(int j=F;j<16;j++)back.push_back(-1);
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
        if(found)return;
        bool active[3];int g=0;
        for(int i=0;i<4;i++)if(i!=job.anchor)active[g++]=int(job.groups[i].size()+job.groups[job.anchor].size())>=domainFloor;
        if(repeatStyle>=10){
            if(repeatStyle==10 && !(active[0]&&active[1]&&active[2]))return;
            if(!active[0]&&!active[1]&&!active[2])return;
        }
        st.blocks++;build(block);g=0;
        if(repeatStyle==10){
            if(kernel.empty())return;
            limit=physicalCutoff;array<int,8> ext;ext.fill(-1);completions(Local{},ext);return;
        }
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
        if(repeatStyle==6||repeatStyle==7){
            // Scan a within-coset pair once and test the union of all possible third-event lists.
            scan(a,b,c);
            constexpr int ALLHT=16384;
            int head[ALLHT],link[3][4096];fill(head,head+ALLHT,-1);memset(bloom,0,sizeof(bloom));
            for(int d=0;d<3;d++)for(int j=0;j<int(e[d].size());j++){
                U h=sig[d][j];bloom[(h>>6)&1023]|=U(1)<<(h&63);int bin=(h>>16)&(ALLHT-1);
                link[d][j]=head[bin];head[bin]=d*4096+j;
            }
            for(int d=0;d<3;d++){const U* val=sig[d].data();int n=sig[d].size();
                for(int i=0;i<n;i++){U hi=val[i];
                    // The exceptional profiles require different primary rows for the three events.
                    int limitj=repeatStyle==6?i/66*66:i;st.pairs+=limitj;
                    for(int j=0;j<limitj;j++){U tag=hi^val[j];if(!(bloom[tag>>6&1023]>>(tag&63)&1))continue;
                        for(int ref=head[(tag>>16)&(ALLHT-1)];ref>=0;){
                            int g=ref>>12,k=ref&4095;ref=link[g][k];
                            if(g==d&&(k>=j||(repeatStyle==6&&k/66==j/66)))continue;
                            if(sig[g][k]==tag)candidate(d,i,d,j,g,k);
                        }
                    }
                }
            }
            return;
        }
        if(repeatStyle>=10){
            int outside=repeatStyle-10;limit=physicalCutoff-2*outside;
            for(int d=0;d<3;d++)if(active[d]){
                if(outside==3){scan(d,d,d);continue;}
                if(outside==1){for(int i=0;i<int(e[d].size());i++)if(!sig[d][i]){
                    auto&v=e[d][i];array<int,8> ext{v.a,v.b,-1,-1,-1,-1,-1,-1};completions(erep[d][i],ext);
                }}else if(outside==2){
                    fill(bucket,bucket+HT,-1);
                    for(int i=0;i<int(e[d].size());i++){U tag=sig[d][i];int slot=tag&(HT-1);auto&v=e[d][i];
                        for(int j=bucket[slot];j>=0;j=next[j])if(sig[d][j]==tag){auto&u=e[d][j];
                            if(v.a==u.a||v.a==u.b||v.b==u.a||v.b==u.b)continue;
                            Local x=erep[d][i];x.add(erep[d][j]);array<int,8> ext{v.a,v.b,u.a,u.b,-1,-1,-1,-1};completions(x,ext);}
                        next[i]=bucket[slot];bucket[slot]=i;
                    }
                }
            }return;
        }
        if(repeatStyle>=3){limit=physicalCutoff-8;four(repeatStyle-2);return;}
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
    if(argc<10)return 2;ifstream in(argv[1]),flat(argv[2]);W=atoi(argv[3]);int start=atoi(argv[4]),end=atoi(argv[5]);maxRows=atoi(argv[6]);physicalCutoff=argc>7?atoi(argv[7]):W;stopWeight=argc>10?atoi(argv[10]):physicalCutoff;if(stopWeight<W || physicalCutoff<stopWeight)throw runtime_error("weight cap below search cutoff");
    if(W<6||W>38||maxRows*16>L*64)throw runtime_error("unsupported cutoff");
    int n,mc,ms,m,cy;in>>n>>mc>>ms>>m>>cy;if(n!=N||mc!=4*M||m!=M||!cy)throw runtime_error("full row-shift symmetry required");
    for(int i=0;i<4*M;i++)for(int&q:rows[i]){in>>q;if(i>=M){inc[q][i/M-1]=i-M;single[q].flip(i-M);}}
    for(int i=0;i<ms;i++){Full v;for(int j=0,q;j<F;j++){in>>q;v.flip(q);}for(int k=v.first();k>=0;k=v.first()){
        if(!stbasis[k].has(k)){stbasis[k]=v;break;}v.add(stbasis[k]);}}
    mt19937_64 rng(2351980);for(U&x:tags)x=rng();string line;int id=0;
    while(flat>>line){if(line.size()!=M)throw runtime_error("bad flat");Job j;j.id=id;
        for(int r=0;r<M;r++)j.groups.at(line[r]-'0').push_back(r);
        for(int a=0;a<4;a++,id++)if(id>=start&&id<end){j.anchor=a;jobs.push_back(j);}
    }
    int tv,bv;repeatStyle=atoi(argv[9]);domainFloor=argc>11?atoi(argv[11]):0;ifstream cf(argv[8]);cf>>tv>>bv;
    if(tv<W/2-(repeatStyle>=10?repeatStyle-10:((repeatStyle>=3&&repeatStyle<=5)||repeatStyle==8)?4:3)||bv!=maxRows)throw runtime_error("under-sized covering design");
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
    if(bestBonus<999){cout<<"{\"upper\":"<<bestBonus<<",\"support\":[";for(int i=0;i<(int)bonus.size();i++)cout<<(i?",":"")<<bonus[i];cout<<"]}\n";}
    if(!found)cout<<"{\"status\":\"EXCLUDED\"}\n";else{cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";for(int i=0;i<(int)witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";}
}
