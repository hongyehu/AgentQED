#define main single_bank_main
#include "pure.cpp"
#undef main
#include <unordered_map>
#include <unordered_set>
struct Part{
    int d,shift;vector<B> v;vector<int> reps,next;
    Part(int D,B g,int ofs):d(D),shift(ofs){
        auto c=make(d,g);v=move(c.all);unordered_map<L,int> index;
        // Each summand is spanned by < M/2 consecutive shifts of a polynomial of degree >= M-d.
        // Use a full pair key when building the rotation map (low-word collisions are allowed in this lookup).
        for(int i=0;i<(int)v.size();i++)index[L(v[i])]=i;
        auto find=[&](B a){auto it=index.find(L(a));if(it!=index.end()&&v[it->second]==a)return it->second;
            for(int i=0;i<(int)v.size();i++)if(v[i]==a)return i;throw logic_error("noncyclic component");};
        for(B a:c.reps)reps.push_back(find(a));for(B a:v)next.push_back(find(rot(a,1)));
    }
};
struct Bad{L code;Word support;};
struct Orbit{L code;uint32_t idx;uint8_t shift;};
vector<Part> parts;
L rotateKey(L k){
    L out=0;for(auto& d:parts)out|=L(d.next[(k>>d.shift)&((1u<<d.d)-1)])<<d.shift;return out;
}
int main(int argc,char**argv){
    assert(argc>=4);load(argv[1]);W=atoi(argv[2]);U.init(true);int cap=argc>4?atoi(argv[4]):65;row0=argc>5?atoi(argv[5]):0;assert(row0>=0&&row0<3);
    ifstream in(argv[3]);int np;in>>np;int D=0;
    softFuel=getenv("SOFT_FUEL")?atoi(getenv("SOFT_FUEL")):0;bankBudget=getenv("BANK_BUDGET")?atoi(getenv("BANK_BUDGET")):0;int sample=getenv("BANK_SAMPLE")?atoi(getenv("BANK_SAMPLE")):1; int period=argc>6?atoi(argv[6]):1,classes=argc>7?atoi(argv[7]):0,windowcap=argc>8?atoi(argv[8]):-1;
    bool window=windowcap>=0;B leave=0;
    assert(M%period==0&&period<=13);for(int t=0;t<M;t++)if(classes>>(t%period)&1)leave|=B(1)<<t;for(int i=0;i<np;i++){int d;L a,b;in>>d>>a>>b;parts.emplace_back(d,(B(b)<<64)|a,D);D+=d;}
    assert(in&&D>=24&&D<40);
    if(window){assert(D>=W*(M-pc(leave))/M+1);for(int f=0;f<3;f++)capFibre[f]=windowcap;}
    else for(int f=0;f<row0;f++){int baseD=getenv("MONO_BASE")?atoi(getenv("MONO_BASE")):D;assert(W>=baseD);capFibre[f]=2*(W-baseD);}
    if(const char* c=getenv("CAPS")){int a,b,d;assert(sscanf(c,"%d,%d,%d",&a,&b,&d)==3);capFibre[0]=a;capFibre[1]=b;capFibre[2]=d;}
    buildcovers();deferRank=cap;double start=now();
    Word all;all.fill(ALL);vector<Bad> bad;
    uint64_t nm=0,nw=0;
    bool loaded=false;const char* input=getenv("BAD_INPUT");if(input){
        ifstream f(input,ios::binary);unsigned size;int rr,ww,dd,pp,cc,wc;f.read((char*)&rr,4);f.read((char*)&ww,4);f.read((char*)&dd,4);f.read((char*)&pp,4);f.read((char*)&cc,4);f.read((char*)&wc,4);
        assert(rr==row0&&ww>=W&&dd==D&&pp==period&&cc==classes&&wc==windowcap);f.read((char*)&size,4);bad.resize(size);
        f.read((char*)bad.data(),size*sizeof(Bad));assert(f);loaded=true;}
    for(int first=0;!loaded&&first<np&&!done;first++){
        vector<pair<B,L>> rest{{0,0}};
        for(int j=first+1;j<np;j++){vector<pair<B,L>> next;
            for(auto [v,key]:rest)for(size_t ix=0;ix<parts[j].v.size();ix++)next.emplace_back(v^parts[j].v[ix],key|(L(ix)<<parts[j].shift));
            rest.swap(next);}
        auto& part=parts[first];long long nt=(long long)part.reps.size()*rest.size()*period;
        #pragma omp parallel
        {
            nword=0;
            #pragma omp for schedule(dynamic,16)
            for(long long ix=0;ix<nt;ix+=sample)if(!done){
                auto major=ix/period;int phase=ix%period;int id=part.reps[major/rest.size()];auto [mask,key]=rest[major%rest.size()];
                mask^=part.v[id];key|=L(id)<<part.shift;
                mask=rot(mask,phase)&~leave;for(int step=0;step<phase;step++)key=rotateKey(key);
                deferred=false;solve(restrict_to(all,ALL^mask,row0),0);
                if(deferred){
                    #pragma omp critical(append_bad)
                    bad.push_back({key,deferredSupport});
                }
            }
            #pragma omp atomic
            nw+=nword;
        }
        nm+=(nt+sample-1)/sample;
    }
    cerr<<"planes W="<<W<<" D="<<D<<" cap="<<cap<<" masks="<<nm<<" hard="<<bad.size()<<" words="<<nw<<" bank_seconds="<<now()-start<<"\n";
    if(sample>1){cout<<"SAMPLE\n";return 0;}
    if(done){result();return 0;}
    if(const char* out=getenv("BAD_OUTPUT")){ofstream f(out,ios::binary);unsigned size=bad.size();
        for(int x:{row0,W,D,period,classes,windowcap})f.write((char*)&x,4);f.write((char*)&size,4);f.write((char*)bad.data(),size*sizeof(Bad));assert(f);}
    string phase=getenv("PLANE_PHASE")?getenv("PLANE_PHASE"):"all";
    if(phase=="bank"){cout<<"BANK_COMPLETE\n";return 0;}
    if(phase=="direct" || (window && D==W*(M-pc(leave))/M+1)){
        #pragma omp parallel for schedule(dynamic,1)
        for(size_t i=0;i<bad.size();i++)if(!done)solve(bad[i].support,1);
        cerr<<"direct hard="<<bad.size()<<" seconds="<<now()-start<<"\n";if(done)result();else cout<<(phase=="direct"?"DIRECT_DOMAINS_COMPLETE":"SPARSE_EXCLUDED")<<"\n";return 0;
    }
    if(phase!="single"){vector<Orbit> orbit;vector<L> member(((L(1)<<D)+63)/64);deferRank=9999;
    // Different representatives may describe the same subgroup orbit when a summand has a short period.
    vector<Bad> unique;unordered_set<L> seen;for(auto& e:bad){
        L k=e.code,m=k;for(int t=period;t<M;t+=period){for(int g=0;g<period;g++)k=rotateKey(k);m=min(m,k);if(k==e.code)break;}
        if(seen.insert(m).second)unique.push_back(e);
    }
    bad.swap(unique);vector<unsigned> offsets;vector<Word> rotations;
    for(size_t i=0;i<bad.size();i++){
        offsets.push_back(rotations.size());L a=bad[i].code;for(int k=0;k<M;k+=period){
            Word w;for(int f=0;f<7;f++)w[f]=rot(bad[i].support[f],k);rotations.push_back(w);orbit.push_back({a,(uint32_t)i,(uint8_t)k});member[a/64]|=L(1)<<(a%64);for(int step=0;step<period;step++)a=rotateKey(a);if(a==bad[i].code)break;
        }
    }
    sort(orbit.begin(),orbit.end(),[](auto a,auto b){return a.code<b.code;});
    vector<uint32_t> rank(member.size());uint32_t sum=0;for(size_t i=0;i<member.size();i++){rank[i]=sum;sum+=__builtin_popcountll(member[i]);}assert(sum==orbit.size());
    int shards=getenv("PLANE_SHARDS")?atoi(getenv("PLANE_SHARDS")):1,part=getenv("PLANE_PART")?atoi(getenv("PLANE_PART")):0;
    assert(shards>0&&part>=0&&part<shards);pairLimit=getenv("PAIR_CUT")?atoi(getenv("PAIR_CUT")):0;vector<Word> pending;
    uint64_t nplanes=0,nkern=0;
    const int highBits=min(12,D-10),loBits=D-highBits,nb=1<<highBits;
    vector<unsigned> begin(nb+1);unsigned cursor=0;for(int h=0;h<=nb;h++){
        while(cursor<orbit.size()&&(orbit[cursor].code>>loBits)<unsigned(h))cursor++;begin[h]=cursor;
    }
    vector<vector<unsigned>> anchors(nb);for(size_t i=0;i<bad.size();i++)anchors[bad[i].code>>loBits].push_back(i);
    if(getenv("LOW_ENGINE") && D<=32 && !window){
        int Lbits=parts[0].d,groups=1<<Lbits,range=1<<(D-Lbits);assert(Lbits<=16 && range<=(1<<22));
        vector<vector<Orbit>> buck(groups);for(auto& e:orbit)buck[e.code&(groups-1)].push_back(e);
        vector<int> ids,lookup(groups,-1);for(auto& a:bad){int l=a.code&(groups-1);if(lookup[l]<0){lookup[l]=ids.size();ids.push_back(l);}}
        vector<vector<uint64_t>> active(ids.size(),vector<L>((range+63)/64));
        vector<vector<int>> where(ids.size(),vector<int>(range));
        for(size_t i=0;i<bad.size();i++){int l=lookup[bad[i].code&(groups-1)],h=bad[i].code>>Lbits;where[l][h]=i;active[l][h/64]|=L(1)<<(h%64);}
        #pragma omp parallel
        {
            nkernel=0;
            #pragma omp for schedule(dynamic,8) reduction(+:nplanes)
            for(int pass=0;pass<int(ids.size())*groups;pass++)if(!done&&pass%shards==part){
                int aa=pass/groups,bl=pass%groups,cl=ids[aa]^bl;if(bl>cl)continue;
                const auto& flag=active[aa];auto& wh=where[aa];
                // The leading cyclic summand has few normalized values. Join the other two members against this small anchor table.
                for(auto& b:buck[bl]){unsigned bh=b.code>>Lbits;for(auto& c:buck[cl]){
                    unsigned h=bh^(c.code>>Lbits);if(!(flag[h/64]>>(h%64)&1))continue;
                    int i=wh[h];if(b.idx<unsigned(i)||c.idx<unsigned(i)||(bl==cl&&b.code>=c.code))continue;
                    auto& a=bad[i];auto& second=rotations[offsets[b.idx]+b.shift/period];auto& third=rotations[offsets[c.idx]+c.shift/period];Word allow;
                    for(int f=0;f<7;f++)allow[f]=a.support[f]&second[f]&third[f];
                    nplanes++;deferred=false;pairPass=true;solve(allow,1);pairPass=false;if(deferred){
                        #pragma omp critical(append_pending)
                        pending.push_back(deferredSupport);
                    }
                }}
            }
            #pragma omp atomic
            nkern+=nkernel;
        }
    }else{
    #pragma omp parallel
    {
        nkernel=0;
        #pragma omp for schedule(dynamic,1) reduction(+:nplanes)
        for(int ah=0;ah<nb;ah++)if(ah%shards==part&&!anchors[ah].empty()&&!done){
            // Tiling the two high keys keeps the whole XOR-membership slab in private cache.
            for(int bh=0;bh<nb;bh++){
                int ch=ah^bh;if(bh>ch)continue;
                for(unsigned i:anchors[ah]){
                    const auto& a=bad[i];for(unsigned j=begin[bh];j<begin[bh+1];j++){
                        const auto& b=orbit[j];L c=a.code^b.code;
                        if(!(member[c/64]>>(c%64)&1)||b.idx<i||(bh==ch&&b.code>=c))continue;
                        auto& z=orbit[rank[c/64]+__builtin_popcountll(member[c/64]&((L(1)<<(c%64))-1))];
                        if(z.idx<i)continue;
                        Word allow;auto& other=rotations[offsets[b.idx]+b.shift/period];auto& third=rotations[offsets[z.idx]+z.shift/period];
                        for(int f=0;f<7;f++)allow[f]=a.support[f]&other[f]&third[f];
                        nplanes++;deferred=false;pairPass=true;solve(allow,1);pairPass=false;if(deferred){
                            #pragma omp critical(append_pending)
                            pending.push_back(deferredSupport);
                        }
                    }
                }
            }
        }
        #pragma omp atomic
        nkern+=nkernel;
    }
    }
    if(!pending.empty()&&!done){
        sort(pending.begin(),pending.end());pending.erase(std::unique(pending.begin(),pending.end()),pending.end());
        const char* name=getenv("PAIR_OUTPUT");assert(name);ofstream f(name,ios::binary);int n=pending.size();f.write((char*)&n,4);f.write((char*)pending.data(),n*sizeof(Word));assert(f);
        cerr<<"pending_domains="<<n<<" planes="<<nplanes<<" seconds="<<now()-start<<"\n";cout<<"PENDING_PLANES\n";return 0;
    }
    if(shards!=1&&!done){cerr<<"plane_part="<<part<<"/"<<shards<<" planes="<<nplanes<<" seconds="<<now()-start<<"\n";cout<<"PLANE_PART_COMPLETE\n";return 0;}
    cerr<<"planes_checked="<<nplanes<<" nonzero_kernels="<<nkern<<" seconds="<<now()-start<<"\n";
    }
    if(phase=="planes"&&!done){cout<<"PLANES_COMPLETE\n";return 0;}
    if(!window && W>=D-1 && !done){
        // For D-1 occupied times the nullspace contains a nonzero selector, and 2(D-1)<=2W-w_mono.
        capFibre[row0]=2*(W-(D-1));
        #pragma omp parallel for schedule(dynamic,1)
        for(size_t i=0;i<bad.size();i++)if(!done)solve(bad[i].support,1);
        cerr<<"single-hard="<<bad.size()<<" mono-cap="<<capFibre[row0]<<" seconds="<<now()-start<<"\n";
    }
    // If D<=W an additional global search with w_mono<=2(W-D) completes the certificate.
    if(phase=="single"&&!done)cout<<"SINGLES_COMPLETE\n";else if(window&&!done)cout<<"SPARSE_EXCLUDED\n";else if(W>=D&&!done)cout<<"CORE_EXCLUDED\n";else result();
}
