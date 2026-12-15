#include "common.hpp"
#include <climits>
#include <queue>
#include <memory>
constexpr int NS=10,FULL=1023;
Slice& sl(int v){return v<7?U:V;}
int known(int v,int fixed){return v<7?fixed>>7:fixed&127;}
int sz(int v){return v<7?7:3;}
int ne(int v,int e){return v<7?7+e:e;}
struct Linear{
    Word h[273]{},x[273]{};
    vector<Word> ker;
    void build(int mask){
        int cell[3],n=0;for(int j=0;j<7&&n<3;j++)if(mask>>j&1)cell[n++]=j;
        assert(n==3);
        for(int q=0;q<273;q++){
            Word a{},b{};for(int j=0;j<3;j++)a[j]=V.col[q][cell[j]];
            b[q/M]=B(1)<<(q%M);
            int t;while((t=top(a))>=0&&h[t][t/M]){add(a,h[t]);add(b,x[t]);}
            if(t<0)ker.push_back(b);else{h[t]=a;x[t]=b;}
        }
    }
    bool solve(Word a,Word& b)const{
        int t;while((t=top(a))>=0){if(!h[t][t/M])return false;add(a,h[t]);add(b,x[t]);}return true;
    }
};
unique_ptr<Linear> lin[128];
uint32_t keyhash(B a,B b){
    L x=L(a)*0x9e3779b97f4a7c15ULL+L(a>>64)*0x956f0e45fe0921cbULL+
        L(b)*0xda942042e4dd58b5ULL+L(b>>64)*0xa24baed4963ee407ULL;
    x^=x>>29;x*=0x9e3779b97f4a7c15ULL;return x>>(64-22);
}
struct Filter{
    vector<uint8_t> minwt,flags,marked;
    Filter(bool marks):minwt(1<<22,4),flags(1<<22),marked(marks?(1<<22):0){}
    void record(unsigned h,int w,int par){
        minwt[h]=min<int>(minwt[h],w);flags[h]|=1<<w;
        if(!marked.empty())marked[h^((unsigned(par)*0x9e3779b9u)>>(32-22))]|=1<<w;
    }
    void put(B a,B b,int w,int par){
        B bits=a?a:b;if(!bits){record(0,w,par);return;}
        for(B x=bits;x;x&=x-1){int k=M-low(x);
            unsigned h=keyhash(rot(a,k),rot(b,k));record(h,w,par);}
    }
    int options(B a,B b,int par)const{
        B v=a?a:b;int k=v?M-low(v):0;unsigned h=v?keyhash(rot(a,k),rot(b,k)):0;
        return par<0?flags[h]:marked[h^((unsigned(par)*0x9e3779b9u)>>(32-22))];
    }
    int get(B a,B b)const{
        B v=a?a:b;if(!v)return minwt[0];int k=M-low(v);return minwt[keyhash(rot(a,k),rot(b,k))];
    }
};
unique_ptr<Filter> fil[2][7][7];int emptylb[2][128];
int distab[2][7][M];
void catalogs(int side){
    Slice& d=side?V:U;
    vector<pair<int,int>> jobs;
    for(int e=0;e<d.E;e++)for(int f=e;f<d.E;f++)jobs.emplace_back(e,f);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(int)jobs.size();i++){
        auto [e,f]=jobs[i];auto& ptr=fil[side][e][f];ptr=make_unique<Filter>(side==0);
        // Include each translated shape with every possible set vertex as its lookup anchor.
        for(int q=0;q<d.F*M;q+=M){
            B a=d.col[q][e],b=d.col[q][f];int par=q/M<3?1<<(q/M):0;ptr->put(a,b,1,par);
            for(int p=q+1;p<d.F*M;p++){
                B c=a^d.col[p][e],z=b^d.col[p][f];int p2=par^(p/M<3?1<<(p/M):0);ptr->put(c,z,2,p2);
                for(int t=p+1;t<d.F*M;t++)ptr->put(c^d.col[t][e],z^d.col[t][f],3,p2^(t/M<3?1<<(t/M):0));
            }
        }
    }
    for(int e=0;e<d.E;e++){
        int* distances=distab[side][e];fill(distances,distances+M,1000);distances[0]=0;queue<int> todo;todo.push(0);
        while(!todo.empty()){int p=todo.front();todo.pop();for(B a=d.adj[e][p];a;a&=a-1){
            int q=low(a);if(distances[q]>distances[p]+1){distances[q]=distances[p]+1;todo.push(q);}
        }}
    }
}
// Complete cell distance for <=8 odd positions. Pair endpoints along shortest paths or end at a monomial.
int pairing(int side,int e,B x){
    if(!x)return 0;int p=low(x);x&=x-1;bool mono=(side?V:U).mono[e];int best=mono?1+pairing(side,e,x):1000;
    for(B a=x;a;a&=a-1){int q=low(a),k=distab[side][e][(q+M-p)%M];
        if(k<(mono?2:1000))best=min(best,k+pairing(side,e,x^(B(1)<<q)));
    }return best;
}
int onelb(int side,int e,B x){
    Slice& d=side?V:U;
    if(!x)return fil[side][e][e]->get(0,0);
    int n=pc(x);if((n&1)&&!d.mono[e])return 1000;
    static thread_local struct {B x=0;int b=0;} cache[2][7][512];
    auto& h=cache[side][e][(L(x)*0x9e3779b97f4a7c15ULL+L(x>>64)*0x94d049bb133111ebULL)>>(64-9)];
    if(h.x==x)return h.b;
    int b=0;
    if(n<=8)b=pairing(side,e,x);
    else{int iso=0;for(B a=x;a;a&=a-1)iso+=!(x&d.adj[e][low(a)]);b=(n+iso+1)/2;}
    h={x,b};return b;
}
int lb(int v,int mask,const Word& a){
    int side=v>=7,b=1;
    for(int e=0;e<sl(v).E;e++)if(mask>>e&1){
        b=max(b,onelb(side,e,a[e]));
        for(int f=e+1;f<sl(v).E;f++)if(mask>>f&1)b=max(b,fil[side][e][f]->get(a[e],a[f]));
    }
    bool zero=true;for(int e=0;e<sl(v).E;e++)if(mask>>e&1)zero&=!a[e];
    if(zero)b=max(b,emptylb[side][mask]);
    return b;
}
int attainable(int v,int known,const Word& target,int par){
    int side=v>=7,flags=14;
    for(int e=0;e<sl(v).E;e++)if(known>>e&1){
        flags&=fil[side][e][e]->options(target[e],target[e],par);
        for(int f=e+1;f<sl(v).E&&flags;f++)if(known>>f&1)flags&=fil[side][e][f]->options(target[e],target[f],par);
    }
    return flags;
}
int roundfloor(int v,int known,const Word& target,int floor){
    if(floor>3||!known)return floor;
    int flags=attainable(v,known,target,v>=3&&v<7?0:-1);
    while(floor<=3&&!(flags>>floor&1))floor++;
    return floor;
}
struct State{
    Word target[NS]{},word[NS]{};
    int lo[NS]{},fixed=0,spent=0;
};
long long nodes=0,local=0,roots=0;
int overlap[1911]{};
#pragma omp threadprivate(nodes,local,roots,overlap)
void search(const State&);
int vbias=-2,knownbonus=2;
int priority(int v,int fixed){
    int k=__builtin_popcount(known(v,fixed));
    if(v>=7&&k>=3)return -2000;
    return (k?-knownbonus*k:1)+(v>=7?vbias:0);
}
void accept(const State& s,int v,const Word& w,const Word& sig,int wt,bool event){
    if(wt<s.lo[v]||s.spent+wt>W||done)return;
    // In columns 3..6 every V entry is binomial. Parity of the three diagonal U fibres is therefore even.
    if(v>=3&&v<7&&((pc(w[0])|pc(w[1])|pc(w[2]))&1))return;
    auto& d=sl(v);int k=known(v,s.fixed);for(int e=0;e<d.E;e++)if(k>>e&1&&sig[e]!=s.target[v][e])return;
    State a=s;a.spent+=wt;a.fixed|=1<<v;a.word[v]=w;
    if(event){int score=wt+priority(v,s.fixed);
        for(int u=0;u<NS;u++)if(!(a.fixed>>u&1))a.lo[u]=max(a.lo[u],score-priority(u,s.fixed)+int(u<v));}
    int need=a.spent;for(int u=0;u<NS;u++)if(!(a.fixed>>u&1))need+=a.lo[u];if(need>W)return;
    for(int e=0;e<d.E;e++)if(!(k>>e&1)){
        int u=ne(v,e);int j=v<7?v:v-7;
        a.target[u][j]=sig[e];int next=roundfloor(u,known(u,a.fixed),a.target[u],max(a.lo[u],lb(u,known(u,a.fixed),a.target[u])));
        need+=next-a.lo[u];a.lo[u]=next;if(need>W)return;
    }
    // Some minimum logical minimizes U weight among ties; flipping any supplied stabilizer cannot improve that pair.
    int delta=32+int(v<7);bool ok=true;int touched[637],n=0;
    for(int f=0;f<d.F;f++)for(B b=w[f];b;b&=b-1){
        int q=globalq(v,M*f+low(b));touched[n++]=q;
        for(int r:stabinc[q]){overlap[r]+=delta;if(2*overlap[r]>threshold[r])ok=false;}
    }
    if(ok)search(a);
    for(int i=0;i<n;i++)for(int r:stabinc[touched[i]])overlap[r]-=delta;
}
int triple(int mask){int part=0;for(int k=0;k<3;k++){int bit=mask&-mask;part|=bit;mask^=bit;}return part;}
template<class Fn>void affine(int mask,const Word& target,Fn fn){
    int p=triple(mask),z=0;Word rhs{},w{};
    for(int e=0;e<7;e++)if(p>>e&1)rhs[z++]=target[e];
    auto& l=*lin[p];if(!l.solve(rhs,w))return;
    for(int i=0;i<(1<<l.ker.size());i++){
        if(i)add(w,l.ker[__builtin_ctz(i)]);fn(w);
    }
}
Word syndrome(const Slice& d,const Word& w){
    Word a{};for(int f=0;f<d.F;f++)for(B b=w[f];b;b&=b-1)add(a,d.col[M*f+low(b)]);return a;
}
struct List{
    const State& s;int v,k,cap;bool event;Slice& d;
    void rec(Word& w,Word& sig,Word ban,int wt){
        local++;if(done)return;int left=cap-wt;
        int e0=-1,t0=0;Word rem{};
        for(int e=0;e<d.E;e++)if(k>>e&1){
            B x=rem[e]=s.target[v][e]^sig[e];if(x){
                if((pc(x)+1)/2>left||onelb(v>=7,e,x)>left)return;
                if(e0<0){e0=e;t0=low(x);}
            }
        }
        int par=-1;
        if(v>=3&&v<7){par=(pc(w[0])&1)|((pc(w[1])&1)<<1)|((pc(w[2])&1)<<2);
            if(__builtin_popcount(unsigned(par))>left)return;}
        if(left<=3&&e0>=0){
            int flags=attainable(v,k,rem,par);
            int minExtra=max(1,s.lo[v]-wt);
            if(minExtra>left||!(flags&((2<<left)-(1<<minExtra))))return;
        }
        if(left<=3&&e0>=0)for(int e=0;e<d.E;e++)if(k>>e&1)
            for(int f=e+1;f<d.E;f++)if((k>>f&1)&&fil[v>=7][e][f]->get(rem[e],rem[f])>left)return;
        if(e0<0){accept(s,v,w,sig,wt,event);if(!left||left<emptylb[v>=7][k])return;}
        if(!left)return;
        auto branch=[&](int q){int f=q/M;B bit=B(1)<<(q%M);if(ban[f]&bit)return;
            ban[f]|=bit;w[f]^=bit;add(sig,d.col[q]);rec(w,sig,ban,wt+1);add(sig,d.col[q]);w[f]^=bit;};
        // A solution uses some remaining symbol at any odd vertex. Branch on its first selected symbol.
        if(e0>=0){for(int q:d.inc[e0][t0])branch(q);}
        // A new homogeneous piece begins at its least unused symbol.
        else for(int q=0;q<d.F*M;q++)branch(q);
    }
};
struct Choice{int v,cap;bool event;};
vector<Choice> choices(const State& s){
    int need=s.spent;vector<int> vs;for(int v=0;v<NS;v++)if(!(s.fixed>>v&1)){need+=s.lo[v];vs.push_back(v);}
    if(need>W)return {};
    for(int v:vs)if(v>=7&&__builtin_popcount(known(v,s.fixed))>=3)return {{v,W-need+s.lo[v],false}};
    if(vs.size()==1)return {{vs[0],W-s.spent,false}};
    int caps[NS];for(int v:vs)caps[v]=s.lo[v]-1;
    // The first W-need+1 feasible weight events include the least actual event; otherwise too much slack is spent.
    for(int i=0;i<=W-need;i++){
        int best=vs[0];for(int v:vs)if(caps[v]+priority(v,s.fixed)<caps[best]+priority(best,s.fixed))best=v;caps[best]++;
    }
    vector<Choice> c;for(int v:vs)if(caps[v]>=s.lo[v])c.push_back({v,caps[v],true});return c;
}
void search(const State& s){
    nodes++;if(done)return;
    if(s.fixed==FULL){
        vector<int> qs;for(int v=0;v<NS;v++)for(int f=0;f<sl(v).F;f++)
            for(B b=s.word[v][f];b;b&=b-1)qs.push_back(globalq(v,M*f+low(b)));
        submit(qs);return;
    }
    for(auto [v,cap,ev]:choices(s)){
        int k=known(v,s.fixed);if(v>=7&&__builtin_popcount(k)>=3){
            affine(k,s.target[v],[&](const Word& w){int wt=weight(w);if(wt>=s.lo[v]&&wt<=cap)accept(s,v,w,syndrome(V,w),wt,ev);});
        }else{List l{s,v,k,cap,ev,sl(v)};Word w{},sig{};l.rec(w,sig,{},0);}
    }
}
#include "homogeneous.hpp"
void init(){
    U.init(true);V.init(false);catalogs(0);catalogs(1);
    for(int k=0;k<128;k++)if(__builtin_popcount(k)==3){lin[k]=make_unique<Linear>();lin[k]->build(k);assert(lin[k]->ker.size()<15);}
    for(int side=0;side<2;side++){
        int E=side?7:3;for(int k=0;k<(1<<E);k++){
            emptylb[side][k]=lb(side?7:0,k,{});
            if(side&&__builtin_popcount(k)>=3){
                int b=1000;affine(k,{},[&](const Word& w){int wt=weight(w);if(!wt)return;auto a=syndrome(V,w);
                    for(int e=0;e<7;e++)if((k>>e&1)&&a[e])return;b=min(b,wt);});
                emptylb[side][k]=max(emptylb[side][k],b);
            }
        }
    }
}
#include "vroot.hpp"
struct Job{int active,v,cap,q;bool ev;int second=-1;};
State initial(int active){
    State a;a.fixed=FULL^active;for(int v=0;v<NS;v++)if(active>>v&1)a.lo[v]=emptylb[v>=7][known(v,a.fixed)];return a;
}
int main(int argc,char**argv){
    if(getenv("VBIAS"))vbias=atoi(getenv("VBIAS"));if(getenv("KB"))knownbonus=atoi(getenv("KB"));
    assert(argc==3);load(argv[1]);W=atoi(argv[2]);double t=now();init();homoFloors();makeInteractions();vector<Job> jobs;
    // V-only solutions have zero image in all seven cells. The exact homogeneous affine minimum handles this case.
    if(emptylb[1][127]<=W){affine(127,{},[&](const Word& w){
        auto a=syndrome(V,w);if(top(a)>=0||weight(w)>W)return;
        for(int v=7;v<10;v++){vector<int> q;for(int f=0;f<3;f++)for(B b=w[f];b;b&=b-1)q.push_back(globalq(v,M*f+low(b)));submit(q);}
    });}
    for(int active=1;active<=FULL;active++)if((active&127)&&(active>>7)){
        State a=initial(active);for(auto [v,cap,ev]:choices(a)){
            if(v>=7&&__builtin_popcount(known(v,a.fixed))>=3)jobs.push_back({active,v,cap,-1,ev});
            else for(int q=0;q<sl(v).F*M;q+=sym?M:1){
                if(sym&&known(v,a.fixed)==0&&cap>=2){
                    jobs.push_back({active,v,cap,q,ev,-2});
                    for(int p=q+1;p<sl(v).F*M;p++)jobs.push_back({active,v,cap,q,ev,p});
                }else jobs.push_back({active,v,cap,q,ev,-1});
            }
        }
    }
    long long ns=0,nl=0,nr=0;static long long st[8][4][2]{},ll[8][4][2]{};
    #pragma omp parallel
    {
        #pragma omp for schedule(dynamic)
        for(size_t i=0;i<jobs.size();i++)if(!done){
            auto j=jobs[i];
            if(getenv("ONLYSIDE") && (j.v>=7)!=atoi(getenv("ONLYSIDE")))continue;
            if(getenv("ONLYMASK") && j.active!=atoi(getenv("ONLYMASK")))continue;
            roots++;State a=initial(j.active);if(j.q<0){search(a);continue;}
            int v=j.v,k=known(v,a.fixed);Word w{},ban{},sig=sl(v).col[j.q];w[j.q/M]=B(1)<<(j.q%M);
            // Rotate the least occupied fibre so one selected time is zero, only under a verified row-set symmetry.
            for(int q=0;q<=j.q;q++)ban[q/M]|=B(1)<<(q%M);
            long long s0=nodes,l0=local;
            if(v>=7 && k==0 && j.cap*maxInteraction<255) vRoot(a,v,j.cap,j.q,j.second,j.ev);
            else{
                List l{a,v,k,j.cap,j.ev,sl(v)};
                if(j.second==-2)accept(a,v,w,sig,1,j.ev);
                else if(j.second<0)l.rec(w,sig,ban,1);
                else{
                    int p=j.second;w[p/M]|=B(1)<<(p%M);add(sig,sl(v).col[p]);
                    for(int h=j.q+1;h<=p;h++)ban[h/M]|=B(1)<<(h%M);l.rec(w,sig,ban,2);
                }
            }
            if(getenv("PROFILE")){int nu=__builtin_popcount(j.active&127),nv=__builtin_popcount(j.active>>7);
                __atomic_fetch_add(&st[nu][nv][v>=7],nodes-s0,__ATOMIC_RELAXED); __atomic_fetch_add(&ll[nu][nv][v>=7],local-l0,__ATOMIC_RELAXED);
            }
        }
        #pragma omp critical(totals)
        {ns+=nodes;nl+=local;nr+=roots;}
    }
    if(getenv("PROFILE"))for(int u=1;u<=7;u++)for(int v=1;v<=3;v++)for(int side=0;side<2;side++)if(st[u][v][side]||ll[u][v][side])cerr<<u<<" "<<v<<" "<<side<<" states "<<st[u][v][side]<<" local "<<ll[u][v][side]<<"\n";
    cerr<<"mixed W="<<W<<" roots="<<nr<<" states="<<ns<<" local="<<nl<<" seconds="<<now()-t<<"\n";if((getenv("ONLYSIDE")||getenv("ONLYMASK"))&&!done)cout<<"SAMPLE\n";else result();
}
