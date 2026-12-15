#include "common.hpp"
using B=array<U,9>;constexpr int NS=14, MASK=(1<<14)-1;
int countw(const B& a){int w=0;for(U x:a)w+=pc(x);return w;}
bool direct=false;int priority0=12,priorityStep=3;
struct Lin{
 struct Pair{B s{},w{};};vector<Pair> piv;vector<B> ker;
};
#include "local2.hpp"
#include "small_catalog.hpp"
struct Type{
 SmallCatalog catalog;
 LocalFilter filter;U edge[9][45][9]{};int inverse[9][45][9]{};

 int F,E;int off[9][9]{};int zero[512]{};vector<Lin> lin;
 void toggle(B& s,int f,int t,int mask)const{for(int a=mask;a;a&=a-1){int e=tz(a);s[e]^=edge[f][t][e];}}
 B sign(const B&w)const{B s{};for(int f=0;f<F;f++)if(w[f])for(int e=0;e<E;e++)s[e]^=rot(w[f],off[e][f]);return s;}
 static int top(const B&s,int mask){while(mask){int e=31-__builtin_clz(mask);if(s[e])return e*M+63-__builtin_clzll(s[e]);mask^=1<<e;}return -1;}
 int zeroCells(const B&s,int mask)const{int a=0;for(int e=0;e<E;e++)if((mask>>e&1)&&!s[e])a|=1<<e;return a;}
 void prep(){
 for(int f=0;f<F;f++)for(int t=0;t<M;t++)for(int e=0;e<E;e++){
   int u=(t+off[e][f])%M;edge[f][t][e]=U(1)<<u;inverse[e][u][f]=t;
 }
 catalog.build(*this); filter.init(F,E,off);
 lin.resize(1<<E);
 #pragma omp parallel for schedule(dynamic)
 for(int k=1;k<(1<<E);k++){
 auto &l=lin[k];if((pc(k)+1)<F)continue;
 l.piv.resize(E*M);
 for(int f=0;f<F;f++)for(int t=0;t<M;t++){
 B s{},w{};w[f]=U(1)<<t;toggle(s,f,t,k);int p;
 while((p=top(s,k))>=0 && l.piv[p].s[p/M]){const auto& x=l.piv[p];for(int e=0;e<E;e++)s[e]^=x.s[e];for(int i=0;i<F;i++)w[i]^=x.w[i];}
 if(p>=0)l.piv[p]={s,w};else l.ker.push_back(w);
 }
 if(l.ker.size()>12){l.ker.clear();l.piv.clear();}
 }
 }
 bool small(int k)const{return !lin[k].piv.empty();}
 template<class Emit>void affine(const B&s,int k,Emit emit)const{
 const auto& l=lin[k];B v=s,w{};int p;
 while((p=top(v,k))>=0){const auto& c=l.piv[p];if(!c.s[p/M])return;
 for(int e=0;e<E;e++)v[e]^=c.s[e];for(int f=0;f<F;f++)w[f]^=c.w[f];}
 for(int i=0;i<(1<<(int)l.ker.size());i++){
 if(i){auto& a=l.ker[__builtin_ctz(i)];for(int f=0;f<F;f++)w[f]^=a[f];}emit(w);}
 }
 int lower(const B&s,int mask,int parity,int newest,int prior)const{
 int z=zeroCells(s,mask);int lb=max(prior,z?zero[z]:1);
 if(z==mask)return max(lb,parity?1:2);
 int e0=-1;for(int e=0;e<E;e++)if((mask>>e&1)&&s[e]){lb=max(lb,pc(s[e]));e0=e;}
 // An unmatched singleton (pair) cannot realise an odd (even) target of weight one (two).
 if(!direct && lb<=(parity?1:2)){
 U x=s[e0];int t0=tz(x),t1=parity?t0:tz(x&(x-1));bool works=false;
 for(int f=0;f<F&&!works;f++){int t=(M+t0-off[e0][f])%M;
 for(int g=0;g<(parity?1:F)&&!works;g++){int u=(M+t1-off[e0][g])%M;bool ok=true;
 for(int a=mask;a&&ok;a&=a-1){int e=tz(a);U v=U(1)<<((t+off[e][f])%M);
 if(!parity)v^=U(1)<<((u+off[e][g])%M);ok=v==s[e];}works=ok;}}
 if(!works)lb=parity?3:4;
 }
 if(lb<=3&&pc(mask)>=2){
 bool possible=false;B ban{};
 catalog.each(*this,s,mask,3,ban,[&](const int*,int n){return possible=n>=lb&&(n%2)==parity;});
 if(possible)return lb;lb=parity?5:4;}
 return filter.bound(s,mask,parity,lb,newest);
 }
} ty[2];
long long local=0,states=0,masks=0;
#pragma omp threadprivate(local,states,masks)
template<class Emit>struct List{
 const Type& d;int known,cap;Emit emit;bool halt=false;
 void rec(B& s,B& w,B ban,int used){
 local++;if(halt||found)return;int left=cap-used,maxwt=0,e0=-1;
 if(left<=3&&pc(known)>=2){
 d.catalog.each(d,s,known,left,ban,[&](const int* p,int n){
 if(used+n){B x=w;for(int i=0;i<n;i++)x[p[i]/45]^=U(1)<<(p[i]%45);halt=emit(x,used+n);}
 return halt||found;});return;
 }
 for(int a=known;a;a&=a-1){int e=tz(a);int k=pc(s[e]);if(k>maxwt){e0=e;maxwt=k;}}
 // Each symbol changes one bit in each known cell, so even the largest residual mask needs that many symbols.
 if(maxwt>left)return;
 if(left>=3 && e0>=0)for(int a=known&~(1<<e0);a;a&=a-1){
 int e=tz(a),required=maxwt+pc(s[e])-left;
 // At least required disjoint joins between marked vertices are necessary to fit in left symbols.
 if(required>0 && d.filter.reach(e0,e,s[e0],s[e])<required)return;
 }

 int tight=0;if(maxwt==left&&left)for(int a=known;a;a&=a-1){int e=tz(a);if(pc(s[e])==left)tight|=1<<e;}

 if(e0<0){
 if(used){if(emit(w,used))halt=true;if(halt||found)return;}
 if(left<(known?2:1))return;
 // With all constraints closed, each further nonempty completion has a least unused bit.
 for(int f=0;f<d.F;f++)for(U u=ALL&~ban[f];u&&!halt&&!found;u&=u-1){
 int t=tz(u);U b=U(1)<<t;ban[f]|=b;w[f]^=b;d.toggle(s,f,t,known);rec(s,w,ban,used+1);d.toggle(s,f,t,known);w[f]^=b;
 }
 }else{
 int t0=tz(s[e0]);
 // At an odd target position at least one incident symbol is selected. Branch on the first such symbol.
 for(int f=0;f<d.F&&!halt&&!found;f++){int t=d.inverse[e0][t0][f];U b=U(1)<<t;if(ban[f]&b)continue;
 bool ok=true;for(int a=tight&~(1<<e0);a&&ok;a&=a-1){int e=tz(a);ok=(s[e]&d.edge[f][t][e]);}
 if(!ok)continue;
 ban[f]|=b;w[f]^=b;d.toggle(s,f,t,known);rec(s,w,ban,used+1);d.toggle(s,f,t,known);w[f]^=b;}
 }
 }
 void start(B s,bool anchor){
 if(!direct && d.small(known)){d.affine(s,known,[&](const B&w){int n=countw(w);if(!halt&&n&&n<=cap)halt=emit(w,n);});return;}
 B w{},ban{};
 if(!anchor){rec(s,w,ban,0);return;}
 // A cyclic translate puts a symbol of the first occupied fibre at t=0.
 for(int f=0;f<d.F&&!halt&&!found;f++){
 ban[f]=w[f]=1;d.toggle(s,f,0,known);rec(s,w,ban,1);d.toggle(s,f,0,known);w[f]=0;ban[f]=ALL;
 }
 }
};
template<class F>void list(const Type& d,int k,int cap,const B&s,bool anchor,F emit){List<F> l{d,k,cap,emit};l.start(s,anchor);}
void zeroes(Type& d){
 d.zero[0]=1;
 #pragma omp parallel for schedule(dynamic)
 for(int k=1;k<(1<<d.E);k++){
 if(d.small(k)){int b=1000;d.affine({},k,[&](const B&w){int n=countw(w);if(n)b=min(b,n);});d.zero[k]=b;continue;}
 int b=2;
 // A nonempty slice constrained by at least one zero cell has even weight.
 for(;b<=min(W,8);b+=2){bool yes=false;list(d,k,b,{},true,[&](const B&,int){return yes=true;});if(yes)break;}
 d.zero[k]=b;
 }
}
struct State{array<B,NS> target{},word{};int floor[NS]{},fixed=0,spent=0,parity=0;};
inline int known(int v,int fixed){return v<9?fixed>>9:fixed&511;}
inline int side(int v){return v>=9;}
inline int globalq(int v,int f,int t){return M*(v<9?9*f+v:81+5*(v-9)+f)+t;}
vector<int> incidence[N];int threshold[2025];
unsigned short overlap[2025]{};
#pragma omp threadprivate(overlap)
struct Job {const State* initial;int v;B w;int wt;};
State initState[MASK+2];
vector<Job> jobs;
void search(const State&s,bool root,const Job* one=nullptr){
 if(found)return;states++;
 if(s.fixed==MASK){vector<int>qs;for(int v=0;v<NS;v++)for(int f=0;f<ty[side(v)].F;f++)for(U u=s.word[v][f];u;u&=u-1)qs.push_back(globalq(v,f,tz(u)));submit(qs);return;}
 int vs[NS],pr[NS]{},cap[NS]{},n=0,sum=s.spent;
 for(int v=0;v<NS;v++)if(!(s.fixed>>v&1)){vs[n++]=v;int k=known(v,s.fixed);auto&d=ty[side(v)];
 sum+=s.floor[v];cap[v]=s.floor[v]-2;
 int largest=0;for(int w=k;w;w&=w-1)largest=max(largest,pc(s.target[v][tz(w)]));
 // With one cell fixed, m marked positions prescribe m hits, leaving only (weight-m)/2 free pairs.
 pr[v]=(d.small(k)?-1000:(k?-priorityStep*pc(k):priority0))-(v>=9)-largest/2;}
 if(sum>W)return;
 // Each skipped feasible weight event costs at least two qubits by the common parity.
 // The earliest actual (weight+priority,index) must occur before the budget of skipped weight events runs out.
 for(int z=sum;z<=W;z+=2){int best=vs[0];for(int j=1;j<n;j++){int v=vs[j];if(cap[v]+pr[v]<cap[best]+pr[best])best=v;}cap[best]+=2;}
 for(int i=0;i<n&&!found;i++){int v=vs[i];if(cap[v]<s.floor[v])continue;
 const Type& d=ty[side(v)];int k=known(v,s.fixed);if(one&&one->v!=v)continue;
 auto accept=[&](const B& w,int wt){
 if(wt<s.floor[v] || (wt&1)!=s.parity)return false;
 if(root&&!one){
 #pragma omp critical(rootjob)
 jobs.push_back({&s,v,w,wt});return false;}
 const int fixed=s.fixed|(1<<v);int floors[NS];int need=s.spent+wt;
 for(int j=0;j<n;j++){int u=vs[j];if(u==v)continue;
 int b=max(s.floor[u],wt+pr[v]-pr[u]+int(u<v));b+=(b^s.parity)&1;floors[u]=b;need+=b;}
 if(need>W)return false;
 B sig=d.sign(w);int rev=v<9?v:v-9;
 for(int j=0;j<n;j++){int u=vs[j];if(side(v)==side(u))continue;
 int k=known(u,fixed);int e=u<9?u:u-9;int b;
 if((k&(k-1))==0)b=sig[e]?pc(sig[e]):2;
 else{B t=s.target[u];t[rev]=sig[e];b=ty[side(u)].lower(t,k,s.parity,rev,floors[u]);}
 b=max(b,floors[u]);b+=(b^s.parity)&1;need+=b-floors[u];floors[u]=b;
 // Account for every remaining floor before testing the first cost increase.
 if(need>W)return false;}
 // A minimum representative of least U-weight cannot be improved by an actual stabilizer flip.
 int inc=32+(v<9);bool ok=true;for(int f=0;f<d.F;f++)for(U p=w[f];p;p&=p-1)for(int h:incidence[globalq(v,f,tz(p))]){overlap[h]+=inc;if(2*overlap[h]>threshold[h])ok=false;}
 if(ok){
 State a=s;a.fixed=fixed;a.spent+=wt;a.word[v]=w;
 for(int j=0;j<n;j++){int u=vs[j];if(u==v)continue;a.floor[u]=floors[u];
 if(side(v)!=side(u))a.target[u][rev]=sig[u<9?u:u-9];}
 search(a,false);
 }
 for(int f=0;f<d.F;f++)for(U p=w[f];p;p&=p-1)for(int h:incidence[globalq(v,f,tz(p))])overlap[h]-=inc;
 return false;};
 if(one)accept(one->w,one->wt);else list(d,k,cap[v],s.target[v],root&&sy,accept);
 }
}
int shard=0,shards=1;
uint64_t mixhash(uint64_t v){v^=v>>30;v*=0xbf58476d1ce4e5b9ULL;v^=v>>27;v*=0x94d049bb133111ebULL;return v^(v>>31);}
bool mine(const Job& j){if(shards==1)return true;U h=mixhash(j.initial->fixed+16384*j.initial->parity+32768*j.v);
 for(U x:j.w)h=mixhash(h^x);return h%(unsigned)shards==(unsigned)shard;}
#include "odd_pairs.hpp"
int main(int argc,char**argv){if(argc==5){shard=atoi(argv[3]);shards=atoi(argv[4]);assert(shard>=0&&shard<shards);}input(argv);if(getenv("QD_PR0"))priority0=atoi(getenv("QD_PR0"));if(getenv("QD_PRSTEP"))priorityStep=atoi(getenv("QD_PRSTEP"));double start=omp_get_wtime();
 ty[0].F=9;ty[0].E=5;ty[1].F=5;ty[1].E=9;
 for(int r=0;r<5;r++)for(int i=0;i<9;i++){ty[0].off[r][i]=(M-A[r][i])%M;ty[1].off[i][r]=A[r][i];}
 for(auto &d:ty){d.prep();zeroes(d);}
 for(int h=0;h<ns;h++){int u=0;for(int q:stabilizers[h]){incidence[q].push_back(h);u+=q<81*M;}threshold[h]=32*14+u;}
 bool paired=sy&&W>=36&&W<=45;
 string piece=getenv("QD_PIECE")?getenv("QD_PIECE"):"all";
 assert(piece=="all"||piece=="odd"||piece=="even"||piece=="11"||piece=="13"||piece=="33"||piece=="heavy");
 if(paired&&piece!="even")odd_pairs::run(shard,shards,piece);
 long long nn=0,ll=0,mm=0;
 #pragma omp parallel reduction(+:nn,ll,mm)
 {
 #pragma omp for schedule(dynamic,1)
 for(int code=1;code<=MASK+1;code++){
 if(found)continue;int parity=code>MASK,active=parity?MASK:code;
 if((paired&&parity)||(piece=="even"&&parity)||(piece!="even"&&piece!="all"&&!parity))continue;
 if(!(active&511)||!(active>>9))continue;State& s=initState[code];s.fixed=MASK^active;s.parity=parity;
 int need=0;for(int v=0;v<NS;v++)if(active>>v&1){s.floor[v]=max(parity?1:2,ty[side(v)].zero[known(v,s.fixed)]);s.floor[v]+=(s.floor[v]^parity)&1;need+=s.floor[v];}
 if(need<=W){masks++;long long l0=local,n0=states;double t0=omp_get_wtime();search(s,true);double tm=omp_get_wtime()-t0;if(getenv("QD_PROFILE")&&tm>0.05){
 #pragma omp critical(report)
 cerr<<code<<" "<<pc(active&511)<<" "<<pc(active>>9)<<" "<<local-l0<<" "<<states-n0<<" "<<tm<<"\n";}}
 }
 #pragma omp for schedule(dynamic,1)
 for(size_t j=0;j<jobs.size();j++)if(!found&&mine(jobs[j])){
 double st=omp_get_wtime();search(*jobs[j].initial,true,&jobs[j]);double dt=omp_get_wtime()-st;
 if(getenv("QD_JOBPROFILE") && dt>0.15){
 #pragma omp critical(report)
 cerr<<"job "<<jobs[j].initial->parity<<" "<<jobs[j].initial->fixed<<" "<<jobs[j].v<<" "<<jobs[j].wt<<" "<<dt<<"\n";}
 }
 nn+=states;ll+=local;mm+=masks;
 }
 cerr<<"mixed W="<<W<<" jobs="<<jobs.size()<<" masks="<<mm<<" states="<<nn<<" local="<<ll<<" seconds="<<omp_get_wtime()-start<<" threads="<<omp_get_max_threads()<<" shard="<<shard<<"/"<<shards<<"\n";
 if(!found&&(shards>1||piece!="all"))cout<<"{\"status\":\"PARTIAL\",\"part\":"<<shard<<",\"parts\":"<<shards<<"}\n";
 else result();
 return 0;
}
