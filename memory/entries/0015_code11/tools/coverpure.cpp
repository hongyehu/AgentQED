#include "common.hpp"
#include <immintrin.h>
#include <mutex>
using P=array<U,7>;
struct R{U x[3]{};void operator^=(const R& b){x[0]^=b.x[0];x[1]^=b.x[1];x[2]^=b.x[2];}
int top()const{for(int i=2;i>=0;i--)if(x[i])return i*64+63-__builtin_clzll(x[i]);return -1;}};
inline void add(P& a,const P& b){for(int i=0;i<7;i++)a[i]^=b[i];}
inline int weight(const P& a){int n=0;for(U v:a)n+=pc(v);return n;}
atomic<int> probe{0};mutex mut;
void inspect(const P& w,int n){
 int cap=probe.load(memory_order_relaxed);if(n>max(W,cap)||!n||found)return;
 for(int j=0;j<9&&!found;j++)for(int sh=0;sh<(sy?1:M)&&!found;sh++){
 vector<int> qs;Big b{};for(int i=0;i<7;i++)for(U z=w[i];z;z&=z-1){int x=64*i+tz(z),q=M*(9*(x/M)+j)+(x%M+sh)%M;qs.push_back(q);b[q/64]^=U(1)<<(q%64);}
 if(!logical(b))continue;
 if(n<=W){submit(qs);return;}
 lock_guard<mutex> lock(mut);if(n<=probe){probe=n-1;ofstream o("probe.json");sort(qs.begin(),qs.end());o<<"[";for(size_t i=0;i<qs.size();i++)o<<(i?",":"")<<qs[i];o<<"]\n";cerr<<"pure upper proposal "<<n<<"\n";}
 return;
 }}
R raw[M][8];P masks0[M][8];
long long leaves=0,nodes=0,words=0,deps=0;
#pragma omp threadprivate(leaves,nodes,words,deps)
const int MAXK=45;int G,L,K,Z;
struct Pat{int k,a,anc;vector<int> masks;};
vector<Pat> pats;
struct Part{int group,index;};
using Plan=vector<Part>;
vector<Plan> plans;
int jobsize=800;
struct Job{int plan,step;U fixed;};vector<Job> jobs;
U expand(int group,int mask){U y=0;while(mask){int j=tz(mask);mask&=mask-1;y|=U(1)<<(G*j+group);}return y;}
void schedule(int id,int at,U fixed,long long rem){auto &p=plans[id];
 if(rem<=jobsize || at==(int)p.size()){jobs.push_back({id,at,fixed});return;}
 const auto& b=pats[p[at].index];
 for(int m:b.masks)schedule(id,at+1,fixed|expand(p[at].group,m),rem/b.masks.size());}
struct Desc{R s;P w;};
struct Solver{
 const Plan& plan;
 Desc base[192]{},data[45][8]{};vector<P> ker;
 bool have[45]{};U freebits[3]{};int basekeys[180],nkeys=0;
 struct Entry{R s;array<U,4> tag;};Entry piv[192]{};const P* selected[256]{};
 void submitCoset(P a){
 // Tabulate the first few kernel generators in Gray order; popcount filters every word exactly.
 int k=ker.size();if(k>=22){deep(a,k);return;}
 int cap=max(W,probe.load(memory_order_relaxed));int lim=1<<k;
 for(int i=0;i<lim;i++){if(i)add(a,ker[__builtin_ctz(i)]);int n=weight(a);if(n<=cap)inspect(a,n);}words+=lim;
 }
 void deep(P a,int k){if(found)return;if(k==0){words++;inspect(a,weight(a));return;}deep(a,k-1);add(a,ker[k-1]);deep(a,k-1);}
 Solver(const Plan& p,U fixed):plan(p){
 for(U u=fixed;u;u&=u-1){int t=tz(u);for(int f=0;f<8;f++){
 R s=raw[t][f];P w=masks0[t][f];int k;
 while((k=s.top())>=0 &&base[k].s.x[k/64]){s^=base[k].s;add(w,base[k].w);}
 if(k>=0)base[k]={s,w};else{deps++;submitCoset(w);ker.push_back(w);}
 }}
 for(int i=179;i>=0;i--)if(base[i].s.x[i/64])basekeys[nkeys++]=i;else freebits[i/64]|=U(1)<<(i%64);
 }
 void prepareTime(int t){
 if(have[t])return;have[t]=true;
 for(int f=0;f<8;f++){
 R s=raw[t][f];P w=masks0[t][f];
 for(int z=0;z<nkeys;z++){int k=basekeys[z];if(s.x[k/64]>>(k%64)&1){s^=base[k].s;add(w,base[k].w);}}
 R r;int pos=0;for(int i=0;i<3;i++){U b=_pext_u64(s.x[i],freebits[i]);r.x[pos/64]|=b<<(pos%64);if(pos%64 && pos/64<2)r.x[pos/64+1]|=b>>(64-pos%64);pos+=pc(freebits[i]);}
 data[t][f]={r,w};
 }}
 void part(int step,int depth){
 if(found)return;if(step==(int)plan.size()){leaves++;return;}
 const auto& a=plan[step];const auto& b=pats[a.index];
 traverse(a.group,b.masks,0,b.masks.size(),0,step,depth);
 }
 // The design masks are sorted by their binary prefixes, so common choices of time share the elimination.
 void traverse(int group,const vector<int>& ms,int lo,int hi,int bit,int step,int depth){
 if(found)return;if(lo>=hi)return;
 int diff=ms[lo]^ms[hi-1];int split=diff?31-__builtin_clz(diff):-1;
 int start=bit?bit-1:L-1;int common=ms[lo]&((1<<(start+1))-1)&~((1<<(split+1))-1);
 if(common){int h=31-__builtin_clz(common);int t=G*h+group;prepareTime(t);nodes++;
 int made[8],cnt=0;int old=ker.size();
 for(int f=0;f<8;f++){
 int idx=depth*8+f;assert(idx<256);auto& a=data[t][f];selected[idx]=&a.w;R s=a.s;array<U,4> tag{};tag[idx/64]=U(1)<<(idx%64);
 int k;while((k=s.top())>=0 && piv[k].s.x[k/64]){s^=piv[k].s;for(int j=0;j<=idx/64;j++)tag[j]^=piv[k].tag[j];}
 if(k>=0){piv[k]={s,tag};made[cnt++]=k;}
 else{P w{};for(int j=0;j<=idx/64;j++)for(U m=tag[j];m;m&=m-1)add(w,*selected[j*64+tz(m)]);deps++;submitCoset(w);ker.push_back(w);}
 }
 if(h==0)part(step+1,depth+1);else traverse(group,ms,lo,hi,h,step,depth+1);
 for(int j=0;j<cnt;j++)piv[made[j]].s={};ker.resize(old);return;
 }
 if(split<0){part(step+1,depth);return;}
 int cut=lower_bound(ms.begin()+lo,ms.begin()+hi,(ms[lo]>>(split+1)<<(split+1))+(1<<split))-ms.begin();
 assert(lo<cut&&cut<hi);
 traverse(group,ms,lo,cut,split+1,step,depth);
 traverse(group,ms,cut,hi,split+1,step,depth);
 }
};
int main(int argc,char**argv){input(argv);if(getenv("QD_JOBSIZE"))jobsize=atoi(getenv("QD_JOBSIZE"));double start=omp_get_wtime();if(getenv("QD_PROBE"))probe=atoi(getenv("QD_PROBE"));
 for(int t=0;t<45;t++)for(int f=0;f<8;f++)for(int i:{f,8}){
 int q=M*i+(t+A[0][i])%M;masks0[t][f][q/64]^=U(1)<<(q%64);
 for(int r=1;r<5;r++){int j=M*(r-1)+(t+A[0][i]-A[r][i]+M)%M;raw[t][f].x[j/64]^=U(1)<<(j%64);}}
 ifstream in(argv[3]);int np,nplan;in>>G>>L>>K>>Z>>np>>nplan;bool sample=(argc==5 && string(argv[4])=="sample");assert(G*L==M&&(sample?K<=W/2:K==W/2)&&Z>=K&&Z<=31);
 pats.resize(np);for(auto &p:pats){int n;in>>p.k>>p.a>>p.anc>>n;p.masks.resize(n);for(int &m:p.masks)in>>m;sort(p.masks.begin(),p.masks.end());}
 plans.resize(nplan);for(int i=0;i<nplan;i++){auto& p=plans[i];p.resize(G);long long count=1;
 for(auto& x:p){in>>x.index>>x.group;count*=pats[x.index].masks.size();}
 sort(p.begin(),p.end(),[](Part a,Part b){auto& x=pats[a.index];auto& y=pats[b.index];return (x.masks.size()+.1)/(x.a+.1)<(y.masks.size()+.1)/(y.a+.1);});
 schedule(i,0,0,count);}
 assert(in);long long nn=0,ll=0,dd=0,ww=0;
 #pragma omp parallel reduction(+:nn,ll,dd,ww)
 {
 #pragma omp for schedule(dynamic,1)
 for(size_t j=0;j<jobs.size();j++)if(!found){const auto &a=jobs[j];Solver s(plans[a.plan],a.fixed);s.part(a.step,0);}
 nn+=nodes;ll+=leaves;dd+=deps;ww+=words;
 }
 cerr<<"cover U W="<<W<<" cap="<<Z<<" jobs="<<jobs.size()<<" leaves="<<ll<<" nodes="<<nn<<" deps="<<dd<<" words="<<ww<<" seconds="<<omp_get_wtime()-start<<"\n";if(sample&&!found)cout<<"{\"status\":\"INCONCLUSIVE\"}\n";else result();
}
