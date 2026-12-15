#include "common.hpp"
// Shorten onto the occupied positions of one complete factor check class.
struct R {U s[3]{};void operator^=(const R& b){for(int i=0;i<3;i++)s[i]^=b.s[i];}
 int top()const{for(int i=2;i>=0;i--)if(s[i])return i*64+63-__builtin_clzll(s[i]);return -1;}};
using P=array<U,7>;
inline void add(P& a,const P& b){for(int i=0;i<7;i++)a[i]^=b[i];}
inline int weight(const P&a){int s=0;for(U x:a)s+=pc(x);return s;}
void pureword(const P& w,bool V=false){
 int k=weight(w);if(!k||k>W)return;
 for(int j=0;j<(V?5:9)&&!found;j++)for(int sh=0;sh<(sy?1:M)&&!found;sh++){
 vector<int> qs;for(int i=0;i<(V?5:9)*M;i++)if(w[i/64]>>(i%64)&1)qs.push_back(M*(V?81+5*j+i/M:9*(i/M)+j)+(i%M+sh)%M);
 submit(qs);}
}
int B,T;R raw[45][8];P lift[45][8];vector<P> baseker;
void prepare(){
 // The row at time t in class zero has even parity. Use the eight pairs with fibre eight as a basis.
 R base[192]{};P word[192]{};bool used[192]{};
 for(int pass=0;pass<2;pass++)for(int t=0;t<M;t++)if((t<B)==(pass==1))for(int i=0;i<8;i++){
 R s;P p{};for(int f:{i,8}){int physical=(t+A[0][f])%M;int q=f*M+physical;p[q/64]^=U(1)<<(q%64);
 for(int r=1;r<5;r++){int k=(r-1)*M+(physical-A[r][f]+M)%M;s.s[k/64]^=U(1)<<(k%64);}}
 for(int bit=180-1;bit>=0;bit--)if(used[bit] && (s.s[bit/64]>>(bit%64)&1)){s^=base[bit];add(p,word[bit]);}
 if(pass==0){int bit=s.top();if(bit<0)baseker.push_back(p);else{used[bit]=true;base[bit]=s;word[bit]=p;}}
 else{R v;int n=0;for(int k=0;k<180;k++)if(!used[k]){if(s.s[k/64]>>(k%64)&1)v.s[n/64]|=U(1)<<(n%64);n++;}raw[t][i]=v;lift[t][i]=p;}
 }
}
using C=array<U,6>;
struct E{R s;C tag;};
long long nodes=0,deps=0,words=0;
#pragma omp threadprivate(nodes,deps,words)
void combinations(P p,const vector<P>& ker,int at){if(found)return;if(at==(int)ker.size()){words++;pureword(p);return;}
 combinations(p,ker,at+1);add(p,ker[at]);combinations(p,ker,at+1);}
struct Search{
 E pivots[192]{};const P* selected[360]{};vector<P> ker=baseker;
 void visit(const vector<int>& positions,int depth,int next,int left){
 if(found||!left)return;
 for(int at=next;at+left<=(int)positions.size();at++){
 int t=positions[at];put(t,depth,[&](){visit(positions,depth+1,at+1,left-1);});
 }}
 template<class F>void put(int t,int depth,F descend){if(found)return;nodes++;
 int made[8],cnt=0;auto prev=ker.size();
 for(int i=0;i<8;i++){int idx=8*depth+i;assert(idx<360);selected[idx]=&lift[t][i];
 R s=raw[t][i];C tag{};tag[idx/64]=U(1)<<(idx%64);
 int k;while((k=s.top())>=0 && pivots[k].s.s[k/64]){s^=pivots[k].s;auto &d=pivots[k].tag;for(int j=0;j<=idx/64;j++)tag[j]^=d[j];}
 if(k>=0){pivots[k]={s,tag};made[cnt++]=k;}
 else{P p{};for(int j=0;j<=idx/64;j++)for(U v=tag[j];v;v&=v-1)add(p,*selected[j*64+tz(v)]);
 // Each new dependency doubles the kernel. Enumerate precisely the new coset of the previous span.
 deps++;combinations(p,ker,0);ker.push_back(p);}}
 descend();for(int i=0;i<cnt;i++)pivots[made[i]].s={};ker.resize(prev);
 }
};
void transverse(){
 // The five-fibre kernel can be computed once and embedded at every row of V.
 using S=array<U,9>;array<S,405> e{};array<P,405> w{};vector<P> ker;
 for(int i=0;i<5;i++)for(int t=0;t<M;t++){
 S s{};for(int j=0;j<9;j++)s[j]=U(1)<<((t+A[i][j])%M);
 P v{};int q=i*M+t;v[q/64]=U(1)<<(q%64);
 for(;;){int p=8;while(p>=0&&!s[p])p--;if(p<0){ker.push_back(v);break;}
 int k=p*M+63-__builtin_clzll(s[p]);if(!e[k][p]){e[k]=s;w[k]=v;break;}
 for(int j=0;j<=p;j++)s[j]^=e[k][j];add(v,w[k]);}
 }
 assert(ker.size()<25);P x{};for(int a=1;a<(1<<(int)ker.size());a++){add(x,ker[__builtin_ctz(a)]);pureword(x,true);}
}
long double choose(int n,int k){long double x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;}
int main(int argc,char**argv){input(argv);double start=omp_get_wtime();transverse();if(found){result();return 0;}
 int planW=getenv("PURE_SAMPLE")?atoi(getenv("PURE_SAMPLE")):W;
 int cap=getenv("PURE_CAP")?atoi(getenv("PURE_CAP")):23;long double best=1e100L;
 // Average over cyclic translations: some window of B checks contains at most floor(B*W/(2*M)) occupied checks.
 for(int b=1;b<=M;b++){int t=min(b,(planW/2)*b/M);if(M-b+t>cap)continue;long double cost=choose(b,t);if(cost<best){B=b;T=t;best=cost;}}
 if(!B){B=M;T=min(M,planW/2);}prepare();
 for(size_t i=0;i<baseker.size();i++){vector<P> previous(baseker.begin(),baseker.begin()+i);combinations(baseker[i],previous,0);}
 vector<int> pos(B);iota(pos.begin(),pos.end(),0);
 long long nn=0,dd=0,ww=0;
 #pragma omp parallel reduction(+:nn,dd,ww)
 {
 #pragma omp for schedule(dynamic,1)
 for(int enc=0;enc<B*B;enc++){int a=enc/B,b=enc%B;
 if(!T||found||b<a||a+T>B)continue;Search s;
 if(T==1){if(b==a)s.put(a,0,[](){});continue;}
 if(b<=a||b+T-1>B)continue;
 s.put(a,0,[&](){s.put(b,1,[&](){s.visit(pos,2,b+1,T-2);});});
 }
 nn+=nodes;dd+=deps;ww+=words;
 }
 cerr<<"pure W="<<W<<" window="<<B<<" occupied="<<T<<" nodes="<<nn<<" dependencies="<<dd<<" words="<<ww<<" seconds="<<omp_get_wtime()-start<<" threads="<<omp_get_max_threads()<<"\n";if(!found&&planW<W)cout<<"{\"status\":\"INCONCLUSIVE\"}\n";else result();
}
