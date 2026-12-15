// Exhaust all odd-parity words through 44 using two compatible complete slices as a root.
#include <unordered_map>
namespace odd_pairs {
struct Label{int id,origin;};
using Q=array<int,3>;
struct Shape{Q q{};int w=0,single=0;array<uint16_t,9> id{};array<uint8_t,9> origin{};};
unordered_map<U,Label> labels;vector<U> rep;vector<int> period;
void labelsInit(){
 auto add=[](U x){if(labels.count(x))return;int id=rep.size(),p=1;rep.push_back(x);
 while(p<45&&rot(x,p)!=x)p++;period.push_back(p);for(int t=0;t<p;t++)labels.emplace(rot(x,t),Label{id,t});};
 add(1);for(int j=1;j<45;j++)for(int k=j+1;k<45;k++)add(1|(U(1)<<j)|(U(1)<<k));
}
template<class F>void triples(int fibres,F visit){
 for(int q0=0;q0<45*fibres;q0+=45)for(int q1=q0+1;q1<45*fibres;q1++)for(int q2=q1+1;q2<45*fibres;q2++)visit(Q{q0,q1,q2});
}
bool canonical(const Q&q){
 for(int p:q)if(p/45==q[0]/45&&p%45){Q a=q;for(auto &z:a)z=45*(z/45)+(z%45+45-p%45)%45;
 sort(a.begin(),a.end());if(a<q)return false;}return true;
}
U maskOf(const Type& d,const Q& q,int w,int e){U out=0;for(int i=0;i<w;i++)out^=d.edge[q[i]/45][q[i]%45][e];return out;}
vector<Shape> shapes[2];vector<int> groups[2][512];
void addShape(const Q&q,int w){Shape x;x.w=w;x.q=q;
 for(int e=0;e<9;e++){U m=maskOf(ty[1],q,w,e);auto a=labels.at(m);x.id[e]=a.id;x.origin[e]=a.origin;if(pc(m)==1)x.single|=1<<e;}
 int h=(w==3);groups[h][x.single].push_back(shapes[h].size());shapes[h].push_back(x);}
struct Tables{vector<U> one,three;};
Tables table(int r,int s){
 int n=rep.size();Tables t;t.one.resize(n*n);t.three.resize(n*n);
 auto mark=[&](const Q&q,int w){auto a=labels.at(maskOf(ty[0],q,w,r)),b=labels.at(maskOf(ty[0],q,w,s));int p=gcd(period[a.id],period[b.id]);
 U x=0;for(int z=(b.origin-a.origin+45)%p;z<45;z+=p)x|=U(1)<<z;
 if(w==1)t.one[a.id*n+b.id]|=x;t.three[a.id*n+b.id]|=x;};
 for(int f=0;f<9;f++)mark({45*f,0,0},1);triples(9,[&](const Q&q){mark(q,3);});
 if(getenv("QD_AUDIT_TRIPLES")){
 #pragma omp parallel for schedule(dynamic,4)
 for(int i=0;i<405;i++)for(int j=i+1;j<405;j++)for(int k=j+1;k<405;k++){
 Q q{i,j,k};auto a=labels.at(maskOf(ty[0],q,3,r)),b=labels.at(maskOf(ty[0],q,3,s));
 assert(t.three[a.id*n+b.id]>>((b.origin-a.origin+45)%45)&1);}
 }
 return t;
}
inline U relative(U x,int a,int b){int z=a-b;return rot(x,z<0?z+45:z);}
void process(const Shape&x,const Shape&y,int delta,int r,int s,const int* base,int costV){
 State a;a.parity=1;a.fixed=(1<<(9+r))|(1<<(9+s));a.spent=x.w+y.w;
 int need=costV;
 for(int i=0;i<5;i++)a.floor[9+i]=base[i];
 for(int j=0;j<9;j++){
 a.target[j][r]=rot(rep[x.id[j]],x.origin[j]);a.target[j][s]=rot(rep[y.id[j]],(y.origin[j]+delta)%45);
 int b=ty[0].lower(a.target[j],(1<<r)|(1<<s),1,s,1);b+=!(b&1);a.floor[j]=b;need+=b;
 if(need+8-j>W)return;}
 for(int i=0;i<x.w;i++){int q=x.q[i];a.word[9+r][q/45]|=U(1)<<(q%45);for(int h:incidence[globalq(9+r,q/45,q%45)])overlap[h]+=32;}
 for(int i=0;i<y.w;i++){int q=y.q[i],p=(q%45+delta)%45;a.word[9+s][q/45]|=U(1)<<p;for(int h:incidence[globalq(9+s,q/45,p)])overlap[h]+=32;}
 search(a,false);
 for(int i=0;i<x.w;i++){int q=x.q[i];for(int h:incidence[globalq(9+r,q/45,q%45)])overlap[h]-=32;}
 for(int i=0;i<y.w;i++){int q=y.q[i];for(int h:incidence[globalq(9+s,q/45,(q%45+delta)%45)])overlap[h]-=32;}
}
void pairPass(int r,int s,int w1,int w2,const Tables&t,int part,int parts,long long& scanned,long long& survivors){
 int u=w1==3,v=w2==3,n=rep.size();int base[5],costV=w1+w2;
 for(int a=0;a<5;a++){base[a]=w2+2*(a<s);if(a!=r&&a!=s)costV+=base[a];}
 if(costV+9>W)return;
 vector<int> allowed[512];for(int m=0;m<512;m++)for(int q=0;q<512;q++)
 if(!groups[v][q].empty()&&costV+27-2*pc(m&q)<=W)allowed[m].push_back(q);
 long long cnt=0,out=0;
 // Each shape below represents one simultaneous-translation orbit of the first V slice.
 #pragma omp parallel for schedule(dynamic,1) reduction(+:cnt,out)
 for(size_t it=0;it<shapes[u].size()*(u?1:v?128:225);it++){
 int tiles=u?1:v?128:5,phases=(!u&&!v)?45:1;size_t ix=it/(tiles*phases);int tile=(it/phases)%tiles,phase=it%phases;
 if(found||(u&&parts>1&&ix%parts!=(unsigned)part))continue;
 const auto&x=shapes[u][ix];const U* row1[9],*row3[9];
 for(int e=0;e<9;e++){row1[e]=&t.one[x.id[e]*n];row3[e]=&t.three[x.id[e]*n];}
 for(int grp:allowed[x.single]){
 int common=x.single&grp;int allowance=(W-costV-27+2*pc(common))/2;
 for(size_t iz=tile;iz<groups[v][grp].size();iz+=tiles){int iy=groups[v][grp][iz];
 // The partition uses the full pair, so a family with only five singleton shapes still splits across workers.
 unsigned long long key=ix*1000003+iy*9176ULL+(r*5+s)*997ULL+u*17+v;
 if(!u&&parts>1 && (key+phase*103ULL)%(unsigned)parts!=(unsigned)part)continue;if(found)break;
 const auto&y=shapes[v][iy];U feasible=ALL;
 if(allowance<=1){
 U all=ALL,one=ALL;
 for(int e=0;e<9;e++){U g=relative(row3[e][y.id[e]],x.origin[e],y.origin[e]);
 if(allowance)one=(one&g)|all;all&=g;
 if(common>>e&1){g=relative(row1[e][y.id[e]],x.origin[e],y.origin[e]);if(allowance)one=(one&g)|all;all&=g;}
 if(!(allowance?one:all))break;}
 feasible=allowance?one:all;
 }else{
 // A failure of the singleton test raises the column floor from one to three;
 // a failure of the through-three test raises it from three to five. Distinct columns add.
 U ok[16];int limit=min(allowance,15);fill(ok,ok+limit+1,ALL);
 auto require=[&](U g){for(int z=limit;z>=1;z--)ok[z]=(ok[z]&g)|ok[z-1];ok[0]&=g;};
 for(int e=0;e<9&&ok[limit];e++){require(relative(row3[e][y.id[e]],x.origin[e],y.origin[e]));
 if(common>>e&1)require(relative(row1[e][y.id[e]],x.origin[e],y.origin[e]));}
 feasible=ok[limit];
 }
 if(phases>1)feasible&=U(1)<<phase;cnt++;
 for(;feasible&&!found;feasible&=feasible-1){out++;process(x,y,tz(feasible),r,s,base,costV);}
 }}}
 scanned+=cnt;survivors+=out;
}
void heavy(int part,int parts){
 // If at most one V row has weight below five, V costs at least 21.
 // At W<=44, nine odd U columns of total weight at most 23 include two singletons.
 #pragma omp parallel for schedule(dynamic,1)
 for(int root=0;root<9*9*9*9;root++){
 int j=root%9,k=root/9%9,f=root/81%9,g=root/729;
 if(j>=k||found)continue;
 for(int h=0;h<5&&!found;h++)for(int delta=0;delta<45&&!found;delta++){
 if(parts>1&&(root*225+h*45+delta)%parts!=part)continue;
 State a;a.parity=1;a.fixed=(1<<j)|(1<<k);a.spent=2;
 a.word[j][f]=1;a.word[k][g]=U(1)<<delta;int need=2;
 for(int z=0;z<9;z++)if(z!=j&&z!=k){a.floor[z]=1+2*(z<k);need+=a.floor[z];}
 for(int r=0;r<5;r++){auto &b=a.target[9+r];b[j]=ty[0].edge[f][0][r];b[k]=ty[0].edge[g][delta][r];
 int l=ty[1].lower(b,(1<<j)|(1<<k),1,k,r==h?1:5);l+=!(l&1);a.floor[9+r]=l;need+=l;}
 if(need>W)continue;
 int q0=globalq(j,f,0),q1=globalq(k,g,delta);for(int z:incidence[q0])overlap[z]+=33;for(int z:incidence[q1])overlap[z]+=33;
 search(a,false);
 for(int z:incidence[q0])overlap[z]-=33;for(int z:incidence[q1])overlap[z]-=33;
 }}
}
void run(int part,int parts,const string& piece){
 double start=omp_get_wtime();labelsInit();for(int f=0;f<5;f++)addShape({45*f,0,0},1);
 triples(5,[&](const Q&q){if(canonical(q))addShape(q,3);});
 long long total=0;for(auto& x:shapes[1]){Q y=x.q;for(int& q:y)q=45*(q/45)+(q%45+15)%45;sort(y.begin(),y.end());total+=y==x.q?15:45;}
 assert(total==225LL*224*223/6);
 long long scanned=0,survivors=0;
 for(int r=0;r<5&&!found;r++)for(int s=0;s<5&&!found;s++)if(r!=s){
 if(piece=="heavy"||((piece=="11"||piece=="33")&&r>=s))continue;
 auto t=table(r,s);if(r<s&&(piece=="all"||piece=="odd"||piece=="11"))pairPass(r,s,1,1,t,part,parts,scanned,survivors);
 if(!found&&(piece=="all"||piece=="odd"||piece=="13"))pairPass(r,s,1,3,t,part,parts,scanned,survivors);
 if(r<s&&!found&&(piece=="all"||piece=="odd"||piece=="33"))pairPass(r,s,3,3,t,part,parts,scanned,survivors);
 }
 if(!found&&(piece=="all"||piece=="odd"||piece=="heavy"))heavy(part,parts);
 cerr<<"odd pair roots examined="<<scanned<<" shift candidates="<<survivors<<" seconds="<<omp_get_wtime()-start<<"\n";
}
}
