// Exact two-cell completion lists through weight three, factored by simultaneous translation.
struct SmallCatalog{
 struct Label{short id,origin;};
 struct Entry{unsigned key,code;};
 struct Table{
 int H=0;vector<int> off;vector<Entry> entries;
 static unsigned hash(unsigned x){x^=x>>16;x*=0x7feb352d;x^=x>>15;return x;}
 void build(vector<Entry>& raw,int size){H=size;off.assign(H+1,0);for(auto x:raw)off[(hash(x.key)&(H-1))+1]++;
 partial_sum(off.begin(),off.end(),off.begin());auto at=off;entries.resize(raw.size());
 for(auto x:raw)entries[at[hash(x.key)&(H-1)]++]=x;}
 };
 Label labels[15226]{};int ch[46][4]{};int period[360]{},nc=0;
 Table tab[9][9];
 int rank(U x)const{int w=pc(x);static const int start[]={0,1,46,1036};int a=start[w],j=1;
 for(;x;x&=x-1)a+=ch[tz(x)][j++];return a;}
 int rank3(U x)const{return rank(x);}
 void initLabels(){
 for(int t=0;t<=45;t++){ch[t][0]=1;for(int k=1;k<=3;k++)ch[t][k]=t?ch[t-1][k]+ch[t-1][k-1]:0;}
 for(auto &x:labels)x.id=-1;
 auto setup=[&](U x){if(labels[rank(x)].id>=0)return;
 int i=nc++;int p=1;while(p<45&&rot(x,p)!=x)p++;period[i]=p;
 for(int t=0;t<p;t++)labels[rank(rot(x,t))]={(short)i,(short)t};};
 setup(0);setup(1);for(int j=1;j<45;j++){setup(1|(U(1)<<j));for(int k=j+1;k<45;k++)setup(1|(U(1)<<j)|(U(1)<<k));}
 assert(nc<=360);
 }
 template<class T>void build(const T& d){
 initLabels();
 #pragma omp parallel for schedule(dynamic,1)
 for(int eh=0;eh<d.E*d.E;eh++){int e=eh/d.E,h=eh%d.E;if(e>=h)continue;
 vector<Entry> raw;raw.push_back({0,0});
 auto record=[&](int x,int y,int z,int w){int q[3]={x,y,z};U a=0,b=0;
 for(int i=0;i<w;i++){a^=d.edge[q[i]/45][q[i]%45][e];b^=d.edge[q[i]/45][q[i]%45][h];}
 auto la=labels[rank(a)],lb=labels[rank(b)];
 for(int k=0;k<45;k+=period[la.id]){int t=(45+k-la.origin)%45;
 unsigned code=0;for(int i=0;i<w;i++){int g=45*(q[i]/45)+(q[i]%45+t)%45;code|=(unsigned)(g+1)<<(9*i);}
 unsigned ky=(la.id*nc+lb.id)*45+(lb.origin+t)%period[lb.id];raw.push_back({ky,code});}};
 auto canon=[&](int x,int y,int z,int w){
 int q[3]={x,y,z};for(int i=1;i<w;i++)if(q[i]/45==x/45){
 int u[3];for(int j=0;j<w;j++)u[j]=45*(q[j]/45)+(q[j]%45+45-q[i]%45)%45;sort(u,u+w);
 if(lexicographical_compare(u,u+w,q,q+w))return false;}return true;};
 for(int x=0;x<d.F*45;x+=45){record(x,0,0,1);for(int y=x+1;y<d.F*45;y++){
 if(canon(x,y,0,2))record(x,y,0,2);
 for(int z=y+1;z<d.F*45;z++)if(canon(x,y,z,3))record(x,y,z,3);}}
 tab[e][h].build(raw,d.F==9?(1<<16):(1<<14));
 }
 }
 template<class T,class F>void each(const T& d,const array<U,9>& s,int mask,int cap,const array<U,9>& ban,F emit)const{
 int a=-1,b=-1,first=-1,second=-1;for(int m=mask;m;m&=m-1){int e=tz(m),w=pc(s[e]);if(w>cap)return;
 if(w>first){b=a;second=first;a=e;first=w;}else if(w>second){b=e;second=w;}}
 if(a>b)swap(a,b);assert(a>=0&&b>=0);
 auto x=labels[rank(s[a])],y=labels[rank(s[b])];
 unsigned key=(x.id*nc+y.id)*45+(45+y.origin-x.origin)%period[y.id];
 const Table& t=tab[a][b];int bucket=t.hash(key)&(t.H-1);int other=mask&~((1<<a)|(1<<b));
 for(int idx=t.off[bucket];idx<t.off[bucket+1];idx++){auto ent=t.entries[idx];if(ent.key!=key)continue;
 unsigned code=ent.code;int n=code>=(1<<18)?3:code>=(1<<9)?2:code?1:0;if(n>cap)continue;
 int qs[3];bool ok=true;for(int i=0;i<n;i++){int q=(code&511)-1;code>>=9;int f=q/45,pos=(q%45+x.origin)%45;qs[i]=f*45+pos;
 if(ban[f]>>pos&1){ok=false;break;}}
 if(!ok)continue;
 for(int m=other;m&&ok;m&=m-1){int e=tz(m);U v=s[e];for(int i=0;i<n;i++)v^=d.edge[qs[i]/45][qs[i]%45][e];ok=!v;}
 if(ok&&emit(qs,n))return;
 }
 }
};