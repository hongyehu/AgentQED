// Small syndrome projections in a factor slice. Each constituent is a relaxation of the full target.
struct LocalFilter{
 U adj[9][9][45]{};int F=0,E=0;int offset[9][9]{},id3[9][9][9]{},id4[9][9][9][9]{};
 int dist[9][9][2][2][45]{};vector<vector<unsigned char>> triple,quad;
 struct Pattern{array<U,9> s{};};
 void init(int nf,int ne,const int off[9][9]){
 F=nf;E=ne;for(int e=0;e<E;e++)for(int f=0;f<F;f++)offset[e][f]=off[e][f];
 for(int e=0;e<E;e++)for(int h=0;h<E;h++)for(int t=0;t<45;t++)
 for(int f=0;f<F;f++)adj[e][h][t]|=U(1)<<((45+t+offset[h][f]-offset[e][f])%45);
 for(int e=0;e<E;e++)for(int h=e+1;h<E;h++){
 // For two monomial rows, any solution is an edge set in a bipartite graph with the specified odd vertices.
 for(int side=0;side<2;side++){
 int d[90],queue[90],n=1;fill(d,d+90,100);queue[0]=45*side;d[45*side]=0;
 for(int k=0;k<n;k++){int v=queue[k],t=v%45,c=v/45;
 for(int f=0;f<F;f++){int u=(1-c)*45+(t+45+(c?offset[e][f]-offset[h][f]:offset[h][f]-offset[e][f]))%45;
 if(d[u]==100){d[u]=1+d[v];queue[n++]=u;}}}
 for(int c=0;c<2;c++)for(int t=0;t<45;t++)dist[e][h][side][c][t]=d[c*45+t];
 }}
 for(int i=0;i<E;i++)for(int j=i+1;j<E;j++)for(int k=j+1;k<E;k++){
 id3[i][j][k]=triple.size();triple.emplace_back(45*45,7);
 for(int h=k+1;h<E;h++){id4[i][j][k][h]=quad.size();quad.emplace_back(45*45*45,7);}}
 // Anchor the singleton in the first projected row at zero. Any odd solution of weight at most five
 // is a symbol incident at zero and at most two same-position pairs in that row.
 #pragma omp parallel for schedule(dynamic,1)
 for(int e=0;e<E-2;e++){
 vector<Pattern> pair;
 for(int t=0;t<45;t++)for(int f=0;f<F;f++)for(int g=0;g<f;g++){
 Pattern p;for(int a=e+1;a<E;a++)p.s[a]=(U(1)<<((90+t-offset[e][f]+offset[a][f])%45))^(U(1)<<((90+t-offset[e][g]+offset[a][g])%45));pair.push_back(p);}
 auto mark=[&](const Pattern& p,int w){int es[9],ts[9],n=0;
 for(int a=e+1;a<E;a++)if(pc(p.s[a])==1){es[n]=a;ts[n++]=tz(p.s[a]);}
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
 auto &v=triple[id3[e][es[a]][es[b]]][ts[a]*45+ts[b]];if(w<v)v=w;
 for(int c=b+1;c<n;c++){auto &z=quad[id4[e][es[a]][es[b]][es[c]]][(ts[a]*45+ts[b])*45+ts[c]];if(w<z)z=w;}}};
 for(int f=0;f<F;f++){
 Pattern p;for(int a=e+1;a<E;a++)p.s[a]=U(1)<<((45-offset[e][f]+offset[a][f])%45);mark(p,1);
 for(int i=0;i<(int)pair.size();i++){
 Pattern v;for(int a=e+1;a<E;a++)v.s[a]=p.s[a]^pair[i].s[a];mark(v,3);
 for(int j=0;j<i;j++){Pattern z;for(int a=e+1;a<E;a++)z.s[a]=v.s[a]^pair[j].s[a];mark(z,5);}
 }}
 }
 }
 int reach(int e,int h,U a,U b)const{
 U v=0;for(;a;a&=a-1)v|=adj[e][h][tz(a)];
 return pc(v&b);
 }
 int pairs(int e,int h,U a,U b,int n)const{
 if(!n)return 0;
 if(n>6){
 // The marked vertices require at least n minus their maximum matching many covering edges.
 return n-min(reach(e,h,a,b),reach(h,e,b,a));}
 int t[6],s[6],i=0;for(U v=a;v;v&=v-1){t[i]=tz(v);s[i++]=0;}
 for(U v=b;v;v&=v-1){t[i]=tz(v);s[i++]=1;}
 const auto &d=dist[e][h];
 auto cost=[&](int i,int j){int z=t[j]-t[i];return d[s[i]][s[j]][z<0?z+45:z];};
 // In any edge set the odd vertices are paired by paths. Shortest-path lengths cannot exceed their cost.
 if(n==2)return cost(0,1);
 if(n==4)return min({cost(0,1)+cost(2,3),cost(0,2)+cost(1,3),cost(0,3)+cost(1,2)});
 int d6[6][6];for(int l=0;l<6;l++)for(int r=l+1;r<6;r++)d6[l][r]=cost(l,r);
 int res=1000;
 for(int j=1;j<6;j++){
 int v[4],k=0;for(int a=1;a<6;a++)if(a!=j)v[k++]=a;
 int r=min({d6[v[0]][v[1]]+d6[v[2]][v[3]],d6[v[0]][v[2]]+d6[v[1]][v[3]],d6[v[0]][v[3]]+d6[v[1]][v[2]]});res=min(res,d6[0][j]+r);}
 return res;
 }
 int bound(const array<U,9>& s,int k,int parity,int lb,int newest)const{
 int es[9],ts[9],nn=0,cs[9]{};
 for(int a=k;a;a&=a-1){int e=tz(a);cs[e]=pc(s[e]);if(cs[e]==1){es[nn]=e;ts[nn++]=tz(s[e]);}}
 for(int a=k&~(1<<newest);a;a&=a-1){int e=min(newest,tz(a)),h=max(newest,tz(a));lb=max(lb,pairs(e,h,s[e],s[h],cs[e]+cs[h]));}
 if(parity&&lb<7){
 for(int i=0;i<nn;i++)for(int j=i+1;j<nn;j++){
 int x=(ts[j]-ts[i]+45)%45;
 for(int h=j+1;h<nn;h++){int y=45*x+(ts[h]-ts[i]+45)%45;
 lb=max(lb,(int)triple[id3[es[i]][es[j]][es[h]]][y]);if(lb==7)return lb;
 for(int l=h+1;l<nn;l++){int z=y*45+(ts[l]-ts[i]+45)%45;
 lb=max(lb,(int)quad[id4[es[i]][es[j]][es[h]][es[l]]][z]);if(lb==7)return lb;}}}}
 return lb;
 }
};