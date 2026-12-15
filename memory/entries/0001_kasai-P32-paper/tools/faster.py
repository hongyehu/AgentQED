from pathlib import Path
s=Path('search.cpp').read_text()
s=s.replace('char sec;', '''
uint8_t maskU[P][256],maskV[P][256];
uint8_t dist[A][V][V];
char sec;''')
at=s.index(' for(int i=0;i<6144;i++){')
s=s[:at]+''' for(int a=0;a<A;a++){
  for(int v=0;v<V;v++){
   for(int p:inc[a][v])for(int q:inc[a][v]){
    if(v<256)maskU[p][q%256]|=1<<a;
    else maskV[p][(q/256)*32+q%32]|=1<<a;
   }
  }
  for(int t=0;t<V;t++){
   auto ds=dist[a][t];memset(ds,100,V);
   int que[V],head=0,tail=0;que[tail++]=t;ds[t]=0;
   while(head<tail){
    int v=que[head++];for(int p:inc[a][v]){
     auto e=grid[a][p];int w=e.u^e.v^v;
     if(ds[w]>ds[v]+1){que[tail++]=w;ds[w]=ds[v]+1;}
    }
   }
  }
 }
'''+s[at:]
s=s.replace('int pos[P],ul[F]','uint8_t occ[P]={};\n int pos[P],ul[F]')
s=s.replace('used[a][p]=true;','occ[p]|=1<<a;used[a][p]=true;').replace('used[a][p]=false;','occ[p]^=1<<a;used[a][p]=false;')
s=s.replace('int target,minLen,maxLen,baseFloor,orig;', '''int target,minLen,maxLen,baseFloor,orig;
  const uint8_t* hops; uint8_t cost[V];bool weighted=false;
  void calc(){
   // Start with ordinary distances, then allow any odd edge at zero cost.
   memcpy(cost,hops,V);
   int endpoints[2*F],np=0; bool mark[V]={};
   for(int i=0;i<s.nu;i++){
    int p=s.ul[i];auto e=grid[a][p];
    if(s.used[a][p]||p==orig)continue;
    for(auto v:{e.u,e.v})if(!mark[v]){mark[v]=true;endpoints[np++]=v;}
   }
   if(!np)return;
   int ds[2*F];
   for(int i=0;i<np;i++)ds[i]=hops[endpoints[i]];
   // Each improvement travels for free over an odd edge then via ordinary edges.
   bool changed=true;
   while(changed){
    changed=false;
    for(int i=0;i<s.nu;i++){
     int p=s.ul[i];if(s.used[a][p]||p==orig)continue;
     auto e=grid[a][p];int d=min(cost[e.u],cost[e.v]);cost[e.u]=cost[e.v]=d;
    }
    for(int i=0;i<np;i++){
     int v=endpoints[i],d=cost[v];if(d>=ds[i])continue;
     ds[i]=d;changed=true;
     auto dis=dist[a][v];for(int w=0;w<V;w++)cost[w]=min<int>(cost[w],d+dis[w]);
    }
   }
   weighted=true;
  }''')
s=s.replace('s.count.cyc++;','''s.count.cyc++;
   if(hops[v]>maxLen-len || (weighted && cost[v]>fresh))return;''')
s=s.replace('rec(e.v,fresh-!s.odd[p]);','''hops=dist[a][target];
   if(base==0&&s.nsel&&fresh>=3)calc();
   rec(e.v,fresh-!s.odd[p]);''')
at=s.index('  // The entire residual')
s=s[:at]+'''  int extra=rem-nu;
  if(extra<nu){
   int lostU=0,lostV=0;
   for(int i=0;i<nu;i++){
    int p=ul[i];unsigned av=~occ[p];bool u=false,v=false;
    for(int j=0;j<nu&&!(u&&v);j++)if(i!=j){
     int q=ul[j];int both=av&~occ[q];
     if(p/256==q/256 && (both&maskU[p][q%256]))u=true;
     if((p/32)%8==(q/32)%8 && (both&maskV[p][q/256*32+q%32]))v=true;
    }
    lostU+=!u;lostV+=!v;
    if(lostU>extra||lostV>extra)return;
   }
  }
'''+s[at:]
Path('fast.cpp').write_text(s)
