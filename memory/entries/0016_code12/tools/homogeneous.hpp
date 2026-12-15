// Exhaust the least nonempty weights in one/two-cell homogeneous subsystems.
// Cyclic factor columns are identical up to joint time translation in each subsystem.
bool smallzero(const Slice& d,int side,int mask,int limit){
    auto rec=[&](auto&& self,Word& sig,Word ban,int left)->bool{
        int edge=-1,t=0;
        for(int e=0;e<d.E;e++)if(mask>>e&1){
            if(sig[e]){
                if(onelb(side,e,sig[e])>left)return false;
                if(edge<0){edge=e;t=low(sig[e]);}
            }
        }
        if(edge<0)return true;
        if(left<=3)for(int e=0;e<d.E;e++)if(mask>>e&1)
            for(int f=e+1;f<d.E;f++)if((mask>>f&1)&&fil[side][e][f]->get(sig[e],sig[f])>left)return false;
        for(int q:d.inc[edge][t]){
            B bit=B(1)<<(q%M);if(ban[q/M]&bit)continue;
            ban[q/M]|=bit;add(sig,d.col[q]);bool ok=self(self,sig,ban,left-1);add(sig,d.col[q]);if(ok)return true;
        }
        return false;
    };
    for(int f=0;f<d.F;f++){
        Word ban{},sig=d.col[M*f];for(int j=0;j<f;j++)ban[j]=ALL;ban[f]=1;
        if(rec(rec,sig,ban,limit-1))return true;
    }
    return false;
}
void homoFloors(){
    vector<pair<int,int>> jobs;
    for(int side=0;side<2;side++)for(int k=1;k<(1<<(side?7:3));k++)if(__builtin_popcount(k)<=2)jobs.emplace_back(side,k);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(int)jobs.size();i++){
        auto [side,k]=jobs[i];int cap=side?11:9;
        int& b=emptylb[side][k];
        while(b<=cap&&!smallzero(side?V:U,side,k,b))b++;
    }
    for(int side=0;side<2;side++)for(int k=1;k<(1<<(side?7:3));k++)for(int e=0;e<(side?7:3);e++)
        if(k>>e&1)emptylb[side][k]=max(emptylb[side][k],emptylb[side][k^(1<<e)]);
}
