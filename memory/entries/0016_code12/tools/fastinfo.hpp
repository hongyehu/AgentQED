// Exact low-weight enumeration in modest-dimensional shortened kernels.
bool fastinfo(const vector<Word>& ker,long long limit=0){
    const int d=ker.size();assert(d>0&&d<=63);
    vector<L> cols(7*M);
    for(int k=0;k<d;k++)for(int f=0;f<7;f++)for(B b=ker[k][f];b;b&=b-1)cols[f*M+low(b)]|=L(1)<<k;
    vector<L> free;for(auto c:cols)if(c)free.push_back(c);
    vector<vector<L>> inverses;
    // Every selected set is a full information set. They are disjoint in the original factor coordinates.
    while(int(free.size())>=d){
        L pivots[64]{},tag[64]{};vector<L> next;int k=0;
        for(L c:free){
            if(k==d){next.push_back(c);continue;}
            L a=c,b=L(1)<<k;
            while(a){int p=__builtin_ctzll(a);if(!pivots[p]){pivots[p]=a;tag[p]=b;k++;break;}a^=pivots[p];b^=tag[p];}
            if(!a)next.push_back(c);
        }
        if(k<d)break;
        vector<L> inv(d);
        for(int i=0;i<d;i++){
            L a=L(1)<<i,b=0;while(a){int p=__builtin_ctzll(a);a^=pivots[p];b^=tag[p];}
            for(;b;b&=b-1)inv[__builtin_ctzll(b)]|=L(1)<<i;
        }
        inverses.push_back(move(inv));free=move(next);
        if(int(inverses.size())>W)return true; // Every nonzero word uses a bit in each full information set.
    }
    int b=inverses.size();assert(b);int cap=W/b;
    if(limit){long long sum=0,c=1;for(int j=1;j<=min(d,cap);j++){c=c*(d-j+1)/j;sum+=c;if(sum*b>limit)return false;}}
    for(int set=0;set<b;set++){
        auto& inv=inverses[set];vector<Word> rows(d);
        for(int j=0;j<d;j++)for(L x=inv[j];x;x&=x-1)add(rows[j],ker[__builtin_ctzll(x)]);
        // If earlier sets all have weight at least cap+1, some remaining set is even lighter.
        int bound=min(cap,(W-set*(cap+1))/(b-set));
        if(bound<=0)break;
        auto rec=[&](auto&& self,Word& w,int lo,int remaining)->void{
            for(int k=lo;k<d;k++){
                add(w,rows[k]);nword++;
                if(candidate(w))submitpure(w);
                if(remaining>1)self(self,w,k+1,remaining-1);
                add(w,rows[k]);
            }
        };
        Word w{};rec(rec,w,0,bound);
        // After tightening the threshold, one cannot assume cap+1 on this set.
        if(bound<cap){
            for(int more=set+1;more<b;more++){
                for(int j=0;j<d;j++){rows[j]={};for(L x=inverses[more][j];x;x&=x-1)add(rows[j],ker[__builtin_ctzll(x)]);}
                w={};rec(rec,w,0,bound);
            }
            break;
        }
    }
    return true;
}
