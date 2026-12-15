#pragma once
// For a fixed affine coset, freeze a largest group of physical positions whose toggles agree.
// After that binary choice all positions of the group are final.
struct Metric {
    struct Term {U lo=0,hi=0;int q=0;};
    int n=0; Vec gen[128]{},fixed[129]{},pairs[128]{};
    std::vector<int> buckets;
    static inline bool same(Term a,Term b){return a.lo==b.lo&&a.hi==b.hi;}
    static inline bool less(Term a,Term b){return a.hi!=b.hi?a.hi<b.hi:a.lo<b.lo;}
    Metric(const Row *st,int count,int width):n(count){
        assert(n<=128);
        vector<Term> cols;
        Vec rows[128];for(int i=0;i<n;++i)rows[i]=st[i].x;
        for(int q=0;q<36*width;++q){
            Term z;z.q=q;
            for(int i=0;i<n;++i)if(rows[i][q/64]>>(q%64)&1){
                if(i<64)z.lo|=1ULL<<i;else z.hi|=1ULL<<(i-64);
            }
            if(z.lo||z.hi)cols.push_back(z);
        }
        for(int depth=n;depth>0;--depth){
            sort(cols.begin(),cols.end(),less);
            int maxCount=0,pos=-1;
            for(int l=0;l<(int)cols.size();){
                int r=l+1;while(r<(int)cols.size()&&same(cols[l],cols[r]))++r;
                if(r-l>maxCount){maxCount=r-l;pos=l;}
                l=r;
            }
            assert(pos>=0);
            Term c=cols[pos];
            int p=c.lo?__builtin_ctzll(c.lo):64+__builtin_ctzll(c.hi);
            gen[depth-1]=rows[p];
            // One independent generator toggles this class; eliminate the toggle from all others.
            for(U x=c.lo;x;x&=x-1){int i=__builtin_ctzll(x);if(i!=p)rows[i]^=rows[p];}
            for(U x=c.hi;x;x&=x-1){int i=64+__builtin_ctzll(x);if(i!=p)rows[i]^=rows[p];}
            int keep=0;Vec used{};
            for(auto z:cols){
                const bool hit=p<64?(z.lo>>p&1):(z.hi>>(p-64)&1);
                if(hit){z.lo^=c.lo;z.hi^=c.hi;}
                if(z.lo||z.hi){cols[keep++]=z;used[z.q/64]|=1ULL<<(z.q%64);}
            }
            cols.resize(keep);fixed[depth-1]=~used;
        }
        Vec total{};for(int i=0;i<n;++i)total|=gen[i];fixed[n]=~total;
    }
    uint64_t nodes=0;
    Vec result{};
    bool solve(Vec x,int t,int w){
        ++nodes;
        if(weight(x & fixed[t])>w)return false;
        if(weight(x)<=w){result=x;return true;}
        if(!t)return false;
        return solve(x,t-1,w)||solve(x^gen[t-1],t-1,w);
    }
};
