// A common fibre translation multiplies both syndrome polynomials by x^t.
// Cyclic correlations, and hence the bucket indices below, are unchanged.
#include <immintrin.h>
U reflected(U s){
    s=((s>>1)&0x5555555555555555ULL)|((s&0x5555555555555555ULL)<<1);
    s=((s>>2)&0x3333333333333333ULL)|((s&0x3333333333333333ULL)<<2);
    s=((s>>4)&0x0f0f0f0f0f0f0f0fULL)|((s&0x0f0f0f0f0f0f0f0fULL)<<4);
    return __builtin_bswap64(s)>>(64-M);
}
U product(U a,U b){
    auto c=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
    U lo=_mm_cvtsi128_si64(c),hi=_mm_extract_epi64(c,1);
    return (lo&ALL)^(lo>>M)^(hi<<(64-M));
}
U fingerprint(U a,U b){
    U ra=reflected(a),rb=reflected(b);
    U s=product(a,rb)*0x9e3779b97f4a7c15ULL;
    s^=product(a,ra)*0x94d049bb133111ebULL;
    s^=product(b,rb)*0xbf58476d1ce4e5b9ULL;
    s^=s>>31;s*=0x9e3779b97f4a7c15ULL;
    return s^(s>>29);
}
struct Filter{
    static constexpr unsigned LG=24,LIMIT=5;
    vector<unsigned char> dist;
    vector<pair<U,U>> cols;
    int zero=LIMIT+1;
    int lower(U a,U b)const{
        if(!(a|b))return zero;
        return dist[fingerprint(a,b)&((1U<<LG)-1)];
    }
    void grow(int q,int w,U a,U b){
        if(!(a|b))zero=min(zero,w);
        auto& x=dist[fingerprint(a,b)&((1U<<LG)-1)];
        if(w<x)x=w;
        if(w<LIMIT)for(int k=q+1;k<(int)cols.size();k++)
            grow(k,w+1,a^cols[k].first,b^cols[k].second);
    }
    void build(){
        dist.assign(1U<<LG,LIMIT+1);
        // In each support orbit, translate a selected bit of its first occupied fibre to zero.
        for(int q=0;q<(int)cols.size();q+=M)grow(q,1,cols[q].first,cols[q].second);
    }
};
