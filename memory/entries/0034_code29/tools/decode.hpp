#pragma once
#include <unordered_map>
// Exact affine decoder for difficult shortened spaces. Every physical position is in one A patch.
static inline U slice(Vec w,int j){
    int bit=36*j,idx=bit/64,off=bit%64;
    U y=w[idx]>>off;
    if(off>28)y|=w[idx+1]<<(64-off);
    return y&((1ULL<<36)-1);
}
struct LocalSpace {
    U base[36]{},used=0;
    vector<U> generators,words;
    std::unordered_map<U,int> cache;
    U reduce(U y)const{
        // Missing pivots are retained as the quotient coordinates.
        U free=0;
        while(y){int j=__builtin_ctzll(y);if(base[j])y^=base[j];else{U v=1ULL<<j;free|=v;y^=v;}}
        return free;
    }
    void insert(U y){
        used|=y;
        while(y){int j=__builtin_ctzll(y);if(!base[j]){base[j]=y;generators.push_back(y);return;}y^=base[j];}
    }
    int distance(U y){
        if(!y)return 0;
        U z=reduce(y);
        if(!z)return 0;
        int fixed=__builtin_popcountll(y&~used);
        // Every word under consideration is a valid patch word. A nonzero coset costs at least 3.
        int lb=std::max(3,fixed);
        if(generators.size()>10)return lb;
        auto it=cache.find(z);
        if(it!=cache.end())return it->second;
        if(words.empty()){
            words.push_back(0);
            for(U g:generators){int n=words.size();for(int k=0;k<n;++k){U x=words[k]^g;words.push_back(x);}}
        }
        int best=36;
        for(U g:words){best=std::min(best,__builtin_popcountll(g^z));if(best==lb)break;}
        cache[z]=best;return best;
    }
};
struct SectionDecoder {
    int a,w;
    vector<vector<Vec>> groups;
    vector<vector<LocalSpace>> spaces;
    uint64_t nodes=0;
    Vec result{};
    SectionDecoder(int count,int budget,const Row* stabilizers,int ns):a(count),w(budget),groups(a),spaces(a){
        Vec piv[512]{};
        for(int t=0;t<ns;++t){
            Vec x=stabilizers[t].x;
            for(int j=0;j<8;++j){
                while(x[j]){
                    int p=64*j+__builtin_ctzll(x[j]);
                    if(!piv[p][j]){piv[p]=x;groups[p/36].push_back(x);goto inserted;}
                    x^=piv[p];
                }
            }
            assert(false);
            inserted:;
        }
        for(int i=0;i<a;++i){
            spaces[i].resize(a);
            for(int k=i;k<a;++k)
                for(Vec g:groups[k])
                    for(int j=k;j<a;++j)spaces[i][j].insert(slice(g,j));
        }
    }
    bool solve(Vec x,int i,int spent){
        ++nodes;
        if(weight(x)<=w){result=x;return true;}
        while(i<a&&groups[i].empty()){
            spent+=__builtin_popcountll(slice(x,i));
            if(spent>w)return false;
            ++i;
        }
        if(i==a)return false;
        int left=w-spent;
        // Independent coset minima on disjoint future patches add to a lower bound.
        for(int j=i+1;j<a;++j){left-=spaces[i][j].distance(slice(x,j));if(left<0)return false;}
        if(spaces[i][i].distance(slice(x,i))>left)return false;
        auto &gs=groups[i];
        auto branch=[&](auto&&self,int t,Vec y)->bool{
            if(t==(int)gs.size()){
                int cost=__builtin_popcountll(slice(y,i));
                return cost<=left&&solve(y,i+1,spent+cost);
            }
            return self(self,t+1,y)||self(self,t+1,y^gs[t]);
        };
        return branch(branch,0,x);
    }
};
