// Independent fixed-window certificate. Input is the actual sector from kit export.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
using S=__uint128_t;
using Word=array<U,4>;
constexpr int window=25;
int n,m,W,active_cap;
Word window_rows[window]{}, all_qubits{}, stab_piv[256]{};
S col[256]{};
bool is_set(const Word& a,int i){return a[i/64] & (U(1)<<(i%64));}
int pivot(S x){
    U h=x>>64;
    return h ? 127-__builtin_clzll(h) : 63-__builtin_clzll((U)x);
}
Word sum(Word a,const Word& b){for(int i=0;i<4;i++)a[i]^=b[i];return a;}
int weight(const Word &a){int w=0;for(U b:a)w+=__builtin_popcountll(b);return w;}
vector<int> shift(vector<int> row,int t){
    for(int& q:row)q=q/m*m+(q%m+t)%m;
    sort(row.begin(),row.end());return row;
}
Word to_word(const vector<int>& row){
    Word w{};for(int q:row)w[q/64]|=U(1)<<(q%64);
    return w;
}
bool logical(Word w){
    for(int i=0;i<n;i++)if(is_set(w,i)){
        if(!is_set(stab_piv[i],i))return true;
        w=sum(w,stab_piv[i]);
    }
    return false;
}
atomic<bool> found=false;
Word witness{};
struct Stats{unsigned long long domains=0,words=0;int max_dim=0;};

void audit(int allowed,Stats &stats){
    Word available=all_qubits;
    for(int i=0;i<window;i++)if(!(allowed>>i&1)){
        for(int j=0;j<4;j++)available[j]&=~window_rows[i][j];
    }
    // Eliminate only the surviving columns, from scratch in every domain.
    S piv[128]{};
    Word lifts[128], kernel[256];
    int d=0;
    for(int j=0;j<4;j++){
        U bits=available[j];
        while(bits){
            int t=__builtin_ctzll(bits),q=64*j+t;bits&=bits-1;
            Word v{};v[j]=U(1)<<t;
            S h=col[q];
            while(h){
                int p=pivot(h);
                if(!piv[p]){piv[p]=h;lifts[p]=v;break;}
                h^=piv[p];v=sum(v,lifts[p]);
            }
            if(!h)kernel[d++]=v;
        }
    }
    if(d>30)throw runtime_error("fixed-window audit residual dimension above 30");
    stats.domains++;stats.max_dim=max(stats.max_dim,d);
    U size=U(1)<<d;
    stats.words+=size;
    // No stabilizer-quotient tags: explicitly reduce every light, nonzero word.
    Word w{};
    for(U i=1;i<size;i++){
        w=sum(w,kernel[__builtin_ctzll(i)]);
        if(weight(w)<=W && logical(w)){
            #pragma omp critical(audit_witness)
            if(!found){witness=w;found=true;}
            return;
        }
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    W=stoi(argv[1]);int nc,ns;
    cin>>n>>nc>>ns;m=n/2;
    if(n!=254 || nc!=127 || W<0 || W>20)throw runtime_error("audit expects 254 qubits, 127 syndrome rows, cutoff 0..20");
    vector<vector<int>> rows;
    set<vector<int>> syndrome_rows,stab_rows;
    vector<int> degree(n);
    for(int r=0;r<nc+ns;r++){
        int k;cin>>k;vector<int> row(k);for(int& q:row){cin>>q;if(q<0||q>=n)throw runtime_error("qubit out of range");}
        sort(row.begin(),row.end());
        if(unique(row.begin(),row.end())!=row.end())throw runtime_error("duplicate qubit");
        if(r<nc){
            rows.push_back(row);syndrome_rows.insert(row);
            for(int q:row){col[q]^=S(1)<<r;degree[q]++;}
        }else{
            stab_rows.insert(row);
            Word w=to_word(row);
            for(int i=0;i<n;i++)if(is_set(w,i)){
                if(!is_set(stab_piv[i],i)){stab_piv[i]=w;break;}
                w=sum(w,stab_piv[i]);
            }
        }
    }
    if(!cin || count(degree.begin(),degree.end(),5)!=n || syndrome_rows.size()!=127)throw runtime_error("invalid checks");
    for(auto& row:syndrome_rows)if(!syndrome_rows.count(shift(row,1)))throw runtime_error("check symmetry");
    for(auto& row:stab_rows)if(!stab_rows.count(shift(row,1)))throw runtime_error("stabilizer symmetry");
    set<vector<int>> window_set;
    for(int j=0;j<window;j++){
        auto row=shift(rows[0],12*j);
        window_set.insert(row);window_rows[j]=to_word(row);
    }
    if(window_set.size()!=window)throw runtime_error("short orbit");
    for(int q=0;q<n;q++)all_qubits[q/64]|=U(1)<<(q%64);
    W-=W%2; // All columns have odd degree.
    active_cap=window*(5*W/2)/m;
    vector<int> patterns;
    int last=1<<window;
    if(active_cap==0)patterns.push_back(0);
    else for(int a=(1<<active_cap)-1;a<last;){
        patterns.push_back(a);
        int low=a&-a,next=a+low;
        a=next|(((a^next)>>2)/low);
    }
    Stats total;
    auto start=chrono::steady_clock::now();
    #pragma omp parallel
    {
        Stats local;
        #pragma omp for schedule(dynamic,128)
        for(size_t i=0;i<patterns.size();i++)if(!found.load(memory_order_relaxed))audit(patterns[i],local);
        #pragma omp critical(audit_stats)
        {total.domains+=local.domains;total.words+=local.words;total.max_dim=max(total.max_dim,local.max_dim);}
    }
    double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
    cerr<<"allowed="<<active_cap<<" domains="<<total.domains<<" residual_words="<<total.words
        <<" max_dimension="<<total.max_dim<<" seconds="<<sec<<" threads="<<omp_get_max_threads()<<"\n";
    if(found){
        cout<<"{\"status\":\"WITNESS\",\"weight\":"<<weight(witness)<<",\"support\":[";
        bool first=true;for(int q=0;q<n;q++)if(is_set(witness,q)){cout<<(first?"":",")<<q;first=false;}
        cout<<"]}\n";
    }else{
        if(total.domains!=patterns.size())throw runtime_error("missing domain");
        cout<<"{\"status\":\"EXCLUDED\"}\n";
    }
}
