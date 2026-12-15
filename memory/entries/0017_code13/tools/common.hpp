#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
#include <omp.h>
using namespace std;
using B=__uint128_t;
using L=uint64_t;
constexpr int M=75,N=58*M;
constexpr B ALL=(B(1)<<M)-1;
int pc(B x){return __builtin_popcountll((L)x)+__builtin_popcountll((L)(x>>64));}
int low(B x){return (L)x?__builtin_ctzll((L)x):64+__builtin_ctzll((L)(x>>64));}
int high(B x){return x>>64?127-__builtin_clzll((L)(x>>64)):63-__builtin_clzll((L)x);}
B rot(B x,int k){return ((x<<k)&ALL)|(x>>(M-k));}
using Word=array<B,7>;
int weight(const Word& x){int a=0;for(B v:x)a+=pc(v);return a;}
int top(const Word& x){for(int i=6;i>=0;i--)if(x[i])return M*i+high(x[i]);return -1;}
void add(Word& x,const Word& y){for(int i=0;i<7;i++)x[i]^=y[i];}
using Big=array<L,(N+63)/64>;
Big piv[N]{};
vector<int> A[3][7],stabinc[N],threshold,answer;
int W;bool sym,exch;
atomic<bool> done{false};
int trans(int q){int f=q/M;return M*(f<49?(f%7)*7+f/7:49+(f-49)%3*3+(f-49)/3)+q%M;}
int globalq(int v,int i){int f=i/M;return M*(v<7?7*f+v:49+3*(v-7)+f)+i%M;}
void submit(const vector<int>& q){
    if(done||q.empty()||int(q.size())>W)return;
    Big v{};for(int i:q)v[i/64]^=L(1)<<(i%64);
    for(int i=N-1;i>=0;i--)if(v[i/64]>>(i%64)&1){
        if(!piv[i][i/64]){
            #pragma omp critical(witness)
            if(!done){answer=q;if(exch)for(int& z:answer)z=trans(z);sort(answer.begin(),answer.end());done=true;}
            return;
        }
        for(int j=0;j<=i/64;j++)v[j]^=piv[i][j];
    }
}
void result(){
    if(!done)cout<<"{\"status\":\"EXCLUDED\"}\n";
    else{cout<<"{\"status\":\"WITNESS\",\"weight\":"<<answer.size()<<",\"support\":[";
        for(size_t i=0;i<answer.size();i++)cout<<(i?",":"")<<answer[i];cout<<"]}\n";}
}
void load(const char* file){
    ifstream in(file);int m,ns;in>>m>>ns>>sym>>exch;assert(m==M);
    for(auto& row:A)for(auto& a:row){int size;in>>size;a.resize(size);for(int& i:a)in>>i;}
    for(int r=0;r<ns;r++){
        Big v{};int size,q,u=0;in>>size;
        for(int k=0;k<size;k++){in>>q;v[q/64]|=L(1)<<(q%64);stabinc[q].push_back(r);u+=q<49*M;}
        threshold.push_back(32*size+u);
        for(int i=N-1;i>=0;i--)if(v[i/64]>>(i%64)&1){
            if(!piv[i][i/64]){piv[i]=v;break;}
            for(int j=0;j<=i/64;j++)v[j]^=piv[i][j];
        }
    }
    assert(in);
}
struct Slice{
    int F,E;
    vector<Word> col;
    vector<int> inc[7][M];
    B adj[7][M]{};
    bool mono[7]{};
    void init(bool isU){
        F=isU?7:3;E=isU?3:7;col.resize(F*M);
        for(int f=0;f<F;f++)for(int t=0;t<M;t++)for(int e=0;e<E;e++){
            B mask=0;for(int a:(isU?A[e][f]:A[f][e])){
                int k=(t+M+(isU?-a:a))%M;
                mask^=B(1)<<k;inc[e][k].push_back(M*f+t);
            }
            col[M*f+t][e]=mask;
            if(pc(mask)==1)mono[e]=true;
            else{assert(pc(mask)==2);int x=low(mask),y=high(mask);adj[e][x]|=B(1)<<y;adj[e][y]|=B(1)<<x;}
        }
    }
};
Slice U,V;
double now(){return omp_get_wtime();}
