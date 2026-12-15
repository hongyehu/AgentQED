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
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int M=45,N=4770;
constexpr U ALL=(U(1)<<M)-1;
inline int pc(U x){return __builtin_popcountll(x);}
inline int tz(U x){return __builtin_ctzll(x);}
inline U rot(U x,int t){return ((x<<t)&ALL)|(x>>(M-t));}
int A[5][9],W,ns,exch,sy;
using Big=array<U,(N+63)/64>;
Big piv[N];vector<array<int,14>> stabilizers;atomic<bool> found{false};vector<int> witness;
int transpose(int q){int f=q/M,t=q%M;return M*(f<81?9*(f%9)+f/9:81+5*((f-81)%5)+(f-81)/5)+t;}
bool logical(Big x){for(int i=N-1;i>=0;i--)if((x[i/64]>>(i%64))&1){
 if(!piv[i][i/64])return true;
 for(int j=0;j<=i/64;j++)x[j]^=piv[i][j];
}return false;}
void submit(vector<int> qs){if(found||qs.empty()||qs.size()>(size_t)W)return;Big x{};for(int q:qs)x[q/64]^=U(1)<<(q%64);
 if(!logical(x))return;
 #pragma omp critical(foundword)
 if(!found){for(auto &q:qs)if(exch)q=transpose(q);sort(qs.begin(),qs.end());witness=qs;found=true;}
}
void input(char**argv){ifstream in(argv[1]);W=atoi(argv[2]);int m;in>>m>>ns>>sy>>exch;assert(m==M);
 for(auto &r:A)for(auto &a:r)in>>a;
 stabilizers.resize(ns);for(auto &h:stabilizers){Big x{};for(auto &q:h){in>>q;x[q/64]^=U(1)<<(q%64);}
 for(int i=N-1;i>=0;i--)if(x[i/64]>>(i%64)&1){if(!piv[i][i/64]){piv[i]=x;break;}for(int j=0;j<=i/64;j++)x[j]^=piv[i][j];}}
 assert(in);}
void result(){if(!found)cout<<"{\"status\":\"EXCLUDED\"}\n";else{cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";for(size_t i=0;i<witness.size();i++)cout<<(i?",":"")<<witness[i];cout<<"]}\n";}}
