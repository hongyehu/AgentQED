#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){int n,nc,ns,ng;cin>>n>>nc>>ns>>ng;int z;for(int i=0;i<6*nc;++i)cin>>z;
 int N=(n+63)/64;vector<vector<U>> E(n);vector<array<int,6>> sr(ns);
 for(auto &r:sr){vector<U> v(N);for(int&q:r){cin>>q;v[q/64]^=U(1)<<(q&63);}
  for(int j=0;j<N;j++)while(v[j]){int k=64*j+__builtin_ctzll(v[j]);if(E[k].empty()){E[k].swap(v);goto done;}for(int h=j;h<N;h++)v[h]^=E[k][h];}done:;}
 vector<U> tag(n);mt19937_64 gen(123337);
 for(int q=n-1;q>=0;q--)if(E[q].empty())tag[q]=gen();else{
  for(int j=q/64;j<N;j++)for(U x=E[q][j];x;x&=x-1)tag[q]^=tag[64*j+__builtin_ctzll(x)];
 }
 for(auto&r:sr){U t=0;for(int q:r)t^=tag[q];if(t)abort();}
 cout.write((const char*)tag.data(),tag.size()*sizeof(U));
}
