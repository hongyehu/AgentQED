#include <array>
#include <iostream>
#include <fstream>
#include <cstdlib>
#include <algorithm>
using namespace std;
using Mask=array<unsigned long long,4>;
Mask col[240];int path[15],best=40,D;
void extend(int i,int n,Mask a){
 for(;i<240;++i){
    auto b=a;int w=n+1;
    for(int t=0;t<4;++t){b[t]^=col[i][t];w+=__builtin_popcountll(b[t]);}
    path[n]=i;
    if(w<best){best=w;for(int j=0;j<=n;++j)cout<<path[j]<<' ';cout<<endl;}
    if(n+1<D)extend(i+1,n+1,b);
 }
}
int main(int argc,char**argv){ifstream f(argv[1]);for(auto &a:col)for(auto &b:a)f>>b;D=atoi(argv[2]);path[0]=0;extend(1,1,col[0]);}
