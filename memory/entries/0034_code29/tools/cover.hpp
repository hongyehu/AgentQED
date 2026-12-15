#pragma once
#include <immintrin.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <random>
#include <vector>
using std::vector;
inline vector<int> subsets(int n,int k){
    vector<int> v;
    for(int s=0;s<(1<<n);++s) if(__builtin_popcount((unsigned)s)==k)v.push_back(s);
    return v;
}
// Greedy choices affect speed only. Every k-set must have been explicitly covered at exit.
inline vector<int> cover(int n,int k,int p){
    auto blocks=subsets(n,p);
    if(k==p)return blocks;
    std::shuffle(blocks.begin(),blocks.end(),std::mt19937(1471));
    auto small=subsets(p,k), extra=subsets(n-k,p-k);
    const int lim=1<<n, all=lim-1;
    vector<int> score(lim),prev(lim),next(lim),head(small.size()+1,-1),out;
    vector<char> seen(lim);
    auto link=[&](int b,int s){int h=head[s];prev[b]=-1;next[b]=h;if(h>=0)prev[h]=b;head[s]=b;score[b]=s;};
    auto unlink=[&](int b,int s){int a=prev[b],c=next[b];if(a>=0)next[a]=c;else head[s]=c;if(c>=0)prev[c]=a;};
    for(int b:blocks)link(b,small.size());
    int covered=0;
    for(int s=small.size();s>0;){
        if(head[s]<0){--s;continue;}
        int b=head[s];out.push_back(b);
        for(int u:small){
            int t=_pdep_u32(u,b);
            if(seen[t])continue;
            seen[t]=1;++covered;
            for(int e:extra){int other=t|_pdep_u32(e,all^t);int old=score[other];assert(old>0);unlink(other,old);link(other,old-1);}
        }
    }
    assert(covered==(int)subsets(n,k).size());
    return out;
}
