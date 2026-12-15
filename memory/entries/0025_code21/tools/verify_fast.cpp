// Independent finite coverage check. For every t-subset test containment in at least one supplied block.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;using U=uint64_t;
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream in(argv[1]);int t,bound,n,count;in>>t>>bound;unsigned long long tested=0;
 while(in>>n>>count){
    int target=min(n,t),a=n/2,b=n-a,na=1<<a,nb=1<<b;
    vector<pair<int,int>> blocks;vector<int> right;
    for(int j=0;j<count;j++){U z;in>>z;if(z>>n||__builtin_popcountll(z)>bound)return 3;blocks.emplace_back(z&(na-1),z>>a);right.push_back(z>>a);}
    sort(right.begin(),right.end());right.erase(unique(right.begin(),right.end()),right.end());
    for(auto&[l,r]:blocks)r=lower_bound(right.begin(),right.end(),r)-right.begin();
    vector<vector<int>> L(target+1),R(target+1);
    for(int i=0;i<na;i++){int k=__builtin_popcount((unsigned)i);if(k<=target)L[k].push_back(i);}
    for(int i=0;i<nb;i++){int k=__builtin_popcount((unsigned)i);if(k<=target)R[k].push_back(i);}
    vector<pair<int,int>> jobs;
    for(int k=0;k<=target;k++){tested+=(unsigned long long)L[target-k].size()*R[k].size();
        if(!L[target-k].empty())for(int j=0;j<(int)R[k].size();j+=64)jobs.emplace_back(k,j);}
    atomic<bool> fail(false);
    #pragma omp parallel
    {
        vector<U> left(na),rc(right.size());
        #pragma omp for schedule(dynamic,8)
        for(int ji=0;ji<(int)jobs.size();ji++){
            if(fail)continue;auto[k,first]=jobs[ji];int len=min(64,(int)R[k].size()-first);
            U all=len==64?~U(0):(U(1)<<len)-1;
            // For this batch, union the bitsets of queries using a forbidden right coordinate.
            U hit[24]={},forbid[3][256];
            for(int j=0;j<len;j++)for(unsigned z=R[k][first+j];z;z&=z-1)hit[__builtin_ctz(z)]|=U(1)<<j;
            for(int chunk=0;chunk<3;chunk++){forbid[chunk][0]=0;for(unsigned z=1;z<256;z++)
                forbid[chunk][z]=forbid[chunk][z&(z-1)]|hit[8*chunk+__builtin_ctz(z)];}
            for(int i=0;i<(int)right.size();i++){unsigned f=unsigned(~right[i])&(nb-1);
                rc[i]=all&~(forbid[0][f&255]|forbid[1][f>>8&255]|forbid[2][f>>16]);}
            fill(left.begin(),left.end(),0);for(auto [l,r]:blocks)left[l]|=rc[r];
            // The superset zeta transform unions every allowed block containing the specified left part.
            for(int s=1;s<na;s*=2)for(int i=0;i<na;i+=2*s)for(int h=0;h<s;h++)left[i+h]|=left[i+h+s];
            for(int l:L[target-k])if(left[l]!=all){fail=true;break;}
        }
    }
    if(fail){cerr<<"design misses a subset at n="<<n<<"\n";return 1;}
 }
 if(!in.eof())return 2;cout<<"covered "<<tested<<" subsets, t="<<t<<" block size <= "<<bound<<"\n";
}
