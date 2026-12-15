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
            for(int i=0;i<(int)right.size();i++){U w=0;int m=right[i];for(int j=0;j<len;j++){int q=R[k][first+j];if(!(q&~m))w|=U(1)<<j;}rc[i]=w;}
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
