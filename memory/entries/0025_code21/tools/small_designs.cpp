// Greedy finite covering designs. Counts are updated exactly over all supersets of each newly covered t-set.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
using namespace std;
struct Job{int n,k,t;};
int main(int argc,char**argv){
 int maxn=argc>1?atoi(argv[1]):18;if(maxn>20)return 2;
 vector<Job> jobs;for(int n=9;n<=maxn;n++)for(int k=3;k<n;k++)for(int t=2;t<k&&t<=15;t++)jobs.push_back({n,k,t});
 vector<vector<unsigned>> ans(jobs.size());vector<vector<vector<unsigned>>> comb(maxn+1);
 for(int n=0;n<=maxn;n++){comb[n].resize(n+1);for(unsigned m=0;m<(1u<<n);m++)comb[n][__builtin_popcount(m)].push_back(m);}
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<(int)jobs.size();j++){auto[n,k,t]=jobs[j];const auto&bs=comb[n][k];const auto&sub=comb[k][t];const auto&sup=comb[n-t][k-t];
    vector<int> score(bs.size(),sub.size()),idx(1<<n);vector<unsigned char> done(1<<n);
    for(int i=0;i<(int)bs.size();i++)idx[bs[i]]=i;
    int left=comb[n][t].size();
    while(left){int i=max_element(score.begin(),score.end())-score.begin();unsigned b=bs[i];if(score[i]<=0)abort();ans[j].push_back(b);
        for(unsigned u:sub){unsigned mask=_pdep_u32(u,b);if(done[mask])continue;done[mask]=1;left--;
           for(unsigned v:sup)score[idx[mask|_pdep_u32(v,~mask)]]--;
        }
    }
 }
 for(int j=0;j<(int)jobs.size();j++){auto[n,k,t]=jobs[j];cout<<n<<" "<<k<<" "<<t<<" "<<ans[j].size();for(auto b:ans[j])cout<<" "<<b;cout<<"\n";}
}
