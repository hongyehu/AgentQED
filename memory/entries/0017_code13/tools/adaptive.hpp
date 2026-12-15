// Exact completion after independent erasure covers have restricted a pure domain.
#include <map>
#include <cmath>
thread_local uint64_t adaptiveCalls=0;
struct LocalMaskBank {
    std::map<std::pair<int,int>,std::vector<B>> cache;
    const std::vector<B>& get(int len,int d){
        auto& result=cache[{len,d}];if(!result.empty())return result;
        assert(d>=1&&d<=13&&d<=len&&len<128);
        std::mt19937 rng(314159+67*len+d);int score=-1;
        // Randomness only chooses between complete rank-d selector spaces.
        for(int trial=0;trial<12;trial++){
            vector<int> cols;for(int i=0;i<d;i++)cols.push_back(1<<i);
            for(int k=d;k<len;k++)cols.push_back(1+rng()%((1u<<d)-1));shuffle(cols.begin(),cols.end(),rng);
            vector<B> g(d);for(int i=0;i<len;i++)for(int j=0;j<d;j++)if(cols[i]>>j&1)g[j]|=B(1)<<i;
            vector<B> masks(1<<d);int least=len;
            for(int i=1;i<(1<<d);i++){masks[i]=masks[i&(i-1)]^g[__builtin_ctz(i)];least=min(least,pc(masks[i]));}
            if(least>score){assert(least>0);score=least;result.assign(masks.begin()+1,masks.end());}
        }
        return result;
    }
};
thread_local LocalMaskBank localMasks;
void exactResidual(Word allowed){
    if(done)return;
    ++adaptiveCalls;peel(allowed);if(top(allowed)<0)return;
    auto ker=kernel(allowed);int d=ker.size();
    if(!d||smallList(ker,100000))return;
    if(d<=15){gray(ker);return;}
    if(d<=57&&blockinfo(ker))return;
    Word live{};for(auto& w:ker)for(int f=0;f<7;f++)live[f]|=w[f];
    int bestRow=-1,bestGroups=0;double bestScore=-1e100;
    vector<int> bestPositions;
    for(int row=0;row<3;row++){
        vector<int> pos;int incidences=0;
        for(int u=0;u<M;u++){int t=37*u%M,k=0;for(int q:U.inc[row][t])k+=int((live[q/M]>>(q%M))&1);
            if(k){pos.push_back(t);incidences+=k;}}
        const int n=pos.size();
        for(int groups=2;groups<=min(n,W+1);groups++){
            int t=W/groups;if(t+1>n/groups||t>=13)continue;
            // Heuristically favor enough deletions to leave a small residual kernel.
            double lost=(incidences-n)*0.46/groups;
            double score=-abs(lost-max(10.,d-15.))*.23-log2(double(groups))-t;
            if(score>bestScore){bestScore=score;bestRow=row;bestGroups=groups;bestPositions=pos;}
        }
    }
    if(bestRow<0){
        // When every row's live domain is already tiny, branch on one physical generator coefficient exactly.
        finish(move(ker),{});return;
    }
    int n=bestPositions.size(),dim=W/bestGroups+1;
    // At least one disjoint group has <=dim-1 occupied times, so a nonzero local mask vanishes on them.
    for(int g=0;g<bestGroups;g++){
        int lo=n*g/bestGroups,hi=n*(g+1)/bestGroups;
        const auto& masks=localMasks.get(hi-lo,dim);
        for(B s:masks){B erase=0;for(;s;s&=s-1)erase|=B(1)<<bestPositions[lo+low(s)];
            Word child=intersection(live,restrictRow(bestRow,ALL^erase));
            // Each nonempty mask removes a live coordinate and thus lowers the kernel dimension.
            assert(child!=live);exactResidual(child);if(done)return;
        }
    }
}
