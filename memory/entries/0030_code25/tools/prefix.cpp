#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
struct Word {
    array<U,4> bits{};
    U tag=0;
    bool at(int q) const {return bits[q/64] >> (q%64) & 1;}
    void flip(int q){bits[q/64]^=U(1)<<(q%64);}
    void add(const Word &other){
        for(int i=0;i<4;i++)bits[i]^=other.bits[i];
        tag^=other.tag;
    }
    int weight() const {
        int sum=0;for(U v:bits)sum+=__builtin_popcountll(v);return sum;
    }
};
using Basis=vector<Word>;
int n,m,degree,step,cutoff,enumerate_dim=10;
bool track,invariant;
vector<vector<int>> rows;
vector<Word> stabilizer;
vector<int> prefix_cap;
atomic<bool> found=false;
vector<int> witness;
struct Counts{
    unsigned long long nodes=0,enumerated=0,leaves=0;
    void add(const Counts& b){nodes+=b.nodes;enumerated+=b.enumerated;leaves+=b.leaves;}
};
Counts totals;

bool logical(Word x){
    for(int q=n-1;q>=0;q--)if(x.at(q)){
        if(!stabilizer[q].at(q))return true;
        x.add(stabilizer[q]);
    }
    return false;
}

void test_orbit(const Word &candidate){
    // If the stabilizer presentation breaks shift symmetry, test every inverse shift.
    for(int shift=0;shift<(invariant?1:m);shift++){
        Word x;
        if(!shift)x=candidate;
        else for(int q=0;q<n;q++)if(candidate.at(q))x.flip(q/m*m+(q%m+shift)%m);
        if(track ? !x.tag : !logical(x))continue;
        #pragma omp critical(prefix_witness)
        if(!found){
            for(int q=0;q<n;q++)if(x.at(q))witness.push_back(q);
            found=true;
        }
        return;
    }
}

bool intersect_zero(Basis &basis,const vector<int>& row){
    bool changed=false;
    for(int q:row){
        auto it=find_if(basis.begin(),basis.end(),[q](const Word& v){return v.at(q);});
        if(it==basis.end())continue;
        changed=true;
        Word pivot=*it;*it=basis.back();basis.pop_back();
        // Restricting to x_q=0 removes one pivot and cancels q in every remaining generator.
        for(auto& v:basis)if(v.at(q))v.add(pivot);
    }
    return changed;
}

// Chunk a large residual basis so the enumeration counter always fits in a machine word.
void enumerate(const Basis& b,size_t count,Word x,Counts& ct){
    if(found.load(memory_order_relaxed))return;
    if(count>20){
        enumerate(b,count-1,x,ct);
        x.add(b[count-1]);
        enumerate(b,count-1,x,ct);
        return;
    }
    ct.leaves++;
    U limit=U(1)<<count;
    for(U i=0;i<limit;i++){
        if(i)x.add(b[__builtin_ctzll(i)]);
        if(track && !x.tag)continue;
        int w=x.weight();
        if(w!=0 && w<=cutoff){
            test_orbit(x);
            if(found)return;
        }
    }
    ct.enumerated+=limit;
}

void search(const Basis& b,int pos,int occupied,Counts& ct){
    ct.nodes++;
    if(found.load(memory_order_relaxed) || b.empty())return;
    // A subspace generated entirely by stabilizers contains no logical.
    if(track && none_of(b.begin(),b.end(),[](const Word& x){return x.tag!=0;}))return;
    if((int)b.size()<=enumerate_dim || pos==m){
        enumerate(b,b.size(),Word{},ct);
        return;
    }
    Basis zero=b;
    bool changed=intersect_zero(zero,rows[pos]);
    // An occupied even check takes at least two of the degree*cutoff incidences.
    bool can_skip=changed && occupied+1<=prefix_cap[pos+1];
    search(zero,pos+1,occupied,ct);
    if(can_skip)search(b,pos+1,occupied+1,ct);
}

struct Job{Basis basis;int pos,occupied;};
void setup_jobs(vector<Job>& jobs,const Basis& b,int pos,int occupied){
    if(pos>=15 || (int)b.size()<=enumerate_dim || pos==m){jobs.push_back({b,pos,occupied});return;}
    Basis zero=b;
    bool changed=intersect_zero(zero,rows[pos]);
    setup_jobs(jobs,zero,pos+1,occupied);
    if(changed && occupied+1<=prefix_cap[pos+1])setup_jobs(jobs,b,pos+1,occupied+1);
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int nk,ns;cin>>n>>m>>degree>>step>>track>>invariant>>nk>>ns;
    if(!cin || n>256 || m<=0 || n!=2*m || !(degree&1))return 2;
    cutoff=clamp(atoi(argv[1]),0,n);
    cutoff-=cutoff%2; // Summing all odd-degree check rows forces an even support.
    if(const char* e=getenv("PREFIX_DIM"))enumerate_dim=clamp(atoi(e),1,24);
    rows.resize(m);for(auto &r:rows){int t;cin>>t;r.resize(t);for(int &q:r)cin>>q;}
    Basis initial(nk);
    for(Word& w:initial){for(U& v:w.bits)cin>>v;cin>>w.tag;}
    stabilizer.resize(n);
    for(int j=0;j<ns;j++){int q;cin>>q;for(U& v:stabilizer[q].bits)cin>>v;}
    if(!cin)return 2;
    prefix_cap.resize(m+1);
    // Starting after a maximum of the centered prefix sums makes every cyclic prefix no heavier than its mean.
    for(int j=0;j<=m;j++)prefix_cap[j]=degree*cutoff*j/(2*m);
    vector<Job> jobs;
    auto start=chrono::steady_clock::now();
    setup_jobs(jobs,initial,0,0);
    #pragma omp parallel
    {
        Counts local;
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<jobs.size();i++)search(jobs[i].basis,jobs[i].pos,jobs[i].occupied,local);
        #pragma omp critical(prefix_counts)
        totals.add(local);
    }
    double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
    cerr<<"cutoff="<<cutoff<<" step="<<step<<" jobs="<<jobs.size()<<" nodes="<<totals.nodes
        <<" leaves="<<totals.leaves<<" gray_words="<<totals.enumerated<<" seconds="<<elapsed
        <<" threads="<<omp_get_max_threads()<<"\n";
    if(!found){cout<<"{\"status\":\"EXCLUDED\"}\n";return 0;}
    cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
    for(size_t i=0;i<witness.size();i++)cout<<(i?",":"")<<witness[i];
    cout<<"]}\n";
}
