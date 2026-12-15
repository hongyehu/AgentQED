#include "cover.hpp"
#include <omp.h>
#include <atomic>
#include <memory>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
using namespace std;
using U=uint64_t;
using Syn=unsigned __int128;
using Vec=U __attribute__((vector_size(64)));
static inline int weight(Vec v){
    __m512i p=_mm512_popcnt_epi64((__m512i)v);
    return (int)_mm512_reduce_add_epi64(p);
}
static inline int first(Syn x){
    U lo=x;
    return lo?__builtin_ctzll(lo):64+__builtin_ctzll((U)(x>>64));
}
struct Row {Vec x{}; Syn h=0; U tag=0;};
static inline void add(Row &a,const Row &b){a.x^=b.x;a.h^=b.h;a.tag^=b.tag;}
struct Qubit {int a,ha,b,hb;U tag;};
struct Trie {vector<pair<int,int>> edge;};
static vector<Qubit> qubits;
static vector<Trie> trie(1);
static int N,W,depthB;
static atomic<bool> found(false);
static vector<int> witness;
struct Counts {uint64_t leaves=0,logical=0,branches=0,visits=0;};
#include "decode.hpp"
#include "metric.hpp"
struct Worker {
    int width=0,steps=0;
    std::unique_ptr<SectionDecoder> decoder;
    std::unique_ptr<Metric> metric;
    vector<Row> local[20];
    Row piv[128]{}, logp[64]{};
    Row stab[512]{};
    Vec used[513]{};
    int ns=0,nl=0;
    int phys[512]{};
    Counts cnt;
    void setup(int mask){
        int id[20],cntA=0;
        for(int i=0;i<N;i++)id[i]=(mask>>i&1)?cntA++:-1;
        width=cntA;
        Row loc[20][9]{};
        int coords[20]{};
        for(int q=0;q<(int)qubits.size();q++){
            auto z=qubits[q];int i=id[z.a];if(i<0)continue;
            int p=36*i+coords[i]++;phys[p]=q;
            Row r;r.x[p/64]=1ULL<<(p%64);r.h=(Syn)z.ha<<(9*i);r.tag=z.tag;
            int h=z.hb;
            while(h){
                int j=__builtin_ctz((unsigned)h);
                // Keep the nine-bit local syndrome separate from its image on the other layer.
                Row &e=loc[z.b][j];
                if(!(bool)localmask[z.b][j]){e=r;localmask[z.b][j]=h;break;}
                h^=localmask[z.b][j];add(r,e);
            }
            if(!h)local[z.b].push_back(r);
        }
    }
    int localmask[20][9]{};
    void report(Vec word){
        #pragma omp critical(patch_witness)
        if(!found.load()){
            for(int j=0;j<8;++j)for(U w=word[j];w;w&=w-1)witness.push_back(phys[64*j+__builtin_ctzll(w)]);
            sort(witness.begin(),witness.end());
            found.store(true);
        }
    }
    void coset(Vec x,int t){
        if(++steps>32768)return;
        ++cnt.branches;
        // Bits outside the union of the remaining stabilizers can never change.
        if(weight(x & ~used[t])>W)return;
        if(weight(x)<=W){report(x);return;}
        if(!t||found.load(memory_order_relaxed))return;
        coset(x,t-1);
        coset(x^stab[t-1].x,t-1);
    }
    void inspect(){
        ++cnt.leaves;
        if(!nl)return;
        ++cnt.logical;
        decoder.reset();metric.reset();
        int p[64],m=0;
        for(int i=0;i<64;++i)if(logp[i].tag)p[m++]=i;
        auto test=[&](auto &&self,int j,Vec w,bool nonzero)->void{
            if(j==m){
                if(nonzero){
                    steps=0;coset(w,ns);
                    if(steps>32768&&!found.load(memory_order_relaxed)){
                        if(ns<=128){
                            if(!metric)metric=std::make_unique<Metric>(stab,ns,width);
                            if(metric->solve(w,ns,W))report(metric->result);
                        }else{
                            if(!decoder)decoder=std::make_unique<SectionDecoder>(width,W,stab,ns);
                            if(decoder->solve(w,0,0))report(decoder->result);
                        }
                    }
                }
                return;
            }
            self(self,j+1,w,nonzero);
            if(!found.load(memory_order_relaxed))self(self,j+1,w^logp[p[j]].x,true);
        };
        test(test,0,Vec{},false);
        if(decoder)cnt.branches+=decoder->nodes;
        if(metric)cnt.branches+=metric->nodes;
    }
    void visit(int node,int depth){
        ++cnt.visits;
        if(depth==depthB){inspect();return;}
        for(auto [b,child]:trie[node].edge){
            if(found.load(memory_order_relaxed))return;
            int newp[36],nnew=0,newl[36],nnewl=0,oldns=ns;
            // Eliminate a basis of the entire restricted local B-kernel against the A syndromes.
            for(Row r:local[b]){
                while(r.h){
                    int j=first(r.h);
                    if(!piv[j].h){piv[j]=r;newp[nnew++]=j;break;}
                    add(r,piv[j]);
                }
                if(r.h)continue;
                // Each new dependence is independent since its newest input vector is unique.
                while(r.tag){
                    int j=__builtin_ctzll(r.tag);
                    if(!logp[j].tag){logp[j]=r;newl[nnewl++]=j;++nl;break;}
                    add(r,logp[j]);
                }
                if(!r.tag){stab[ns]=r;used[ns+1]=used[ns]|r.x;++ns;}
            }
            visit(child,depth+1);
            ns=oldns;
            for(int j=0;j<nnew;++j)piv[newp[j]].h=0;
            for(int j=0;j<nnewl;++j)logp[newl[j]].tag=0;
            nl-=nnewl;
        }
    }
};
int main(int argc,char **argv){
    if(argc<3)return 2;
    int n,dim;cin>>n>>N>>dim;assert(cin&&n==36*N&&N<=20&&dim<=64);
    qubits.resize(n);
    for(auto &q:qubits){cin>>q.a>>q.ha>>q.b>>q.hb>>q.tag;assert(cin);}
    W=stoi(argv[1]);int threads=stoi(argv[2]);
    int k=min(N,W/3);
    if(!k){puts("{\"status\":\"EXCLUDED\"}");return 0;}
    int a=argc>3?stoi(argv[3]):min(N,max(k,min(10,k+4)));
    int b=argc>4?stoi(argv[4]):min(N,max(k,min(10,k+4)));
    assert(k<=a && k<=b && a<=14 && b<=N);
    auto start=chrono::steady_clock::now();
    // Each active patch has at least three bits, so each shore fits into a covered k-set.
    auto A=cover(N,k,a),B=(a==b?A:cover(N,k,b));
    depthB=b;
    for(int mask:B){
        int u=0;
        for(int m=mask;m;m&=m-1){
            int v=__builtin_ctz((unsigned)m),c=-1;
            for(auto [x,y]:trie[u].edge)if(x==v){c=y;break;}
            if(c<0){c=trie.size();trie.emplace_back();trie[u].edge.emplace_back(v,c);}
            u=c;
        }
    }
    // A developer benchmark may sample outer blocks. Such a run cannot emit EXCLUDED.
    int total=A.size(),limit=argc>5?min(total,stoi(argv[5])):total;
    uint64_t leaves=0,logical=0,branches=0,visits=0;
    fprintf(stderr,"patches k=%d widths=%d,%d outer=%d/%d inner=%zu threads=%d\n",k,a,b,limit,total,B.size(),threads);
    #pragma omp parallel for schedule(dynamic,1) num_threads(threads) reduction(+:leaves,logical,branches,visits)
    for(int i=0;i<limit;++i){
        if(found.load(memory_order_relaxed))continue;
        Worker w;w.setup(A[i]);w.visit(0,0);
        leaves+=w.cnt.leaves;logical+=w.cnt.logical;branches+=w.cnt.branches;visits+=w.cnt.visits;
    }
    fprintf(stderr,"leaves=%lu logical=%lu coset_nodes=%lu trie_nodes=%lu seconds=%.4f\n",leaves,logical,branches,visits,chrono::duration<double>(chrono::steady_clock::now()-start).count());
    if(found.load()){
        printf("{\"status\":\"WITNESS\",\"weight\":%zu,\"support\":[",witness.size());
        for(size_t j=0;j<witness.size();++j)printf("%s%d",j?",":"",witness[j]);
        puts("]}");
    }else if(limit==total){puts("{\"status\":\"EXCLUDED\"}");}else{puts("{\"status\":\"SAMPLE\"}");}
}
