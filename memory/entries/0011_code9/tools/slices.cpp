#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <deque>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int M=21,N=861, NS=9, MASK=(1<<NS)-1;
constexpr U ALL=(U(1)<<M)-1;
int pc(U a){return __builtin_popcountll(a);}
int tz(U a){return __builtin_ctzll(a);}
struct Bits{
    U b[5]{};
    Bits& operator^=(const Bits& x){for(int i=0;i<5;i++)b[i]^=x.b[i];return *this;}
    int wt()const{return pc(b[0])+pc(b[1])+pc(b[2])+pc(b[3])+pc(b[4]);}
    bool has(int q)const{return (b[q/M]>>(q%M))&1;}
    void flip(int q){b[q/M]^=U(1)<<(q%M);}
};
Bits operator^(Bits x,const Bits& y){return x^=y;}
constexpr int NW=(N+63)/64;
using Big=array<U,NW>;
vector<Big> piv(N);
vector<int> stabinc[N];
bool direct_mode=false;
int W,exch; bool shiftok;
atomic<bool> done{false};vector<int> answer;
long long nodes=0,localnodes=0, roots=0;
#pragma omp threadprivate(nodes,localnodes,roots)
long long totalNodes=0,totalLocal=0,totalRoots=0;
int transpose(int q){
    int f=q/M,t=q%M;
    return M*(f<25?5*(f%5)+f/5:25+4*((f-25)%4)+(f-25)/4)+t;
}
bool nontrivial(Big w){
    for(int i=N-1;i>=0;i--)if((w[i/64]>>(i%64))&1){
        if(!piv[i][i/64])return true;
        for(int j=0;j<=i/64;j++)w[j]^=piv[i][j];
    }
    return false;
}
void submit(const Big& w){
    if(!nontrivial(w))return;
    #pragma omp critical(witness)
    if(!done){for(int i=0;i<N;i++)if(w[i/64]>>(i%64)&1)answer.push_back(exch?transpose(i):i);
        sort(answer.begin(),answer.end());done=true;}
}
struct Entry { U s; uint32_t p; };
struct Table{
    static constexpr int H=1<<17;
    vector<Entry> a;vector<int> offs;
    static unsigned hash(U s){return ((s^(s>>17))*0x9e3779b97f4a7c15ULL)>>(64-17);}
    void build(const vector<Bits>& c,int e){
        offs.assign(H+1,0);vector<Entry> raw;
        auto put=[&](U s,uint32_t p){raw.push_back({s,p});offs[hash(s)+1]++;};
        put(0,0);
        int n=c.size();for(int x=0;x<n;x++){U a=c[x].b[e];unsigned p=x+1;put(a,p);
            for(int y=x+1;y<n;y++){U b=a^c[y].b[e];unsigned t=p|((y+1)<<8);put(b,t);
                for(int z=y+1;z<n;z++)put(b^c[z].b[e],t|((z+1)<<16));}}
        partial_sum(offs.begin(),offs.end(),offs.begin());auto idx=offs;
        a.resize(raw.size());for(auto x:raw)a[idx[hash(x.s)]++]=x;
    }
    int bucket(U s)const{auto h=hash(s);return offs[h+1]-offs[h];}
};
struct Linear{
    Bits syn[5*M],sol[5*M];vector<Bits> ker;
    static int top(const Bits& s){
        for(int b=4;b>=0;b--)if(s.b[b])return M*b+63-__builtin_clzll(s.b[b]);
        return -1;
    }
    void build(const vector<Bits>& cols,int known){
        for(int q=0;q<(int)cols.size();q++){
            Bits s=cols[q],w;w.flip(q);
            for(int e=0;e<5;e++)if(!(known>>e&1))s.b[e]=0;
            int k;while((k=top(s))>=0 && syn[k].b[k/M]){s^=syn[k];w^=sol[k];}
            if(k<0)ker.push_back(w);
            else {syn[k]=s;sol[k]=w;}
        }
    }
    bool solve(Bits s,Bits& w)const{
        int k;while((k=top(s))>=0){
            if(!syn[k].b[k/M])return false;
            s^=syn[k];w^=sol[k];
        }
        return true;
    }
};
#include "filters.hpp"
struct Slice{
    Filter* flt[5][5]{};
    int F,E,qs[105],nei[5];
    vector<Bits> col;vector<int> inc[5][M];
    Table tab[5];Linear lin[32];
    // A qubit contributes exactly one bit to each cell; every odd bit needs a distinct qubit.
    static int cell_bound(int,U t){return t ? pc(t) : 2;}
    // This bound applies to a whole active (nonempty) slice. Hash collisions only lower a stored cost.
    int positive_lower(const Bits& s,int mask)const{
        int lb=0;
        for(int e=0;e<E;e++)if(mask>>e&1)lb=max(lb,cell_bound(e,s.b[e]));
        if(direct_mode)return lb;
        for(int e=0;e<E;e++)if(mask>>e&1)
            for(int f=e+1;f<E;f++)if(mask>>f&1)
                lb=max(lb,flt[e][f]->lower(s.b[e],s.b[f]));
        return lb;
    }
    int known(int mask)const{
        int k=0;for(int e=0;e<E;e++)if(mask>>nei[e]&1)k|=1<<e;return k;
    }
    int lower(const Bits& s,int mask)const{
        int lb=0;
        for(int e=0;e<E;e++)if(mask>>e&1)lb=max(lb,pc(s.b[e]));
        return lb;
    }
};
Slice sl[NS];
int priority[1<<NS][NS];
struct State{
    Bits target[NS]{}, word[NS]{};
    int lo[NS]{},fixed=0,spent=0,parity=0;
};
void search(const State& s);
unsigned short overlap[420]{};
#pragma omp threadprivate(overlap)
int threshold[420]{};
void accept(const State& s,int v,const Bits& w,int wt){
    if((wt%2)!=s.parity || wt<s.lo[v] || wt+s.spent>W || done)return;
    State a=s;a.fixed|=1<<v;a.word[v]=w;a.spent+=wt;
    const Slice& d=sl[v];
    Bits sig;
    int qubits[5*M],nq=0;
    for(int f=0;f<d.F;f++)for(U m=w.b[f];m;m&=m-1){
        int k=f*M+tz(m);sig^=d.col[k];qubits[nq++]=d.qs[k];
    }
    // Select the least (weight + priority, slice index). Every competing slice obeys the implied lower bound.
    int score=wt+priority[s.fixed][v];
    for(int u=0;u<NS;u++)if(u!=v && !(a.fixed>>u&1))
        a.lo[u]=max(a.lo[u],score-priority[s.fixed][u]+int(u<v));
    int need=a.spent;
    for(int e=0;e<d.E;e++){
        int u=d.nei[e], rev=v<5?v:v-5;
        if(s.fixed>>u&1){if(sig.b[e]!=s.target[v].b[e])return;}
        else {a.target[u].b[rev]=sig.b[e];
              a.lo[u]=max(a.lo[u],sl[u].positive_lower(a.target[u],sl[u].known(a.fixed)));}
    }
    for(int u=0;u<NS;u++)if(!(a.fixed>>u&1)){a.lo[u]+=(a.lo[u]^a.parity)&1;need+=a.lo[u];}
    if(need>W)return;
    if(direct_mode){search(a);return;}
    // Flipping a stabilizer cannot improve (total weight, U weight) in a minimum representative.
    int delta=32+(v<5);bool ok=true;
    for(int i=0;i<nq;i++)for(int h:stabinc[qubits[i]]){
        overlap[h]+=delta;ok &= 2*overlap[h]<=threshold[h];
    }
    if(ok)search(a);
    for(int i=0;i<nq;i++)for(int h:stabinc[qubits[i]])overlap[h]-=delta;

}
struct Listing{
    const State& s;const Slice& d;int v,known,cap;
    void emit(Bits w){accept(s,v,w,w.wt());}
    void affine(const Linear& lin,Bits sig,Bits w,Bits ban,int left){
        Bits a;
        for(int e=0;e<5;e++)if(!(known>>e&1))sig.b[e]=0;
        if(!lin.solve(sig,a))return;
        int n=lin.ker.size();assert(n<=16);
        for(int p=0;p<(1<<n);p++){
            if(p)a^=lin.ker[__builtin_ctz(p)];
            bool ok=true;for(int f=0;f<d.F;f++)if(a.b[f]&ban.b[f])ok=false;
            if(ok && a.wt()<=left)emit(w^a);
        }
    }
    void rec(Bits sig,Bits w,Bits ban,int left){
        localnodes++;if(done || d.lower(sig,known)>left)return;
        if(!direct_mode && known && d.lin[known].ker.size()<=10){
            affine(d.lin[known],sig,w,ban,left);return;
        }
        if(!direct_mode && pc(known)>=2 && left>=3 && left<=5){
            bool above=false,empty=true;
            for(int e=0;e<d.E;e++)if(known>>e&1){
                empty &= !sig.b[e];
                for(int f=e+1;f<d.E;f++)if((known>>f&1) && d.flt[e][f]->lower(sig.b[e],sig.b[f])>left)above=true;
            }
            if(above){if(empty)emit(w);return;}
        }
        if(!direct_mode && left<=3 && known){
            int best=-1,count=INT32_MAX;
            for(int e=0;e<d.E;e++)if(known>>e&1){
                int b=d.tab[e].bucket(sig.b[e]);if(b<count){count=b;best=e;}
            }
            const auto& tab=d.tab[best];U t=sig.b[best];auto h=tab.hash(t);
            for(int i=tab.offs[h];i<tab.offs[h+1];i++){
                const auto a=tab.a[i];if(a.s!=t)continue;
                unsigned p=a.p;
                if(left<3 && (p>>(8*left)))continue;
                Bits x=w,rem=sig;bool ok=true;
                while(p){int q=(p&255)-1;p>>=8;if(ban.has(q)){ok=false;break;}
                    x.flip(q);rem^=d.col[q];}
                if(ok){for(int e=0;e<d.E;e++)if((known>>e&1)&&rem.b[e])ok=false;
                    if(ok)emit(x);}
            }return;
        }
        if(!left){emit(w);return;}
        for(int e=0;e<d.E;e++)if((known>>e&1) && sig.b[e]){
            int t=tz(sig.b[e]);
            // At the selected odd graph vertex at least one unused incident edge is mandatory. Branch on the first such edge.
            for(int q:d.inc[e][t])if(!ban.has(q)){
                ban.flip(q);w.flip(q);rec(sig^d.col[q],w,ban,left-1);w.flip(q);
            }
            return;
        }
        emit(w);
        // Once all known cells close, a further local cycle can start at its least unused edge.
        for(int q=0;q<d.F*M;q++)if(!ban.has(q)){
            ban.flip(q);w.flip(q);rec(sig^d.col[q],w,ban,left-1);w.flip(q);
        }
    }
};
struct Choice{int v,cap;};
vector<Choice> choices(State& s){
    int rem=W-s.spent,base=0;
    vector<int> vs;
    for(int v=0;v<NS;v++)if(!(s.fixed>>v&1)){
        base+=s.lo[v];vs.push_back(v);
    }
    if(base>rem)return {};
    if(vs.size()==1)return {{vs[0],rem}};
    // If each remaining slice exceeded its cap, the total would exceed the budget.
    // Allocate the slack with a preference for slices constrained by more known cells.
    int caps[NS];
    for(int v:vs){
        caps[v]=s.lo[v]-1;
    }
    for(int i=0;i<=rem-base;i++){
        int v=*min_element(vs.begin(),vs.end(),[&](int a,int b){return caps[a]+priority[s.fixed][a]<caps[b]+priority[s.fixed][b];});
        caps[v]++;
    }
    stable_sort(vs.begin(),vs.end(),[&](int a,int b){return caps[a]+priority[s.fixed][a]<caps[b]+priority[s.fixed][b];});
    vector<Choice> out;for(int v:vs)if(caps[v]>=s.lo[v])out.push_back({v,caps[v]});
    return out;
}
void search(const State& s){
    nodes++;if(done)return;
    if(s.fixed==MASK){
        Big w{};for(int i=0;i<NS;i++)for(int f=0;f<sl[i].F;f++)
            for(U m=s.word[i].b[f];m;m&=m-1){int q=sl[i].qs[f*M+tz(m)];w[q/64]|=U(1)<<(q%64);}
        submit(w);return;
    }
    State a=s;
    for(auto [v,cap]:choices(a)){
        Listing list{a,sl[v],v,sl[v].known(a.fixed),cap};
        list.rec(a.target[v],{},{},cap);

    }
}
void load(istream& in){
    int m,ns,trans,sym;in>>m>>ns>>sym>>trans;assert(m==M&&ns<=420);exch=trans;shiftok=sym;
    int vertex[N],loc[N];
    for(int v=0;v<NS;v++){auto& d=sl[v];d.F=v<5?5:4;d.E=v<5?4:5;
        d.col.resize(d.F*M);
        for(int i=0;i<d.F*M;i++){
            int f=i/M,glob=M*(v<5?5*f+v:25+4*(v-5)+f)+i%M;
            d.qs[i]=glob;loc[glob]=i;vertex[glob]=v;
        }
        for(int e=0;e<d.E;e++)d.nei[e]=v<5?5+e:e;
    }
    for(int h=0;h<20*M;h++){
        int r=h/(5*M),j=h/M%5,t=h%M,k;in>>k;
        while(k--){int q;in>>q;int v=vertex[q],l=loc[q],e=v<5?r:j;
            assert((v<5&&v==j)||(v>=5&&v==5+r));
            sl[v].col[l].b[e]|=U(1)<<t;sl[v].inc[e][t].push_back(l);}
    }
    for(int h=0;h<ns;h++){
        int k;in>>k;Big b{};int u=0;
        for(int j=0;j<k;j++){int q;in>>q;u+=q<25*M;stabinc[q].push_back(h);b[q/64]|=U(1)<<(q%64);}
        threshold[h]=32*k+u;
        for(int i=N-1;i>=0;i--)if(b[i/64]>>(i%64)&1){
            if(!piv[i][i/64]){piv[i]=b;break;}
            for(int j=0;j<=i/64;j++)b[j]^=piv[i][j];
        }
    }
    assert(in);
    #pragma omp parallel for schedule(dynamic)
    for(int v=0;v<NS;v++){
        auto& d=sl[v];for(int e=0;e<d.E;e++){
            if(!direct_mode)d.tab[e].build(d.col,e);
            for(const auto& c:d.col)assert(pc(c.b[e])==1);
        }
        for(int k=1;k<(1<<d.E);k++)if(!direct_mode || k==(1<<d.E)-1)d.lin[k].build(d.col,k);
    }
}
U rot(U s,int t){return ((s<<t)&ALL)|(s>>(M-t));}
void filters(){
    vector<Filter*> unique;
    for(auto& d:sl)for(int e=0;e<d.E;e++)for(int f=e+1;f<d.E;f++){
        vector<pair<U,U>> cols;for(auto& q:d.col)cols.emplace_back(q.b[e],q.b[f]);
        Filter* match=nullptr;
        for(auto* t:unique)if(t->cols.size()==cols.size()){
            for(int k=0;k<M;k++)if(rot(cols[0].first,k)==t->cols[0].first && rot(cols[0].second,k)==t->cols[0].second){
                bool same=true;
                for(int i=1;i<(int)cols.size()&&same;i++)
                    same=rot(cols[i].first,k)==t->cols[i].first && rot(cols[i].second,k)==t->cols[i].second;
                if(same){match=t;break;}
            }
            if(match)break;
        }
        if(!match){match=new Filter;match->cols=move(cols);unique.push_back(match);}
        d.flt[e][f]=match;
    }
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(int)unique.size();i++)unique[i]->build();
}
struct Job{const State* initial;int v,cap,q,p;};
void pure(){
    // With just one side occupied, different slices never share a syndrome cell. A minimum logical then lies in one slice.
    bool visited[NS]{};
    for(int v=0;v<NS && !done;v++)if(!visited[v]){
        auto& d=sl[v];vector<int> same{v};visited[v]=true;
        for(int z=v+1;z<NS;z++)if(!visited[z]&&sl[z].F==d.F){
            bool eq=true;
            for(int i=0;i<d.F*M;i++)for(int e=0;e<d.E;e++)eq &= d.col[i].b[e]==sl[z].col[i].b[e];
            if(eq){same.push_back(z);visited[z]=true;}
        }auto& basis=d.lin[(1<<d.E)-1].ker;
        int k=basis.size();assert(k<=35);if(!k)continue;
        // Gray enumeration visits every pure kernel word; each slice fits in two words.
        using P=array<U,2>;vector<P> b(k);
        for(int i=0;i<k;i++)for(int q=0;q<d.F*M;q++)if(basis[i].has(q))b[i][q/64]|=U(1)<<(q%64);
        int low=min(k,20);
        #pragma omp parallel for schedule(static)
        for(int h=0;h<(1<<(k-low));h++){
            P a{};for(int i=low;i<k;i++)if(h>>(i-low)&1)for(int j=0;j<2;j++)a[j]^=b[i][j];
            for(int i=0;i<(1<<low);i++){
                if(i){auto &r=b[__builtin_ctz(i)];for(int j=0;j<2;j++)a[j]^=r[j];}
                if(pc(a[0])+pc(a[1])<=W && (a[0]|a[1])){
                    for(int vp:same){
                        Big z{};for(int q=0;q<d.F*M;q++)if(a[q/64]>>(q%64)&1){int g=sl[vp].qs[q];z[g/64]|=U(1)<<(g%64);}submit(z);
                    }
                }
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;W=atoi(argv[2]);ifstream in(argv[1]);
    direct_mode=std::getenv("QD_DIRECT")!=nullptr;
    auto t=chrono::steady_clock::now();load(in);pure();if(!done && !direct_mode && W>=4)filters();
    for(int mask=0;mask<=MASK;mask++)for(int v=0;v<NS;v++){
        int k=pc(sl[v].known(mask));
        priority[mask][v]=k>=sl[v].F? -1000 : (k?-4*k:30);
    }
    vector<Job> jobs;deque<State> initial;
    
    // A mixed even word costs at least 2+2; a mixed odd word occupies all nine slices.
    for(int parity=0;parity<=1;parity++)
    for(int active=MASK;active>=1;active--)if(!done && W>=4 && (active&31)&&(active&480)&&(!parity || active==MASK)){
        State a;a.fixed=MASK^active;a.parity=parity;
        // A monomial cell equates its two slice parities; the slice incidence graph is complete bipartite.
        for(int v=0;v<NS;v++)if(active>>v&1){a.lo[v]=max(parity?1:2,sl[v].positive_lower({},sl[v].known(a.fixed)));a.lo[v]+=(a.lo[v]^parity)&1;}
        initial.push_back(a);
        for(auto [v,cap]:choices(a)){
            auto& d=sl[v];
            for(int q=0;q<d.F*M;q++)if(!shiftok||q%M==0){
                jobs.push_back({&initial.back(),v,cap,q,-1});
                if(cap>=2)for(int p=q+1;p<d.F*M;p++)jobs.push_back({&initial.back(),v,cap,q,p});
            }

        }
    }
    // The first positive slice can be translated so its first occupied fibre contains position zero.
    #pragma omp parallel
    {
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<jobs.size();i++)if(!done){
            const auto& j=jobs[i];const auto& s=*j.initial;auto& d=sl[j.v];int k=d.known(s.fixed);
            Bits w,ban;w.flip(j.q);
            Listing ls{s,d,j.v,k,j.cap};roots++;
            if(j.p<0){accept(s,j.v,w,1);continue;}
            w.flip(j.p);for(int x=0;x<=j.p;x++)ban.flip(x);
            ls.rec(s.target[j.v]^d.col[j.q]^d.col[j.p],w,ban,j.cap-2);
        }
        #pragma omp atomic
        totalNodes+=nodes;
        #pragma omp atomic
        totalLocal+=localnodes;
        #pragma omp atomic
        totalRoots+=roots;
    }
    cerr<<"cutoff="<<W<<" jobs="<<totalRoots<<" states="<<totalNodes<<" local="<<totalLocal<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" threads="<<omp_get_max_threads()<<"\n";
    if(!done)cout<<"{\"status\":\"EXCLUDED\"}\n";
    else{cout<<"{\"status\":\"WITNESS\",\"weight\":"<<answer.size()<<",\"support\":[";for(size_t i=0;i<answer.size();i++)cout<<(i?",":"")<<answer[i];cout<<"]}\n";}
}
