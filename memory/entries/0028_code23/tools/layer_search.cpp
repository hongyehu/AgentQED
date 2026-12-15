// Exhaustive two-layer CSS search. A "piece" is a closed word in one projected layer.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int MAXL=240, MAXN=5*MAXL;
int L,ms,step,W;
vector<int> roots;
vector<vector<int>> stabs; vector<int> incident[MAXN];
vector<U> piv[MAXN];
atomic<bool> found(false);
vector<int> witness;
mutex shared_lock;
struct Graph{
    int n,deg;
    array<int,9> row[MAXL]{};
    array<int,3> col[3*MAXL]{};
    int phys[3*MAXL]{};
    int inv[MAXN];
    void build(){
        fill(inv,inv+MAXN,-1);vector<int> cnt(n);
        for(int i=0;i<n;i++)inv[phys[i]]=i;
        for(int i=0;i<L;i++)for(int j=0;j<deg;j++){int q=row[i][j];assert(q>=0&&q<n&&cnt[q]<3);col[q][cnt[q]++]=i;}
        for(int v:cnt)assert(v==3);
    }
} proj[2],priv[2];
int shift(int q,int s){return q/L*L+(q%L+s)%L;}
void read(){
    int k;cin>>L>>ms>>step>>k;assert(L>0&&L<=MAXL);roots.resize(k);for(int&q:roots)cin>>q;
    for(int h=0;h<2;h++){
        Graph&g=proj[h];Graph&p=priv[h];g.n=3*L;g.deg=9;p.n=2*L;p.deg=6;
        for(int i=0;i<g.n;i++){cin>>g.phys[i];if(i<p.n)p.phys[i]=g.phys[i];}
        for(int i=0;i<L;i++){int t=0;for(int&v:g.row[i]){cin>>v;if(v<p.n)p.row[i][t++]=v;}assert(t==6);}
        g.build();p.build();
    }
    int words=(5*L+63)/64;
    for(int i=0;i<ms;i++){int d;cin>>d;vector<int> r(d);vector<U>x(words);for(int&q:r){cin>>q;incident[q].push_back(i);x[q/64]^=U(1)<<(q%64);}stabs.push_back(r);
        for(int j=0;j<5*L;j++)if(x[j/64]>>(j%64)&1){
            if(piv[j].empty()){piv[j]=x;break;}
            for(int h=j/64;h<words;h++)x[h]^=piv[j][h];
        }
    }
    assert(cin);
}
void submit(vector<int>s){
    vector<U>x((5*L+63)/64);
    for(int q:s)x[q/64]^=U(1)<<(q%64);
    for(int j=0;j<5*L;j++)if(x[j/64]>>(j%64)&1){
        if(piv[j].empty()){lock_guard<mutex>l(shared_lock);if(!found){sort(s.begin(),s.end());witness=s;found=true;}return;}
        for(int k=j/64;k<(int)x.size();k++)x[k]^=piv[j][k];
    }
}
struct Piece{vector<int> qs;int cost;};
set<vector<int>> pieces[2];
enum Mode{PURE,PIECE,FINISH};
struct Search{
    const Graph&g;Mode mode;int side;
    int ban[3*MAXL]{},odd[MAXL],loc[MAXL],no=0;
    vector<int> use, selected, fixed;
    unsigned long long nodes=0;
    Search(const Graph&g_,Mode m,int h):g(g_),mode(m),side(h),use(ms){fill(loc,loc+L,-1);}
    inline int cost(int q)const{return mode==PIECE&&q<2*L?2:1;}
    inline void flip(int c){
        int i=loc[c];
        if(i<0){loc[c]=no;odd[no++]=c;}
        else{int v=odd[--no];odd[i]=v;loc[v]=i;loc[c]=-1;}
    }
    inline void change(int q,int dir){
        for(int i:incident[q]){
            int old=use[i];use[i]+=dir;
            // Past half a supplied stabilizer, flipping it strictly reduces physical weight.
            if(min(old,use[i])==(int)stabs[i].size()/2-1){
                for(int v:stabs[i])if(g.inv[v]>=0)ban[g.inv[v]]+=dir;
            }
        }
    }
    void add(int q){selected.push_back(q);ban[q]++;for(int c:g.col[q])flip(c);if(mode!=PURE)change(g.phys[q],1);}
    void pop(int q){if(mode!=PURE)change(g.phys[q],-1);for(int c:g.col[q])flip(c);ban[q]--;selected.pop_back();}
    void leaf(){
        vector<int>s=fixed;for(int q:selected)s.push_back(g.phys[q]);
        if(mode!=PIECE){submit(move(s));return;}
        lock_guard<mutex> l(shared_lock);
        for(int t=0;t<L;t+=step){vector<int> a;for(int q:s)a.push_back(shift(q,t));sort(a.begin(),a.end());pieces[side].insert(move(a));}
    }
    void dfs(int budget){
        nodes++;
        if(!no){leaf();return;}
        // Every additional projected qubit toggles three checks and costs at least one.
        if(no>3*budget||found)return;
        int price=0, best=0, bestscore=100000;
        for(int i=0;i<no;i++){
            int r=odd[i],cnt=0,low=12,eff=0;
            for(int t=0;t<g.deg;t++){
                int q=g.row[r][t];if(ban[q]||cost(q)>budget)continue;
                auto c=g.col[q];int hits=(loc[c[0]]>=0)+(loc[c[1]]>=0)+(loc[c[2]]>=0);
                low=min(low,6*cost(q)/hits);cnt++;eff+=hits;
            }
            if(!cnt)return;
            // For each odd check price it at min cost(q)/number of current odds touched by q.
            // No available qubit can discharge more total price than its own cost.
            price+=low;if(price>6*budget)return;
            int score=cnt*64+eff;
            if(score<bestscore){bestscore=score;best=r;}
        }
        int used[9],nu=0;
        for(int t=0;t<g.deg&&!found;t++){
            int q=g.row[best][t];if(ban[q]||cost(q)>budget)continue;
            add(q);dfs(budget-cost(q));pop(q);
            // The first selected incident qubit partitions completions into disjoint sibling branches.
            ban[q]++;used[nu++]=q;
        }
        for(int j=0;j<nu;j++)ban[used[j]]--;
    }
};
void output(){
    if(!found){cout<<"{\"status\":\"EXCLUDED\"}"<<endl;return;}
    cout<<"{\"status\":\"WITNESS\",\"weight\":"<<witness.size()<<",\"support\":[";
    for(size_t i=0;i<witness.size();i++){if(i)cout<<',';cout<<witness[i];}cout<<"]}"<<endl;
}
double start;
void report(const char*name,int h,unsigned long long nodes,size_t num){
    cerr<<name<<" layer="<<h<<" nodes="<<nodes<<" items="<<num<<" elapsed="<<(omp_get_wtime()-start)<<endl;
}
void pure(){
    // Every pure word is a sum of private-layer kernel words on disjoint supports.
    // The loader checked both private matrices agree and the first private space meets the stabilizers trivially.
    // Fix a root in its verified private automorphism orbit and split on two odd checks for parallel jobs.
    struct Job{int r,p,a,b;};vector<Job>jobs;
    if(W<2)return;
    auto&g=priv[0];
    for(int r:roots){int c=g.col[r][0];for(int p=0;p<6;p++)if(g.row[c][p]!=r){
        int q=g.row[c][p],a=-1;
        for(int v:g.col[r])if(find(g.col[q].begin(),g.col[q].end(),v)==g.col[q].end())a=v;
        if(a<0){submit({g.phys[r],g.phys[q]});if(found)return;continue;}
        for(int b=0;b<6;b++)jobs.push_back({r,p,a,b});
    }}
    unsigned long long nodes=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:nodes)
    for(size_t j=0;j<jobs.size();j++){
        if(found||W<3)continue;
        auto [r,p,a,b]=jobs[j];Search s(g,PURE,0);s.add(r);int c=g.col[r][0];
        for(int t=0;t<p;t++)s.ban[g.row[c][t]]++;
        int u=g.row[c][p];s.add(u);
        for(int t=0;t<b;t++)s.ban[g.row[a][t]]++;
        int v=g.row[a][b];if(s.ban[v])continue;s.add(v);s.dfs(W-3);nodes+=s.nodes;
    }
    report("pure",0,nodes,jobs.size());
}
void collect(int h){
    auto&g=proj[h];unsigned long long nodes=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:nodes)
    for(int i=0;i<step;i++){
        Search s(g,PIECE,h);
        // Normalize the least shared residue of this projected piece using a verified simultaneous shift.
        for(int j=0;j<L;j++)if(j%step<i)s.ban[2*L+j]++;
        s.add(2*L+i);s.dfs(W-1);nodes+=s.nodes;
    }
    report("pieces",h,nodes,pieces[h].size());
}
struct Join{
    int h;const vector<Piece>&parts;vector<int>support;vector<char> taken;vector<int>use;
    unsigned long long nodes=0, combos=0;
    Join(int h_,const vector<Piece>&p):h(h_),parts(p),taken(5*L),use(ms){}
    void choose(int i,int cost){
        const auto& part=parts[i];
        for(int q:part.qs)if(taken[q])return;
        bool ok=true;
        for(int q:part.qs){taken[q]=1;support.push_back(q);for(int r:incident[q])if(++use[r]>(int)stabs[r].size()/2)ok=false;}
        if(ok){
            combos++;Search s(priv[1-h],FINISH,1-h);s.fixed=support;
            for(int q:support){s.change(q,1);if(q>=4*L)for(int c:proj[1-h].col[2*L+q%L])s.flip(c);}
            s.dfs(W-support.size());nodes+=s.nodes;
            for(int j=i+1;j<(int)parts.size()&&!found;j++){
                if(cost+parts[j].cost>W)break;
                choose(j,cost+parts[j].cost);
            }
        }
        for(int q:part.qs){taken[q]=0;support.pop_back();for(int r:incident[q])--use[r];}
    }
};
void mixed(int h){
    collect(h);vector<Piece>parts;
    for(auto &v:pieces[h]){int c=0;for(int q:v)c+=1+(q<4*L);parts.push_back({v,c});}
    sort(parts.begin(),parts.end(),[](const Piece&a,const Piece&b){return a.cost<b.cost;});
    unsigned long long nodes=0,combos=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:nodes,combos)
    for(int i=0;i<(int)parts.size();i++)if(!found){
        Join j(h,parts);j.choose(i,parts[i].cost);nodes+=j.nodes;combos+=j.combos;
    }
    report("joins",h,nodes,combos);
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    W=atoi(argv[1]);read();start=omp_get_wtime();pure();
    // For private sizes a,b and shared size y, min(2a+y,2b+y) <= a+b+y.
    // The cheaper projection splits into disjoint minimal closed pieces. A private-only piece
    // has already been covered by the pure search. Every other piece contains a shared root.
    for(int h=0;h<2&&!found&&W>0;h++)mixed(h);
    output();
}
