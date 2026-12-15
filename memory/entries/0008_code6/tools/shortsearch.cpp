#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int BS=16;
struct Row{U x[BS]={};U tag=0;};
struct Subcode{vector<int> fs;vector<Row> basis;};
atomic<int> best{INT_MAX};
int target=0;
int m;
int weight(const Row& a,int words){
    int w=0;for(int i=0;i<words;i++)w+=__builtin_popcountll(a.x[i]);return w;
}
void submit(const Row &a,const Subcode& c,int w){
    if(!a.tag||w>=best)return;
    #pragma omp critical
    if(w<best){
        best=w;ofstream out("short_best.json");out<<"[";int count=0;
        for(int i=0;i<(int)c.fs.size()*m;i++)if(a.x[i/64]>>(i%64)&1)out<<(count++?",":"")<<c.fs[i/m]*m+i%m;
        out<<"]\n";cerr<<"weight "<<w<<" fibres";for(int i:c.fs)cerr<<" "<<i;cerr<<"\n";
    }
}
void search(const Subcode& c,int iters,int seed){
    mt19937 gen(seed);int n=c.fs.size()*m,nw=(n+63)/64,r=c.basis.size();
    vector<Row>a=c.basis;
    vector<int> order(n);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),gen);
    int k=0;vector<int> info(r),free;
    for(int q:order){
        int i=k;while(i<r&&!(a[i].x[q/64]>>(q%64)&1))i++;
        if(i==r){free.push_back(q);continue;}
        swap(a[i],a[k]);info[k]=q;
        for(int j=0;j<r;j++)if(j!=k&&(a[j].x[q/64]>>(q%64)&1)){
            for(int b=0;b<nw;b++)a[j].x[b]^=a[k].x[b];a[j].tag^=a[k].tag;
        }
        k++;
    }
    for(auto &u:a)submit(u,c,weight(u,nw));
    for(int it=0;it<iters && best>target;it++){
        int p=gen()%free.size(),q=free[p];
        int hits[1024],nh=0;
        for(int j=0;j<r;j++)if(a[j].x[q/64]>>(q%64)&1)hits[nh++]=j;
        if(!nh)continue;
        int h=hits[gen()%nh];swap(info[h],free[p]);
        Row &x=a[h];
        for(int i=0;i<nh;i++)if(hits[i]!=h){
            Row& y=a[hits[i]];
            for(int b=0;b<nw;b++)y.x[b]^=x.x[b];
            y.tag^=x.tag;if(y.tag)submit(y,c,weight(y,nw));
        }
    }
}
int main(int argc,char**argv){
    int n;cin>>m>>n;vector<Subcode> cs(n);
    if(m<=0 || m*8>BS*64)return 2;
    for(auto&c:cs){
        int z,r;cin>>z;c.fs.resize(z);for(auto&j:c.fs)cin>>j;cin>>r;
        c.basis.resize(r);for(auto&u:c.basis){cin>>u.tag;for(int b=0;b<(m*z+63)/64;b++)cin>>u.x[b];}
    }
    int iters=argc>1?atoi(argv[1]):1000,reps=argc>2?atoi(argv[2]):1;
    if(argc>3){target=atoi(argv[3]);best=target+1;}
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<int(cs.size())*reps;i++){
        auto &c=cs[i%cs.size()];
        int first=count_if(c.fs.begin(),c.fs.end(),[](int f){return f<5;});
        // For a fast optional positive test, prioritize seven fibres split four and three.
        // All shortenings remain available in standalone sampling mode.
        if(target && (c.fs.size()!=7 || (first!=3 && first!=4)))continue;
        if(best>target)search(c,iters,37+3359*i);
    }
}
