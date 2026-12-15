#define main scout_old_main
#include "scout.cpp"
#undef main
using Syn=array<B,3>;
struct Column{Syn s{};Packed w{};};
int peak(const Syn& a){for(int r=2;r>=0;r--)if(a[r])return r*M+high(a[r]);return -1;}
void addcol(Column& a,const Column& b){for(int r=0;r<3;r++)a.s[r]^=b.s[r];a.w=plusw(a.w,b.w);}
struct Tree{
    Column pivot[273]{},reduced[637];
    vector<int> history;
    vector<Packed> kernel;
    vector<int> singles[M],mates[M][M];
    int row,maxdepth,trialcap,baseCount=0;uint64_t leaves=0,words=0;
    void propose(const Packed& w){
        int d=kernel.size(),k=min(d,trialcap);Packed x=w;int d0=max(0,d-k);
        if(d>=30)return;
        for(int j=0;j<(1<<k);j++){
            if(j)x=plusw(x,kernel[d0+__builtin_ctz(j)]);
            int z=wt(x);if(z<best)emit(x,z);
        }
        words+=1<<k;
    }
    void insert(Column a){
        int k;while((k=peak(a.s))>=0){
            if(!pivot[k].s[k/M]){pivot[k]=a;history.push_back(k);return;}
            addcol(a,pivot[k]);
        }
        propose(a.w);kernel.push_back(a.w);
    }
    void extend(const vector<int>& pool,int start,int depth,array<int,4>& choice){
        if(depth>=maxdepth||kernel.size()>=26)return;
        for(int h=start;h<(int)pool.size();h++){
            int p=pool[h],nh=history.size(),nk=kernel.size();
            choice[depth]=p;
            for(int q:singles[p])insert(reduced[q]);
            for(int i=0;i<depth;i++)for(int q:mates[min(p,choice[i])][max(p,choice[i])])insert(reduced[q]);
            leaves++;extend(pool,h+1,depth+1,choice);
            while((int)history.size()>nh){int k=history.back();history.pop_back();pivot[k].s={};}
            kernel.resize(nk);
        }
    }
    void run(mt19937_64& rng,int mode){
        row=rng()%3;int nbase=47+rng()%7;
        maxdepth=3;trialcap=9;
        vector<int> time(M);iota(time.begin(),time.end(),0);shuffle(time.begin(),time.end(),rng);
        B T=0;for(int i=0;i<nbase;i++)T|=B(1)<<time[i];
        vector<int> pool(time.begin()+nbase,time.end());pool.resize(min<int>(pool.size(),19));
        B target=T;for(int i:pool)target|=B(1)<<i;
        vector<int> core,rest;
        for(int q=0;q<637;q++){
            B mask=U.col[q][row];if(mask&~target)continue;
            B extra=mask&~T;
            if(!extra)core.push_back(q);
            else{
                int i=low(extra);if(pc(extra)==1)singles[i].push_back(q);else mates[i][high(extra)].push_back(q);
                rest.push_back(q);
            }
        }
        shuffle(core.begin(),core.end(),rng);
        auto input=[&](int q){Column a;for(int r=0;r<3;r++)a.s[r]=U.col[q][r];a.w[q/64]=L(1)<<(q%64);return a;};
        for(int q:core)insert(input(q));
        // Reduce every optional column once against the shared base before scanning neighboring erasures.
        for(int q:rest){Column a=input(q);for(int r=2;r>=0;r--){
            B mask=a.s[r];while(mask){int i=high(mask),k=r*M+i;if(pivot[k].s[r])addcol(a,pivot[k]);mask=a.s[r]&((B(1)<<i)-1);}
        }reduced[q]=a;}
        array<int,4> cs{};extend(pool,0,0,cs);
    }
};
int main(int argc,char**argv){
    load(argv[1]);U.init(true);int trials=atoi(argv[2]),seed=atoi(argv[3]);best=atoi(argv[4]);double t=now();
    uint64_t leaves=0,words=0;
    #pragma omp parallel reduction(+:leaves,words)
    {
        mt19937_64 rng(seed+omp_get_thread_num()*10007);
        #pragma omp for schedule(static)
        for(int i=0;i<trials;i++){Tree tree;tree.run(rng,i);leaves+=tree.leaves;words+=tree.words;}
    }
    cerr<<"trees="<<trials<<" extensions="<<leaves<<" words="<<words<<" seconds="<<now()-t<<" best="<<best<<"\n";
}
