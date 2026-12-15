#include "common.hpp"
#include <map>
#include <immintrin.h>
struct Component{vector<B> all,reps;};
vector<Component> components;
vector<B> suffix;
thread_local bool softActive=false,softAborted=false;thread_local int remainingVisits=0;thread_local double softEnd=0;
int pairLimit=0;thread_local bool pairPass=false;int softFuel=0;int bankBudget=0;int deferRank=9999;thread_local bool deferred=false;thread_local Word deferredSupport;
int row0=0,inspect=0,dimcut=32;
uint64_t nmask=0,nkernel=0,nword=0,nrecover=0;int maxdim=0;
#pragma omp threadprivate(nmask,nkernel,nword,nrecover,maxdim)
Word restrict_to(Word allowed,B keep,int row){
    for(int i=0;i<7;i++)for(int a:A[row][i])allowed[i]&=rot(keep,a);
    return allowed;
}
void peel(Word& allowed){
    // A check incident to exactly one surviving coordinate forces that coordinate to zero.
    bool changed;do{changed=false;
        for(int r=0;r<3;r++){
            B seen=0,many=0;
            for(int i=0;i<7;i++)for(int a:A[r][i]){
                B p=rot(allowed[i],M-a);many|=seen&p;seen|=p;
            }
            B one=seen&~many;if(!one)continue;changed=true;
            for(int i=0;i<7;i++)for(int a:A[r][i])allowed[i]&=~rot(one,a);
        }
    }while(changed);
}
void submitpure(const Word& s){
    for(int j=0;j<7&&!done;j++)for(int k=0;k<(sym?1:M)&&!done;k++){
        vector<int> q;for(int i=0;i<7;i++)for(B x=rot(s[i],k);x;x&=x-1)q.push_back(globalq(j,i*M+low(x)));
        submit(q);
    }
}
int floorF=getenv("EXACT_FIBRE")?atoi(getenv("EXACT_FIBRE")):-1;
int floorWeight=getenv("FIBRE_MIN")?atoi(getenv("FIBRE_MIN")):0;
int observationCut=getenv("TRACK_UPPER")?atoi(getenv("TRACK_UPPER")):0;atomic<int> observed{observationCut};
void observe(const Word& w,int z){
    if(!z||z>=observationCut||z>=observed.load(memory_order_relaxed))return;
    #pragma omp critical(factor_observed)
    if(z<observed){observed=z;ofstream f("factor.support.tmp");f<<"[";bool first=true;
        for(int i=0;i<7;i++)for(B x=w[i];x;x&=x-1){f<<(first?"":",")<<globalq(0,i*M+low(x));first=false;}
        f<<"]\n";f.close();rename("factor.support.tmp","factor.support");cerr<<"factor candidate "<<z<<"\n";}
}
bool candidate(const Word& w){int z=weight(w);observe(w,z);return z&&z<=W;}
void enumerate(const vector<Word>& ker,Word w,int k){
    if(done)return;
    if(k<=20){
        int n=1<<k;nword+=n;
        for(int t=0;t<n;t++){
            if(t)add(w,ker[__builtin_ctz(t)]);
            int a=weight(w);observe(w,a);if(a&&a<=W)submitpure(w);
        }return;
    }
    // Descending pivot coordinates of this ordered basis stay fixed in all lower-index additions.
    int p=top(ker[k-1]);int f=p/M,t=p%M;
    int fixed=pc(w[f]>>(t+1));for(int i=f+1;i<7;i++)fixed+=pc(w[i]);
    if(fixed>W)return;
    enumerate(ker,w,k-1);add(w,ker[k-1]);enumerate(ker,w,k-1);
}
#include "fastinfo.hpp"
#include <cmath>
#include "blockinfo.hpp"
void solve(Word allowed,int stage);
#include <random>
vector<unsigned> covers[19][19];
void buildcovers(){
    mt19937 rng(5278);
    for(int n=1;n<=18;n++)for(int t=0;t<n;t++){
        int k=min(n-1,t+(getenv("EXTRA")?atoi(getenv("EXTRA")):2));auto& cover=covers[n][t];
        vector<unsigned> universe,pool;for(unsigned m=0;m<(1u<<n);m++){
            int c=__builtin_popcount(m);if(c==t)universe.push_back(m);if(c==k)pool.push_back(m);
        }
        // Padding any at-most-t subset to t suffices. Verify coverage by removing every covered t-set.
        if(t>=7){
            // Mark the t-subsets of a chosen superset directly, including the larger local cover parameters.
            vector<unsigned char> hit(1u<<n);shuffle(universe.begin(),universe.end(),rng);
            vector<unsigned> drop;for(unsigned v=0;v<(1u<<k);v++)if(__builtin_popcount(v)==k-t)drop.push_back(v);
            for(unsigned a:universe)if(!hit[a]){
                vector<int> free;for(int i=0;i<n;i++)if(!(a>>i&1))free.push_back(i);
                unsigned best=a;int gain=-1;
                for(int h=0;h<6;h++){shuffle(free.begin(),free.end(),rng);unsigned b=a;for(int j=0;j<k-t;j++)b|=1u<<free[j];
                    int score=0;for(unsigned x:drop)score+=!hit[b^_pdep_u32(x,b)];
                    if(score>gain){gain=score;best=b;}}
                cover.push_back(best);for(unsigned x:drop)hit[best^_pdep_u32(x,best)]=1;
            }
            continue;
        }
        while(!universe.empty()){
            unsigned a=universe.back();vector<int> vacant;for(int j=0;j<n;j++)if(!(a>>j&1))vacant.push_back(j);
            unsigned best=a;int cnt=-1;
            for(int j=0;j<12;j++){
                shuffle(vacant.begin(),vacant.end(),rng);unsigned v=a;for(int i=0;i<k-t;i++)v|=1u<<vacant[i];
                int num=0;for(auto u:universe)num+=!(u&~v);
                if(num>cnt){cnt=num;best=v;}
            }
            cover.push_back(best);
            universe.erase(remove_if(universe.begin(),universe.end(),[&](unsigned u){return !(u&~best);}),universe.end());
        }
    }
}
int groupmax=16,extra=2;
bool cappedFinish(const vector<Word>&);
#include "shrink.hpp"
void recover(Word allowed,int stage,int dim){
    nrecover++;
    B avail=0;
    for(int f=0;f<7;f++)for(int a:A[row0][f])avail|=rot(allowed[f],M-a);
    int n=pc(avail),groups=(n+groupmax-1)/groupmax,t=W/groups;
    if(n<=W||t>=(n/groups))throw runtime_error("no shrinking cover");
    vector<int> pos;for(B x=avail;x;x&=x-1)pos.push_back(low(x));
    // Each occupied vertex has even positive degree and each symbol has degree at most two here.
    // Some group therefore contains at most floor(W/groups) occupied vertices.
    for(int g=0;g<groups;g++){
        int start=n*g/groups,end=n*(g+1)/groups,len=end-start;
        B chunk=0;for(int i=start;i<end;i++)chunk|=B(1)<<pos[i];
        for(unsigned s:covers[len][t]){
            B keep=ALL^chunk;for(unsigned u=s;u;u&=u-1)keep|=B(1)<<pos[start+__builtin_ctz(u)];
            if(dim>=65 && stage<=1){
                Word child=restrict_to(allowed,keep,row0);
                #pragma omp task firstprivate(child,stage)
                solve(child,stage+1);
            }else solve(restrict_to(allowed,keep,row0),stage+1);
        }
    }
}
void handleKernel(const vector<Word>& ker,int stage);
#include "sparse.hpp"
#include "fibres.hpp"
#include "pairjoin.hpp"
#include "onesparse.hpp"
#include "joinhalf.hpp"
#include "stripinfo.hpp"
bool cappedFinish(const vector<Word>& k){
    if(!(capFibre[0]>0||capFibre[1]>0||capFibre[2]>0))return false;
    return triangleJoin(k)||jointHalf(k,70000,450000)||oneSparse(k,200000);
}
void solve(Word allowed,int stage){
    for(int f=0;f<7;f++)if(capFibre[f]==0)allowed[f]=0;
    peel(allowed);
    if(!weight(allowed)||(floorF>=0&&pc(allowed[floorF])<floorWeight))return;
    using Syn=array<B,3>;
    Syn h[3*M]{};Word w[3*M]{};vector<Word> ker;
    for(int i=0;i<7;i++)for(B b=allowed[i];b;b&=b-1){
        int t=low(b),q=M*i+t;Syn s;for(int r=0;r<3;r++)s[r]=U.col[q][r];
        Word x{};x[i]=B(1)<<t;
        for(;;){
            int r=s[2]?2:s[1]?1:s[0]?0:-1;
            if(r<0){ker.push_back(x);break;}
            int k=M*r+high(s[r]);if(!h[k][r]){h[k]=s;w[k]=x;break;}
            for(int a=0;a<=r;a++)s[a]^=h[k][a];add(x,w[k]);
        }
    }
    int d=ker.size();maxdim=max(maxdim,d);if(!d)return;nkernel++;
    if(inspect){if(d>=dimcut)nrecover++;return;}
    if(pairPass && pairLimit && d>=pairLimit){deferred=true;deferredSupport={};for(auto& x:ker)for(int f=0;f<7;f++)deferredSupport[f]|=x[f];return;}
    if(stage==0 && bankBudget && d<deferRank){
        if(d<=10){enumerate(ker,{},d);return;}
        if(d<=39 && fastinfo(ker,20000))return;
        if((capFibre[0]>0||capFibre[1]>0||capFibre[2]>0) && d>15 && (triangleJoin(ker)||jointHalf(ker,40000,250000)||oneSparse(ker,350000)||stripInfo(ker,500000)))return;
        if(d<=63 && fastinfo(ker,bankBudget))return;
        if(d<=57 && blockinfo(ker))return;
        if(softFuel && d<=63){ShortKernel<L> sub(ker);if(sub.shallow(softFuel))return;}
        
    }
    if(stage==0 && (d>=deferRank || bankBudget)){deferred=true;deferredSupport={};for(auto& x:ker)for(int f=0;f<7;f++)deferredSupport[f]|=x[f];return;}
    handleKernel(ker,stage);
}
void handleKernel(const vector<Word>& ker,int stage){
    if(softActive&&(softAborted||--remainingVisits<0||now()>softEnd)){softAborted=true;return;}
    int d=ker.size();if(!d||done)return;
    if(floorF>=0){B available=0;for(auto& w:ker)available|=w[floorF];if(pc(available)<floorWeight)return;}
    if(d<=8){enumerate(ker,{},d);return;}
    if(d<=36 && fastinfo(ker,25000))return;
    if((capFibre[0]>0||capFibre[1]>0||capFibre[2]>0) && (triangleJoin(ker)||jointHalf(ker,800000,2500000)||oneSparse(ker,600000)||stripInfo(ker,2500000)||(!getenv("PREFER_TIME")&&((!softActive&&joined(ker))||fibreSearch(ker,stage)))))return;
    if(d<=dimcut && fastinfo(ker,25000))return;
    if(d<=50 && blockinfo(ker))return;
    // A second, independently placed erasure mask will cover any survivor. The exact completion is delegated to a smaller information-set search.
    extern void infosets(const vector<Word>&);
    if(d<=128 && !getenv("NOCOEF")){
        nrecover++;
        if(d<=64){ShortKernel<L> x(ker);typename ShortKernel<L>::Constraints h;if(softActive&&getenv("SOFT_WIDE"))x.wideSoft();else if(getenv("WIDE_GROUPS")&&!softActive)x.wide();else x.visit(x.active,h);}
        else {ShortKernel<B> x(ker);typename ShortKernel<B>::Constraints h;if(softActive&&getenv("SOFT_WIDE"))x.wideSoft();else if(getenv("WIDE_GROUPS")&&!softActive)x.wide();else x.visit(x.active,h);}
        return;
    }
    // A small time domain can no longer shrink. Disjoint binary information sets still exhaust every word.
    Word allowed{};for(auto& w:ker)for(int f=0;f<7;f++)allowed[f]|=w[f];
    B live=0;for(int f=0;f<7;f++)for(int a:A[row0][f])live|=rot(allowed[f],M-a);
    int n=pc(live),groups=(n+groupmax-1)/groupmax;
    if(n<=W || W/groups>=n/groups || W/groups>=18){infosets(ker);return;}
    recover(allowed,stage,d);
}
void infosets(const vector<Word>& initial){
    nrecover++;
    // Greedily collect disjoint systematic coordinate sets. A word of weight W has weight <= W/b in at least one of b full sets.
    const int d=initial.size();
    vector<int> free;for(int i=0;i<7*M;i++)free.push_back(i);
    vector<vector<Word>> bases;
    while(int(free.size())>=d){
        vector<Word> rs=initial;vector<int> keep;int k=0;
        for(int p:free){
            int f=p/M,t=p%M;int j=k;
            while(j<d&&!(rs[j][f]>>t&1))j++;
            if(j==d){keep.push_back(p);continue;}
            swap(rs[k],rs[j]);
            for(int j=0;j<d;j++)if(j!=k&&(rs[j][f]>>t&1))add(rs[j],rs[k]);
            k++;
        }
        if(k!=d)break;
        bases.push_back(move(rs));free=move(keep);
    }
    assert(!bases.empty());
    int cap=W/bases.size();
    for(auto& rs:bases){
        auto rec=[&](auto&& self,Word& w,int lo,int remain)->void{
            if(!remain||done)return;
            for(int i=lo;i<d;i++){
                add(w,rs[i]);nword++;
                if(candidate(w))submitpure(w);
                self(self,w,i+1,remain-1);add(w,rs[i]);
            }
        };
        Word w{};rec(rec,w,0,min(d,cap));
    }
}
Component make(int d,B generator){
    Component c;int n=1<<d;c.all.resize(n);
    for(int i=1;i<n;i++)c.all[i]=c.all[i&(i-1)]^rot(generator,__builtin_ctz(i));
    for(auto x:c.all)if(x){
        bool least=true;B y=x;
        for(int k=1;k<M&&least;k++){y=rot(y,1);if(y<x)least=false;}
        if(least)c.reps.push_back(x);
    }
    return c;
}
int main(int argc,char**argv){
    assert(argc>=4);load(argv[1]);W=atoi(argv[2]);U.init(true);inspect=argc>4&&string(argv[4])=="inspect";
    if(getenv("ROW"))row0=atoi(getenv("ROW"));
    if(getenv("GROUP"))groupmax=atoi(getenv("GROUP"));
    if(getenv("DIMCUT"))dimcut=atoi(getenv("DIMCUT"));
    if(string(argv[3])=="direct"){
        buildcovers();Word all;all.fill(ALL);
        #pragma omp parallel
        {
            #pragma omp single
            solve(all,1);
        }
        result();return 0;
    }
    ifstream mf(argv[3]);int nc;mf>>nc;int dimension=0;if(!inspect)buildcovers();
    for(int i=0;i<nc;i++){int d;L a,b;mf>>d>>a>>b;components.push_back(make(d,(B(b)<<64)|a));dimension+=d;}
    assert(mf&&dimension>W); // W selected symbols touch at most W even, occupied first-cell vertices.
    int shard=getenv("SHARDS")?atoi(getenv("SHARDS")):1;int part=getenv("PART")?atoi(getenv("PART")):0;
    double start=now(),work=0,slow=0;uint64_t nt=0,nk=0,nw=0,nr=0;int md=0;
    Word all;all.fill(ALL);
    for(int first=0;first<nc&&!done;first++){
        // Translate the first nonzero irreducible component to its least rotation. Test every other component.
        vector<B> rest{0};for(int j=first+1;j<nc;j++){
            vector<B> tmp;for(B a:rest)for(B b:components[j].all)tmp.push_back(a^b);rest.swap(tmp);
        }
        auto& reps=components[first].reps;long long num=(long long)reps.size()*rest.size();
        #pragma omp parallel
        {
            nmask=nkernel=nword=nrecover=0;maxdim=0;double work0=0,slow0=0;
            #pragma omp for schedule(dynamic,16)
            for(long long ix=part;ix<num;ix+=shard)if(!done){double before=now();B mask=reps[ix/rest.size()]^rest[ix%rest.size()];nmask++;solve(restrict_to(all,ALL^mask,row0),0);double dt=now()-before;work0+=dt;slow0=max(slow0,dt);}
            #pragma omp critical(totals)
            {work+=work0;slow=max(slow,slow0);nt+=nmask;nk+=nkernel;nw+=nword;nr+=nrecover;md=max(md,maxdim);}
        }
    }
    cerr<<"pure W="<<W<<" masks="<<nt<<" nonzero-kernels="<<nk<<" maxdim="<<md<<" recover="<<nr<<" words="<<nw<<" work="<<work<<" slowest="<<slow<<" seconds="<<now()-start<<"\n";
    if(inspect)cout<<"INSPECT\n";else if(shard>1&&!done)cout<<"PART_EXCLUDED\n";else result();return 0;
}
