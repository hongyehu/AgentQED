// Exhaust the pure U factor by intersecting exact cyclic erasure covers.
#include "common.hpp"
#include <cmath>
#include <set>
#include <random>
#include <string>
#include <stdexcept>
#include <mutex>

struct Counts {
    uint64_t tests=0, kernels=0, words=0;
    void join(const Counts& o){tests+=o.tests;kernels+=o.kernels;words+=o.words;}
};
thread_local Counts countLocal;

Word intersection(const Word& a,const Word& b){
    Word c; for(int i=0;i<7;i++) c[i]=a[i]&b[i]; return c;
}
Word restrictRow(int row,B keep){
    Word s;s.fill(ALL);
    for(int f=0;f<7;f++)for(int a:A[row][f])s[f]&=rot(keep,a);
    return s;
}
void peel(Word& s){
    bool changed;
    do {
        changed=false;
        for(int r=0;r<3;r++){
            B seen=0,multiple=0;
            for(int i=0;i<7;i++)for(int a:A[r][i]){
                B v=rot(s[i],M-a);multiple|=seen&v;seen|=v;
            }
            // Exactly one surviving incidence at a check forces that symbol to zero.
            B one=seen&~multiple;
            if(one){changed=true;for(int i=0;i<7;i++)for(int a:A[r][i])s[i]&=~rot(one,a);}
        }
    }while(changed);
}
using Syn=array<B,3>;
vector<Word> kernel(const Word& s){
    Syn piv[3*M]{};Word tag[3*M];vector<Word> ker;
    for(int f=0;f<7;f++)for(B p=s[f];p;p&=p-1){
        int t=low(p);const auto& h=U.col[M*f+t];Syn v{h[0],h[1],h[2]};Word w{};w[f]=B(1)<<t;
        for(;;){
            int r=v[2]?2:v[1]?1:v[0]?0:-1;
            if(r<0){ker.push_back(w);break;}
            int j=M*r+high(v[r]);if(!piv[j][r]){piv[j]=v;tag[j]=w;break;}
            for(int i=0;i<=r;i++)v[i]^=piv[j][i];add(w,tag[j]);
        }
    }
    return ker;
}
void submitPure(const Word& w){
    // The factor is cyclic even for controls. Restore all shifts when the stabilizer subset breaks symmetry.
    for(int j=0;j<7&&!done;j++)for(int k=0;k<(sym?1:M)&&!done;k++){
        vector<int> q;
        for(int f=0;f<7;f++)for(B v=rot(w[f],k);v;v&=v-1)q.push_back(globalq(j,M*f+low(v)));
        submit(q);
    }
}
void test(const Word& w){
    ++countLocal.words;
    if(weight(w)<=W&&top(w)>=0)submitPure(w);
}
void gray(const vector<Word>& ker){
    const int d=ker.size();assert(d<=24);
    Word w{};for(unsigned j=1;j<(1u<<d)&&!done;j++){add(w,ker[__builtin_ctz(j)]);test(w);}
}
// Disjoint information sets give an exhaustive low-weight list if the binomial budget permits it.
bool smallList(const vector<Word>& ker,uint64_t budget){
    const int d=ker.size();
    if(d<=9){gray(ker);return true;}
    if(d>60)return false;
    L coord[7*M]{};
    for(int j=0;j<d;j++)for(int f=0;f<7;f++)for(B v=ker[j][f];v;v&=v-1)coord[M*f+low(v)]|=L(1)<<j;
    vector<L> unused;for(int i=0;i<7*M;i++){L v=coord[i*269%(7*M)];if(v)unused.push_back(v);}
    using Inv=array<L,60>;vector<Inv> inverses;
    while(int(unused.size())>=d){
        L piv[60]{},tags[60]{};vector<L> rest;int k=0;
        for(L c:unused){
            if(k==d){rest.push_back(c);continue;}
            L a=c,b=L(1)<<k;
            while(a){int p=__builtin_ctzll(a);
                if(!piv[p]){piv[p]=a;tags[p]=b;k++;break;}
                a^=piv[p];b^=tags[p];
            }
            if(!a)rest.push_back(c);
        }
        if(k<d)break;
        Inv inv{};for(int i=0;i<d;i++){
            L a=L(1)<<i,b=0;while(a){int p=__builtin_ctzll(a);a^=piv[p];b^=tags[p];}
            for(;b;b&=b-1)inv[__builtin_ctzll(b)]|=L(1)<<i;
        }
        inverses.push_back(inv);unused.swap(rest);
    }
    const int sets=inverses.size();assert(sets>0);
    // One of these disjoint full-rank projections has weight at most floor(W/sets).
    const int cap=min(d,W/sets);uint64_t cost=0,c=1;
    for(int k=1;k<=cap;k++){c=c*(d-k+1)/k;cost+=c;if(cost>budget/sets)return false;}
    for(const auto& inv:inverses){
        vector<Word> rows(d);
        for(int i=0;i<d;i++)for(L a=inv[i];a;a&=a-1)add(rows[i],ker[__builtin_ctzll(a)]);
        auto visit=[&](auto&& self,int next,int left,Word& w)->void{
            if(!left||done)return;
            for(int j=next;j<d;j++){add(w,rows[j]);test(w);self(self,j+1,left-1,w);add(w,rows[j]);}
        };
        Word zero{};visit(visit,0,cap,zero);
    }
    return true;
}
#define nword countLocal.words
void observe(const Word&,int){}
#define submitpure submitPure
#include "blockinfo.hpp"
#undef nword
#undef submitpure
// Return the exact coordinate support of a deferred kernel. Empty means the domain was exhausted.
Word process(Word s,uint64_t budget){
    ++countLocal.tests;peel(s);if(top(s)<0)return {};
    auto ker=kernel(s);if(ker.empty())return {};++countLocal.kernels;
    if(smallList(ker,budget))return {};
    if(ker.size()<=57&&blockinfo(ker))return {};
    Word live{};for(const auto& w:ker)for(int f=0;f<7;f++)live[f]|=w[f];return live;
}
B divide(B a,B b){
    B q=0;while(a&&high(a)>=high(b)){int j=high(a)-high(b);q^=B(1)<<j;a^=b<<j;}
    if(a)throw runtime_error("selector factor does not divide x^M+1");return q;
}
vector<B> selectors(int W){
    // Distinct coprime factors generate independent cyclic summands. Check rank and closure explicitly.
    vector<unsigned> poly;
    if(W<=0)poly={3};else if(W<=3)poly={19};else if(W<=7)poly={19,25};
    else if(W<=11)poly={19,25,31};else if(W<=14)poly={19,25,31,7,3};
    else throw runtime_error("small selector cutoff");
    vector<vector<B>> reps,all;B basis[M]{};int D=0;
    for(unsigned p:poly){
        int d=high(p);B g=divide((B(1)<<M)|1,p);vector<B> words(1<<d);
        for(int j=0;j<d;j++){
            B v=rot(g,j);while(v&&basis[high(v)])v^=basis[high(v)];assert(v);basis[high(v)]=v;D++;
        }
        for(int j=1;j<(1<<d);j++)words[j]=words[j&(j-1)]^rot(g,__builtin_ctz(j));
        vector<B> rep;for(B v:words)if(v){B a=rot(v,1);while(a>v)a=rot(a,1);if(a==v)rep.push_back(v);}
        // Multiplying g by its defining monic factor gives zero, so its rotations stay in this summand.
        B rel=0;for(unsigned h=p;h;h&=h-1)rel^=rot(g,__builtin_ctz(h));assert(!rel);
        reps.push_back(move(rep));all.push_back(move(words));
    }
    assert(D>W);vector<B> masks;
    // Rotate the first nonzero summand to its least translate, then include every suffix word.
    for(int i=0;i<int(reps.size());i++){
        vector<B> rest{0};for(int j=i+1;j<int(all.size());j++){
            vector<B> next;for(B a:rest)for(B b:all[j])next.push_back(a^b);rest.swap(next);
        }
        for(B a:reps[i])for(B b:rest)masks.push_back(a^b);
    }
    return masks;
}
vector<Word> bank(int row,const vector<B>& masks,uint64_t budget){
    Counts sums;vector<Word> hard;double start=now();
    #pragma omp parallel
    {
        countLocal={};vector<Word> local;
        #pragma omp for schedule(dynamic,32)
        for(size_t i=0;i<masks.size();i++)if(!done){
            Word w=process(restrictRow(row,ALL^masks[i]),budget);if(top(w)>=0)local.push_back(w);
        }
        #pragma omp critical(collect)
        {sums.join(countLocal);hard.insert(hard.end(),local.begin(),local.end());}
    }
    sort(hard.begin(),hard.end());hard.erase(unique(hard.begin(),hard.end()),hard.end());
    cerr<<"row="<<row<<" masks="<<sums.tests<<" kernels="<<sums.kernels<<" words="<<sums.words<<" pending="<<hard.size()<<" seconds="<<now()-start<<"\n";
    return hard;
}
// Bisect an unresolved physical domain using one live coordinate, eliminating its coefficient when assigned.
void finish(vector<Word> ker,Word offset){
    if(done)return;
    if(ker.size()<=16){
        test(offset);for(unsigned k=1;k<(1u<<ker.size())&&!done;k++){add(offset,ker[__builtin_ctz(k)]);test(offset);}return;
    }
    Word vars{};for(const auto& w:ker)for(int f=0;f<7;f++)vars[f]|=w[f];
    int fixed=0;for(int f=0;f<7;f++)fixed+=pc(offset[f]&~vars[f]);if(fixed>W)return;
    Word v=ker.back();ker.pop_back();finish(ker,offset);add(offset,v);finish(move(ker),offset);
}
#include "adaptive.hpp"
#include "selector.hpp"
int main(int argc,char**argv){
    assert(argc==3);load(argv[1]);W=stoi(argv[2]);U.init(true);
    if(W>=25){
        for(int f=0;f<7&&!done;f++){
            Word one{};one[f]=ALL;
            for(const auto& w:kernel(one))if(weight(w)<=W)submitPure(w);
        }
        if(done){result();return 0;}
        // This presentation normally has an endpoint proposal. Exhaust the full domain if necessary.
        Word all;all.fill(ALL);exactResidual(all);result();return 0;
    }
    auto masks=W>=15?reedSolomon(W):selectors(W);
    auto hard=bank(0,masks,4000);uint64_t nodes=0,words=0;int passed=0;double start=now();
    #pragma omp parallel reduction(+:nodes,words,passed)
    {
        adaptiveCalls=0;countLocal={};
        #pragma omp for schedule(dynamic,1)
        for(size_t j=0;j<hard.size();j++)if(!done){exactResidual(hard[j]);passed++;}
        nodes+=adaptiveCalls;words+=countLocal.words;
    }
    cerr<<"adaptive domains="<<passed<<" nodes="<<nodes<<" words="<<words<<" seconds="<<now()-start<<"\n";
    result();return 0;
}
