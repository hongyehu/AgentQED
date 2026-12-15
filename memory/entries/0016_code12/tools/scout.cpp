#include "common.hpp"
#include <random>
#include <immintrin.h>
using Packed=array<L,10>;
Packed plusw(Packed a,const Packed& b){for(int i=0;i<10;i++)a[i]^=b[i];return a;}
int wt(const Packed& a){int w=0;for(auto x:a)w+=__builtin_popcountll(x);return w;}
atomic<int> best{71};Packed bestword{};
void emit(const Packed& a,int w){
    if(w>=best)return;
    #pragma omp critical(scout_best)
    if(w<best){bestword=a;best=w;cerr<<"candidate weight "<<w<<"\n";ofstream o("scout.support.tmp");o<<"[";
        bool first=true;for(int q=0;q<637;q++)if(a[q/64]>>(q%64)&1){o<<(first?"":",")<<globalq(0,q);first=false;}o<<"]\n";o.close();rename("scout.support.tmp","scout.support");}
}
void trial(mt19937_64& rng,int mode){
    int perm[91];iota(perm,perm+91,0);Word a;a.fill(ALL);
    int row=rng()%3;
    for(int p=0;p<(mode==1?2:mode==2?3:1);p++){
        shuffle(perm,perm+91,rng);int keep=mode==1?70+rng()%6:mode==2?76+rng()%5:53+rng()%8;
        B mask=0;for(int k=0;k<keep;k++)mask|=B(1)<<perm[k];
        for(int f=0;f<7;f++)for(int s:A[(row+p)%3][f])a[f]&=rot(mask,s);
    }
    vector<int> qs;for(int f=0;f<7;f++)for(B b=a[f];b;b&=b-1)qs.push_back(M*f+low(b));shuffle(qs.begin(),qs.end(),rng);
    using S=array<B,3>;S piv[273]{};Packed reps[273]{},basis[24]{};
    int dim=0;
    for(int q:qs){
        S s;for(int r=0;r<3;r++)s[r]=U.col[q][r];
        Packed w{};w[q/64]|=L(1)<<(q%64);
        for(;;){int r=s[2]?2:s[1]?1:s[0]?0:-1;
            if(r<0)break;
            int h=M*r+high(s[r]);if(!piv[h][r]){piv[h]=s;reps[h]=w;break;}
            for(int i=0;i<=r;i++)s[i]^=piv[h][i];w=plusw(w,reps[h]);
        }
        if(s[0]||s[1]||s[2])continue;
        int k=min(dim,12);Packed x=w;
        for(int i=0;i<(1<<k);i++){if(i)x=plusw(x,basis[__builtin_ctz(i)]);int z=wt(x);if(z<best)emit(x,z);}
        if(dim<12)basis[dim++]=w;
        else {int j=rng()%12;if(wt(w)<wt(basis[j])||rng()%3==0)basis[j]=w;}
    }
}
int main(int argc,char**argv){
    load(argv[1]);U.init(true);int num=atoi(argv[2]);int seed=argc>3?atoi(argv[3]):123;best=argc>4?atoi(argv[4]):71;
    double t=now();
    #pragma omp parallel
    {
        mt19937_64 rng(seed+omp_get_thread_num()*10007);
        #pragma omp for schedule(static)
        for(int i=0;i<num;i++)trial(rng,i%6);
    }
    cerr<<"trials "<<num<<" seconds "<<now()-t<<" best "<<best<<"\n";
}
