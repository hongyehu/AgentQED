#define main main_orig
#include "pure.cpp"
#undef main
int main(){mt19937_64 rng(34189);sym=true;setenv("AUDIT_STRIP","1",1);int checked=0;
 for(int t=0;t<80;t++){
    int n=15+rng()%3;vector<Word> b;capFibre[0]=2;capFibre[1]=capFibre[2]=-1;
    for(int j=0;j<n;j++){Word w{};w[6]=B(1)<<j;if(j<5){w[0]=B(1)<<(2*j);w[0]|=B(1)<<(2*j+1);}
        for(int i=0;i<50;i++)if(rng()%3==0)w[3+i%3]^=B(1)<<(i/3);
        b.push_back(w);}
    int best=1000;Word w{};for(int i=1;i<(1<<n);i++){add(w,b[__builtin_ctz(i)]);if(pc(w[0])<=2)best=min(best,weight(w));}
    for(int cutoff:{best-1,best}){done=false;W=cutoff;bool complete=stripInfo(b,4000000);if(complete){checked++;assert(bool(done)==(cutoff==best));}}
 }assert(checked>20);cout<<"strip checks="<<checked<<"\n";}
