#define main pure_main
#include "pure.cpp"
#undef main
int main(){
    mt19937_64 rng(12201);sym=true;exch=false;
    int completeBlocks=0;for(int trial=0;trial<220;trial++){
        int d=14+rng()%4;vector<Word> basis;
        // First-three fibre parity is an actual projection constraint of the factor.
        for(int j=0;j<d;j++){Word w{};w[3]=B(1)<<j;
            for(int f=0;f<3;f++)for(int z=0;z<2;z++)w[f]^=B(1)<<(rng()%12);
            for(int z=0;z<7;z++)w[4+rng()%3]^=B(1)<<(rng()%14);basis.push_back(w);}
        if(trial>=110){
            // Dense random blocks exercise independent-systematic puncturing and the parity half-list join.
            for(int j=0;j<d;j++)for(int i=0;i<85;i++)if(rng()%2)basis[j][4]^=B(1)<<i;
        }
        int cap=trial%2?2:4;for(int f=0;f<3;f++)capFibre[f]=cap;
        int best=1000,restricted=1000;Word w{};
        for(int i=1;i<(1<<d);i++){add(w,basis[__builtin_ctz(i)]);int z=weight(w);best=min(best,z);
            if(pc(w[0])<=cap&&pc(w[1])<=cap&&pc(w[2])<=cap)restricted=min(restricted,z);}
        for(int bound:{best-1,best}){done=false;W=bound;bool full=fastinfo(basis);assert(full&&bool(done)==(bound>=best));
            done=false;bool blockComplete=blockinfo(basis);if(blockComplete){completeBlocks++;assert(bool(done)==(bound>=best));}}
        if(restricted<1000)for(int bound:{restricted-1,restricted}){
            done=false;W=bound;bool full=triangleJoin(basis);if(full)assert(bool(done)==(bound>=restricted));
            done=false;full=jointHalf(basis,100000,3000000);if(full)assert(bool(done)==(bound>=restricted));
        }
    }
    assert(completeBlocks);cout<<"220 synthetic subspaces matched exhaustive binary Gray enumeration; block checks "<<completeBlocks<<"\n";
}
