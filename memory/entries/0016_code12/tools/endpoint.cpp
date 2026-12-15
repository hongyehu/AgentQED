#define main bank_main
#include "pure.cpp"
#undef main
int main(int argc,char**argv){
    load(argv[1]);U.init(true);W=atoi(argv[2]);Word allow{};int q;
    while(cin>>q){assert(q>=0&&q<637);allow[q/M]|=B(1)<<(q%M);}
    solve(allow,1);result();
}
