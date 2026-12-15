#define main solver_main
#include "pure.cpp"
#undef main
int main(int argc,char**argv){load(argv[1]);U.init(true);W=atoi(argv[2]);row0=atoi(argv[4]);buildcovers();
    for(int f=0;f<3;f++)capFibre[f]=argc>5+f?atoi(argv[5+f]):-1;
    ifstream in(argv[3],ios::binary);int n;in.read((char*)&n,4);vector<Word> a(n);in.read((char*)a.data(),n*sizeof(Word));assert(in);
    double st=now();int doneCount=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:doneCount)
    for(int i=0;i<n;i++)if(!done){solve(a[i],1);doneCount++;}
    cerr<<"remaining_domains="<<doneCount<<"/"<<n<<" W="<<W<<" seconds="<<now()-st<<"\n";result();
}
