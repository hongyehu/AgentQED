#define main solver_main
#include "pure.cpp"
#undef main
struct Bad{L code;Word support;};
int main(int argc,char**argv){load(argv[1]);U.init(true);W=atoi(argv[2]);ifstream in(argv[3],ios::binary);
    int h[7];in.read((char*)h,sizeof(h));row0=h[0];assert(h[1]>=W);h[1]=W;
    int rankCap=atoi(argv[5]),fuel=atoi(argv[6]);double seconds=atof(argv[7]);int stride=argc>8?atoi(argv[8]):1;
    int base=argc>9?atoi(argv[9]):31;for(int i=0;i<row0;i++)capFibre[i]=max(0,2*(W-base));
    if(h[5]>=0)for(int f=0;f<3;f++)capFibre[f]=h[5];
    vector<Bad> bad(h[6]),left;in.read((char*)bad.data(),bad.size()*sizeof(Bad));assert(in);buildcovers();pairLimit=rankCap;
    int examined=0;double st=now();
    #pragma omp parallel for schedule(dynamic,1) reduction(+:examined)
    for(int i=0;i<h[6];i+=stride)if(!done){
        examined++;softActive=true;softAborted=false;remainingVisits=fuel;softEnd=now()+seconds;pairPass=true;deferred=false;
        solve(bad[i].support,1);pairPass=false;softActive=false;
        if(deferred||softAborted){
            #pragma omp critical(refine_list)
            left.push_back(bad[i]);
        }
    }
    cerr<<"refine W="<<W<<" checked="<<examined<<" hard="<<left.size()<<" cap="<<rankCap<<" fuel="<<fuel<<" seconds="<<now()-st<<"\n";
    if(done){result();return 0;}if(stride!=1){cout<<"SAMPLE\n";return 0;}
    ofstream out(argv[4],ios::binary);h[6]=left.size();out.write((char*)h,sizeof(h));out.write((char*)left.data(),left.size()*sizeof(Bad));assert(out);
    cout<<"REFINED\n";
}
