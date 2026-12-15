#define main solver_main
#include "pure.cpp"
#undef main
struct Raw{L key;Word support;};
int main(int argc,char**argv){load(argv[1]);U.init(true);W=atoi(argv[2]);ifstream fi(argv[3],ios::binary);int n;fi.read((char*)&n,4);vector<Word> dom(n);fi.read((char*)dom.data(),n*sizeof(Word));assert(fi);
    ifstream f(argv[4],ios::binary);int head[7];f.read((char*)head,sizeof(head));vector<Raw> rec(head[6]);f.read((char*)rec.data(),rec.size()*sizeof(Raw));assert(f&&head[1]>=W&&head[3]==1);row0=head[0];
    for(int j=0;j<3;j++)capFibre[j]=atoi(argv[6+j]);pairLimit=argc>9?atoi(argv[9]):36;buildcovers();
    vector<Word> rotated;rotated.reserve(rec.size()*M);
    for(auto& x:rec)for(int t=0;t<M;t++){Word a;for(int j=0;j<7;j++)a[j]=rot(x.support[j],t);if(t&&a==x.support)break;rotated.push_back(a);}
    vector<Word> pending;double st=now();
    #pragma omp parallel for collapse(2) schedule(dynamic,4096)
    for(int i=0;i<n;i++)for(size_t q=0;q<rotated.size();q++)if(!done){Word a;for(int j=0;j<7;j++)a[j]=dom[i][j]&rotated[q][j];deferred=false;pairPass=true;solve(a,1);pairPass=false;
        if(deferred){
            #pragma omp critical(app)
            pending.push_back(deferredSupport);
        }}
    sort(pending.begin(),pending.end());pending.erase(unique(pending.begin(),pending.end()),pending.end());
    cerr<<"root_domains="<<n<<" other_masks="<<rotated.size()<<" pending="<<pending.size()<<" seconds="<<now()-st<<"\n";
    if(done){result();return 0;}ofstream out(argv[5],ios::binary);int siz=pending.size();out.write((char*)&siz,4);out.write((char*)pending.data(),siz*sizeof(Word));assert(out);cout<<(siz?"PENDING":"CROSS_COMPLETE")<<"\n";
}
