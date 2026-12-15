#define main scout_ordinary_main
#include "scout.cpp"
#undef main
struct BasisEntry{Packed w;int index;};
struct Record{Packed w;int next;};
void sternTrial(mt19937_64& rng,int mode,int order,int windowSize,int baseLo){
    extern vector<Word> domains;const Word& w=domains[rng()%domains.size()];
    vector<int> qs;for(int f=0;f<7;f++)for(B x=w[f];x;x&=x-1)qs.push_back(M*f+low(x));
    shuffle(qs.begin(),qs.end(),rng);
    if(mode%3==1){int f=3+rng()%4;stable_partition(qs.begin(),qs.end(),[&](int q){return q/M!=f;});}
    using S=array<B,3>;S piv[273]{};Packed rep[273]{};vector<BasisEntry> k;vector<int> parity;
    for(int q:qs){
        S s;for(int i=0;i<3;i++)s[i]=U.col[q][i];Packed w{};w[q/64]=L(1)<<(q%64);
        for(;;){int r=s[2]?2:s[1]?1:s[0]?0:-1;
            if(r<0){int z=wt(w);
                // Size-reduce this new dependency using prior independent words. Its new coordinate stays independent.
                for(int pass=0;pass<2;pass++){bool improved=false;for(auto& a:k){Packed v=plusw(w,a.w);int z0=wt(v);if(z0<z){w=v;z=z0;improved=true;}}if(!improved)break;}
                k.push_back({w,q});if(z<best)emit(w,z);break;}
            int j=r*M+high(s[r]);if(!piv[j][r]){piv[j]=s;rep[j]=w;parity.push_back(q);break;}
            if(wt(w)+2<wt(rep[j])){swap(w,rep[j]);swap(s,piv[j]);}
            for(int i=0;i<=r;i++)s[i]^=piv[j][i];w=plusw(w,rep[j]);
        }
    }
    if(k.size()<5)return;
    shuffle(k.begin(),k.end(),rng);shuffle(parity.begin(),parity.end(),rng);
    int d=k.size();if(d>76)d=76;
    int l=windowSize;if(d<32)l=max(3,l-3);
    vector<unsigned> key(d);
    int used=0;for(int q:parity){
        int count=0;for(int j=0;j<d;j++)count+=k[j].w[q/64]>>(q%64)&1;
        if(count<3||count>d-3)continue;
        for(int j=0;j<d;j++)key[j]|=unsigned((k[j].w[q/64]>>(q%64))&1)<<used;
        if(++used==l)break;
    }
    vector<int> head(1<<used,-1);vector<Record> entries;int mid=d/2;
    auto store=[&](auto&& self,int at,int left,unsigned h,const Packed& w)->void{
        entries.push_back({w,head[h]});head[h]=entries.size()-1;
        if(left)for(int i=at;i<mid;i++)self(self,i+1,left-1,h^key[i],plusw(w,k[i].w));
    };
    auto query=[&](auto&& self,int at,int left,unsigned h,const Packed& w)->void{
        for(int x=head[h];x>=0;x=entries[x].next){
            Packed v=plusw(w,entries[x].w);int z=wt(v);if(z&&z<best)emit(v,z);
        }
        if(left)for(int i=at;i<d;i++)self(self,i+1,left-1,h^key[i],plusw(w,k[i].w));
    };
    Packed z{};entries.reserve(12000);store(store,0,order,0,z);query(query,mid,order,0,z);
}
vector<Word> domains;
int main(int argc,char**argv){
    load(argv[1]);U.init(true);ifstream in(argv[8],ios::binary);int n;in.read((char*)&n,4);domains.resize(n);in.read((char*)domains.data(),n*sizeof(Word));assert(in&&n);int trials=atoi(argv[2]),seed=atoi(argv[3]);best=atoi(argv[4]);int order=argc>5?atoi(argv[5]):3,l=argc>6?atoi(argv[6]):10,base=argc>7?atoi(argv[7]):54;double st=now();
    #pragma omp parallel
    {
        mt19937_64 rng(seed+omp_get_thread_num()*10007);
        #pragma omp for schedule(static)
        for(int i=0;i<trials;i++)sternTrial(rng,i,order,l,base);
    }
    cerr<<"stern trials="<<trials<<" order="<<order<<" l="<<l<<" base="<<base<<" seconds="<<now()-st<<" best="<<best<<"\n";
}
