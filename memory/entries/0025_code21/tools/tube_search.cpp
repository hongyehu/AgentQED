// Randomized shortening in three-dimensional tubes. Only positive witnesses are used.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int N=1068,M=356,SW=6,QW=17;
struct Word { array<U,QW> x{}; U tag=0; };
int wt(const Word&w){int r=0;for(auto v:w.x)r+=__builtin_popcountll(v);return r;}
int dist(const Word&a,const Word&b){int r=0;for(int i=0;i<QW;i++)r+=__builtin_popcountll(a.x[i]^b.x[i]);return r;}
void combine(Word&a,const Word&b){for(int i=0;i<QW;i++)a.x[i]^=b.x[i];a.tag^=b.tag;}
bool has(const Word&a,int q){return a.x[q/64]>>(q%64)&1;}
struct Entry {array<U,SW> s{}; Word w;};
array<array<int,4>,N> inc;
array<array<int,12>,M> checks,stabs;
array<array<U,SW>,N> H;
array<U,N> tag{};
vector<array<unsigned short,N>> shapes;
atomic<int> shortest{999};
Word initial;
string output;
void record(const Word&w,int size,int tid,long long rep){
 if(!w.tag || size>=shortest.load(memory_order_relaxed))return;
 #pragma omp critical(save)
 if(size<shortest){
   string tmp=output+".tmp";ofstream f(tmp);f<<"[";bool comma=false;
   for(int q=0;q<N;q++)if(has(w,q)){if(comma)f<<",";f<<q;comma=true;}
   f<<"]\n";f.close();rename(tmp.c_str(),output.c_str());shortest=size;
   cerr<<"thread "<<tid<<" trial "<<rep<<" weight "<<size<<"\n";
 }
}
struct Search {
 mt19937_64 rng;
 uniform_real_distribution<double> real{0,1};
 vector<Word> pool; vector<int> weights;
 array<float,N> score;
 array<int,N> order;
 array<Entry,M> basis;
 array<bool,M> used;
 int tid;
 Search(int t,U seed):rng(seed),tid(t){iota(order.begin(),order.end(),0);if(initial.tag)remember(initial,wt(initial));}
 double draw(){return real(rng);}
 int pick(int bound){return rng()%bound;}
 void remember(const Word&w,int size){
   if(!w.tag || size>80)return;
   for(int i=0;i<(int)pool.size();i++)if(pool[i].tag==w.tag){
     if(size<weights[i]){weights[i]=size;pool[i]=w;}return;
   }
   int limit=72;
   if((int)pool.size()<limit){pool.push_back(w);weights.push_back(size);}
   else{int j=pick(limit);for(int z=0;z<4;z++){int h=pick(limit);if(weights[h]>weights[j])j=h;}
        if(size<=weights[j]||pick(35)==0){weights[j]=size;pool[j]=w;}}
 }
 void preference(){
    auto& shape=shapes[pick(shapes.size())];
    int shift=pick(89); array<float,12> fb;double bias=draw()*.38;
    for(float&v:fb)v=(draw()-.5)*bias;
    double noise=.014+draw()*draw()*.60;
    for(int q=0;q<N;q++){
       int f=q/89,t=q%89;score[q]=shape[89*f+(t+shift)%89]/6000.f+noise*(draw()-.5)+fb[f];
    }
    if(pool.empty()||pick(100)<40)return;
    int j=pick(pool.size());if(pick(2))for(int i=0;i<3;i++){int h=pick(pool.size());if(weights[h]<weights[j])j=h;}
    Word p=pool[j];
    array<float,M> activity{}; array<float,N> induce{};float keep=draw()*.55+.35;
    for(int q=0;q<N;q++)if(has(p,q))for(int c:inc[q])if(draw()<keep)activity[c]=1;
    // The four checks through a candidate identify the neighbourhood of the sampled word.
    for(int q=0;q<N;q++)for(int c:inc[q])induce[q]+=activity[c];
    array<float,M> spread{};
    for(int q=0;q<N;q++)if(induce[q]>=2)for(int c:inc[q])spread[c]+=induce[q]-.8f;
    float local=.12+draw()*.65, expand=draw()*.07;
    float retain=draw()*1.50-.42;double geom=draw();
    for(int q=0;q<N;q++){
       float nearby=0;for(int c:inc[q])nearby+=spread[c];
       score[q]=geom*score[q]-local*induce[q]-expand*nearby+(draw()-.5)*(.3+noise)-retain*has(p,q);
    }
 }
 void trial(long long rep){
   preference();
   sort(order.begin(),order.end(),[&](int a,int b){return score[a]<score[b];});
   used.fill(false);vector<Word> words;vector<int> sizes;
   int logical=0,limit=3+pick(13);
   for(int pos=0;pos<N;pos++){
     int q=order[pos];Entry e;e.s=H[q];e.w.x[q/64]=U(1)<<(q%64);e.w.tag=tag[q];
     int h=0;
     for(;h<SW;h++){
        while(e.s[h]){
           int p=64*h+__builtin_ctzll(e.s[h]);if(!used[p]){used[p]=1;basis[p]=e;goto next;}
           auto &b=basis[p];for(int k=h;k<SW;k++)e.s[k]^=b.s[k];combine(e.w,b.w);
        }
     }
     {
       int size=wt(e.w);int k=words.size();
       // Greedy reduction allows stabilizer and logical dependencies in the shortened kernel.
       for(int pass=0;pass<3;pass++){
         bool changed=false;
         for(int i=0;i<k;i++)if(sizes[i]<2*size){
           int d=dist(e.w,words[i]);if(d<size){combine(e.w,words[i]);size=d;changed=true;}
         }
         if(!changed)break;
       }
       if(e.w.tag){logical++;record(e.w,size,tid,rep);remember(e.w,size);}
       if(size && k<160){words.push_back(e.w);sizes.push_back(size);}
       if(logical>=limit || k>=158)break;
     }
     next:;
   }
   // A bounded sieve also changes earlier basis vectors using later short kernel vectors.
   int k=words.size();
   if(k && pick(3)==0)for(int repeat=0;repeat<2;repeat++)for(int i=0;i<k;i++)if(sizes[i]>0){
       for(int j=0;j<k;j++)if(i!=j&&sizes[j]&&sizes[j]<2*sizes[i]){
         int d=dist(words[i],words[j]);if(d<sizes[i]){combine(words[i],words[j]);sizes[i]=d;}
       }
       if(words[i].tag){record(words[i],sizes[i],tid,rep);remember(words[i],sizes[i]);}
   }
 }
};
int main(int argc,char**argv){
 if(argc!=7){cerr<<"input.dat shapes.bin initial.txt seconds seed output.json\n";return 2;}
 ifstream in(argv[1]);int n,m,ms,z,cy;in>>n>>m>>ms>>z>>cy;if(n!=N||m!=M||ms!=M)return 2;
 vector<int> deg(n);
 for(int i=0;i<M;i++)for(int &q:checks[i]){in>>q;inc[q][deg[q]++]=i;H[q][i/64]|=U(1)<<(i%64);}
 array<array<U,QW>,N> echelon{};array<bool,N> pivot{};
 for(auto &row:stabs){
   array<U,QW>a{};for(int&q:row){in>>q;a[q/64]|=U(1)<<(q%64);}
   for(int i=0;i<N;i++)if(a[i/64]>>(i%64)&1){
      if(!pivot[i]){pivot[i]=1;echelon[i]=a;break;}
      for(int h=i/64;h<QW;h++)a[h]^=echelon[i][h];
   }
 }
 mt19937_64 labels(727338);
 for(int q=N-1;q>=0;q--)if(!pivot[q])tag[q]=labels();else
    for(int j=q+1;j<N;j++)if(echelon[q][j/64]>>(j%64)&1)tag[q]^=tag[j];
 ifstream raw(argv[2],ios::binary);array<unsigned short,N> v;while(raw.read((char*)v.data(),sizeof(v)))shapes.push_back(v);
 if(shapes.empty())return 3;
 ifstream start(argv[3]);int q;while(start>>q){initial.x[q/64]|=U(1)<<(q%64);initial.tag^=tag[q];}
 output=argv[6];if(initial.tag)record(initial,wt(initial),-1,-1);
 double end=omp_get_wtime()+atof(argv[4]);U seed=strtoull(argv[5],nullptr,10);long long total=0;
 #pragma omp parallel reduction(+:total)
 {
    int t=omp_get_thread_num();auto s=make_unique<Search>(t,seed+984765123ULL*t);
    long long rep=0;do{s->trial(rep++);}while(omp_get_wtime()<end);total+=rep;
 }
 cerr<<"trials "<<total<<" best "<<shortest<<"\n";
}
