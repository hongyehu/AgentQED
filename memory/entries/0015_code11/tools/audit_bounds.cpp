// Run against the final mixed.cpp. Check its lower bounds on independently synthesized nonempty slices.
#define main distance_entry
#include "mixed.cpp"
#undef main
#include <random>
int main(int argc,char**argv){
 input(argv);ty[0].F=9;ty[0].E=5;ty[1].F=5;ty[1].E=9;
 for(int r=0;r<5;r++)for(int i=0;i<9;i++){ty[0].off[r][i]=(45-A[r][i])%45;ty[1].off[i][r]=A[r][i];}
 long long checked=0;std::mt19937 rng(81591);
 for(auto& d:ty){d.prep();zeroes(d);
 for(int sample=0;sample<50000;sample++){
 B word{};int f=rng()%d.F,t=rng()%45;word[f]^=U(1)<<t;
 int steps=rng()%10;
 for(int j=0;j<steps;j++){
 int e=rng()%d.E,mark=(t+d.off[e][f])%45;f=rng()%d.F;
 t=(sample%3)?d.inverse[e][mark][f]:rng()%45;word[f]^=U(1)<<t;}
 int w=countw(word);if(!w)continue;B s=d.sign(word);int mask=0,lb=w%2?1:2;
 vector<int> order(d.E);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
 for(int e:order){mask|=1<<e;lb=d.lower(s,mask,w%2,e,lb);assert(lb<=w);checked++;}
 }}
 cout<<"verified "<<checked<<" partial-target lower bounds\n";
}
