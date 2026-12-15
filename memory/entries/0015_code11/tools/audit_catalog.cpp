// Check every orbit of one-, two- and three-symbol completions against every two-cell dictionary.
#define main distance_entry
#include "mixed.cpp"
#undef main
void audit_type(Type& d){
 d.prep();
 long long checked=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:checked)
 for(int x=0;x<d.F*45;x+=45){
 auto test=[&](int y,int z,int n){
 int qs[3]={x,y,z};int shift=(x*7+y*3+z*13+n)%45;B b{};
 for(int i=0;i<n;i++){qs[i]=45*(qs[i]/45)+(qs[i]%45+shift)%45;b[qs[i]/45]^=U(1)<<(qs[i]%45);}
 B sign=d.sign(b),ban{};
 for(int e=0;e<d.E;e++)for(int h=e+1;h<d.E;h++){bool seen=false;
 d.catalog.each(d,sign,(1<<e)|(1<<h),n,ban,[&](const int* w,int k){
 if(k!=n)return false;for(int j=0;j<k;j++)if(!(b[w[j]/45]>>(w[j]%45)&1))return false;return seen=true;});
 assert(seen);checked++;}
 };
 test(0,0,1);
 for(int y=x+1;y<d.F*45;y++){test(y,0,2);for(int z=y+1;z<d.F*45;z++)test(y,z,3);}
 }
 cerr<<"dictionary completions checked "<<checked<<"\n";
}
int main(int argc,char**argv){input(argv);ty[0].F=9;ty[0].E=5;ty[1].F=5;ty[1].E=9;
 for(int r=0;r<5;r++)for(int j=0;j<9;j++){ty[0].off[r][j]=(45-A[r][j])%45;ty[1].off[j][r]=A[r][j];}
 for(auto& d:ty)audit_type(d);
 setenv("QD_AUDIT_TRIPLES","1",1);odd_pairs::labelsInit();
 for(int r=0;r<5;r++)for(int s=0;s<5;s++)if(r!=s){
 auto t=odd_pairs::table(r,s);
 for(int q=0;q<405;q++){auto a=odd_pairs::labels.at(ty[0].edge[q/45][q%45][r]),b=odd_pairs::labels.at(ty[0].edge[q/45][q%45][s]);
 assert(t.one[a.id*odd_pairs::rep.size()+b.id]>>((b.origin-a.origin+45)%45)&1);}
 }
 cout<<"all small-list and relative-shift audits passed\n";}
