// Binary image of a Reed-Solomon evaluation space over GF(16).
int mul16(int a,int b){
    int c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&16)a^=19;}return c;
}
vector<B> reedSolomon(int cutoff){
    const int full=(cutoff<=19?5:6),extra=cutoff==24;
    assert(4*full+extra>cutoff);
    int power[16]={1};for(int i=1;i<=15;i++)power[i]=mul16(power[i-1],2);
    assert(power[15]==1&&set<int>(power,power+15).size()==15);
    vector<array<B,16>> eval(full+extra);
    for(int j=0;j<full+extra;j++)for(int c=1;c<(j==full?2:16);c++){
        int e=(j==full?0:j+1);
        for(int i=0;i<15;i++){
            int a=mul16(c,power[i*e%15]);unsigned bits=a|(__builtin_parity(a)<<4);
            for(int b=0;b<5;b++)if(bits>>b&1)eval[j][c]|=B(1)<<(5*i+b);
        }
    }
    // Distinct powers of degree <15 are independent at the 15 nonzero field elements.
    // The [5,4,2] inner map duplicates parity, so every nonzero evaluation erases at least two times.
    B piv[M]{};int dimension=0;
    for(int j=0;j<full+extra;j++)for(int b=0;b<(j==full?1:4);b++){
        B v=eval[j][1<<b];while(v&&piv[high(v)])v^=piv[high(v)];
        assert(v);piv[high(v)]=v;dimension++;
    }
    assert(dimension>cutoff);
    vector<B> masks;
    auto gen=[&](auto&& self,int j,B word,bool first)->void{
        if(j==full+extra){if(word)masks.push_back(word);return;}
        self(self,j+1,word,first);
        int e=(j==full?0:j+1);
        for(int c=1;c<(j==full?2:16);c++){
            if(first){
                // Translation by 5 scales coefficient j by alpha^(-e). Fix one orbit representative.
                int a=mul16(c,power[e]);while(a>c)a=mul16(a,power[e]);if(a<c)continue;
            }
            self(self,j+1,word^eval[j][c],false);
        }
    };
    gen(gen,0,0,true);return masks;
}
