// Every even sparse part splits into an equally sized lower and upper half in each fibre.
bool jointHalf(const vector<Word>& ker,int maxlist,int workLimit){
    int fs[3],nf=0;for(int f=0;f<3;f++)if(capFibre[f]>0&&capFibre[f]<=6)fs[nf++]=f;
    if(nf<2)return false;
    Word pv[273]{},lift[273]{},allowed{};vector<Word> freeK;
    for(auto w:ker){Word s{};for(int j=0;j<nf;j++){s[j]=w[fs[j]];allowed[j]|=s[j];}int k;
        while((k=top(s))>=0&&pv[k][k/M]){add(s,pv[k]);add(w,lift[k]);}
        if(k<0)freeK.push_back(w);else{pv[k]=s;lift[k]=w;}}
    if(freeK.size()>15)return false;double largest=1;
    for(int j=0;j<nf;j++)largest*=combEstimate(pc(allowed[j]),min(pc(allowed[j])/2,capFibre[fs[j]]/2));
    if(largest>maxlist)return false;
    struct Term{L tag,code;};vector<Term> subsets[3][4];Word unit[3][M]{};L labels[3][M]{};
    for(int j=0;j<3;j++){
        subsets[j][0].push_back({0,0});if(j>=nf)continue;
        vector<int> pos;for(B bits=allowed[j];bits;bits&=bits-1){
            int t=low(bits);pos.push_back(t);Word s{};s[j]=B(1)<<t;
            for(int f=nf-1;f>=0;f--){B left=s[f];while(left){int p=high(left),k=M*f+p;
                if(pv[k][f]){add(s,pv[k]);add(unit[j][t],lift[k]);}left=s[f]&((B(1)<<p)-1);}}
            labels[j][t]=fingerprint(s);
        }
        auto rec=[&](auto&& self,int at,int d,L tag,L code)->void{
            if(d)subsets[j][d].push_back({tag,code<<(21*j)});
            if(2*d>=capFibre[fs[j]])return;
            for(int h=at;h<(int)pos.size();h++){int t=pos[h];self(self,h+1,d+1,tag^labels[j][t],code|(L(t+1)<<(7*d)));}
        };rec(rec,0,0,0,0);
    }
    int64_t effort=0;
    auto test=[&](L a,L b){
        Word w{},target{};for(L code:{a,b})for(int j=0;j<nf;j++)
            for(unsigned z=(code>>(21*j))&0x1fffff;z;z>>=7){int t=(z&127)-1;target[j]^=B(1)<<t;add(w,unit[j][t]);}
        for(int j=0;j<nf;j++)if(w[fs[j]]!=target[j])return;
        for(int g=0;g<(1<<(int)freeK.size());g++){if(g)add(w,freeK[__builtin_ctz(g)]);int z=weight(w);observe(w,z);if(z&&z<=W)submitpure(w);}
        nword+=1<<freeK.size();effort+=1<<freeK.size();
    };
    test(0,0);
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
        if(!a&&!b&&!c)continue;auto&A=subsets[0][a];auto&Bv=subsets[1][b];auto&C=subsets[2][c];
        size_t n=A.size()*Bv.size()*C.size();if(!n)continue;
        int size=1;while(size<int(n)*2)size*=2;
        struct Node{L key,code;int next;};vector<int> heads(size,-1);vector<Node> mem;mem.reserve(n);
        int sizes[3]={a,b,c};
        auto before=[&](L u,L v){for(int j=0;j<nf;j++)if(sizes[j] && ((u>>(21*j+7*(sizes[j]-1)))&127)>=((v>>(21*j))&127))return false;return true;};
        for(auto& x:A)for(auto& y:Bv)for(auto& z:C){
            L key=x.tag^y.tag^z.tag,code=x.code|y.code|z.code;int bucket=(key^(key>>27))&(size-1);
            for(int ix=heads[bucket];ix>=0;ix=mem[ix].next)if(mem[ix].key==key){L other=mem[ix].code;
                if(before(other,code)||before(code,other))test(other,code);
                if(done)return true;if(++effort>workLimit)return false;
            }
            mem.push_back({key,code,heads[bucket]});heads[bucket]=mem.size()-1;
        }
    }
    return true;
}
