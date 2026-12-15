// Join sparse fibre words by their syndromes modulo the unrestricted part of the shortened code.
struct JoinOpt{L full,tag[3];unsigned packed;};
struct JoinSingle{Word residual{},lift{};L full=0,individual=0,tag[3]{};};
struct JoinBasis{
    Word p[3*M]{};
    void addrow(Word a){
        int k;while((k=top(a))>=0){if(!p[k][k/M]){p[k]=a;break;}add(a,p[k]);}
    }
    Word residue(Word a)const{
        for(int f=2;f>=0;f--){B left=a[f];while(left){int t=high(left),k=M*f+t;
            if(p[k][f])add(a,p[k]);left=a[f]&((B(1)<<t)-1);}}
        return a;
    }
};
L fingerprint(const Word& a){
    static const array<L,273> random=[](){array<L,273> x{};mt19937_64 gen(9037);for(L& y:x)y=gen();return x;}();
    L h=0;for(int f=0;f<3;f++)for(B b=a[f];b;b&=b-1)h^=random[f*M+low(b)];return h;
}
bool triangleJoin(const vector<Word>& ker){
    int nf=0,fib[3];for(int f=0;f<3;f++)if(capFibre[f]>0&&capFibre[f]<=4)fib[nf++]=f;
    if(nf<2||ker.size()<14)return false;
    Word pivot[273]{},lift[273]{},available{};vector<Word> freeK;
    for(auto w:ker){
        Word v{};for(int j=0;j<nf;j++){v[j]=w[fib[j]];available[j]|=v[j];}
        int k;while((k=top(v))>=0&&pivot[k][k/M]){add(v,pivot[k]);add(w,lift[k]);}
        if(k<0)freeK.push_back(w);else{pivot[k]=v;lift[k]=w;}
    }
    if(freeK.size()>15)return false;
    JoinSingle data[3][M];JoinBasis quotient[3],alone[3];
    for(int j=0;j<nf;j++)for(B bits=available[j];bits;bits&=bits-1){
        int t=low(bits);auto& a=data[j][t];a.residual[j]=B(1)<<t;
        for(int f=nf-1;f>=0;f--){B left=a.residual[f];while(left){int p=high(left),h=M*f+p;
            if(pivot[h][f]){add(a.residual,pivot[h]);add(a.lift,lift[h]);}
            left=a.residual[f]&((B(1)<<p)-1);}}
        a.full=fingerprint(a.residual);quotient[j].addrow(a.residual);
        for(int k=0;k<nf;k++)if(k!=j)alone[k].addrow(a.residual);
    }
    vector<JoinOpt> opts[3];
    for(int j=0;j<nf;j++){
        vector<int> pos;for(B bits=available[j];bits;bits&=bits-1){int t=low(bits);pos.push_back(t);auto& s=data[j][t];
            s.individual=fingerprint(alone[j].residue(s.residual));
            for(int h=0;h<nf;h++)s.tag[h]=fingerprint(quotient[h].residue(s.residual));
        }
        auto append=[&](unsigned packed){
            JoinOpt o{};o.packed=packed;for(unsigned u=packed;u;u>>=7){auto& a=data[j][(u&127)-1];
                o.full^=a.full;for(int h=0;h<nf;h++)o.tag[h]^=a.tag[h];}
            opts[j].push_back(o);
        };
        append(0);vector<pair<L,unsigned>> pairs;
        for(int i:pos)for(int k:pos)if(i<k){
            unsigned code=(i+1)|((k+1)<<7);L label=data[j][i].individual^data[j][k].individual;
            if(!label)append(code);if(capFibre[fib[j]]>=4)pairs.emplace_back(label,code);
        }
        if(!pairs.empty()){
            sort(pairs.begin(),pairs.end());size_t b=0;
            while(b<pairs.size()){
                size_t e=b+1;while(e<pairs.size()&&pairs[e].first==pairs[b].first)e++;
                for(size_t x=b;x<e;x++)for(size_t y=x+1;y<e;y++){
                    unsigned a=pairs[x].second,c=pairs[y].second;
                    if((a>>7)<(c&127))append(a|(c<<14));
                    else if((c>>7)<(a&127))append(c|(a<<14));
                    if(opts[j].size()>12000)return false;
                }
                b=e;
            }
        }
    }
    // Join the two lists with the fewest candidates modulo the third fibre.
    vector<int> idx(nf);iota(idx.begin(),idx.end(),0);sort(idx.begin(),idx.end(),[&](int i,int j){return opts[i].size()<opts[j].size();});
    int i=idx[0],j=idx[1],k=nf==3?idx[2]:-1;
    auto key=[&](const JoinOpt& a){return k<0?a.full:a.tag[k];};
    auto& y=opts[j];sort(y.begin(),y.end(),[&](auto& a,auto& b){return key(a)<key(b);});
    if(k>=0)sort(opts[k].begin(),opts[k].end(),[](auto& a,auto& b){return a.full<b.full;});
    uint64_t effort=0;
    auto emit=[&](unsigned pi,unsigned pj,unsigned pk){
        Word a{},w{};auto apply=[&](int f,unsigned u){for(;u;u>>=7){auto& s=data[f][(u&127)-1];add(a,s.residual);add(w,s.lift);}};
        apply(i,pi);apply(j,pj);if(k>=0)apply(k,pk);if(top(a)>=0)return;
        // A full zero quotient syndrome lifts to this representative plus the exact free kernel.
        for(int g=0;g<(1<<freeK.size());g++){if(g)add(w,freeK[__builtin_ctz(g)]);nword++;
            int z=weight(w);observe(w,z);if(z&&z<=W)submitpure(w);}
        effort+=(1<<freeK.size());
    };
    for(auto& a:opts[i]){
        auto it=lower_bound(y.begin(),y.end(),key(a),[&](const JoinOpt& o,L v){return key(o)<v;});
        for(;it!=y.end()&&key(*it)==key(a);it++){
            if(++effort>1500000)return false;
            if(k<0){emit(a.packed,it->packed,0);continue;}
            L h=a.full^it->full;auto& z=opts[k];
            auto p=lower_bound(z.begin(),z.end(),h,[](const JoinOpt& o,L h){return o.full<h;});
            for(;p!=z.end()&&p->full==h;p++)emit(a.packed,it->packed,p->packed);
        }
    }
    return true;
}
