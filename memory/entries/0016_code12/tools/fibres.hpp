// Join the short values of constrained monomial fibres in a triangular projection of a shortened kernel.
struct Project{
    int f,cap;
    Word p[M]{},unit[M]{};
    B label[M]{},available;
    vector<Word> null;
    vector<pair<B,int>> half;
    vector<int> pos;vector<pair<B,int>> singles;
    void setup(const vector<Word>& k,int fibre,int limit,B bits){
        f=fibre;cap=limit;available=bits;
        for(auto x:k){
            while(x[f]){int t=high(x[f]);if(!p[t][f]){p[t]=x;break;}add(x,p[t]);}
            if(!x[f])null.push_back(x);
        }
        for(B a=bits;a;a&=a-1){int t=low(a);pos.push_back(t);B s=B(1)<<t;
            for(int q=M-1;q>=0;q--)if((s>>q&1)&&p[q][f]){s^=p[q][f];add(unit[t],p[q]);}
            label[t]=s;
        }
    }
    void makehalf(){
        // All three first fibre weights are even since the other entries of the corresponding row are binomials.
        for(int i:pos)singles.emplace_back(label[i],i);sort(singles.begin(),singles.end());
        if(cap<4)return;
        for(int i:pos)for(int j:pos)if(i<j)half.emplace_back(label[i]^label[j],i*M+j);
        sort(half.begin(),half.end());
    }
    template<class Fn>void query(const Word& base,Fn fn)const{
        B signature=0;Word rep=base;
        for(B b=base[f];b;b&=b-1){int t=low(b);signature^=label[t];add(rep,unit[t]);}
        if(signature==0)fn(rep);
        auto pairs=[&](B target,int after,const Word& current){
            auto it=lower_bound(half.begin(),half.end(),pair<B,int>{target,0});
            for(;it!=half.end()&&it->first==target;it++){
                int i=it->second/M,j=it->second%M;if(i<=after)continue;
                Word w=current;add(w,unit[i]);add(w,unit[j]);fn(w);
            }
        };
        if(cap<4){
            for(int i:pos){B mh=signature^label[i];auto it=lower_bound(singles.begin(),singles.end(),pair<B,int>{mh,i+1});
                for(;it!=singles.end()&&it->first==mh;it++){
                    Word w=rep;add(w,unit[i]);add(w,unit[it->second]);fn(w);
                }
            }
            return;
        }
        pairs(signature,-1,rep);
        if(cap>=4)for(auto [s,ij]:half){
            int i=ij/M,j=ij%M;Word w=rep;add(w,unit[i]);add(w,unit[j]);pairs(signature^s,j,w);
        }
    }
};
bool joined(const vector<Word>& k){
    int nf=0,ord[3];Word possible{};
    for(int f=0;f<3;f++)if(capFibre[f]>0&&capFibre[f]<=4)ord[nf++]=f;
    if(!nf||k.size()<10)return false;
    for(auto& w:k)for(int f=0;f<7;f++)possible[f]|=w[f];
    // Put the most redundant projection first; its parity constraints reject most low-weight assignments before lifting.
    vector<Word> cur=k;Project stage[3];
    for(int j=0;j<nf;j++){
        int best=j,score=-9999;
        for(int h=j;h<nf;h++){
            int f=ord[h],rank=0;B pv[M]{};
            for(auto& v:cur){B a=v[f];while(a){int t=high(a);if(!pv[t]){pv[t]=a;rank++;break;}a^=pv[t];}}
            int d=pc(possible[f])-rank-4*(capFibre[f]-2);
            if(d>score){score=d;best=h;}
        }
        swap(ord[j],ord[best]);int f=ord[j];stage[j].setup(cur,f,capFibre[f],possible[f]);cur=stage[j].null;if(cur.empty()){nf=j+1;break;}
    }
    if(cur.size()>11)return false;
    // Prefer an ordinary erasure refinement when a single fibre has almost no syndrome and an expensive nullspace.
    if(nf==1 && capFibre[ord[0]]==4 && cur.size()>5 && k.size()>32)return false;
    for(int j=0;j<nf;j++)stage[j].makehalf();
    auto recurse=[&](auto&& self,int j,const Word& w)->void{
        if(done)return;
        if(j<nf){stage[j].query(w,[&](const Word& v){self(self,j+1,v);});return;}
        Word v=w;for(int i=0;i<(1<<cur.size());i++){
            if(i)add(v,cur[__builtin_ctz(i)]);nword++;int z=weight(v);observe(v,z);if(z&&z<=W)submitpure(v);
        }
    };
    recurse(recurse,0,Word{});return true;
}
