// Search the sparse fibre and the lightest of disjoint complementary blocks by joining ordered half-patterns.
struct HalfPattern{B tag;uint32_t code;int first,last;};
bool blockSparse(const vector<Word>& ker,int entryLimit,int64_t workLimit){
    int f=floorF;if(f<0||floorWeight!=4||capFibre[f]!=4)return false;
    Word live{};for(auto& w:ker)for(int j=0;j<7;j++)live[j]|=w[j];
    vector<int> sparse,dense;for(int i=0;i<637;i++){int q=i*269%637;if(live[q/M]>>(q%M)&1)(q/M==f?sparse:dense).push_back(q);}
    int ns=sparse.size(),nd=dense.size(),d=ker.size();if(ns<4)return true;int nb=0;long double best=workLimit;
    for(int b=3;b<=min(20,nd);b++){int m=(nd+b-1)/b,t=(W-4)/b;if(ns+m>125||t>6||t<1)continue;
        long double pairs=combEstimate(ns,2),half=pairs*combEstimate(m,(t+1)/2);
        if(half>entryLimit)continue;long double hits=combEstimate(ns,4)*combEstimate(m,t)*ldexp(1.L,d-ns-nd/b);
        long double cost=b*(half+hits);if(cost<best){best=cost;nb=b;}}
    if(!nb)return false;int64_t work=0;
    for(int b=0;b<nb;b++){
        vector<int> pos=sparse;pos.insert(pos.end(),dense.begin()+nd*b/nb,dense.begin()+nd*(b+1)/nb);int m=pos.size()-ns;
        B pv[128]{},lab[128]{};Word lift[128]{},unit[128]{};vector<Word> free;
        for(auto w:ker){B v=0;for(int j=0;j<(int)pos.size();j++){int q=pos[j];v|=((w[q/M]>>(q%M))&1)<<j;}
            while(v){int j=low(v);if(!pv[j]){pv[j]=v;lift[j]=w;break;}v^=pv[j];add(w,lift[j]);}if(!v)free.push_back(w);}
        if(free.size()>10)return false;
        for(int j=0;j<(int)pos.size();j++){B v=B(1)<<j;for(int h=j;h<(int)pos.size();h++)if((v>>h&1)&&pv[h]){v^=pv[h];add(unit[j],lift[h]);}lab[j]=v;}
        vector<HalfPattern> sp,dn[4];dn[0].push_back({0,0,999,-1});
        for(int i=0;i<ns;i++)for(int j=i+1;j<ns;j++)sp.push_back({lab[i]^lab[j],unsigned(i+1)|unsigned(j+1)<<7,i,j});
        auto make=[&](auto&& self,int at,int count,B tag,uint32_t code,int first)->void{
            if(count>=3)return;for(int j=at;j<m;j++){int p=ns+j;B next=tag^lab[p];unsigned key=code|unsigned(p+1)<<(7*count);int a=count?first:j;
                dn[count+1].push_back({next,key,a,j});self(self,j+1,count+1,next,key,a);}
        };make(make,0,0,0,0,-1);
        int bound=(W-4)/nb;
        for(int h=0;2*h<=bound;h++){
            auto& lh=dn[h];int size=1;while(size<int(sp.size()*lh.size())*2)size*=2;
            struct Rec{B tag;unsigned sp,dn;int next;};vector<Rec> list;list.reserve(sp.size()*lh.size());vector<int> head(size,-1);
            auto hash=[&](B x){L y=L(x)^L(x>>64);return (y^(y>>29))&(size-1);};
            for(unsigned i=0;i<sp.size();i++)for(unsigned j=0;j<lh.size();j++){B tag=sp[i].tag^lh[j].tag;int bucket=hash(tag);list.push_back({tag,i,j,head[bucket]});head[bucket]=list.size()-1;}
            for(int z=h;z<=h+1&&h+z<=bound;z++)for(auto& s:sp)for(auto& t:dn[z]){
                B tag=s.tag^t.tag;if(++work>workLimit)return false;
                for(int p=head[hash(tag)];p>=0;p=list[p].next){auto& a=list[p];if(a.tag!=tag)continue;
                    if(sp[a.sp].last>=s.first||lh[a.dn].last>=t.first)continue;
                    Word w{};for(unsigned code:{sp[a.sp].code,s.code,lh[a.dn].code,t.code})for(;code;code>>=7)add(w,unit[(code&127)-1]);
                    for(int i=0;i<(1<<(int)free.size());i++){if(i)add(w,free[__builtin_ctz(i)]);if(candidate(w))submitpure(w);}
                    nword+=1<<free.size();work+=1<<free.size();if(done)return true;if(work>workLimit)return false;
                }
            }
        }
    }
    return true;
}
