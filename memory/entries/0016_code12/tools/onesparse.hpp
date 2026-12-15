// A sparse monomial fibre is even. List its zero-residue patterns as two equal-syndrome halves.
struct SparseHalf{B label;uint32_t positions;int first,last;};
bool oneSparse(const vector<Word>& kernel,int limit){
    int f=-1;Word allowed{};for(auto& w:kernel)for(int i=0;i<3;i++)allowed[i]|=w[i];
    for(int i=0;i<3;i++)if(capFibre[i]>0&&capFibre[i]<=6&&(f<0||capFibre[i]<capFibre[f]))f=i;
    if(f<0)return false;
    Project p;p.setup(kernel,f,capFibre[f],allowed[f]);
    int k=p.null.size();if(k>15)return false;
    int rank=kernel.size()-k,n=pc(allowed[f]);long double estimate=0;
    for(int z=2;z<=capFibre[f]&&z<=n;z+=2)estimate+=combEstimate(n,z)*ldexp(1.0L,rank-n+k);
    if(limit && estimate>limit*3)return false;
    int effort=0;
    auto test=[&](uint32_t a,uint32_t b){
        Word w{};for(uint32_t h:{a,b})for(;h;h>>=7)add(w,p.unit[(h&127)-1]);
        for(int g=0;g<(1<<k);g++){if(g)add(w,p.null[__builtin_ctz(g)]);int z=weight(w);observe(w,z);if(z&&z<=W)submitpure(w);}
        nword+=1<<k;effort+=1<<k;
    };
    if(f!=floorF||!floorWeight)test(0,0);
    for(int h=1;2*h<=p.cap;h++){if(f==floorF&&2*h<floorWeight)continue;
        vector<SparseHalf> terms;int n=p.pos.size();terms.reserve((size_t)combEstimate(n,h));
        auto list=[&](auto&& self,int at,int left,B sig,uint32_t code,int first)->void{
            for(int m=at;m+left<=n;m++){int pos=p.pos[m],start=left==h?pos:first;
                uint32_t extra=(code<<7)|(pos+1);B v=sig^p.label[pos];
                if(left==1)terms.push_back({v,extra,start,pos});else self(self,m+1,left-1,v,extra,start);
            }
        };
        list(list,0,h,0,0,-1);sort(terms.begin(),terms.end(),[](auto&a,auto&b){return a.label<b.label;});
        for(size_t b=0;b<terms.size();){
            size_t e=b+1;while(e<terms.size()&&terms[e].label==terms[b].label)e++;
            // Every even set has unique lower and upper ordered halves of the same cardinality.
            if(limit&&uint64_t(e-b)*(e-b)>uint64_t(40)*limit)return false;
            for(size_t i=b;i<e;i++)for(size_t j=b;j<e;j++)if(terms[i].last<terms[j].first){
                test(terms[i].positions,terms[j].positions);if(done)return true;if(limit&&effort>limit)return false;
            }
            b=e;
        }
    }
    return true;
}
