// Puncture onto disjoint, slightly redundant blocks. A light word has a light block,
// whose small support is listed by matching its two halves' parity syndromes.
long double combEstimate(int m,int k){long double z=1;for(int j=1;j<=k;j++)z=z*(m-j+1)/j;return z;}
struct BInfoCheck{L syn=0,systematic=0;};
struct BInfoHalf{L syn,sys;int last,next;};
bool blockinfo(const vector<Word>& ker){
    int d=ker.size();if(d<13||d>57)return false;
    L value[(7*M)]{};for(int j=0;j<d;j++)for(int f=0;f<7;f++)for(B x=ker[j][f];x;x&=x-1)value[M*f+low(x)]|=L(1)<<j;
    vector<L> col;for(int t=0;t<(7*M);t++){int i=(t*269)%(7*M);if(value[i])col.push_back(value[i]);}
    int n=col.size(),blocks=0;long double bestCost=getenv("BLOCK_COST")?atof(getenv("BLOCK_COST")):250000;
    for(int b=2;b<=n/(d-2);b++){
        int m=n/b,t=W/b;if(m<d+2||t<2||t>8)continue;
        long double steps=combEstimate(m,(t+1)/2)+combEstimate(m,t)*ldexp(1.0L,-min(42,m-d));
        if(b*steps<bestCost){bestCost=b*steps;blocks=b;}
    }
    if(!blocks)return false;
    for(int k=0;k<blocks;k++){
        int start=n*k/blocks,end=n*(k+1)/blocks;int bound=W/blocks;
        vector<L> sysCols,extra;L piv[64]{},rhs[64]{};
        for(int i=start;i<end;i++){
            L x=col[i],u=0;bool independent=false;
            while(x){
                int p=__builtin_ctzll(x);if(!piv[p]){
                    piv[p]=x;rhs[p]=u^(L(1)<<sysCols.size());sysCols.push_back(col[i]);independent=true;break;
                }x^=piv[p];u^=rhs[p];
            }
            if(!independent&&extra.size()<55)extra.push_back(u);
        }
        int r=sysCols.size();if(d-r>3||extra.size()<2)return false;
        auto solve=[&](L s,L x){for(int j=d-1;j>=0;j--)if(piv[j]&&(__builtin_parityll(s&rhs[j])^__builtin_parityll(x&piv[j])))x|=L(1)<<j;return x;};
        auto expand=[&](L x){Word w{};for(;x;x&=x-1)add(w,ker[__builtin_ctzll(x)]);return w;};
        vector<Word> rows,sub;for(int j=0;j<r;j++)rows.push_back(expand(solve(L(1)<<j,0)));
        for(int j=0;j<d;j++)if(!piv[j])sub.push_back(expand(solve(0,L(1)<<j)));
        vector<BInfoCheck> cand(r);for(int j=0;j<r;j++)cand[j].systematic=L(1)<<j;
        for(int j=0;j<(int)extra.size();j++){
            for(L u=extra[j];u;u&=u-1)cand[__builtin_ctzll(u)].syn|=L(1)<<j;
            cand.push_back({L(1)<<j,0});
        }
        auto test=[&](L sys){Word w{};for(;sys;sys&=sys-1)add(w,rows[__builtin_ctzll(sys)]);
            for(int z=0;z<(1<<(int)sub.size());z++){if(z)add(w,sub[__builtin_ctz(z)]);nword++;int wt=weight(w);observe(w,wt);if(wt&&wt<=W)submitpure(w);}
        };
        test(0);int m=cand.size(),lo=bound/2,hi=(bound+1)/2;
        int nb=1;while(nb<combEstimate(m,lo)&&nb<32768)nb*=2;int mask=nb-1;
        vector<vector<int>> heads(lo+1,vector<int>(nb,-1));vector<vector<BInfoHalf>> table(lo+1);
        auto hash=[&](L s){return int((s^(s>>17)^(s>>33))&mask);};
        auto save=[&](auto&& self,int pos,int count,L syn,L sys)->void{
            int& b=heads[count][hash(syn)];int old=b;b=table[count].size();
            table[count].push_back({syn,sys,pos-1,old});if(count>=lo)return;
            for(int i=pos;i<m;i++)self(self,i+1,count+1,syn^cand[i].syn,sys^cand[i].systematic);
        };
        save(save,0,0,0,0);
        auto scan=[&](auto&& self,int pos,int count,int first,L syn,L sys)->void{
            for(int sz=max(0,count-1);sz<=min(count,lo)&&sz+count<=bound;sz++){
                for(int it=heads[sz][hash(syn)];it>=0;it=table[sz][it].next){auto& a=table[sz][it];
                    if(a.syn==syn&&a.last<first)test(a.sys^sys);}
            }
            if(count>=hi)return;for(int i=pos;i<m;i++)self(self,i+1,count+1,first,syn^cand[i].syn,sys^cand[i].systematic);
        };
        for(int i=0;i<m;i++)scan(scan,i+1,1,i,cand[i].syn,cand[i].systematic);
    }
    return true;
}
