// In a cubic graph of girth g, the outward tree below one chosen spoke is injective
// to depth R when 2(R-1)<g. Any repeated qubit would give a shorter cycle.
struct Moore {
    static constexpr int M=12, UNIT=256;
    struct Node { int q,child[2],next; };
    vector<Node> a;
    vector<array<short,M>> price;
    vector<unsigned short> owners,subgrad;
    vector<int> live,best,where,path;
    array<int,M> roots;
    const vector<int>& seed;Tree &T;int G,R;
    Moore(const vector<int>& P,Tree& tr):price(n),owners(n),subgrad(n),where(n,-1),seed(P),T(tr),G(P.size()),R((G+1)/2){
        for(int i=0;i<T.s.size();i++)where[T.s[i]]=i;
        a.push_back({-1,{0,0},0});
    }
    // Additional seed encounters at maximum depth are possible. They contribute zero cost.
    int build(int o,int port,int last,int depth){
        int first=0;
        for(int q:rows[port]){
            if(q==last||find(path.begin(),path.end(),q)!=path.end())continue;
            bool old=where[q]>=0;
            if(!old&&(!T.legal(q)||T.makesShortCycle(q)))continue;
            int ch[2]={};bool ok=true;
            if(depth<R){
                if(!old)T.add(q);
                path.push_back(q);int j=0;
                for(int c:col[q])if(c!=port){ch[j]=build(o,c,q,depth+1);if(!ch[j++]){ok=false;break;}}
                path.pop_back();if(!old)T.undo();
            }
            if(!ok)continue;
            if(!old){
                if(!owners[q])live.push_back(q);
                owners[q]|=1<<o;
            }
            a.push_back({q,{ch[0],ch[1]},first});first=a.size()-1;
        }
        return first;
    }
    int dp(int root,int o){
        int w=INT_MAX,idx=0;
        for(int i=root;i;i=a[i].next){
            const Node &nd=a[i];int c=where[nd.q]<0?price[nd.q][o]:0;
            if(nd.child[0]){c+=dp(nd.child[0],o);c+=dp(nd.child[1],o);}
            if(c<w){w=c;idx=i;}
        }
        best[root]=idx;return w;
    }
    void trace(int root,int o){
        const auto& nd=a[best[root]];if(where[nd.q]<0)subgrad[nd.q]|=1<<o;
        if(nd.child[0]){trace(nd.child[0],o);trace(nd.child[1],o);}
    }
    int lower(int cutoff,int iterations){
        if(G>=M)return 0;
        for(int i=0;i<G;i++){
            int q=seed[i],c=-1;
            for(int p:col[q]){
                int k=0;for(int u:rows[p])k+=find(seed.begin(),seed.end(),u)!=seed.end();
                if(k==1)c=p;
            }
            if(c<0)return 0;
            path={q};roots[i]=build(i,c,q,1);if(!roots[i])return INT_MAX;
        }
        best.resize(a.size());vector<int> shared;
        for(int q:live){
            auto m=owners[q];int k=__builtin_popcount(m),v=UNIT/k;
            for(;m;m&=m-1)price[q][__builtin_ctz(m)]=v;
            if(k>1)shared.push_back(q);
        }
        int high=0;
        for(int it=0;it<iterations;it++){
            int val=T.s.size()*UNIT;
            for(int i=0;i<G;i++){val+=dp(roots[i],i);trace(roots[i],i);}
            high=max(high,(val+UNIT-1)/UNIT);if(high>cutoff)break;
            // Price is allocated among origins. Every change preserves total price <= UNIT for each qubit.
            int step=max(4,100/int(sqrt(it+1)));
            for(int q:shared){
                int m=owners[q],yes=m&subgrad[q],no=m&~yes;subgrad[q]=0;
                if(!yes||!no)continue;
                int sum=0,k=__builtin_popcount(yes);
                for(int b=no;b;b&=b-1){auto &x=price[q][__builtin_ctz(b)];int d=min(int(x),step);x-=d;sum+=d;}
                for(int b=yes;b;b&=b-1){int d=sum/k;price[q][__builtin_ctz(b)]+=d;sum-=d;k--;}
            }
        }
        return high;
    }
};
