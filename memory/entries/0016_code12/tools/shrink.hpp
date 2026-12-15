// Shorten using coefficient vectors of an already computed kernel.
template<class T> int lead(T a){
    if constexpr(sizeof(T)==8)return __builtin_ctzll(a);
    else return low(a);
}
template<class T> struct ShortKernel{
    const vector<Word>& generator;
    int d;
    T cols[637]{};
    vector<T> checks[M];
    B active=0;
    ShortKernel(const vector<Word>& input):generator(input),d(input.size()){
        for(int j=0;j<d;j++)for(int i=0;i<7;i++)for(B b=input[j][i];b;b&=b-1)cols[M*i+low(b)]|=T(1)<<j;
        int row=row0;double best=-1;
        for(int r=0;r<3;r++){int live=0,degree=0;for(int p=0;p<M;p++){int z=0;for(int q:U.inc[r][p])if(cols[q])z++;degree+=z;live+=z>0;}
            // The occupied-time bound holds in every row. Use the row offering the largest estimated rank reduction.
            double gain=double(degree)*max(0,live-W)/max(1,live);if(gain>best){best=gain;row=r;}}
        for(int p=0;p<M;p++)for(int q:U.inc[row][p])if(cols[q]){
            active|=B(1)<<p;checks[p].push_back(cols[q]);
        }
    }
    struct Constraints{
        T piv[8*sizeof(T)]{};int rank=0;
        void insert(T c){
            while(c){int i=lead(c);if(!piv[i]){piv[i]=c;rank++;break;}c^=piv[i];}
        }
    };
    bool finish(const Constraints& h,long long cap=0){
        vector<Word> child;
        for(int i=0;i<d;i++)if(!h.piv[i]){
            T x=T(1)<<i;for(int j=i-1;j>=0;j--)if(h.piv[j]){
                T z=x&h.piv[j];int parity=__builtin_parityll((L)z);
                if constexpr(sizeof(T)>8)parity^=__builtin_parityll((L)(z>>64));
                if(parity)x|=T(1)<<j;
            }
            Word w{};for(;x;x&=x-1)add(w,generator[lead(x)]);child.push_back(w);
        }
        if(child.size()<=8)enumerate(child,{},child.size());
        else if(child.size()<=63){
            if(child.size()>=18 && cappedFinish(child))return true;
            return fastinfo(child,cap) || blockinfo(child);
        }
        else {
            // Re-echelon before using physical-pivot pruning on very large residual spaces.
            Word piv[637]{};for(Word w:child){int k;while((k=top(w))>=0 && piv[k][k/M])add(w,piv[k]);if(k>=0)piv[k]=w;}
            child.clear();for(auto& w:piv)if(top(w)>=0)child.push_back(w);enumerate(child,{},child.size());
        }
        return true;
    }
    // Some one of the disjoint time groups has at most floor(W/groups) occupied times.
    // Inconclusive children defer the entire primary selector to the independent-plane pass.
    bool shallow(int fuel){
        int n=pc(active);int groups=(n+(d<43?9:12)-1)/(d<43?9:12);
        int t=W/groups;if(t>=n/groups)return false;
        vector<int> pos;for(int j=0;j<M;j++){int z=j*37%M;if(active>>z&1)pos.push_back(z);}
        for(int g=0;g<groups;g++){
            int start=n*g/groups,end=n*(g+1)/groups,len=end-start;assert(len<=18);
            static const vector<unsigned> zero{0};
            for(unsigned keep:(t==0?zero:covers[len][t])){
                if(--fuel<0)return false;Constraints h;
                for(unsigned a=((1u<<len)-1)^keep;a;a&=a-1){int z=pos[start+__builtin_ctz(a)];for(T c:checks[z])h.insert(c);}
                int rem=d-h.rank;if(rem>32)return false;
                if(rem&&!finish(h,150000))return false;
                if(done)return true;
            }
        }
        return true;
    }
    void wideSoft(){
        int n=pc(active),groups=d<=46?5:d<=70?4:d<=105?3:2;
        int t=W/groups,dim=t+1;if(n/groups<dim||dim>17){Constraints empty;visit(active,empty);return;}
        vector<int> pos;for(int j=0;j<M;j++){int p=j*37%M;if(active>>p&1)pos.push_back(p);}
        struct Part{int lo,len;L gen[18]{};};vector<Part> part(groups);mt19937 gen(1548+n+d);
        for(int z=0;z<groups;z++){
            int lo=n*z/groups,hi=n*(z+1)/groups,m=hi-lo;part[z].lo=lo;part[z].len=m;assert(m<=64);
            vector<unsigned> col;for(int i=0;i<dim;i++)col.push_back(1u<<i);
            while(int(col.size())<m)col.push_back(1+gen()%((1u<<dim)-1));shuffle(col.begin(),col.end(),gen);
            for(int i=0;i<m;i++)for(int h=0;h<dim;h++)if(col[i]>>h&1)part[z].gen[h]|=L(1)<<i;
        }
        int patterns=(1<<dim)-1;
        // One group has <=t occupied times. A nonzero local linear selector can erase times outside them.
        for(int k=0;k<groups*patterns;k++){
            if(softAborted||--remainingVisits<0||now()>softEnd){softAborted=true;return;}
            auto& g=part[k/patterns];unsigned key=1+k%patterns;L erase=0;for(;key;key&=key-1)erase^=g.gen[__builtin_ctz(key)];
            Constraints h;B removed=0;for(;erase;erase&=erase-1){int p=pos[g.lo+__builtin_ctzll(erase)];removed|=B(1)<<p;for(T c:checks[p])h.insert(c);if(h.rank==d)break;}
            if(h.rank<d && (d-h.rank>45||!finish(h,120000)))visit(active^removed,h,1);
        }
    }
    void wide(){
        int n=pc(active),groups=d<=46?5:d<=70?4:d<=105?3:2;
        int t=W/groups,dim=t+1;if(n/groups<dim||dim>17){Constraints empty;visit(active,empty);return;}
        vector<int> pos;for(int j=0;j<M;j++){int p=j*37%M;if(active>>p&1)pos.push_back(p);}
        struct Part{int lo,len;L gen[18]{};};vector<Part> part(groups);mt19937 gen(1548+n+d);
        for(int z=0;z<groups;z++){
            int lo=n*z/groups,hi=n*(z+1)/groups,m=hi-lo;part[z].lo=lo;part[z].len=m;assert(m<=64);
            vector<unsigned> col;for(int i=0;i<dim;i++)col.push_back(1u<<i);
            while(int(col.size())<m)col.push_back(1+gen()%((1u<<dim)-1));shuffle(col.begin(),col.end(),gen);
            for(int i=0;i<m;i++)for(int h=0;h<dim;h++)if(col[i]>>h&1)part[z].gen[h]|=L(1)<<i;
        }
        int patterns=(1<<dim)-1;
        // One group has <=t occupied times. A nonzero local linear selector can erase times outside them.
        #pragma omp taskgroup
        for(int start=0;start<groups*patterns;start+=32){
            #pragma omp task firstprivate(start) shared(part,pos)
            {
                for(int k=start;k<min(start+32,groups*patterns)&&!done;k++){
                    auto& g=part[k/patterns];unsigned key=1+k%patterns;L erase=0;for(;key;key&=key-1)erase^=g.gen[__builtin_ctz(key)];
                    assert(erase);Constraints h;B removed=0;
                    for(;erase;erase&=erase-1){int p=pos[g.lo+__builtin_ctzll(erase)];removed|=B(1)<<p;for(T c:checks[p])h.insert(c);if(h.rank==d)break;}
                    if(h.rank<d && (d-h.rank>45||!finish(h,200000)))visit(active^removed,h,1);
                }
            }
        }
    }
    void visit(B available,const Constraints& h,int depth=0){
        if(softActive && (softAborted || --remainingVisits<0 || now()>softEnd)){softAborted=true;return;}
        int rem=d-h.rank;if(!rem)return;
        if(rem<=32 && finish(h,25000))return;
        int n=pc(available);
        // Each untouched group may contain at most floor(W/groups) occupied times in at least one branch.
        int ideal=rem>74?16:rem>51?13:rem>38?10:7;
        int groups=rem<=32?min(n,W+1):(n+ideal-1)/ideal,t=W/groups;
        if(t>=n/groups){
            if(softActive){if(rem>63||!finish(h,120000))softAborted=true;}
            else finish(h);return;}
        int pos[M],count=0;for(B v=available;v;v&=v-1)pos[count++]=low(v);
        #pragma omp taskgroup
        for(int g=0;g<groups;g++){
            int begin=n*g/groups,end=n*(g+1)/groups,len=end-begin;
            B chunk=0;for(int j=begin;j<end;j++)chunk|=B(1)<<pos[j];
            static const vector<unsigned> zero{0};for(unsigned keep:(t==0?zero:covers[len][t])){
                if(softActive&&softAborted)break;Constraints next=h;B removed=0;
                for(unsigned a=((1u<<len)-1)^keep;a;a&=a-1){
                    int p=pos[begin+__builtin_ctz(a)];removed|=B(1)<<p;
                    for(T c:checks[p])next.insert(c);
                    if(next.rank==d)break;
                }
                if(next.rank<d){
                    B av=available^removed;
                    if(depth==0 && d>=65 && !softActive){
                        #pragma omp task firstprivate(av,next,depth)
                        visit(av,next,depth+1);
                    }else visit(av,next,depth+1);
                }
            }
        }
    }
};
