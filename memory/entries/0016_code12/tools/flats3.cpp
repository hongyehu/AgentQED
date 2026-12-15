#define main solver_main
#include "pure.cpp"
#undef main
#include <unordered_map>
struct Bad3{L code;Word support;};
int main(int argc,char**argv){
    load(argv[1]);W=atoi(argv[2]);U.init(true);ifstream bank(argv[3]);int ns,D=0;bank>>ns;vector<int> widths;vector<vector<B>> comp;vector<vector<int>> turn;L label[M]{};
    for(int z=0;z<ns;z++){int d;L a,b;bank>>d>>a>>b;auto part=make(d,(B(b)<<64)|a);auto all=move(part.all);
        unordered_map<L,int> pos;for(int i=0;i<(int)all.size();i++)pos[L(all[i])]=i;vector<int> next;
        for(B v:all){B target=rot(v,1);int ix=pos[L(target)];if(all[ix]!=target){ix=find(all.begin(),all.end(),target)-all.begin();assert(ix<(int)all.size());}next.push_back(ix);}
        for(int j=0;j<d;j++)for(B v=all[1<<j];v;v&=v-1)label[low(v)]|=L(1)<<(D+j);
        comp.push_back(move(all));turn.push_back(move(next));widths.push_back(d);D+=d;
    }
    auto shift=[&](L v){L out=0;int k=0;for(int i=0;i<ns;i++){out|=L(turn[i][(v>>k)&((1<<widths[i])-1)])<<k;k+=widths[i];}return out;};
    ifstream in(argv[4],ios::binary);int hdr[7];in.read((char*)hdr,sizeof(hdr));row0=hdr[0];assert(hdr[1]>=W&&hdr[2]==D&&hdr[3]==1);
    vector<Bad3> bad(hdr[6]);in.read((char*)bad.data(),bad.size()*sizeof(Bad3));assert(in);
    vector<L> keys;vector<Word> masks;unordered_map<L,int> id;id.reserve(100*bad.size());
    for(auto& p:bad){L k=p.code;for(int z=0;z<M;z++){if(id.count(k))break;id[k]=keys.size();keys.push_back(k);Word v;for(int f=0;f<7;f++)v[f]=rot(p.support[f],z);masks.push_back(v);k=shift(k);}}
    ifstream fin(argv[5],ios::binary);int n;fin.read((char*)&n,4);vector<Word> dom(n);fin.read((char*)dom.data(),n*sizeof(Word));assert(fin);buildcovers();
    vector<Word> left;pairLimit=argc>7?atoi(argv[7]):42;long long extensions=0,implicit=0;double start=now();
    for(auto& domain:dom){
        if(done)break;B times=0;for(int f=0;f<7;f++)for(int a:A[row0][f])times|=rot(domain[f],M-a);
        L pv[64]{};for(B v=times;v;v&=v-1){L k=label[low(v)];while(k){int i=__builtin_ctzll(k);if(!pv[i]){pv[i]=k;break;}k^=pv[i];}}
        vector<L> null;for(int i=0;i<D;i++)if(!pv[i]){L k=L(1)<<i;for(int j=i-1;j>=0;j--)if(__builtin_parityll(k&pv[j]))k|=L(1)<<j;null.push_back(k);}
        // Every selector annihilating the whole physical domain must be hard if that domain contains a survivor.
        assert(null.size()>=2);bool clear=false;L test=0;for(int j=1;j<(1<<min(14,int(null.size())));j++){test^=null[__builtin_ctz(j)];if(!id.count(test)){clear=true;break;}}
        if(clear){implicit++;continue;}L a=null[0],b=null[1],ab=a^b;
        #pragma omp parallel for schedule(dynamic,1024) reduction(+:extensions)
        for(size_t j=0;j<keys.size();j++)if(!done){
            L c=keys[j];if(c>=(c^a)||c>=(c^b)||c>=(c^ab))continue;
            auto i1=id.find(c^a),i2=id.find(c^b),i3=id.find(c^ab);if(i1==id.end()||i2==id.end()||i3==id.end())continue;
            Word v;for(int f=0;f<7;f++)v[f]=domain[f]&masks[j][f]&masks[i1->second][f]&masks[i2->second][f]&masks[i3->second][f];
            deferred=false;pairPass=true;solve(v,1);pairPass=false;extensions++;if(deferred){
                #pragma omp critical(flat_tail)
                left.push_back(deferredSupport);
            }
        }
    }
    sort(left.begin(),left.end());left.erase(unique(left.begin(),left.end()),left.end());
    cerr<<"input_domains="<<n<<" easy_by_annihilator="<<implicit<<" extensions="<<extensions<<" pending="<<left.size()<<" seconds="<<now()-start<<"\n";
    if(done){result();return 0;}ofstream out(argv[6],ios::binary);int size=left.size();out.write((char*)&size,4);out.write((char*)left.data(),size*sizeof(Word));assert(out);
    cout<<(size?"PENDING_EXTENSIONS":"THREE_FLATS_COMPLETE")<<"\n";
}
