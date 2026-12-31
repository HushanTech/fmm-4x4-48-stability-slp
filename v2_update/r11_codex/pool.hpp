// Tellegen-dual, signed rank-one flips coupled to simultaneous adder DAG pruning.
// This is a heuristic upper-bound search. Every result requires independent replay.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int D=25,R=93,N=160;
using Row=array<int8_t,32>;
using U=uint64_t;
mt19937_64 rng(714889); double uniform(){return double(rng()>>11)*0x1p-53;}
struct Hash {
    U operator()(Row const& a)const{
        U h=0;
        for(int j=0;j<32;j+=8){ U w; __builtin_memcpy(&w,&a[j],8); h=(h+w)*0x9e3779b97f4a7c15ULL; h^=h>>24; }
        return h;
    }
};
vector<Row> v(1);
vector<U> hashv(1);
U weights[D];
unordered_map<Row,int,Hash> dict;
int intern(Row a) {
    int sg=1;
    for(int i=0;i<D;i++) if(a[i]) {sg=a[i]>0?1:-1;break;}
    if(sg<0)for(auto& x:a)x=-x;
    auto [it,found]=dict.emplace(a,int(v.size()));
    if(found) {
        v.push_back(a); U h=0; for(int i=0;i<D;i++)h+=a[i]*weights[i];hashv.push_back(h);
    }
    return sg*it->second;
}
int combine(int x,int y,int cap) {
    const Row &a=v[abs(x)],&b=v[abs(y)];int sx=x<0?-1:1,sy=y<0?-1:1;
    Row c{};int m=0;
    for(int i=0;i<D;i++){int z=a[i]*sx+b[i]*sy;m=max(m,abs(z));c[i]=z;}
    if(m==0||m>cap)return 0;
    return intern(c);
}
U key(U h){return min(h,-h);}
struct Triple{uint8_t a,b,c;};
struct Pool{
    int id[N]{},sz=0,target[R]{};
    vector<Triple> edges;
    int find(int z)const {
        for(int i=0;i<sz;i++) if(id[i]==abs(z))return i;
        return -1;
    }
    void add(int z){
        z=abs(z); assert(z>0);
        if(find(z)>=0) return;
        assert(sz<N);
        // Linear fingerprints filter triples only. Check every positive by full coordinates.
        U h=hashv[z];
        for(int i=0;i<sz;i++) {
            U a=hashv[id[i]], x=key(h+a),y=key(h-a);
            for(int j=i;j<sz;j++){
                U b=key(hashv[id[j]]);
                if((x==b||y==b) && (abs(combine(id[i],id[j],4))==z||abs(combine(id[i],-id[j],4))==z))
                    edges.push_back({uint8_t(i),uint8_t(j),uint8_t(sz)});
            }
            if(key(h+h)==key(a)&&abs(combine(z,z,4))==id[i])
                edges.push_back({uint8_t(sz),uint8_t(sz),uint8_t(i)});
        }
        id[sz++]=z;
    }
    bool close(int skip, bool *known)const{
        fill(known,known+sz,false); fill(known,known+D,true);
        int need=sz-D-(skip>=0);
        bool more=true;
        while(more && need) {
            more=false;
            for(auto [a,b,c]:edges){
                if(int(known[a])+known[b]+known[c]!=2) continue;
                int u=!known[a]?a:!known[b]?b:c;
                if(u==skip)continue;
                known[u]=more=true;--need;
            }
        }
        return !need;
    }
    void drop(int i){
        assert(i>=D&&i<sz);
        int n=0;
        for(auto e:edges){
            if(e.a==i||e.b==i||e.c==i)continue;
            e.a-=e.a>i; e.b-=e.b>i; e.c-=e.c>i;
            edges[n++]=e;
        }
        edges.resize(n);
        --sz; for(int j=i;j<sz;j++)id[j]=id[j+1];
    }
    vector<int> helpers()const{
        vector<int> h;
        bool used[N]={};
        for(int z:target){int i=find(z);assert(i>=0);used[i]=true;}
        for(int i=D;i<sz;i++)if(!used[i])h.push_back(id[i]);
        shuffle(h.begin(),h.end(),rng);
        return h;
    }
    void prune(){
        bool known[N];
        for(int h:helpers()){
            int i=find(h);if(close(i,known))drop(i);
        }
    }
    bool patch(){
        auto H=helpers();
        if(H.empty())return false;
        int ex=find(H[0]);bool known[N];
        if(close(ex,known)){drop(ex);return true;}
        // Insert one alternative helper on a 2-edge cut, then prune all unused nodes.
        vector<int> rem,src;
        for(int i=0;i<sz;i++)if(i!=ex)(known[i]?src:rem).push_back(id[i]);
        shuffle(rem.begin(),rem.end(),rng);shuffle(src.begin(),src.end(),rng);
        if(rem.empty())return false;
        U table[32768]={};
        for(unsigned i=0;i<src.size();i++)for(unsigned j=0;j<=i;j++){
            U a=hashv[src[i]],b=hashv[src[j]];
            for(U q:{key(a+b),key(a-b)})table[(q>>15)&32767]|=1ULL<<(q&63);
        }
        for(int r:rem)for(int s:src) for(int dir:{1,-1}){
            U h=key(hashv[r]+dir*hashv[s]);
            if(!(table[(h>>15)&32767]>>(h&63)&1))continue;
            int z=combine(r,dir*s,2);
            if(z==0||find(z)>=0)continue;
            add(z);
            if(close(ex,known)) {drop(ex);prune();return true;}
            drop(sz-1);
        }
        return false;
    }
};
struct Move{int d,i,j,sg;};
struct State{
    Pool p[3];
    int cost()const{return p[0].sz+p[1].sz+p[2].sz-3*D+R-D;}
    vector<Move> moves()const{
        vector<Move> res;
        for(int d=0;d<3;d++) for(int i=0;i<R;i++)for(int j=i+1;j<R;j++)
            if(abs(p[d].target[i])==abs(p[d].target[j]))
                for(int s:{-1,1}) {res.push_back({d,i,j,s});res.push_back({d,j,i,s});}
        return res;
    }
    bool flip(Move m,int cap){
        auto [d,i,j,s]=m;
        Pool &g=p[d],&a=p[(d+1)%3],&b=p[(d+2)%3];
        int e=g.target[i]==g.target[j]?1:-1;
        int x=combine(a.target[i],s*a.target[j],cap),y=combine(b.target[j],-e*s*b.target[i],cap);
        if(!x||!y)return false;
        a.add(x);b.add(y);
        a.target[i]=x;b.target[j]=y;
        a.prune();b.prune();
        return true;
    }
    void dump(){
        cout<<"NEW "<<cost()<<"\n";
        auto put=[](int x){for(int j=0;j<D;j++)cout<<int(v[abs(x)][j])*(x<0?-1:1)<<' ';cout<<'\n';};
        for(auto& g:p){
            bool ok[N];assert(g.close(-1,ok));
            auto H=g.helpers();
            cout<<H.size()<<' '<<g.sz-D<<'\n';
            for(int z:g.target)put(z);
            for(int z:H)put(z);
        }
        cout<<flush;
    }
};
