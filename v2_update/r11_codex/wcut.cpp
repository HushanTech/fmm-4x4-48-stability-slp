// Search a transposed 16->48 W circuit. The 16 inputs and 38 other
// distinct targets are fixed. Exchange helpers via two pairs with the
// same signed sum. For each tight pool try a 16-register factorization.
#include <bits/stdc++.h>
using namespace std;
using V=uint64_t;
using M=__uint128_t;
mt19937_64 rng;
int bounded(int n){return rng()%n;}
V canon(V x){return min(x,-x);}
M bit(int j){return M(1)<<j;}
int pop(M x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int low(M x){return V(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
constexpr int N=88;
V input(){
    V x=0;
    for(int i=0;i<16;i++){int n;cin>>n;assert(cin&&abs(n)<=3);x+=V(n)<<(4*i);}
    return canon(x);
}
int digit(V x){return int((x+8)&15)-8;}
bool ok(V x){
    if(!x)return false;
    for(int i=0;i<16;i++){int c=digit(x);if(abs(c)>3)return false;x=(x-c)>>4;}
    return true;
}
void write(V x){
    for(int i=0;i<16;i++){
        int c=digit(x);
        cout<<c<<(i==15?'\n':' ');x=(x-c)>>4;
    }
}
struct Pair{int i,j;};
struct Pool{
    V a[N];
    int n=0;
    M targets=0;
    static constexpr M E=65535;
    vector<M> triples;
    int find(V z)const{for(int i=0;i<n;i++)if(a[i]==z)return i;return -1;}
    void push(V z){
        z=canon(z);assert(z&&n<N&&find(z)<0);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            if(canon(a[i]+a[j])==z||canon(a[i]-a[j])==z)
                triples.push_back(bit(i)|bit(j)|bit(n));
        a[n++]=z;
    }
    M all()const{return bit(n)-1;}
    M close(M have,M allowed)const{
        M miss=allowed&~have;
        while(miss){
            M prev=miss;
            for(M e:triples){
                M u=e&~have;
                if((u&miss)&&!(u&(u-1))){have|=u;miss^=u;}
            }
            if(miss==prev)break;
        }
        return have;
    }
    void drop(int i){
        assert(i>=54&&i<n);
        M v=bit(i),last=bit(n-1);int u=0;
        for(M e:triples)if(!(e&v))triples[u++]=(e&last)?e^last^v:e;
        triples.resize(u);a[i]=a[--n];
    }
    void show(M nodes)const{
        cout<<pop(nodes)<<'\n';
        for(int j=0;j<n;j++)if(nodes&bit(j))write(a[j]);
    }
    void found(M first,M boundary,M second)const{
        assert(pop(boundary)==16 && (first&second)==boundary);
        assert(close(E,first)==first && close(boundary,second)==second);
        assert(!(targets&~second));
        cerr<<"found "<<pop(first)-16<<" + "<<pop(second)-16+32<<'\n';
        show(first); show(boundary); show(second); cout<<flush;
        exit(0);
    }
    void select(M first,M ban,M cand,int count)const{
        if(!count){
            if(close(first^ban,all()^ban)==(all()^ban))
                found(first,first^ban,all()^ban);
            return;
        }
        while(pop(cand)>=count){
            M x=cand&-cand;
            select(first,ban|x,cand^x,count-1);
            cand^=x;
        }
    }
    // Carry all required leaves. If removing an individual precomputation
    // already disconnects a target, it cannot be omitted at this boundary.
    void test(M first)const{
        M free=first&~targets, cand=0;
        int count=pop(first)-16;
        while(free){
            M x=free&-free;free^=x;
            if(!(targets&~close(first^x,all()^x)))cand|=x;
            if(pop(free|cand)<count)return;
        }
        if(pop(cand)>=count)select(first,0,cand,count);
    }
    void cuts(int depth)const{
        if(n>73)return;
        vector<M> layer{E};
        for(int q=1;q<=depth;q++){
            vector<M> child;
            for(M h:layer){
                M possible=0;
                for(M e:triples){
                    M v=e&~h;if(v&&!(v&(v-1)))possible|=v;
                }
                for(M u=possible;u;u&=u-1)child.push_back(h|(u&-u));
            }
            if(child.empty())return;
            sort(child.begin(),child.end());child.erase(unique(child.begin(),child.end()),child.end());
            for(M y:child)test(y);
            if(child.size()>130)break;
            swap(child,layer);
        }
    }
    bool update(bool heat){
        int k=54+bounded(n-54);
        M ban=bit(k);
        M src=close(E,all()^ban), blocked=all()^ban^src;
        if(!blocked){drop(k);return true;}
        // Fast fingerprint sieve for a replacement that is a sum of two
        // already reached vertices and unlocks a blocked vertex.
        V table[2048]={};
        auto key=[](V v){return (v*0x9e3779b97f4a7c15ull)>>47;};
        int s[N],m[N],u=0,o=0;
        for(int i=0;i<n;i++){
            if(src&bit(i))s[u++]=i;else if(i!=k)m[o++]=i;
        }
        for(int i=0;i<u;i++)for(int j=0;j<i;j++){
            V x=a[s[i]],y=a[s[j]];
            for(V z:{canon(x+y),canon(x-y)}){
                int h=key(z);table[h>>6]|=V(1)<<(h&63);
            }
        }
        shuffle(m,m+o,rng);shuffle(s,s+u,rng);
        for(int i=0;i<o;i++)for(int j=0;j<u;j++)for(int sign:{1,-1}){
            V z=canon(a[m[i]]+sign*a[s[j]]);
            int h=key(z);
            if(!(table[h>>6]>>(h&63)&1)||find(z)>=0||!ok(z))continue;
            push(z);
            if(close(E,all()^ban)==(all()^ban)){drop(k);return true;}
            drop(n-1);
        }
        if(heat && n<75){
            int i=bounded(n),j=bounded(n);
            V z=canon((rng()&1)?a[i]+a[j]:a[i]-a[j]);
            if(i!=j&&ok(z)&&find(z)<0){push(z);return true;}
        }
        return false;
    }
};
int main(int argc,char** argv){
    assert(argc==3);
    rng.seed(atoi(argv[1])); int sec=atoi(argv[2]);
    int count;cin>>count; vector<Pool> base(count);
    for(auto &p:base){
        int n;cin>>n;
        for(int j=0;j<n;j++)p.push(input());
        for(int j=0;j<48;j++){
            int i=p.find(input());assert(i>=0);p.targets|=bit(i);
        }
        assert((p.targets|p.E)==bit(54)-1);
        assert(p.close(p.E,p.all())==p.all());
        p.cuts(9);
    }
    auto begin=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
    int visits=0,updates=0;
    unordered_set<V> seen;
    for(int r=0;elapsed()<sec&&r<6000;r++){
        Pool p=base[bounded(count)];
        for(int step=0;step<420;step++){
            if(!p.update(step%23==0))continue;
            updates++;
            if(p.n>73)continue;
            V tag=0;
            for(int i=54;i<p.n;i++)tag^=p.a[i]*0x27d4eb2f165667c5ull;
            if(seen.insert(tag).second){
                visits++;
                p.cuts(4);
            }
        }
    }
    cerr<<"completed updates "<<updates<<" tight pools tested "<<visits<<" seconds "<<elapsed()<<'\n';
}
