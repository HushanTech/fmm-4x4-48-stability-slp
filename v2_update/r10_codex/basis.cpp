// All vectors stay in the r09 coordinate frame until export.
// Transvections act on the input basis, not on all 93 target vectors.
#include "work/pool.hpp"
#include <map>
#include <numeric>
struct Shear{int d,i,j,s;};
int ix(int d,int i,int j){return d==2?j*5+i:i*5+j;}
struct Space:State{
    int base[3][25];
    vector<Shear> hist;
    void init(){
        for(int d=0;d<3;d++){
            Pool &q=p[d]; int n;cin>>n;
            for(int i=0;i<D;i++){Row e{};e[i]=1; q.add(base[d][i]=intern(e));}
            for(int i=0;i<R+n;i++){
                Row r{};for(int j=0;j<D;j++){int a;cin>>a;assert(cin&&abs(a)<10);r[j]=a;}
                int t=intern(r); q.add(t); if(i<R)q.target[i]=t;
            }
            bool ok[N];assert(q.close(-1,ok));
            q.prune();
        }
    }
    static void swap_nodes(Pool& q,int i,int j){
        swap(q.id[i],q.id[j]);
        auto f=[&](int a){return a==i?j:a==j?i:a;};
        for(auto &e:q.edges){e.a=f(e.a); e.b=f(e.b); e.c=f(e.c);}
    }
    bool shear(Shear m,int cap=3){
        auto [d,i,j,s]=m;
        for(int side=0;side<2;side++){
            int l=side?(d+2)%3:d;
            Pool &q=p[l];
            for(int k=0;k<5;k++){
                int a=side?ix(l,k,j):ix(l,i,k),b=side?ix(l,k,i):ix(l,j,k);
                int t=combine(base[l][a],(side?-s:s)*base[l][b],cap);
                if(!t)return false;
                base[l][a]=t; q.add(t);
                swap_nodes(q,a,q.find(t));
            }
            q.prune();
        }
        hist.push_back(m); return true;
    }
    int tocoord(int d,int z)const{
        array<int,25> r{};
        for(int k=0;k<25;k++)r[k]=v[abs(z)][k]*(z<0?-1:1);
        for(auto m:hist)for(int k=0;k<5;k++){
            auto [l,i,j,s]=m;
            if(d==l)r[ix(d,j,k)]-=s*r[ix(d,i,k)];
            if(d==(l+2)%3)r[ix(d,k,i)]+=s*r[ix(d,k,j)];
        }
        Row out{}; for(int k=0;k<25;k++){assert(abs(r[k])<=16);out[k]=r[k];}
        return intern(out);
    }
    void save()const{
        State z;
        for(int d=0;d<3;d++){
            auto &q=z.p[d];
            for(int i=0;i<p[d].sz;i++)q.add(tocoord(d,p[d].id[i]));
            for(int i=0;i<R;i++)q.target[i]=tocoord(d,p[d].target[i]);
        }
        assert(z.cost()==cost());z.dump();
        cerr<<"Saved "<<cost()<<" stages ";for(auto &q:p)cerr<<q.sz-D<<" ";
        cerr<<"changes";for(auto [d,i,j,s]:hist)cerr<<" "<<d<<i<<j<<(s==1?'+':'-');cerr<<"\n";
    }
};
vector<Shear> all;
Space inspect(Space const& base){
    map<int,int> scores;Space best=base;
    for(auto m:all){
        Space u=base;
        if(!u.shear(m))continue;
        ++scores[u.cost()];
        if(u.cost()<=base.cost()+2)cerr<<m.d<<" "<<m.i<<" "<<m.j<<" "<<m.s<<" => "<<u.cost()<<'\n';
        if(u.cost()<best.cost()){best=u;best.save();}
    }
    for(auto [c,n]:scores)cerr<<c<<":"<<n<<" "; cerr<<'\n';
    return best;
}
#ifndef COMPONENTS_ONLY
int main(int argc,char**argv){
    rng.seed(stoull(argv[1]));for(auto&w:weights)w=rng();
    Space start;start.init();cerr<<"start "<<start.cost()<<'\n';
    for(int d=0;d<3;d++)for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)for(int s:{1,-1})all.push_back({d,i,j,s});
    Space best=inspect(start);
    int n=stoi(argv[2]);auto t0=chrono::steady_clock::now();
    int nshear=0;
    for(int round=0;round<n;round++){
        Space a=round%2?start:best;
        auto moves=a.moves();
        for(int it=0;it<1600;it++){
            double u=uniform();
            Space b=a;
            if(u<.08){
                if(!b.shear(all[rng()%120],2))continue;
            }else if(u<.20){if(!b.p[rng()%3].patch())continue;}
            else if(!b.flip(moves[rng()%moves.size()],it%13==2?2:1))continue;
            double temp=.075+(.47+.12*(round%3))*(1-it/1600.);
            if(b.cost()>best.cost()+10|| (b.cost()>a.cost()&&uniform()>exp((a.cost()-b.cost())/temp)))continue;
            if(u>=.20)moves=b.moves();
            nshear+=u<.08;
            a=move(b);
            if(a.cost()<best.cost()){best=a;best.save();}
        }
        if(round%16==0)cerr<<"round "<<round<<" "<<a.cost()<<" accepted shears "<<nshear<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"\n";
        if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>=48)break;
    }
    cerr<<"final "<<best.cost()<<" accepted shears "<<nshear<<'\n';
}
#endif
