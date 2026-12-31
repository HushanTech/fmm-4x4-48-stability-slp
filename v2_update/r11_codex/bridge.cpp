// On a shared g_i = e g_j, search a_i + s a_j = h a_k.
// Add t*b_k and e*s*t*b_k to b_i and b_j, subtract t*h*g_i
// from g_k. The two tensor increments sum to zero. These moves
// bypass the intermediate decomposition of a chain of three flips.
#include "fast.cpp"
#include <deque>
struct Bridge { int g,a,i,j,k,e,s,h; };
struct Walk:Space{
    vector<Bridge> bridges(const vector<Move>& actions)const{
        vector<Bridge> res;
        for(auto [g,i,j,s]:actions)if(i<j)for(int off:{1,2}){
            int a=(g+off)%3;
            auto &x=p[a].target;
            int z=combine(x[i],s*x[j],4);
            if(!z)continue;
            int e=p[g].target[i]==p[g].target[j]?1:-1;
            for(int k=0;k<R;k++)if(abs(x[k])==abs(z) && k!=i && k!=j)
                res.push_back({g,a,i,j,k,e,s,x[k]==z?1:-1});
        }
        return res;
    }
    bool cross(Bridge m,int t,int cap){
        auto [g,a,i,j,k,e,s,h]=m;
        Pool &b=p[3-g-a],&u=p[g];
        int x=combine(b.target[i],t*b.target[k],cap);
        int y=combine(b.target[j],e*s*t*b.target[k],cap);
        int z=combine(u.target[k],-t*h*u.target[i],cap);
        if(!x||!y||!z)return false;
        b.add(x); b.add(y); u.add(z);
        b.target[i]=x; b.target[j]=y; u.target[k]=z;
        b.prune(); u.prune();
        return true;
    }
    // Simultaneous replacement in one side. Exchange an old helper for
    // the first reachable alternative, then try to delete a second one.
    bool rotate(int d,int times){
        bool changed=false;
        for(int i=0;i<times;i++)changed|=p[d].patch();
        return changed;
    }
    int diversity()const{
        int pairs=0;
        for(auto &side:p){
            int counts[128]={},next[R];
            for(int i=0;i<R;i++){
                int t=abs(side.target[i]),h=t&127;
                for(int j=counts[h];j;j=next[j-1])pairs+=abs(side.target[j-1])==t;
                next[i]=counts[h];counts[h]=i+1;
            }
        }
        return pairs;
    }
};
#ifndef WALK_ONLY
int main(int argc,char **argv){
    assert(argc==4);
    int seed=stoi(argv[1]),rounds=stoi(argv[2]),secs=stoi(argv[3]);
    rng.seed(seed); for(auto &w:weights)w=rng();
    Walk start;start.init();
    cerr<<"seed "<<seed<<" start "<<start.cost()<<" pairs "<<start.diversity()<<" bridges "<<start.bridges(start.moves()).size()<<'\n';
    for(int d=0;d<3;d++)for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)
        for(int s:{1,-1})all.push_back({d,i,j,s});
    auto t0=chrono::steady_clock::now();
    auto seconds=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    int nc=0,nf=0,ns=0,ng=0;
    Walk best=start,carry=start;
    vector<Walk> archive{start};
    auto retain=[&](const Walk &b){
        if(b.cost()<best.cost()){
            best=b;
            cerr<<"time "<<seconds()<<" crosses "<<nc<<" flips "<<nf<<" basis "<<ns<<" ";
            best.save();
        }
        if(b.cost()<=best.cost()+1){
            ++ng;
            if(archive.size()<24)archive.push_back(b);
            else archive[rng()%archive.size()]=b;
        }
    };
    for(int r=0;r<rounds&&seconds()<secs;r++){
        Walk a=r%9==0?start:r%4==0?carry:r%2==0?best:archive[rng()%archive.size()];
        double bias=(r%4)*.072;
        auto m=a.moves();auto h=a.bridges(m);
        assert(!m.empty());
        int np=a.diversity();
        double hot=.2+.13*((seed+2*r)%5);
        for(int j=0;j<2200;j++){
            double phase=1.-j/2200.,temp=.065+phase*phase*hot;
            if(j==220 || j==1300 || j==2110){
                // Evaluate both coupled shears and the three-term identities
                // for a local descent with randomized tie-breaking.
                int rep=(j==220?2:1);
                while(rep--){
                    Walk next=a;
                    double record=a.cost()+(j==220?1.85:.62);
                    auto choose=[&](Walk &u){
                        double q=u.cost()+uniform()*.62;
                        if(q<record){record=q;next=move(u);}
                    };
                    for(auto path:h)for(int t:{-1,1}){
                        Walk u=a;
                        if(u.cross(path,t,2))choose(u);
                    }
                    shuffle(all.begin(),all.end(),rng);
                    for(auto s:all){
                        Walk u=a;
                        if(u.shear(s,2))choose(u);
                    }
                    a=move(next);
                    m=a.moves();h=a.bridges(m);np=a.diversity();
                    retain(a);
                }
            }
            Walk b=a;double q=uniform();
            int type=(q<.008)?0:(q<.118)?1:(!h.empty()&&q<.36)?2:3;
            int cap=uniform()<(r%3==0?.65:.17)?2:1;
            if(type==0){
                if(!b.shear(all[rng()%120],2))continue;
            }else if(type==1){
                if(!b.rotate(rng()%3,1+(j%7==0)))continue;
            }else if(type==2){
                if(!b.cross(h[rng()%h.size()],(rng()&1)?1:-1,cap))continue;
            }else{
                if(m.empty()||!b.flip(m[rng()%m.size()],cap))continue;
                if(q>.94){
                    auto ab=b.moves();
                    if(!ab.empty())b.flip(ab[rng()%ab.size()],2);
                }
            }
            int dp=type>=2?b.diversity():np;
            double delta=b.cost()-a.cost()-bias*phase*(dp-np);
            if(b.cost()>best.cost()+10 || (delta>0 && uniform()>exp(-delta/temp)))continue;
            if(type>=2){m=b.moves();h=b.bridges(m);}
            nc+=type==2;nf+=type==3;ns+=type==0;np=dp;
            a=move(b);
            if(a.cost()<best.cost()||j%89==0)retain(a);
        }
        carry=a;
        if(r%15==0)cerr<<"round "<<r<<" best "<<best.cost()<<" end "<<a.cost()<<" bridges "<<nc<<" archive "<<ng<<" seconds "<<seconds()<<"\n";
    }
    cerr<<"final "<<best.cost()<<" bridges "<<nc<<" flips "<<nf<<" seconds "<<seconds()<<'\n';
}

#endif
