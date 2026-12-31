// r12. Exchange two or three dependent intermediate sums in a single move.
// The only accepted repairs are full closures from the 25 fixed inputs.
#define WALK_ONLY
#include "../r11_codex/bridge.cpp"
#include <unordered_set>
static long repaired=0,smaller=0,bridged=0,flipped=0,sheared=0;
struct Joint:Walk{
    // Propose an intermediate which can be built from reachable nodes and
    // also participates in a construction for a blocked vertex.
    static bool fill_gap(Pool &a,int budget,int &visits){
        bool done[N];
        if(a.close(-1,done))return true;
        if(!budget||visits<1)return false;
        vector<int> h,want;
        for(int i=0;i<a.sz;++i)(done[i]?h:want).push_back(a.id[i]);
        shuffle(h.begin(),h.end(),rng);
        shuffle(want.begin(),want.end(),rng);
        U tab[4096]={};
        auto slot=[](U z){return (z*0x9e3779b97f4a7c15ULL)>>46;};
        for(int i=0;i<int(h.size());++i)for(int j=0;j<i;++j){
            U x=hashv[h[i]],y=hashv[h[j]];
            for(auto z:{slot(key(x+y)),slot(key(x-y))})tab[z>>6]|=1ULL<<(z&63);
        }
        unordered_set<int> tried;
        for(int y:want)for(int x:h)for(int s:{1,-1}){
            auto z=slot(key(hashv[y]+s*hashv[x]));
            if(!(tab[z>>6]>>(z&63)&1))continue;
            int t=abs(combine(y,s*x,3));
            if(!t||a.find(t)>=0||!tried.insert(t).second)continue;
            a.add(t);
            --visits;
            if(fill_gap(a,budget-1,visits))return true;
            a.drop(a.sz-1);
            if(visits<1)return false;
        }
        return false;
    }
    bool jointly(int d,bool deeper){
        auto &a=p[d];
        auto h=a.helpers();int n=h.size();
        if(n<2)return false;
        int k=(deeper&&n>=3?3:2);
        int before=a.sz;
        for(int j=0;j<k;++j)a.drop(a.find(h[j]));
        int visits=14;
        if(!fill_gap(a,2,visits))return false;
        a.prune();
        repaired++;
        smaller+=a.sz<before;
        return true;
    }
    // Multiple flip paths can yield the same signed factors and helpers.
    U tag()const{
        U t=0;
        for(int d=0;d<3;d++){
            auto &q=p[d];
            for(int i=0;i<D;i++)t=(t*11995408973635179863ULL)^key(hashv[q.id[i]]);
            for(int i=D;i<q.sz;i++){U k=key(hashv[q.id[i]]);t+=k*(k+113);}
            for(int i=0;i<R;i++)t=(t+key(hashv[abs(q.target[i])]))*0x9e3779b97f4a7c15ULL;
        }
        return t;
    }
};
int main(int argc,char **argv){
    assert(argc==4);
    int seed=stoi(argv[1]),rounds=stoi(argv[2]),secs=stoi(argv[3]);
    rng.seed(seed); for(auto &w:weights)w=rng();
    Joint start;start.init();
    for(int d=0;d<3;d++)for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)
        for(int s:{1,-1})all.push_back({d,i,j,s});
    auto t0=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    Joint best=start;
    vector<Joint> bank{start};
    unordered_set<U> visited;
    auto keep=[&](const Joint &a){
        if(a.cost()<best.cost()){
            best=a;
            cerr<<"time "<<elapsed()<<" repairs "<<repaired<<" fewer "<<smaller<<' ';
            best.save();
        }
        if(a.cost()>best.cost()+2||!visited.insert(a.tag()).second)return;
        if(bank.size()<96)bank.push_back(a);
        else bank[rng()%bank.size()]=a;
    };
    // Explore a diverse set at each restart. Temporarily accept a more
    // expensive change of basis, then enumerate all one-step moves.
    for(int r=0;r<rounds&&elapsed()<secs;r++){
        Joint a=(r%6==0?start:r%3==1?best:bank[rng()%bank.size()]);
        for(int k=0;k<12;k++){
            auto acts=a.moves();
            auto cross=a.bridges(acts);
            double cutoff=a.cost()+((k==0&&r%4!=0)?3.5:1.39);
            Joint chosen=a;
            auto tryit=[&](Joint &b){
                if(b.cost()<best.cost())keep(b);
                if(b.cost()>=cutoff) return;
                double score=b.cost()+uniform()*(k==0?2.4:1.25);
                if(visited.count(b.tag()))score+=.88;
                if(score<cutoff){cutoff=score;chosen=move(b);}
            };
            if(k==0||k==3||k==7||k==11){
                shuffle(all.begin(),all.end(),rng);
                for(auto s:all){
                    Joint b=a;
                    if(b.shear(s,3)){sheared++;tryit(b);}
                }
            }
            if(k||r%4==0){
                shuffle(acts.begin(),acts.end(),rng);
                for(auto m:acts){
                    Joint b=a;
                    if(b.flip(m,2))tryit(b);
                }
                for(auto m:cross)for(int s:{-1,1}){
                    Joint b=a;
                    if(b.cross(m,s,3))tryit(b);
                }
                for(int j=0;j<6;j++){
                    Joint b=a;
                    if(b.jointly(j%3,j>=3))tryit(b);
                }
            }
            a=move(chosen);keep(a);
            acts=a.moves();cross=a.bridges(acts);
            for(int step=0;step<130;step++){
                Joint b=a;
                int t=rng()%100;
                int cap=(rng()%4==0?2:1);
                if(t<4){
                    if(!b.jointly(rng()%3,t==0))continue;
                }else if(t<9){
                    if(!b.rotate(rng()%3,1))continue;
                }else if(t<27&&!cross.empty()){
                    if(!b.cross(cross[rng()%cross.size()],rng()%2?1:-1,cap))continue;
                }else{
                    if(acts.empty()||!b.flip(acts[rng()%acts.size()],cap))continue;
                }
                double temp=.05+(.22+.085*(r%5))*(12-k)/12.;
                if(b.cost()>a.cost()&&uniform()>exp((a.cost()-b.cost())/temp))continue;
                if(t>=9){
                    bridged+=t<27&&!cross.empty();
                    flipped+=t>=27||cross.empty();
                    acts=b.moves();cross=b.bridges(acts);
                }
                a=move(b);
                if(a.cost()<best.cost()||step%13==0)keep(a);
            }
        }
        if(r%10==0)cerr<<"round "<<r<<" cost "<<best.cost()<<" archive "<<visited.size()<<" seconds "<<elapsed()<<'\n';
    }
    cerr<<"final "<<best.cost()<<" flips "<<flipped<<" bridges "<<bridged<<" shear tests "<<sheared<<" repaired "<<repaired<<" smaller "<<smaller<<" seconds "<<elapsed()<<'\n';
}
