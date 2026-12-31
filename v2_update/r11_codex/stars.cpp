// A star is I+v e_i^T or I+e_i v^T with v_i=0. Its inverse
// is I-v e_i^T or I-e_i v^T. Keep all temporary additions for the
// entire star, then choose the surviving helpers, in a random order.
#define WALK_ONLY
#include "bridge.cpp"
struct Group{
    Shear acts[4];int size=0;
};
vector<Group> groups;
bool apply_group(Walk &a,const Group &g){
    int d=g.acts[0].d;
    int prev=(d+2)%3;
    for(int t=0;t<g.size;t++){
        Shear m=g.acts[t];
        auto [label,i,j,s]=m;
        for(int l:{d,prev}){
            auto &p=a.p[l];
            for(int k=0;k<5;k++){
                int x=l==d?ix(d,i,k):ix(l,k,j),y=l==d?ix(d,j,k):ix(l,k,i);
                int z=combine(a.base[l][x],(l==d?s:-s)*a.base[l][y],3);
                if(!z)return false;
                a.base[l][x]=z; p.add(z);
                Walk::swap_nodes(p,x,p.find(z));
            }
        }
        a.hist.push_back(m);
    }
    a.p[d].prune();a.p[prev].prune();return true;
}
int main(int argc,char **argv){
    int seed=atoi(argv[1]),seconds=atoi(argv[2]);
    rng.seed(seed); for(auto&w:weights)w=rng();
    for(int d=0;d<3;d++)for(int i=0;i<5;i++)for(int style:{0,1})for(int n=1;n<81;n++){
        Group g;int code=n;
        for(int j=0;j<5;j++)if(j!=i){
            int s=code%3;code/=3;
            if(s)g.acts[g.size++]={d,style?j:i,style?i:j,s==1?1:-1};
        }
        if(g.size>1||!style)groups.push_back(g);
    }
    Walk start;start.init();
    cerr<<"seed "<<seed<<" start "<<start.cost()<<" groups "<<groups.size()<<'\n';
    auto t0=chrono::steady_clock::now();
    auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    Walk best=start,last=start;
    int changes=0,combined=0;
    auto inspect=[&](const Walk &z){
        if(z.cost()<best.cost()){
            best=z;
            cerr<<"t "<<elapsed()<<" compound "<<combined<<' ';
            best.save();
        }
    };
    for(int r=0;r<150&&elapsed()<seconds;r++){
        Walk a=r%5==0?start:r%2==1?best:last;
        // Sample one valley separated from the current solution by a
        // multi-row basis change. Tabu the immediate reverse via the restart.
        int horizon=(r%5==0?5:3);
        for(int step=0;step<horizon;step++){
            double excess=step==0?(r%3==1?.91:2.96):.97;
            double top=a.cost()+excess;
            Walk next=a;
            int picked=0;
            shuffle(groups.begin(),groups.end(),rng);
            for(auto g:groups){
                if(g.size>=2 && r && step && rng()%3)continue;
                shuffle(g.acts,g.acts+g.size,rng);
                Walk tmp=a;
                if(!apply_group(tmp,g))continue;
                inspect(tmp);
                double y=tmp.cost()+uniform()*(step==0?1.64:.94);
                if(y<top){top=y;next=move(tmp);picked=g.size;}
            }
            if(picked){changes++;combined+=picked>1;}
            a=move(next);
            auto m=a.moves();
            auto h=a.bridges(m);
            for(int j=0;j<1550;j++){
                double temp=.06+(.27+.16*(r%4))*(1-j/1550.);
                Walk b=a;
                double q=uniform();
                if(q<.11){
                    if(!b.rotate(rng()%3,1))continue;
                }else if(q<.24&&!h.empty()){
                    if(!b.cross(h[rng()%h.size()],rng()%2?1:-1,2))continue;
                }else{
                    if(m.empty()||!b.flip(m[rng()%m.size()],(rng()%5==0)?2:1))continue;
                }
                if(b.cost()>a.cost()&&uniform()>exp((a.cost()-b.cost())/temp))continue;
                if(q>=.11){m=b.moves();h=b.bridges(m);}
                a=move(b);inspect(a);
            }
        }
        last=a;
        if(r%10==0)cerr<<"round "<<r<<" best "<<best.cost()<<" local "<<a.cost()<<" compound "<<combined<<" seconds "<<elapsed()<<'\n';
    }
    cerr<<"final "<<best.cost()<<" compound "<<combined<<" changes "<<changes<<" seconds "<<elapsed()<<'\n';
}
