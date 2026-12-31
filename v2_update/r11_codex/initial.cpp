// Alternate between coordinated basis descent and short runs of signed rank-one flips.
#define COMPONENTS_ONLY
#include "basis.cpp"
int main(int argc,char**argv){
    int seed=stoi(argv[1]),rounds=stoi(argv[2]);
    rng.seed(seed);for(auto&w:weights)w=rng();
    Space start;start.init();cerr<<"start "<<start.cost()<<" seed "<<seed<<'\n';
    for(int d=0;d<3;d++)for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)for(int s:{1,-1})all.push_back({d,i,j,s});
    Space best=start,local=start;
    auto t0=chrono::steady_clock::now();
    auto check=[&](Space const& a){
        if(a.cost()<best.cost()){
            best=a;
            best.save();
        }
    };
    int nchange=0;
    for(int r=0;r<rounds;r++){
        Space a=r%5==0?start:(r%2?best:local);
        int horizon=r%3==1?3:2;
        auto moves=a.moves();
        for(int step=0;step<1150;step++){
            double hot=(1150-step)/1150.;
            double temp=0.08+(0.23+0.14*((r+seed)%4))*hot*hot;
            if(step==150 || step==580 || step==1030){
                for(int trial=0;trial<horizon;trial++){
                    Space b=a;int c=a.cost();
                    shuffle(all.begin(),all.end(),rng);
                    int slack=step==150 && trial==0 && r%3!=1?2:0;
                    double gain=-slack-0.001;
                    for(auto m:all){
                        Space u=a;
                        if(!u.shear(m,2))continue;
                        double q=c-u.cost()+uniform()*(step==150?1.5:0.97);
                        if(q>gain){gain=q;b=move(u);}
                    }
                    check(b);
                    if(b.hist.size()==a.hist.size())break;
                    a=move(b);nchange++;
                }
            }
            double u=uniform();
            Space b=a;
            if(u<.025){
                if(!b.shear(all[rng()%120],2))continue;
            }else if(u<.20){if(!b.p[rng()%3].patch())continue;}
            else if(!b.flip(moves[rng()%moves.size()],step%9==2?2:1))continue;
            if(b.cost()>a.cost()&&uniform()>exp((a.cost()-b.cost())/temp))continue;
            if(u>=.20)moves=b.moves();
            a=move(b);
            check(a);
        }
        local=a;
        auto elapsed=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        if(r%10==0)cerr<<"round "<<r<<" best "<<best.cost()<<" local "<<local.cost()<<" changes "<<nchange<<" sec "<<elapsed<<"\n";
        if(elapsed>=80)break;
    }
    cerr<<"final "<<best.cost()<<"\n";
}
