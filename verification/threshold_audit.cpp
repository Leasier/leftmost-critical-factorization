#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <vector>

using W = std::vector<int>;

static int per(const W& w) {
    int n=w.size(); for(int d=1;d<=n;++d){int i=0;for(;i+d<n&&w[i]==w[i+d];++i);if(i+d==n)return d;}abort();
}
static int local(const W&w,int c){int n=w.size();for(int d=1;d<=n;++d){int i=std::max(0,c-d), end=std::min(c,n-d);while(i<end&&w[i]==w[i+d])++i;if(i==end)return d;}abort();}
static int z(const W&w,int s){int i=0;while(s+i<(int)w.size()&&w[i]==w[s+i])++i;return i;}
static int unbordered(const W&w,int s,int d){for(int b=1;b<d;++b){int j=0;while(j<b&&w[s+j]==w[s+d-b+j])++j;if(j==b)return false;}return true;}
static int cyclic_f(const W&w,int s,int d){for(int t=1;t<d;++t){bool un=true;for(int b=1;b<d;++b){int j=0;while(j<b&&w[s+(t+j)%d]==w[s+(t+d-b+j)%d])++j;if(j==b){un=false;break;}}if(un)return t;}return -1;}
static int extend(const W&w,int x,int d){while(x+d<(int)w.size()&&w[x]==w[x+d])++x;return x;}
static int bucket(int d){int s=1,j=0;while(s*2<=d){s*=2;j+=2;}return j+(2*d>=3*s);}
struct Rec {int a=0,G=0,f=0;};
struct Event {int x,d,H,N;bool hit;};
struct Stats {long long count=0, internal=0,hit=0, near=0,nearwitha=0,pend=0;int maxdepth=0,maxcache=0;double maxweight=0;};
static Stats stats;
static void fail(const char* msg,const W&w,int x=0,int d=0,int h=0){std::cerr<<"FAIL "<<msg<<" n="<<w.size()<<" x="<<x<<" d="<<d<<" h="<<h<<" w=";for(int v:w)std::cerr<<v<<",";std::cerr<<"\n";abort();}

static void check(const W&w, bool all_internal = false){
    ++stats.count;int n=w.size(),p=per(w);if(p==1)return;
    std::vector<int> mu(n+1,0);for(int i=0;i<=n;++i)mu[i]=local(w,i);
    int ans=0;while(mu[ans]!=p)++ans;
    int k=0;for(int s=1;s<p;++s)k=std::max(k,z(w,s));
    if(k>=ans||ans>=p)fail("k or CFT",w,ans,k,p);
    std::vector<Rec> stack,cache(2*32);std::vector<Event> ev;
    int c=k+1;long long weights=0;
    while(true){
        int d=mu[c];
        while(!stack.empty()&&stack.back().a<=d){auto r=stack.back();stack.pop_back();int t=cyclic_f(w,r.G,r.a);if(c-r.G!=t)fail("pop f mismatch",w,c,r.a,r.G);cache[bucket(r.a)]={r.a,r.G,t};}
        if(d==p){if(c!=ans)fail("wrong answer",w,c,d,ans);break;}
        if(!(d<=c&&c+d<=n&&c<ans))fail("not internal",w,c,d);
        ++stats.internal;weights+=d;
        int H=extend(w,c,d);if(H+d==n)fail("hit end",w,c,d,H);
        int start=c;
        if(d==1){c=H+1;continue;}
        int f=cyclic_f(w,H,d);if(!(0<f&&f<d))fail("f missing",w,c,d,H);
        int N=H+1;while(N<=n&&mu[N]<d)++N;
        if(N!=H+f)fail("intrinsic",w,c,d,H);
        if(mu[N]<2*d)fail("doubling",w,N,d,mu[N]);
        for(int t=H+1;t<N;++t)if(mu[t]>1&&2*mu[t]>=d)fail("gap in tail",w,t,d,mu[t]);
        auto rec=cache[bucket(d)];bool hit=rec.a==d&&std::equal(w.begin()+rec.G,w.begin()+rec.G+d,w.begin()+H);
        if(hit){++stats.hit;if(rec.f!=f)fail("cached f incorrect",w,c,d,H);c=H+rec.f;}
        else{if(!stack.empty()&&2*d>=stack.back().a)fail("stack not half",w,c,d,stack.back().a);stack.push_back({d,H,0});c=H+1;}
        ev.push_back({start,d,H,N,hit});
        stats.maxdepth=std::max(stats.maxdepth,(int)stack.size());
        int cc=0;for(auto a:cache)if(a.a)++cc;stats.maxcache=std::max(cc,stats.maxcache);
        if(c>ans)fail("overskip",w,c,d,ans);
        for(int i=start;i<c;++i)if(mu[i]==p)fail("skips critical",w,i,d);
    }
    for(size_t i=0;i<ev.size();++i){auto v=ev[i];size_t j=i+1;while(j<ev.size()&&ev[j].x<v.N)++j;
        if(j==ev.size()) {if(v.N!=ans)fail("missing N",w,v.N,v.d,ans);continue;}
        auto e=ev[j];if(e.x!=v.N)fail("skipped N",w,v.N,e.d,e.x);
        if(3*e.d>=7*v.d)continue;
        ++stats.near;
        bool got=false;
        for(size_t l=j+1;l<ev.size()&&ev[l].x<e.N;++l){auto h=ev[l];if(h.d==v.d){
            if(got||!h.hit||h.N!=e.N||!std::equal(w.begin()+v.H,w.begin()+v.H+v.d,w.begin()+h.H))fail("bad near doubling hit",w,h.x,h.d,e.N);
            got=true;++stats.nearwitha;
        }else if(3*h.d>=2*v.d)fail("bad near doubling tail",w,h.x,h.d,v.d);}
    }
    if(all_internal){for(int x=1;x<ans;++x){int d=mu[x];if(d<=1||d>x||x+d>n)continue;int H=extend(w,x,d);int N=H+cyclic_f(w,H,d);if(H+d==n)fail("internal extends end before ans",w,x,d);if(!(N>x&&N<=ans&&mu[N]>=2*d))fail("intrinsic general",w,N,d,mu[N]);}}
    stats.maxweight=std::max(stats.maxweight,double(weights)/n);
}

static W cat(std::initializer_list<W> parts){W out;for(auto &part:parts)out.insert(out.end(),part.begin(),part.end());return out;}
static void rgs(W& w,int n,int m){if((int)w.size()==n){check(w);return;}for(int x=0;x<=m+1;++x){w.push_back(x);rgs(w,n,std::max(m,x));w.pop_back();}}
#ifndef THRESHOLD_AUDIT_NO_MAIN
int main(){
    W w;
    for(int n=1;n<=11;++n){rgs(w,n,-1);std::cout<<"RGS n="<<n<<" total="<<stats.count<<" events="<<stats.internal<<" hits="<<stats.hit<<" near="<<stats.near<<" with a="<<stats.nearwitha<<" stack="<<stats.maxdepth<<" cache="<<stats.maxcache<<" maxweight/n="<<stats.maxweight<<std::endl;}
    W a={0},b={1};for(int i=0;i<7;++i){W dd={2+i},sep={100};W aa=cat({a,dd,a}),bb=cat({b,a,dd,a,b}),ww=cat({aa,bb,aa});a=aa;b=bb;W W_i=cat({sep,ww,sep,a,sep});check(W_i);std::cout<<"Kos family n="<<W_i.size()<<" stack="<<stats.maxdepth<<" cache="<<stats.maxcache<<" hits="<<stats.hit<<" near="<<stats.near<<" with a="<<stats.nearwitha<<std::endl;}
    std::mt19937 rng(20261201);for(int i=0;i<15000;++i){int n=1+(rng()%250),sigma=2+rng()%10;W u(n);for(int& x:u)x=rng()%sigma;if(i%3==0){int d=1+rng()%n;for(int j=d;j<n;++j)u[j]=u[j%d];for(int r=0;r<1+(i%5);++r)u[rng()%n]=rng()%sigma;}check(u,i%20==0);}
    for(int trial=0;trial<10000;++trial){int a_len=4+rng()%45,b_len=1+rng()%((a_len-1)/3),sigma=2+rng()%5;W A(a_len),B(b_len);do{for(int& x:A)x=rng()%sigma;}while(!unbordered(A,0,a_len));for(int& x:B)x=rng()%sigma;W U=cat({A,A,B});int D=U.size(),L=D+a_len-1;W text;int length=(3+rng()%3)*D+rng()%D;for(int j=0;j<length;++j)text.push_back(U[j%D]);W prefix(text.begin(),text.begin()+L);W test=cat({W{100},text,W{100},prefix,W{100}});check(test,trial%10==0);}
    std::cout<<"PASS count="<<stats.count<<" events="<<stats.internal<<" hits="<<stats.hit<<" near="<<stats.near<<" near with a="<<stats.nearwitha<<" stack="<<stats.maxdepth<<" cache="<<stats.maxcache<<" maxweight/n="<<stats.maxweight<<std::endl;
}
#endif
