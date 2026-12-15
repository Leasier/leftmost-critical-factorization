#define THRESHOLD_AUDIT_NO_MAIN
#include "threshold_audit.cpp"
#include <array>

// The mathematical algorithm uses GS to enumerate the short-window
// occurrences and bit-packs the metadata. Here we deliberately use slow
// definition-level oracles for independent checking. The persistent
// pending/target metadata are actually bit-packed; oracle arrays and
// candidate enumerations are separate checking instrumentation.
struct Band {int L, j, t, width, lo, hi, id;};
static Band band_for(int a){int L=1,j=0;while(2*L<=a){L*=2;++j;}int width=std::max(1,L/8),t=(a-L)/width;return {L,j,t,width,L+t*width,std::min(2*L,L+(t+1)*width),8*j+t};}
static Band band_id(int id){int j=id/8,t=id%8,L=1<<j,width=std::max(1,L/8);return {L,j,t,width,L+t*width,std::min(2*L,L+(t+1)*width),id};}
static std::vector<std::pair<int,int>> candidates(const W& w, Band B, int cell){
    int F=cell*B.L,n=w.size(),l=std::max(0,F-4*B.L),r=std::min(n,F+3*B.L),h=B.width;
    std::vector<std::pair<int,int>> out;
    if(B.lo>=B.hi)return out;
    auto report=[&](int s,int d){int u=s,v=s+h;while(u>l&&w[u-1]==w[u-1+d])--u;while(v+d<r&&w[v]==w[v+d])++v;if(F<=v&&v<F+B.L&&v-u>=d)out.emplace_back(d,v);};
    auto maximal=[&](int from,int to,int g){while(from>l&&w[from-1]==w[from-1+g])--from;while(to<r&&w[to]==w[to-g])++to;return std::pair{from,to};};
    for(int s=l;s+h<=r;s+=h){
        std::vector<int> occ;
        for(int d=B.lo;d<B.hi&&s+d+h<=r;++d)if(std::equal(w.begin()+s,w.begin()+s+h,w.begin()+s+d))occ.push_back(d);
        if(occ.empty())continue;
        if(occ.size()==1){report(s,occ.front());continue;}
        int g=occ[1]-occ[0];for(size_t j=2;j<occ.size();++j)if(occ[j]-occ[j-1]!=g)fail("AP occurrence",w,s,B.lo,B.hi);
        auto [l0,r0]=maximal(s,s+h,g);auto [l1,r1]=maximal(s+occ.front(),s+occ.back()+h,g);
        int aa=r1-r0,bb=l1-l0;if(aa>bb)std::swap(aa,bb);
        if(std::binary_search(occ.begin(),occ.end(),aa))report(s,aa);
        if(aa!=bb&&std::binary_search(occ.begin(),occ.end(),bb))report(s,bb);
    }
    if(out.size()>112)fail("candidate count bound",w,cell,B.lo,out.size());
    return out;
}
static int rank_pair(const W& w,int a,int H){auto B=band_for(a);auto cs=candidates(w,B,H/B.L);auto it=std::find(cs.begin(),cs.end(),std::pair{a,H});return it==cs.end()?-1:int(it-cs.begin());}
static std::pair<int,int> decode(const W&w,Band B,int cell,int rank){auto cs=candidates(w,B,cell);if(rank<0||rank>=(int)cs.size())fail("decode rank invalid",w,cell,B.lo,rank);return cs[rank];}

struct Pending {int rank=-1, mod=0;};
struct Target {int rank=-1, delta=0, r=0;};
// 9-bit pending field (rank+1:7, cellmod:2); 21-bit target field
// (rank+1:7, delta:3, quantized jump:11). Fixed capacity supports int-indexed
// test words; the proof gives the general O(log n)-bit sizing.
struct Packed {
    std::array<uint64_t,128> words{};
    uint32_t get(int id) const {return (words[id/2]>>((id%2)*32))&UINT64_C(0xffffffff);}
    void put(int id,uint32_t x){int sh=(id%2)*32;uint64_t mask=UINT64_C(0xffffffff)<<sh;words[id/2]=(words[id/2]&~mask)|(uint64_t(x)<<sh);}
    Pending pend(int id) const {auto x=get(id);return {int(x&127)-1,int((x>>7)&3)};}
    Target targ(int id) const {auto x=get(id);return {int((x>>9)&127)-1,int((x>>16)&7),int((x>>19)&2047)};}
    void set_pending(int id,Pending p){assert(p.rank<112&&0<=p.mod&&p.mod<4);uint32_t x=get(id)&~uint32_t(511);x|=uint32_t(p.rank+1)|(uint32_t(p.mod)<<7);put(id,x);}
    void set_target(int id,Target t){assert(t.rank<112&&0<=t.delta&&t.delta<=6&&0<=t.r&&t.r<2048);uint32_t x=get(id)&511;x|=(uint32_t(t.rank+1)<<9)|(uint32_t(t.delta)<<16)|(uint32_t(t.r)<<19);put(id,x);}
};
struct Tr {int x,d,H,N;bool hit;int t;};
struct SmallStats {long long count=0,events=0,hits=0,partialhits=0,near=0,near_a=0,created=0,decoded=0,grid_updates=0;double max_weight=0;};
static SmallStats small;

static void constant_check(const W&w,int K){
    ++small.count;int n=w.size(),p=per(w);if(p==1)return;
    std::vector<int> mu(n+1);for(int c=0;c<=n;++c)mu[c]=local(w,c);
    int ans=0;while(mu[ans]!=p)++ans;int k=0;for(int d=1;d<p;++d)k=std::max(k,z(w,d));
    int slots=band_for(p).id+1;slots=((slots+7)/8)*8;
    Packed packed;
    // Expected exact pending data are independent test-only oracles.
    std::vector<Rec> pending_oracle(slots);std::vector<Tr> tr;
    auto move=[&](int old,int now){for(int L=1,j=0;8*j<slots&&old/L!=now/L;L*=2,++j){++small.grid_updates;int diff=now/L-old/L;for(int t=0;t<8&&8*j+t<slots;++t){int id=8*j+t;auto v=packed.targ(id);if(v.rank>=0){v.delta-=diff;if(v.delta<0)v=Target{};packed.set_target(id,v);}}}};
    int c=k+1;long long sum=0;
    while(true){
        int d=mu[c];if(d==p){if(c!=ans)fail("constant answer",w,c,d,ans);break;}
        if(!(d<=c&&c+d<=n&&c<ans))fail("constant not internal",w,c,d,ans);
        auto B=band_for(d);Rec src{};
        for(int id=0;id<=B.id;++id)if(packed.pend(id).rank>=0){
            auto pen=packed.pend(id);
            auto bb=band_id(id);int cell=-1;
            for(int q=0;q<=2;++q){int x=c/bb.L-q;if(x>=0&&x%4==pen.mod){if(cell!=-1)fail("ambiguous grid",w,c,bb.lo);cell=x;}}
            if(cell<0)fail("no grid",w,c,bb.lo);
            auto [a,G]=decode(w,bb,cell,pen.rank);++small.decoded;
            if(a!=pending_oracle[id].a||G!=pending_oracle[id].G||c-G!=pending_oracle[id].f||!(a<d&&0<c-G&&c-G<a))fail("compressed pending mismatch",w,c,a,G);
            if(2*a<=d&&3*d<7*a){if(src.a)fail("two near pops",w,c,a,d);src={a,G,c-G};}
            packed.set_pending(id,Pending{});pending_oracle[id]={};
        }
        for(int id=B.id+1;id<slots;++id)if(packed.pend(id).rank>=0&&d>1&&2*d>=pending_oracle[id].a)fail("active pending not far",w,c,d,pending_oracle[id].a);
        int H=extend(w,c,d);if(H+d>=n)fail("extension to EOF",w,c,d,H);int next=H+1;bool hit=false;int t_skip=0;int F=0;
        if(d>1){
            ++small.events;sum+=d;
            F=cyclic_f(w,H,d);if(!(0<F&&F<d))fail("bad f",w,c,d,H);
            auto rec=packed.targ(B.id);
            if(rec.rank>=0&&H/B.L==c/B.L+rec.delta){auto [a,G]=decode(w,B,H/B.L,rec.rank);
                if(a==d&&G==H){int t=rec.r*std::max(1,d/K);if(t>F)fail("unsafe quantized target",w,c,d,F);hit=true;t_skip=std::max(1,t);next=H+t_skip;++small.hits;if(t_skip<F)++small.partialhits;}}
            int rank=rank_pair(w,d,H);if(rank<0)fail("missing pair on push",w,c,d,H);
            if(packed.pend(B.id).rank>=0)fail("pending slot collision",w,c,d,H);
            packed.set_pending(B.id,{rank,(H/B.L)%4});pending_oracle[B.id]={d,H,F};
            tr.push_back({c,d,H,H+F,hit,t_skip});
        }
        if(next>ans)fail("overskip critical",w,next,d,ans);
        for(int q=c;q<next;++q)if(mu[q]>=p)fail("skips critical",w,q,d);
        move(c,next);c=next;
        if(src.a){
            auto [a,G,f]=src;auto bb=band_for(a);
            int target=G+((H-G)/d+1)*d;
            if(!(G<H&&target>H&&target<=H+d))fail("target phase",w,c,a,target);
            if(target>=c&&target+a<=H+d){
                if(!std::equal(w.begin()+G,w.begin()+G+a,w.begin()+target))fail("translated blocks differ",w,c,a,target);
                int rank=rank_pair(w,a,target);
                if(rank>=0){int delta=target/bb.L-c/bb.L;if(delta<0||delta>6)fail("target delta too large",w,c,a,delta);packed.set_target(bb.id,{rank,delta,f/std::max(1,a/K)});++small.created;}
            }
        }
    }
    for(size_t i=0;i<tr.size();++i){auto v=tr[i];size_t j=i+1;while(j<tr.size()&&tr[j].x<v.N)++j;
        if(j==tr.size()){if(v.N!=ans)fail("missing N",w,v.N,v.d,ans);continue;}
        auto e=tr[j];if(e.x!=v.N)fail("threshold skipped",w,v.N,e.d,e.x);
        if(!(2*v.d<=e.d))fail("no doubling",w,e.x,e.d,v.d);
        if(3*e.d>=7*v.d)continue;
        ++small.near;bool got=false;
        for(size_t l=j+1;l<tr.size()&&tr[l].x<e.N;++l){auto h=tr[l];if(h.d==v.d){if(got||!h.hit||h.N!=e.N)fail("near target missed",w,h.x,h.d,e.N);got=true;++small.near_a;if(h.t<=0||h.H+h.t>e.N||e.N-(h.H+h.t)>=std::max(1,h.d/K))fail("bad residual",w,h.x,h.d,e.N);}
            else if(!got&&3*h.d>=2*v.d)fail("large prior tail",w,h.x,h.d,v.d);
            else if(got&&h.d>1&&2*h.d>=v.d)fail("large residual",w,h.x,h.d,v.d);}
    }
    small.max_weight=std::max(small.max_weight,double(sum)/n);
}
static void rgs_const(W&w,int n,int m,int K){if((int)w.size()==n){constant_check(w,K);return;}for(int x=0;x<=m+1;++x){w.push_back(x);rgs_const(w,n,std::max(m,x),K);w.pop_back();}}
int main(){
    // Regression for the threshold-doubling boundary: the first cut whose
    // local period reaches d need not have local period exactly d.
    {
        W example={'a','a','b','b','a','b','b','a','b','a','a','a'};
        const int p=per(example);
        if(p!=10 || local(example,6)!=1 || local(example,7)!=10)
            fail("threshold-doubling regression",example,6,local(example,6),10);
        int k=0;for(int s=1;s<p;++s)k=std::max(k,z(example,s));
        if(k!=2)fail("threshold-doubling k regression",example,k,2);
        if(extend(example,4,3)!=6 || cyclic_f(example,6,3)!=1)
            fail("threshold-doubling endpoint regression",example,4,3);
        std::cout<<"REGRESSION aabbabbabaaa p=10 k=2 mu(6)=1 mu(7)=10 H=6 f=1"<<std::endl;
    }
    W w;for(int n=1;n<=11;++n){rgs_const(w,n,-1,16);std::cout<<"RGS n="<<n<<" count="<<small.count<<" events="<<small.events<<" hits="<<small.hits<<std::endl;}
    W a={0},b={1};for(int i=0;i<9;++i){W dd={2+i},sep={100};W aa=cat({a,dd,a}),bb=cat({b,a,dd,a,b}),ww=cat({aa,bb,aa});a=aa;b=bb;W W_i=cat({sep,ww,sep,a,sep});constant_check(W_i,16);constant_check(W_i,1024);std::cout<<"Kos n="<<W_i.size()<<" hits="<<small.hits<<" partial="<<small.partialhits<<" near="<<small.near<<" recurrences="<<small.near_a<<" maxweight="<<small.max_weight<<std::endl;}
    std::mt19937 rng(20261202);for(int i=0;i<6000;++i){int n=1+rng()%300,sigma=2+rng()%8;W u(n);for(int& x:u)x=rng()%sigma;if(i%3==0){int d=1+rng()%n;for(int j=d;j<n;++j)u[j]=u[j%d];u[rng()%n]=rng()%sigma;}constant_check(u,16);}
    for(int trial=0;trial<20000;++trial){int a_len=4+rng()%80,b_len=1+rng()%((a_len-1)/3),sigma=2+rng()%6;W A(a_len),B(b_len);do{for(int& x:A)x=rng()%sigma;}while(!unbordered(A,0,a_len));for(int&x:B)x=rng()%sigma;W u=cat({A,A,B});int D=u.size(),L=D+a_len-1;W text;int length=(3+rng()%4)*D+rng()%D;for(int j=0;j<length;++j)text.push_back(u[j%D]);W prefix(text.begin(),text.begin()+L);W test=cat({W{101},text,W{101},prefix,W{101}});constant_check(test,8);}
    std::cout<<"PASS count="<<small.count<<" events="<<small.events<<" hits="<<small.hits<<" partial hits="<<small.partialhits<<" near="<<small.near<<" recurrence="<<small.near_a<<" target records="<<small.created<<" decoded pending="<<small.decoded<<" grid updates="<<small.grid_updates<<" maxweight/n="<<small.max_weight<<std::endl;
}
