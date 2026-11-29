#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
using U=uint64_t;
struct B{U x[3]{}; bool has(int p)const{return x[p>>6]>>(p&63)&1;} void set(int p){if(p>=0&&p<181)x[p>>6]|=1ULL<<(p&63);} void drop(int p){x[p>>6]&=~(1ULL<<(p&63));}};
struct AP{B b; int p[14];}; AP aps[1400]; int ends[15];B block[181][181];
void add(B &a,B r,int p){for(int i=0;i<3;i++)for(U v=r.x[i];v;v&=v-1){auto &b=block[p][i*64+__builtin_ctzll(v)];for(int k=0;k<3;k++)a.x[k]&=~b.x[k];}}
struct Stat{int nodes=0,branch=0,forced=0,deep=0;};
thread_local int policy,limit,cap,fail,keepcut;
thread_local Stat total;
struct Cut{B r,a;int nodes,id;};std::vector<Cut> frontier;
struct Rec {int size;short p,kind;}; std::vector<Rec> tree;
int dfs(B r,B a,int dep){int idx=tree.size();tree.push_back({1,0,0});if(fail)return 0;int old=total.nodes++;if(total.nodes>limit){fail=1;return 0;}if(dep>total.deep)total.deep=dep;
 int best=15,id=-1;
 for(int i=0;i<ends[cap];i++){auto &b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);if(n<best){best=n;id=i;if(!n)return 1;}}
 if(id<0){fail=2;return 0;}
 int p=-1,high=-10000000;B next;
 for(int i=0;i<14;i++){int q=aps[id].p[i];if(!a.has(q))continue;B cand=a;int score=0;
 if(policy==0){add(cand,r,q);for(int k=0;k<3;k++)score+=256*__builtin_popcountll(a.x[k]^cand.x[k]);score-=abs(q-78);}
 else if(policy==1)score=0;
 else if(policy==2)score=q;
 else if(policy>=3&&policy<20)score=-(abs(q-(policy-3)*12)/6);
 else if(policy>=20&&policy<37)score=(abs(q-(policy-20)*12)<=26);
 else if(policy>=37&&policy<54)score=(abs(q-(policy-37)*12)<=14);
 if(score>high){p=q;high=score;next=cand;}
 if(best==1||policy==1)break;}
 if(policy!=0)add(next,r,p);B nr=r;nr.set(p);
 int mark=frontier.size();int l=dfs(nr,next,dep+1),rs=0; B blue=a;blue.drop(p);
 if(best>1){total.branch++;rs=dfs(r,blue,dep+1);}else total.forced++;
 int n=total.nodes-old;tree[idx]={n,(short)p,(short)(best==1?1:2)};
 if(keepcut&&n>keepcut){if(l<=keepcut)frontier.push_back({nr,next,l,old+1});if(rs&&rs<=keepcut)frontier.push_back({r,blue,rs,old+1+l});}
 return n;
}
extern "C" void init(){for(int p=0;p<181;p++)for(int q=0;q<181;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 int na=0;for(int d=1;d<=14;d++){for(int a=0;a+13*d<181;a++){auto &v=aps[na++];for(int i=0;i<14;i++)v.b.set(v.p[i]=a+i*d);}ends[d]=na;}}
extern "C" int solve(int mode,int d,int maxnodes,U*rp,U*ap){B r,a;for(int i=0;i<3;i++){r.x[i]=rp[i];a.x[i]=ap[i];}
 policy=mode;cap=d;limit=maxnodes;fail=0;total=Stat{};keepcut=0;dfs(r,a,0);return fail?-fail:total.nodes;}


FILE* shape;FILE* moves;int symlimit;int mixed;
void normal(B r,B a,bool dead=false){
 fprintf(shape,"N %d ",mixed++);for(auto w:{r,a})for(auto v:w.x)fprintf(shape,"%llu ",(unsigned long long)v);
 tree.clear();int n;if(dead){tree.push_back({1,0,0});n=1;}else n=dfs(r,a,0);
 if(fail){fprintf(stderr,"fail %d nodes %d\n",fail,total.nodes);exit(2);}fprintf(shape,"%d\n",n);fwrite(tree.data(),sizeof(Rec),tree.size(),moves);}
int count(B a){return __builtin_popcountll(a.x[0])+__builtin_popcountll(a.x[1])+__builtin_popcountll(a.x[2]);}
void sym(B r,B a,int dep){
 if(dep==symlimit){normal(r,a);return;}
 int best=15,id=-1;for(int j=0;j<ends[14];j++){auto&b=aps[j].b;if((r.x[0]&b.x[0])|(r.x[1]&b.x[1])|(r.x[2]&b.x[2]))continue;
 B v;for(int i=0;i<3;i++)v.x[i]=b.x[i]&a.x[i];int n=count(v);if(n<best){best=n;id=j;if(n<2){normal(r,a);return;}}}
 if(id<0)abort();int p=-1,score=-100000;
 for(int q=0;q<90;q++)if(a.has(q)&&!r.has(q)&&(aps[id].b.has(q)||aps[id].b.has(180-q))){
 B an=a;add(an,r,q);int sc=(count(a)-count(an))*256+(!an.has(180-q)?5000:0)+q;if(sc>score){p=q;score=sc;}}
 if(p<0)abort();int v=180-p;fprintf(shape,"S %d\n",p);
 B rr=r,aa=a;add(aa,r,p);rr.set(p);B bb=aa;bb.drop(v);
 if(aa.has(v)){B ar=aa;add(ar,rr,v);B rs=rr;rs.set(v);sym(rs,ar,dep+1);}else{B rs=rr;rs.set(v);B dead;normal(rs,dead,true);}
 B ab=a;ab.drop(p);ab.drop(v);sym(r,ab,dep+1);normal(rr,bb);
}
int main(int argc,char**argv){init();policy=argc>2?atoi(argv[2]):11;symlimit=atoi(argv[1]);cap=14;limit=20000000;shape=fopen("shape.txt","w");moves=fopen("upper.tree","wb");B r,a;for(int p=0;p<181;p++)a.set(p);r.set(87);r.set(93);add(a,r,87);add(a,r,93);for(int i=88;i<93;i++)a.drop(i);sym(r,a,0);printf("normal_nodes=%d symmetry_roots=%d\n",total.nodes,mixed);}
