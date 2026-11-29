#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
using U=uint64_t;
struct B{U x[3]{}; bool has(int p)const{return x[p>>6]>>(p&63)&1;} void set(int p){if(p>=0&&p<186)x[p>>6]|=1ULL<<(p&63);} void drop(int p){x[p>>6]&=~(1ULL<<(p&63));}};
struct AP{B b; int p[14];}; AP aps[1400]; int ends[15];B block[186][186];
void add(B &a,B r,int p){for(int i=0;i<3;i++)for(U v=r.x[i];v;v&=v-1){auto &b=block[p][i*64+__builtin_ctzll(v)];for(int k=0;k<3;k++)a.x[k]&=~b.x[k];}}
struct Stat{int nodes=0,branch=0,forced=0,deep=0;};
thread_local int policy,limit,cap,fail,keepcut;
thread_local Stat total;
struct Cut{B r,a;int nodes,id;};std::vector<Cut> frontier;
int dfs(B r,B a,int dep){if(fail)return 0;int old=total.nodes++;if(total.nodes>limit){fail=1;return 0;}if(dep>total.deep)total.deep=dep;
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
 int n=total.nodes-old;
 if(keepcut&&n>keepcut){if(l<=keepcut)frontier.push_back({nr,next,l,old+1});if(rs&&rs<=keepcut)frontier.push_back({r,blue,rs,old+1+l});}
 return n;
}
extern "C" void init(){for(int p=0;p<186;p++)for(int q=0;q<186;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 int na=0;for(int d=1;d<=14;d++){for(int a=0;a+13*d<186;a++){auto &v=aps[na++];for(int i=0;i<14;i++)v.b.set(v.p[i]=a+i*d);}ends[d]=na;}}
extern "C" int solve(int mode,int d,int maxnodes,U*rp,U*ap){B r,a;for(int i=0;i<3;i++){r.x[i]=rp[i];a.x[i]=ap[i];}
 policy=mode;cap=d;limit=maxnodes;fail=0;total=Stat{};keepcut=0;dfs(r,a,0);return fail?-fail:total.nodes;}

long long symc=0,mixed=0,symsize=0;
int symmetricMode, normalMode; FILE* splits;
int availcount(B a){return __builtin_popcountll(a.x[0])+__builtin_popcountll(a.x[1])+__builtin_popcountll(a.x[2]);}
void sets(B r,B a){for(auto v:{r,a})for(auto x:v.x)fprintf(splits," %llu",(unsigned long long)x);}
void symmetric(B r,B a,int dep){
 ++symc;int best=20,id=-1;
 for(int i=0;i<ends[14];i++){auto &b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);if(n<best){best=n;id=i;if(!n){fprintf(splits,"leaf");sets(r,a);fputc(10,splits);return;}}}
 if(id<0){printf("SAT symmetric\n");exit(1);}
 int pick=-1;int high=-10000000;
 for(int q=0;q<92;q++){if(r.has(q)||!a.has(q))continue;
 if(symmetricMode>=3&&!aps[id].b.has(q)&&!aps[id].b.has(183-q))continue;
 B an=a;add(an,r,q);
 int score=0;
 if(symmetricMode==0||symmetricMode==3)score=q;
 if(symmetricMode==1||symmetricMode==4)score=256*(availcount(a)-availcount(an))+q;
 if(symmetricMode==2||symmetricMode==5)score=256*(availcount(a)-availcount(an))+(an.has(183-q)?0:5000)+q;
 if(score>high){pick=q;high=score;}}
 if(pick<0)abort();
 int q=pick,v=183-q;fprintf(splits,"sym %d",q);sets(r,a);fputc(10,splits);
 B rr=r,aa=a;rr.set(q);add(aa,r,q);B bb=aa;bb.drop(v);++mixed;
 int m=dfs(rr,bb,dep+1);fprintf(splits,"mix %d",m);sets(rr,bb);fputc(10,splits);
 if(aa.has(v)){add(aa,rr,v);rr.set(v);symmetric(rr,aa,dep+1);}else{fprintf(splits,"clash %d",v);sets(rr,aa);fputc(10,splits);}
 a.drop(q);a.drop(v);symmetric(r,a,dep+1);
}
int main(int argc,char**argv){init();policy=atoi(argv[1]);symmetricMode=atoi(argv[2]);cap=14;limit=10000000;
 B r,a;for(int p=0;p<186;p++)a.set(p);r.set(91);r.set(92);add(a,r,91);add(a,r,92);
 splits=fopen(argv[3],"w");symmetric(r,a,0);fclose(splits);
 printf("normal %d sym %d nodes %d branches %d units %d symnodes %lld mixes %lld fail %d\n",policy,symmetricMode,total.nodes,total.branch,total.forced,symc,mixed,fail);}
