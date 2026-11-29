#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
using U=uint64_t;
struct B{U x[3]{}; bool has(int p)const{return x[p>>6]>>(p&63)&1;} void set(int p){if(p>=0&&p<185)x[p>>6]|=1ULL<<(p&63);} void drop(int p){x[p>>6]&=~(1ULL<<(p&63));}};
struct AP{B b; int p[14];}; AP aps[1400]; int ends[15];B block[185][185];
void add(B &a,B r,int p){for(int i=0;i<3;i++)for(U v=r.x[i];v;v&=v-1){auto &b=block[p][i*64+__builtin_ctzll(v)];for(int k=0;k<3;k++)a.x[k]&=~b.x[k];}}
struct Stat{int nodes=0,branch=0,forced=0,deep=0;};
thread_local int policy,limit,cap,fail,keepcut;
thread_local Stat total;
struct Cut{B r,a;int nodes,id;};std::vector<Cut> frontier;
int dfs(B r,B a,int dep){if(fail)return 0;int old=total.nodes++;if(total.nodes>limit){fail=1;return 0;}if(dep>total.deep)total.deep=dep;
 int best=15,id=-1;
 for(int i=0;i<ends[cap];i++){auto &b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);if(n<best){best=n;id=i;if(!n)return 1;}}
 if(id<0){fprintf(stderr, "witness %016llx%016llx%016llx\n",(unsigned long long)r.x[2],(unsigned long long)r.x[1],(unsigned long long)r.x[0]);fail=2;return 0;}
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
extern "C" void init(){for(int p=0;p<185;p++)for(int q=0;q<185;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 int na=0;for(int d=1;d<=14;d++){for(int a=0;a+13*d<185;a++){auto &v=aps[na++];for(int i=0;i<14;i++)v.b.set(v.p[i]=a+i*d);}ends[d]=na;}}
extern "C" int solve(int mode,int d,int maxnodes,U*rp,U*ap){B r,a;for(int i=0;i<3;i++){r.x[i]=rp[i];a.x[i]=ap[i];}
 policy=mode;cap=d;limit=maxnodes;fail=0;total=Stat{};keepcut=0;dfs(r,a,0);return fail?-fail:total.nodes;}
int main(int argc,char**argv){init();policy=atoi(argv[1]);cap=atoi(argv[2]);keepcut=atoi(argv[3]);limit=80000000;
 B r,a;for(int p=0;p<185;p++)a.set(p);r.set(91);r.set(94);add(a,r,91);add(a,r,94);a.drop(92);a.drop(93);dfs(r,a,0);
 printf("mode=%d cap=%d nodes=%d branches=%d force=%d depth=%d fail=%d chunks=%zu\n",policy,cap,total.nodes,total.branch,total.forced,total.deep,fail,frontier.size());
 if(keepcut){FILE*f=fopen(argv[4],"w");for(auto c:frontier){fprintf(f,"%d %d",c.id,c.nodes);for(auto s:{c.r,c.a})for(auto v:s.x)fprintf(f," %llu",(unsigned long long)v);fputc('\n',f);}fclose(f);}}
