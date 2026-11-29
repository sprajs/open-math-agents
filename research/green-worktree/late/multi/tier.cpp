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
struct Rec {int size;short p,kind;}; std::vector<Rec> tree;
int cut,lim; long long tierHit,fullHit; int dfs(B r,B a,int dep,int hint=-1){int idx=tree.size();tree.push_back({1,0,0});if(fail)return 0;int old=total.nodes++;if(total.nodes>limit){fail=1;return 0;}if(dep>total.deep)total.deep=dep;
 int best=15,id=-1;
 for(int i=hint<0?0:hint;i<(hint<0?ends[cap]:hint+1);i++){if(hint<0 && i==ends[cut] && best<=lim){++tierHit;break;}auto &b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);if(n<best){best=n;id=i;if(!n){if(hint<0 && i<ends[cut])++tierHit;return 1;}}}
 if(hint<0)++fullHit;if(id<0){fail=2;return 0;}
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
 if(best>1){total.branch++;rs=dfs(r,blue,dep+1,id);}else total.forced++;
 int n=total.nodes-old;tree[idx]={n,(short)p,(short)(best==1?1:2)};
 if(keepcut&&n>keepcut){if(l<=keepcut)frontier.push_back({nr,next,l,old+1});if(rs&&rs<=keepcut)frontier.push_back({r,blue,rs,old+1+l});}
 return n;
}
extern "C" void init(){for(int p=0;p<185;p++)for(int q=0;q<185;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 int na=0;for(int d=1;d<=14;d++){for(int a=0;a+13*d<185;a++){auto &v=aps[na++];for(int i=0;i<14;i++)v.b.set(v.p[i]=a+i*d);}ends[d]=na;}}
extern "C" int solve(int mode,int d,int maxnodes,U*rp,U*ap){B r,a;for(int i=0;i<3;i++){r.x[i]=rp[i];a.x[i]=ap[i];}
 policy=mode;cap=d;limit=maxnodes;fail=0;total=Stat{};keepcut=0;dfs(r,a,0);return fail?-fail:total.nodes;}



int main(int argc,char**argv){init();cut=atoi(argv[6]);lim=atoi(argv[7]);policy=atoi(argv[1]);cap=14;limit=100000000;int n=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);B r,a;for(int p=0;p<n;p++)a.set(p);r.set(lo);if(hi>=0)r.set(hi);add(a,r,lo);if(hi>=0)add(a,r,hi);for(int p=lo+1;p<abs(hi);p++)a.drop(p);dfs(r,a,0);if(fail)return 1;FILE*f=fopen(argv[5],"wb");fwrite(tree.data(),sizeof(Rec),tree.size(),f);fclose(f);fprintf(stderr,"tier %lld nonzero %lld\n",tierHit,fullHit);printf("%d %d %d %d %d %d %d\n",n,lo,hi,policy,fail,total.nodes,total.deep);}
