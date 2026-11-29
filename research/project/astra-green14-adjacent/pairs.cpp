#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cmath>
using U=uint64_t;
struct B{U x[3]{}; bool has(int p)const{return (x[p>>6]>>(p&63))&1;} void set(int p){if(0<=p&&p<185)x[p>>6]|=U(1)<<(p&63);} void drop(int p){x[p>>6]&=~(U(1)<<(p&63));}};
B operator&(B a,B b){for(int i=0;i<3;i++)a.x[i]&=b.x[i];return a;}
B operator|(B a,B b){for(int i=0;i<3;i++)a.x[i]|=b.x[i];return a;}
B minus(B a,B b){for(int i=0;i<3;i++)a.x[i]&=~b.x[i];return a;}
bool any(B a){return a.x[0]|a.x[1]|a.x[2];}
int count(B a){return __builtin_popcountll(a.x[0])+__builtin_popcountll(a.x[1])+__builtin_popcountll(a.x[2]);}
int first(B a){for(int i=0;i<3;i++)if(a.x[i])return 64*i+__builtin_ctzll(a.x[i]);return -1;}
B block[185][185],aps[1400];int na,mode,order,level; long long probes, blueRounds, blues;
B add(B a,B r,int p){for(int i=0;i<3;i++)for(U v=r.x[i];v;v&=v-1)a=minus(a,block[p][64*i+__builtin_ctzll(v)]);return a;}
long long nodes,branches,rounds,forced,immediate;int maxdepth;
void dfs(B r,B a,int dep){
 nodes++;maxdepth=std::max(dep,maxdepth);int best=15;B chosen{},units{}; B pairs[1400];int np=0;
 for(int i=0;i<na;i++){B ap=aps[i];if(any(ap&r))continue;B v=ap&a;int n=count(v);
 if(!n)return;if(n==1)units=units|v; if(n==2)pairs[np++]=v;if(n<best){best=n;chosen=v;}}
 if(best==15){puts("SAT");exit(2);}
 if(best==1){rounds++;forced+=count(units);
 for(B rest=units;any(rest);){int q=first(rest);rest.drop(q);
 a=add(a,r,q);r.set(q);
 if(any(minus(units,a))){immediate++;return;}}
 dfs(r,a,dep+1);return;}

 if(level && np){
   B computed{},denied[185]{},blue{};
   for(int j=0;j<np;j++){
     B v=pairs[j];int x=first(v);v.drop(x);int y=first(v);
     for(int z:{x,y})if(!computed.has(z)){computed.set(z);denied[z]=minus(a,add(a,r,z));}
     B common=denied[x]&denied[y];blue=blue|common;
     if(level==1&&any(blue))break;
   }
   if(any(blue)){blueRounds++;blues+=count(blue);dfs(r,minus(a,blue),dep+1);return;}
 }
 int pick=-1;double hi=-1e40;B next{};
 for(B rest=chosen;any(rest);){int q=first(rest);rest.drop(q);B cand=add(a,r,q);
 double s=0;
 if(mode==0)s=-(std::abs(q-92)/6);
 if(mode==1)s=256*count(minus(a,cand))-std::abs(q-78);
 if(mode>=2){B r2=r;r2.set(q);int mn=15;int wt=0;
 for(int j=0;j<na;j++){B ap=aps[j];if(any(ap&r2))continue;int n=count(ap&cand);mn=std::min(mn,n);wt+=(16384>>(n));if(!n)break;}
 s=(mode==2?-mn*1e6:0)+wt+0.01*count(minus(a,cand));}
 if(s>hi){hi=s;pick=q;next=cand;}}
 branches++;B r2=r;r2.set(pick);dfs(r2,next,dep+1);a.drop(pick);dfs(r,a,dep+1);
}
int main(int argc,char**argv){mode=atoi(argv[1]);order=atoi(argv[2]);level=atoi(argv[3]);for(int p=0;p<185;p++)for(int q=0;q<185;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 struct AP{int key;B b;};AP temp[1400];
 for(int d=1;d<=14;d++)for(int a=0;a+13*d<185;a++){auto &it=temp[na++]; it.key=order?order*d+abs(2*a+13*d-183):1000*d+a;for(int j=0;j<14;j++)it.b.set(a+j*d);}
 std::stable_sort(temp,temp+na,[](auto &a,auto &b){return a.key<b.key;});for(int i=0;i<na;i++)aps[i]=temp[i].b;
 B r,a;for(int i=0;i<185;i++)a.set(i);r.set(91);r.set(92);a=minus(a,block[91][92]);dfs(r,a,0);printf("mode %d order %d nodes %lld branch %lld unitround %lld forced %lld clash %lld depth %d\n",mode,order,nodes,branches,rounds,forced,immediate,maxdepth);printf("level %d bluerounds %lld blues %lld\n",level,blueRounds,blues);}
