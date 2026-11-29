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
struct Choice {int p,kind;};
// Scan for the first tightest progression, then try a site near the middle.
Choice first(B r,B a,int hint=-1) {
 int best=15,id=-1;
 for(int i=hint<0?0:hint;i<(hint<0?ends[14]:hint+1);i++){const B& b=aps[i].b;
 if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=0;for(int k=0;k<3;k++)n+=__builtin_popcountll(b.x[k]&a.x[k]);
 if(n<best){best=n;id=i;if(!n)break;}}
 return {id,best};
}
int pick(B a,int id){int p=-1,high=-100000;for(int i=0;i<14;i++){int q=aps[id].p[i];if(!a.has(q))continue;int score=-(abs(q-96)/6);if(score>high){high=score;p=q;}}return p;}
int countDFS(B r,B a,int budget,int hint=-1){if(budget<=0)return 1;
 auto [id,k]=first(r,a,hint);if(id<0)return 100000000;if(k==0)return 1;
 int p=pick(a,id);B l=a,nr=r;add(l,r,p);nr.set(p);
 int n=1+countDFS(nr,l,budget-1);if(k==1||n>=budget)return n;
 a.drop(p);return n+countDFS(r,a,budget-n,id);}
int capLeaf,limitCand;
int writeTree(B r,B a,int budget,int hint=-1){
 int at=tree.size();tree.push_back({1,0,0});auto [id,k]=first(r,a,hint);if(k==0)return 1;if(id<0)abort();
 int q=pick(a,id),best=budget,lp=0,hp=0;bool special=false;
 // The ordinary branch provides an upper bound. Compare alternative sites
 // inside the same shortest line by complete bounded searches on both colors.
 if(budget>capLeaf&&k>1){
  for(int t=-1;t<14;t++){int p=t<0?q:aps[id].p[t];if(!a.has(p)||(t>=0&&p==q))continue;
   B l=a,nr=r;add(l,r,p);nr.set(p);B h=a;h.drop(p);
   int ls=countDFS(nr,l,best);if(ls>=best)continue;int hs=countDFS(r,h,best-ls-1,id);int score=1+ls+hs;
   if(score<best||t<0){best=score;lp=ls;hp=hs;q=p;}
  }
  special=true;
 }
 B l=a,nr=r;add(l,r,q);nr.set(q);B h=a;h.drop(q);
 if(!special&&budget>capLeaf){lp=countDFS(nr,l,budget);hp=k>1?countDFS(r,h,budget-lp,id):0;}
 int lc=writeTree(nr,l,lp);int hc=k>1?writeTree(r,h,hp,id):0;
 int n=1+lc+hc;tree[at]={n,(short)q,(short)(k>1?2:1)};return n;
}
extern "C" void init(){for(int p=0;p<185;p++)for(int q=0;q<185;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 int na=0;for(int d=1;d<=14;d++){for(int a=0;a+13*d<185;a++){auto &v=aps[na++];for(int i=0;i<14;i++)v.b.set(v.p[i]=a+i*d);}ends[d]=na;}}
int main(int argc,char**argv){init();int p=atoi(argv[1]);capLeaf=atoi(argv[2]);B r,a;for(int j=0;j<185;j++)a.set(j);r.set(91);if(p>0)r.set(p);add(a,r,91);if(p>0)add(a,r,p);for(int j=92;j<abs(p);j++)a.drop(j);
 int orig=countDFS(r,a,30000000);int ns=writeTree(r,a,orig+1);FILE*f=fopen(argv[3],"wb");fwrite(tree.data(),sizeof(Rec),ns,f);fclose(f);printf("%d %d %d\n",p,orig,ns);}
