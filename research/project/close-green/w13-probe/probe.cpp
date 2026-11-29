#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
using namespace std;
using U=uint64_t;
int nboard;
struct B{U x[3]{}; bool has(int p) const {return (x[p/64]>>(p%64))&1;} void set(int p){if(0<=p&&p<nboard)x[p/64]|=U(1)<<(p%64);} void drop(int p){x[p/64]&=~(U(1)<<(p%64));}};
struct AP{int p[13],id;B b;};
AP aps[1400]; int na,mode; long long nodes,branches,forces,leaves; int depth;
B block[185][185]; using State=pair<B,B>;
B add(B a,B r,int p){
 for(int i=0;i<3;++i)for(U v=r.x[i];v;v&=v-1){auto &b=block[p][64*i+__builtin_ctzll(v)];for(int j=0;j<3;++j)a.x[j]&=~b.x[j];}return a;
}
void dfs(B r,B a,int dep){
 nodes++; depth=max(depth,dep);int best=15,choice=-1;
 for(int j=0;j<na;j++){auto &b=aps[j].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);
 if(n<best){best=n;choice=j;if(!n)break;}}
 if(best==0){leaves++;return;}if(choice<0){fprintf(stderr,"N %d SAT after %lld, red mask %016llx%016llx%016llx\n",nboard,nodes,(unsigned long long)r.x[2],(unsigned long long)r.x[1],(unsigned long long)r.x[0]);exit(1);}
 int p=-1;double score=-1e20; B next;
 for(int i=0;i<13;i++){int q=aps[choice].p[i];if(!a.has(q))continue;B cand=add(a,r,q);double sc=0;
 if(mode==1)sc=-abs(q-78);
 if(mode>=2){for(int j=0;j<3;j++)sc+=__builtin_popcountll(a.x[j]^cand.x[j]);sc+=0.001*(79-abs(q-78));}
 if(sc>score){score=sc;p=q;next=cand;}if(best==1||mode==0)break;}
 B r2=r;r2.set(p); if(best==1)forces++;else branches++;
 dfs(r2,next,dep+1);if(best>1){a.drop(p);dfs(r,a,dep+1);}
}
int main(int argc,char**argv){nboard=atoi(argv[2]);mode=argc>1?atoi(argv[1]):2;for(int p=0;p<nboard;p++)for(int q=0;q<nboard;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 for(int d=1;d<=14;d++)for(int a=0;a+12*d<nboard;a++){auto &v=aps[na++];v.id=(d-1)*161+a+12*d;for(int i=0;i<13;i++)v.b.set(v.p[i]=a+i*d);}
 B r,a;for(int i=0;i<nboard;i++)a.set(i);int l=atoi(argv[3]),p=atoi(argv[4]);r.set(l);a=add(a,r,l);for(int i=l+1;i<=p;i++)a.drop(i);if(argc>5){a=add(a,r,0);r.set(0);}dfs(r,a,0);printf("N=%d mode=%d nodes=%lld branches=%lld forced=%lld leaves=%lld depth=%d\n",nboard,mode,nodes,branches,forces,leaves,depth);}
