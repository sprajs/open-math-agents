#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
using namespace std;
using U=uint64_t;
struct B{U x[3]{}; bool has(int p) const {return (x[p/64]>>(p%64))&1;} void set(int p){if(0<=p&&p<158)x[p/64]|=U(1)<<(p%64);} void drop(int p){x[p/64]&=~(U(1)<<(p%64));}};
struct AP{int p[13],id;B b;};
AP aps[1100]; int na,mode; long long nodes,branches,forces,leaves; int depth;
B block[158][158]; using State=pair<B,B>;
B add(B a,B r,int p){
 for(int i=0;i<3;++i)for(U v=r.x[i];v;v&=v-1){auto &b=block[p][64*i+__builtin_ctzll(v)];for(int j=0;j<3;++j)a.x[j]&=~b.x[j];}return a;
}
FILE *traceFile;
void dfs(B r,B a,int dep){
 nodes++; depth=max(depth,dep);int best=14,choice=-1;
 for(int j=0;j<na;j++){auto &b=aps[j].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);
 if(n<best){best=n;choice=j;if(!n)break;}}
 if(best==0){fputc(0,traceFile);leaves++;return;}if(choice<0){fprintf(stderr,"SAT\n");exit(1);}
 int p=-1;double score=-1e20; B next;
if(best==1){for(int q:aps[choice].p)if(a.has(q))p=q;next=add(a,r,p);}
 else {
 double w[158]={},total=0;
 for(int j=0;j<na;j++){auto &b=aps[j].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);
 if(n>best+2)continue;
 double ww=1./(1<<((n-best)*3));
 for(int q:aps[j].p)if(a.has(q)){w[q]+=ww;total+=ww;}}
 for(int q=0;q<158;q++)if(w[q]>0){auto cand=add(a,r,q);double impact=0;
 for(int k=0;k<3;k++)for(U v=cand.x[k]^a.x[k];v;v&=v-1)impact+=w[64*k+__builtin_ctzll(v)];
 double sc=mode==5?w[q]*impact:mode==6?w[q]: (w[q]+.1)*(impact+.01*total);
 if(sc>score){score=sc;next=cand;p=q;}}}
 int rank=0;for(int i=0;i<13 && aps[choice].p[i]!=p;++i)rank+=a.has(aps[choice].p[i]);
 fputc(best==1?1:2+rank,traceFile);fputc(p,traceFile);B r2=r;r2.set(p); if(best==1)forces++;else branches++;
 dfs(r2,next,dep+1);if(best>1){a.drop(p);dfs(r,a,dep+1);}
}
int main(int argc,char**argv){traceFile=fopen(argv[2],"wb");mode=argc>1?atoi(argv[1]):2;for(int p=0;p<158;p++)for(int q=0;q<158;q++)if(p!=q){auto &b=block[p][q];b.set(2*p-q);b.set(2*q-p);if((p+q)%2==0)b.set((p+q)/2);}
 for(int d=1;d<=13;d++)for(int a=0;a+12*d<158;a++){auto &v=aps[na++];v.id=(d-1)*161+a+12*d;for(int i=0;i<13;i++)v.b.set(v.p[i]=a+i*d);}
 B r,a;for(int i=0;i<158;i++)a.set(i);for(int i:{76,77,79,80,81})a.drop(i);r.set(78);dfs(r,a,0);printf("mode=%d nodes=%lld branches=%lld forced=%lld leaves=%lld depth=%d\n",mode,nodes,branches,forces,leaves,depth);}
