#define main imported_main
#include "sym.cpp"
#undef main
#include <array>
#include <cstring>
struct Open{B r,a;int n,min;int scores[184];B chosen;int potential,forced;};
int probeset,option; long long splitsN,leaves,work; int maxh;FILE* trace;
bool propagate(Open &s, bool score){int f=0;
 for(;;){
 B units{},bestmask{};int mn=15,load=0;
 if(score)std::fill(s.scores,s.scores+184,0);
 for(int j=0;j<ends[14];j++){
  auto &b=aps[j].b;if((b.x[0]&s.r.x[0])|(b.x[1]&s.r.x[1])|(b.x[2]&s.r.x[2]))continue;
  B hit;for(int k=0;k<3;k++)hit.x[k]=b.x[k]&s.a.x[k];
  int n=availcount(hit);if(!n)return false;
  if(n<mn){mn=n;bestmask=hit;}
  if(n==1){for(int k=0;k<3;k++)units.x[k]|=hit.x[k];}
  int weight= n>=10?1:1<<(2*(10-n));load+=weight;
  if(score){for(int k=0;k<3;k++)for(U v=hit.x[k];v;v&=v-1)s.scores[64*k+__builtin_ctzll(v)]+=weight;}
 }
 if(mn==15){puts("SAT");exit(1);}
 if(mn>1){s.min=mn;s.chosen=bestmask;s.potential=load;s.forced=f;return true;}
 for(int k=0;k<3;k++)for(U v=units.x[k];v;v&=v-1){int q=64*k+__builtin_ctzll(v);if(!s.a.has(q))return false;add(s.a,s.r,q);s.r.set(q);f++;}
 }}
bool walk(Open s,int lev){
 work++;if(!propagate(s,true)){leaves++;if(trace)fputc(255,trace);return false;}
 std::pair<double,int> ranks[184];int nm=0;
 for(int q=0;q<184;q++){if(!s.a.has(q)||s.r.has(q)||!s.scores[q])continue;
 B a=s.a;add(a,s.r,q);double impact=1;
 for(int k=0;k<3;k++)for(U v=a.x[k]^s.a.x[k];v;v&=v-1)impact+=s.scores[64*k+__builtin_ctzll(v)];
 double val=(s.scores[q]+.005*s.potential)*(impact+.01*s.potential);
 if(option==1)val=s.scores[q]*(.25+availcount(s.a)-availcount(a));
 if(option==2)val=s.scores[q]*std::sqrt(impact+.01*s.potential);
 if(option==3)val=(s.chosen.has(q)?1e16:0)-std::abs(q-92)/6;
 if(option==4)val=s.scores[q];
 if(option==5)val=(s.chosen.has(q)?1e16:0)+s.scores[q]*std::sqrt(impact+.01*s.potential);
 ranks[nm++]={val,q};}
 int m=std::min(nm,std::max(1,probeset));std::partial_sort(ranks,ranks+m,ranks+nm,std::greater<>());
 int p=ranks[0].second;
 if(probeset>1){double best=-1;
 for(int j=0;j<m;j++){int q=ranks[j].second;Open l=s,r=s;add(l.a,l.r,q);l.r.set(q);r.a.drop(q);
 bool lok=propagate(l,false),rok=propagate(r,false);
 if(!lok&&!rok){p=q;break;}
 auto strength=[&](Open &v, bool ok){if(!ok)return 1.e8;
 return (1.0+v.forced+0.1*(availcount(s.a)-availcount(v.a)))*(1.+v.potential/(500.0+s.potential));};
 double val=strength(l,lok)*strength(r,rok);
 if(val>best){p=q;best=val;}}}
 if(trace)fputc(p,trace);splitsN++;maxh=std::max(maxh,lev+1);
 Open l=s;add(l.a,l.r,p);l.r.set(p);walk(l,lev+1);s.a.drop(p);walk(s,lev+1);return true;
}
int main(int argc,char**argv){init();probeset=atoi(argv[1]);option=atoi(argv[2]);FILE*f=fopen(argv[3],"r");if(argc>4)trace=fopen(argv[4],"wb");int i,n;long long base=0;int cnt=0;
 while(fscanf(f,"%d %d",&i,&n)==2){Open s{};for(B* b:{&s.r,&s.a})for(auto &u:b->x){unsigned long long v;if(fscanf(f,"%llu",&v)!=1)abort();u=v;}base+=n;cnt++;walk(s,0);}
 printf("roots=%d heuristic=%d probes=%d baseline_nodes=%lld binary=%lld leaves=%lld depth=%d\n",cnt,option,probeset,base,splitsN,leaves,maxh);
}
