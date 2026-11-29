from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
s=(d/'gen.cpp').read_text()
s=s[:s.index('int dfs(')]+'''
int lookDepth,heur;
struct Measure{double weight;int count;bool dead;};
Measure probe(B r,B a){int forced=0;
 for(;;){double w=0;int p=-1,free=0;
 for(int k=0;k<3;k++)free+=__builtin_popcountll(a.x[k]&~r.x[k]);
 for(int i=0;i<ends[14];i++){auto b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
  int n=0,q=-1;for(int k=0;k<3;k++){U x=b.x[k]&a.x[k];if(x){n+=__builtin_popcountll(x);q=64*k+__builtin_ctzll(x);}}
  if(!n)return {1e9,forced,true};
  if(n==1){p=q;break;}
  static const double wt[]={0,0,32,8,2,0.5,.125,.03125,.0078,.002,.0005,.0001,0,0,0};
  w+=wt[n];
 }
 if(p<0)return {w,free,false};
 add(a,r,p);r.set(p);forced++;
 }}
int look(B r,B a,int ordinary){auto root=probe(r,a);int best=-1;double value=-1;
 for(int p=0;p<185;p++){if(!a.has(p)||r.has(p))continue;B l=a,rr=r;add(l,r,p);rr.set(p);B h=a;h.drop(p);
  auto lval=probe(rr,l);if(lval.dead)return p;auto rval=probe(r,h);if(rval.dead)return p;
  double x=std::max(.125,lval.weight-root.weight+(root.count-lval.count)*(heur==0?2.:8.));
  double y=std::max(.125,rval.weight-root.weight+(root.count-rval.count)*(heur==0?2.:8.));
  double cur=x*y;if(cur>value){value=cur;best=p;}
 }return best<0?ordinary:best;}
'''+s[s.index('int dfs('):]
s=s.replace('if(policy!=0)add(next,r,p);','bool special=dep<lookDepth&&best>1;if(special){p=look(r,a,p);next=a;}if(policy!=0)add(next,r,p);').replace('dfs(r,blue,dep+1,id)','dfs(r,blue,dep+1,special?-1:id)')
s=s.replace('init();policy=atoi(argv[1]);cap=14;limit=100000000;','init();lookDepth=atoi(argv[6]);heur=atoi(argv[7]);policy=atoi(argv[1]);cap=14;limit=100000000;')
(d/'look.cpp').write_text(s)
subprocess.run(['g++','-O3','-march=native',str(d/'look.cpp'),'-o',str(d/'look')],check=True)
