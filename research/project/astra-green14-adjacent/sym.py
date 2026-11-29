from pathlib import Path
d=Path(__file__).parent
s=(d/'portfolio.cpp').read_text().replace('185','184')
i=s.index('int main(')
s=s[:i]+'''
long long symc=0,mixed=0,symsize=0;
int symmetricMode, normalMode; FILE* splits;
int availcount(B a){return __builtin_popcountll(a.x[0])+__builtin_popcountll(a.x[1])+__builtin_popcountll(a.x[2]);}
void sets(B r,B a){for(auto v:{r,a})for(auto x:v.x)fprintf(splits," %llu",(unsigned long long)x);}
void symmetric(B r,B a,int dep){
 ++symc;int best=20,id=-1;
 for(int i=0;i<ends[14];i++){auto &b=aps[i].b;if((b.x[0]&r.x[0])|(b.x[1]&r.x[1])|(b.x[2]&r.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);if(n<best){best=n;id=i;if(!n){fprintf(splits,"leaf");sets(r,a);fputc(10,splits);return;}}}
 if(id<0){printf("SAT symmetric\\n");exit(1);}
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
 B r,a;for(int p=0;p<184;p++)a.set(p);r.set(91);r.set(92);add(a,r,91);add(a,r,92);
 splits=fopen(argv[3],"w");symmetric(r,a,0);fclose(splits);
 printf("normal %d sym %d nodes %d branches %d units %d symnodes %lld mixes %lld fail %d\\n",policy,symmetricMode,total.nodes,total.branch,total.forced,symc,mixed,fail);}
'''
(d/'sym.cpp').write_text(s)
