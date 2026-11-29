from pathlib import Path
d=Path(__file__).resolve().parent
t=(d/'emit.cpp').read_text()
i=t.index('FILE *traceFile;')
t=t[:i]+'''double probe(B r,B a){
 int forced=0;
 for(;;){int single=-1;double cost=0;
 for(int j=0;j<na;j++){auto &b=aps[j].b;if((r.x[0]&b.x[0])|(r.x[1]&b.x[1])|(r.x[2]&b.x[2]))continue;
 int n=__builtin_popcountll(b.x[0]&a.x[0])+__builtin_popcountll(b.x[1]&a.x[1])+__builtin_popcountll(b.x[2]&a.x[2]);
 if(!n)return 1e7/(1+forced*0.01);
 if(n==1&&single<0){for(int p:aps[j].p)if(a.has(p))single=p;}
 cost+=double(1<<(3*(10-min(n,10))))/double(1<<24);}
 if(single<0)return 1.+cost+forced*12.;
 a=add(a,r,single);r.set(single);++forced; }
}
'''+t[i:]
t=t.replace('if(sc>score)', '''if(best>1 && mode>=3){B r2=r;r2.set(q);B a2=a;a2.drop(q);double x=probe(r2,cand),y=probe(r,a2);sc=mode==3?x*y:mode==4?std::min(x,y)+0.05*std::max(x,y):x;sc+=1e-7*(78-abs(q-78));}
 if(sc>score)''')
(d/'look.cpp').write_text(t)
