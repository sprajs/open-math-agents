from pathlib import Path
d=Path(__file__).resolve().parent
t=(d/'emit.cpp').read_text().replace('int p=-1;', '''int p=-1;''')
a=t.index(' for(int i=0;i<13;i++){int q=aps[choice].p[i]')
b=t.index(' int rank=0;',a)
t=t[:a]+'''if(best==1){for(int q:aps[choice].p)if(a.has(q))p=q;next=add(a,r,p);}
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
'''+t[b:]
(d/'score.cpp').write_text(t)
