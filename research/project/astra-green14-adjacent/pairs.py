from pathlib import Path
dir=Path(__file__).resolve().parent
s=(dir/'batch.cpp').read_text()
s=s.replace('int na,mode,order;', 'int na,mode,order,level; long long probes, blueRounds, blues;')
s=s.replace('B chosen{},units{};', 'B chosen{},units{}; B pairs[1400];int np=0;')
s=s.replace('if(n==1)units=units|v;', 'if(n==1)units=units|v; if(n==2)pairs[np++]=v;')
s=s.replace(' int pick=-1;', '''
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
 int pick=-1;''')
s=s.replace('if(mode==0)s=-std::abs(q-92)/6;', 'if(mode==0)s=-(std::abs(q-92)/6);')
s=s.replace('if(mode==1)s=count(minus(a,cand));','if(mode==1)s=256*count(minus(a,cand))-std::abs(q-78);')
s=s.replace('order=atoi(argv[2]);','order=atoi(argv[2]);level=atoi(argv[3]);')
s=s.replace('maxdepth);}', 'maxdepth);printf("level %d bluerounds %lld blues %lld\\n",level,blueRounds,blues);}')
(dir/'pairs.cpp').write_text(s)
