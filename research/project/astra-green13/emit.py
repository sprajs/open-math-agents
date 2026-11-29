from pathlib import Path
base=Path(__file__).resolve().parent
p=(base/'tree.cpp').read_text().replace('void dfs(','''FILE *traceFile;
void dfs(''')
p=p.replace('if(best==0){leaves++;return;}','if(best==0){fputc(0,traceFile);leaves++;return;}')
p=p.replace('B r2=r;', '''int rank=0;for(int i=0;i<13 && aps[choice].p[i]!=p;++i)rank+=a.has(aps[choice].p[i]);
 fputc(best==1?1:2+rank,traceFile);fputc(p,traceFile);B r2=r;''')
p=p.replace('mode=argc','traceFile=fopen(argv[2],"wb");mode=argc')
(base/'emit.cpp').write_text(p)
