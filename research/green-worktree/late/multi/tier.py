from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
s=(d/'gen.cpp').read_text().replace('int dfs(B r,B a,int dep,int hint=-1)', 'int cut,lim; long long tierHit,fullHit; int dfs(B r,B a,int dep,int hint=-1)')
s=s.replace('auto &b=aps[i].b;if((b.x[0]&r.x[0])','if(hint<0 && i==ends[cut] && best<=lim){++tierHit;break;}auto &b=aps[i].b;if((b.x[0]&r.x[0])',1)
s=s.replace('if(!n)return 1;', 'if(!n){if(hint<0 && i<ends[cut])++tierHit;return 1;}',1)
s=s.replace('if(id<0){fail','if(hint<0)++fullHit;if(id<0){fail',1)
s=s.replace('init();policy=atoi(argv[1]);cap=14;', 'init();cut=atoi(argv[6]);lim=atoi(argv[7]);policy=atoi(argv[1]);cap=14;')
s=s.replace('fclose(f);printf','fclose(f);fprintf(stderr,"tier %lld nonzero %lld\\n",tierHit,fullHit);printf')
(d/'tier.cpp').write_text(s);subprocess.run(['g++','-O3','-march=native',d/'tier.cpp','-o',d/'tier'],check=True)
