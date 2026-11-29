from pathlib import Path
d=Path(__file__).resolve().parent
t=(d/'tree.cpp').read_text()
t=t.replace('AP aps[1100]; int na,mode;', 'AP aps[1100]; int na; thread_local int mode;').replace('long long nodes,branches,forces,leaves; int depth;', 'thread_local long long nodes,branches,forces,leaves; thread_local int depth;')
t=t.replace('if(mode>=2){','if(mode==2){')
t=t.replace('if(sc>score)', '''if(mode==3) sc=q; if(mode==4) sc=(p<0 ? 0 : (score==0?1:-1)); if(mode>=5){int ctr=mode-5;sc=-(abs(q-ctr)/6);}
 if(sc>score)''')
t=t.replace('int main(int argc,char**argv){mode=argc>1?atoi(argv[1]):2;', 'extern "C" void setup(){')
t=t[:t.index(' B r,a;for')]+''' }
extern "C" long long solve(int m, uint64_t* rp,uint64_t* ap){B r,a;for(int k=0;k<3;k++){r.x[k]=rp[k];a.x[k]=ap[k];}mode=m;nodes=0;dfs(r,a,0);return nodes;}
'''
(d/'policy.cpp').write_text(t)
