from pathlib import Path
s=Path('strong.cpp').read_text().replace('int n,look;','int n,look; size_t budget=2000;\nstruct More{};')
s=s.replace('int minimum=99;', 'if(data.size()>budget)throw More{};\n int minimum=99;')
i=s.index('dfs(0,0,ban,0);')
s=s[:i]+'''Mask blue=0;std::ofstream units(std::to_string(n)+"-units.txt");
 long total=0;
 for(int round=0;round<k;round++){
  for(int i=0;i<(int)moves.size();i++)if(!(moves[i]&~blue)){
   units<<"END "<<i<<"\\n";printf("%d nodes %ld units %d\\n",n,total,round);return 0;
  }
  std::vector<int> best;int chosen=-1;
  for(size_t cap=16;chosen==-1;cap*=4){
   budget=cap;
   for(int x=0;x<k;x++){
    if(blue&bit(x))continue;
    Ban next=ban;for(int j=0;j<k;j++)next[j]|=pairs[j][x];data.clear();
    try{dfs(bit(x),blue|ban[x],next,1);}catch(More&){continue;}
    if(chosen==-1||data.size()<best.size()){best=data;chosen=x;budget=best.size();}
   }
  }
  units<<chosen<<" "<<best.size();for(int y:best)units<<" "<<y;units<<"\\n";
  units.flush();total+=best.size(); blue|=bit(chosen);
 }
}
'''
Path('units.cpp').write_text(s)
