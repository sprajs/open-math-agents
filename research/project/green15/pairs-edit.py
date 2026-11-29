from pathlib import Path
s=Path('units.cpp').read_text()
i=s.index('Mask blue=0;std::ofstream units')
s=s[:i]+'''Mask blue=0;std::ofstream out(std::to_string(n)+"-p"+std::to_string(look)+".txt");
 long total=0;int num=0;size_t cap=look;
 for(;;){
  bool changed=false;
  for(int diff=0;diff<k;diff++)for(int x=0;x+diff<k;x++){
   int y=x+diff;
   for(int i=0;i<(int)moves.size();i++)if(!(moves[i]&~blue)){
    out<<"END "<<i<<"\\n";printf("%d nodes %ld rules %d\\n",n,total,num);return 0;
   }
   if((blue&(bit(x)|bit(y)))||(ban[x]&bit(y)))continue;
   Ban next=ban;for(int j=0;j<k;j++)next[j]|=pairs[j][x]|pairs[j][y];
   data.clear();budget=cap;
   try{dfs(bit(x)|bit(y),blue|ban[x]|ban[y]|pairs[x][y],next,2);}catch(More&){continue;}
   out<<x<<" "<<y<<" "<<data.size();for(int z:data)out<<" "<<z;out<<"\\n";
   num++;total+=data.size();changed=true;
   if(x==y)blue|=bit(x);else{ban[x]|=bit(y);ban[y]|=bit(x);}
  }
  out.flush();if(!changed)cap*=2;
 }
}
'''
Path('pairstree.cpp').write_text(s)
