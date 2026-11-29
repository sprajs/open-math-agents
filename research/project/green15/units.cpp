#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <string>
#include <vector>

using Mask = unsigned __int128;
int count(Mask b) {return std::popcount((uint64_t)b) + std::popcount((uint64_t)(b>>64));}
int first(Mask b){return (uint64_t)b ? std::countr_zero((uint64_t)b) : 64+std::countr_zero((uint64_t)(b>>64));}
Mask bit(int x){return Mask(1)<<x;}
Mask pairs[104][104];
std::vector<Mask> moves;
std::vector<int> data;
int n,look; size_t budget=2000;
struct More{};
using Ban=std::array<Mask,104>;
void dfs(Mask reds,Mask blue,const Ban &ban,int level){
 if(data.size()>budget)throw More{};
 int minimum=99;
 std::vector<int> tie;
 std::vector<Mask> gaps;
 for(int i=0;i<(int)moves.size();i++){
  if(reds & moves[i])continue;
  Mask v=moves[i]&~blue;
  int k=count(v);
  if(!k){data.push_back(i);return;}
  if(k<minimum){tie.clear(); minimum=k;}
  if(k==minimum)tie.push_back(i);
  if(k<=6)gaps.push_back(v);
 }
 if(tie.empty())std::abort();
 int best=tie[0]; long bestScore=-1;
 long weights[104];std::fill(std::begin(weights),std::end(weights),-1);
 for(int id:tie){
  long score=0; Mask v=moves[id]&~blue;
  while(v){
   int x=first(v);v&=v-1;
   if(weights[x]<0){
    long s=count(ban[x]&~blue);
    for(Mask g:gaps){
     if(g&bit(x))continue;
     int k=count(g&~ban[x]);
     if(!k){s+=1000000;break;}
     if(k==1)s+=look*20;
     if(k==2)s+=look*2;
    }
    weights[x]=s;
   }
   score+=weights[x];
  }
  if(score>bestScore){best=id;bestScore=score;}
 }
 data.push_back(best);
 Mask avail=moves[best]&~blue;
 while(avail){
  int x=first(avail);Mask v=bit(x);avail-=v;
  Ban next=ban;
  for(int j=0;j<(n+1)/2;j++)next[j]|=pairs[j][x];
  dfs(reds|v,blue|ban[x],next,level+1);
  blue|=v;
 }
}
int main(int argc,char **argv){
 n=atoi(argv[1]);look=atoi(argv[2]);int k=(n+1)/2;
 auto fold=[](int x){return std::min(x,n-1-x);};
 for(int d=1;2*d<n;d++)for(int a=0;a+2*d<n;a++){
  std::vector<int> c={fold(a),fold(a+d),fold(a+2*d)};
  std::sort(c.begin(),c.end());c.erase(std::unique(c.begin(),c.end()),c.end());
  for(int x:c)for(int y:c)if(x!=y||c.size()<3)for(int z:c)if(z!=x&&z!=y)pairs[x][y]|=bit(z);
 }
 for(int d=1;14*d<n;d++)for(int a=0;a+14*d<n;a++){
  Mask m=0;for(int t=0;t<15;t++)m|=bit(fold(a+t*d));moves.push_back(m);
 }
 std::sort(moves.begin(),moves.end(),[](Mask a,Mask b){int x=count(a),y=count(b);return x<y||(x==y&&a<b);});
 moves.erase(std::unique(moves.begin(),moves.end()),moves.end());
 Ban ban={};for(int j=0;j<k;j++)ban[j]=pairs[j][j];Mask blue=0;std::ofstream units(std::to_string(n)+"-units.txt");
 long total=0;
 for(int round=0;round<k;round++){
  for(int i=0;i<(int)moves.size();i++)if(!(moves[i]&~blue)){
   units<<"END "<<i<<"\n";printf("%d nodes %ld units %d\n",n,total,round);return 0;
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
  units<<chosen<<" "<<best.size();for(int y:best)units<<" "<<y;units<<"\n";
  units.flush();total+=best.size(); blue|=bit(chosen);
 }
}
