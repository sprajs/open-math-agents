#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
int k,m,w[27], worst,bestw[27]; long long countProfiles,over;
vector<vector<pair<int,int>>> cuts;
void search(int i,int rem){
  if(i==m-1){
    if(rem<1)return;
    w[i]=rem;
    ++countProfiles;
    int best=1000;
    for(const auto &cut:cuts){
      int cost=0;
      for(auto [a,b]:cut)cost+=w[a]*w[b];
      best=min(best,cost);
    }
    if(best>25)++over;
    if(best>worst){ worst=best; copy(w,w+m,bestw); }
    return;
  }
  for(w[i]=1;w[i]<=rem-(m-1-i);++w[i])search(i+1,rem-w[i]);
}
int main(int argc,char**argv){ const int order=argc>1 ? stoi(argv[1]):25;
 for(k=2;k<=8;++k){
   m=3*k-1;cuts.clear();worst=0;countProfiles=over=0;
   for(int s=0;s<m;++s){
     vector<pair<int,int>> cut;
     for(int i=0;i<m;++i)for(int j=i+k;j<m && j<i+2*k;++j)
       if(((i+m-s)%m<m/2)==((j+m-s)%m<m/2))cut.emplace_back(i,j);
     cuts.push_back(cut);
   }
   search(0,order);
   cout<<"rank "<<k<<" profiles "<<countProfiles<<" maximum "<<worst<<" above25 "<<over<<" witness";
   for(int i=0;i<m;++i)cout<<" "<<bestw[i];cout<<endl;
 }
}
