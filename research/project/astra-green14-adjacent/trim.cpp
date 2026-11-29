#define main probe_entry
#define imported_main unused_imported_main
#include "probe_for_trim.hpp"
#undef main
// A proof tree may be replaced by any child that refutes the larger assignment.
int child[750000][2],sz[750000],point[750000],ni,cut;FILE*input,*output;
int load(){int q=fgetc(input);if(q==255)return 0;if(q<0)abort();int k=++ni;point[k]=q;child[k][0]=load();child[k][1]=load();sz[k]=1+sz[child[k][0]]+sz[child[k][1]];return k;}
Open red(Open s,int q){add(s.a,s.r,q);s.r.set(q);return s;}
Open blue(Open s,int q){s.a.drop(q);return s;}
bool attempt(Open s,int t){
 if(!propagate(s,false))return true;
 if(!t)return false;
 int p=point[t];if(s.r.has(p))return attempt(s,child[t][0]);if(!s.a.has(p))return attempt(s,child[t][1]);
 return attempt(red(s,p),child[t][0])&&attempt(blue(s,p),child[t][1]);
}
int trim(Open s,int t){
 if(!propagate(s,false))return 0;if(!t)abort();int p=point[t];
 if(s.r.has(p))return trim(s,child[t][0]);if(!s.a.has(p))return trim(s,child[t][1]);
 int a=trim(red(s,p),child[t][0]),b=trim(blue(s,p),child[t][1]);
 for(int k:{sz[a]<sz[b]?a:b,sz[a]<sz[b]?b:a})if(k&&sz[k]<=cut&&attempt(s,k))return k;
 child[t][0]=a;child[t][1]=b;sz[t]=1+sz[a]+sz[b];return t;
}
void emit(int t){if(!t){fputc(255,output);return;}fputc(point[t],output);emit(child[t][0]);emit(child[t][1]);}
int main(int argc,char**argv){init();cut=atoi(argv[1]);FILE*f=fopen(argv[2],"r");input=fopen(argv[3],"rb");output=fopen(argv[4],"wb");int i,n;long long total=0;
 while(fscanf(f,"%d %d",&i,&n)==2){Open s{};for(B*b:{&s.r,&s.a})for(auto &u:b->x){unsigned long long v;if(fscanf(f,"%llu",&v)!=1)abort();u=v;}int k=load();k=trim(s,k);emit(k);total+=sz[k];}if(fgetc(input)!=EOF)abort();printf("original %d trimmed %lld cap %d\n",ni,total,cut);}
