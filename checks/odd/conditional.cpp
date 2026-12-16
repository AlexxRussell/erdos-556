#define main unused_cycles_main
#include "cycles.cpp"
#undef main
#include <functional>
struct Conditional:Threshold {
 using Threshold::Threshold;
 uint64_t tried=0, reps=0;
 void recurse(int from,int count,U mask){
  if(count>0){
   for(int i=from;i<=n-count;i++){
    if(!mask && i) break;
    if((mask & (bit((i+n-4)%n)|bit((i+4)%n))))continue;
    recurse(i+1,count-1,mask|bit(i));
   }
   return;
  }
  tried++;
  U rot=mask;
  for(int i=0;i<n;i++){
   rot=((rot<<1)&(bit(n)-1))|(rot>>(n-1));
   if(rot<mask)return;
  }
  reps++;
  graph[n]=mask;
  for(int i=0;i<n;i++)if(mask&bit(i))graph[i]|=bit(n);
  std::vector<Edge> L;
  for(auto [a,b]:chords)if(!hit(a,b,0,0))L.push_back({a,b});
  exclude(L,0);
  for(int i=0;i<n;i++)if(mask&bit(i))graph[i]^=bit(n);
  graph[n]=0;
 }
};
int main(int argc,char**argv){
 assert(argc==4);
 int k=atoi(argv[1]);
 Conditional c(k,2*k+3,atoi(argv[3]));
 c.recurse(0,atoi(argv[2]),0);
 std::cout<<k<<" "<<c.n<<" "<<argv[2]<<" "<<c.bound<<" "<<c.tried<<" "<<c.reps<<" "<<c.nodes<<std::endl;
}
