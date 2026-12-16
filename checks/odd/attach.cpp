// Local certificate for X <= p*u+b for u>=umin and minimum degree >= k+1.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <cstdlib>
using namespace std;
using U=uint64_t;
U bit(int x){return U(1)<<x;}
int pop(U x){return popcount(x);}
struct Check {
 int k,n,p,b,mn,mx;
 U g[64]{};
 U full;
 vector<U> pinned;
 long long nodes[12]{}, weighted[12]{};
 int fail=0, maxdepth;
 Check(int k,int n,int p,int b,int mn,int depth):
  k(k),n(n),p(p),b(b),mn(mn),mx(8*k+1-n),full(bit(n)-1),maxdepth(depth){
   assert(k>=5 && n>=2*k+3 && n%2 && n+depth<63 && depth<=10 && mn>=depth && mx>=mn);
   for(int i=0;i<n;i++) g[i]=bit((i+1)%n)|bit((i+n-1)%n);
 }
 bool path(int i,int j,int lo,int hi,U seen=0){
   if(i==j)return lo<=0 && lo%2==0;
   if(!hi)return false;
   seen|=bit(i);
   for(U nb=g[i]&~seen;nb;nb&=nb-1)
    if(path(countr_zero(nb),j,lo-1,hi-1,seen))return true;
   return false;
 }
 // Canonical first label only. All other labels retain their positions.
 bool canonical(U A){
   U refl=0;
   for(int i=0;i<n;i++)if(A&bit(i))refl|=bit(n-1-i);
   for(U T:{A,refl})for(int i=0;i<n;i++){
     if(T<A)return false;
     T=((T<<1)&full)|(T>>(n-1));
   }
   return true;
 }
 void masks(U A,U nb,U* ok,int cap,vector<U>& out){
   out.push_back(A);
   if(pop(A)==cap)return;
   for(;nb;nb&=nb-1){
     int i=countr_zero(nb);
     masks(A|bit(i),(nb&(nb-1))&ok[i],ok,cap,out);
   }
 }
 bool visit(int sum,U used){
   const int s=pinned.size();
   ++nodes[s];
   U ok[64]{};
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
    if(!path(i,j,2*k-1,n-4))ok[i]|=bit(j);
   vector<U>L;
   masks(0,full,ok,s?pop(pinned.back()):n,L);
   int top=0;
   for(U B:L)top=max(top,pop(B));
   auto within=[&](int rest,int constant,int scale){
     for(int u:{mn,mx})if((u-s)*rest+constant>scale*(p*u+b))return false;
     return true;
   };
   if(within(top,sum,1))return true;
   if(s>=2){
     int inc[64]{};
     for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(j-i!=n-1 && !path(i,j,2*k,n-3)){inc[i]++;inc[j]++;}
     U heavy=0;
     for(U B:L)if(pop(B)>=p+1)heavy|=B;
     for(U S:{full^used,full^heavy,full^pinned[0]}){
       int need=pop(S)*(k-1);
       for(U T=S;T;T&=T-1)need-=inc[countr_zero(T)];
       for(U A:pinned)need-=pop(A&S);
       if(need<=0)continue;
       for(int denominator=1;denominator<=5;denominator++)for(int numerator=1;numerator<=6;numerator++){
         int w=0;
         for(U B:L)w=max(w,pop(B)*denominator+pop(B&S)*numerator);
         if(within(w,sum*denominator-need*numerator,denominator)){
           ++weighted[s];return true;
         }
       }
     }
   }
   if(s==maxdepth){
     if(fail++<3){cerr<<"FAIL at";for(U A:pinned)cerr<<" "<<A;cerr<<" top "<<top<<" sum "<<sum<<"\n";}
     return false;
   }
   for(U B:L){
     if(within(pop(B),sum,1))continue;
     if(!s && !canonical(B))continue;
     if(s>=2 && pop(B)==pop(pinned.back()) && B<pinned.back())continue;
     pinned.push_back(B);
     g[n+s]=B;
     for(U T=B;T;T&=T-1)g[countr_zero(T)]|=bit(n+s);
     if(!visit(sum+pop(B),used|B))return false;
     for(U T=B;T;T&=T-1)g[countr_zero(T)]^=bit(n+s);
     g[n+s]=0;
     pinned.pop_back();
   }
   return true;
 }
};
int main(int argc,char**argv){
 assert(argc==7);
 Check C(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]),atoi(argv[6]));
 bool valid=C.visit(0,0);
 for(int i=1;i<=6;i++)cout<<argv[i]<<' ';
 for(int i=0;i<=C.maxdepth;i++)cout<<C.nodes[i]<<' '<<C.weighted[i]<<' ';
 cout<<(valid?"PASS":"FAIL")<<endl;
 return valid?0:1;
}
