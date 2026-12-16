def f0(k,n):
 if n<2*k: return n*(n-1)//2
 return (2*k-1)*(n-1)//2
def target(k):
 n=8*k-3
 return (n*(n-1)-1)//6

from functools import lru_cache
@lru_cache(None)
def qbound(l,a,b):
 if not b or b==1:return 0
 return min((i-(a<=i)-(b<=i))*(l-1-i)-(i-(a<=i)-(b<=i))*(i-(a<=i)-(b<=i)-1)//2 for i in range(2,l//2+1))
@lru_cache(None)
def bound(l,u,D):
 ret=0
 for a in range(1,l+1):
  for b in range(1,min(a,l//2,l-a+1)+1):
   q=qbound(l,a,b)
   val=a+u-1
   if b>=2:val+=min((u-1)*(b-1),(l*u-a*max(0,D-a))*(b-1)//((D-b)*b))
   cut={8:4,10:5,12:5,14:6}.get(l,99)
   if b>=cut:
    d=D-b
    cap=(u-max(0,D-a))//d
    c=cut-1
    val=min(val,a+u-1+cap*(b-1)+(l*u-a*max(0,D-a)-cap*b*d)*(c-1)//((D-c)*c))
   ret=max(ret,val-q)
 return ret
def go(k):
 N=8*k-3
 vals=[f0(k,n) for n in range(4*k-1)]
 for n in range(4*k-1,N+1):
  a=vals[-1]
  for D in range(min((5*k-3)//3,(n+1)//3+1) if k>=30 else k+1,(n+1)//3+2):
   if 3*D>=n+2:break
   for l in range(4,2*k,2):
    if k<30 and any((2*(a+D))**2>(2*r-2)*2*(a+D)*n+(r-1)*(n-1)*n*n for r in [l//2+1] if r<=k):continue
    u=n-l
    s=(2*k-2)//l+1
    if s*D>n+(s-1)*l-1: continue
    x=a+D-vals[u]-l*(l-1)//2
    upper=bound(l,u,D) if k<=12 else u+l-1+u*(l-2)//(D-l//2)
    if x<=upper:break
   else:break
  vals.append(max(a+D-1,(n+1)**2//8))
 return vals

def check_masks(l,b):
 from itertools import combinations
 full=(1<<l)-1
 def shift(a,j):
  return ((a<<j)|(a>>(l-j)))&full
 for t in combinations(range(1,l),b-1):
  a=1+sum(1<<i for i in t)
  left,right=shift(a,1),shift(a,l-1)
  free=full&~(shift(a,2)|shift(a,l-2))
  for z in combinations([i for i in range(l) if free>>i&1],b):
   y=sum(1<<i for i in z)
   if (left&y).bit_count()>1 or (right&y).bit_count()>1:continue
   i,j=a&left,y&shift(y,1)
   assert i and j and (i|j).bit_count()>=2,(l,a,y)

def main():
 import sys
 if not __debug__:raise RuntimeError("enable assertions")
 print(sys.version)
 for l,b in [(8,4),(10,5),(12,5),(14,6)]:check_masks(l,b)
 print('mask tests passed')
 for k in range(7,215):
  v=go(k)
  assert v[-1]<=target(k)
  print(k,v[-1],target(k),target(k)-v[-1])
 print('checked 7..214')
if __name__=='__main__':main()
