"""Direct unpruned finite audit. All menus, every split, individual paths, unordered triples.

This computation obtains its own M table and applies neither manuscript prune.
Only comparison() calls the independent recurrence evaluator.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb


def ex(k,n):
    if n >= 4*k-2:
        return n**2//4
    if not n:
        return 0
    full, remainder = divmod(n-1,2*k-1)
    return full * comb(2*k,2) + comb(1+remainder,2)


def limits(k,t,j,H):
    if t==0:
        for ell in range(2*k-1,2*k-7,-1):
            yield H,H+1,ell-H-1,ell
    else:
        for h in (H+1,H):
            yield h,2*t+j+h,2*k+1-(t+j+2+h),2*k+1


def least_d(k,n,prior,t,j,high,H):
    # Increase d from the padding lower bound until every actual test passes.
    d = 2*t+j+H+2
    for h,s,R,m in limits(k,t,j,H):
        assert R > 0 and n-s >= max(5,R+2)
        while 2*(d-s)-2 < R:
            d += 1
    while True:
        if t == 1 and not j:
            pivot = d if not high else max(d,(2*(prior+d)-1)//n+1)
            ok = (pivot-2)*(2*d-6-(H-1)) > (n-3)*(H+1)
        elif j:
            ok = 2*(d-1)*(d-4) > (n-4)*(H+1)
        elif t:
            ok = 2*(d-2)**2 > (H+1)*(n-2*t-1)
        else:
            ok = 2*(d-1)*(d-2) > (n-2)*(H+1)
        if ok:
            return d
        d += 1


def blocks(size,L,b):
    cycles,r = divmod(size,L)
    return cycles*b + (r if r < b else b)


def direct_rows(k,t,j,H):
    result = []
    for h,s,R,m in limits(k,t,j,H):
        ceiling = (6*k if t==0 else 8*k+1)-s
        for p in range(ceiling-1,R-1,-1):
            if (not t and ((p-m)%2 == 0 or p < m+1)) or (t and p < m-t-j):
                continue
            z = p+1
            g = p-R
            w = (g+2)//2+1
            inside = p
            for length in range(g+2,p+1):
                inside += blocks(z-length,w,2)
            cap = 3 if t==1 else 2
            outside = blocks(z,g+3,cap)
            if not t:
                reserved = z*(1+h//2)
            else:
                L = p+2+(t+j+1)-m
                assert L >= 3
                reserved = z*(2*t+j)
                for f in range(h):
                    reserved += blocks(z,L+h-f,L)
                if t > 1:
                    reserved = min(reserved,z*(h//2+3))
            assert reserved <= s*z
            result.append((z+s,z,inside+reserved,outside))
    return result


def compute(k):
    N = 8*k+1
    M = [ex(k,x) for x in range(4*k)]
    degrees, answer, paths = {}, {}, {}
    stats = Counter()
    for n in range(4*k,N+1):
        cases = [(t,0,False) for t in range(int(n>6*k),7)]
        if k <= 39:
            cases += [(1,1,False),(1,0,True)]
        for t,j,high in cases:
            offers = [ex(k,n)]
            if t>1:
                offers.append(M[n-1]+(n+n)//(2*t+1))
            for H in range(24,3,-1):
                if k >= 40 and H not in (20,16,12):
                    continue
                if (k <= 39 and H > 2*k-8) or (t == 0 and H%2):
                    continue
                u = 2*t+j+H+3
                if n-u < 2 or 2*k+1 <= u-t:
                    continue
                d = least_d(k,n,M[n-1],t,j,high,H)
                degrees[n,t,j,high,H] = d
                bound = M[n-1]+d-1
                # Use the OTHER side as loop variable.
                for b in range((n-u+1)//2,n-u):
                    a = n-u-b
                    if a-1+u < d:
                        continue
                    assert 1 <= a <= b and b+u < n and a+u < n
                    fee = min(M[a+u]-(2*t+j+H-2+H//2),comb(a,2)+a*u)
                    bound = max(bound,M[b+u]+fee)
                key = t,j,H
                if key not in paths:
                    paths[key] = direct_rows(k,t,j,H)
                for used,z,base,rate in paths[key]:
                    if used <= n:
                        total = M[n-z]+base+rate*(n-used)
                        if total > bound:
                            bound = total
                offers.append(bound)
            answer[n,t,j,high] = min(offers)
        maximum = max(M[i]+M[n-i] for i in range(1,n//2+1))
        maximum = max(maximum,M[-1]+(2*n)//15)
        tri = answer[n,1,0,False]
        if k <= 39:
            tri = min(tri,max(answer[n,1,0,True],answer[n,1,1,False]))
        maximum = max(maximum,tri,answer.get((n,0,0,False),0))
        M.append(max(maximum,*(answer[n,t,0,False] for t in range(2,7))))
    costs = {0:M[-1]}
    for s in range(4*k,6*k-1):
        r = N-s
        # Directly maximize over v instead of taking a positive part.
        costs[s] = s*s//4 + r + ex(k,r) + max((6*k-s-k+1)*v for v in range(s-4*k+1))
    top = max(costs[a]+costs[b]+costs[c] for a,b,c in combinations_with_replacement(costs,3)
              if a+b+c <= 2*N+8)
    stats.update(orders=N+1-4*k,base=4*k,thresholds=len(degrees),types=len(answer),
                 unpruned_tables=len(paths),unpruned_rows=sum(map(len,paths.values())))
    return M,degrees,answer,paths,costs,top,stats


def comparison(k):
    M,ds,ans,paths,costs,top,stats = compute(k)
    from verify_odd_tail_k14 import Sweep
    trial = Sweep(k)
    row = trial.run()
    for name,x,y in [('degrees',ds,trial.ds),('types',ans,trial.cases),('F',costs,trial.F)]:
        assert x.keys() == y.keys(), (k,name,x.keys() ^ y.keys())
        for key,value in x.items():
            assert value == y[key],(k,name,key,value,y[key])
    for n,value in enumerate(M):
        assert value == trial.M[n], (k,n,value,trial.M[n])
    assert top == row[4],(k,top,row)
    for key,rows in trial.tables.items():
        assert Counter(paths[key]) == Counter(rows), (k,key)
    stats.update(used_tables=len(trial.tables),used_rows=sum(map(len,trial.tables.values())))
    return row,stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be active')
    totals = Counter()
    for k in range(13,101):
        row,stats = comparison(k)
        print('match',*row,stats['unpruned_tables'],stats['unpruned_rows'],flush=True)
        if 14 <= k < 100:
            totals.update(stats)
    print('PASS unpruned k=14..99',dict(totals))
