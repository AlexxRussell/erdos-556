"""Integer certificate for the even cycles. Small orders, Section 7."""
from functools import cache, reduce
from itertools import combinations
from math import comb
from operator import or_
import sys

if not __debug__:
    raise SystemExit("assertions must be enabled")

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def cliques(P, left, chosen=0):
    """All masks of mutually compatible positions, including empty (Lemma 13)."""
    yield chosen
    for i in bits(left):
        left ^= 1 << i
        yield from cliques(P, left & P[i], chosen | (1 << i))

def distance_cap(k, m, H=None):
    # Lemma 12. Count starts of oriented chords, including both for a diameter.
    h = 0
    for d in range(2, m//2+1):
        if d%2 and d <= m-2*k+1:
            continue
        cap = 2 if d == 2 else 2*(m//4)
        if H is not None:
            cap = min(cap, sum(H[i] >> ((i+d)%m) & 1 for i in range(m)))
        h += cap // (1 + (2*d == m))
    if m >= 4*k-2:
        h = min(h, (k-1)*m//2)
    return h

def tables(k, m, q, limit):
    # Lemmas 13-14. T is an ordered tuple of masks on the m-cycle.
    F = (1 << m)-1
    cycle = [(1 << ((i+1)%m)) | (1 << ((i-1)%m)) for i in range(m)]

    def paths(T, edge=None):
        G = cycle.copy()
        for A in T:
            for i in bits(A):
                G[i] |= 1 << len(G)
            G.append(A)
        if edge is not None:
            x, y = edge
            G[x] |= 1 << y
            G[y] |= 1 << x
        Q = (1 << len(G))-1
        H, P = [], []
        def dfs(i, used, d):
            nonlocal one, two
            if d >= 2*k-2:
                if d%2:
                    one |= 1 << i
                else:
                    two |= 1 << i
            if d < m-3:
                for j in bits(G[i] & ~used):
                    dfs(j, used | (1 << j), d+1)
        for i in range(len(G)):
            one = two = 0
            dfs(i, 1 << i, 0)
            H.append(Q & ~(one | G[i] | (1 << i)))
            P.append(Q & ~(two | (1 << i)))
        return H, P

    def chord_bounds(T, H):
        edges = [(i,j) for i in range(m) for j in bits(H[i] & F) if i < j]
        conflict = [0]*len(edges)
        for i, edge in enumerate(edges):
            W, _ = paths(T, edge)
            for j, (x,y) in enumerate(edges[:i]):
                if not (W[x] >> y & 1):
                    conflict[i] |= 1 << j
                    conflict[j] |= 1 << i

        @cache
        def alpha(S):
            if not S:
                return 0
            j = max(bits(S), key=lambda j: (conflict[j] & S).bit_count())
            if not conflict[j] & S:
                return S.bit_count()
            S ^= 1 << j
            return max(alpha(S), 1+alpha(S & ~conflict[j]))

        def incidence(R):
            touch = inside = 0
            for i, (x,y) in enumerate(edges):
                a, b = R >> x & 1, R >> y & 1
                if a or b:
                    touch |= 1 << i
                if a and b:
                    inside |= 1 << i
            return alpha(touch) + alpha(inside)

        return alpha((1 << len(edges))-1), incidence

    def visit(T):
        H, P = paths(T)
        Q = (1 << len(H))-1
        E = Q ^ F
        cap = T[-1].bit_count() if T else m
        h = distance_cap(k,m,H)
        if m <= 12 or (m == 14 and k == 6 and T):
            hh, incidence = chord_bounds(T,H)
            h = min(h, hh)
        B = [b for b in cliques(P,F) if b.bit_count() <= cap]
        s = max(map(int.bit_count,B))
        r = min(q,s) if len(T) < limit else s
        cuts = []
        extra = None
        if T and m <= 12:
            U = [b for b in cliques(P,Q) if (b & F).bit_count() <= r]
            sets = {E,Q} | {1 << i for i in bits(E)}
            for A in T:
                sets.update((F ^ A, Q ^ A))
            for j in range(1,r+1):
                sets.add(F ^ reduce(or_, (b for b in B if j <= b.bit_count() <= r), 0))
            for R in sorted(sets - {0}):
                deg = 2*(R & F).bit_count() + incidence(R & F)
                deg += sum((A & R).bit_count() + (A.bit_count() if R >> i & 1 else 0)
                           for i,A in enumerate(T,m))
                deg += sum((H[i] & E).bit_count() for i in bits(R & E))
                for c,z in ((0,1),(1,1),(2,1),(1,2),(1,3),(1,4)):
                    y = max(c*(b & F).bit_count()+z*(b & R).bit_count() for b in U)
                    cuts.append((R.bit_count(), deg, c, z, y))
            extra = (sum((H[i] & E).bit_count() for i in bits(E))//2, max(map(int.bit_count,U)))
        yield m, h, sum(map(int.bit_count,T)), r, cuts, T, extra
        if r < s:
            for b in B:
                if b.bit_count() <= q:
                    continue
                if not T and b != min(((b << j) | (b >> (m-j))) & F for j in range(m)):
                    continue
                if len(T) >= 2 and b.bit_count() == cap and b > T[-1]:
                    continue
                yield from visit(T+(b,))

    H, P = paths(())
    for i in range(m):
        for j in range(m):
            d = (j-i)%m
            bad = lambda a: a%2 == 0 and 2*k <= a <= m-2
            assert bool(H[i] >> j & 1) == (1 < d < m-1 and not bad(d+1) and not bad(m-d+1))
            assert bool(P[i] >> j & 1) == (i != j and not bad(d+2) and not bad(m-d+2))
    yield from visit(())

def rows_for(k,N):
    rows = []
    for m in range(2*k+2,N+1,2):
        if m < max(14,4*k-4):
            q = {3:2, 4:2, 5:3, 6:3}[k]
            depth = {(3,8):8,(4,10):3}.get((k,m), 2 if k <= 5 else 1)
            rows.extend(tables(k,m,q,depth))
        else:
            rows.append((m,distance_cap(k,m),0,4 if m >= 4*k-4 else m//2,(),(),None))
    assert {r[0] for r in rows} == set(range(2*k+2,N+1,2))
    return rows

def long_cap(rows,v,n,base):
    # Lemmas 12-14. All comparisons are monotone in the hypothetical edge count.
    top = base
    for m,h,a,r,cuts,T,extra in rows:
        u = n-m
        t = u-len(T)
        if t < 0:
            continue
        X = a+t*r
        while top < m+h+X+v[u]:
            M = top+1
            D = M-v[n-1]
            if 2*h+X < (D-2)*m:
                break
            if extra and M > v[t]+m+h+a+extra[0]+extra[1]*t:
                break
            if any(c*(M-v[u]-m-h-a)+z*(D*size-deg) > y*t for size,deg,c,z,y in cuts):
                break
            top += 1
    return top


def finite(k):
    N = 8*k-3
    v = [comb(n,2) for n in range(2*k)]
    rows = rows_for(k,N)
    assert len(rows) == {3:329,4:764,5:60,6:71}[k]
    for n in range(2*k,N+1):
        base = max(v[-1]+k-1,max(v[i]+v[n+1-i] for i in range(2,(n+1)//2+1)))
        assert base >= n*(k-1)
        v.append(long_cap(rows,v,n,base))
    assert len(v)==N+1
    return len(rows),v

if __name__ == "__main__":
    for k in range(3,7):
        rows,v = finite(k)
        N = 8*k-3
        print(k,rows,v,(N*(N-1)-1)//6,flush=True)
        assert v[-1] == {3:69,4:132,5:217,6:317}[k]
        assert 6*v[-1] < N*(N-1)
