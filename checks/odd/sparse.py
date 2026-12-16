"""Sparse induced-subgraph induction. Every peeling row is rechecked."""
from math import comb
from collections import Counter

import cycles

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def target(k):
    return (comb(8*k+1, 2)-1)//3


def zarankiewicz(k):
    """Both orientations of the single-vertex deletion recurrence."""
    m = k+1
    z = {}
    bip = [0]*(8*k+2)
    for a in range(1, 3*k+1):
        for b in range(1, 3*k+1):
            bounds = [a*b]
            if a == b == m:
                bounds.append(m*m-k)
            if a > 1:
                bounds.append(a*z[a-1, b]//(a-1))
            if b > 1:
                bounds.append(b*z[a, b-1]//(b-1))
            z[a, b] = min(bounds)
            bip[a+b] = max(bip[a+b], z[a, b])
    for (a, b), v in z.items():
        assert v == z[b, a] and 0 <= v <= a*b
        if a >= m and b >= m:
            assert (a*b-v)*m*m >= k*a*b
    assert z[m,m] == m*m-k and bip[6*k] == z[3*k,3*k]
    if k <= 7:
        assert bip[6*k] == {5:168, 6:252, 7:348}[k]
    return bip


def brandt_kopylov(k, t):
    assert t >= 2*k+1 >= 5
    return max((t-1)**2//4+1, comb(2*k-1, 2) + 2*(t-2*k+1),
               k*t-comb(k+1, 2))


def splits(M, t):
    return max(max(M[a]+M[t-a] for a in range(1, t)),
               max(M[a]+M[t+1-a] for a in range(2, t)))


def small_masks(k, table):
    """Anchor a maximum mask. Test *labeled* second and third masks."""
    assert k in (6, 7)
    profiles = {
        6: [(533,24), (221,9), (133,5), (70,3), (23,1)],
        7: [(935,35), (228,9), (70,3), (46,2), (25,1), (9,1)]
    }[k]
    exceptions = {
        6: {(0,1,2,3,9):1, (0,1,2,8,9):1},
        7: {(0,1,2,3,9,10):34, (0,1,2,3,9,10,11):29,
            (0,1,2,3,9,11):28, (0,1,2,8,9,10):49, (0,1,2,8,9,11):28}
    }[k]
    counts = Counter()
    observed, exceptional = [], {}
    for ell, (_, f) in table.items():
        if f <= k-2:
            continue
        L = cycles.masks(k, ell)
        big = [A for A in L if len(A) >= k-1]
        reps = [A for A in big if A == cycles.canon(A, ell)]
        assert set(reps) == {cycles.canon(A, ell) for A in big}
        observed.append((len(big), len(reps)))
        counts['representatives'] += len(reps)
        for A in reps:
            pool = [B for B in L if 5 <= len(B) <= len(A)]
            counts['pair_tests'] += len(pool)
            mates = [B for B in pool if cycles.legal(k, ell, [A], B)]
            if not mates:
                continue
            assert ell == 2*k+3
            exceptional[A] = len(mates)
            if k == 6:
                assert len(A) == 5 and mates == [A]
            else:
                assert len(A) <= 7
            for B in mates:
                for C in mates:
                    counts['triple_tests'] += 1
                    assert not cycles.legal(k, ell, [A,B], C), (k, ell, A, B, C)
    assert observed == profiles and exceptional == exceptions
    assert counts['triple_tests'] == sum(i*i for i in exceptions.values())
    return dict(counts)


def small_cross(k, ell, u, f):
    # If a size >= k-1 occurs, all other masks have size <=4, except
    # possibly one at ell=2k+3. The exceptional pair total is <=10 or <=14.
    assert k in (6, 7) and u >= 0 and f <= k+1
    if u == 0:
        return 0
    pair = 0
    if ell == 2*k+3 and u >= 2:
        pair = (10 if k == 6 else 14) + 4*(u-2)
    return min(f*u, max((k-2)*u, f+4*(u-1), pair))


def induction(k, table, cross, fixed=None):
    """Construct a greedy schedule and certify every induction step."""
    N = 8*k+1
    assert list(table) == list(range(2*k+3, N+1, 2))
    bip = zarankiewicz(k)
    M = [comb(t, 2) for t in range(2*k+1)]
    counts = Counter()
    for t in range(2*k+1, N+1):
        base = max(bip[t], splits(M,t))
        if t <= 4*k:
            v = max(base, brandt_kopylov(k,t))
        else:
            v = max(base, M[-1]+k)
            # For a given ell it suffices to violate either the total-edge
            # lower bound or the minimum-degree lower bound.
            for ell, (h, f) in table.items():
                if ell > t:
                    break
                u = t-ell
                x = cross(k,ell,u,f)
                by_edges = ell+M[u]+h+x
                by_degree = M[-1]+2+(2*h+x)//ell
                v = max(v, min(by_edges, by_degree))
        if fixed is not None:
            v = fixed[t]
        M.append(v)
    for t in range(1, N+1):
        assert M[t] >= max(M[t-1], bip[t])
        assert all(M[a]+M[t-a] <= M[t] for a in range(1,t))
        assert all(M[a]+M[t+1-a] <= M[t] for a in range(2,t))
        if t <= 2*k:
            assert M[t] == comb(t,2)
        elif t <= 4*k:
            assert M[t] >= brandt_kopylov(k,t)
        else:
            d = M[t]-M[t-1]+1
            # Apply Voss–Zuluaga with the parameter k+1 <= d.
            assert d >= k+1 >= 3 and t >= 2*(k+1)+1
            for ell in range(2*k+3, t+1, 2):
                h, f = table[ell]
                u = t-ell
                req = M[t]+1-ell-M[u]
                need = max(req-h, (d-2)*ell-2*h)
                x = cross(k,ell,u,f)
                assert 0 <= x <= f*u
                counts['rows'] += 1
                if need <= f*u:
                    counts['joint'] += 1
                if k == 5 and need <= x:
                    # The separate three-copy test on precisely these rows
                    # is replayed by cycles.verify_cycles(5).
                    assert ell == 13 and 34 <= t <= 41
                    assert need > 2*u+4 and req-h-3*u >= 14
                    for size, cap in ((2,2), (5,6)):
                        assert (d-2)*size > cap+4*u+h-req
                else:
                    assert need > x, (k,t,ell,d,need,x)
    assert counts['rows'] == sum((t-2*k-1)//2 for t in range(4*k+1,N+1))
    return M, dict(counts)


def check_small(k):
    table = cycles.verify_cycles(k)
    if k == 5:
        # The eight residual rows and the repeated-mask inequalities are
        # independently checked by verify_cycles(5).
        fixed = [comb(t,2) for t in range(11)]+[46,48,51,55,60,66,73,81,90,91]
        for t in range(21,42):
            fixed.append(fixed[-1]+7+(t>=25)+(t>=29)+(t>=37))
        # For those eight rows, verify_cycles(5) proves strict infeasibility.
        def cross5(k,ell,u,f):
            return min(f*u, max(4*u, 2*u+4)) if ell in (13,15) else f*u
        M, counts = induction(k,table,cross5,fixed)
        assert M == fixed and M[-1] == 273
    else:
        cert = small_masks(k,table)
        M, counts = induction(k,table,small_cross)
        counts.update(cert)
    assert M[-1] <= target(k)
    return M, counts
