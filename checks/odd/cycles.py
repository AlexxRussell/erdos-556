"""Local certificates for a shortest odd cycle of length >= 2k+1."""

from functools import cache
from itertools import combinations


@cache
def masks(k, ell):
    """All labeled masks, empty included, sorted internally."""
    assert 2*k+3 <= ell and ell % 2
    bad = [{(a + sign*r) % ell for sign in (1, -1)
            for r in range(2*k-1, ell-3, 2)} for a in range(ell)]
    out = []

    def visit(A, candidates):
        out.append(A)
        for i, v in enumerate(candidates):
            visit(A + (v,), [w for w in candidates[i+1:] if w not in bad[v]])

    visit((), list(range(ell)))
    return out


def canon(A, ell):
    """Lexicographically first sorted representative under the dihedral group."""
    return min((tuple(sorted(s*(v-a) % ell for v in A))
                for a in A for s in (1, -1)), default=())


def _ring(ell, extras):
    g = [{(v-1) % ell, (v+1) % ell} for v in range(ell)]
    for A in extras:
        for v in A:
            g[v].add(len(g))
        g.append(set(A))
    return g


def _path(g, a, b, lo, hi, seen=0):
    if a == b:
        return lo <= 0 and lo % 2 == 0
    if hi == 0:
        return False
    seen |= 1 << a
    for v in g[a]:
        if not seen & (1 << v) and _path(g, v, b, lo-1, hi-1, seen):
            return True
    return False


@cache
def _bad_pairs(k, ell, extras):
    g = _ring(ell, extras)
    return {(i, j) for i, j in combinations(range(ell), 2)
            if _path(g, i, j, 2*k-1, ell-4)}


def legal(k, ell, extras, mask):
    """Whether a new vertex with this mask introduces no forbidden cycle."""
    bad = _bad_pairs(k, ell, tuple(tuple(A) for A in extras))
    return all(pair not in bad for pair in combinations(sorted(mask), 2))


def legal_edge(k, ell, extras, i, j):
    """Whether a new chord ij introduces no forbidden cycle."""
    g = _ring(ell, extras)
    assert i != j and j not in g[i]
    return not _path(g, i, j, 2*k, ell-3)


def _c11():
    """Check the C11 compatibility, incidence and arithmetic regression."""
    for n, expected in [(13, 6), (15, 3)]:
        L = masks(5, n)
        reps = {canon(A, n) for A in L if len(A) >= 5}
        assert len(reps) == expected
        for A in reps:
            assert A in L
            assert all(len(B) <= 2 for B in L if legal(5, n, [A], B))

    L = masks(5, 13)
    four = [A for A in L if len(A) == 4]
    consecutive = (0, 1, 2, 3)
    test = {
        consecutive: ({6, 10}, 2),
        (0, 1, 3, 11): (set(range(5, 10)), 6),
        (0, 2, 5, 7): (set(range(8, 13)), 6),
    }
    counts = {
        consecutive: 22, (0, 1, 2, 7): 4, (0, 1, 3, 6): 2,
        (0, 1, 3, 8): 0, (0, 1, 3, 11): 5, (0, 1, 6, 7): 3,
        (0, 1, 6, 8): 0, (0, 2, 5, 7): 3, (0, 2, 5, 8): 0,
        (0, 2, 5, 10): 0,
    }
    assert {canon(A, 13) for A in four} == counts.keys()
    for A, count in counts.items():
        mates = [B for B in four if legal(5, 13, [A], B)]
        assert len(mates) == count
        if A == consecutive:
            assert sum(canon(B, 13) == consecutive for B in mates) == 5
        else:
            assert count <= 5
        assert (A in mates) == (A in test)
        if A not in test:
            continue
        S, limit = test[A]
        assert S.isdisjoint(A)
        extras = [A] * 3
        assert legal(5, 13, extras[:2], A)
        assert all(len(S.intersection(B)) + len(B) <= 4
                   for B in L if legal(5, 13, extras, B))
        incidence = sum(len(S.intersection((i, j)))
                        for i, j in combinations(range(13), 2)
                        if j-i not in (1, 12) and legal_edge(5, 13, extras, i, j))
        assert incidence == limit

    M = [t*(t-1)//2 for t in range(11)] + [46,48,51,55,60,66,73,81,90,91]
    for t in range(21, 42):
        M.append(M[-1] + 7 + (t >= 25) + (t >= 29) + (t >= 37))
    remaining = []
    for n in range(13, 42, 2):
        h, f = {13: (12, 6), 15: (12, 6), 17: (9, 5)}.get(n, (8, 4))
        for t in range(max(21, n), 42):
            u = t-n
            d = M[t]-M[t-1]+1
            req = M[t]+1-n-M[u]
            need = max(req-h, (d-2)*n-2*h)
            if need > f*u or (n <= 15 and need > max(4*u, 2*u+4)):
                continue
            remaining.append((t, n))
            assert n == 13 and need > 2*u+4
            assert req-h-3*u >= 14 > 1+2*5
            for S, cap in test.values():
                assert (d-2)*len(S) > cap + 4*u + h - req
    assert remaining == [(t, 13) for t in range(34, 42)]
    assert M[41] == 273


def _check_row(k, n, line):
    # Each claimed optimum has a lower witness independently replayed by DFS.
    ell, h, nodes, *ends = map(int, line.split())
    assert ell == n and nodes >= h+1 and len(ends) == 2*h
    g = _ring(n, ())
    for i, j in zip(ends[::2], ends[1::2]):
        assert 0 <= i < n and 0 <= j < n and i != j and j not in g[i]
        assert not _path(g, i, j, 2*k, n-3)
        g[i].add(j)
        g[j].add(i)
    L = masks(k, n)
    A = max(L, key=len)
    assert legal(k, n, (), A)
    f = len(A)
    if k == 5:
        assert (h, f) == {13:(12,6), 15:(12,6), 17:(9,5)}.get(n, (8,4))
    return h, f


def spacing(k, ell):
    """Spacing upper bound for chords, valid without any mask premise."""
    assert ell % 2 and ell >= 2*k+3
    m = (ell-2*k-1)//2
    short = min((m+1)//2, k-1)
    return 2*short + (k-1-short)*(2*ell//(m+3))


# Rows = (ell, upper bound, quota, prefix calls, anchor orbits, extension nodes)
_THRESHOLDS = {
    8: [(19,32,6,8269,240,252), (21,32,6,3484,62,62)],
    9: [(21,40,6,21240,825,1269), (23,40,6,8479,201,201)],
    10: [(23,50,7,73645,1733,1982), (25,50,7,22471,248,248)],
    11: [(25,65,8,211353,2929,2936), (27,60,7,53121,816,816)],
    12: [(27,85,9,631956,5114,5114), (29,88,9,141152,323,323)],
    13: [(29,97,9,1510058,17892,17892), (31,97,9,329251,1228,1228)],
}


def _threshold_table(k, ns, exe, env):
    from subprocess import run
    thresholds = _THRESHOLDS[k]
    assert [row[0] for row in thresholds] == list(ns[:2])
    bounds = {}
    for row in thresholds:
        n, h, quota = row[:3]
        assert quota == 1+(h-2)//(k-2)
        result = run([exe, str(k), str(n), str(h), '1'], check=True,
                     env=env, stdout=-1, text=True)
        assert tuple(map(int, result.stdout.split())) == row
        bounds[n] = h
    table = {}
    for n in ns:
        L = masks(k, n)
        A = max(L, key=len)
        assert legal(k, n, (), A)
        table[n] = (bounds.get(n, spacing(k, n)), len(A))
    return table


@cache
def verify_cycles(k):
    """Recompute, verify and return the complete ell -> (h,f) table."""
    import os
    from pathlib import Path
    from subprocess import run
    from tempfile import TemporaryDirectory

    if not __debug__:
        raise RuntimeError('This verifier requires assertions. Disable optimization.')
    assert 5 <= k <= 13
    base = Path(__file__).resolve().parent
    ns = range(2*k+3, 8*k+2, 2)
    with TemporaryDirectory(dir=base, prefix='cycles-') as tmp:
        env = dict(os.environ, TMPDIR=tmp, CLANG_MODULE_CACHE_PATH=tmp+'/cache')
        exe = tmp+'/chords'
        run(['c++', '-std=c++20', '-O3', str(base/'cycles.cpp'), '-o', exe],
            env=env, check=True)
        if k >= 8:
            return _threshold_table(k, ns, exe, env)
        result = run([exe, str(k), str(ns[0]), str(ns[-1])], check=True,
                     env=env, stdout=-1, text=True)
    lines = result.stdout.splitlines()
    assert len(lines) == len(ns)
    table = {n: _check_row(k, n, line)
             for n, line in zip(ns, lines)}
    if k == 5:
        _c11()
    return table


if __name__ == '__main__':
    import sys
    from time import perf_counter

    for k in map(int, sys.argv[1:] or ['5', '6']):
        start = perf_counter()
        table = verify_cycles(k)
        print(f'k={k} verified in {perf_counter()-start:.3f}s, (h,f) by length', table)
