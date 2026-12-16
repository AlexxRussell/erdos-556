"""Self-contained arithmetic and path checks for the dense branch."""

from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod
from time import perf_counter


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def _partitions(n, top):
    if not n:
        yield ()
    for a in range(1, min(n, top) + 1):
        for rest in _partitions(n - a, a):
            yield (a,) + rest


def _weight(seq):
    return factorial(len(seq)) // prod(factorial(v) for v in Counter(seq).values())


def _patterns(m):
    """Sort row hole counts stably, then columns by mask. Keep equal-row order."""
    holes = m - 2
    for part in _partitions(holes, holes):
        seen = set()
        for rows in product(*(combinations(range(holes), d) for d in part)):
            masks = [0] * m
            for i, row in enumerate(rows):
                for j in row:
                    masks[j] |= 1 << i
            seen.add(tuple(sorted(masks)))
        row_weight = _weight(part + (0,) * (m - len(part)))
        for masks in sorted(seen):
            yield masks, row_weight * _weight(masks)


def _graph(masks):
    m = len(masks)
    adj = [[] for _ in range(2 * m)]
    for j, mask in enumerate(masks):
        for i in range(m):
            if not (mask >> i) & 1:
                adj[i].append(j + m)
                adj[j + m].append(i)
    return adj


def _path(adj, u, v, length, used=0):
    if length == 1:
        return v in adj[u]
    used |= 1 << u
    for w in adj[u]:
        if w != v and not used & (1 << w) and _path(adj, w, v, length - 1, used):
            return True
    return False


def _seed_check(m):
    # Independently enumerate the two small seeds. Fewer deletions follow by inclusion.
    bad = _graph([0] + [1] * (m - 1))
    require(bad[0] == [m] and not _path(bad, 0, m, 3), "sharpness")
    if m not in (6, 7):
        return
    patterns = weight = queries = 0
    for masks, mult in _patterns(m):
        patterns += 1
        weight += mult
        adj = _graph(masks)
        require(sum(map(len, adj)) == 2 * (m * m - m + 2), masks)
        for u, v in combinations(range(2 * m), 2):
            first = 3 if u < m <= v else 2
            for length in range(first, 2 * m - 2, 2):
                require(_path(adj, u, v, length), (masks, u, v, length))
                queries += 1
    require(patterns == {6: 27, 7: 94}[m], patterns)
    require(weight == comb(m * m, m - 2), weight)
    require(queries == patterns * comb(2 * m, 2) * (m - 2), queries)


def _repairs(m):
    """Check all hole positions on an abstract path with m vertices per side."""
    for length in range(2, 2 * m - 2):
        old = list(range(length + 1))

        def edges(path):
            return {(min(a, b), max(a, b)) for a, b in zip(path, path[1:])}

        original = edges(old)
        for i in range(length):
            additions = set()

            def test(path):
                require(path[0] == 0 and path[-1] == length, "endpoints")
                require(len(path) == len(set(path)) == length + 1, "simplicity")
                require(all((pos - v) % 2 == 0 for pos, v in enumerate(path)), "parts")
                new = edges(path)
                require((i, i + 1) not in new, "retained hole")
                extra = new - original
                require(len(extra) == 2 and additions.isdisjoint(extra), "repair overlap")
                additions.update(extra)

            for j in range(length):
                if abs(i - j) >= 3 and (i - j) % 2:
                    a, b = sorted((i, j))
                    test(old[:a + 1] + old[b:a:-1] + old[b + 1:])
            for pos in (i, i + 1):
                if 0 < pos < length:
                    for v in range(length + 1, 2 * m):
                        if (v - pos) % 2 == 0:
                            test(old[:pos] + [v] + old[pos + 1:])
            require(len(additions) >= 2 * (m - 2), (m, length, i))


def _nonbip(k, t):
    c = 2 * k + 1
    brandt = (t - 1) ** 2 // 4 + 1
    return max([brandt] + [comb(c - a, 2) + a * (t - c + a) for a in (2, k)])


def _split(f, t):
    disconnected = max(f[i] + f[t - i] for i in range(1, t))
    cut = max(f[i] + f[t + 1 - i] for i in range(2, t))
    return max(disconnected, cut)


def unrestricted(k):
    """Induct on the order, with no independence, seed or sparse assumptions."""
    f = [comb(t, 2) for t in range(2 * k + 1)]
    for t in range(2 * k + 1, 6 * k):
        bound = (comb(2 * k, 2) + comb(t - 2 * k + 1, 2)
                 if t < 4 * k else t * t // 4)
        require(max(t * t // 4, _nonbip(k, t), _split(f, t)) <= bound, (k, t))
        f.append(bound)
    return f


def _refine(k, f):
    """Seed-free bounds h are proved before using any maximality or expansion."""
    m = k + 1
    h = f[:4 * k]
    for t in range(4 * k, 6 * k):
        # Small bipartition part has <= k vertices, or average over m x m rectangles.
        bip = max(k * (t - k), (t * t // 4) * (m * m - k) // (m * m))
        degree = k
        for ell in range(2 * k + 3, t + 1, 2):
            chords = 2 + (k - 2) * (ell // 2)
            cross = (t - ell) * (ell // 2)
            degree = max(degree, 2 + (2 * chords + cross) // ell)
        d = degree + 1
        require(d >= 3 and 2 * d + 1 <= t and 2 * d - 1 >= 2 * k + 1, (k, t, d))
        nonbip = min(_nonbip(k, t), h[-1] + degree)
        h.append(max(_split(h, t), bip, nonbip))

    g = f.copy()
    for r in range(4 * k, 6 * k):
        inner = m * m + r - 2 * m + k * (6 * k - 1 - r) + f[r - 2 * m]
        g[r] = min(f[r], max(h[r], inner))
    r = 2 * k + 3
    g[r] = comb(2 * k - 1, 2) + 6
    require((r - 1) ** 2 // 4 + 1 <= g[r], "Brandt")
    for b in range(4, 2 * k):
        require(comb(b, 2) + comb(r - b, 2) <= g[r], b)
    return g


# Arithmetic domain sizes, including every formally admissible quadruple.
_COUNTS = (1118, 2375, 4471, 7714, 12460, 19113, 28125, 39996, 55274,
           74555, 98483, 127750, 163096, 205309, 255225, 313728,
           381750, 460271, 550319)


def _verify(k):
    require(type(k) is int and 5 <= k <= 23, "supported k = 5..23")
    m = k + 1
    _seed_check(m)
    _repairs(m)
    n = 8 * k + 1
    f = unrestricted(k)
    g = _refine(k, f)
    count = 0
    best = raw = base = ()
    for a in range(m, 3 * k + 1):
        for d in range(m, a + 1):
            w = n - a - d
            for x in range(3 * k - d + 1 if a > m else 1):
                for y in range(3 * k - a + 1 if d > m else 1):
                    r = w - x - y
                    if r < 2 * k + 3:
                        continue
                    inside = a * d + (a - k) * x + (d - k) * y + x * y
                    cross = r + y * (3 * k - d - x) + x * (3 * k - a - y)
                    v = a * d + w + (2 * k - 1) * (x + y) - x * y
                    require(inside + cross == v, "expansion identity")
                    count += 1
                    best = max(best, (v + g[r], a, d, x, y, r))
                    raw = max(raw, (v + f[r], a, d, x, y, r))
                    if k == 5 or k >= 18:
                        improve = (r >= 27 if k == 5 else r == 2 * k + 3)
                        base = max(base, (v + (g[r] if improve else f[r]), a, d, x, y, r))

    require(count == _COUNTS[k - 5], count)
    small = (m * m + 6 * k - 1 + f[6 * k - 1], m, m, 0, 0, 6 * k - 1)
    large = (11 * k * k - 5 * k + 10, 3 * k - 1, 3 * k - 1, 0, 0, 2 * k + 3)
    require(raw == max(small, large), raw)
    expected = (11 * k * k - 7 * k + 11,) + large[1:]
    require(best == expected, best)
    if k == 5:
        require(base == (260, 14, 14, 0, 0, 13), base)
    elif k >= 18:
        require(base == best, base)
    else:
        base = raw
    require(best[0] <= base[0] and 3 * base[0] < comb(n, 2), (k, base, best))
    return count, raw[0], base, best


def check(k):
    """Return the dense-branch edge bound, conditional on alpha <= 3k."""
    return _verify(k)[2][0]


def sharp(k):
    """Dense extremum incorporating both refinements for all k."""
    return _verify(k)[3][0]


if __name__ == "__main__":
    start = perf_counter()
    print("k rows unrestricted baseline a d x y r sharp")
    for k in range(5, 24):
        count, raw, base, best = _verify(k)
        print(k, count, raw, *base, best[0])
    print(f"All dense checks passed in {perf_counter() - start:.3f}s")
