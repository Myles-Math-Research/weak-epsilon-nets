"""Deterministic diagnostics for the paper. Uses only the Python standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
import random


def check(condition):
    if not condition:
        raise AssertionError("failed a certificate check")


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def rank(rows, p=0):
    """Exact row elimination. With a prime p we only use the rank as a lower bound."""
    pivots = {}
    for row in rows:
        r = [x % p for x in row] if p else list(map(F, row))
        for k in range(len(r)):
            if r[k] == 0:
                continue
            if k not in pivots:
                if p:
                    a = pow(r[k], -1, p)
                    pivots[k] = [a*x % p for x in r]
                else:
                    pivots[k] = [x/r[k] for x in r]
                break
            a, b = r[k], pivots[k]
            for j in range(k, len(r)):
                r[j] -= a*b[j]
                if p:
                    r[j] %= p
    return len(pivots)


def determinant(matrix):
    """Fraction-free elimination with exact divisibility checks."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign = prev = 1
    for k in range(n-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                z, rem = divmod(a[i][j]*pivot - a[i][k]*a[k][j], prev)
                check(rem == 0)
                a[i][j] = z
        prev = pivot
    return sign*a[-1][-1]


def lift(x, y, z):
    return (x, y, z, x*x, x*y, x*z, y*y, y*z, z*z)


def certificate():
    # Work with the affine chart 1,x,y,z,... . Interpolate from six
    # evaluations on each plane, independently of any monomial expansion.
    rng = random.Random(359581)
    A = [[rng.randrange(0, 97) for _ in range(9)] for _ in range(6)]

    def image(x, y, z):
        u = lift(x, y, z)
        return [1]+[dot(row, u) for row in A]

    def plane(h):
        a, b, c = h
        samples = [image(x, y, a*x+b*y+c) for x, y in
                   [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1)]]
        normal = [(-1)**j * determinant([v[:j]+v[j+1:] for v in samples]) for j in range(7)]
        check(any(normal))
        check(all(dot(normal, image(x, y, a*x+b*y+c)) == 0
                  for x, y in product(range(-2, 3), repeat=2)))
        return normal

    pts = product(range(2), range(2), range(12))
    check(len({tuple(image(*x)) for x in pts}) == 48)
    planes = list(product(range(2), range(2), range(4)))
    normals = list(map(plane, planes))
    source = [[-c, -a, -b, 1] for a, b, c in planes]
    cases = Counter()
    independent = {()}
    for n in range(1, 8):
        for J in combinations(range(16), n):
            if not all(J[:k]+J[k+1:] in independent for k in range(n)):
                cases["contains smaller circuit"] += 1
                continue
            rows = [normals[j] for j in J]
            if rank(rows, 1_000_000_007) == n or rank(rows) == n:
                independent.add(J)
                cases["independent"] += 1
                continue
            # In homogeneous source coordinates the intersection is
            # Sym^2 of the common vector space. The restriction to each
            # flat is injective by its nonzero minor. Equal dimensions
            # force every point in this circuit intersection to lift back.
            k = 4-rank([source[j] for j in J])
            check(k*(k+1)//2 == 7-rank(rows))
            cases["circuit"] += 1
    check(sum(cases.values()) == sum(comb(16, i) for i in range(1, 8)) == 26332)
    check(cases["circuit"] == 48)
    # A common graph line costs four dimensions. Test every pair of
    # lines and every triple of graph hyperplanes restricted to a line.
    def sym(k):
        return k*(k+1)//2

    lines = []
    mixed = Counter()
    for i, j in combinations(range(16), 2):
        a, b, c = planes[i]
        A1, B1, C1 = planes[j]
        u, v, w = a-A1, b-B1, C1-c
        if u == v == 0:
            continue
        # Three distinct collinear grid-plane evaluations, homogenized.
        def sample(t):
            x, y, z0 = (w-v*t, u*t, u) if u else (v*t, w, v)
            z = a*x+b*y+c*z0
            m = [x*z0, y*z0, z*z0, x*x, x*y, x*z, y*y, y*z, z*z]
            return [z0*z0]+[dot(row, m) for row in A]

        L = [sample(t) for t in range(3)]
        check(rank(L) == 3)
        pair = [source[i], source[j]]
        lines.append((pair, L))
        tests = [[dot(normal, point) for point in L] for normal in normals]
        good = {()}
        for size in range(1, 4):
            for J in combinations(range(16), size):
                if not all(J[:k]+J[k+1:] in good for k in range(size)):
                    mixed["contains smaller circuit"] += 1
                    continue
                rows = [tests[k] for k in J]
                if rank(rows, 1_000_000_007) == size or rank(rows) == size:
                    good.add(J)
                    mixed["independent"] += 1
                else:
                    check(sym(4-rank(pair+[source[k] for k in J])) == 3-rank(rows))
                    mixed["circuit"] += 1
    for (pair, L), (pair2, L2) in combinations(lines, 2):
        check(6-rank(L+L2) == sym(4-rank(pair+pair2)))
    check(len(lines) == 96 and sum(mixed.values()) == 96*(16+120+560))
    print("96 line labels,", comb(96, 2), "pairs,", dict(mixed))
    joint = [plane((a, b, 9-a-b)) for a, b in product(range(1, 5), repeat=2)]
    check(rank(joint) == 6 and all(dot(v, image(1, 1, 9)) == 0 for v in joint))
    print("48 inputs, 16 charts,", dict(cases), "| 16 concurrent charts, rank 6")


def failure():
    # An injective restriction on each separate chart is insufficient.
    pts = list(product([-1, 1], repeat=2))
    full = set()
    for i, j in [(3, 4), (4, 3)]:
        for a, b in product([-i, i], [-j, j]):
            w = [8-a*x-b*y for x, y in pts]
            check(min(w) > 0 and sum(w) == 32)
            M = tuple(F(dot(w, v), 32) for v in zip(*(lift(x, y, 8+a*x+b*y) for x, y in pts)))
            check(M[3:] == (1, 0, 0, 1, 0, 39))
            check(M[:2] == (F(-a, 8), F(-b, 8)))
            full.add(M)
    check(len(full) == 8)
    print("Dropping all first moments: 8 distinct compatible preimages, 1 image")


def trimmed():
    # Count actual retained pairs for small grids. For larger grids,
    # compress products into a histogram before convolving twice.
    for q in (3, 5, 7, 11, 21, 39, 77, 121):
        k, u = q//2, q*q
        L = (5*u+4)//9
        axis = range(-k, k+1)
        counts = Counter(a*x for a in axis for x in axis)
        incid = loss = 0
        for v, n in counts.items():
            for w, m in counts.items():
                loss += n*m*abs(v+w)
                incid += n*m*max(0, L-abs(v+w))
        check(54*loss <= 5*u**3)
        check(incid >= u**2*L-loss)
        lower = F(3*incid-2*u**2*L, 6*u)
        expr = F(3, 20)*L**2-F(5, 108)*(u-F(9, 5)*L)**2
        check(lower >= expr)
        if q <= 7:
            sizes = [sum(0 <= a*x+b*y+c < L for x, y in product(axis, repeat=2))
                     for a, b, c in product(axis, axis, range(L))]
            check(incid == sum(sizes))
            check(F(sum(max(0, 3*n-2*u) for n in sizes), 6*u) >= lower)
            # Verify the parameter shift on all candidate pairs, including rejected points.
            for a, b, x, z, c in product(axis, axis, axis, axis, range(L)):
                dx, dz, da, db = x+k, z+k, a+k, b+k
                dc = c+4*k*k-k*(da+db)
                y = c+a*x+b*z
                check(dc >= 0 and y+k*(dx+dz)+2*k*k == dc+da*dx+db*dz)
        print(f"q={q:3d}, L={L:5d}, incidences={incid}, finite bound / (1.5 L)^2={float(lower/F(3*L,2)**2):.8f}")


def rounding():
    # Check the worst right endpoint by continuity on each interval with fixed L.
    for L in range(1, 100001):
        q = 2*(isqrt((9*L)//5)//2)+1
        check(5*(q-1)**2 <= 9*L < 5*(q+1)**2)
        e = F(3, 20)*L**2-F(5, 108)*(q*q-F(9, 5)*L)**2
        for r in (F(3*L, 2), F(3*(L+1), 2)):
            check(r*r/15-r <= e)
    print("Both scale endpoints, 100000 height intervals: passed")


def full_graphs():
    for q in (6, 12, 18, 24):
        # Baseline: only completely contained graphs, threshold 2/3.
        u = q*q
        total = 0
        for a, b in product(range(-q//2, q//2), repeat=2):
            vals = [a*x+b*y for x, y in product([0, q-1], repeat=2)]
            total += u-max(vals)+min(vals)
        check(2*total == q**4+q**3)
        check(F(total*(u//3+1), 6*u) >= F(3*u, 2)**2 / 81)
    print("Complete centred graphs, q = 6,12,18,24: passed")


def compare():
    for d in range(3, 1001):
        old = max(s for s in range(1, 50) if s*(s+5)//2 <= d)
        new = max(s for s in range(1, 50) if comb(s+2, 2) <= d)
        check(new-old == int(comb(new+2, 2) <= d <= comb(new+2, 2)+new-2))
    print("Dimension comparison, d = 3..1000: passed")


if __name__ == "__main__":
    certificate()
    failure()
    trimmed()
    rounding()
    full_graphs()
    compare()
