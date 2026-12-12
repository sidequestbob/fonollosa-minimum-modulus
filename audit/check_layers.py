"""Rebuild the layer inequalities from the manuscript and replay integer duals.

The only input used by default is ../checks/layers.json. Row order is kept
compatible with the author's certificate. A separate optional --compare mode
also checks *every* generated row against the author's builder. All rational
computations use integer arithmetic or fractions.Fraction.
"""
import csv
import json
import sys
from fractions import Fraction as Q
from itertools import chain
from math import comb
from pathlib import Path

HOME = Path(__file__).resolve().parent
GENERAL = HOME.parent/"checks"
B = Q(67, 256)
DELTA = Q(3, 512)
assert DELTA == (B-Q(1, 4))/2


def binom(n, i):
    assert n >= 0
    return 0 if i < 0 or i > n else comb(n, i)


def relation(*parts):
    out = {}
    for symbol, value in chain(*parts):
        assert isinstance(value, (Q, int))
        out[symbol] = out.get(symbol, 0) + value
    return {s: q for s, q in out.items() if q}


def scaled(terms, factor):
    return ((v, c*factor) for v, c in terms)


def less(*parts, at=0):
    return relation(*parts), at, False


def equal(*parts, at=0):
    return relation(*parts), at, True


def enumerate_rows(n):
    d, N = n*(n-1)//2, 1 << n
    # E2. Each helper produces one incidence at one of two orientations.
    classes = [("p", m, j) for m in (-1, 0, 1, 2)
               for j in {-1: [-2, 0, 1, 2, 3, 4, 5], 0: [0, 1],
                         1: [0, 1, 2, 3, 4], 2: [-2, 0]}[m]]
    yield equal(((p, 1) for p in classes), at=1)
    yield equal(((p, abs(p[2])) for p in classes),
                ((p, -2) for p in classes if p[1] == 0))
    yield less(((p, d) for p in classes if p[1] == 2), at=1)
    indices = [(t, r) for t in range(3) for r in range(1, n+1)
               if 2*r + (2-t) <= n]
    mass = {i: [] for i in indices}
    for p in classes:
        _, m, j = p
        if m != -1:
            mass[m, 1].append((p, Q(1, 4)))
        if m not in (-1, 0):
            continue
        # E1. Remove proper terms ruled out by the helpers.
        pair_vars = {}
        for t, r in indices:
            if r < 2:
                continue
            if t == 0 and (j == -2 or j > r or (m == 0 and j == 1)):
                continue
            var = ("x", m, j, t, r)
            pair_vars[t, r] = var
            mass[t, r].append((var, 1))

        def weighted(fn):
            return [(v, fn(t, r)) for (t, r), v in pair_vars.items()]

        def counts(rank):
            return weighted(lambda t, r: 4**rank if r == rank else 0)

        def separation(t, r):
            # Strip 1 of each sign for a proper match and then t pivots.
            i = r - int(m == 0)
            return Q(4**r, comb(2*i-t, i-int(t > 0)))

        all_terms = weighted(lambda t, r: 1)
        m2, m3 = counts(2), counts(3)
        yield less(weighted(separation), [(p, -1)])  # E3
        if m == 0:  # E4
            yield less(m2, [(p, -1)])
            yield less(m3, scaled(m2, 2), [(p, j-3)])
            for e in (Q(0), DELTA):
                yield less(all_terms, [(p, -(B+e)/4)], scaled(m3, e/4),
                           scaled(m2, B/4-Q(1, 12)))
        else:  # E5 through E7
            yield less(m2, [(p, -3+int(j >= 3))])
            for e in (0, DELTA):
                yield less(all_terms, scaled(m2, e), [(p, -B-e)])
            if j <= 0:
                continue
            L = Q(9, 64) if j == 1 else Q(1, 4 << j)
            proper = [(v, 1) for (t, r), v in pair_vars.items() if t == 0]
            yield less(proper, [(p, -L)])
            yield less(((v, Q(4**v[-1], comb(2*v[-1]-j, v[-1]-j)))
                        for v, _ in proper), [(p, -1)])
            if j > 1:
                endpoints = [(v, 1) for (t, r), v in pair_vars.items()
                             if t == 2 or r < j]
                yield less(endpoints, [(p, -Q(9, 64))])
                yield less(all_terms, [(p, -L-Q(9, 64))])
    for i, terms in mass.items():
        yield equal(terms, [(("R", *i), -1)])

    def p(m, j):
        assert ("p", m, j) in classes
        return "p", m, j

    V, F = lambda j: p(-1, j), lambda j: p(1, j)
    T = "tri"
    # E8. X2/d = 16 times the total normalized mass of these rank-2 rows.
    yield less(((v, 32) for i in indices if i[1] == 2 for v, _ in mass[i]
                if v[1:3] == (0, 1)), [(p(0, 1), -1), (F(1), -1)], at=Q(2, d))
    # E11 first inequality
    yield less(((v, Q(1, 3) if v[2] == 2 else 1) for v in classes if v[2] >= 2),
               at=Q(n, d))
    yield less([(T, 1), (F(2), -1)])
    yield less([(T, 2), (V(4), -3), (F(4), 3)])
    for j in (2, 3, 4):
        yield less(((v, 4 << j) for t, r in indices if t == 0 and r > 1
                    for v, _ in mass[t, r] if v[1:3] == (-1, j)),
                   [(V(j), -1), (F(j), 1), (T, -int(j == 2))])
    I4 = [(V(3), 1), (F(3), -1), (F(2), 2), (T, -2)]
    I5 = [(V(4), 1), (F(4), -1), (F(3), 2), (T, 1)]
    I6 = [(V(5), 1), (F(4), 2)]
    H = list(scaled(I6, Q(d, 6)))
    # E11 and E12
    yield less(I5, at=Q(5*(n//5), d))
    yield less(I6, at=Q(6*(n//6), d))
    if n <= 13:
        yield less(scaled(I5, 6), scaled(I6, 5), at=Q(30*(n//5), d))
    if n <= 7:
        yield less([(V(4), 3), (F(4), -3), (T, -2), (F(3), 1)])
    if n <= 9:
        yield less(I6)
    if n <= 14:
        yield less(I6, at=Q(6, d))
    if n <= 12:
        yield less(I5, scaled(H, Q(5*(n//5), d)), at=Q(5*(n//5), d))

    depth = 5 if n < 46 else 10 if n < 81 else 13
    lo = max(n//2-depth, 2)
    hi = n - n//2 + 1
    U = lambda s: ("U", s)
    q = lambda k: ("q", k)
    for s in range(lo, hi+1):
        if 2*s <= n and n-s <= hi:  # L1
            yield less([(U(s), 1), (U(n-s), 1), ("rho", -1)],
                       at=-Q(comb(n, s), N))
        k = s-1
        h, l = k-1, n-k
        z = [("Z", s, x, y) for x in range(n+1) for y in range(n+1-x)
             if x <= l and x+y > 0 and (h > 0 or x == 1 and y == 0)]
        yield less(((v, 1) for v in z), [(U(s), -1)])
        G = Q((n-h)*comb(n, h), N)
        yield equal(((v, v[2]) for v in z), at=G)
        yield equal(((v, v[3]) for v in z), at=Q(h*comb(n, h), N))
        for i in (0, 1, 2):
            def paircount(x, y):
                return (x*(x-1)//2, x*y, y*(y-1)//2)[i]

            def restores(t, r):
                outside = n-(2*r+2-t)
                common = h-r
                choose_pivots = i-t
                return (binom(2-t, choose_pivots) *
                        binom(outside, common-choose_pivots))

            yield equal(((v, paircount(*v[-2:])) for v in z),
                        ((("R", t, r), -Q(d*(4**r)*restores(t, r), N))
                         for t, r in indices))  # L2
        if s == lo:
            continue
        vac = [("v", s, x) for x in range(1, l+1)]
        for variable in vac:
            x = variable[-1]
            yield less([(variable, n)],
                       ((("Z", s, x, y), x+h+int(x+y > 1)-n)
                        for y in range(n-x+1)))
        yield less([(U(s), -1), (U(k), 1)], ((v, 1) for v in vac),
                   at=-G/n)  # L3
        yield equal([(q(k), -G*l)], ((v, n*v[-1]) for v in vac))  # L4
    for k in range(lo, n-lo+1):
        def edges(mult, sign):
            # Conditional probability of specifying r included, r excluded
            # positions when choosing a mask of cardinality k-1.
            for t, r in indices:
                if t:
                    continue
                ratio = Q(binom(k-1, r)*binom(n-1-k, r),
                          comb(n-2, r)*comb(n-2-r, r))
                yield ("R", t, r), sign*(r if mult else 1)*4**r*ratio

        if k <= n//2:
            yield less([(q(k), -1), (q(n-k), -1)], edges(False, -1), at=-1)
        if k > lo:
            yield less([(q(k), k-1), (q(k-1), -(k-1))], edges(True, 1))

    def tail(s, a, b, rhs):
        assert lo <= s <= hi and s > 2
        return less(((("Z", s, x, y), -1) for x in range(a, n-s+2)
                     for y in range(b, n-x+1)), scaled(rhs, Q(1, N)))

    if n == 7:
        yield tail(4, 3, 0, [(T, 3*d//3)])
        yield tail(4, 0, 3, [(T, d//3)])
    if n % 2 == 0:
        yield less([(U(n//2), 2), ("rho", -1)], at=Q(-comb(n, n//2)-1, N))
    if 10 <= n <= 12:
        yield less(scaled(H, 12-n), [(F(4), -d)])
        yield less(scaled(H, -2), [(F(4), d)])
        if n == 10:
            yield less(scaled(I4, d), scaled(H, 8), at=8)
            yield less([(V(2), d)], scaled(H, 27), at=30)
            yield tail(5, 4, 0, scaled(H, 4))
            yield tail(5, 3, 1, scaled(H, 10))
            yield tail(6, 4, 0, scaled(H, 8))
        elif n == 12:
            yield tail(6, 4, 0, [*scaled(H, 36), (F(4), -10*d)])


def check(n, raw, original=None):
    dual = dict(raw)
    assert len(dual) == len(raw)
    assert all(type(i) == type(y) == int and y for i, y in raw)
    combined, upper = {}, Q(0)
    for i, (row, rhs, equality) in enumerate(enumerate_rows(n)):
        if original is not None:
            terms, end, eq = original[i]
            assert row == {v: a for v, a in terms.items() if a}, (n, i, row, terms)
            assert (rhs, equality) == (end, eq), (n, i)
        if i not in dual:
            continue
        factor = dual.pop(i)
        assert equality or factor > 0
        upper += rhs*factor
        for v, a in row.items():
            combined[v] = combined.get(v, 0) + factor*a
    assert not dual
    if original is not None:
        assert len(original) == i+1
    # Evaluate at the minimizing box vertex. In this application rho is
    # fixed, so this also verifies the sign of its combined coefficient.
    assert combined["rho"] < 0
    lower = sum(a for v, a in combined.items() if v != "rho" and a < 0)
    lower += combined["rho"]*Q(2**n-1, 2**n)
    assert lower > upper
    return n, i+1, len(raw), (lower-upper)/10**14


def main(compare):
    if compare:
        import importlib.util
        spec = importlib.util.spec_from_file_location("author", GENERAL/"layers.py")
        author = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(author)
    data = json.loads((GENERAL/"layers.json").read_text(encoding="ascii"))
    assert sorted(map(int, data)) == list(range(6, 100))
    report = []
    for n in range(6, 100):
        original = author.instance(n).rows if compare else None
        report.append(check(n, data[str(n)], original))
    least = min(report, key=lambda row: row[-1])
    assert least[0] == 10 and least[-1] == Q(1710084028203787, 4608000000000000000)
    print(len(report), "exact contradictions, smallest at", least[0], "margin", least[-1])
    print(sum(r[1] for r in report), "rows generated,", sum(r[2] for r in report),
          "multipliers used, compared every row:", compare)
    with (HOME/"layer-margins.csv").open("w", newline="", encoding="ascii") as f:
        out = csv.writer(f)
        out.writerow(["n", "row_count", "multipliers", "scaled_margin"])
        out.writerows(report)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    main("--compare" in sys.argv)
