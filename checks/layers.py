"""Rational layer certificates, one linear combination for each n = 6,...,99.

The only numerical artifact read during verification is a list of integer
linear combination coefficients. Use --build to regenerate a candidate
with NumPy and SciPy. The default checks need only the standard library.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path


B = F(67, 256)
SLOPE = (B - F(1, 4)) / 2
SCALE = 10**14
PROOF = Path(__file__).with_name("layers.json")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def family(n):
    return [(t, r) for t in (0, 1, 2) for r in range(1, (n+t)//2)
            if 2*r+2-t <= n]


class Table:
    """Each row is of the form lhs <= rhs or lhs = rhs."""
    def __init__(self):
        self.rows = []

    def line(self, terms, rhs=0, equality=False):
        co = Counter()
        for key, c in terms:
            assert isinstance(c, (int, F))
            if c:
                co[key] += c
        assert isinstance(rhs, (int, F))
        self.rows.append((co, rhs, equality))

    def equation(self, terms, rhs=0):
        self.line(terms, rhs, True)


def profile(n, table):
    """Exchange and center inequalities."""
    d = choose(n, 2)
    classes = [(-1, j) for j in (-2, 0, 1, 2, 3, 4, 5)]
    classes += [(0, 0), (0, 1)] + [(1, j) for j in range(5)] + [(2, -2), (2, 0)]
    rows = {index: [] for index in family(n)}
    p = lambda m, j: ("p", m, j)
    x = lambda m, j, t, r: ("x", m, j, t, r)
    # Total pair count, helper count, order-three difference.
    table.equation([(p(m, j), 1) for m, j in classes], 1)
    table.equation([(p(m, j), abs(j)-2*int(m == 0)) for m, j in classes])
    table.line([(p(2, j), d) for j in (-2, 0)], 1)
    for m, j in classes:
        mass = p(m, j)
        if m >= 0:
            rows[m, 1].append((mass, F(1, 4)))
        if m >= 1:
            continue
        h = int(m == 0)
        allowed = [(t, r) for t, r in rows if r >= 2 and
                   (t or (j != -2 and r >= j and (m, j) != (0, 1)))]
        for t, r in allowed:
            rows[t, r].append((x(m, j, t, r), 1))

        def cap(value, weight):
            table.line([(mass, -value)] + [(x(m, j, t, r), weight(t, r))
                                           for t, r in allowed])

        # Separation after stripping both pivots and any reversed singleton.
        cap(1, lambda t, r: F(4**r, choose(2*r-t-2*h, r-h-int(t == 2))))
        # Proper matches and unmatched pairs.
        if h:
            cap(1, lambda t, r: 16*int(r == 2))
            cap(3-j, lambda t, r: 32*int(r == 2)+64*int(r == 3))
            for delta in (0, SLOPE):
                cap((B+delta)/4, lambda t, r: 1 + 16*delta*int(r == 3)
                    - 16*(F(1, 12)-B/4)*int(r == 2))
            continue
        cap(3 if j < 3 else 2, lambda t, r: 16*int(r == 2))
        for delta in (0, SLOPE):
            cap(B+delta, lambda t, r: 1 + 16*delta*int(r == 2))
        if j < 1:
            continue
        # Helpers constrain both endpoints together and the proper part alone.
        limit = F(9, 64) if j == 1 else F(1, 2**(j+2))
        cap(limit, lambda t, r: int(t == 0))
        cap(1, lambda t, r: F(4**r, choose(2*r-j, r)) if t == 0 else 0)
        if j >= 2:
            cap(F(9, 64), lambda t, r: int(t == 2 or r < j))
            cap(F(9, 64)+limit, lambda t, r: 1)
    for (t, r), values in rows.items():
        table.equation(values+[(("R", t, r), -1)])
    # Sibling transfer, then domain packing.
    table.line([(x(0, 1, t, 2), 32) for t in (1, 2)]
               + [(p(0, 1), -1), (p(1, 1), -1)], F(2, d))
    high = [(p(m, j), 1) for m, j in classes if j >= 3]
    table.line(high+[(p(m, 2), F(1, 3)) for m in (-1, 1)], F(n, d))
    # Incidence counts I_r. "tri" counts steps in triangles of size-5 centers.
    w = "tri"
    table.line([(w, 1), (p(1, 2), -1)])
    table.line([(w, 2), (p(-1, 4), -3), (p(1, 4), 3)])
    for j in (2, 3, 4):
        proper = [(x(-1, j, 0, r), 2**(j+2))
                  for t, r in rows if t == 0 and r >= j]
        table.line(proper+[(p(1, j), 1), (p(-1, j), -1), (w, -int(j == 2))])
    I5 = [(p(-1, 4), 1), (p(1, 4), -1), (p(1, 3), 2), (w, 1)]
    I6 = [(p(-1, 5), 1), (p(1, 4), 2)]
    table.line(I5, F(5*(n//5), d))
    table.line(I6, F(6*(n//6), d))
    if n <= 13:
        table.line([(v, a*5) for v, a in I6]+[(v, a*6) for v, a in I5],
                   F(30*(n//5), d))
    if n <= 7:
        table.line([(p(-1, 4), 3), (p(1, 4), -3), (w, -2), (p(1, 3), 1)])
    if n <= 9:
        table.line(I6)
    if n <= 14:
        table.line(I6, F(6, d))
    if n <= 12:
        table.line(I5+[(v, F(5*(n//5)*a, 6)) for v, a in I6], F(5*(n//5), d))


def layers(n, table):
    N = 2**n
    depth = 5 if n <= 45 else 10 if n <= 80 else 13
    lo, hi = max(2, n//2-depth), (n+1)//2+1
    for s in range(lo, hi+1):
        h, k, l = s-2, s-1, n-s+1
        U = ("U", s)
        # Opposite ranks. Z counts sums by their two pivot degrees.
        if s <= n-s <= hi:
            table.line([(U, 1), (("U", n-s), 1), ("rho", -1)], -F(choose(n, s), N))
        Z = [(i, j, ("Z", s, i, j)) for i in range(l+1) for j in range(n-i+1)
             if i+j and (h or (i, j) == (1, 0))]
        table.line([(z, 1) for i, j, z in Z]+[(U, -1)])
        G = F(n*choose(n-1, h), N)
        table.equation([(z, x) for x, y, z in Z], G)
        table.equation([(z, y) for x, y, z in Z], F(n*choose(n-1, h-1), N))
        for i in (0, 1, 2):
            moment = [(z, choose(x, 2-i)*choose(y, i)) for x, y, z in Z]
            for t, r in family(n):
                count = choose(2-t, i-t)*choose(n-2-2*r+t, h-r-i+t)
                moment.append((("R", t, r), -F(choose(n, 2)*4**r*count, N)))
            table.equation(moment)
        if s == lo:
            continue
        # Vacancies control growth.
        growth = [(("U", k), 1), (U, -1)]
        used = [(("q", k), -G*l)]
        for x in range(1, l+1):
            v = ("v", s, x)
            lower = x+h
            table.line([(z, lower-n+int(x+y >= 2)) for i, y, z in Z if i == x]+[(v, n)])
            growth.append((v, 1))
            used.append((v, n*x))
        table.line(growth, -F(choose(n-1, h), N))
        table.equation(used)

    # Complementary nonedges and deletion along an exchange.
    for k in range(lo, n-lo+1):
        edge = [(("R", 0, r), F(4**r*choose(n-2-2*r, k-1-r), choose(n-2, k-1)))
                for t, r in family(n) if t == 0]
        if 2*k <= n:
            table.line([(("q", k), -1), (("q", n-k), -1)]
                       + [(v, -f) for v, f in edge], -1)
        if k > lo:
            table.line([(("q", k), k-1), (("q", k-1), 1-k)]
                       + [(v, f*v[2]) for v, f in edge])


def ranks(n, table):
    """Integer and center refinements at selected ranks."""
    def tail(s, a, b, cost):
        table.line([(("Z", s, i, j), -1) for i in range(a, n-s+2)
                    for j in range(b, n-i+1)] + [(v, F(k, 2**n)) for v, k in cost])

    if n == 7:
        tail(4, 3, 0, [("tri", 21)])
        tail(4, 0, 3, [("tri", 7)])
    if n % 2 == 0:
        table.line([(("U", n//2), 2), ("rho", -1)], -F(1+choose(n, n//2), 2**n))
    if not 10 <= n <= 12:
        return
    d = choose(n, 2)
    I6 = [(("p", -1, 5), 1), (("p", 1, 4), 2)]
    H = [(v, F(k*d, 6)) for v, k in I6]
    table.line([(v, (12-n)*k) for v, k in H]+[(("p", 1, 4), -d)])
    table.line([(v, -2*k) for v, k in H]+[(("p", 1, 4), d)])
    if n == 10:
        H4 = [(("p", -1, 3), 1), (("p", 1, 3), -1), (("p", 1, 2), 2), ("tri", -2)]
        table.line([(v, a*d) for v, a in H4]+[(v, 8*a) for v, a in H], 8)
        table.line([(("p", -1, 2), d)]+[(v, 27*a) for v, a in H], 30)
        for s, a, b, k in ((5, 4, 0, 4), (5, 3, 1, 10), (6, 4, 0, 8)):
            tail(s, a, b, [(v, t*k) for v, t in H])
    if n == 12:
        tail(6, 4, 0, [(v, t*36) for v, t in H]+[(("p", 1, 4), -10*d)])


def instance(n):
    table = Table()
    profile(n, table)
    layers(n, table)
    ranks(n, table)
    return table


def replay(n, table, dual):
    """The minimum of the combined left side exceeds its upper bound."""
    coeff = Counter()
    rhs = F(0)
    previous = -1
    for index, value in dual:
        assert type(index) is int and previous < index < len(table.rows)
        previous = index
        row, b, equality = table.rows[index]
        assert type(value) is int and value and (equality or value >= 0)
        rhs += value*b
        for v, c in row.items():
            coeff[v] += c*value
    minimum = min(0, coeff.pop("rho", 0))*F(2**n-1, 2**n)
    minimum += sum(min(0, c) for c in coeff.values())
    return F(minimum-rhs, SCALE)


def generate(table):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    keys = sorted({v for row, b, eq in table.rows for v in row}, key=str)
    ids = {v: i for i, v in enumerate(keys)}
    first, second, vals = zip(*[(i, ids[v], float(c)) for i, (row, b, eq) in
                                enumerate(table.rows) for v, c in row.items()])
    matrix = coo_matrix((vals, (first, second)),
                        shape=(len(table.rows), len(keys))).tocsr()
    rhs = np.array([float(b) for row, b, eq in table.rows])
    equal = np.array([eq for row, b, eq in table.rows])
    result = linprog([int(v == "rho") for v in keys],
                     matrix[~equal], rhs[~equal], matrix[equal], rhs[equal],
                     bounds=[(0, None if v == "rho" else 1) for v in keys],
                     method="highs-ds")
    if not result.success:
        raise ArithmeticError(result.message)
    dual = np.zeros(len(table.rows))
    dual[equal] = -result.eqlin.marginals
    dual[~equal] = np.maximum(0, -result.ineqlin.marginals)
    return [(i, a) for i, val in enumerate(dual) if (a := round(float(val)*SCALE))]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    all_duals = {} if args.build else json.loads(PROOF.read_text(encoding="ascii"))
    margins = {}
    for n in range(6, 100):
        table = instance(n)
        if args.build:
            all_duals[str(n)] = generate(table)
        margin = replay(n, table, all_duals[str(n)])
        if args.verbose:
            print(n, margin, float(margin), flush=True)
        assert margin > 0, (n, margin)
        margins[n] = margin
    if args.build:
        PROOF.write_text(json.dumps(all_duals, separators=(",", ":"))+"\n",
                         encoding="ascii")
    n = min(margins, key=margins.get)
    print(len(margins), "positive margins. Minimum at", n, "is", margins[n])


if __name__ == "__main__":
    main()
