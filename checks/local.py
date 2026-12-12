"""Finite integer and fractional checks used in the proof. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd


# --- Four-label extension. A type is a pair (gap, gain). ---
WEIGHT = {(12, -1): 2, (12, 0): 5, (13, -1): 1, (14, 0): 2,
          (15, 0): 1, (15, 1): 4}
SECOND = {(26, 2), (29, 3)}
SPECIAL = (13, -1)
HIGH = (15, 1)
TOP = (12, 0)
ZERO = (0, 0)


def payable(v, t):
    return v >= t >= 0 and v//8 + (v % 8).bit_count() <= t


def test(a, b):
    return payable(15 + sum(a) - sum(b), 4 + a[1] - b[1])


def feasible(a):
    m, d = a
    return m >= 12 and m > 7*d and not test(a, ZERO) and not test(ZERO, a)


def overlap(a, b, r):
    # The joint comparison needs the two sibling containments.
    x = (a[0]+b[0], a[1]+b[1])
    return test(a, b) and test(b, a) and r != x and test(r, x)


def credit(r, siblings):
    k = len(siblings)
    assert 1 <= k <= 4
    p = []
    for i, a in enumerate(siblings):
        others = siblings[:i]+siblings[i+1:]
        bound = max(1, sum(test(a, b) for b in others) - a[1])
        if any(overlap(a, b, r) for b in others):
            bound = max(2, bound)
        p.append(bound)
    if siblings == (TOP, TOP):
        p[0] = max(p[0], 2)  # two singleton swaps imply 24g=0
    if siblings == (TOP,)*3 and overlap(TOP, TOP, r):
        p[0] = max(p[0], 3)  # common other deletion, three equal doubles
    if siblings == (HIGH,)*3:
        p[0] = max(p[0], 2)  # three equal doubles
    amount = sum(F(WEIGHT[a], t) for a, t in zip(siblings, p))
    assert amount <= 11
    # Secondary transfer is only compulsory here.
    if r in SECOND and k > r[1]:
        assert all(test(r, a) for a in siblings)
        amount -= 1
    return amount


def arithmetic():
    for a in WEIGHT:
        assert feasible(a)
        for b in WEIGHT:
            assert a == SPECIAL and b != SPECIAL or test(a, b)
    for a, b in product(SECOND, repeat=2):
        assert feasible(a) and test(a, b)
    count = checks = 0
    for r in product(range(12, 45), range(-10, 7)):
        m, d = r
        c = m-16-2*d
        if not feasible(r) or c >= 16:
            continue
        count += 1
        assert all(test(a, r) for a in SECOND)
        if c >= 11:
            continue
        senders = [a for a in WEIGHT if not test(a, r)]
        amounts = [(F(0), ())]
        for k in range(1, 5):
            for siblings in combinations_with_replacement(senders, k):
                amounts.append((credit(r, siblings), siblings))
                checks += 1
        if senders:
            cap = F(20, 3) if set(senders)-{SPECIAL} else F(1)
            if r in SECOND:
                assert all(test(r, a) for a in senders)
                cap -= 1
            amounts.append((cap, ((99, 99),)))
        best, attainers = max(amounts)
        budget = c+WEIGHT.get(r, 0)
        assert best <= budget, (r, budget, best, attainers)
    assert (count, checks) == (137, 1573)
    print("Gap transfers:", count, "types and", checks, "short lists")


# --- Joint payments at two centers, and forced pivot counts. ---
def payment(n, t, overlap):
    A = set(range(n))
    U = set(range(6))
    V = set(range(overlap)) | set(range(6, 6+t-overlap))
    assert V <= A and len(V) == t and len(U & V) == overlap

    def score(X):
        if (n, t) == (10, 4):
            q = len(X & V)
        else:
            q = min(len(X & U), len(X & V), len(X & (U | V)) // 2)
        return len(X) + 2*q

    def after_split(X, outputs):
        return any(2+score(X-{x}) >= n//2 for x in X & outputs)

    b = p = 0
    for mask in range(1 << n):
        X = {i for i in A if mask >> i & 1}
        Y = A-X
        b += min(score(X), score(Y)) >= n//2
        p += after_split(X, U) and after_split(Y, V)
    assert 3*(b+2*p) > 7*(1 << n), (n, t, overlap, b, p)
    return b, p


def tails(n, arcs, s, a, b):
    count = 0
    for W in combinations(range(n), s-1):
        x = sum(i not in W and j in W for i, j in arcs)
        y = sum(i in W and j in W for i, j in arcs)
        count += x >= a and y >= b
    return count


def centers():
    cases = 0
    for t, last in [(6, 14), (5, 12), (4, 10)]:
        for n in range(10, last+1):
            pairs = [payment(n, t, s) for s in range(max(0, 6+t-n), 3)]
            cases += len(pairs)
            if t == 4:
                assert pairs == [(854, 816), (854, 814), (854, 810)]
    tri = [(0, 1), (1, 2), (2, 0), (3, 4), (5, 6)]
    assert tails(7, tri, 4, 3, 0) >= 3 and tails(7, tri, 4, 0, 3) >= 1
    for p in (0, 1, 2):
        paths = [(3*i, 3*i+1) for i in range(p)]
        paths += [(3*i+1, 3*i+2) for i in range(p)]
        paths += [(3*p+2*i, 3*p+2*i+1) for i in range(6-2*p)]
        assert len(paths) == 6 and max(j for i, j in paths) == 11-p
        assert tails(12, paths, 6, 4, 0) == (36, 28, 16)[p]
        if p == 2:
            assert tails(10, paths, 5, 4, 0) >= 4
            assert tails(10, paths, 5, 3, 1) >= 10
            assert tails(10, paths, 6, 4, 0) >= 8
    print("Centers:", cases, "joint payments and all pivot tails checked")


# --- Base classes and lifts of the exceptional classes. ---
def valid(A, m):
    A = tuple(sorted(A))
    target = sum(A) % m
    return all(w == A or sum(w) % m != target
               for w in combinations_with_replacement(A, len(A)))


def norm(A, m):
    return min(tuple(sorted((x-a)*u % m for x in A)) for a in A
               for u in range(1, m+1) if gcd(u, m) == 1)


def lifts(A, m):
    out = set()
    for a in A:
        for B in product(*[(t, t+m) for t in A if t != a]):
            L = (a, a+m)+B
            if valid(L, 2*m):
                out.add(norm(L, 2*m))
    return sorted(out)


def bases():
    out = set()
    for r in range(1, 6):
        for m in range(r, 2**r):
            for T in combinations(range(1, m), r-1):
                A = (0,)+T
                if len({2*x % m for x in A}) == r and valid(A, m):
                    out.add((m, norm(A, m)))
    assert sorted(out) == [(1, (0,)), (3, (0, 1)), (7, (0, 1, 3)),
                           (14, (0, 1, 4, 6)), (15, (0, 1, 3, 7)),
                           (15, (0, 1, 3, 10)), (31, (0, 1, 3, 7, 15))]
    for m, A in out:
        r = len(A)
        if r >= 2 and m == 2**r-1 and A == tuple(2**j-1 for j in range(r)):
            continue
        if m == 14:
            assert A == norm((2, 4, 8, 7), m)
        children = lifts(A, m)
        assert len(children) == {1: 1, 14: 0, 15: 4}[m]
        if m == 15:
            assert children == [(0, 1, 3, 15, 25), (0, 1, 4, 6, 16),
                                (0, 1, 4, 16, 24), (0, 1, 9, 15, 19)]
        for B in children:
            assert 2*m >= 2**len(B) - 2**(len(B).bit_length()-1)
            assert not lifts(B, 2*m)
    print("Bases: all seven classes and exceptional lifts checked")


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    arithmetic()
    centers()
    bases()


if __name__ == "__main__":
    check()
