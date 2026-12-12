"""Reproduce the finite local assertions without using the author's code."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod


def path():
    # Exact reachable amounts at fixed length, no use of greedy payments.
    coins = [set([0])]
    for _ in range(24):
        coins.append({v+c for v in coins[-1] for c in (1, 2, 4, 8)})
    for t, values in enumerate(coins):
        assert values == {v for v in range(t, 8*t+1)
                          if v//8+bin(v%8).count("1") <= t}
    for gap in range(1, 12):
        assert 15-gap in coins[4] and 16+gap in coins[5]

    def T(a, b):
        m, d = a[0]-b[0], a[1]-b[1]
        t = 4+d
        assert t < len(coins)
        return t >= 0 and 15+m+d in coins[t]

    def admissible(r):
        m, d = r
        return (m > 7*d and m >= 12 and
                not T(r, (0, 0)) and not T((0, 0), r))

    red, black, high = (12, 0), (13, -1), (15, 1)
    weights = {(12, -1): 2, red: 5, black: 1, (14, 0): 2, (15, 0): 1, high: 4}
    secondary = {(26, 2), (29, 3)}
    for r in list(weights) + list(secondary):
        assert admissible(r)
    for i, j in product(weights, repeat=2):
        if i != black or j == black:
            assert T(i, j)
    assert all(T(i, j) for i in secondary for j in secondary)
    assert not admissible((12, 1))

    def bound(r, siblings):
        k = len(siblings)
        den = [max(1, sum(T(a, b) for b in siblings)-1-a[1]) for a in siblings]
        overlaps = 0
        for i, j in combinations(range(k), 2):
            a, b = siblings[i], siblings[j]
            together = tuple(map(sum, zip(a, b)))
            if T(a, b) and T(b, a) and together != r and T(r, together):
                den[i], den[j] = max(den[i], 2), max(den[j], 2)
                overlaps += 1
        # If at least one denominator must be large, maximize over its index.
        exceptional = 1
        if k == 2 and set(siblings) == {red}:
            exceptional = 2
        if k == 3 and set(siblings) == {red} and overlaps == 3:
            exceptional = 3
        if k == 3 and set(siblings) == {high}:
            exceptional = 2
        receipt = max(sum(Q(weights[t], max(den[h], exceptional if h == j else 0))
                          for h, t in enumerate(siblings)) for j in range(k))
        assert receipt <= 11
        if r in secondary and sum(T(r, a) for a in siblings) > r[1]:
            receipt -= 1
        return receipt

    entries = {}
    types = lists = 0
    for d in range(-10, 7):
        for m in range(12, 32+2*d):
            r = (m, d)
            if not admissible(r):
                continue
            c = m-16-2*d
            types += 1
            assert all(T(a, r) for a in secondary)
            budget = c+weights.get(r, 0)
            assert budget >= 0
            senders = [a for a in weights if not T(a, r)]
            if c >= 11 or not senders:
                continue
            if r in secondary:
                assert all(T(r, a) for a in senders)
            best = (Q(1) if senders == [black] else Q(20, 3))-int(r in secondary)
            for k in range(1, 5):
                for siblings in combinations_with_replacement(senders, k):
                    lists += 1
                    best = max(best, bound(r, siblings))
            assert best <= budget
            entries[r] = (budget, best)
    assert (types, lists) == (137, 1573)
    expected = {
        (12, 0): (1, 1), (15, 1): (1, 1), (19, 1): (1, 1), (22, 2): (2, 1),
        (24, -1): (10, Q(20, 3)), (24, 0): (8, Q(15, 2)), (25, 0): (9, Q(20, 3)),
        (25, 1): (7, Q(20, 3)), (26, 0): (10, 7), (26, 1): (8, Q(20, 3)),
        (26, 2): (6, 6), (27, 1): (9, 9), (28, 1): (10, 8), (28, 2): (8, 8),
        (29, 2): (9, 8), (29, 3): (7, 7), (30, 2): (10, 10)}
    assert entries == expected, (entries, expected)
    print("P1-P5", types, "types", lists, "short lists, exact entries", len(entries))


def joint(n, t, s):
    sizes = 6-s, t-s, s, n-6-t+s
    threshold = n//2

    def score(i, j, k, outside):
        # Maximize over all allocations of the common outputs.
        capacity = max(min(i+u, j+k-u) for u in range(k+1))
        assert capacity == min(i+k, j+k, (i+j+k)//2)
        if (n, t) == (10, 4):
            capacity = j+k
        return i+j+k+outside+2*capacity

    def split_passes(counts, primary):
        for index in (primary, 2):
            copy = list(counts)
            if copy[index]:
                copy[index] -= 1
                if 2+score(*copy) >= threshold:
                    return True
        return False

    b = p = total = 0
    for X in product(*(range(r+1) for r in sizes)):
        Y = tuple(r-a for r, a in zip(sizes, X))
        mult = prod(comb(r, a) for r, a in zip(sizes, X))
        total += mult
        if min(score(*X), score(*Y)) >= threshold:
            b += mult
        if split_passes(X, 0) and split_passes(Y, 1):
            p += mult
    assert total == 2**n
    margin = 3*(b+2*p)-7*total
    assert margin > 0
    if t == 4:
        assert b == 854 and p == [816, 814, 810][s]
    return b, p, margin


def pivot_tail(n, components, rank, a, b):
    # Multiply the enumerators for independent connected components.
    total = {(0, 0, 0): 1}
    remaining = n
    for edges in components:
        vertices = max(max(i, j) for i, j in edges)+1
        remaining -= vertices
        nxt = Counter()
        for bits in product(range(2), repeat=vertices):
            x = sum(bits[j]*(1-bits[i]) for i, j in edges)
            y = sum(bits[j]*bits[i] for i, j in edges)
            for (s, u, v), mult in total.items():
                nxt[s+sum(bits), u+x, v+y] += mult
        total = nxt
    assert remaining >= 0
    return sum(mult*comb(remaining, rank-1-s) for (s, u, v), mult in total.items()
               if u >= a and v >= b and 0 <= rank-1-s <= remaining)


def center_counts():
    results = [(n, t, s, *joint(n, t, s)) for t in (4, 5, 6)
               for n in range(10, 2*t+3) for s in range(3) if n >= 6+t-s]
    assert len(results) == 23
    print("D5 grouped counts n t s b p margin")
    for row in results:
        print(*row)
    single = [(0, 1)]
    double = [(0, 1), (1, 2)]
    triangle = double+[(2, 0)]
    components = [triangle, single, single]
    assert pivot_tail(7, components, 4, 3, 0) >= 3
    assert pivot_tail(7, components, 4, 0, 3) >= 1
    for p in (0, 1, 2):
        parts = [single]*(6-2*p)+[double]*p
        assert pivot_tail(12, parts, 6, 4, 0) == [36, 28, 16][p] >= 36-10*p
        if p == 2:
            for s, a, b, cost in [(5, 4, 0, 4), (5, 3, 1, 10), (6, 4, 0, 8)]:
                assert pivot_tail(10, parts, s, a, b) >= cost
    print("All pivot tail lower bounds verified by component counts")


def valid(word, modulus):
    # Dynamic count of multiplicity vectors capped at two. No separate
    # check for injective doubling here, so also usable on arbitrary lifts.
    r = len(word)
    assert len(set(word)) == r
    counts = [[0]*modulus for _ in range(r+1)]
    counts[0][0] = 1
    for label in word:
        for s in range(1, r+1):
            for t, c in enumerate(counts[s-1]):
                if c:
                    residue = (t+label) % modulus
                    counts[s][residue] = min(2, counts[s][residue]+c)
    return counts[r][sum(word)%modulus] == 1


def canonical(A, m):
    images = [tuple(sorted((u*x+h) % m for x in A)) for u in range(m)
              if gcd(u, m) == 1 for h in range(m)]
    return min(images)


def lift_classes(A, m):
    out = set()
    for j in range(len(A)):
        for bits in product(range(2), repeat=len(A)-1):
            others = A[:j]+A[j+1:]
            word = (A[j], A[j]+m)+tuple(k*m+x for k, x in zip(bits, others))
            if valid(word, 2*m):
                out.add(canonical(word, 2*m))
    return sorted(out)


def bases():
    answer = []
    examined = 0
    for r in range(1, 6):
        for m in range(r, 1 << r):
            classes = set()
            for other in combinations(range(1, m), r-1):
                A = (0, *other)
                if m%2 == 0 and any((x+m//2) % m in A for x in A):
                    continue
                examined += 1
                if valid(A, m):
                    classes.add(canonical(A, m))
            answer.extend((m, word) for word in sorted(classes))
    assert answer == [
        (1, (0,)), (3, (0, 1)), (7, (0, 1, 3)), (14, (0, 1, 4, 6)),
        (15, (0, 1, 3, 7)), (15, (0, 1, 3, 10)), (31, (0, 1, 3, 7, 15))]
    assert canonical((2, 4, 8, 7), 14) == (0, 1, 4, 6)
    for m, A in answer:
        lifts = lift_classes(A, m)
        print("Base", m, A, "lifts", lifts)
        if m == 1:
            assert lifts == [(0, 1)]
        elif m == 14:
            assert not lifts
        elif A == (0, 1, 3, 10):
            assert lifts == [(0, 1, 3, 15, 25), (0, 1, 4, 6, 16),
                             (0, 1, 4, 16, 24), (0, 1, 9, 15, 19)]
        else:
            assert lifts == [canonical([1 << i for i in range(len(A)+1)], 2*m)]
            continue
        for B in lifts:
            assert not lift_classes(B, 2*m)
    print("Base sets checked by multiplicity-vector counts", examined)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    path()
    center_counts()
    bases()
