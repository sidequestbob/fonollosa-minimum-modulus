"""Independent checks for the finite combinatorics in the signed row proof."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def parse(text):
    return tuple(tuple(frozenset(sign) for sign in row.split("-"))
                 for row in text.split())


def allowed(r1, r2):
    a, b = r1
    c, d = r2
    if not (a & d and b & c):
        return False
    # A single sign swap at fixed support violates injective doubling.
    return not (a|b == c|d and len(a & c) == 1)


def canonical(rows, labels):
    # A column is the vector of signs of a single label in the rows.
    # Sorting columns quotients by *all* permutations of the labels.
    return min(tuple(sorted(tuple(u*((x in p)-(x in q)) for p, q in order)
                            for x in labels))
               for order in permutations(rows) for u in (-1, 1))


def table(rows, labels):
    return {"".join(word) for s in range(len(labels)+1)
            for word in combinations(labels, s)
            if all(not p.issubset(word) and q.intersection(word) for p, q in rows)}


def enumerate_cores():
    cases = {
        4: {"ab-cd cd-ab": "ac ad bc bd"},
        5: {
            "ab-cd ce-ad": "d de ac acd ad ade cd bcd bd bde",
            "ab-cd cd-ae": "de ce bde bce ad ade ac ace",
            "ab-cd ac-be bd-ae": "de ade ce bce cde",
            "ab-cd ac-be de-ab": "bd bc bcd bce"},
        6: {
            "ac-bd be-af": None,
            "ac-bd be-af df-ce": "bcf ade",
            "ad-bc be-af cf-ae": "ac ab ace abf abc",
            "ae-bc bf-ad cd-ab": "bd ac ab bde acf abd abc",
            "ad-bc be-ac cf-ab": "bc ac ab bcd ace abf abc"}
    }

    for k in (4, 5, 6):
        labels = "abcdef"[:k]
        first, = parse("ab-cd")
        others = [(a, b) for a in map(frozenset, combinations(labels, 2))
                  for b in map(frozenset, combinations(labels, 2))
                  if not a & b and allowed(first, (a, b))]
        actual = set()
        for extra in (1, 2):
            for rows in combinations(others, extra):
                if extra == 2 and not allowed(*rows):
                    continue
                complete = (first, *rows)
                if set.union(*(set(a|b) for a, b in complete)) != set(labels):
                    continue
                actual.add(canonical(complete, labels))
        claimed = set()
        for pattern, listing in cases[k].items():
            rows = parse(pattern)
            claimed.add(canonical(rows, labels))
            V = table(rows, labels)
            if listing is not None:
                assert V == set(listing.split()), (pattern, V, listing)
            if k == 6 and pattern != "ac-bd be-af df-ce":
                assert all(any(set(pair) < set(t) for pair in V if len(pair) == 2)
                           for t in V if len(t) == 3)
                if len(rows) == 2:
                    assert len(V) == 16
            if k == 5 and len(V) in (5, 10):
                order = listing.split()
                for a, b in zip(order[::2], order[1::2]):
                    assert len(set(a)^set(b)) == 1
        assert actual == claimed, (k, actual-claimed, claimed-actual)
        print("Rank-two supports", k, "inequivalent patterns", len(actual))


def rank_two_graph():
    # Each negative pair must meet three positive edges. With degree <=2,
    # both negative positions must be among the <=8 positive vertices.
    # We can enumerate all graphs of maximum degree 2 via component lengths.
    seen = set()
    feasible = 0
    for lengths in product(range(5), repeat=4):
        if sum(lengths) != 4 or tuple(sorted(lengths, reverse=True)) != lengths:
            continue
        lengths = [x for x in lengths if x]
        for cycles in product(*(range(1+int(x >= 3)) for x in lengths)):
            edges, k = [], 0
            for L, circle in zip(lengths, cycles):
                for i in range(L):
                    edges.append({k+i, k+((i+1) % (L+1-circle))})
                k += L+1-circle
            options = []
            for j, edge in enumerate(edges):
                opts = [set(b) for b in combinations(set(range(k))-edge, 2)
                        if all(set(b) & e for i, e in enumerate(edges) if i != j)]
                options.append(opts)
            seen.add((tuple(lengths), cycles))
            for neg in product(*options):
                disp = [tuple((i in p)-(i in q) for i in range(k))
                        for p, q in zip(edges, neg)]
                impossible = False
                for f, g in combinations(disp, 2):
                    if sorted(u-v for u, v in zip(f, g) if u != v) == [-2, 2]:
                        impossible = True
                if impossible:
                    continue
                # The only possibility not eliminated by injective doubling
                # has a linear combination forcing a rival to a subset.
                feasible += 1
                assert any(
                    (lambda d: max(d) == 1 and min(d) < -1)(
                        tuple(sum(a*b for a, b in zip(row, w)) for row in zip(*disp)))
                    for w in set(permutations((1, 1, -1, -1))))
    assert len(seen) == 7 and feasible == 1
    print("Four-edge graph types", len(seen), "doubles-surviving labelings", feasible)


def arithmetic():
    for k, g in [(3, Q(23, 56)), (4, Q(13, 30))]:
        values = {}
        for p, q in product(range(4), repeat=2):
            if p+q:
                S = Q(comb(2*k, k)*comb(p+q, p), comb(2*k+p+q, k+p))
                values[p, q] = S*(1+Q(p*q, 2*(k+p)*(k+q)))
        assert max(values.values()) == 1-g
        assert Q(k+1, 2*k+1) <= 1-g
    w = Q(210, 949)
    B = Q(67, 256)
    third = Q(5, 16)/(1+Q(23, 112)-w*Q(9, 56)*Q(13, 60))
    fourth = Q(35, 128)/(1+w*Q(13, 60))
    assert third == fourth == Q(2555, 9792) < B
    assert Q(63, 256) < third
    assert Q(1, 16)+Q(9*10+12, 16*32) == B
    assert (B-Q(1, 4))/2 == Q(3, 512)
    assert Q(5, 16)/Q(10, 9) == Q(9, 32)
    assert Q(5, 8)/Q(29, 27) == Q(135, 232)
    assert Q(5, 32)+B+Q(135, 232) == Q(7423, 7424)
    assert Q(5, 32)+Q(1, 3)+Q(1, 2) < 1
    deficits = (
        Q(1, 6)+Q(28, 64),
        Q(1, 6)+Q(9, 64)+Q(1, 16)+Q(1, 4),
        Q(1, 8)+2*Q(1, 4),
        Q(1, 4)+Q(1, 16)+Q(1, 4),
        Q(1, 6)+Q(1, 4)+Q(1, 16)+Q(1, 8),
        Q(1, 6)+Q(1, 4)+Q(9, 64)+Q(1, 16),
        B/2+Q(1, 4)+(Q(5, 16)+Q(1, 6))/2)
    assert max(deficits) == Q(5, 8)
    for j in range(1, 6):
        L = Q(9, 64) if j == 1 else Q(1, 2**(j+2))
        assert L <= B-(Q(1, 3)-B)*j/2
    print("Inversion ratios, row arithmetic, center, domain and exchange bounds passed")


def assignments():
    # Enumerate a relaxation of the local nine-assignment constraints.
    # All weights below are doubled to avoid rounding.
    configs = defaultdict(list)
    for u in product(range(4), repeat=4):
        hot = {(i+j)%4 for i, m in enumerate(u) if m == 3 for j in (0, 1)}
        configs[sum(u)].append((u, hot))
    best = None
    tested = 0
    for a in product(range(4), repeat=4):
        if sum(a) > 6:
            continue
        for t in product(range(3), repeat=4):
            if any(k > 1 and j == 2 for k, j in zip(a, t)):
                continue
            # At ordinary corners maximize over the option of a C row.
            corners = [max(k if j == 0 else 2*(j-1),
                           4 if k+j == 1 else 2 if not k+j else -100)
                       for k, j in zip(a, t)]
            for t0 in range(3):
                center = [4, 4 if sum(a) == 0 else 0, 2][t0]
                for u, hot in configs[sum(t)+t0]:
                    if any(a[i] or t[i] == 0 for i in hot):
                        continue
                    corner = sum(corners[i] if i not in hot else
                                 0 if t[i] == 1 else -4 for i in range(4))
                    edge = sum(2*(j-1) if j > 0 else min(a[i], a[(i+1)%4])
                               for i, j in enumerate(u))
                    tested += 1
                    score = corner+edge+center
                    if best is None or score > best[0]:
                        best = score, a, t, t0, u
    assert best[0] <= 24, best
    print("Relaxed nine-assignment cases", tested, "maximum sum of weights",
          Q(best[0], 2), "at", best[1:])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    rank_two_graph()
    enumerate_cores()
    arithmetic()
    assignments()
