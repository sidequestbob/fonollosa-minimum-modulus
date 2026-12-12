"""Direct finite controls for exchanges, ordered cuts, lengths, and deletions.

These are stress tests for the algebraic identities, independent of the
contradiction argument. Some controls are explicitly excluded basic forms,
others have M >= N. The corresponding conditional hypotheses are NOT used.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations
from math import comb


def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0


def verify(A, m):
    n = len(A)
    A = frozenset(A)
    N = 2**n
    d = comb(n, 2)
    assert len({2*i % m for i in A}) == n
    layers = [[frozenset(D) for D in combinations(A, s)] for s in range(n+1)]
    used = [defaultdict(set) for _ in layers]
    repeats = [set() for _ in layers]
    pivots = [defaultdict(dict) for _ in layers]
    for s, masks in enumerate(layers):
        image = {sum(D) % m for D in masks}
        assert len(image) == len(masks)
        for word in combinations_with_replacement(A, s):
            z = sum(word) % m
            used[s][z].update(word)
            if len(set(word)) < s:
                repeats[s].add(z)
        assert image.isdisjoint(repeats[s]), (A, m, "invalid")
        for b in A:
            for U in layers[s-2] if s >= 2 else []:
                z = (sum(U)+2*b) % m
                assert b not in pivots[s][z]
                pivots[s][z][b] = U
    displacements = defaultdict(list)
    for r in range(1, n//2+1):
        for P in layers[r]:
            for Qs in layers[r]:
                if P.isdisjoint(Qs):
                    displacements[(sum(P)-sum(Qs)) % m].append((P, Qs))
    count = Counter()
    profile = Counter()
    X2 = 0
    for b, a in combinations(A, 2):
        def helpers(i, j):
            return {u for u, c in permutations(A-{i, j}, 2)
                    if (2*i+u-2*c-j) % m == 0}
        H, J = helpers(b, a), helpers(a, b)
        j = len(H)+len(J)
        if H and J:
            assert H == J and len(H) == 1
            j = -2
        rows = displacements[(2*a-2*b) % m]
        pair = Counter()
        for P, Qs in rows:
            assert b not in Qs and a not in P
            assert (a in Qs or H <= Qs) and (b in P or J <= P)
            t = int(b in P)+int(a in Qs)
            pair[t, len(P)] += 1
        count.update(pair)
        assert sum(pair[t, 1] for t in range(3)) <= 1
        match = next((t for t in range(3) if pair[t, 1]), -1)
        profile[match, j] += 1
        if match >= 1:
            assert len(rows) == 1
            continue
        strip = int(match == 0)
        higher = [(t, r, k) for (t, r), k in pair.items() if r >= 2]
        M2 = sum(k for t, r, k in higher if r == 2)
        M3 = sum(k for t, r, k in higher if r == 3)
        if (match, j) == (0, 1) and M2:
            X2 += 1
        assert sum(Q(k, comb(2*r-t-2*strip, r-strip-int(t == 2)))
                   for t, r, k in higher) <= 1
        F = sum(Q(k, 4**r) for t, r, k in higher)
        B = Q(67, 256)
        if match == 0:
            assert M2 <= 1 and M3+2*M2 <= 3-j
            for e in (Q(0), Q(3, 512)):
                assert F <= (B+e-e*M3)/4+(Q(1, 12)-B/4)*M2
            if j == 1:
                assert all(t != 0 for t, r, k in higher)
        else:
            assert M2 <= 3
            for e in (Q(0), Q(3, 512)):
                assert F <= B+e*(1-M2)
            if j >= 1:
                L = Q(9, 64) if j == 1 else Q(1, 2**(j+2))
                assert sum(Q(k, 4**r) for t, r, k in higher if t == 0) <= L
                assert sum(Q(k, comb(2*r-j, r)) for t, r, k in higher if t == 0) <= 1
                if j >= 2:
                    assert F <= Q(9, 64)+L
                    assert sum(Q(k, 4**r) for t, r, k in higher
                               if t == 2 or r < j) <= Q(9, 64)
                    assert j < 3 or M2 <= 2
    assert sum(abs(j)*k for (t, j), k in profile.items()) == 2*count[0, 1]
    assert count[2, 1] <= 1
    assert 2*X2 <= profile[0, 1]+profile[1, 1]+2

    q, edges = {}, {}
    cost = Q(0)
    missing = defaultdict(set)
    for s in range(2, n+1):
        h, k, l = s-2, s-1, n-s+1
        assert len(repeats[s])+len(repeats[n-s])+comb(n, s) <= m
        Z, vacant = Counter(), Counter()
        for z, data in pivots[s].items():
            y = sum(b in P for b, P in data.items())
            x = len(data)-y
            assert x <= l and x+y <= n
            assert h or (x, y) == (1, 0)
            Z[x, y] += 1
            if x:
                vacant[x] += len(A-used[s][z])
                assert len(used[s][z]) >= h+x+int(x+y >= 2)
                for a in A-used[s][z]:
                    missing[a].add((z, s))
        assert sum(Z.values()) <= len(repeats[s])
        assert sum(x*f for (x, y), f in Z.items()) == n*comb(n-1, h)
        assert sum(y*f for (x, y), f in Z.items()) == n*choose(n-1, h-1)
        for i in range(3):
            lhs = sum(f*choose(x, 2-i)*choose(y, i) for (x, y), f in Z.items())
            rhs = sum(f*choose(2-t, i-t)*choose(n-2-2*r+t, h-r-i+t)
                      for (t, r), f in count.items())
            assert lhs == rhs
        assert n*(len(repeats[s])-len(repeats[s-1])-comb(n-1, h)) >= sum(vacant.values())
        unused = 0
        edge_ranks = Counter()
        for b, a in permutations(A, 2):
            E = A-{b, a}
            for D in combinations(E, h):
                V = frozenset(D)
                z = (2*b+sum(V)) % m
                z2 = (2*a+sum(E-V)) % m
                s2 = n-k+1
                left, right = pivots[s][z], pivots[s2][z2]
                I = a in left and a not in left[a]
                assert I == (b in right and b not in right[b])
                unused += a not in used[s][z]
                x = sum(c not in P for c, P in left.items())
                y = sum(c not in P for c, P in right.items())
                assert x-1 == sum(c in A-V-{b} and c not in P for c, P in left.items())
                assert y-1 == sum(c in V|{b} and c not in P for c, P in right.items())
                if I:
                    W = left[a]
                    assert W <= E
                    edge_ranks[len(V-W)] += 1
                    for u in V-W:
                        assert a not in used[s-1][(z-u) % m]
                else:
                    assert a not in used[s][z] or b not in used[s2][z2]
                    cost += Q(1, max(x, y))
        assert unused == sum(x*f for x, f in vacant.items())
        choices = n*(n-1)*comb(n-2, h)
        q[k] = Q(unused, choices)
        edges[k] = {r: Q(v, choices) for r, v in edge_ranks.items()}
        for r in range(1, (n-2)//2+1):
            assert edge_ranks[r] == 2*count[0, r]*choose(n-2-2*r, h-r)
    for k in q:
        assert q[k]+q[n-k]+sum(edges[k].values()) >= 1
        if k >= 2:
            assert (k-1)*(q[k-1]-q[k]) >= sum(r*f for r, f in edges[k].items())
    for a, values in missing.items():
        translated = {(g-a*s) % m for g, s in values}
        simple = {(sum(U)-a*len(U)) % m for layer in layers
                  for U in layer if a not in U}
        assert len(translated) == len(values)
        assert len(simple) == N//2 and translated.isdisjoint(simple)
    assert cost <= 2*n*(m-N//2)
    return count, profile, X2


def controls():
    for n in range(4, 11):
        M = 2**n-1
        yield tuple(2**i for i in range(n)), M
        if n%2 == 0:
            yield tuple(2**i for i in range(1, n))+(M//2,), M-1
    yield (0, 1, 3, 10), 15
    # Subsets inherit validity from a larger binary cycle.
    for n in (6, 7, 8):
        for indices in combinations(range(n+2), n):
            if indices[0] == 0 and indices[-1] == n+1:
                yield tuple(2**i for i in indices), 2**(n+2)-1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    total, types, cases, witnesses = Counter(), Counter(), 0, 0
    for A, m in controls():
        count, profile, x2 = verify(A, m)
        total.update(count)
        types.update(profile)
        witnesses += x2
        cases += 1
    print("Direct controls", cases, "rank-two siblings", witnesses)
    print("Exchange frequencies", sorted(total.items()))
    print("Class frequencies", sorted(types.items()))
