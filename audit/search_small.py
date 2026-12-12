"""Independent direct census at n=6,7. No path, mass or layer lemma is used.

The validity recursion tests each possible multiplicity of the new label,
using bitsets of possible sums of words over the current prefix. Normalize
by the full affine unit group and retain only lexicographically least
prefixes. Every initial segment of the least member in a full orbit is
itself minimal, since adding points cannot increase any order statistic.
"""
import sys
from math import gcd


def canonical(A, m):
    return min(tuple(sorted((x-y)*u % m for x in A))
               for u in range(1, m) if gcd(u, m) == 1 for y in A)


def census(m, n):
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    multiples = [[(j*u) % m for j in range(m)] for u in range(m)]
    # For each ordered difference, record its least positive image, and
    # the complete list of units attaining that image.
    best = [min(multiples[u][i] for u in units) for i in range(m)]
    pullbacks = [[multiples[u] for u in units if multiples[u][i] == best[i]]
                 for i in range(m)]
    result = []
    probes = 0
    full = (1 << m)-1

    def rotate(mask, offset):
        return ((mask << offset) & full) | (mask >> (m-offset))

    def visit(A, words, total, allowed):
        nonlocal probes
        k = len(A)
        # Multiplicity zero of the new symbol. Removed candidates can also
        # be discarded in every descendant by subset inheritance.
        allowed &= ~rotate(words[k+1], (-total) % m)
        while allowed:
            bit = allowed & -allowed
            allowed ^= bit
            x = bit.bit_length()-1
            probes += 1
            # Multiplicity one is handled by validity of A. Multiplicity
            # 1+j leaves a word of length k-j and sum total-j*x.
            target = total-x
            for j in range(1, k+1):
                if words[k-j] >> (target % m) & 1:
                    break
                target -= x
            else:
                B = (*A, x)
                # Check all affine maps that put a pair at 0,d. A smaller
                # second coordinate is already excluded by the allowed mask.
                if not minimal(B):
                    continue
                if len(B) == n:
                    assert B == canonical(B, m)
                    result.append(B)
                    continue
                reachable = [1]
                for rank in range(1, n+1):
                    reachable.append(words[rank] | rotate(reachable[-1], x))
                visit(B, reachable, (total+x) % m, allowed & compatible[x])

    def minimal(B):
        for a in B:
            for b in B:
                delta = (b-a) % m
                if best[delta] != d:
                    continue
                for transform in pullbacks[delta]:
                    low = min(transform[c-a] for c in B if c != a and c != b)
                    if low < B[2]:
                        return False
                    if low == B[2] and tuple(sorted(transform[c-a] for c in B)) < B:
                        return False
        return True

    for d in sorted(set(best)-{0}):
        compatible = [sum(1 << x for x in range(a+1, m) if best[x-a] >= d)
                      for a in range(m)]
        # Every two-element set of distinct labels is valid.
        words = [1]
        for _ in range(n):
            words.append(words[-1] | rotate(words[-1], d))
        visit((0, d), words, d, compatible[0] & compatible[d])
    return result, probes


def run(n):
    assert 6 <= n <= 7
    N = 1 << n
    expected = []
    for i in range(n.bit_length()):
        m = N-(1 << i)
        expected.append((m, canonical([1 << j for j in range(n)], m)))
    if n%2 == 0:
        exception = [1 << j for j in range(1, n)]+[N//2-1]
        expected.append((N-2, canonical(exception, N-2)))
    actual = []
    calls = 0
    for m in range(n, N):
        sets, tests = census(m, n)
        actual.extend((m, A) for A in sets)
        calls += tests
        if m % 16 == 0:
            print("size", n, "through modulus", m, "probes", calls, flush=True)
    print("Census", n, "total probes", calls, "orbits", actual, flush=True)
    assert sorted(expected) == actual


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    for size in map(int, sys.argv[1:] or [6, 7]):
        run(size)
