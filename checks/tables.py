"""Reproduce the numerical examples in the manuscript using integer arithmetic."""
from collections import Counter
from itertools import combinations
from math import gcd


def units(m):
    return [u for u in range(1, m) if gcd(u, m) == 1]


def minimum(n):
    return 2**n - 2**(n.bit_length() - 1)


def exceptional_orbits():
    extra = {15: [(0, 1, 3, 10)],
             30: [(0, 1, 3, 15, 25), (0, 1, 4, 6, 16),
                  (0, 1, 4, 16, 24), (0, 1, 9, 15, 19)]}
    for m, reps in extra.items():
        for rep in reps:
            stabilizer = [(u, v) for u in units(m) for v in range(m)
                          if {(u*x+v) % m for x in rep} == set(rep)]
            assert stabilizer == [(1, 0)]
            assert any(gcd(x-y, m) == m//3 for x, y in combinations(rep, 2))
        n = len(reps[0])
        sets = reps + [tuple(pow(2, i, m) for i in range(n))]
        types = {gcd(x-y, m) for rep in sets for x, y in combinations(rep, 2)}
        assert types == {gcd(x, m) for x in range(1, m)}


def eleven():
    results = []
    for j in (3, 2, 1, 0):
        m = 2048 - 2**j
        powers = [pow(2, i, m) for i in range(11)]
        mult = units(m)
        # Count actual symmetries. The image of 1 fixes the translation.
        stabilizer = sum({(u*(x-1)+y) % m for x in powers} == set(powers)
                         for u in mult for y in powers)
        results.append((m, len(mult), m*len(mult)//stabilizer))
        if j == 3:
            # Translate each image of one source label to zero and
            # count the possible second labels directly.
            counts = Counter((u*(y-x)) % m for u in mult
                             for x in powers for y in powers if x != y)
            table = {1: 10, 2: 20, 3: 12, 4: 32, 6: 16, 8: 128,
                     12: 32, 15: 16, 24: 128, 30: 32, 60: 64, 120: 256,
                     255: 256, 510: 512, 1020: 1024}
            assert stabilizer == 1
            assert all(counts[y] == table.get(gcd(m, y), 0) for y in range(m))
            print("Frequencies for every nonzero second label modulo 2040 agree.")
    assert results == [(2040, 512, 1044480), (2044, 864, 1766016),
                       (2046, 600, 1227600), (2047, 1936, 360272)]
    print("Eleven labels (modulus, totient, number of sets):", results)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert [minimum(n) for n in range(2, 13)] == [
        2, 6, 12, 28, 60, 124, 248, 504, 1016, 2040, 4088]
    exceptional_orbits()
    eleven()
