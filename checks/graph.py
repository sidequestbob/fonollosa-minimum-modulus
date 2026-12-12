"""Verify the two polynomial signs for complementary cuts.

Only Python's standard library is needed. The coefficients on the original
box come from exact interpolation on the full product grid. All subsequent
subdivision uses integer arithmetic up to a common positive scale.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, lcm, prod


MU = F(968, 100)
W = F(57, 10)
C = F(461, 100)


def edge(x, y):
    def B(z):
        return (1-z)*(-F(146, 10)+10*z+5*z*z)

    A = F(2196, 100)-F(65, 2)*(x+y)+F(33, 2)*(x*x+x*y+y*y)
    return 40*A-(B(x)+B(y))**2


def nonedge(x, y, a, v):
    def V(z, u):
        return F(596, 100)-16*z+F(33, 2)*z*z+u*(-F(146, 10)+10*z+5*z*z)

    u, t = 2*a-1, (1-v)/2
    D = F(1, 50)+(1+u)*x
    Q = (x*x-x*y+y-t)*V(x, u)+(y*y-x*y+x-t)*V(y, -u)
    return (1-t)**2+D*((1-t)*(MU*t+W*u*u-C+2*v*Q)-20*v*t*u*u)


@cache
def inverse(n):
    """Inverse of evaluation at 0, 1/n, ..., 1 in the Bernstein basis."""
    m = [[F(comb(n, j)*i**j*(n-i)**(n-j), n**n) for j in range(n+1)]
         + [int(i == j) for j in range(n+1)] for i in range(n+1)]
    for j in range(n+1):
        pivot = m[j][j]
        assert pivot != 0
        m[j] = [F(x, pivot) for x in m[j]]
        for i in range(n+1):
            if i != j:
                m[i] = [x-m[i][j]*y for x, y in zip(m[i], m[j])]
    for i, row in enumerate(m):
        assert row[:n+1] == [int(i == j) for j in range(n+1)]
    return [row[n+1:] for row in m]


def transform(coeff, step, matrix):
    """Apply one matrix along the specified tensor axis."""
    size = len(matrix)
    out = [None]*len(coeff)
    for block in range(0, len(coeff), size*step):
        for start in range(block, block+step):
            line = coeff[start:start+size*step:step]
            for i, row in enumerate(matrix):
                out[start+i*step] = sum(a*b for a, b in zip(row, line))
    return out


@cache
def halves(n):
    """Both midpoint restriction matrices, multiplied by 2**n."""
    left = [[comb(i, j)*2**(n-i) for j in range(n+1)] for i in range(n+1)]
    return left, [row[::-1] for row in left[::-1]]


def prove(poly, degrees):
    grid = [[F(i, n) for i in range(n+1)] for n in degrees]
    steps = [prod(n+1 for n in degrees[j+1:]) for j in range(len(degrees))]
    coeff = [poly(*x) for x in product(*grid)]
    for n, step in zip(degrees, steps):
        coeff = transform(coeff, step, inverse(n))
    scale = lcm(*(c.denominator for c in coeff))
    coeff = [c.numerator*(scale//c.denominator) for c in coeff]

    def visit(values, depth):
        least = min(values)
        if least > 0:
            return 1, depth
        # Choose an interior coordinate of the least coefficient.
        index = values.index(least)
        choices = []
        for axis, (n, step) in enumerate(zip(degrees, steps)):
            i = (index//step) % (n+1)
            if 0 < i < n:
                score = i*(n-i)*(values[index-step]+values[index+step]-2*least)
                choices.append((score, -axis))
        assert choices and depth < 100
        axis = -max(choices)[1]
        children = [visit(transform(values, steps[axis], mat), depth+1)
                    for mat in halves(degrees[axis])]
        return sum(count for count, h in children), max(h for count, h in children)

    count, depth = visit(coeff, 0)
    print(poly.__name__, "positive on", count, "boxes at maximum depth", depth)


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    prove(edge, (6, 6))
    prove(nonedge, (5, 4, 3, 3))
    assert MU/2 > C
    margin = C-W*F(98, 100**2)-MU*F(67, 256)-F(200, 99)
    assert margin > 0
    print("Graph margin at 100 labels:", margin)


if __name__ == "__main__":
    check()
