"""Independent exact proof of the two graph signs from power coefficients.

No modules or tables from the manuscript are loaded. The fourth and third
variables here are v and a=(u+1)/2. The image of each polynomial is first
constructed by sparse convolution in the ordinary monomial basis.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm, prod


class Polynomial(dict):
    def __init__(self, arg):
        if not isinstance(arg, dict):
            arg = {(0, 0, 0, 0): F(arg)}
        super().__init__((k, v) for k, v in arg.items() if v != 0)

    def __add__(self, other):
        d = self.copy()
        for i, v in Polynomial(other).items():
            d[i] = d.get(i, 0) + v
        return Polynomial(d)

    __radd__ = __add__

    def __mul__(self, other):
        d = {}
        for i, v in Polynomial(other).items():
            for j, w in self.items():
                k = tuple(a + b for a, b in zip(i, j))
                d[k] = d.get(k, 0) + v*w
        return Polynomial(d)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __pow__(self, n):
        return prod([self]*n, start=Polynomial(1))


def cuts():
    x, y, a, v = (Polynomial({tuple(int(i == j) for j in range(4)): F(1)})
                  for i in range(4))
    u = 2*a-1
    t = F(1, 2)*(1-v)
    mu, w, c = F("9.68"), F("5.7"), F("4.61")

    def odd(z):
        return F("-14.6")+10*z+5*z**2

    def f(z, imbalance):
        return F("5.96")-16*z+F("16.5")*z**2+imbalance*odd(z)

    H = (x-y)*((1-x)*f(x, u)-(1-y)*f(y, -u))
    A = F("21.96")-F("32.5")*(x+y)+F("16.5")*(x**2+x*y+y**2)
    B = (1-x)*odd(x)+(1-y)*odd(y)
    p = 40*A-B**2
    assert 4*A*(10*u**2-H) == (2*A*(x-y)-B*u)**2+p*u**2
    q = (x**2-x*y+y-t)*f(x, u)+(y**2-x*y+x-t)*f(y, -u)
    for I in (0, 1):
        phi = lambda b, d, z: f(b, z)*((b-t)*(I-b)-(1-b)*(d-t))
        assert I*H-(1-I)*q == phi(x, y, u)+phi(y, x, -u)
    D = F("0.02")+(1+u)*x
    g = (1-t)**2+D*((1-t)*(mu*t+w*u**2-c+2*v*q)-20*v*t*u**2)
    assert mu/2 > c
    margin = c-w*F(98, 10000)-mu*F(67, 256)-F(200, 99)
    assert margin == F(19819, 39600000)
    print("G2-G6 signed identity, completed square, terminal margin", margin)
    return p, g


def bernstein_table(poly):
    # z**j = sum_i binom(i,j)/binom(d,j) b_{i,d}(z)
    degrees = tuple(map(max, zip(*poly)))
    raw = {}
    for powers, coef in poly.items():
        scale = coef / prod(comb(d, j) for d, j in zip(degrees, powers))
        for ix in product(*(range(j, d+1) for d, j in zip(degrees, powers))):
            value = scale * prod(comb(i, j) for i, j in zip(ix, powers))
            raw[ix] = raw.get(ix, 0) + value
    assert len(raw) == prod(d+1 for d in degrees)
    scale = lcm(*(v.denominator for v in raw.values()))
    return degrees, {i: int(v*scale) for i, v in raw.items()}, scale


def split(coeffs, axis, n):
    # de Casteljau at 1/2, by repeated addition of adjacent entries.
    left, right = {}, {}
    for base in coeffs:
        if base[axis]:
            continue
        line = [base[:axis]+(i,)+base[axis+1:] for i in range(n+1)]
        values = [coeffs[key] for key in line]
        for i in range(n+1):
            left[line[i]] = values[0] << (n-i)
            right[line[n-i]] = values[-1] << (n-i)
            values = [u+v for u, v in zip(values, values[1:])]
    assert len(left) == len(right) == len(coeffs)
    return left, right


def prove(name, poly, expected_degree):
    degrees, table, scale = bernstein_table(poly)
    assert degrees == expected_degree
    stack = [(table, scale, 0)]
    lower_bound, leaves, depth = None, 0, 0
    while stack:
        coeffs, denom, step = stack.pop()
        least = min(coeffs.values())
        if least > 0:
            local = F(least, denom)
            lower_bound = local if lower_bound is None else min(lower_bound, local)
            leaves += 1
            depth = max(step, depth)
            continue
        # Select the first interior index cycling from this depth.
        index = min(coeffs, key=coeffs.get)
        axis = next(a for i in range(4) if 0 < index[a := (step+i)%4] < degrees[a])
        degree = degrees[axis]
        assert step < 100
        for piece in split(coeffs, axis, degree):
            stack.append((piece, denom << degree, step+1))
    assert lower_bound > 0
    print(name, "terms", len(poly), "multidegree", degrees, "leaves", leaves,
          "depth", depth, "lower bound", lower_bound)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    p, g = cuts()
    prove("G4", p, (6, 6, 0, 0))
    prove("G5", g, (5, 4, 3, 3))
