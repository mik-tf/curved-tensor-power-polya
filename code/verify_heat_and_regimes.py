"""Checks behind Theorem 1 and the heat-trace statements on round hemispheres.

A. The constants of the comparison: half-integer Gamma identities, exact.
B. The elementary inequalities used in the regimes of the proof: first two exact,
   Stirling factor checked in 60-digit Decimal with stated tolerance.
C. The unit hemisphere of S^3: one copy fails at every eigenvalue, two copies hold.
D. The strict heat inequality on hemispheres, at rational times, with 60-digit
   decimals and a stated margin.  A finite sample, not a proof for all times.
E. Neumann hemispheres: the counting inequality at every node, exact.
"""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import convolve_modes, dirichlet_modes, gamma_half, neumann_modes, unpack  # noqa: E402

getcontext().prec = 60
MARGIN = Decimal(10) ** -30
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")


def need(ok, what):
    if not ok:
        raise SystemExit("FAIL: " + what)


def gam(i):
    """Gamma(i/2) as (rational, power of sqrt(pi))."""
    return F(gamma_half(i)), i % 2


def constants():
    """w_a * w_b = w_{a+b}, and t int e^{-tu} L_{0,d} u^{d/2} du = (4 pi t)^{-d/2}."""
    n = 0
    for a in range(1, 13):
        for b in range(1, 13):
            # Beta(a/2, b/2) by the recursion B(x+1, y) = B(x, y) x/(x+y) must match Gammas.
            ga, gb, gc = gam(a), gam(b), gam(a + b)
            ga2, gc2 = gam(a + 2), gam(a + b + 2)
            need(ga2[0] * gb[0] / gc2[0] == ga[0] * gb[0] / gc[0] * F(a, a + b), "Beta recursion")
            n += 1
    for d in range(1, 40):
        need(gam(d + 2)[0] == gam(d)[0] * F(d, 2), "Gamma(p+1) = p Gamma(p)")
        n += 1
    print(f"A. {n} exact Gamma identities for the constants L_(g,m) and densities w_a: ok")


def elementary():
    n = 0
    for m in range(1, 200):
        for j in range(0, m + 1):
            # (m-j)^{3/2} >= m^{3/2} - (3/2) j m^{1/2}; compare squares when the right side is >= 0
            rhs = F(m) - F(3 * j, 2)
            need(rhs < 0 or (m - j) ** 3 >= m * rhs * rhs, "three-halves power")
            n += 1
    for d in range(2, 30):
        p = F(d, 2)
        for k in range(1, 200):
            need((1 + (k - 1) * p) / k <= p, "exponent (1+(n-1)p)/n <= p")
            n += 1
    for x2 in range(2, 400):
        # e^x x^{-x} Gamma(x+1) <= e sqrt(x), x = x2/2 >= 1
        x = Decimal(x2) / 2
        g, odd = gam(x2 + 2)
        val = Decimal(g.numerator) / Decimal(g.denominator) * (PI.sqrt() if odd else 1)
        need(val.ln() + x - x * x.ln() <= 1 + x.ln() / 2 + MARGIN, "Stirling factor")
        n += 1
    print(f"B. {n} instances of the three elementary inequalities used in the regimes: ok")


def three_sphere():
    for l in range(1, 2001):
        lam, count = l * (l + 2), comb(l + 2, 3)
        need(36 * count * count > lam ** 3, "one copy should fail")
        need(36 * count * count - lam ** 3 == lam * lam, "excess identity")
    print("C. S^3_+, n=1: at the l-th eigenvalue (6N)^2 - L^3 = L^2 > 0, l <= 2000: Polya fails")
    top = 2000
    modes = dirichlet_modes(3, top)
    one = convolve_modes(1, modes, top)
    two = unpack(convolve_modes(one, modes, top), top)
    total, worst, at = 0, F(0), 0
    for L, c in enumerate(two):
        total += c
        if L and c:
            r = F(384 * total, L ** 3)
            if r > worst:
                worst, at = r, L
    need(worst < F(314, 100), "two copies should hold")
    print(f"   S^3_+, n=2: max of 384 N/L^3 for L <= {top} is {float(worst):.6f} at L={at}, below 3.14 < pi")


def volume(d):
    """|S^d_+| = pi^{(d+1)/2} / Gamma((d+1)/2)."""
    g, odd = gam(d + 1)
    val = Decimal(g.numerator) / Decimal(g.denominator)
    if odd:
        val *= PI.sqrt()
    return (PI.ln() * (d + 1) / 2).exp() / val


def ratio(d, t, sign):
    """Theta(t) / (|M| (4 pi t)^{-d/2}); the omitted tail is far below MARGIN."""
    t = Decimal(t.numerator) / Decimal(t.denominator)
    total, l = Decimal(0), 1 if sign < 0 else 0
    while True:
        e = t * l * (l + d - 1)
        if e > 160 and l > 3 * d:
            break
        mult = comb(l + d - 2, d - 1) if sign < 0 else comb(l + d - 1, d - 1)
        total += mult * (-e).exp()
        l += 1
    return total * ((4 * PI * t).ln() * d / 2).exp() / volume(d)


def heat():
    times = [F(k, 32) for k in range(1, 97)]
    for d in range(2, 7):
        vals = [ratio(d, t, -1) for t in times]
        need(max(vals) < 1 - MARGIN, f"Dirichlet heat, d={d}")
        i = vals.index(max(vals))
        print(f"D. S^{d}_+ Dirichlet: Theta/classical < 1 at 96 times; largest {vals[i]:.6f} at t={times[i]}")
    for d in range(7, 13):
        r = ratio(d, F(1, 2), -1)
        need(r > 1 + MARGIN, f"Dirichlet heat, d={d}")
        small = ratio(d, F(1, 400), -1)
        need(small < 1 - MARGIN, f"small time, d={d}")
        print(f"   S^{d}_+ Dirichlet: ratio {r:.6f} > 1 at t=1/2, but {small:.6f} < 1 at t=1/400")
    for d in range(2, 9):
        vals = [ratio(d, t, 1) for t in times]
        need(min(vals) > 1 + MARGIN, f"Neumann heat, d={d}")
        need(all(b > a for a, b in zip(vals, vals[1:])), f"Neumann monotone, d={d}")
    print("   S^d_+ Neumann, d=2..8: ratio > 1 and increasing along the 96 times")


def neumann():
    for d in range(2, 31):
        for l in range(1, 201):
            count, lam = comb(l + d - 1, d), l * (l + d - 1)
            lhs, rhs = (count * factorial(d)) ** 2, lam ** d
            need(lhs == rhs if d == 2 else lhs > rhs, "Neumann node")
    print("E. S^d_+ Neumann: count strictly below each node >= Weyl term, d=2..30, l <= 200 (equality for d=2)")
    need(sum(m for e, m in neumann_modes(4, 400) if e < 40) == comb(5 + 3, 4), "mode table")


if __name__ == "__main__":
    constants()
    elementary()
    three_sphere()
    heat()
    neumann()
    print("PASS: constants, regime inequalities, S^3_+ failure at n=1 and range check at n=2, heat samples")
