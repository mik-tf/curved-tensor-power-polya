"""Exact certificate for the Dirichlet classification of the unit hemispheres S^d_+ and the
Neumann count. Every comparison is between integers or fractions; no floating point is used
to decide anything. pi and e enter only through rational bounds.

Notation: b=(d-1)/2, p=d/2, W_n(L) = (Gamma(p+1)/d!)^n L^(np) / Gamma(np+1).
"""
import math
from fractions import Fraction as F
from itertools import accumulate
from math import comb, factorial as fac, isqrt

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import WIDTH, convolve_modes, dirichlet_modes, gamma_half, unpack  # noqa: E402

TOP = 12000              # exact counts for L <= TOP, analytic tail for L >= TOP
PI_LO, PI_HI = F(333, 106), F(22, 7)
E_HI = F(2719, 1000)
assert sum(F(1, fac(k)) for k in range(12)) + F(2, fac(12)) < E_HI


def tail(d, g, c):
    """For all L >= TOP: sum of mult*(R^2-k^2)^g, R^2=L+b^2+a, is below the classical value,
    where c = b^2 + a - s collects the shifts (Lemma `tail`)."""
    b, total_power = F(d - 1, 2), g + F(d, 2)

    def integral(j):
        return gamma_half(j + 1) * fac(g) / 2 / gamma_half(j + 3 + 2 * g)

    def peak(j):
        square = F(j, j + 2 * g) ** j * F(2 * g, j + 2 * g) ** (2 * g)
        root = isqrt(int(square * 10 ** 30))
        assert b ** (j + 1) * 10 <= F(root, 10 ** 15) * 109 ** j
        return F(root + 1, 10 ** 15)

    assert TOP >= 109 ** 2
    left = 109 * (b * integral(d - 2) - peak(d - 1))
    right = F(11, 10) * b * peak(d - 2) + total_power * c * integral(d - 1)
    assert left > right, ("tail", d, g, c, float(left), float(right))


def riesz(d, g, denom=16, grid=4000):
    """R_g(L) <= classical for every real L > 0 on ONE factor. R_g and the classical value both
    increase, so R_g(end) <= classical(start) settles a whole interval."""
    modes, den = dirichlet_modes(d, TOP), 1
    for i in range(1, g + 1):
        den *= d + 2 * i                       # Gamma(p+1)/Gamma(g+p+1) = 2^g/den
    start, stop, steps = d * denom, TOP * denom, 0   # nothing below the first eigenvalue d
    while start < stop:
        end = min(stop, start + max(1, start // grid))
        total = sum(m * (end - denom * e) ** g for e, m in modes if denom * e < end)
        lhs = total * fac(d) * den
        rhs = fac(g) * 2 ** g
        assert lhs * lhs * denom ** d <= rhs * rhs * start ** (2 * g + d), ("riesz", d, g, start)
        start, steps = end, steps + 1
    tail(d, g, F((d - 1) ** 2, 4))
    return steps


def coefficient(d, n, pi):
    """Gamma(p+1)^n / (d!^n Gamma(np+1)), using the given rational value for pi."""
    return (gamma_half(d + 2) / fac(d)) ** n * pi ** ((d % 2) * (n // 2)) / gamma_half(n * d + 2)


def single_copy():
    print("[1] one copy, all d")
    for d in range(2, 13):
        for l in range(1, 200):
            lam = l * (l + d - 1)
            count = comb(l + d - 1, d)
            assert count == sum(comb(j + d - 2, d - 1) for j in range(1, l + 1))
            square, bound = (count * fac(d)) ** 2, lam ** d
            assert square == bound if d == 2 else square > bound
            # Neumann: comb(l+d-1,d) modes lie strictly below lam, so the same number is a lower bound
            assert count == sum(comb(j + d - 1, d - 1) for j in range(l))
            assert (count * fac(d)) ** 2 >= bound
    print("    d=2: equality N(l(l+1)) = W at every eigenvalue, so n=1 holds")
    print("    d=3..12: N > W at every tested eigenvalue (all l: pairing identity in the paper)")
    print("    Neumann d=2..12: count strictly below l(l+d-1) is >= W (same pairing identity)")


def thresholds():
    print("[2] one-factor Riesz bounds, all real L")
    for d, g in [(3, 2), (4, 2), (5, 2), (6, 33)]:
        print(f"    d={d}: R_{g} <= classical ({riesz(d, g)} exact intervals up to {TOP}, then tail)")
    print("[3] exact counts of n copies")
    for d, last in [(3, 2), (4, 2), (5, 3), (6, 11)]:
        modes = dirichlet_modes(d, TOP)
        assert sum(m for _, m in modes) ** last < 1 << WIDTH
        one = sum(m << (WIDTH * e) for e, m in modes)
        packed, check = one, one
        mask = (1 << (WIDTH * (TOP + 1))) - 1
        for n in range(2, last + 1):
            packed = convolve_modes(packed, modes, TOP)
            check = (check * one) & mask         # second algorithm: one dense product
            assert packed == check
            counts = list(accumulate(unpack(packed, TOP)))
            assert counts[-1] < 1 << (WIDTH - 8)
            shift = 0 if n == last else 4
            co = coefficient(d, n, PI_LO)
            for lam in range(n * d, TOP + 1):
                assert (counts[lam] * co.denominator) ** 2 <= co.numerator ** 2 * (lam + shift) ** (n * d)
            if shift == 0:
                near = float(coefficient(d, n, F(math.pi)))     # printed for information only
                end = 6001 if d == 3 else 3000
                ratio, at = max((counts[x] / near / float(x) ** (n * d / 2), x) for x in range(n * d, end))
                print(f"    d={d} n={n}: N <= W at every L <= {TOP}; largest ratio for L < {end} is {ratio:.6f} at L={at} (N={counts[at]})")
            else:
                x = 10 if d == 5 else 6 * n + 8
                hi = coefficient(d, n, PI_HI)
                assert (counts[x] * hi.denominator) ** 2 > hi.numerator ** 2 * x ** (n * d)
                if d == 6:
                    assert counts[x] == 1 + 6 * n
                ratio = counts[x] / float(hi) / x ** (n * d / 2)
                print(f"    d={d} n={n}: FAILS at L={x}: N={counts[x]}, N/W > {ratio - 5e-7:.6f}; N <= W(L+4) for L <= {TOP}")
            # tail for the n-fold count: order g=(n-1)p, previous shift, new shift
            if d in (4, 6):
                prev = F((d - 1) ** 2, 4) if n == 2 else F(4)
                tail(d, (n - 1) * d // 2, prev + F((d - 1) ** 2, 4) - shift)
            if d == 5 and n == 3:
                tail(5, 5, 4 + F(4) - 0)
            if d == 3:
                # 12 N_2 <= sum k(k-1)(R^2-k^2)^(3/2), R^2=L+2; see the paper. R > 77 for L >= 6000.
                b1, b2 = F(18592, 10 ** 5), F(32476, 10 ** 5)   # maxima of k^2(1-k^2)^1.5 and k(1-k^2)^1.5
                assert b1 ** 2 > F(108, 3125) and b2 ** 2 > F(27, 256)
                assert 77 ** 2 < 6002
                assert 77 * (F(1, 5) - b1) > b2 + 3 * PI_HI / 16
                print("    d=3 n=2: tail inequality holds for every L >= 6000")
    print("    tails for d=4,5,6 hold for every L >= 12000")


def never():
    print("[4] d >= 7 fails for every n, at L = n d")
    for d in (7, 8):
        sq = (gamma_half(d + 2) / fac(d)) ** 2 * (PI_HI if d % 2 else 1) * (2 * E_HI) ** d
        assert sq < 1
        print(f"    d={d}: (Gamma(d/2+1)/d! (2e)^(d/2))^2 < {float(sq) + 5e-7:.6f} < 1")
    assert E_HI < 8
    print("    step d -> d+2 multiplies the bound by e/(d+1) < 1, so all d >= 7 are covered")
    sq = (gamma_half(8) / fac(6)) ** 2 * F(27, 10) ** 6 * 2 ** 6
    assert sq > 1
    print("    d=6: the same quantity exceeds 1, so this argument stops exactly at d=7")


if __name__ == "__main__":
    single_copy()
    thresholds()
    never()
    print("PASS: least good power for d=2,3,4,5,6 is 1,2,2,3,11; none for d >= 7")
