"""Exact helpers for the unit hemisphere S^d_+. Integers and fractions only."""
from fractions import Fraction
from math import comb, factorial, isqrt

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

WIDTH = 384  # bits per slot in the packed convolutions


def dirichlet_modes(d, top):
    """Pairs (eigenvalue l(l+d-1), multiplicity) with l >= 1 and eigenvalue <= top."""
    return [(l * (l + d - 1), comb(l + d - 2, d - 1))
            for l in range(1, isqrt(top) + 1) if l * (l + d - 1) <= top]


def neumann_modes(d, top):
    """Pairs (eigenvalue l(l+d-1), multiplicity) with l >= 0 and eigenvalue <= top."""
    return [(l * (l + d - 1), comb(l + d - 1, d - 1))
            for l in range(0, isqrt(top) + 1) if l * (l + d - 1) <= top]


def unpack(packed, top):
    """Coefficients 0..top of a packed nonnegative integer polynomial."""
    step = WIDTH // 8
    raw = (packed & ((1 << (WIDTH * (top + 1))) - 1)).to_bytes(step * (top + 1), "little")
    return [int.from_bytes(raw[i:i + step], "little") for i in range(0, len(raw), step)]


def convolve_modes(packed, modes, top):
    """Multiply a packed spectrum by a sparse one-factor spectrum, one shift per eigenvalue."""
    mask = (1 << (WIDTH * (top + 1))) - 1
    return sum((packed * m) << (WIDTH * e) for e, m in modes) & mask


def gamma_half(i):
    """Gamma(i/2), with the factor sqrt(pi) left out when i is odd."""
    k = i // 2
    return Fraction(factorial(2 * k), 4 ** k * factorial(k)) if i % 2 else Fraction(factorial(k - 1))
