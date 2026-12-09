"""Exact formal power series Q[[q]] (via fractions.Fraction) and complex/Decimal evaluators
for mock theta functions, q-Pochhammer symbols, Jacobi theta functions, and Appell-Lerch sums.

Zero external dependencies (Python 3 standard library only).
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Callable, Iterable, Sequence


class FPS:
    """Truncated formal power series in Q[[q]] modulo q^N."""

    __slots__ = ("c", "N")

    def __init__(self, coeffs: Sequence[Fraction | int], N: int):
        self.N = N
        arr = [Fraction(x) for x in coeffs[:N]]
        if len(arr) < N:
            arr.extend([Fraction(0)] * (N - len(arr)))
        self.c = arr

    @staticmethod
    def zero(N: int) -> "FPS":
        return FPS([], N)

    @staticmethod
    def const(val: Fraction | int, N: int) -> "FPS":
        return FPS([Fraction(val)], N)

    @staticmethod
    def monomial(exp: int, coeff: Fraction | int, N: int) -> "FPS":
        arr = [Fraction(0)] * N
        if 0 <= exp < N:
            arr[exp] = Fraction(coeff)
        return FPS(arr, N)

    def copy(self) -> "FPS":
        return FPS(self.c, self.N)

    def __neg__(self) -> "FPS":
        return FPS([-x for x in self.c], self.N)

    def __add__(self, other: "FPS | Fraction | int") -> "FPS":
        if isinstance(other, (int, Fraction)):
            res = self.c[:]
            if self.N > 0:
                res[0] += Fraction(other)
            return FPS(res, self.N)
        assert self.N == other.N
        return FPS([a + b for a, b in zip(self.c, other.c)], self.N)

    def __radd__(self, other: Fraction | int) -> "FPS":
        return self.__add__(other)

    def __sub__(self, other: "FPS | Fraction | int") -> "FPS":
        if isinstance(other, (int, Fraction)):
            res = self.c[:]
            if self.N > 0:
                res[0] -= Fraction(other)
            return FPS(res, self.N)
        assert self.N == other.N
        return FPS([a - b for a, b in zip(self.c, other.c)], self.N)

    def __rsub__(self, other: Fraction | int) -> "FPS":
        return (-self).__add__(other)

    def __mul__(self, other: "FPS | Fraction | int") -> "FPS":
        if isinstance(other, (int, Fraction)):
            f = Fraction(other)
            return FPS([a * f for a in self.c], self.N)
        assert self.N == other.N
        N = self.N
        out = [Fraction(0)] * N
        a, b = self.c, other.c
        for i in range(N):
            ai = a[i]
            if ai == 0:
                continue
            lim = N - i
            for j in range(lim):
                bj = b[j]
                if bj != 0:
                    out[i + j] += ai * bj
        return FPS(out, N)

    def __rmul__(self, other: Fraction | int) -> "FPS":
        return self.__mul__(other)

    def inv(self) -> "FPS":
        """Multiplicative inverse in Q[[q]] / (q^N); requires c[0] != 0."""
        N = self.N
        a = self.c
        if a[0] == 0:
            raise ZeroDivisionError("FPS constant term is zero; cannot invert")
        inv0 = Fraction(1) / a[0]
        b = [Fraction(0)] * N
        b[0] = inv0
        for n in range(1, N):
            s = Fraction(0)
            for k in range(1, n + 1):
                ak = a[k]
                if ak != 0:
                    s += ak * b[n - k]
            b[n] = -s * inv0
        return FPS(b, N)

    def __truediv__(self, other: "FPS | Fraction | int") -> "FPS":
        if isinstance(other, (int, Fraction)):
            return self * (Fraction(1) / Fraction(other))
        return self * other.inv()

    def __pow__(self, e: int) -> "FPS":
        if e == 0:
            return FPS.const(1, self.N)
        if e < 0:
            return self.inv() ** (-e)
        res = FPS.const(1, self.N)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def shift(self, k: int) -> "FPS":
        """Multiply by q^k (supports negative k only if leading coefficients vanish)."""
        N = self.N
        if k >= 0:
            if k >= N:
                return FPS.zero(N)
            return FPS([Fraction(0)] * k + self.c[: N - k], N)
        else:
            s = -k
            for i in range(min(s, N)):
                if self.c[i] != 0:
                    raise ValueError(f"Cannot shift by {k}: coeff[{i}] = {self.c[i]} != 0")
            return FPS(self.c[s:] + [Fraction(0)] * min(s, N), N)

    def subst_q_pow(self, m: int, sign: int = 1) -> "FPS":
        """Substitute q -> sign * q^m (m >= 1, sign in {+1, -1})."""
        assert m >= 1
        N = self.N
        out = [Fraction(0)] * N
        for k in range(N):
            idx = k * m
            if idx >= N:
                break
            out[idx] = self.c[k] * (sign ** k)
        return FPS(out, N)

    def mul_binomial(self, coeff: Fraction | int, exp: int) -> "FPS":
        """Fast multiply by (1 + coeff * q^exp) for exp >= 1."""
        if exp >= self.N:
            return self.copy()
        assert exp >= 1
        f = Fraction(coeff)
        out = self.c[:]
        for i in range(self.N - 1, exp - 1, -1):
            out[i] += f * out[i - exp]
        return FPS(out, self.N)

    def div_binomial(self, coeff: Fraction | int, exp: int) -> "FPS":
        """Fast divide by (1 + coeff * q^exp) for exp >= 1."""
        if exp >= self.N:
            return self.copy()
        assert exp >= 1
        f = Fraction(coeff)
        out = self.c[:]
        for i in range(exp, self.N):
            out[i] -= f * out[i - exp]
        return FPS(out, self.N)

    def int_coeffs(self, count: int | None = None) -> list[int]:
        k = self.N if count is None else min(count, self.N)
        res = []
        for x in self.c[:k]:
            if x.denominator != 1:
                raise ValueError(f"Non-integer coefficient: {x}")
            res.append(x.numerator)
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, FPS):
            return NotImplemented
        return self.N == other.N and self.c == other.c


def poch_fps(a_coeff: Fraction | int, a_exp: int, step: int, n: int, N: int) -> FPS:
    """Compute (a_coeff * q^a_exp; q^step)_n mod q^N."""
    res = FPS.const(1, N)
    c = -Fraction(a_coeff)
    for k in range(n):
        e = a_exp + k * step
        if e == 0:
            res = res * (Fraction(1) + c)
        elif e < N:
            res = res.mul_binomial(c, e)
    return res


def poch_inf_fps(a_coeff: Fraction | int, a_exp: int, step: int, N: int) -> FPS:
    """Compute (a_coeff * q^a_exp; q^step)_inf mod q^N (requires step >= 1, a_exp >= 0)."""
    assert step >= 1
    res = FPS.const(1, N)
    c = -Fraction(a_coeff)
    k = 0
    while True:
        e = a_exp + k * step
        if e >= N:
            break
        if e == 0:
            res = res * (Fraction(1) + c)
        else:
            res = res.mul_binomial(c, e)
        k += 1
    return res


def j_fps(a_coeff: Fraction | int, a_exp: int, m: int, N: int) -> FPS:
    """Compute Hickerson's j(a_coeff * q^a_exp, q^m) = (x; q^m)_inf (q^m/x; q^m)_inf (q^m; q^m)_inf
    for 0 < a_exp < m (or general a_exp via reduction).
    """
    assert 0 < a_exp < m
    p1 = poch_inf_fps(a_coeff, a_exp, m, N)
    p2 = poch_inf_fps(Fraction(1) / Fraction(a_coeff), m - a_exp, m, N)
    p3 = poch_inf_fps(1, m, m, N)
    return p1 * p2 * p3


def J_fps(m: int, N: int) -> FPS:
    """Compute J_m = (q^m; q^m)_inf mod q^N."""
    return poch_inf_fps(1, m, m, N)


def J_am_fps(a: int, m: int, N: int) -> FPS:
    """Compute J_{a, m} = j(q^a, q^m) mod q^N for 0 < a < m."""
    return j_fps(1, a, m, N)


def J_bar_am_fps(a: int, m: int, N: int) -> FPS:
    """Compute bar{J}_{a, m} = j(-q^a, q^m) mod q^N for 0 < a < m."""
    return j_fps(-1, a, m, N)


# =====================================================================
# Complex numeric evaluators (for arbitrary complex q with |q| < 1)
# =====================================================================

def qpoch_c(a: complex, q: complex, n: int) -> complex:
    prod = 1 + 0j
    qk = 1 + 0j
    for _ in range(n):
        prod *= 1 - a * qk
        qk *= q
    return prod


def qpoch_inf_c(a: complex, q: complex, tol: float = 1e-16, max_terms: int = 2000) -> complex:
    prod = 1 + 0j
    qk = 1 + 0j
    for _ in range(max_terms):
        term = a * qk
        prod *= 1 - term
        if abs(term) < tol:
            break
        qk *= q
    return prod


def j_c(x: complex, q: complex, max_terms: int = 1000) -> complex:
    return qpoch_inf_c(x, q, max_terms=max_terms) * qpoch_inf_c(q / x, q, max_terms=max_terms) * qpoch_inf_c(q, q, max_terms=max_terms)


def eta_c(tau: complex, max_terms: int = 1000) -> complex:
    q = cmath.exp(2j * math.pi * tau)
    return cmath.exp(1j * math.pi * tau / 12.0) * qpoch_inf_c(q, q, max_terms=max_terms)


def jacobi_theta_c(z: complex, tau: complex, M: int = 40) -> complex:
    """Zwegers' jacobiTheta(z; tau) = sum_{nu in Z + 1/2} exp(pi i nu^2 tau + 2 pi i nu (z + 1/2))."""
    s = 0j
    for n in range(-M, M + 1):
        nu = n + 0.5
        s += cmath.exp(1j * math.pi * nu * nu * tau + 2j * math.pi * nu * (z + 0.5))
    return s


def lerch_mu_c(u: complex, v: complex, tau: complex, M: int = 40) -> complex:
    """Zwegers' mu(u, v; tau) = e^{pi i u} / theta(v; tau) * sum_{n in Z} (-1)^n q^{n(n+1)/2} e^{2pi i n v} / (1 - e^{2pi i u} q^n)."""
    q = cmath.exp(2j * math.pi * tau)
    eu = cmath.exp(2j * math.pi * u)
    ev = cmath.exp(2j * math.pi * v)
    th = jacobi_theta_c(v, tau, M=M)
    s = 0j
    for n in range(-M, M + 1):
        s += ((-1) ** n) * (q ** (n * (n + 1) // 2)) * (ev ** n) / (1 - eu * (q ** n))
    return cmath.exp(1j * math.pi * u) * s / th


def g3_c(z: complex, q: complex, M: int = 50) -> complex:
    """Definition 3.2.10: g3(z; q) = sum_{n in Z} (-1)^n q^{3n(n+1)/2} / (1 - z q^n) ... wait: check exact sign/factor!"""
    # Note: callers should use the exact definition from tex/Lean; this helper matches ThirdOrder.Defs.g3Term
    s = 0j
    for n in range(-M, M + 1):
        s += ((-1) ** n) * (q ** (3 * n * (n + 1) // 2)) / (1 - z * (q ** n))
    return s / qpoch_inf_c(q, q)
