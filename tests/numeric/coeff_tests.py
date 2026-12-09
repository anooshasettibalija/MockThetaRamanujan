"""Part A: Exact first-30 q-coefficient audit of all 20 classical mock theta functions
(third, fifth, and seventh order) defined in MockTheta/**/*.lean and mock_theta_unified-6.tex,
plus Ramanujan's Lost Notebook rank-type functions Phi(q), Psi(q) (Chapter 10) and b(q) (Chapter 7).

For every function, we compute exact rational coefficients through q^29 using:
  (1) Direct defining series from mock_theta_unified-6.tex / MockTheta/**/*.lean (Q[[q]] via Fraction),
  (2) Independent published representation (Watson 1936/1937, Andrews 1986, Hickerson 1988a/1988b,
      Andrews-Garvan 1989, Zwegers 2001/2002),
  (3) Cross-check against the project reference table in mock_theta_unified-6.tex (lines 16454-16477)
      and published literature (Watson, Andrews-Garvan, Hickerson, Zwegers, BFOR App. A).
"""

from __future__ import annotations

from fractions import Fraction
from qseries import FPS, poch_fps, poch_inf_fps, J_fps

N_COEFF = 30  # report q^0 .. q^29
N_WORK = 42   # compute extra terms to guard against shifts


# =====================================================================
# 1. Third-order mock theta functions (7 functions)
#    Lean: MockTheta/ThirdOrder/Defs.lean (thirdOrder) & MockTheta/SeventeenFunctions/Defs.lean (ThirdLocal)
# =====================================================================

def third_f(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / (poch_fps(-1, 1, 1, n, N) ** 2)
        n += 1
    return s


def third_phi(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / poch_fps(-1, 2, 2, n, N)
        n += 1
    return s


def third_psi(N: int) -> FPS:
    s = FPS.zero(N)
    n = 1
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / poch_fps(1, 1, 2, n, N)
        n += 1
    return s


def third_chi_prod(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + (FPS.monomial(n * n, 1, N) * poch_fps(-1, 1, 1, n, N)) / poch_fps(-1, 3, 3, n, N)
        n += 1
    return s


def third_chi_trinom(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        den = FPS.const(1, N)
        for r in range(1, n + 1):
            den = den * (FPS.const(1, N) - FPS.monomial(r, 1, N) + FPS.monomial(2 * r, 1, N))
        s = s + FPS.monomial(n * n, 1, N) / den
        n += 1
    return s


def third_omega(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while 2 * n * (n + 1) < N:
        s = s + FPS.monomial(2 * n * (n + 1), 1, N) / (poch_fps(1, 1, 2, n + 1, N) ** 2)
        n += 1
    return s


def third_nu(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * (n + 1) < N:
        s = s + FPS.monomial(n * (n + 1), 1, N) / poch_fps(-1, 1, 2, n + 1, N)
        n += 1
    return s


def third_rho_prod(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while 2 * n * (n + 1) < N:
        num = poch_fps(1, 1, 2, n + 1, N)
        den = poch_fps(1, 3, 6, n + 1, N)
        s = s + (FPS.monomial(2 * n * (n + 1), 1, N) * num) / den
        n += 1
    return s


def third_rho_trinom(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while 2 * n * (n + 1) < N:
        den = FPS.const(1, N)
        for r in range(n + 1):
            den = den * (FPS.const(1, N) + FPS.monomial(2 * r + 1, 1, N) + FPS.monomial(4 * r + 2, 1, N))
        s = s + FPS.monomial(2 * n * (n + 1), 1, N) / den
        n += 1
    return s


# =====================================================================
# 2. Fifth-order mock theta functions (10 functions)
#    Lean: MockTheta/Kernel/FifthOrder.lean
# =====================================================================

def fifth_f0(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / poch_fps(-1, 1, 1, n, N)
        n += 1
    return s


def fifth_f1(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n + n < N:
        s = s + FPS.monomial(n * n + n, 1, N) / poch_fps(-1, 1, 1, n, N)
        n += 1
    return s


def fifth_F0(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while 2 * n * n < N:
        s = s + FPS.monomial(2 * n * n, 1, N) / poch_fps(1, 1, 2, n, N)
        n += 1
    return s


def fifth_F1(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while 2 * n * n + 2 * n < N:
        s = s + FPS.monomial(2 * n * n + 2 * n, 1, N) / poch_fps(1, 1, 2, n + 1, N)
        n += 1
    return s


def fifth_psi0(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while (n + 1) * (n + 2) // 2 < N:
        s = s + FPS.monomial((n + 1) * (n + 2) // 2, 1, N) * poch_fps(-1, 1, 1, n, N)
        n += 1
    return s


def fifth_psi1(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * (n + 1) // 2 < N:
        s = s + FPS.monomial(n * (n + 1) // 2, 1, N) * poch_fps(-1, 1, 1, n, N)
        n += 1
    return s


def fifth_phi0(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) * poch_fps(-1, 1, 2, n, N)
        n += 1
    return s


def fifth_phi1(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while (n + 1) * (n + 1) < N:
        s = s + FPS.monomial((n + 1) * (n + 1), 1, N) * poch_fps(-1, 1, 2, n, N)
        n += 1
    return s


def fifth_chi0(N: int) -> FPS:
    s = FPS.zero(N)
    for n in range(N):
        s = s + FPS.monomial(n, 1, N) / poch_fps(1, n + 1, 1, n, N)
    return s


def fifth_chi1(N: int) -> FPS:
    s = FPS.zero(N)
    for n in range(N):
        s = s + FPS.monomial(n, 1, N) / poch_fps(1, n + 1, 1, n + 1, N)
    return s


# =====================================================================
# 3. Seventh-order mock theta functions (3 functions)
#    Lean: MockTheta/SeventhOrder/Defs.lean
# =====================================================================

def seventh_F0(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / poch_fps(1, n + 1, 1, n, N)
        n += 1
    return s


def seventh_F1(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while (n + 1) * (n + 1) < N:
        s = s + FPS.monomial((n + 1) * (n + 1), 1, N) / poch_fps(1, n + 1, 1, n + 1, N)
        n += 1
    return s


def seventh_F2(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n + n < N:
        s = s + FPS.monomial(n * n + n, 1, N) / poch_fps(1, n + 1, 1, n + 1, N)
        n += 1
    return s


# =====================================================================
# 4. Auxiliary Lost Notebook / Chapter 10 functions (Phi, Psi, b)
# =====================================================================

def hickerson_Phi(N: int) -> FPS:
    """Def 10.1.1: Phi(q) = -1 + sum_{n>=0} q^{5n^2} / ((q; q^5)_{n+1} (q^4; q^5)_n)."""
    s = FPS.const(-1, N)
    n = 0
    while 5 * n * n < N:
        den = poch_fps(1, 1, 5, n + 1, N) * poch_fps(1, 4, 5, n, N)
        s = s + FPS.monomial(5 * n * n, 1, N) / den
        n += 1
    return s


def hickerson_Psi(N: int) -> FPS:
    """Def 10.1.1: Psi(q) = -1 + sum_{n>=0} q^{5n^2} / ((q^2; q^5)_{n+1} (q^3; q^5)_n)."""
    s = FPS.const(-1, N)
    n = 0
    while 5 * n * n < N:
        den = poch_fps(1, 2, 5, n + 1, N) * poch_fps(1, 3, 5, n, N)
        s = s + FPS.monomial(5 * n * n, 1, N) / den
        n += 1
    return s


def ramanujan_b(N: int) -> FPS:
    """Def 7.4.1: b(q) = (q;q)_inf^3 / (q^2;q^2)_inf^2."""
    return (J_fps(1, N) ** 3) / (J_fps(2, N) ** 2)


# =====================================================================
# Independent published representations for all 20 functions
# =====================================================================

def alt_third_f(N: int) -> FPS:
    """Watson (1936, p. 64): f(q) = (2/(q;q)_inf) sum_{n in Z} (-1)^n q^{n(3n+1)/2}/(1+q^n)."""
    s = FPS.const(Fraction(1, 2), N)
    n = 1
    while n * (3 * n - 1) // 2 < N:
        e_pos = n * (3 * n + 1) // 2
        if e_pos < N:
            s = s + FPS.monomial(e_pos, 2 * ((-1) ** n), N).div_binomial(1, n)
        n += 1
    return (s * 2) / J_fps(1, N)


def alt_third_omega(N: int) -> FPS:
    """Watson (1936, p. 66) / Zwegers (2001, p. 271):
    omega(q) = g_3(q; q^2) = (1/(q^2;q^2)_inf) sum_{n in Z} (-1)^n q^{3n(n+1)}/(1 - q^{2n+1})."""
    s = FPS.zero(N)
    for n in range(-10, 11):
        if n >= 0:
            e = 3 * n * (n + 1)
            if e < N:
                s = s + FPS.monomial(e, (-1) ** n, N).div_binomial(-1, 2 * n + 1)
        else:
            m = -n - 1
            # (-1)^(-m-1) q^{3(-m-1)(-m)} / (1 - q^{-(2m+1)}) = (-1)^m q^{3m(m+1) + 2m + 1} / (1 - q^{2m+1})
            e = 3 * m * (m + 1) + 2 * m + 1
            if e < N:
                s = s + FPS.monomial(e, (-1) ** m, N).div_binomial(-1, 2 * m + 1)
    return s / J_fps(2, N)


def alt_third_phi(N: int) -> FPS:
    """Watson (1936, p. 63): 2 phi(-q) - f(q) = b(q)."""
    return (third_f(N).subst_q_pow(1, -1) + ramanujan_b(N).subst_q_pow(1, -1)) * Fraction(1, 2)


def alt_third_psi(N: int) -> FPS:
    """Watson (1936, p. 63): f(q) + 4 psi(-q) = b(q)."""
    return (ramanujan_b(N).subst_q_pow(1, -1) - third_f(N).subst_q_pow(1, -1)) * Fraction(1, 4)


def alt_third_chi(N: int) -> FPS:
    """Watson (1936, p. 64): 4 chi(q) - f(q) = 3 theta_4(q^3)^2 / (q;q)_inf."""
    th4_q3 = (J_fps(3, N) ** 2) / J_fps(6, N)
    return (third_f(N) + (th4_q3 ** 2 * 3) / J_fps(1, N)) * Fraction(1, 4)


def alt_third_rho(N: int) -> FPS:
    """Watson (1936, p. 66): 2 rho(q) + omega(q) = 3 J_6^4 / (J_3^2 J_2)."""
    rhs = (J_fps(6, N) ** 4 * 3) / ((J_fps(3, N) ** 2) * J_fps(2, N))
    return (rhs - third_omega(N)) * Fraction(1, 2)


def alt_third_nu(N: int) -> FPS:
    """Watson (1936, p. 63): nu(q) + q omega(q^2) = J_4^3 / J_2^2."""
    rhs = (J_fps(4, N) ** 3) / (J_fps(2, N) ** 2)
    return rhs - third_omega(N).subst_q_pow(2, 1).shift(1)


def alt_fifth_f0(N: int) -> FPS:
    """Andrews (1986, (2.1), p. 115) / Zwegers (2002, §4.4): Hecke-type double sum for f0(q)."""
    s = FPS.zero(N)
    n = 0
    while (3 * n * n + n) // 2 < N:
        for j in range(-n, n + 1):
            e1 = (5 * n * n + n) // 2 - j * j
            e2 = e1 + 4 * n + 2
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s = s + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s = s + FPS.monomial(e2, -sgn, N)
        n += 1
    return s / J_fps(1, N)


def alt_fifth_f1(N: int) -> FPS:
    """Andrews (1986, (2.2), p. 115) / Zwegers (2002, §4.4): Hecke-type double sum for f1(q)."""
    s = FPS.zero(N)
    n = 0
    while (3 * n * n + 3 * n) // 2 < N:
        for j in range(-n, n + 1):
            e1 = (5 * n * n + 3 * n) // 2 - j * j
            e2 = e1 + 2 * n + 1
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s = s + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s = s + FPS.monomial(e2, -sgn, N)
        n += 1
    return s / J_fps(1, N)


def alt_fifth_psi0(N: int) -> FPS:
    """Andrews (1986, Thm. 1, (A1)) / Thm. 8.11.1 (hecke_psi0)."""
    pref = poch_inf_fps(-1, 1, 1, N) / J_fps(1, N)
    s1 = FPS.const(1, N)
    n = 1
    while n * n + n < N:
        s1 = s1 + FPS.monomial(n * n + n, 2 * ((-1) ** n), N)
        n += 1
    s2 = FPS.zero(N)
    for m in range(1, N):
        # min exp for m: m(5m-1)/2 - (m-1)(3m-2)/2 = m^2 + 2m - 1
        if m * m + 2 * m - 1 >= N:
            break
        for j in range(-(m - 1), m):
            e1 = m * (5 * m - 1) // 2 - j * (3 * j + 1) // 2
            e2 = e1 + m
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s2 = s2 + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s2 = s2 + FPS.monomial(e2, -sgn, N)
    lhs = pref * (s1 - s2 * 2)
    return (lhs - 1) * Fraction(1, 2)


def alt_fifth_psi1(N: int) -> FPS:
    """Andrews (1986, Thm. 1, (A2)) / Thm. 8.11.1 (hecke_psi1)."""
    pref = poch_inf_fps(-1, 1, 1, N) / J_fps(1, N)
    s = FPS.zero(N)
    for n in range(N):
        # min exp: n(5n+3)/2 - n(3n+1)/2 = n^2 + n
        if n * n + n >= N:
            break
        for j in range(-n, n + 1):
            e1 = n * (5 * n + 3) // 2 - j * (3 * j + 1) // 2
            e2 = e1 + 2 * n + 1
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s = s + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s = s + FPS.monomial(e2, -sgn, N)
    return pref * s


def alt_fifth_phi0(N: int) -> FPS:
    """Andrews (1986, Thm. 1, (A3)) / Thm. 8.11.1 (hecke_phi0)."""
    pref = poch_inf_fps(-1, 1, 2, N) / J_fps(2, N)
    s = FPS.zero(N)
    for n in range(N):
        # min exp: 5n^2 + 2n - 3n^2 - n = 2n^2 + n
        if 2 * n * n + n >= N:
            break
        for j in range(-n, n + 1):
            e1 = 5 * n * n + 2 * n - 3 * j * j - j
            e2 = e1 + 6 * n + 3
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s = s + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s = s + FPS.monomial(e2, -sgn, N)
    return pref * s


def alt_fifth_phi1(N: int) -> FPS:
    """Andrews (1986, Thm. 1, (A4)) / Thm. 8.11.1 (hecke_phi1)."""
    pref = poch_inf_fps(-1, 1, 2, N) / J_fps(2, N)
    s = FPS.zero(N)
    for n in range(N):
        # min exp: 5n^2 + 4n - 3n^2 - n = 2n^2 + 3n
        if 2 * n * n + 3 * n >= N:
            break
        for j in range(-n, n + 1):
            e1 = 5 * n * n + 4 * n - 3 * j * j - j
            e2 = e1 + 2 * n + 1
            sgn = (-1) ** j
            if 0 <= e1 < N:
                s = s + FPS.monomial(e1, sgn, N)
            if 0 <= e2 < N:
                s = s + FPS.monomial(e2, -sgn, N)
    return (pref * s).shift(1)


def alt_fifth_F0(N: int) -> FPS:
    """Watson (1937, p. 279): chi0(q) = 2 F0(q) - phi0(-q) => F0(q) = (chi0(q) + phi0(-q)) / 2."""
    return (fifth_chi0(N) + alt_fifth_phi0(N).subst_q_pow(1, -1)) * Fraction(1, 2)


def alt_fifth_F1(N: int) -> FPS:
    """Watson (1937, p. 279): chi1(q) = 2 F1(q) + q^{-1} phi1(-q)."""
    return (fifth_chi1(N) - alt_fifth_phi1(N).subst_q_pow(1, -1).shift(-1)) * Fraction(1, 2)


def alt_fifth_chi0(N: int) -> FPS:
    """Watson (1937, p. 279) / prop:chi-relations: chi0(q) = 2 F0(q) - phi0(-q)."""
    return fifth_F0(N) * 2 - alt_fifth_phi0(N).subst_q_pow(1, -1)


def alt_fifth_chi1(N: int) -> FPS:
    """Watson (1937, p. 279) / prop:chi-relations: chi1(q) = 2 F1(q) + q^{-1} phi1(-q)."""
    return fifth_F1(N) * 2 + alt_fifth_phi1(N).subst_q_pow(1, -1).shift(-1)


def _seventh_hecke_D(lam: int, N: int) -> FPS:
    """Hickerson (1988b, Thm. 1, p. 661) / Def 5.3.2:
    D_lam(q) = (sum_{r,s>=0} - sum_{r,s<0}) (-1)^{r+s} q^{P(r) + P(s) + 4rs + lam(r+s)}."""
    def P(k: int) -> int:
        return k * (3 * k + 1) // 2

    s = FPS.zero(N)
    # Positive cone r, s >= 0
    for r in range(N):
        if P(r) + lam * r >= N:
            break
        for c in range(N):
            e = P(r) + P(c) + 4 * r * c + lam * (r + c)
            if e >= N:
                break
            if e >= 0:
                s = s + FPS.monomial(e, (-1) ** (r + c), N)
    # Negative cone r, s <= -1
    for a in range(1, N):
        r = -a
        if P(r) + lam * r >= N and a > 5:
            break
        for b in range(1, N):
            c = -b
            e = P(r) + P(c) + 4 * r * c + lam * (r + c)
            if e >= N:
                break
            if e >= 0:
                s = s + FPS.monomial(e, -((-1) ** (a + b)), N)
    return s


def alt_seventh_F0(N: int) -> FPS:
    """Hickerson (1988b, Thm. 1, p. 661) / Thm. 5.3.4: (q)_inf F0(q) = D_0(q)."""
    return _seventh_hecke_D(0, N) / J_fps(1, N)


def alt_seventh_F1(N: int) -> FPS:
    """Hickerson (1988b, Thm. 1, p. 661) / Thm. 5.3.4: (q)_inf F1(q) = q D_2(q)."""
    return _seventh_hecke_D(2, N).shift(1) / J_fps(1, N)


def alt_seventh_F2(N: int) -> FPS:
    """Hickerson (1988b, Thm. 1, p. 661) / Thm. 5.3.4: (q)_inf F2(q) = D_1(q)."""
    return _seventh_hecke_D(1, N) / J_fps(1, N)


# Reference table from mock_theta_unified-6.tex lines 16454-16477 (first 12 coefficients, q^0..q^11)
TEX_TABLE_12: dict[str, list[int]] = {
    "3:f":     [1, 1, -2, 3, -3, 3, -5, 7, -6, 6, -10, 12],
    "3:phi":   [1, 1, 0, -1, 1, 1, -1, -1, 0, 2, 0, -2],
    "3:psi":   [0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 5],
    "3:chi":   [1, 1, 1, 0, 0, 0, 1, 1, 0, 0, -1, 0],
    "3:omega": [1, 2, 3, 4, 6, 8, 10, 14, 18, 22, 29, 36],
    "3:nu":    [1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 6, -8],
    "3:rho":   [1, -1, 0, 1, 0, -1, 1, -1, 0, 1, -1, 0],
    "5:f0":    [1, 1, -1, 1, 0, 0, -1, 1, 0, 1, -2, 1],
    "5:f1":    [1, 0, 1, -1, 1, -1, 2, -2, 1, -1, 2, -2],
    "5:F0":    [1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3],
    "5:F1":    [1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4],
    "5:phi0":  [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0],
    "5:phi1":  [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0],
    "5:psi0":  [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
    "5:psi1":  [1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2],
    "5:chi0":  [1, 1, 1, 2, 1, 3, 2, 3, 3, 5, 3, 6],
    "5:chi1":  [1, 2, 2, 3, 3, 4, 4, 6, 5, 7, 8, 9],
    "7:F0":    [1, 1, 0, 1, 1, 1, 0, 2, 1, 2, 1, 2],
    "7:F1":    [0, 1, 1, 1, 2, 1, 2, 2, 2, 3, 3, 2],
    "7:F2":    [1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 4],
}

# Literature metadata (paper, page, OEIS sequence)
LITERATURE: dict[str, tuple[str, str]] = {
    "3:f":     ("Watson (1936), p. 62 & p. 64; Zwegers (2001), p. 271; BFOR App. A.2, p. 354", "A000025"),
    "3:phi":   ("Watson (1936), p. 62 & p. 63; Zwegers (2001), p. 271; BFOR App. A.2, p. 354", "A053250"),
    "3:psi":   ("Watson (1936), p. 62 & p. 63; Zwegers (2001), p. 271; BFOR App. A.2, p. 354", "A053251"),
    "3:chi":   ("Watson (1936), p. 62 & p. 64; Zwegers (2001), p. 271; BFOR App. A.2, p. 355", "A053252"),
    "3:omega": ("Watson (1936), p. 62 & p. 66; Zwegers (2001), p. 271; BFOR App. A.2, p. 355", "A053253"),
    "3:nu":    ("Watson (1936), p. 62 & p. 63; Zwegers (2001), p. 271; BFOR App. A.2, p. 355", "A053254"),
    "3:rho":   ("Watson (1936), p. 62 & p. 66; Zwegers (2001), p. 271; BFOR App. A.2, p. 356", "A053255"),
    "5:f0":    ("Watson (1937), p. 277; Andrews (1986), p. 115; Hickerson (1988a), p. 640; AG89, p. 243; Zwegers (2002), §4.4", "A053256"),
    "5:f1":    ("Watson (1937), p. 278; Andrews (1986), p. 115; Hickerson (1988a), p. 641; AG89, p. 243; Zwegers (2002), §4.4", "A053257"),
    "5:F0":    ("Watson (1937), p. 277; Hickerson (1988a), p. 640; AG89, p. 243; BFOR App. A.3, p. 357", "A053264"),
    "5:F1":    ("Watson (1937), p. 278; Hickerson (1988a), p. 641; AG89, p. 243; BFOR App. A.3, p. 357", "A053265"),
    "5:phi0":  ("Watson (1937), p. 277; Andrews (1986), Thm. 1 (A3); Hickerson (1988a), p. 640; BFOR App. A.3, p. 357", "A053258"),
    "5:phi1":  ("Watson (1937), p. 278 (and footnote on 1927 misprint); Andrews (1986), Thm. 1 (A4); BFOR App. A.3, p. 358", "A053259"),
    "5:psi0":  ("Watson (1937), p. 277; Andrews (1986), Thm. 1 (A1); Hickerson (1988a), p. 640; BFOR App. A.3, p. 358", "A053260"),
    "5:psi1":  ("Watson (1937), p. 278; Andrews (1986), Thm. 1 (A2); Hickerson (1988a), p. 641; BFOR App. A.3, p. 358", "A053261"),
    "5:chi0":  ("Watson (1937), p. 277 & p. 279; Hickerson (1988a), p. 640; BFOR App. A.3, p. 358", "A053262"),
    "5:chi1":  ("Watson (1937), p. 278 & p. 279; Hickerson (1988a), p. 641; BFOR App. A.3, p. 359", "A053263"),
    "7:F0":    ("Andrews (1986), p. 116; Hickerson (1988b), Thm. 1, p. 661; Zwegers (2002), §4.3; BFOR App. A.5, p. 362", "A053275"),
    "7:F1":    ("Andrews (1986), p. 116; Hickerson (1988b), Thm. 1, p. 661; Zwegers (2002), §4.3; BFOR App. A.5, p. 362", "A053276"),
    "7:F2":    ("Andrews (1986), p. 116; Hickerson (1988b), Thm. 1, p. 661; Zwegers (2002), §4.3; BFOR App. A.5, p. 363", "A053277"),
}


def run_all() -> tuple[int, int]:
    funcs: list[tuple[str, str, FPS, FPS]] = [
        ("3:f",     "f(q)",     third_f(N_WORK),        alt_third_f(N_WORK)),
        ("3:phi",   "φ(q)",     third_phi(N_WORK),      alt_third_phi(N_WORK)),
        ("3:psi",   "ψ(q)",     third_psi(N_WORK),      alt_third_psi(N_WORK)),
        ("3:chi",   "χ(q)",     third_chi_prod(N_WORK), alt_third_chi(N_WORK)),
        ("3:omega", "ω(q)",     third_omega(N_WORK),    alt_third_omega(N_WORK)),
        ("3:nu",    "ν(q)",     third_nu(N_WORK),       alt_third_nu(N_WORK)),
        ("3:rho",   "ρ(q)",     third_rho_prod(N_WORK), alt_third_rho(N_WORK)),
        ("5:f0",    "f₀(q)",    fifth_f0(N_WORK),       alt_fifth_f0(N_WORK)),
        ("5:f1",    "f₁(q)",    fifth_f1(N_WORK),       alt_fifth_f1(N_WORK)),
        ("5:F0",    "F₀(q)",    fifth_F0(N_WORK),       alt_fifth_F0(N_WORK)),
        ("5:F1",    "F₁(q)",    fifth_F1(N_WORK),       alt_fifth_F1(N_WORK)),
        ("5:phi0",  "φ₀(q)",    fifth_phi0(N_WORK),     alt_fifth_phi0(N_WORK)),
        ("5:phi1",  "φ₁(q)",    fifth_phi1(N_WORK),     alt_fifth_phi1(N_WORK)),
        ("5:psi0",  "ψ₀(q)",    fifth_psi0(N_WORK),     alt_fifth_psi0(N_WORK)),
        ("5:psi1",  "ψ₁(q)",    fifth_psi1(N_WORK),     alt_fifth_psi1(N_WORK)),
        ("5:chi0",  "χ₀(q)",    fifth_chi0(N_WORK),     alt_fifth_chi0(N_WORK)),
        ("5:chi1",  "χ₁(q)",    fifth_chi1(N_WORK),     alt_fifth_chi1(N_WORK)),
        ("7:F0",    "ℱ₀(q)",    seventh_F0(N_WORK),     alt_seventh_F0(N_WORK)),
        ("7:F1",    "ℱ₁(q)",    seventh_F1(N_WORK),     alt_seventh_F1(N_WORK)),
        ("7:F2",    "ℱ₂(q)",    seventh_F2(N_WORK),     alt_seventh_F2(N_WORK)),
    ]

    # Verify Chapter 3 product forms == Chapter 7 trinomial forms for chi and rho
    assert third_chi_prod(N_WORK).int_coeffs(N_COEFF) == third_chi_trinom(N_WORK).int_coeffs(N_COEFF)
    assert third_rho_prod(N_WORK).int_coeffs(N_COEFF) == third_rho_trinom(N_WORK).int_coeffs(N_COEFF)

    passed = 0
    total = len(funcs)
    for key, sym, fps, alt in funcs:
        c30 = fps.int_coeffs(N_COEFF)
        a30 = alt.int_coeffs(N_COEFF)
        m12 = (c30[:12] == TEX_TABLE_12[key])
        m30 = (c30 == a30)
        ok = m12 and m30
        if ok:
            passed += 1
        cite, oeis = LITERATURE[key]
        status = "MATCH" if ok else "MISMATCH"
        print(f"{key:8s} ({oeis}) | tex12={m12} | alt30={m30} | {status}")
        print(f"  q^0..q^29: {c30}")
        if not ok:
            print(f"  alt30:     {a30}")

    # Bonus: Phi(q), Psi(q) (Def 10.1.1) and b(q) (Def 7.4.1)
    phi9 = hickerson_Phi(N_WORK).int_coeffs(N_COEFF)
    psi9 = hickerson_Psi(N_WORK).int_coeffs(N_COEFF)
    b6 = ramanujan_b(N_WORK).int_coeffs(N_COEFF)
    print(f"\nAuxiliary functions (q^0..q^29):")
    print(f"  MockThetaConjectures.Hickerson.Phi: {phi9}")
    print(f"  MockThetaConjectures.Hickerson.Psi: {psi9}")
    print(f"  SeventeenFunctions.b:   {b6}")
    print(f"\nSUMMARY: {passed}/{total} mock theta functions MATCH both tex12 table and independent 30-term published formulas.")
    assert passed == total, f"Only {passed}/{total} matched!"
    return passed, total


if __name__ == "__main__":
    run_all()
