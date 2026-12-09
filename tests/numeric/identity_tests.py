"""Part B: Numeric and exact power-series verification of 52 key identities from
mock_theta_unified-6.tex across Parts 1, 2, 4, 5, 6, 7, and 9.

Each identity is evaluated at:
  - 5 seeded pseudo-random complex points q with |q| < 1 (and/or tau in H with Im(tau) > 0),
  - 3 exact rational real values q in {1/3, -1/4, 2/7} (where applicable), and
  - exact formal power series Q[[q]] mod q^30 (via fractions.Fraction) for univariate q-identities.

Zero external dependencies (Python 3 standard library only).
"""

from __future__ import annotations

import cmath
import math
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable

from qseries import (
    FPS,
    J_am_fps,
    J_bar_am_fps,
    J_fps,
    eta_c,
    g3_c,
    j_c,
    jacobi_theta_c,
    lerch_mu_c,
    poch_fps,
    poch_inf_fps,
    qpoch_c,
    qpoch_inf_c,
)
from coeff_tests import (
    alt_fifth_f0,
    alt_fifth_f1,
    alt_fifth_phi0,
    alt_fifth_phi1,
    alt_fifth_psi0,
    alt_fifth_psi1,
    alt_seventh_F0,
    alt_seventh_F1,
    alt_seventh_F2,
    alt_third_f,
    alt_third_omega,
    fifth_F0,
    fifth_F1,
    fifth_chi0,
    fifth_chi1,
    fifth_f0,
    fifth_f1,
    fifth_phi0,
    fifth_phi1,
    fifth_psi0,
    fifth_psi1,
    hickerson_Phi,
    hickerson_Psi,
    ramanujan_b,
    seventh_F0,
    seventh_F1,
    seventh_F2,
    third_chi_prod,
    third_chi_trinom,
    third_f,
    third_nu,
    third_omega,
    third_phi,
    third_psi,
    third_rho_prod,
    third_rho_trinom,
)

# Deterministic seed for reproducible random test points in the open unit disc
RNG = random.Random(20261129)
RANDOM_QS: list[complex] = [
    RNG.uniform(0.18, 0.42) * cmath.exp(1j * RNG.uniform(0.2, 6.0))
    for _ in range(5)
]
RATIONAL_QS: list[complex] = [complex(Fraction(1, 3)), complex(Fraction(-1, 4)), complex(Fraction(2, 7))]
ALL_QS: list[complex] = RANDOM_QS + RATIONAL_QS

RANDOM_TAUS: list[complex] = [
    complex(RNG.uniform(-0.45, 0.45), RNG.uniform(0.45, 1.35))
    for _ in range(5)
] + [complex(0.0, 0.6), complex(0.25, 0.8), complex(-0.2, 1.1)]

TOL = 1e-11
N_FPS = 32


# =====================================================================
# Complex evaluators for mock theta functions and Chapters 10/5/7 objects
# =====================================================================

def third_f_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) / (qpoch_c(-q, q, n) ** 2) for n in range(M))


def third_phi_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) / qpoch_c(-q * q, q * q, n) for n in range(M))


def third_psi_c(q: complex, M: int = 40) -> complex:
    return sum((q ** ((n + 1) ** 2)) / qpoch_c(q, q * q, n + 1) for n in range(M))


def third_chi_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) * qpoch_c(-q, q, n) / qpoch_c(-(q ** 3), q ** 3, n) for n in range(M))


def third_chi_trinom_c(q: complex, M: int = 40) -> complex:
    s = 0j
    for n in range(M):
        p = 1 + 0j
        for r in range(1, n + 1):
            p *= 1 - q ** r + q ** (2 * r)
        s += (q ** (n * n)) / p
    return s


def third_omega_c(q: complex, M: int = 35) -> complex:
    return sum((q ** (2 * n * (n + 1))) / (qpoch_c(q, q * q, n + 1) ** 2) for n in range(M))


def third_nu_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * (n + 1))) / qpoch_c(-q, q * q, n + 1) for n in range(M))


def third_rho_c(q: complex, M: int = 35) -> complex:
    return sum((q ** (2 * n * (n + 1))) * qpoch_c(q, q * q, n + 1) / qpoch_c(q ** 3, q ** 6, n + 1) for n in range(M))


def third_rho_trinom_c(q: complex, M: int = 35) -> complex:
    s = 0j
    for n in range(M):
        p = 1 + 0j
        for r in range(n + 1):
            p *= 1 + q ** (2 * r + 1) + q ** (4 * r + 2)
        s += (q ** (2 * n * (n + 1))) / p
    return s


def fifth_f0_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) / qpoch_c(-q, q, n) for n in range(M))


def fifth_f1_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n + n)) / qpoch_c(-q, q, n) for n in range(M))


def fifth_F0_c(q: complex, M: int = 35) -> complex:
    return sum((q ** (2 * n * n)) / qpoch_c(q, q * q, n) for n in range(M))


def fifth_F1_c(q: complex, M: int = 35) -> complex:
    return sum((q ** (2 * n * n + 2 * n)) / qpoch_c(q, q * q, n + 1) for n in range(M))


def fifth_psi0_c(q: complex, M: int = 50) -> complex:
    return sum((q ** ((n + 1) * (n + 2) // 2)) * qpoch_c(-q, q, n) for n in range(M))


def fifth_psi1_c(q: complex, M: int = 50) -> complex:
    return sum((q ** (n * (n + 1) // 2)) * qpoch_c(-q, q, n) for n in range(M))


def fifth_phi0_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) * qpoch_c(-q, q * q, n) for n in range(M))


def fifth_phi1_c(q: complex, M: int = 40) -> complex:
    return sum((q ** ((n + 1) ** 2)) * qpoch_c(-q, q * q, n) for n in range(M))


def fifth_chi0_c(q: complex, M: int = 80) -> complex:
    return sum((q ** n) / qpoch_c(q ** (n + 1), q, n) for n in range(M))


def fifth_chi1_c(q: complex, M: int = 80) -> complex:
    return sum((q ** n) / qpoch_c(q ** (n + 1), q, n + 1) for n in range(M))


def seventh_F0_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) / qpoch_c(q ** (n + 1), q, n) for n in range(M))


def seventh_F1_c(q: complex, M: int = 40) -> complex:
    return sum((q ** ((n + 1) ** 2)) / qpoch_c(q ** (n + 1), q, n + 1) for n in range(M))


def seventh_F2_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n + n)) / qpoch_c(q ** (n + 1), q, n + 1) for n in range(M))


def rrG_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n)) / qpoch_c(q, q, n) for n in range(M))


def rrH_c(q: complex, M: int = 40) -> complex:
    return sum((q ** (n * n + n)) / qpoch_c(q, q, n) for n in range(M))


def theta4_c(q: complex, M: int = 40) -> complex:
    return sum(((-1) ** n) * (q ** (n * n)) for n in range(-M, M + 1))


def psiTheta_c(q: complex, M: int = 50) -> complex:
    return sum(q ** (n * (n + 1) // 2) for n in range(M))


def Phi_c(q: complex, M: int = 30) -> complex:
    return -1 + sum((q ** (5 * n * n)) / (qpoch_c(q, q ** 5, n + 1) * qpoch_c(q ** 4, q ** 5, n)) for n in range(M))


def Psi_c(q: complex, M: int = 30) -> complex:
    return -1 + sum((q ** (5 * n * n)) / (qpoch_c(q ** 2, q ** 5, n + 1) * qpoch_c(q ** 3, q ** 5, n)) for n in range(M))


def hickerson_g_c(x: complex, q: complex, M: int = 40) -> complex:
    return (-1 + sum((q ** (n * n)) / (qpoch_c(x, q, n + 1) * qpoch_c(q / x, q, n)) for n in range(M))) / x


def b_c(q: complex) -> complex:
    return (qpoch_inf_c(q, q) ** 3) / (qpoch_inf_c(q * q, q * q) ** 2)


def Tpoly_c(q: complex, n: int) -> complex:
    return sum(q ** (m * (n - m)) for m in range(n + 1))


def Tpoly_prime_c(q: complex, n: int) -> complex:
    return sum(q ** (m * (n - m)) for m in range(1, n))


def seventh_D_c(q: complex, lam: int, M: int = 25) -> complex:
    def P(k: int) -> int:
        return k * (3 * k + 1) // 2
    s1 = sum(((-1) ** (r + c)) * (q ** (P(r) + P(c) + 4 * r * c + lam * (r + c))) for r in range(M) for c in range(M))
    s2 = sum(((-1) ** (a + b)) * (q ** (P(-a) + P(-b) + 4 * a * b - lam * (a + b))) for a in range(1, M) for b in range(1, M))
    return s1 - s2


def qpoch_int_c(a: complex, q: complex, n: int) -> complex:
    if n >= 0:
        return qpoch_c(a, q, n)
    k = -n
    return 1.0 / qpoch_c(a * (q ** (-k)), q, k)


def two_psi_two_c(a: complex, b: complex, c: complex, d: complex, q: complex, z: complex, M: int = 80) -> complex:
    # Positive/zero terms n >= 0
    pos = sum(
        (qpoch_c(a, q, n) * qpoch_c(b, q, n))
        / (qpoch_c(c, q, n) * qpoch_c(d, q, n))
        * (z ** n)
        for n in range(M)
    )
    # Negative terms n = -k (k >= 1) via qPochhammer_neg_shift (row 7.9.17):
    # (a)_(-k)(b)_(-k) / ((c)_(-k)(d)_(-k)) z^(-k) = (q/c)_k (q/d)_k / ((q/a)_k (q/b)_k) * (cd/(abz))^k
    w = (c * d) / (a * b * z)
    neg = sum(
        (qpoch_c(q / c, q, k) * qpoch_c(q / d, q, k))
        / (qpoch_c(q / a, q, k) * qpoch_c(q / b, q, k))
        * (w ** k)
        for k in range(1, M)
    )
    return pos + neg


def rrG_fps(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n < N:
        s = s + FPS.monomial(n * n, 1, N) / poch_fps(1, 1, 1, n, N)
        n += 1
    return s


def rrH_fps(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * n + n < N:
        s = s + FPS.monomial(n * n + n, 1, N) / poch_fps(1, 1, 1, n, N)
        n += 1
    return s


def theta4_fps(N: int) -> FPS:
    s = FPS.const(1, N)
    n = 1
    while n * n < N:
        s = s + FPS.monomial(n * n, 2 * ((-1) ** n), N)
        n += 1
    return s


def psiTheta_fps(N: int) -> FPS:
    s = FPS.zero(N)
    n = 0
    while n * (n + 1) // 2 < N:
        s = s + FPS.monomial(n * (n + 1) // 2, 1, N)
        n += 1
    return s


# =====================================================================
# Test harness
# =====================================================================

@dataclass
class CheckResult:
    idx: int
    label: str
    tex_line: int
    name: str
    max_err: float
    fps_ok: bool | None  # None if multivariate / modular (not univariate Q[[q]])
    passed: bool


def rel_err(lhs: complex, rhs: complex) -> float:
    return abs(lhs - rhs) / max(1.0, abs(lhs), abs(rhs))


def eval_q_check(fn: Callable[[complex], tuple[complex, complex]], pts: list[complex] = ALL_QS) -> float:
    return max(rel_err(*fn(q)) for q in pts)


def build_checks() -> list[CheckResult]:
    results: list[CheckResult] = []

    def add(label: str, tex_line: int, name: str, err_fn: Callable[[], float], fps_fn: Callable[[], bool] | None = None):
        err = err_fn()
        fps_ok = None if fps_fn is None else fps_fn()
        ok = (err < TOL) and (fps_ok is not False)
        results.append(CheckResult(len(results) + 1, label, tex_line, name, err, fps_ok, ok))

    # --- Group 1: Chapter 2 (Eta, Theta, Lerch mu) ---
    add("p1:lem:eta-laws", 2539, "Dedekind eta T-law: eta(tau+1) = e^{pi i/12} eta(tau)",
        lambda: max(rel_err(eta_c(t + 1), cmath.exp(1j * math.pi / 12) * eta_c(t)) for t in RANDOM_TAUS))

    add("p1:lem:eta-laws", 2539, "Dedekind eta S-law: eta(-1/tau) = sqrt(-i*tau) eta(tau)",
        lambda: max(rel_err(eta_c(-1 / t), cmath.sqrt(-1j * t) * eta_c(t)) for t in RANDOM_TAUS))

    add("p1:prop:theta", 1994, "Jacobi theta triple product for theta(z; tau)",
        lambda: max(
            rel_err(
                jacobi_theta_c(z, t),
                -1j * cmath.exp(1j * math.pi * t / 4) * cmath.exp(-1j * math.pi * z)
                * qpoch_inf_c(cmath.exp(2j * math.pi * t), cmath.exp(2j * math.pi * t))
                * qpoch_inf_c(cmath.exp(2j * math.pi * z), cmath.exp(2j * math.pi * t))
                * qpoch_inf_c(cmath.exp(2j * math.pi * (t - z)), cmath.exp(2j * math.pi * t)),
            )
            for t, z in zip(RANDOM_TAUS, [0.17 + 0.09j, -0.23 + 0.14j, 0.31 - 0.11j, 0.4 + 0.05j, -0.15 - 0.2j, 0.25, -0.33, 0.125])
        ))

    add("p1:prop:theta", 1994, "Jacobi theta tau-shift: theta(z+tau; tau) = -e^{-pi i tau - 2 pi i z} theta(z; tau)",
        lambda: max(
            rel_err(
                jacobi_theta_c(z + t, t),
                -cmath.exp(-1j * math.pi * t - 2j * math.pi * z) * jacobi_theta_c(z, t),
            )
            for t, z in zip(RANDOM_TAUS, [0.17 + 0.09j, -0.23 + 0.14j, 0.31 - 0.11j, 0.4 + 0.05j, -0.15 - 0.2j, 0.25, -0.33, 0.125])
        ))

    add("p1:prop:mu", 2714, "Zwegers mu symmetry mu(u,v;tau) = mu(v,u;tau) and u+1 sign flip",
        lambda: max(
            max(
                rel_err(lerch_mu_c(u, v, t), lerch_mu_c(v, u, t)),
                rel_err(lerch_mu_c(u + 1, v, t), -lerch_mu_c(u, v, t)),
            )
            for t, u, v in zip(
                RANDOM_TAUS[:5],
                [0.17 + 0.09j, -0.23 + 0.14j, 0.31 - 0.08j, 0.12 + 0.11j, -0.37 - 0.05j],
                [0.41 - 0.07j, 0.19 + 0.13j, -0.27 + 0.15j, 0.33 - 0.09j, 0.22 + 0.08j],
            )
        ))

    # --- Group 2: Chapter 3 (Pentagonal, Watson's Master, Universal g3, 7 g3-forms) ---
    add("p2:lem:pentagonal", 5760, "Euler pentagonal number theorem: sum (-1)^n q^{n(3n+1)/2} = (q;q)_inf",
        lambda: eval_q_check(lambda q: (sum(((-1) ** n) * (q ** (n * (3 * n + 1) // 2)) for n in range(-30, 31)), qpoch_inf_c(q, q))),
        lambda: sum((FPS.monomial(n * (3 * n + 1) // 2, (-1) ** n, N_FPS) for n in range(-10, 11) if 0 <= n * (3 * n + 1) // 2 < N_FPS), FPS.zero(N_FPS)) == J_fps(1, N_FPS))

    add("p2:prop:f-appell", 5725, "Appell-Lerch formula for f(q)",
        lambda: eval_q_check(lambda q: (
            third_f_c(q),
            2.0 / qpoch_inf_c(q, q) * sum(((-1) ** n) * (q ** (n * (3 * n + 1) // 2)) / (1 + q ** n) for n in range(-35, 36)),
        )),
        lambda: third_f(N_FPS) == alt_third_f(N_FPS))

    add("p2:thm:master", 5856, "Watson's master relation (general complex z not in q^Z)",
        lambda: max(
            rel_err(
                qpoch_inf_c(q, q) * sum((q ** (n * n)) / (qpoch_c(q * z, q, n) * qpoch_c(q / z, q, n)) for n in range(40)),
                0.5 * (1 - z) * (1 - 1 / z) * sum(
                    ((-1) ** n) * (q ** (n * (3 * n + 1) // 2)) * (1 + q ** n) / ((1 - z * (q ** n)) * (1 - (q ** n) / z))
                    for n in range(-35, 36)
                ),
            )
            for q, z in zip(ALL_QS, [0.6 + 0.3j, -0.4 + 0.9j, -1.0, 0.25 - 0.7j, -0.8 - 0.2j, 0.7, -0.5, 1j])
        ))

    add("p2:thm:g3mu", 6607, "g3(zeta; Q) in terms of Zwegers mu and theta quotient",
        lambda: max(
            (lambda Q, z, R, w, al, sig: rel_err(
                qpoch_inf_c(Q, Q) * g3_c(z, Q),
                (qpoch_inf_c(R, R) ** 2) / (qpoch_inf_c(w, R) * qpoch_inf_c(R / w, R))
                + cmath.exp(-3j * math.pi * al) * jacobi_theta_c(sig, 3 * sig)
                * (z * lerch_mu_c(3 * al, sig, 3 * sig) + (z * z) * cmath.exp(-1j * math.pi * sig) * lerch_mu_c(3 * sig - 3 * al, sig, 3 * sig)),
            ))(cmath.exp(2j * math.pi * sig), cmath.exp(2j * math.pi * al), cmath.exp(6j * math.pi * sig), cmath.exp(6j * math.pi * al), al, sig)
            for al, sig in [(0.17 + 0.09j, 0.05 + 0.37j), (-0.23 + 0.14j, 0.11 + 0.29j), (0.4 - 0.06j, 0.44j), (0.13 + 0.04j, -0.1 + 0.5j)]
        ))

    zeta3 = cmath.exp(2j * math.pi / 3)
    add("p2:thm:murep", 8615, "g3-form of f(q): f(q) = 2 - 2 g3(-1; q)",
        lambda: eval_q_check(lambda q: (third_f_c(q), 2 - 2 * g3_c(-1, q))))

    add("p2:thm:murep", 8615, "g3-form of phi(q): phi(q) = (1 - i)(1 + i g3(i; q))",
        lambda: eval_q_check(lambda q: (third_phi_c(q), (1 - 1j) * (1 + 1j * g3_c(1j, q)))))

    add("p2:thm:murep", 8615, "g3-form of psi(q): psi(q) = q g3(q; q^4)",
        lambda: eval_q_check(lambda q: (third_psi_c(q), q * g3_c(q, q ** 4))))

    add("p2:thm:murep", 8615, "g3-form of chi(q): chi(q) = (1 + zeta3)(1 - zeta3 g3(-zeta3; q))",
        lambda: eval_q_check(lambda q: (third_chi_c(q), (1 + zeta3) * (1 - zeta3 * g3_c(-zeta3, q)))))

    add("p2:thm:murep", 8615, "g3-form of omega(q): omega(q) = g3(q; q^2)",
        lambda: eval_q_check(lambda q: (third_omega_c(q), g3_c(q, q * q))),
        lambda: third_omega(N_FPS) == alt_third_omega(N_FPS))

    add("p2:thm:murep", 8615, "g3-form of nu(q): nu(q) = g3(i sqrt(q); q)",
        lambda: eval_q_check(lambda q: (third_nu_c(q), g3_c(1j * cmath.sqrt(q), q))))

    add("p2:thm:murep", 8615, "g3-form of rho(q): rho(q) = g3(zeta3 q; q^2)",
        lambda: eval_q_check(lambda q: (third_rho_c(q), g3_c(zeta3 * q, q * q))))

    # --- Group 3: Chapter 5 (Seventh-order Eulerian, single-sum, Andrews-Hickerson Hecke) ---
    add("p4:lem:euler", 10675, "Seventh-order Eulerian rewriting for F0, F1, F2",
        lambda: eval_q_check(lambda q: (
            seventh_F0_c(q) + seventh_F1_c(q) + seventh_F2_c(q),
            sum((q ** (n * n)) * qpoch_c(q, q, n) / qpoch_c(q, q, 2 * n) for n in range(35))
            + sum((q ** ((n + 1) ** 2)) * qpoch_c(q, q, n) / qpoch_c(q, q, 2 * n + 1) for n in range(35))
            + sum((q ** (n * n + n)) * qpoch_c(q, q, n) / qpoch_c(q, q, 2 * n + 1) for n in range(35)),
        )))

    add("p4:thm:single", 11062, "Single-sum closed form for (q)_inf F0(q)",
        lambda: eval_q_check(lambda q: (
            qpoch_inf_c(q, q) * seventh_F0_c(q),
            sum(((-1) ** n) * ((q ** (n * n + (n + 1) * n // 2)) * Tpoly_c(q, n) - (q ** (n * n + n * (n - 1) // 2)) * Tpoly_prime_c(q, n)) for n in range(30)),
        )))

    add("p4:thm:single", 11062, "Single-sum closed form for (q)_inf F1(q)",
        lambda: eval_q_check(lambda q: (
            qpoch_inf_c(q, q) * seventh_F1_c(q),
            sum(((-1) ** n) * (q ** (n * n + 2 * n + 1 + (n + 1) * n // 2)) * (1 - q ** (2 * n + 2)) * Tpoly_c(q, n) for n in range(30)),
        )))

    add("p4:thm:single", 11062, "Single-sum closed form for (q)_inf F2(q)",
        lambda: eval_q_check(lambda q: (
            qpoch_inf_c(q, q) * seventh_F2_c(q),
            sum(((-1) ** n) * (q ** (n * n + n + (n + 1) * n // 2)) * (Tpoly_c(q, n) + (0 if n == 0 else (q ** n) * Tpoly_c(q, n - 1))) for n in range(30)),
        )))

    add("p4:thm:hecke", 11171, "Andrews-Hickerson Hecke double sum for F0: (q)_inf F0 = D_0",
        lambda: eval_q_check(lambda q: (qpoch_inf_c(q, q) * seventh_F0_c(q), seventh_D_c(q, 0))),
        lambda: seventh_F0(N_FPS) == alt_seventh_F0(N_FPS))

    add("p4:thm:hecke", 11171, "Andrews-Hickerson Hecke double sum for F1: (q)_inf F1 = q D_2",
        lambda: eval_q_check(lambda q: (qpoch_inf_c(q, q) * seventh_F1_c(q), q * seventh_D_c(q, 2))),
        lambda: seventh_F1(N_FPS) == alt_seventh_F1(N_FPS))

    add("p4:thm:hecke", 11171, "Andrews-Hickerson Hecke double sum for F2: (q)_inf F2 = D_1",
        lambda: eval_q_check(lambda q: (qpoch_inf_c(q, q) * seventh_F2_c(q), seventh_D_c(q, 1))),
        lambda: seventh_F2(N_FPS) == alt_seventh_F2(N_FPS))

    # --- Group 4: Chapters 6 and 8 (JTP, Euler, q-Gauss, RR, Fifth-order Hecke & chi-rel) ---
    add("p7:thm:jtp", 21688, "Jacobi triple product sum_{n in Z} z^n q^{n(n-1)/2} = (q)_inf (-z)_inf (-q/z)_inf",
        lambda: max(
            rel_err(
                sum((z ** n) * (q ** (n * (n - 1) // 2)) for n in range(-40, 41)),
                qpoch_inf_c(q, q) * qpoch_inf_c(-z, q) * qpoch_inf_c(-q / z, q),
            )
            for q, z in zip(ALL_QS, [0.5 + 0.2j, -0.3 + 0.6j, 1.2 - 0.4j, -0.7 - 0.5j, 0.8 + 0.1j, 0.5, -0.75, 1.5])
        ))

    add("p7:cor:euler", 20808, "Euler's two q-series identities (euler_one & euler_two)",
        lambda: max(
            max(
                rel_err(sum((z ** n) / qpoch_c(q, q, n) for n in range(70)), 1.0 / qpoch_inf_c(z, q)),
                rel_err(sum((q ** (n * (n - 1) // 2)) * (z ** n) / qpoch_c(q, q, n) for n in range(50)), qpoch_inf_c(-z, q)),
            )
            for q, z in zip(ALL_QS, [0.3 + 0.15j, -0.25 + 0.2j, 0.1 - 0.35j, -0.3 - 0.1j, 0.2 + 0.25j, 0.25, -0.2, 0.3])
        ))

    add("p7:thm:qgauss", 20950, "q-Gauss summation 2phi1(a,b; c; q, c/(ab))",
        lambda: max(
            rel_err(
                sum(qpoch_c(a, q, n) * qpoch_c(b, q, n) / (qpoch_c(q, q, n) * qpoch_c(c, q, n)) * ((c / (a * b)) ** n) for n in range(70)),
                (qpoch_inf_c(c / a, q) * qpoch_inf_c(c / b, q)) / (qpoch_inf_c(c, q) * qpoch_inf_c(c / (a * b), q)),
            )
            for q, a, b, c in [
                (RANDOM_QS[0], 0.7 + 0.2j, -0.6 + 0.3j, 0.15 + 0.08j),
                (RANDOM_QS[1], -0.5 + 0.4j, 0.8 - 0.1j, 0.12 - 0.09j),
                (RATIONAL_QS[0], 0.5, 0.6, 0.1),
                (RATIONAL_QS[1], -0.5, 0.75, 0.125),
            ]
        ))

    add("p7:thm:rr", 21588, "Rogers-Ramanujan identities G(q) and H(q)",
        lambda: max(
            max(
                rel_err(rrG_c(q), 1.0 / (qpoch_inf_c(q, q ** 5) * qpoch_inf_c(q ** 4, q ** 5))),
                rel_err(rrH_c(q), 1.0 / (qpoch_inf_c(q ** 2, q ** 5) * qpoch_inf_c(q ** 3, q ** 5))),
            )
            for q in ALL_QS
        ),
        lambda: (rrG_fps(N_FPS) == (poch_inf_fps(1, 1, 5, N_FPS) * poch_inf_fps(1, 4, 5, N_FPS)).inv())
        and (rrH_fps(N_FPS) == (poch_inf_fps(1, 2, 5, N_FPS) * poch_inf_fps(1, 3, 5, N_FPS)).inv()))

    add("p5:thm:hecke-f0", 13373, "Hecke-type double sum for fifth-order f0(q)",
        lambda: eval_q_check(lambda q: (
            qpoch_inf_c(q, q) * fifth_f0_c(q),
            sum(((-1) ** j) * (q ** ((5 * n * n + n) // 2 - j * j)) * (1 - q ** (4 * n + 2)) for n in range(25) for j in range(-n, n + 1)),
        )),
        lambda: fifth_f0(N_FPS) == alt_fifth_f0(N_FPS))

    add("p5:thm:hecke-f1", 13448, "Hecke-type double sum for fifth-order f1(q)",
        lambda: eval_q_check(lambda q: (
            qpoch_inf_c(q, q) * fifth_f1_c(q),
            sum(((-1) ** j) * (q ** ((5 * n * n + 3 * n) // 2 - j * j)) * (1 - q ** (2 * n + 1)) for n in range(25) for j in range(-n, n + 1)),
        )),
        lambda: fifth_f1(N_FPS) == alt_fifth_f1(N_FPS))

    add("p5:thm:hecke-psiphi", 13613, "Andrews Hecke double sum (A1) for psi0(q)",
        lambda: eval_q_check(lambda q: (
            1 + 2 * fifth_psi0_c(q),
            (qpoch_inf_c(-q, q) / qpoch_inf_c(q, q)) * (
                1 + 2 * sum(((-1) ** m) * (q ** (m * m + m)) for m in range(1, 25))
                - 2 * sum(((-1) ** j) * (q ** (m * (5 * m - 1) // 2 - j * (3 * j + 1) // 2)) * (1 - q ** m) for m in range(1, 22) for j in range(-(m - 1), m))
            ),
        )),
        lambda: fifth_psi0(N_FPS) == alt_fifth_psi0(N_FPS))

    add("p5:thm:hecke-psiphi", 13613, "Andrews Hecke double sum (A2) for psi1(q)",
        lambda: eval_q_check(lambda q: (
            fifth_psi1_c(q),
            (qpoch_inf_c(-q, q) / qpoch_inf_c(q, q)) * sum(
                ((-1) ** j) * (q ** (n * (5 * n + 3) // 2 - j * (3 * j + 1) // 2)) * (1 - q ** (2 * n + 1))
                for n in range(22) for j in range(-n, n + 1)
            ),
        )),
        lambda: fifth_psi1(N_FPS) == alt_fifth_psi1(N_FPS))

    add("p5:thm:hecke-psiphi", 13613, "Andrews Hecke double sum (A3) for phi0(q)",
        lambda: eval_q_check(lambda q: (
            fifth_phi0_c(q),
            (qpoch_inf_c(-q, q * q) / qpoch_inf_c(q * q, q * q)) * sum(
                ((-1) ** j) * (q ** (5 * n * n + 2 * n - 3 * j * j - j)) * (1 - q ** (6 * n + 3))
                for n in range(18) for j in range(-n, n + 1)
            ),
        )),
        lambda: fifth_phi0(N_FPS) == alt_fifth_phi0(N_FPS))

    add("p5:thm:hecke-psiphi", 13613, "Andrews Hecke double sum (A4) for phi1(q)",
        lambda: eval_q_check(lambda q: (
            fifth_phi1_c(q),
            q * (qpoch_inf_c(-q, q * q) / qpoch_inf_c(q * q, q * q)) * sum(
                ((-1) ** j) * (q ** (5 * n * n + 4 * n - 3 * j * j - j)) * (1 - q ** (2 * n + 1))
                for n in range(18) for j in range(-n, n + 1)
            ),
        )),
        lambda: fifth_phi1(N_FPS) == alt_fifth_phi1(N_FPS))

    add("p5:prop:chi-relations", 15673, "Fifth-order chi relations: chi0 = 2F0 - phi0(-q), chi1 = 2F1 + q^{-1} phi1(-q)",
        lambda: max(
            max(
                rel_err(fifth_chi0_c(q), 2 * fifth_F0_c(q) - fifth_phi0_c(-q)),
                rel_err(fifth_chi1_c(q), 2 * fifth_F1_c(q) + fifth_phi1_c(-q) / q),
            )
            for q in ALL_QS
        ),
        lambda: (fifth_chi0(N_FPS) == fifth_F0(N_FPS) * 2 - fifth_phi0(N_FPS).subst_q_pow(1, -1))
        and (fifth_chi1(N_FPS - 1) == FPS((fifth_F1(N_FPS) * 2 + fifth_phi1(N_FPS).subst_q_pow(1, -1).shift(-1)).c, N_FPS - 1)))

    # --- Group 5: Chapter 7 (Third-order relations 7.3.x, 7.4.x, 7.5.x & Choi-Bailey 7.9.x) ---
    add("p6:lem:prodforms", 16321, "7.3.5: trinomial = product forms of chi(q) and rho(q)",
        lambda: max(
            max(rel_err(third_chi_c(q), third_chi_trinom_c(q)), rel_err(third_rho_c(q), third_rho_trinom_c(q)))
            for q in ALL_QS
        ),
        lambda: third_chi_prod(N_FPS) == third_chi_trinom(N_FPS) and third_rho_prod(N_FPS) == third_rho_trinom(N_FPS))

    add("p6:lem:bforms", 16506, "7.4.2: b(q) = (q)_inf^3/(q^2)_inf^2 = (q;q^2)_inf theta4(q)",
        lambda: eval_q_check(lambda q: (b_c(q), qpoch_inf_c(q, q * q) * theta4_c(q))),
        lambda: ramanujan_b(N_FPS) == poch_inf_fps(1, 1, 2, N_FPS) * theta4_fps(N_FPS))

    add("p6:lem:starid", 16529, "7.4.3: master relation in g3-form",
        lambda: max(
            rel_err(
                sum((q ** (n * n)) / (qpoch_c(x, q, n + 1) * qpoch_c(q / x, q, n)) for n in range(40)),
                1.0 + x * g3_c(x, q),
            )
            for q, x in zip(ALL_QS, [0.6 + 0.3j, -0.4 + 0.9j, -1.0, 0.25 - 0.7j, -0.8 - 0.2j, 0.7, -0.5, 1j])
        ))

    add("p6:thm:watsonrel", 16575, "7.4.4(1): 4 chi(q) - f(q) = 3 theta4(q^3)^2 / (q;q)_inf",
        lambda: eval_q_check(lambda q: (4 * third_chi_c(q) - third_f_c(q), 3 * (theta4_c(q ** 3) ** 2) / qpoch_inf_c(q, q))),
        lambda: third_chi_prod(N_FPS) * 4 - third_f(N_FPS) == ((theta4_fps(N_FPS).subst_q_pow(3, 1) ** 2) * 3) / J_fps(1, N_FPS))

    add("p6:thm:watsonrel", 16575, "7.4.4(2): 2 rho(q) + omega(q) = 3 J_6^4 / (J_3^2 J_2)",
        lambda: eval_q_check(lambda q: (
            2 * third_rho_c(q) + third_omega_c(q),
            3 * (qpoch_inf_c(q ** 6, q ** 6) ** 4) / ((qpoch_inf_c(q ** 3, q ** 3) ** 2) * qpoch_inf_c(q * q, q * q)),
        )),
        lambda: third_rho_prod(N_FPS) * 2 + third_omega(N_FPS) == (J_fps(6, N_FPS) ** 4 * 3) / ((J_fps(3, N_FPS) ** 2) * J_fps(2, N_FPS)))

    add("p6:prop:psiA", 16878, "7.5.7: Watson's relation f(q) + 4 psi(-q) = b(q)",
        lambda: eval_q_check(lambda q: (third_f_c(q) + 4 * third_psi_c(-q), b_c(q))),
        lambda: third_f(N_FPS) + third_psi(N_FPS).subst_q_pow(1, -1) * 4 == ramanujan_b(N_FPS))

    add("p6:prop:phiB", 16984, "7.5.8 & 7.5.9: 2 phi(-q) - f(q) = b(q) and phi(-q) + 2 psi(-q) = b(q)",
        lambda: max(
            max(
                rel_err(2 * third_phi_c(-q) - third_f_c(q), b_c(q)),
                rel_err(third_phi_c(-q) + 2 * third_psi_c(-q), b_c(q)),
            )
            for q in ALL_QS
        ),
        lambda: (third_phi(N_FPS).subst_q_pow(1, -1) * 2 - third_f(N_FPS) == ramanujan_b(N_FPS))
        and (third_phi(N_FPS).subst_q_pow(1, -1) + third_psi(N_FPS).subst_q_pow(1, -1) * 2 == ramanujan_b(N_FPS)))

    add("p6:prop:nuW", 17096, "7.5.10: Watson's relation nu(q) + q omega(q^2) = J_4^3 / J_2^2",
        lambda: eval_q_check(lambda q: (
            third_nu_c(q) + q * third_omega_c(q * q),
            (qpoch_inf_c(q ** 4, q ** 4) ** 3) / (qpoch_inf_c(q * q, q * q) ** 2),
        )),
        lambda: third_nu(N_FPS) + third_omega(N_FPS).subst_q_pow(2, 1).shift(1) == (J_fps(4, N_FPS) ** 3) / (J_fps(2, N_FPS) ** 2))

    add("p6:prop:choiab1", 18762, "7.9.15/21: Choi's rank/U/Appell-Lerch identity",
        lambda: max(
            rel_err(
                qpoch_inf_c(q, q) * (
                    sum((q ** (n * n)) / (qpoch_c(w * q, q, n) * qpoch_c(q / w, q, n)) for n in range(40))
                    + sum((q ** (n + 1)) * qpoch_c(1 / w, q, n + 1) * qpoch_c(w, q, n + 1) for n in range(60))
                ),
                (1 - w) * sum(((-1) ** n) * (q ** (n * (n + 1) // 2)) * (w ** (-n)) / (1 - w * (q ** n)) for n in range(-40, 41)),
            )
            for q, w in zip(ALL_QS, [cmath.exp(2j * math.pi / 3), -1.0, 1j, cmath.exp(2j * math.pi / 5), 0.7 + 0.2j, -0.5, 0.8, cmath.exp(1j)])
        ))

    add("p6:thm:bailey2psi2", 18903, "7.9.19: Bailey's 2psi2 transformation",
        lambda: max(
            rel_err(
                two_psi_two_c(a, b, c, d, q, z),
                (qpoch_inf_c(d * q / (a * b * z), q) * qpoch_inf_c(c / b, q) * qpoch_inf_c(a * z, q) * qpoch_inf_c(d / a, q))
                / (qpoch_inf_c(q / b, q) * qpoch_inf_c(c * d / (a * b * z), q) * qpoch_inf_c(d, q) * qpoch_inf_c(z, q))
                * two_psi_two_c(a * b * z / d, a, a * z, c, q, d / a),
            )
            for q, a, b, c, d, z in [
                (0.2 + 0.1j, 1.3 + 0.2j, -1.5 + 0.3j, 0.4 + 0.1j, 0.3 - 0.15j, 0.55 + 0.1j),
                (-0.18 + 0.14j, 1.6 - 0.2j, 1.4 + 0.4j, -0.35 + 0.2j, 0.25 + 0.2j, 0.6 - 0.1j),
                (0.25, 1.5, 1.8, 0.4, 0.35, 0.5),
            ]
        ))

    # --- Group 6: Chapter 10 (Hickerson MTC, g-Lambert, cubic, P1-P4, M1-M10) ---
    add("p9:thm:MTC", 25390, "Hickerson 1st Mock Theta Conjecture (eq. MTC1) for f0(q)",
        lambda: eval_q_check(lambda q: (
            fifth_f0_c(q) + 2 * Phi_c(q * q),
            (qpoch_inf_c(q ** 5, q ** 10) ** 2) * qpoch_inf_c(q ** 10, q ** 10) / (qpoch_inf_c(q, q ** 5) * qpoch_inf_c(q ** 4, q ** 5)),
        )),
        lambda: fifth_f0(N_FPS) + hickerson_Phi(N_FPS).subst_q_pow(2, 1) * 2 == ((poch_inf_fps(1, 5, 10, N_FPS) ** 2) * J_fps(10, N_FPS)) / (poch_inf_fps(1, 1, 5, N_FPS) * poch_inf_fps(1, 4, 5, N_FPS)))

    add("p9:thm:MTC", 25390, "Hickerson 2nd Mock Theta Conjecture (eq. MTC2) for f1(q)",
        lambda: eval_q_check(lambda q: (
            fifth_f1_c(q) + 2 * Psi_c(q * q) / q,
            (qpoch_inf_c(q ** 5, q ** 10) ** 2) * qpoch_inf_c(q ** 10, q ** 10) / (qpoch_inf_c(q ** 2, q ** 5) * qpoch_inf_c(q ** 3, q ** 5)),
        )),
        lambda: FPS((fifth_f1(N_FPS) + hickerson_Psi(N_FPS).subst_q_pow(2, 1).shift(-1) * 2).c, N_FPS - 1)
        == FPS((((poch_inf_fps(1, 5, 10, N_FPS) ** 2) * J_fps(10, N_FPS)) / (poch_inf_fps(1, 2, 5, N_FPS) * poch_inf_fps(1, 3, 5, N_FPS))).c, N_FPS - 1))

    add("p9:thm:g-lambert", 26210, "Hickerson Thm. 2.0: J_1 g(x, q) = sum (-1)^n q^{3n(n+1)/2} / (1 - x q^n)",
        lambda: max(
            rel_err(
                qpoch_inf_c(q, q) * hickerson_g_c(x, q),
                sum(((-1) ** n) * (q ** (3 * n * (n + 1) // 2)) / (1 - x * (q ** n)) for n in range(-35, 36)),
            )
            for q, x in zip(ALL_QS, [0.6 + 0.3j, -0.4 + 0.9j, -1.0, 0.25 - 0.7j, -0.8 - 0.2j, 0.7, -0.5, 1j])
        ))

    add("p9:thm:cubic", 25848, "Hickerson Thm. 1.0: j(q x^3, q^3) + x j(q^2 x^3, q^3) = J_1 j(x^2, q) / j(x, q)",
        lambda: max(
            rel_err(
                j_c(q * (x ** 3), q ** 3) + x * j_c((q * q) * (x ** 3), q ** 3),
                qpoch_inf_c(q, q) * j_c(x * x, q) / j_c(x, q),
            )
            for q, x in zip(ALL_QS, [0.6 + 0.3j, -0.4 + 0.7j, 0.8 - 0.2j, -0.5 - 0.4j, 0.3 + 0.6j, 0.5, -0.6, 0.75])
        ))

    add("p9:lem:four-prod", 25582, "Hickerson four product identities (P1)-(P4)",
        lambda: max(
            (lambda W: max(
                rel_err(j_c(q ** 2, q ** 5) * j_c(q ** 4, q ** 10), W * j_c(q ** 3, q ** 10)),
                rel_err(j_c(q, q ** 5) * j_c(q ** 2, q ** 10), W * j_c(q, q ** 10)),
                rel_err(j_c(q, q ** 5) * j_c(q ** 2, q ** 5), qpoch_inf_c(q, q) * qpoch_inf_c(q ** 5, q ** 5)),
                rel_err(j_c(q ** 10, q ** 30), qpoch_inf_c(q ** 10, q ** 10)),
                rel_err(j_c(q ** 5, q ** 10) * W * j_c(q ** 2, q ** 20) * j_c(q ** 14, q ** 20) * j_c(-(q ** 5), q ** 10),
                        qpoch_inf_c(q, q) * (qpoch_inf_c(q ** 10, q ** 10) ** 2) * j_c(-q, q ** 10) * j_c(-(q ** 3), q ** 10)),
                rel_err(W * j_c(q, q ** 10) * j_c(q ** 3, q ** 10) * j_c(q ** 5, q ** 10) * (qpoch_inf_c(q ** 20, q ** 20) ** 2),
                        qpoch_inf_c(q, q) * (qpoch_inf_c(q ** 10, q ** 10) ** 3) * (j_c(q ** 5, q ** 20) ** 2)),
            ))(qpoch_inf_c(q ** 2, q ** 2) * qpoch_inf_c(q ** 5, q ** 10))
            for q in ALL_QS
        ),
        lambda: (lambda W:
            J_am_fps(2, 5, N_FPS) * J_am_fps(4, 10, N_FPS) == W * J_am_fps(3, 10, N_FPS)
            and J_am_fps(1, 5, N_FPS) * J_am_fps(2, 10, N_FPS) == W * J_am_fps(1, 10, N_FPS)
            and J_am_fps(1, 5, N_FPS) * J_am_fps(2, 5, N_FPS) == J_fps(1, N_FPS) * J_fps(5, N_FPS)
            and J_am_fps(10, 30, N_FPS) == J_fps(10, N_FPS)
            and J_am_fps(5, 10, N_FPS) * W * J_am_fps(2, 20, N_FPS) * J_am_fps(14, 20, N_FPS) * J_bar_am_fps(5, 10, N_FPS)
                == J_fps(1, N_FPS) * (J_fps(10, N_FPS) ** 2) * J_bar_am_fps(1, 10, N_FPS) * J_bar_am_fps(3, 10, N_FPS)
            and W * J_am_fps(1, 10, N_FPS) * J_am_fps(3, 10, N_FPS) * J_am_fps(5, 10, N_FPS) * (J_fps(20, N_FPS) ** 2)
                == J_fps(1, N_FPS) * (J_fps(10, N_FPS) ** 3) * (J_am_fps(5, 20, N_FPS) ** 2)
        )(J_fps(2, N_FPS) * poch_inf_fps(1, 5, 10, N_FPS)))

    # Ten fifth-order identities M1..M10 (Thm. 10.8.2, tex 26744)
    def rrA_c(q: complex) -> complex:
        return qpoch_inf_c(q ** 5, q ** 5) * (rrG_c(q) ** 2) / rrH_c(q)

    def rrD_c(q: complex) -> complex:
        return qpoch_inf_c(q ** 5, q ** 5) * (rrH_c(q) ** 2) / rrG_c(q)

    def rrA_fps(N: int) -> FPS:
        return J_fps(5, N) * (rrG_fps(N) ** 2) / rrH_fps(N)

    def rrD_fps(N: int) -> FPS:
        return J_fps(5, N) * (rrH_fps(N) ** 2) / rrG_fps(N)

    def bilat_fps(a: int, b: int, N: int) -> FPS:
        """sum_{n in Z} (-1)^n q^{a n^2 + b n}."""
        s = FPS.zero(N)
        for n in range(-15, 16):
            e = a * n * n + b * n
            if 0 <= e < N:
                s = s + FPS.monomial(e, (-1) ** n, N)
        return s

    add("p9:thm:ten", 26744, "Fifth-order identity M1(q) = 0 (chi0 - 2 - 3 Phi + A = 0)",
        lambda: eval_q_check(lambda q: (fifth_chi0_c(q) - 2 - 3 * Phi_c(q) + rrA_c(q), 0j)),
        lambda: fifth_chi0(N_FPS) - 2 - hickerson_Phi(N_FPS) * 3 + rrA_fps(N_FPS) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M2(q) = 0 (F0 - 1 - Phi + q psi(q^5) H(q^2) = 0)",
        lambda: eval_q_check(lambda q: (fifth_F0_c(q) - 1 - Phi_c(q) + q * psiTheta_c(q ** 5) * rrH_c(q * q), 0j)),
        lambda: fifth_F0(N_FPS) - 1 - hickerson_Phi(N_FPS) + (psiTheta_fps(N_FPS).subst_q_pow(5, 1) * rrH_fps(N_FPS).subst_q_pow(2, 1)).shift(1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M3(q) = 0 (phi0(-q) + Phi - J5 G(q^2) H(q)/H(q^2) = 0)",
        lambda: eval_q_check(lambda q: (fifth_phi0_c(-q) + Phi_c(q) - qpoch_inf_c(q ** 5, q ** 5) * rrG_c(q * q) * rrH_c(q) / rrH_c(q * q), 0j)),
        lambda: fifth_phi0(N_FPS).subst_q_pow(1, -1) + hickerson_Phi(N_FPS) - J_fps(5, N_FPS) * rrG_fps(N_FPS).subst_q_pow(2, 1) * rrH_fps(N_FPS) / rrH_fps(N_FPS).subst_q_pow(2, 1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M4(q) = 0 (psi0 - Phi(q^2) - q H(q) sum (-1)^n q^{5n^2+4n} = 0)",
        lambda: eval_q_check(lambda q: (fifth_psi0_c(q) - Phi_c(q * q) - q * rrH_c(q) * sum(((-1) ** n) * (q ** (5 * n * n + 4 * n)) for n in range(-20, 21)), 0j)),
        lambda: fifth_psi0(N_FPS) - hickerson_Phi(N_FPS).subst_q_pow(2, 1) - (rrH_fps(N_FPS) * bilat_fps(5, 4, N_FPS)).shift(1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M5(q) = 0 (f0 + 2 Phi(q^2) - theta4(q^5) G(q) = 0)",
        lambda: eval_q_check(lambda q: (fifth_f0_c(q) + 2 * Phi_c(q * q) - theta4_c(q ** 5) * rrG_c(q), 0j)),
        lambda: fifth_f0(N_FPS) + hickerson_Phi(N_FPS).subst_q_pow(2, 1) * 2 - theta4_fps(N_FPS).subst_q_pow(5, 1) * rrG_fps(N_FPS) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M6(q) = 0 (q chi1 - 3 Psi - q D = 0)",
        lambda: eval_q_check(lambda q: (q * fifth_chi1_c(q) - 3 * Psi_c(q) - q * rrD_c(q), 0j)),
        lambda: fifth_chi1(N_FPS).shift(1) - hickerson_Psi(N_FPS) * 3 - rrD_fps(N_FPS).shift(1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M7(q) = 0 (q F1 - Psi - q psi(q^5) G(q^2) = 0)",
        lambda: eval_q_check(lambda q: (q * fifth_F1_c(q) - Psi_c(q) - q * psiTheta_c(q ** 5) * rrG_c(q * q), 0j)),
        lambda: fifth_F1(N_FPS).shift(1) - hickerson_Psi(N_FPS) - (psiTheta_fps(N_FPS).subst_q_pow(5, 1) * rrG_fps(N_FPS).subst_q_pow(2, 1)).shift(1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M8(q) = 0 (phi1(-q) - Psi + q J5 G(q) H(q^2)/G(q^2) = 0)",
        lambda: eval_q_check(lambda q: (fifth_phi1_c(-q) - Psi_c(q) + q * (qpoch_inf_c(q ** 5, q ** 5) * rrG_c(q) * rrH_c(q * q) / rrG_c(q * q)), 0j)),
        lambda: fifth_phi1(N_FPS).subst_q_pow(1, -1) - hickerson_Psi(N_FPS) + (J_fps(5, N_FPS) * rrG_fps(N_FPS) * rrH_fps(N_FPS).subst_q_pow(2, 1) / rrG_fps(N_FPS).subst_q_pow(2, 1)).shift(1) == FPS.zero(N_FPS))

    add("p9:thm:ten", 26744, "Fifth-order identity M9(q) = 0 (psi1 - q^{-1} Psi(q^2) - G(q) sum (-1)^n q^{5n^2+2n} = 0)",
        lambda: eval_q_check(lambda q: (fifth_psi1_c(q) - Psi_c(q * q) / q - rrG_c(q) * sum(((-1) ** n) * (q ** (5 * n * n + 2 * n)) for n in range(-20, 21)), 0j)),
        lambda: FPS((fifth_psi1(N_FPS) - hickerson_Psi(N_FPS).subst_q_pow(2, 1).shift(-1) - rrG_fps(N_FPS) * bilat_fps(5, 2, N_FPS)).c, N_FPS - 1) == FPS.zero(N_FPS - 1))

    add("p9:thm:ten", 26744, "Fifth-order identity M10(q) = 0 (f1 + 2 q^{-1} Psi(q^2) - theta4(q^5) H(q) = 0)",
        lambda: eval_q_check(lambda q: (fifth_f1_c(q) + 2 * Psi_c(q * q) / q - theta4_c(q ** 5) * rrH_c(q), 0j)),
        lambda: FPS((fifth_f1(N_FPS) + hickerson_Psi(N_FPS).subst_q_pow(2, 1).shift(-1) * 2 - theta4_fps(N_FPS).subst_q_pow(5, 1) * rrH_fps(N_FPS)).c, N_FPS - 1) == FPS.zero(N_FPS - 1))

    return results


def main() -> None:
    results = build_checks()
    passed = sum(1 for r in results if r.passed)
    for r in results:
        fps_str = "n/a" if r.fps_ok is None else ("EXACT" if r.fps_ok else "FAIL")
        status = "PASS" if r.passed else "FAIL"
        print(f"{r.idx:2d}. [{status}] {r.label:22s} (tex {r.tex_line:5d}) | max_rel_err={r.max_err:.2e} | Q[[q]]={fps_str:5s} | {r.name}")
    print(f"\nSUMMARY: {passed}/{len(results)} identities PASSED (tol={TOL:.0e}).")
    assert passed == len(results), f"{len(results) - passed} identities FAILED!"


if __name__ == "__main__":
    main()
