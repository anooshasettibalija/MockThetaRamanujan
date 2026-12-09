# Numeric checks (`tests/numeric/`)

Independent numeric and exact power-series checks of the `q`-series in the library. They use only
the Python 3 standard library (`fractions`, `cmath`, `math`, `random`) and do not read the Lean
code; they test the formulas of the blueprint against published values.

1. **[`qseries.py`](qseries.py)**: exact truncated formal power series `Q[[q]] / (q^N)` over
   `fractions.Fraction`, and complex double-precision evaluators for `q`-Pochhammer symbols,
   Hickerson's `j(x, q)`, Dedekind's `η(τ)`, Zwegers' `ϑ(z; τ)` and `μ(u, v; τ)`, and the universal
   mock theta function `g₃(z; q)`.
2. **[`coeff_tests.py`](coeff_tests.py)**: computes the exact coefficients of `q^0, …, q^29` for
   all 20 classical mock theta functions defined in Lean (7 third order, 10 fifth order, 3 seventh
   order) and for the auxiliary functions `MockThetaConjectures.Hickerson.Phi`,
   `MockThetaConjectures.Hickerson.Psi` and `SeventeenFunctions.b`, and compares them with
   - the 12-term reference table of the blueprint (Chapter 7, §7.3),
   - independent published formulas (Watson 1936/1937, Andrews 1986, Hickerson 1988a/1988b,
     Andrews–Garvan 1989, Zwegers 2001/2002), and
   - OEIS / BFOR Appendix A.2–A.5 sequences (`A000025`, `A053250`–`A053265`,
     `A053275`–`A053277`).
3. **[`identity_tests.py`](identity_tests.py)**: evaluates 59 identities from Chapters 2, 3, 5, 6,
   7, 8 and 10 at 5 seeded pseudo-random complex points `q` (`|q| < 1`), at 3 exact rationals
   (`q ∈ {1/3, -1/4, 2/7}`), and, for the univariate `q`-series identities, as exact rational power
   series `Q[[q]] / (q^32)`.

## Running

```bash
python3 tests/numeric/coeff_tests.py
python3 tests/numeric/identity_tests.py
```

Both scripts exit with status `0` if and only if every check passes.
