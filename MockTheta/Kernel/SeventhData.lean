import Mathlib

/-!
# Seventh-order Bailey-pair data

Shared definitions (used by `SeventhOrder` and `BaileyChain`).
TeX: Definitions `p4:def:T` and `p4:def:alpha` (Chapter 5, §5.2 Bailey machinery), restated in
`BaileyChain` as `p7:def:p4data` (Chapter 8, §8.9 The three seventh order pairs).

The polynomials `T_n(q)`, `T'_n(q)` and the three sequences `A^{(i)}_r` that form the `α`-sides of
the three seventh-order Bailey pairs.

## Main declarations
* `MockTheta.SeventhOrder.Tpoly` — `T_n(q) = ∑_{m=0}^n q^{m(n-m)}` (`T_{-1} = 0` handled by cases).
* `MockTheta.SeventhOrder.Tpoly'` — `T'_n(q) = ∑_{m=1}^{n-1} q^{m(n-m)}`.
* `MockTheta.SeventhOrder.alpha0` — `A^{(0)}_r = (-1)^r (q^{C(r+1, 2)} T_r - q^{C(r, 2)} T'_r)`.
* `MockTheta.SeventhOrder.alpha1` — `A^{(1)}_r = (-1)^r q^{C(r+1, 2)} (1 - q^{2r+2}) T_r`.
* `MockTheta.SeventhOrder.alpha2` — `A^{(2)}_r = (-1)^r q^{C(r+1, 2)} (T_r + q^r T_{r-1})`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.2.7`, `5.2.8`, `8.9.1`.
-/

namespace MockTheta.SeventhOrder

/-- **Definition 5.2.7 / 8.9.1** (`p4:def:T`, `p7:def:p4data`).
The polynomial `T_n(q) = ∑_{m=0}^n q^{m(n-m)}`. -/
def Tpoly (q : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), q ^ (m * (n - m))

/-- **Definition 5.2.7 / 8.9.1** (`p4:def:T`, `p7:def:p4data`).
The reduced polynomial `T'_n(q) = ∑_{m=1}^{n-1} q^{m(n-m)}`. -/
def Tpoly' (q : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioo 0 n, q ^ (m * (n - m))

/-- **Definition 5.2.8 / 8.9.1** (`p4:def:alpha`, `p7:def:p4data`).
First seventh-order `α`-sequence `A^{(0)}_r = (-1)^r (q^{C(r+1, 2)} T_r - q^{C(r, 2)} T'_r)`. -/
def alpha0 (q : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * (q ^ ((r + 1).choose 2) * Tpoly q r - q ^ (r.choose 2) * Tpoly' q r)

/-- **Definition 5.2.8 / 8.9.1** (`p4:def:alpha`, `p7:def:p4data`).
Second seventh-order `α`-sequence `A^{(1)}_r = (-1)^r q^{C(r+1, 2)} (1 - q^{2r+2}) T_r`. -/
def alpha1 (q : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) * (1 - q ^ (2 * r + 2)) * Tpoly q r

/-- **Definition 5.2.8 / 8.9.1** (`p4:def:alpha`, `p7:def:p4data`).
Third seventh-order `α`-sequence `A^{(2)}_r = (-1)^r q^{C(r+1, 2)} (T_r + q^r T_{r-1})`,
with `T_{-1} = 0`. -/
def alpha2 (q : ℂ) : ℕ → ℂ
  | 0 => Tpoly q 0
  | r + 1 =>
    (-1 : ℂ) ^ (r + 1) * q ^ ((r + 2).choose 2) *
      (Tpoly q (r + 1) + q ^ (r + 1) * Tpoly q r)

end MockTheta.SeventhOrder
