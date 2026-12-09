import Mathlib
import MockTheta.Kernel.Basic

/-!
# Conventions and ambient setup

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.1 Conventions and ambient setup.

The upper half plane, the coordinates `u = aτ - b` of a point `u ∈ ℂ` with respect to `τ`, the
Dedekind eta function `η` with its convergence, holomorphy and non-vanishing (and agreement with
Mathlib's `ModularForm.eta`), and the eta multiplier `v_η(γ)`.

## Main declarations
* `MockTheta.LerchSums.UpperHalfPlane` — Definition `p1:def:ambient`.
* `MockTheta.LerchSums.coordA`, `MockTheta.LerchSums.coordB` — the real coordinates `a`, `b` with
  `u = aτ - b` (`eq_coordA_mul_sub_coordB`).
* `MockTheta.LerchSums.eta` — Definition `p1:def:eta`.
* `MockTheta.LerchSums.eta_ne_zero`, `MockTheta.LerchSums.eta_differentiableOn` — `η` is holomorphic and
  non-vanishing on `ℍ`.
* `MockTheta.LerchSums.eta_eq_modularForm_eta` — agreement with Mathlib's `ModularForm.eta`.
* `MockTheta.LerchSums.etaMultiplier` — Definition `p1:def:vgamma`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.1.1`, `2.1.3`, `2.1.4`.

Row 2.1.2 (Definition `p1:def:branch`, `MockTheta.LerchSums.sqrtBranch`) is declared in
`MockTheta.Kernel.SqrtUHP` and not repeated here. Functions on `ℍ` are written as functions of
`τ : ℂ`, with `0 < τ.im` as a hypothesis where the TeX says `τ ∈ ℍ` (as Mathlib does for
`ModularForm.eta`).
-/

namespace MockTheta.LerchSums

open Complex Real
open scoped MatrixGroups

/-! ## Row 2.1.1 (`p1:def:ambient`) -/

/-- **Definition 2.1.1** (`p1:def:ambient`). The upper half plane `ℍ = {τ ∈ ℂ | Im τ > 0}`
(Mathlib's `UpperHalfPlane`); `y = Im τ`, `q = e^{2πiτ}`, `ζ = e^{2πiz}`. -/
abbrev UpperHalfPlane : Type := _root_.UpperHalfPlane

/-- The coordinate `a = Im u / Im τ` of `u = a τ - b` (Definition 2.1.1). -/
noncomputable def coordA (u τ : ℂ) : ℝ := u.im / τ.im

/-- The coordinate `b = a Re τ - Re u` of `u = a τ - b` (Definition 2.1.1). -/
noncomputable def coordB (u τ : ℂ) : ℝ := coordA u τ * τ.re - u.re

/-- Definition 2.1.1: for `u ∈ ℂ` and `τ ∈ ℍ`, `u = a τ - b` with `a, b` as above. -/
theorem eq_coordA_mul_sub_coordB (u τ : ℂ) (hτ : 0 < τ.im) :
    u = (coordA u τ : ℂ) * τ - (coordB u τ : ℂ) := by
  unfold coordB coordA
  apply Complex.ext
  · simp
  · simp; field_simp

/-! ## Row 2.1.3 (`p1:def:eta`) -/

/-- **Definition 2.1.3** (`p1:def:eta`). The Dedekind eta function
`η(τ) = q^{1/24} ∏_{n ≥ 1} (1 - qⁿ)`, `q = e^{2πiτ}`, `q^{1/24} = e^{2πiτ/24}`. -/
noncomputable def eta (τ : ℂ) : ℂ :=
  cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))

/-- The definition agrees with Mathlib's `ModularForm.eta` (used by the proofs below). -/
private lemma eta_eq_mf : eta = ModularForm.eta := by
  funext τ
  unfold eta ModularForm.eta
  simp_rw [ModularForm.eta_q_eq_pow, Function.Periodic.qParam]
  push_cast; ring_nf

/-- Definition 2.1.3: the product converges absolutely for `τ ∈ ℍ`. -/
theorem eta_multipliable (τ : ℂ) (hτ : 0 < τ.im) :
    Multipliable (fun n : ℕ ↦ 1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  refine ModularForm.multipliable_one_sub_pow ?_
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp; nlinarith [Real.pi_pos]

/-- Definition 2.1.3: the product converges locally uniformly on `ℍ`. -/
theorem eta_multipliableLocallyUniformlyOn :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (τ : ℂ) ↦ 1 - cexp (2 * π * I * τ) ^ (n + 1))
      {τ : ℂ | 0 < τ.im} := by
  simp_rw [← ModularForm.eta_q_eq_pow]
  exact ModularForm.multipliableLocallyUniformlyOn_eta

/-- Definition 2.1.3: `η` is holomorphic on `ℍ`. -/
theorem eta_differentiableOn : DifferentiableOn ℂ eta {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  rw [eta_eq_mf]
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).differentiableWithinAt

/-- Definition 2.1.3: `η(τ) ≠ 0` for all `τ ∈ ℍ`. -/
theorem eta_ne_zero (τ : ℂ) (hτ : 0 < τ.im) : eta τ ≠ 0 := by
  rw [eta_eq_mf]; exact ModularForm.eta_ne_zero hτ

/-- Definition 2.1.3, Lean note: the definition agrees with Mathlib's `ModularForm.eta`. -/
theorem eta_eq_modularForm_eta (τ : ℂ) : eta τ = ModularForm.eta τ := by
  rw [eta_eq_mf]

/-! ## Row 2.1.4 (`p1:def:vgamma`) -/

/-- **Definition 2.1.4** (`p1:def:vgamma`). For `γ = !![a, b; c, d] ∈ SL(2, ℤ)` and `τ ∈ ℍ`,
`v(γ, τ) = η((aτ + b)/(cτ + d)) / (√(cτ + d) η(τ))`, with the principal square root of
Definition 2.1.2. Defined as a function of `(γ, τ)`; its independence of `τ` is row 2.6.4. -/
noncomputable def etaMultiplier (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  eta (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)) /
    (sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1) * eta τ)

end MockTheta.LerchSums
