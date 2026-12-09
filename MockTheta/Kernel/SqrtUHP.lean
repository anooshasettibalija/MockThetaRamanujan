import Mathlib
import MockTheta.Kernel.ComplexSqrt

/-!
# The principal square root branch and its `SL(2, ℤ)` sign cocycle

Shared definitions (used by `LerchSums`, `ThirdOrder`, `IndefiniteTheta`, `SeventhOrder`, `FifthOrder`, `SeventeenFunctions`, `HarmonicMaass`, `FifthOrderVector` and `ThirdSeventhVectors`).
TeX: Chapter 2 (Lerch Sums, Appell--Lerch Series and the Mordell Integral): Definition
`p1:def:branch` (§2.1 Conventions and ambient setup) and Lemma `p1:lem:sqrt-sign` (§2.6 The
completed function `μ̃`).

`sqrtBranch` is the principal branch of the square root, `√w = exp(½ log w)` with
`arg w ∈ (-π, π]` (so `√(-1) = i`), as in Mathlib's `Complex.sqrt`. The file proves the properties
the definition's Lean note asks for (`√w² = w`, `√w ≠ 0`, `√w₁ √w₂ = ±√(w₁ w₂)`), the remark that
`c τ + d ≠ 0` for `γ ∈ SL(2, ℤ)`, `τ ∈ ℍ`, and both parts of Lemma `p1:lem:sqrt-sign`.
Notation as in the TeX: `j(γ, τ) = c τ + d` for `γ = !![a, b; c, d]`; it is written out in the
statements as `(γ 1 0 : ℂ) * τ + γ 1 1`.

## Main declarations
* `MockTheta.LerchSums.sqrtBranch` — the principal square root (Definition `p1:def:branch`).
* `MockTheta.LerchSums.sqrtBranch_sq`, `MockTheta.LerchSums.sqrtBranch_ne_zero` — `√w² = w`, `√w ≠ 0`.
* `MockTheta.LerchSums.sqrtBranch_mul_sign` — `√w₁ √w₂ = ±√(w₁ w₂)`.
* `MockTheta.LerchSums.j_ne_zero`, `MockTheta.LerchSums.j_cocycle` — `j(γ, τ) ≠ 0` and the cocycle law.
* `MockTheta.LerchSums.sqrtUHP_cocycle_sign` — Lemma `p1:lem:sqrt-sign`(a).
* `MockTheta.LerchSums.sqrt_neg_I_mul` — Lemma `p1:lem:sqrt-sign`(b).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.1.2`, `2.6.2`.

The proofs follow the TeX. For (b) the principal branch is identified through
`MockTheta.Kernel.sqrt_sq` (`√(v²) = v` when `|arg v| < π/2`, here checked as `0 < re v`) instead
of computing arguments.
-/

namespace MockTheta.LerchSums

open Complex Real
open scoped MatrixGroups UpperHalfPlane

/-! ## Row 2.1.2: the branch convention -/

/-- **Definition 2.1.2** (`p1:def:branch`). The principal branch of the square root:
`√w = exp(½ log w)` for `w ≠ 0` (principal `log`, `arg w ∈ (-π, π]`), and `√0 = 0`.
This is Mathlib's `Complex.sqrt w = w ^ (1/2)`. -/
noncomputable def sqrtBranch (w : ℂ) : ℂ := Complex.sqrt w

/-- `√w = exp(½ log w)` for `w ≠ 0`. -/
theorem sqrtBranch_eq_exp {w : ℂ} (hw : w ≠ 0) : sqrtBranch w = cexp (log w / 2) :=
  _root_.sqrt_eq_exp hw

/-- `√(-1) = i` (the cut convention `arg (-1) = π`). -/
theorem sqrtBranch_neg_one : sqrtBranch (-1) = I := by
  rw [sqrtBranch_eq_exp (by norm_num), log_neg_one,
    show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
  simp

/-- `(√w)² = w`. -/
theorem sqrtBranch_sq (w : ℂ) : sqrtBranch w ^ 2 = w := MockTheta.Kernel.sq_sqrt w

/-- `√w ≠ 0` for `w ≠ 0`. -/
theorem sqrtBranch_ne_zero {w : ℂ} (hw : w ≠ 0) : sqrtBranch w ≠ 0 := by
  intro h
  apply hw
  rw [← sqrtBranch_sq w, h]
  ring

/-- The multiplicativity defect: `√w₁ √w₂ = ±√(w₁ w₂)`. -/
theorem sqrtBranch_mul_sign (w₁ w₂ : ℂ) :
    sqrtBranch w₁ * sqrtBranch w₂ = sqrtBranch (w₁ * w₂) ∨
      sqrtBranch w₁ * sqrtBranch w₂ = -sqrtBranch (w₁ * w₂) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [mul_pow, sqrtBranch_sq, sqrtBranch_sq, sqrtBranch_sq])

/-- `√(v²) = v` when `0 < re v`. -/
theorem sqrtBranch_eq_of_sq {v w : ℂ} (hv : 0 < v.re) (h : v ^ 2 = w) : sqrtBranch w = v := by
  have harg : |v.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  rw [← h]
  exact MockTheta.Kernel.sqrt_sq (abs_lt.mp harg).1 (abs_lt.mp harg).2.le

/-- For `γ = !![a, b; c, d] ∈ SL(2, ℤ)` and `τ ∈ ℍ`: `j(γ, τ) = c τ + d ≠ 0`
(the remark in Definition 2.1.2). -/
theorem j_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
  intro h
  have him : (γ 1 0 : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : γ 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  have hd : γ 1 1 = 0 := by
    have hre := congrArg Complex.re h
    simp only [hc, Int.cast_zero, zero_mul, zero_add] at hre
    exact_mod_cast hre
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

/-! ## Row 2.6.2 (a): the cocycle sign -/

/-- The cocycle relation `j(γ₁, γ₂ τ) j(γ₂, τ) = j(γ₁ γ₂, τ)`. -/
theorem j_cocycle (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + γ₁ 1 1) * ((γ₂ 1 0 : ℂ) * τ + γ₂ 1 1) =
      ((γ₁ * γ₂) 1 0 : ℂ) * τ + (γ₁ * γ₂) 1 1 := by
  have h2 := j_ne_zero γ₂ τ
  have hsmul : ((γ₂ • τ : ℍ) : ℂ) =
      ((γ₂ 0 0 : ℂ) * τ + γ₂ 0 1) / ((γ₂ 1 0 : ℂ) * τ + γ₂ 1 1) := by
    simpa using UpperHalfPlane.coe_specialLinearGroup_apply γ₂ τ
  rw [hsmul, add_mul, mul_assoc, div_mul_cancel₀ _ h2]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

/-- `τ ↦ √j(γ, τ)` is continuous on `ℍ`: for `c ≠ 0`, `j(γ, τ)` avoids the cut since
`im j(γ, τ) = c im τ ≠ 0`; for `c = 0` it is constant. -/
theorem continuous_sqrtBranch_j (γ : SL(2, ℤ)) :
    Continuous (fun τ : ℍ ↦ sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1)) := by
  by_cases hc : γ 1 0 = 0
  · simp only [hc, Int.cast_zero, zero_mul, zero_add]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro τ
    refine ContinuousAt.comp (g := Complex.sqrt) (Complex.continuousAt_sqrt (Or.inr ?_)) ?_
    · simpa [hc] using τ.im_pos.ne'
    · exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
        |>.continuousAt

/-- **Lemma 2.6.2 (a)** (`p1:lem:sqrt-sign`(a)). For `γ₁, γ₂ ∈ SL(2, ℤ)` there is a sign
`ε ∈ {±1}`, independent of `τ ∈ ℍ`, with
`√j(γ₁, γ₂ τ) √j(γ₂, τ) = ε √j(γ₁ γ₂, τ)` for all `τ ∈ ℍ`. -/
theorem sqrtUHP_cocycle_sign (γ₁ γ₂ : SL(2, ℤ)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℍ,
      sqrtBranch ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + γ₁ 1 1) *
          sqrtBranch ((γ₂ 1 0 : ℂ) * τ + γ₂ 1 1) =
        ε * sqrtBranch (((γ₁ * γ₂) 1 0 : ℂ) * τ + (γ₁ * γ₂) 1 1) := by
  set s₁ : ℍ → ℂ := fun τ ↦ sqrtBranch ((γ₁ 1 0 : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + γ₁ 1 1)
  set s₂ : ℍ → ℂ := fun τ ↦ sqrtBranch ((γ₂ 1 0 : ℂ) * τ + γ₂ 1 1)
  set s₃ : ℍ → ℂ := fun τ ↦ sqrtBranch (((γ₁ * γ₂) 1 0 : ℂ) * τ + (γ₁ * γ₂) 1 1)
  have hs₃ : ∀ τ, s₃ τ ≠ 0 := fun τ ↦ sqrtBranch_ne_zero (j_ne_zero (γ₁ * γ₂) τ)
  -- `ρ = s₁ s₂ / s₃` takes values in `{±1}` ...
  set ρ : ℍ → ℂ := fun τ ↦ s₁ τ * s₂ τ / s₃ τ
  have hρ : ∀ τ, ρ τ = 1 ∨ ρ τ = -1 := by
    intro τ
    have hsq : (s₁ τ * s₂ τ) ^ 2 = s₃ τ ^ 2 := by
      simp only [s₁, s₂, s₃, mul_pow, sqrtBranch_sq, j_cocycle]
    have : ρ τ ^ 2 = 1 ^ 2 := by
      simp only [ρ, div_pow, hsq, one_pow]
      exact div_self (pow_ne_zero 2 (hs₃ τ))
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  -- ... and is continuous ...
  have hγ₂ : Continuous (fun τ : ℍ ↦ γ₂ • τ) :=
    continuous_const_smul (γ₂ : GL (Fin 2) ℝ)
  have hρc : Continuous ρ :=
    ((((continuous_sqrtBranch_j γ₁).comp hγ₂).mul (continuous_sqrtBranch_j γ₂)).div
      (continuous_sqrtBranch_j (γ₁ * γ₂)) hs₃)
  -- ... so it is constant on the connected space `ℍ`.
  refine ⟨ρ UpperHalfPlane.I, hρ _, fun τ ↦ ?_⟩
  set ε := ρ UpperHalfPlane.I
  have hεv : ε = 1 ∨ ε = -1 := hρ _
  have hε : ε ≠ -ε := by rcases hεv with h | h <;> rw [h] <;> norm_num
  have hA : {τ : ℍ | ρ τ = ε} = {τ : ℍ | ρ τ = -ε}ᶜ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h h'
      exact hε (h.symm.trans h')
    · intro h
      have hsq : ∀ x : ℂ, (x = 1 ∨ x = -1) → x ^ 2 = 1 := by
        rintro x (rfl | rfl) <;> norm_num
      have h0 : (ρ σ - ε) * (ρ σ + ε) = 0 := by
        linear_combination hsq _ (hρ σ) - hsq _ hεv
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd (eq_neg_of_add_eq_zero_left h0) h
  have hclopen : IsClopen {τ : ℍ | ρ τ = ε} :=
    ⟨isClosed_eq hρc continuous_const,
      hA ▸ (isClosed_eq hρc continuous_const).isOpen_compl⟩
  have hτ : ρ τ = ε := by
    have := hclopen.eq_univ ⟨UpperHalfPlane.I, rfl⟩
    exact (Set.eq_univ_iff_forall.mp this τ)
  exact (div_eq_iff (hs₃ τ)).mp hτ

/-! ## Row 2.6.2 (b): `√(-iτ)` and `√(-τ)` -/

/-- For `τ ∈ ℍ` the principal root `√τ` has positive real and imaginary parts. -/
theorem sqrtBranch_re_im_pos (τ : ℍ) :
    0 < (sqrtBranch τ).re ∧ 0 < (sqrtBranch τ).im := by
  have hlt : |(τ : ℂ).re| < ‖(τ : ℂ)‖ := abs_re_lt_norm.mpr τ.im_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [sqrtBranch, Complex.sqrt, cpow_inv_two_re]
    apply Real.sqrt_pos.mpr
    have := neg_abs_le (τ : ℂ).re
    linarith
  · rw [sqrtBranch, Complex.sqrt, cpow_inv_two_im_eq_sqrt τ.im_pos.le]
    apply Real.sqrt_pos.mpr
    have := le_abs_self (τ : ℂ).re
    linarith

/-- `e^{-πi/4} = √2/2 - (√2/2) i`. -/
private lemma exp_neg_pi_div_four :
    cexp (-(π * I / 4)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
  rw [show -((π : ℂ) * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

/-- `(e^{-πi/4})² = -i`. -/
private lemma exp_neg_pi_div_four_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
  rw [exp_neg_pi_div_four]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  push_cast
  linear_combination (1 - 2 * I + I ^ 2) / 4 * h2 + (1 / 2 : ℂ) * I_sq

/-- **Lemma 2.6.2 (b)** (`p1:lem:sqrt-sign`(b)). For `τ ∈ ℍ`:
`√(-iτ) = e^{-πi/4} √τ`, `√(-τ) = e^{-πi/4} √(-iτ)`,
`(-iτ)^{3/2} = e^{-3πi/4} τ √τ` (with `(-iτ)^{3/2} := (-iτ) √(-iτ)` as in Definition 2.1.2),
and `√(-iτ) / √(-τ) = e^{πi/4}`. -/
theorem sqrt_neg_I_mul (τ : ℍ) :
    sqrtBranch (-I * τ) = cexp (-(π * I / 4)) * sqrtBranch τ ∧
      sqrtBranch (-(τ : ℂ)) = cexp (-(π * I / 4)) * sqrtBranch (-I * τ) ∧
      (-I * τ) * sqrtBranch (-I * τ) = cexp (-(3 * π * I / 4)) * (τ * sqrtBranch τ) ∧
      sqrtBranch (-I * τ) / sqrtBranch (-(τ : ℂ)) = cexp (π * I / 4) := by
  set e := cexp (-(π * I / 4)) with he
  set s := sqrtBranch τ with hs
  obtain ⟨hre, him⟩ : 0 < s.re ∧ 0 < s.im := sqrtBranch_re_im_pos τ
  have he2 : e ^ 2 = -I := exp_neg_pi_div_four_sq
  have hs2 : s ^ 2 = τ := sqrtBranch_sq τ
  have he0 : e ≠ 0 := exp_ne_zero _
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  -- `√(-iτ) = e √τ`
  have h1 : sqrtBranch (-I * τ) = e * s := by
    apply sqrtBranch_eq_of_sq
    · rw [he, exp_neg_pi_div_four]
      simp only [mul_re, sub_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, sub_im]
      have : 0 < Real.sqrt 2 / 2 := by positivity
      nlinarith
    · rw [mul_pow, he2, hs2]
  -- `√(-τ) = -i √τ`
  have h2' : sqrtBranch (-(τ : ℂ)) = -I * s := by
    apply sqrtBranch_eq_of_sq
    · simpa using him
    · rw [mul_pow, hs2]
      simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2', h1, ← mul_assoc, ← sq, he2]
  · rw [h1, show -(3 * (π : ℂ) * I / 4) = ((3 : ℕ) : ℂ) * -(π * I / 4) by push_cast; ring,
      Complex.exp_nat_mul, ← he,
      show e ^ 3 = e ^ 2 * e by ring, he2]
    ring
  · rw [h1, h2', ← he2, sq, show cexp (π * I / 4) = e⁻¹ by rw [he, Complex.exp_neg, inv_inv]]
    field_simp

end MockTheta.LerchSums
