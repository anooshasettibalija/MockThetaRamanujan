import Mathlib
import MockTheta.LerchSums.CorrectionR
import MockTheta.IndefiniteTheta.Defs

/-!
# The indefinite theta function

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.2 The indefinite theta function.

The relation between the two forms of the indefinite theta function, `ϑ(z; τ)` and `ϑ_{a,b}(τ)`, via
the characteristics `z = aτ + b`, and the decomposition of the weight `ρ`.

## Main declarations
* `MockTheta.IndefiniteTheta.charA_charB` — `z = aτ + b` for the characteristics of `z` (Definition `p3:def:theta`).
* `MockTheta.IndefiniteTheta.indefThetaZ_eq` — `ϑ(z; τ) = e^{-2πi Q(a) τ - 2πi B(a, b)} ϑ_{a,b}(τ)`.
* `MockTheta.IndefiniteTheta.indefWeight_decomp` — Lemma `p3:lem:decomp`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.2.5`.

The definitions `indefWeightSingle`, `indefWeight` (row 4.2.1), `indefTheta`, `indefThetaZ` (row
4.2.2) are in `MockTheta.IndefiniteTheta.Defs`. `β` is `MockTheta.LerchSums.betaFn` (Chapter 2,
`p1:def:beta`); `sgn` is `Real.sign` (`sgn 0 = 0`).
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix
open MockTheta.LerchSums (betaFn)

variable {r : ℕ}

/-! ## Row 4.2.2 (`p3:def:theta`) -/

private lemma B_comm' (F : IndefForm r) (x y : Fin r → ℝ) : F.B x y = F.B y x := by
  have hs : (F.A.map (Int.cast : ℤ → ℝ))ᵀ = F.A.map (Int.cast : ℤ → ℝ) := by
    rw [← transpose_map, F.isSymm.eq]
  simp only [IndefForm.B, bilinForm]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

private lemma B_add_left' (F : IndefForm r) (x y z : Fin r → ℝ) :
    F.B (x + y) z = F.B x z + F.B y z := by
  simp [IndefForm.B, bilinForm, add_dotProduct]

private lemma Q_add' (F : IndefForm r) (x y : Fin r → ℝ) :
    F.Q (x + y) = F.Q x + F.Q y + F.B x y := by
  have h1 : F.Q (x + y) = (1 / 2) * F.B (x + y) (x + y) := rfl
  have h2 : F.Q x = (1 / 2) * F.B x x := rfl
  have h3 : F.Q y = (1 / 2) * F.B y y := rfl
  have h4 : F.B (x + y) (x + y) = F.B x x + F.B y y + 2 * F.B x y := by
    simp only [IndefForm.B, bilinForm, add_dotProduct, mulVec_add, dotProduct_add]
    have := B_comm' F y x
    simp only [IndefForm.B, bilinForm] at this
    rw [this]; ring
  rw [h1, h2, h3, h4]; ring

/-- `B` on `ℂ^r` as a double sum. -/
private lemma bilinFormC_eq_sum (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℂ) :
    bilinFormC A x y = ∑ i, ∑ j, x i * (A i j : ℂ) * y j := by
  simp only [bilinFormC, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bilinForm_eq_sum (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    bilinForm A x y = ∑ i, ∑ j, x i * (A i j : ℝ) * y j := by
  simp only [bilinForm, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring


/-- **Definition 4.2.2** (`p3:def:theta`): for `τ ∈ ℍ`, `z = a τ + b` with `a = Im z / Im τ`
and `b = Im(z̄ τ) / Im τ` real. -/
theorem charA_charB (z : Fin r → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    z = fun i ↦ (charA z τ i : ℂ) * τ + (charB z τ i : ℂ) := by
  funext i
  have ht : τ.im ≠ 0 := hτ.ne'
  apply Complex.ext
  · simp only [charA, charB, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re,
      conj_im, mul_im, Complex.conj_re, Complex.conj_im]
    field_simp; ring
  · simp only [charA, charB, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, conj_re,
      conj_im, Complex.conj_re, Complex.conj_im]
    field_simp

/-- **Definition 4.2.2** (`p3:def:theta`): the two forms of `ϑ(z; τ)` agree,
`ϑ(z; τ) = e^{-2πi Q(a) τ - 2πi B(a, b)} ϑ_{a,b}(τ)` with `a = Im z / Im τ`,
`b = Im(z̄ τ) / Im τ`. -/
theorem indefThetaZ_eq (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    indefThetaZ F.A c₁ c₂ z τ =
      cexp (-2 * π * I * (F.Q (charA z τ) : ℂ) * τ -
          2 * π * I * (F.B (charA z τ) (charB z τ) : ℂ)) *
        indefTheta F.A c₁ c₂ (charA z τ) (charB z τ) τ := by
  set a := charA z τ with ha
  set b := charB z τ with hb
  have hz := charA_charB z hτ
  rw [indefThetaZ, indefTheta, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  set nR : Fin r → ℝ := fun i ↦ (n i : ℝ)
  rw [indefThetaZTerm, add_comm nR a, mul_left_comm, ← Complex.exp_add]
  congr 2
  -- the exponents
  have hQ : quadFormC F.A (fun i ↦ (n i : ℂ)) = (F.Q nR : ℂ) := by
    simp only [quadFormC, IndefForm.Q, quadForm, bilinFormC_eq_sum]
    rw [show dotProduct nR ((F.A.map (Int.cast : ℤ → ℝ)).mulVec nR) = bilinForm F.A nR nR from rfl,
      bilinForm_eq_sum]
    push_cast; simp [nR]
  have hB : bilinFormC F.A (fun i ↦ (n i : ℂ)) z = (F.B nR a : ℂ) * τ + (F.B nR b : ℂ) := by
    conv_lhs => rw [hz]
    simp only [bilinFormC_eq_sum, IndefForm.B, bilinForm_eq_sum]
    push_cast
    simp only [nR, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ha, hb]; push_cast; ring
  have hQa : F.Q (a + nR) = F.Q a + F.Q nR + F.B nR a := by rw [Q_add', B_comm']
  have hBa : F.B (a + nR) b = F.B a b + F.B nR b := B_add_left' F _ _ _
  change 2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * τ +
      2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z =
    -2 * π * I * (F.Q a : ℂ) * τ - 2 * π * I * (F.B a b : ℂ) +
      (2 * π * I * (F.Q (a + nR) : ℂ) * τ + 2 * π * I * (F.B (a + nR) b : ℂ))
  rw [hQ, hB, hQa, hBa]
  push_cast
  ring

/-! ## Row 4.2.5 (`p3:lem:decomp`) -/

/-- **Lemma 4.2.5** (`p3:lem:decomp`, Zwegers (2.7)–(2.9)). For `c₁, c₂ ∈ C_Q`, all `ν` and
`τ ∈ ℍ` (`y = Im τ`),
`ρ(ν; τ) = [sgn B(c₁, ν) - sgn B(c₂, ν)] - sgn B(c₁, ν) β(-B(c₁, ν)² y / Q(c₁))
  + sgn B(c₂, ν) β(-B(c₂, ν)² y / Q(c₂))`. -/
theorem indefWeight_decomp (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) (ν : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    indefWeight F.A c₁ c₂ ν τ =
      (((Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)) -
          Real.sign (F.B c₁ ν) * betaFn (-(F.B c₁ ν ^ 2 / F.Q c₁) * τ.im) +
          Real.sign (F.B c₂ ν) * betaFn (-(F.B c₂ ν ^ 2 / F.Q c₂) * τ.im) : ℝ) : ℂ) := by
  clear hc₀
  have key : ∀ c : Fin r → ℝ, c ∈ coneCQ F.A c₀ → indefWeightSingle F.A c ν τ =
      ((Real.sign (F.B c ν) * (1 - betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)) : ℝ) : ℂ) := by
    intro c hc
    have hQ : quadForm F.A c < 0 := hc.1
    rw [indefWeightSingle]
    simp only [hQ, ↓reduceIte]
    rw [MockTheta.LerchSums.errE_eq_sgn_beta]
    have hq : 0 < Real.sqrt (-quadForm F.A c) := Real.sqrt_pos.2 (by linarith)
    have hy : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
    set x := bilinForm F.A c ν / Real.sqrt (-quadForm F.A c) * Real.sqrt τ.im
    have hsign : Real.sign x = Real.sign (F.B c ν) := by
      change Real.sign x = Real.sign (bilinForm F.A c ν)
      rcases lt_trichotomy (bilinForm F.A c ν) 0 with h | h | h
      · rw [Real.sign_of_neg h, Real.sign_of_neg]
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hq) hy
      · simp [x, h]
      · rw [Real.sign_of_pos h, Real.sign_of_pos]; positivity
    have hsq : x ^ 2 = -(F.B c ν ^ 2 / F.Q c) * τ.im := by
      change x ^ 2 = -(bilinForm F.A c ν ^ 2 / quadForm F.A c) * τ.im
      simp only [x]
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
      field_simp
    rw [hsign, hsq]
  rw [indefWeight, key c₁ hc₁, key c₂ hc₂]
  push_cast
  ring

end MockTheta.IndefiniteTheta
