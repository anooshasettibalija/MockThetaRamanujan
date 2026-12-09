import Mathlib
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.SeventhOrder.Vector
import MockTheta.SeventhOrder.Period
import MockTheta.FifthOrderVector.Basic

/-!
# The duality lemma and the third and seventh order vectors

Chapter 12 of the TeX: The Third and Seventh Order Vectors Are Congruence-Modular.
TeX sections: §12.2 The derivative of the theta law; §12.3 The duality lemma; §12.4 The third
order; §12.5 The seventh order.

Proves the `ε`-derivative of the general theta law (`Psi`), phase integrality, the law of `Psi`
and of unary theta functions on principal congruence subgroups; the commutation of `ξ_{1/2}` with
the slash operator, the duality proposition (a vector `H` that transforms under `T` and `S` by
invertible matrices transforms with `ν_θ` on `Γ(L)` when the components of its shadow do), linear independence from distinct translation eigenvalues, and non-vanishing
from a leading term. Concludes that the third order vector `ThirdOrder.thirdOrderCompletion` is
modular on `Γ(216)` (with `f, ω` on `Γ(216)` / `Γ(432)`) and the seventh order vector
`SeventhOrder.H7` on `Γ(74088)` (with the three seventh order completions).

## Main declarations
* `MockTheta.ThirdSeventhVectors.Theta.derivative_law`, `derivative_principal` — the derivative of the theta law.
* `MockTheta.ThirdSeventhVectors.Theta.unary_principal` — unary theta functions on principal subgroups.
* `MockTheta.ThirdSeventhVectors.xi_slash` — `ξ_{1/2}` commutes with slash (`p14:lem:xislash`).
* `MockTheta.ThirdSeventhVectors.vector_multiplier_from_shadow` — the duality proposition (`p14:prop:duality`).
* `MockTheta.ThirdSeventhVectors.linearIndependent_of_translation_eigen`, `nonvanishing_of_leading_term`.
* `MockTheta.ThirdSeventhVectors.Third.vector_principal`, `f_omega_principal` — the third order (`p14:thm:third`).
* `MockTheta.ThirdSeventhVectors.Seventh.vector_principal`, `functions_principal` — the seventh order
  (`p14:thm:seventh`, `p14:cor:sevenfun`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `12.2.1`, `12.2.2`,
`12.2.3`, `12.2.4`, `12.2.5`, `12.3.1`, `12.3.2`, `12.3.4`, `12.3.5`, `12.4.1`, `12.4.2`,
`12.5.1`, `12.5.2`.
-/

open Complex Real Matrix
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch unaryTheta)
open MockTheta.ThirdOrder (xiHalf thirdOrder thirdOrderVector thirdOrderEichler thirdOrderCompletion)
open MockTheta.SeventhOrder (F7 H7 G7)
open MockTheta.FifthOrderVector.Theta
  (ee thetaChar slashHalf nuTheta scaleUHP Phi rowMulSL C0 omegaMult)

namespace MockTheta.ThirdSeventhVectors.Theta

/-! ### Helper definitions for weight `3/2`: `Psi`, `slashThreeHalves` -/

/-- Shifted unary theta function `Ψ(w; τ) := g_{δ + 1/2, ε + 1/2}(τ) = (2πi)⁻¹ ∂_ε Φ(w; τ)`
for `w = (δ, ε) ∈ ℝ²` (§12.2). -/
noncomputable def Psi (w : ℝ × ℝ) (τ : ℂ) : ℂ :=
  unaryTheta (w.1 + 1 / 2) (w.2 + 1 / 2) τ

/-- Weight-`3/2` slash operator `(u |_{3/2} γ)(τ) = (c τ + d)^{-3/2} u(γ • τ)` with
`(c τ + d)^{3/2} = (√(c τ + d))³` (principal square root, §12.1). -/
noncomputable def slashThreeHalves (u : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3)⁻¹ * u (γ • τ)

/-! ### Rows 12.2.1–12.2.5: Derivative of the theta law and unary thetas on `Γ(2 N² M)` -/

/-- Termwise `z`-derivative of `MockTheta.LerchSums.jacobiTheta z τ`:
`∂_z ϑ(z; τ) = ∑'_{n : ℤ} 2πi (n + 1/2) jacobiThetaTerm n z τ`. -/
private lemma deriv_jacobiTheta_eq_tsum (z τ : ℂ) (hτ : 0 < τ.im) :
    deriv (fun w : ℂ ↦ MockTheta.LerchSums.jacobiTheta w τ) z =
      ∑' n : ℤ, (2 * π * I * ((n : ℂ) + 1 / 2)) * MockTheta.LerchSums.jacobiThetaTerm n z τ := by
  let c : ℝ := |z.im| + 1
  have hc : 0 < c := by positivity
  let U : Set ℂ := {w : ℂ | |w.im| < c}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hzU : z ∈ U := by
    change |z.im| < |z.im| + 1; linarith
  have htu : TendstoUniformlyOn
      (fun (s : Finset ℤ) (w : ℂ) ↦ ∑ n ∈ s, MockTheta.LerchSums.jacobiThetaTerm n w τ)
      (fun w : ℂ ↦ MockTheta.LerchSums.jacobiTheta w τ) Filter.atTop U := by
    have h2 := MockTheta.LerchSums.jacobiTheta_tendstoUniformlyOn hc hτ
    intro u hu
    filter_upwards [h2 u hu] with s hs w hw
    exact hs (w, τ) ⟨le_of_lt hw, le_rfl⟩
  have hdiff_s : ∀ s : Finset ℤ, DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑ n ∈ s, MockTheta.LerchSums.jacobiThetaTerm n w τ) U := fun s ↦ by
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    unfold MockTheta.LerchSums.jacobiThetaTerm
    exact (Differentiable.cexp (by fun_prop)).differentiableOn
  have hderiv_lim : Filter.Tendsto
      (fun s : Finset ℤ ↦
        deriv (fun w : ℂ ↦ ∑ n ∈ s, MockTheta.LerchSums.jacobiThetaTerm n w τ) z)
      Filter.atTop (nhds (deriv (fun w : ℂ ↦ MockTheta.LerchSums.jacobiTheta w τ) z)) :=
    (htu.tendstoLocallyUniformlyOn.deriv
      (Filter.Eventually.of_forall hdiff_s) hU_open).tendsto_at hzU
  have hterm_deriv : ∀ n : ℤ, HasDerivAt
      (fun w : ℂ ↦ MockTheta.LerchSums.jacobiThetaTerm n w τ)
      ((2 * π * I * ((n : ℂ) + 1 / 2)) * MockTheta.LerchSums.jacobiThetaTerm n z τ) z := fun n ↦ by
    unfold MockTheta.LerchSums.jacobiThetaTerm
    have h1 : HasDerivAt
        (fun w : ℂ ↦ π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((n : ℂ) + 1 / 2) * (w + 1 / 2))
        (2 * π * I * ((n : ℂ) + 1 / 2)) z := by
      have hid := (hasDerivAt_id z).add_const (1 / 2 : ℂ)
      simpa using (hid.const_mul (2 * π * I * ((n : ℂ) + 1 / 2))).const_add
        (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)
    simpa [mul_comm] using h1.cexp
  have hsum_deriv : ∀ s : Finset ℤ,
      deriv (fun w : ℂ ↦ ∑ n ∈ s, MockTheta.LerchSums.jacobiThetaTerm n w τ) z =
        ∑ n ∈ s, (2 * π * I * ((n : ℂ) + 1 / 2)) * MockTheta.LerchSums.jacobiThetaTerm n z τ := fun s ↦
    (HasDerivAt.fun_sum fun n _ ↦ hterm_deriv n).deriv
  simp_rw [hsum_deriv] at hderiv_lim
  have hhs : HasSum
      (fun n : ℤ ↦ (2 * π * I * ((n : ℂ) + 1 / 2)) * MockTheta.LerchSums.jacobiThetaTerm n z τ)
      (deriv (fun w : ℂ ↦ MockTheta.LerchSums.jacobiTheta w τ) z) := hderiv_lim
  exact hhs.tsum_eq.symm

/-- Bridge between `Psi w τ` and `jacobiTheta` + `∂_z jacobiTheta` at `z = w.1 * τ + w.2`. -/
private lemma two_pi_I_mul_Psi_eq (w : ℝ × ℝ) (τ : ℍ) :
    (2 * π * I) * Psi w (τ : ℂ) =
      ee ((w.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
        ((2 * π * I * (w.1 : ℂ)) *
            MockTheta.LerchSums.jacobiTheta ((w.1 : ℂ) * (τ : ℂ) + (w.2 : ℂ)) (τ : ℂ) +
          deriv (fun z : ℂ ↦ MockTheta.LerchSums.jacobiTheta z (τ : ℂ))
            ((w.1 : ℂ) * (τ : ℂ) + (w.2 : ℂ))) := by
  set z : ℂ := (w.1 : ℂ) * (τ : ℂ) + (w.2 : ℂ)
  set pref : ℂ := ee ((w.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ))
  have hfac : ∀ n : ℤ,
      cexp (π * I * (((n : ℝ) + (w.1 + 1 / 2) : ℝ) : ℂ) ^ 2 * (τ : ℂ) +
        2 * π * I * (((n : ℝ) + (w.1 + 1 / 2) : ℝ) : ℂ) * ((w.2 + 1 / 2 : ℝ) : ℂ)) =
      pref * MockTheta.LerchSums.jacobiThetaTerm n z (τ : ℂ) := fun n ↦ by
    simp only [pref, ee, MockTheta.LerchSums.jacobiThetaTerm, z, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : Summable (fun n : ℤ ↦ MockTheta.LerchSums.jacobiThetaTerm n z (τ : ℂ)) :=
    (MockTheta.LerchSums.jacobiTheta_summable (c := |z.im| + 1) (ε := (τ : ℂ).im)
      (by positivity) τ.im_pos (by linarith) le_rfl).of_norm
  have h2 : Summable
      (fun n : ℤ ↦ (2 * π * I * ((n : ℂ) + 1 / 2)) *
        MockTheta.LerchSums.jacobiThetaTerm n z (τ : ℂ)) := by
    have hu := MockTheta.LerchSums.unaryTheta_summable (w.1 + 1 / 2) (w.2 + 1 / 2) τ.im_pos
    have hdiff : Summable (fun n : ℤ ↦
        (2 * π * I) * MockTheta.LerchSums.unaryThetaTerm (w.1 + 1 / 2) (w.2 + 1 / 2) n (τ : ℂ) -
        (2 * π * I * (w.1 : ℂ)) * (pref * MockTheta.LerchSums.jacobiThetaTerm n z (τ : ℂ))) :=
      (hu.of_norm.mul_left _).sub ((h1.mul_left _).mul_left _)
    have hpref_ne : pref ≠ 0 := Complex.exp_ne_zero _
    have hmul := hdiff.mul_left pref⁻¹
    refine hmul.congr fun n ↦ ?_
    simp only [MockTheta.LerchSums.unaryThetaTerm, hfac n]
    field_simp [hpref_ne]; push_cast; ring
  rw [deriv_jacobiTheta_eq_tsum z (τ : ℂ) τ.im_pos]
  unfold Psi MockTheta.LerchSums.unaryTheta MockTheta.LerchSums.jacobiTheta
  rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.mul_left _).tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [MockTheta.LerchSums.unaryThetaTerm, hfac n]
  push_cast; ring

private lemma hasDerivAt_comp_div (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s z : ℂ) :
    HasDerivAt (fun u : ℂ ↦ f (u / s)) (deriv f (z / s) * (1 / s)) z := by
  have hd : HasDerivAt f (deriv f (z / s)) (z / s) := (hf (z / s)).hasDerivAt
  have hdiv : HasDerivAt (fun u : ℂ ↦ u / s) (1 / s) z := by
    simpa using (hasDerivAt_id z).div_const s
  exact hd.comp z hdiv

/-- **Lemma 12.2.1** (`p14:lem:derivlaw`). For `γ ∈ SL(2, ℤ)`, `w = (δ₁, ε₁) ∈ ℝ²`, and
`(δ, ε) = w γ`,
`Ψ(w; γ • τ) = ω(γ) (c τ + d)^{3/2} e(½ C₀(γ, w) + δ₁(ε₁ + ½) - δ(ε + ½)) Ψ(w γ; τ)`. -/
theorem derivative_law (γ : SL(2, ℤ)) (w : ℝ × ℝ) (τ : ℍ) :
    let w' : ℝ × ℝ := rowMulSL w γ
    Psi w ((γ • τ : ℍ) : ℂ) =
      omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 *
        ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
        Psi w' (τ : ℂ) := by
  dsimp only
  set w' : ℝ × ℝ := rowMulSL w γ
  set s : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
  set z : ℂ := (w'.1 : ℂ) * (τ : ℂ) + (w'.2 : ℂ)
  have hs_ne : s ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hact : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s := by
    simpa [s] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  have harg : (w.1 : ℂ) * ((γ • τ : ℍ) : ℂ) + (w.2 : ℂ) = z / s := by
    rw [hact]; field_simp [hs_ne]; simp only [z, w', rowMulSL, s]; push_cast; ring
  have hspec_all : ∀ u : ℂ,
      MockTheta.LerchSums.jacobiTheta (u / s) ((γ • τ : ℍ) : ℂ) =
        omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * u ^ 2 / s) *
          MockTheta.LerchSums.jacobiTheta u (τ : ℂ) := fun u ↦ by
    rw [hact]
    exact (Classical.choose_spec (MockTheta.LerchSums.jacobiTheta_modular_multiplier γ)).1 u (τ : ℂ) τ.im_pos
  -- Differentiate `hspec_all` at `u = z`
  have hL : HasDerivAt
      (fun u : ℂ ↦ MockTheta.LerchSums.jacobiTheta (u / s) ((γ • τ : ℍ) : ℂ))
      (deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ)) (z / s) * (1 / s)) z :=
    hasDerivAt_comp_div (fun v ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ))
      (MockTheta.LerchSums.jacobiTheta_differentiable_z ((γ • τ : ℍ) : ℂ) (γ • τ).im_pos) s z
  have hR : HasDerivAt
      (fun u : ℂ ↦ omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * u ^ 2 / s) *
        MockTheta.LerchSums.jacobiTheta u (τ : ℂ))
      (omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        ((2 * π * I * (γ 1 0 : ℂ) * z / s) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
          deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z)) z := by
    have hexp_in : HasDerivAt (fun u : ℂ ↦ π * I * (γ 1 0 : ℂ) * u ^ 2 / s)
        (2 * π * I * (γ 1 0 : ℂ) * z / s) z := by
      have hsq : HasDerivAt (fun u : ℂ ↦ u ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hm := (hsq.const_mul (π * I * (γ 1 0 : ℂ))).div_const s
      convert hm using 1; ring
    have hexp := hexp_in.cexp
    have hth := (MockTheta.LerchSums.jacobiTheta_differentiable_z (τ : ℂ) τ.im_pos z).hasDerivAt
    have hprod := (hexp.fun_mul hth).const_mul (omegaMult γ * sqrtBranch s)
    convert hprod using 1
    · funext u; ring
    · ring
  have hderiv_eq :
      deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ)) (z / s) * (1 / s) =
      omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        ((2 * π * I * (γ 1 0 : ℂ) * z / s) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
          deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z) := by
    have heq : (fun u : ℂ ↦ MockTheta.LerchSums.jacobiTheta (u / s) ((γ • τ : ℍ) : ℂ)) =
        (fun u : ℂ ↦ omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * u ^ 2 / s) *
          MockTheta.LerchSums.jacobiTheta u (τ : ℂ)) := funext hspec_all
    rw [heq] at hL
    exact hL.unique hR
  have hderiv_s :
      deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ)) (z / s) =
      omegaMult γ * sqrtBranch s ^ 3 * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        ((2 * π * I * (γ 1 0 : ℂ) * z / s) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
          deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z) := by
    have hsq : sqrtBranch s ^ 3 = sqrtBranch s * s := by
      rw [pow_succ, MockTheta.LerchSums.sqrtBranch_sq, mul_comm]
    have hmul := congrArg (· * s) hderiv_eq
    have hL' : deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ)) (z / s) * (1 / s) * s =
        deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v ((γ • τ : ℍ) : ℂ)) (z / s) := by
      field_simp [hs_ne]
    rw [hL'] at hmul
    rw [hmul, hsq]; ring
  -- Combine via `two_pi_I_mul_Psi_eq`
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  have hlin : (w.1 : ℂ) + (γ 1 0 : ℂ) * z = (w'.1 : ℂ) * s := by
    simp only [z, s, w', rowMulSL]; push_cast
    linear_combination -(w.1 : ℂ) * hdet
  have hquad : (w.1 : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) / 2 + (γ 1 0 : ℂ) * z ^ 2 / (2 * s) -
      (w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 = ((C0 γ w / 2 : ℝ) : ℂ) := by
    rw [hact]; field_simp [hs_ne]; simp only [z, s, w', rowMulSL, C0]; push_cast
    linear_combination -((γ 0 0 : ℂ) * (w.1 : ℂ) ^ 2 * (τ : ℂ) + (γ 0 1 : ℂ) * (w.1 : ℂ) ^ 2) * hdet
  have hexp_eq :
      ee ((w.1 : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
        cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) =
      ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
        ee ((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) := by
    have hcexp : cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) = ee ((γ 1 0 : ℂ) * z ^ 2 / (2 * s)) := by
      simp only [ee]; congr 1; field_simp [hs_ne]
    rw [hcexp]; simp only [ee, ← Complex.exp_add]; congr 1
    push_cast at hquad ⊢
    linear_combination 2 * π * I * hquad
  apply mul_left_cancel₀ h2pi_ne
  rw [two_pi_I_mul_Psi_eq w (γ • τ), harg, hspec_all z, hderiv_s]
  have hsq : sqrtBranch s ^ 3 = sqrtBranch s * s := by
    rw [pow_succ, MockTheta.LerchSums.sqrtBranch_sq, mul_comm]
  have hcomb :
      (2 * π * I * (w.1 : ℂ)) * (omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
          MockTheta.LerchSums.jacobiTheta z (τ : ℂ)) +
        omegaMult γ * sqrtBranch s ^ 3 * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
          ((2 * π * I * (γ 1 0 : ℂ) * z / s) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
            deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z) =
      omegaMult γ * sqrtBranch s ^ 3 * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        ((2 * π * I * (w'.1 : ℂ)) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
          deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z) := by
    rw [hsq]
    have hinner : (w.1 : ℂ) + s * ((γ 1 0 : ℂ) * z / s) = s * (w'.1 : ℂ) := by
      field_simp [hs_ne]; linear_combination hlin
    linear_combination
      (2 * π * I * omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        MockTheta.LerchSums.jacobiTheta z (τ : ℂ)) * hinner
  rw [hcomb]
  have hPsi' := two_pi_I_mul_Psi_eq w' τ
  calc
    ee ((w.1 : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
        (omegaMult γ * sqrtBranch s ^ 3 * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
          ((2 * π * I * (w'.1 : ℂ)) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
            deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z))
        = omegaMult γ * sqrtBranch s ^ 3 *
            (ee ((w.1 : ℂ) ^ 2 * ((γ • τ : ℍ) : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
              cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s)) *
            ((2 * π * I * (w'.1 : ℂ)) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
              deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z) := by ring
    _ = omegaMult γ * sqrtBranch s ^ 3 *
          ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
          (ee ((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
            ((2 * π * I * (w'.1 : ℂ)) * MockTheta.LerchSums.jacobiTheta z (τ : ℂ) +
              deriv (fun v : ℂ ↦ MockTheta.LerchSums.jacobiTheta v (τ : ℂ)) z)) := by
        rw [hexp_eq]; ring
    _ = omegaMult γ * sqrtBranch s ^ 3 *
          ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
          ((2 * π * I) * Psi w' (τ : ℂ)) := by rw [← hPsi']
    _ = (2 * π * I) * (omegaMult γ * sqrtBranch s ^ 3 *
          ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
          Psi w' (τ : ℂ)) := by ring

/-- **Lemma 12.2.2** (`p14:lem:phasezero`). For `N, t ≥ 1`, `γ ∈ Γ(2 N² t)`, and `w ∈ (1/N ℤ)²`,
`(m, n) = w γ - w ∈ (2 N t ℤ)²` and the combined phase `κ` is an integer. -/
theorem phase_principal {N t : ℕ} (hN : 0 < N) (ht : 0 < t)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    let w' : ℝ × ℝ := rowMulSL w γ
    ∃ m n : ℤ,
      w'.1 - w.1 = (m : ℝ) ∧
      w'.2 - w.2 = (n : ℝ) ∧
      ((2 * N * t : ℤ) ∣ m) ∧
      ((2 * N * t : ℤ) ∣ n) ∧
      ∃ κ : ℤ,
        C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) =
          (κ : ℝ) :=
  MockTheta.FifthOrderVector.Theta.phase_integral hN ht hγ μ μ'

/-- Integer translation law for `Psi`: `Ψ(w + (m, n); τ) = e(n (δ + 1/2)) Ψ(w; τ)`. -/
private lemma Psi_heisenberg (m n : ℤ) (w : ℝ × ℝ) (τ : ℍ) :
    Psi (w.1 + (m : ℝ), w.2 + (n : ℝ)) (τ : ℂ) =
      ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) * Psi w (τ : ℂ) := by
  unfold Psi
  have hshiftL : ∀ (a b : ℝ) (k : ℤ),
      unaryTheta (a + (k : ℝ)) b (τ : ℂ) = unaryTheta a b (τ : ℂ) := by
    intro a b k
    induction k using Int.induction_on with
    | zero => simp
    | succ j ih =>
      have h : a + (((j : ℤ) + 1 : ℤ) : ℝ) = (a + ((j : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h, MockTheta.LerchSums.unaryTheta_add_one_left _ _ τ.im_pos, ih]
    | pred j ih =>
      have h1 := MockTheta.LerchSums.unaryTheta_add_one_left (a - (j : ℝ) - 1) b τ.im_pos
      have h2 : a - (j : ℝ) - 1 + 1 = a - (j : ℝ) := by ring
      rw [h2] at h1
      have h3 : a + ((-(j : ℤ) - 1 : ℤ) : ℝ) = a - (j : ℝ) - 1 := by push_cast; ring
      have h4 : a + ((-(j : ℤ) : ℤ) : ℝ) = a - (j : ℝ) := by push_cast; ring
      rw [h3, ← h1, ← h4, ih]
  have hshiftR : ∀ (a b : ℝ) (k : ℤ),
      unaryTheta a (b + (k : ℝ)) (τ : ℂ) = ee ((k : ℂ) * (a : ℂ)) * unaryTheta a b (τ : ℂ) := by
    intro a b k
    induction k using Int.induction_on with
    | zero => simp [ee]
    | succ j ih =>
      have h : b + (((j : ℤ) + 1 : ℤ) : ℝ) = (b + ((j : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h, MockTheta.LerchSums.unaryTheta_add_one_right _ _ τ.im_pos, ih, ← mul_assoc]
      simp only [ee, ← Complex.exp_add]; congr 2; push_cast; ring
    | pred j ih =>
      have h1 := MockTheta.LerchSums.unaryTheta_add_one_right a (b - (j : ℝ) - 1) τ.im_pos
      have h2 : b - (j : ℝ) - 1 + 1 = b - (j : ℝ) := by ring
      rw [h2] at h1
      have h3 : b + ((-(j : ℤ) - 1 : ℤ) : ℝ) = b - (j : ℝ) - 1 := by push_cast; ring
      have h4 : b + ((-(j : ℤ) : ℤ) : ℝ) = b - (j : ℝ) := by push_cast; ring
      have hmul := congrArg (fun x ↦ cexp (-(2 * π * I * (a : ℂ))) * x) h1
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
      rw [h3, ← hmul, ← h4, ih, ← mul_assoc]
      simp only [ee, ← Complex.exp_add]; congr 2; push_cast; ring
  have h1 : w.1 + (m : ℝ) + 1 / 2 = (w.1 + 1 / 2) + (m : ℝ) := by ring
  have h2 : w.2 + (n : ℝ) + 1 / 2 = (w.2 + 1 / 2) + (n : ℝ) := by ring
  rw [h1, hshiftL, h2, hshiftR]
  congr 2; push_cast; ring

/-- **Corollary 12.2.3** (`p14:cor:derivprincipal`). For `N, t ≥ 1`, `γ ∈ Γ(2 N² t)`, and
`w ∈ (1/N ℤ)²`, `Ψ(w; γ • τ) = ω(γ) (c τ + d)^{3/2} Ψ(w; τ)`. -/
theorem derivative_principal {N t : ℕ} (hN : 0 < N) (ht : 0 < t)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) (τ : ℍ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    Psi w ((γ • τ : ℍ) : ℂ) =
      omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 * Psi w (τ : ℂ) := by
  dsimp only
  set w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
  obtain ⟨m, n, hm, hn, _, _, κ, hκ⟩ := phase_principal hN ht hγ μ μ'
  have hw'_eq : rowMulSL w γ = (w.1 + (m : ℝ), w.2 + (n : ℝ)) := by
    ext <;> dsimp only <;> linarith
  rw [derivative_law γ w τ]
  rw [hw'_eq, Psi_heisenberg m n w τ, ← hw'_eq]
  have hphase :
      ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
        ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) = 1 := by
    simp only [ee, ← Complex.exp_add]
    have harg : 2 * π * I * (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) +
        2 * π * I * (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) =
        (κ : ℂ) * (2 * π * I) := by
      have hκC : ((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) =
          (κ : ℂ) := by
        simpa only [Complex.ofReal_intCast] using congrArg ((↑) : ℝ → ℂ) hκ
      push_cast at hκC ⊢; linear_combination 2 * π * I * hκC
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I κ
  calc
    omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 *
        ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
            (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
        (ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) * Psi w (τ : ℂ))
        = omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 *
            (ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
                (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
              ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ)) * Psi w (τ : ℂ) := by ring
    _ = _ := by rw [hphase, mul_one]

/-- For `M > 0`, `Θ_{0,0}(M i) = ∑_{n : ℤ} e^{-π M n²}` has real part `≥ 1`, hence is nonzero. -/
private lemma thetaChar_zero_scaled_I_ne_zero {M : ℕ} (hM : 0 < M) :
    thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ)) ≠ 0 := by
  intro h0
  have hterm : ∀ n : ℤ,
      ee ((((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * ((M : ℂ) * (UpperHalfPlane.I : ℂ)) / 2 +
          (((n : ℝ) + 0 : ℝ) : ℂ) * 0) =
        ((Real.exp (-π * (M : ℝ) * (n : ℝ) ^ 2) : ℝ) : ℂ) := fun n ↦ by
    simp only [ee, Complex.ofReal_exp, UpperHalfPlane.coe_I]
    congr 1
    have hI2 : I ^ 2 = -1 := I_sq
    push_cast; linear_combination π * (M : ℂ) * (n : ℂ) ^ 2 * hI2
  have hsumm : Summable (fun n : ℤ ↦ Real.exp (-π * (M : ℝ) * (n : ℝ) ^ 2)) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hr : Real.exp (-(π * (M : ℝ))) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hr
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith
      simp only [Int.cast_natCast]; nlinarith [mul_pos Real.pi_pos hMpos]
    · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq]; nlinarith [mul_pos Real.pi_pos hMpos]
  have hre : (thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ))).re =
      ∑' n : ℤ, Real.exp (-π * (M : ℝ) * (n : ℝ) ^ 2) := by
    unfold thetaChar
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hge : (1 : ℝ) ≤ ∑' n : ℤ, Real.exp (-π * (M : ℝ) * (n : ℝ) ^ 2) := by
    have h1 := hsumm.le_tsum (0 : ℤ) (fun n _ ↦ (Real.exp_pos _).le)
    simpa using h1
  have hre0 : (thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ))).re = 0 := by rw [h0]; simp
  linarith

/-- **Lemma 12.2.4** (`p14:lem:omegaM`). For even `N > 0`, `M ≥ 1`, `γ ∈ Γ(2 N² M)`, and
`γ_M = !![a, M b; c / M, d] ∈ SL(2, ℤ)`, `ω(γ_M) = ν_θ(γ)`. -/
theorem omega_scaled_eq_nu_theta {N M : ℕ} (hNpos : 0 < N) (hNeven : Even N) (hM : 0 < M)
    {γ γM : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M))
    (ha : γM 0 0 = γ 0 0) (hb : γM 0 1 = (M : ℤ) * γ 0 1)
    (hc : (M : ℤ) * γM 1 0 = γ 1 0) (hd : γM 1 1 = γ 1 1) :
    omegaMult γM = nuTheta γ := by
  obtain ⟨K, hK⟩ := hNeven
  have hN2K : N = 2 * K := by omega
  let m : MockTheta.FifthOrderVector.Theta.ThetaMonomial :=
    { N := N
      hN_pos := hNpos
      hN_even := ⟨K, hK⟩
      k := 1
      M := fun _ ↦ M
      hM_pos := fun _ ↦ hM
      e := fun _ ↦ 1
      he_sum := by simp
      a := fun _ ↦ 0
      b := fun _ ↦ 0
      h_nonzero := fun _ h ↦ by omega }
  have hm_lcm : m.scaleLcm = M := by
    unfold MockTheta.FifthOrderVector.Theta.ThetaMonomial.scaleLcm
    simp [m]
  have hmon := MockTheta.FifthOrderVector.Theta.monomial_principal m
    (by simpa [m, hm_lcm] using hγ) UpperHalfPlane.I
  have hmeval : ∀ τ : ℍ, m.eval τ = thetaChar 0 0 ((M : ℂ) * (τ : ℂ)) := fun τ ↦ by
    simp [MockTheta.FifthOrderVector.Theta.ThetaMonomial.eval, m]
  rw [hmeval, hmeval] at hmon
  have hγ1 : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M * 1) := by simpa using hγ
  obtain ⟨γM', _, ha', hb', hc', hd', hsc⟩ :=
    MockTheta.FifthOrderVector.Theta.law_scaled hM hNpos (t := 1) (by norm_num) hγ1
      (-(K : ℤ)) (-(K : ℤ)) UpperHalfPlane.I
  have hzeroR : ((-(K : ℤ) : ℤ) : ℝ) / (N : ℝ) + 1 / 2 = 0 := by
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hN2Kr : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hN2K
    push_cast; field_simp [hNr]; rw [hN2Kr]; ring
  rw [hzeroR] at hsc
  simp only [Complex.ofReal_zero] at hsc
  have hγM_eq : γM' = γM := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha'.trans ha.symm
    · exact hb'.trans hb.symm
    · have hMne : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
      exact mul_left_cancel₀ hMne (hc'.trans hc.symm)
    · exact hd'.trans hd.symm
  rw [hγM_eq] at hsc
  have hcmp :
      omegaMult γM * (sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) *
        thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ))) =
      nuTheta γ * (sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) *
        thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ))) := by
    linear_combination hmon - hsc
  have hne : sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) *
      thetaChar 0 0 ((M : ℂ) * (UpperHalfPlane.I : ℂ)) ≠ 0 :=
    mul_ne_zero
      (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ UpperHalfPlane.I))
      (thetaChar_zero_scaled_I_ne_zero hM)
  exact mul_right_cancel₀ hne hcmp

/-- **Theorem 12.2.5** (`p14:thm:gprincipal`). For even `N > 0`, `M ≥ 1`, and
`x = (α, β) ∈ (1/N ℤ)²` (so `x - (1/2, 1/2) ∈ (1/N ℤ)²`), every `γ ∈ Γ(2 N² M)` satisfies
`g_{α, β}(M (γ • τ)) = ν_θ(γ) (c τ + d)^{3/2} g_{α, β}(M τ)`, and every finite `ℂ`-linear
combination of such `g_x(M ·)` satisfies `G |_{3/2} γ = ν_θ(γ) G` on `Γ(2 N² M)`. -/
theorem unary_principal {N M : ℕ} (hNpos : 0 < N) (hNeven : Even N) (hM : 0 < M) :
    (∀ (μ μ' : ℤ) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M) →
      ∀ τ : ℍ,
        unaryTheta ((μ : ℝ) / N) ((μ' : ℝ) / N) ((M : ℂ) * ((γ • τ : ℍ) : ℂ)) =
          nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 *
            unaryTheta ((μ : ℝ) / N) ((μ' : ℝ) / N) ((M : ℂ) * (τ : ℂ))) ∧
    (∀ {r : ℕ} (c : Fin r → ℂ) (μ μ' : Fin r → ℤ),
      let G : ℍ → ℂ := fun τ ↦
        ∑ i : Fin r, c i * unaryTheta ((μ i : ℝ) / N) ((μ' i : ℝ) / N) ((M : ℂ) * (τ : ℂ))
      ∀ γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M), ∀ τ : ℍ,
        slashThreeHalves G γ τ = nuTheta γ * G τ) := by
  have h1 : ∀ (μ μ' : ℤ) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M) →
      ∀ τ : ℍ,
        unaryTheta ((μ : ℝ) / N) ((μ' : ℝ) / N) ((M : ℂ) * ((γ • τ : ℍ) : ℂ)) =
          nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3 *
            unaryTheta ((μ : ℝ) / N) ((μ' : ℝ) / N) ((M : ℂ) * (τ : ℂ)) := by
    intro μ μ' γ hγ τ
    obtain ⟨K, hK⟩ := hNeven
    have hN2K : N = 2 * K := by omega
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hN2Kr : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hN2K
    have hshift : ∀ a : ℤ, ((a - (K : ℤ) : ℤ) : ℝ) / (N : ℝ) + 1 / 2 = (a : ℝ) / (N : ℝ) := by
      intro a; push_cast; field_simp [hNr]; rw [hN2Kr]; ring
    have hγ1 : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M * 1) := by simpa using hγ
    obtain ⟨γM, hγM_mem, ha, hb, hc, hd, _⟩ :=
      MockTheta.FifthOrderVector.Theta.law_scaled hM hNpos (t := 1) (by norm_num) hγ1 0 0 τ
    let τM : ℍ := scaleUHP M hM τ
    have hact : ((γM • τM : ℍ) : ℂ) = (M : ℂ) * ((γ • τ : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      have haC : (γM 0 0 : ℂ) = (γ 0 0 : ℂ) := by exact_mod_cast ha
      have hbC : (γM 0 1 : ℂ) = (M : ℂ) * (γ 0 1 : ℂ) := by exact_mod_cast hb
      have hcC : (γ 1 0 : ℂ) = (M : ℂ) * (γM 1 0 : ℂ) := by exact_mod_cast hc.symm
      have hdC : (γM 1 1 : ℂ) = (γ 1 1 : ℂ) := by exact_mod_cast hd
      change ((γM 0 0 : ℂ) * ((M : ℂ) * (τ : ℂ)) + (γM 0 1 : ℂ)) /
          ((γM 1 0 : ℂ) * ((M : ℂ) * (τ : ℂ)) + (γM 1 1 : ℂ)) =
        (M : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))
      rw [haC, hbC, hcC, hdC]; ring
    have hden : (γM 1 0 : ℂ) * (τM : ℂ) + (γM 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      have hcC : (γ 1 0 : ℂ) = (M : ℂ) * (γM 1 0 : ℂ) := by exact_mod_cast hc.symm
      have hdC : (γM 1 1 : ℂ) = (γ 1 1 : ℂ) := by exact_mod_cast hd
      change (γM 1 0 : ℂ) * ((M : ℂ) * (τ : ℂ)) + (γM 1 1 : ℂ) = _
      rw [hcC, hdC]; ring
    have hdp := derivative_principal hNpos (t := 1) (by norm_num) hγM_mem (μ - K) (μ' - K) τM
    dsimp only [Psi] at hdp
    rw [hshift μ, hshift μ', hact, hden,
      omega_scaled_eq_nu_theta hNpos ⟨K, hK⟩ hM hγ ha hb hc hd] at hdp
    simpa [τM, scaleUHP] using hdp
  refine ⟨h1, ?_⟩
  intro r c μ μ' G γ hγ τ
  unfold slashThreeHalves
  dsimp only [G]
  have hs_ne : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  have hsum :
      ∑ i : Fin r, c i * unaryTheta ((μ i : ℝ) / N) ((μ' i : ℝ) / N) ((M : ℂ) * ((γ • τ : ℍ) : ℂ)) =
        (nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ 3) *
          ∑ i : Fin r, c i * unaryTheta ((μ i : ℝ) / N) ((μ' i : ℝ) / N) ((M : ℂ) * (τ : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1 (μ i) (μ' i) γ hγ τ]; ring
  rw [hsum]
  field_simp [hs_ne]

end MockTheta.ThirdSeventhVectors.Theta

namespace MockTheta.ThirdSeventhVectors

open MockTheta.ThirdSeventhVectors.Theta

/-! ### Rows 12.3.1, 12.3.2, 12.3.4, 12.3.5: Duality, Vandermonde independence, leading term -/

/-- Weight-`1/2` slash on functions `ℂ → ℂ` (used for differentiating `u | γ` on `ℍ`). -/
noncomputable def slashHalfC (u : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  (sqrtBranch ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)))⁻¹ *
    u (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)))

private lemma wirtingerUBar_comp_holo {u φ : ℂ → ℂ} {z φ' : ℂ}
    (hu : DifferentiableAt ℝ u (φ z)) (hφ : HasDerivAt φ φ' z) :
    MockTheta.LerchSums.wirtingerUBar (fun w ↦ u (φ w)) z =
      conj φ' * MockTheta.LerchSums.wirtingerUBar u (φ z) := by
  have hφR : HasFDerivAt φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) φ').restrictScalars ℝ) z :=
    hφ.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (u ∘ φ)
      ((fderiv ℝ u (φ z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) φ').restrictScalars ℝ)) z :=
    hu.hasFDerivAt.comp z hφR
  have hfderiv : fderiv ℝ (fun w ↦ u (φ w)) z =
      (fderiv ℝ u (φ z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) φ').restrictScalars ℝ) :=
    hcomp.fderiv
  unfold MockTheta.LerchSums.wirtingerUBar
  rw [hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul]
  rw [MockTheta.LerchSums.realLinear_apply (fderiv ℝ u (φ z)) φ',
    MockTheta.LerchSums.realLinear_apply (fderiv ℝ u (φ z)) (I * φ')]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  have hconj : conj φ' = (φ'.re : ℂ) - (φ'.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hconj]
  push_cast
  linear_combination ((φ'.im : ℂ) * fderiv ℝ u (φ z) I / 2) * I_sq

private lemma wirtingerUBar_holo_mul {P G : ℂ → ℂ} {z : ℂ}
    (hP : DifferentiableAt ℂ P z) (hG : DifferentiableAt ℝ G z) :
    MockTheta.LerchSums.wirtingerUBar (fun w ↦ P w * G w) z =
      P z * MockTheta.LerchSums.wirtingerUBar G z := by
  have hPR : DifferentiableAt ℝ P z := hP.restrictScalars ℝ
  have hprod : HasFDerivAt (fun w ↦ P w * G w)
      (P z • fderiv ℝ G z + G z • fderiv ℝ P z) z :=
    hPR.hasFDerivAt.mul hG.hasFDerivAt
  have hPI : fderiv ℝ P z I = I * fderiv ℝ P z 1 := by
    rw [hP.fderiv_restrictScalars ℝ]; simp
  unfold MockTheta.LerchSums.wirtingerUBar
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hPI]
  linear_combination (G z * fderiv ℝ P z 1 / 2) * I_sq

private lemma differentiableAt_inv_sqrtBranch_j (γ : SL(2, ℤ)) (τ : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (sqrtBranch ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))⁻¹) (τ : ℂ) := by
  by_cases hc : γ 1 0 = 0
  · have hconst : (fun w : ℂ ↦ (sqrtBranch ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))⁻¹) =
        fun _ ↦ (sqrtBranch (γ 1 1 : ℂ))⁻¹ := by
      funext w; simp [hc]
    rw [hconst]; exact differentiableAt_const _
  · set s : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    have hslit : s ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      have him : s.im = (γ 1 0 : ℝ) * (τ : ℂ).im := by simp [s]
      rw [him]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_pos.ne'
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (τ : ℂ) := by
      fun_prop
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) (τ : ℂ) :=
      hlin.clog hslit
    have hexp : DifferentiableAt ℂ
        (fun w : ℂ ↦ cexp (Complex.log ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) / 2)) (τ : ℂ) :=
      (hlog.div_const 2).cexp
    have hsqrt_ev : (fun w : ℂ ↦ sqrtBranch ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) =ᶠ[nhds (τ : ℂ)]
        (fun w : ℂ ↦ cexp (Complex.log ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) / 2)) := by
      have hne_ev : ∀ᶠ w in nhds (τ : ℂ), (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) ≠ 0 :=
        hlin.continuousAt.eventually_ne (MockTheta.LerchSums.j_ne_zero γ τ)
      filter_upwards [hne_ev] with w hw
      exact MockTheta.LerchSums.sqrtBranch_eq_exp hw
    have hsqrt : DifferentiableAt ℂ
        (fun w : ℂ ↦ sqrtBranch ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) (τ : ℂ) :=
      hexp.congr_of_eventuallyEq hsqrt_ev
    exact hsqrt.inv (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ))

/-- **Lemma 12.3.1** (`p14:lem:xislash`). For a smooth function `u` on `ℍ` and `γ ∈ SL(2, ℤ)`,
`ξ_{1/2}(u | γ) = (ξ_{1/2} u) |_{3/2} γ`; and for a constant matrix `R` and smooth vector `u`,
`ξ_{1/2}(R u) = R̄ (ξ_{1/2} u)`. -/
theorem xi_slash :
    (∀ (u : ℂ → ℂ), ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im} →
      ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        xiHalf (slashHalfC u γ) (τ : ℂ) =
          slashThreeHalves (fun w : ℍ ↦ xiHalf u (w : ℂ)) γ τ) ∧
    (∀ {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ) (u : ℂ → Fin r → ℂ),
      (∀ j : Fin r, ContDiffOn ℝ ∞ (fun z ↦ u z j) {z : ℂ | 0 < z.im}) →
      ∀ (τ : ℍ) (j : Fin r),
        xiHalf (fun z ↦ (R *ᵥ u z) j) (τ : ℂ) =
          (R.map star *ᵥ fun k ↦ xiHalf (fun z ↦ u z k) (τ : ℂ)) j) := by
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  constructor
  · intro u hu γ τ
    set s : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    have hs_ne : s ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
    have hsq_ne : sqrtBranch s ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero hs_ne
    let φ : ℂ → ℂ := fun w ↦ ((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))
    have hφ_eq : φ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) :=
      (UpperHalfPlane.coe_specialLinearGroup_apply γ τ).symm
    have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
    have hφ_deriv : HasDerivAt φ (1 / s ^ 2) (τ : ℂ) := by
      have hnum : HasDerivAt (fun w : ℂ ↦ (γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) (γ 0 0 : ℂ) (τ : ℂ) := by
        simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
      have hden : HasDerivAt (fun w : ℂ ↦ (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) (τ : ℂ) := by
        simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
      have hq := hnum.div hden hs_ne
      refine hq.congr_deriv ?_
      change ((γ 0 0 : ℂ) * s - ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) * (γ 1 0 : ℂ)) / s ^ 2 =
        1 / s ^ 2
      congr 1; simp only [s]; linear_combination hdet
    have hu_diff : DifferentiableAt ℝ u (φ (τ : ℂ)) := by
      rw [hφ_eq]
      exact (hu.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (γ • τ).im_pos)
    have hG_diff : DifferentiableAt ℝ (fun w ↦ u (φ w)) (τ : ℂ) :=
      hu_diff.comp (τ : ℂ) (hφ_deriv.differentiableAt.restrictScalars ℝ)
    have hP_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ (sqrtBranch ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))⁻¹) (τ : ℂ) :=
      differentiableAt_inv_sqrtBranch_j γ τ
    have hwbar : MockTheta.LerchSums.wirtingerUBar (slashHalfC u γ) (τ : ℂ) =
        (sqrtBranch s)⁻¹ * conj (1 / s ^ 2) * MockTheta.LerchSums.wirtingerUBar u ((γ • τ : ℍ) : ℂ) := by
      unfold slashHalfC
      rw [wirtingerUBar_holo_mul hP_diff hG_diff, wirtingerUBar_comp_holo hu_diff hφ_deriv, hφ_eq]
      ring
    -- Imaginary part scaling: `Im (γ • τ) = Im τ / ‖s‖²`
    have him_smul : ((γ • τ : ℍ) : ℂ).im = (τ : ℂ).im / ‖s‖ ^ 2 := by
      rw [← hφ_eq]
      simp only [φ, Complex.div_im, Complex.normSq_eq_norm_sq]
      have hdetR : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
        have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
      have hnum : ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)).im * s.re -
          ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)).re * s.im = (τ : ℂ).im := by
        simp only [s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
        linear_combination (τ : ℂ).im * hdetR
      rw [← sub_div, hnum]
    have hsqrt_im : (Real.sqrt (τ : ℂ).im : ℂ) =
        (‖s‖ : ℂ) * (Real.sqrt ((γ • τ : ℍ) : ℂ).im : ℂ) := by
      have hτ_im : (0 : ℝ) ≤ (τ : ℂ).im := τ.im_pos.le
      have hR : Real.sqrt (τ : ℂ).im = ‖s‖ * Real.sqrt ((γ • τ : ℍ) : ℂ).im := by
        rw [him_smul, Real.sqrt_div hτ_im, Real.sqrt_sq (norm_nonneg s)]
        field_simp [norm_ne_zero_iff.mpr hs_ne]
      exact_mod_cast hR
    have hnorm_s : (‖s‖ : ℂ) = sqrtBranch s * conj (sqrtBranch s) := by
      have h1 : ‖s‖ = ‖sqrtBranch s‖ ^ 2 := by
        rw [← norm_pow, MockTheta.LerchSums.sqrtBranch_sq]
      rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold xiHalf slashThreeHalves
    rw [hwbar, map_mul, map_mul, map_inv₀, starRingEnd_self_apply, hsqrt_im, hnorm_s]
    have hinv_s2 : (1 / s ^ 2 : ℂ) = 1 / sqrtBranch s ^ 4 := by
      conv_lhs => rw [← MockTheta.LerchSums.sqrtBranch_sq s]
      ring
    have hconj_ne : conj (sqrtBranch s) ≠ 0 := by simpa using hsq_ne
    change 2 * I * (sqrtBranch s * conj (sqrtBranch s) * (Real.sqrt ((γ • τ : ℍ) : ℂ).im : ℂ)) *
        ((conj (sqrtBranch s))⁻¹ * (1 / s ^ 2) * conj (MockTheta.LerchSums.wirtingerUBar u ((γ • τ : ℍ) : ℂ))) =
      (sqrtBranch s ^ 3)⁻¹ *
        (2 * I * (Real.sqrt ((γ • τ : ℍ) : ℂ).im : ℂ) * conj (MockTheta.LerchSums.wirtingerUBar u ((γ • τ : ℍ) : ℂ)))
    rw [hinv_s2]
    field_simp [hsq_ne, hconj_ne]
  · intro r R u hu τ j
    have hu_diff : ∀ k : Fin r, DifferentiableAt ℝ (fun z ↦ u z k) (τ : ℂ) := fun k ↦
      ((hu k).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds τ.im_pos)
    have hsum_fderiv : HasFDerivAt (fun z : ℂ ↦ ∑ k : Fin r, R j k * u z k)
        (∑ k : Fin r, R j k • fderiv ℝ (fun z ↦ u z k) (τ : ℂ)) (τ : ℂ) := by
      have hterm : ∀ k : Fin r, HasFDerivAt (fun z : ℂ ↦ R j k * u z k)
          (R j k • fderiv ℝ (fun z ↦ u z k) (τ : ℂ)) (τ : ℂ) := fun k ↦
        ((hu_diff k).hasFDerivAt).const_smul (R j k)
      exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hwbar_sum : MockTheta.LerchSums.wirtingerUBar (fun z ↦ (R *ᵥ u z) j) (τ : ℂ) =
        ∑ k : Fin r, R j k * MockTheta.LerchSums.wirtingerUBar (fun z ↦ u z k) (τ : ℂ) := by
      have hmv : (fun z ↦ (R *ᵥ u z) j) = fun z ↦ ∑ k : Fin r, R j k * u z k := by
        funext z; simp [mulVec, dotProduct]
      rw [hmv]
      unfold MockTheta.LerchSums.wirtingerUBar
      rw [hsum_fderiv.fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    unfold xiHalf
    rw [hwbar_sum, map_sum, Finset.mul_sum]
    simp only [mulVec, dotProduct, Matrix.map_apply, map_mul, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Proposition 12.3.2** (`p14:prop:duality`). If a smooth vector `H = (H₁, …, H_r)ᵀ` transforms
under `T` and `S` by invertible matrices `ρ_T, ρ_S`, its shadow `Ĝ = ξ_{1/2} H` has holomorphic
`ℂ`-linearly independent components, and `Ĝ_j |_{3/2} γ = ν_θ(γ) Ĝ_j` on `Γ(L)` with `8 ∣ L`,
then `H | γ = ν_θ(γ) H` for every `γ ∈ Γ(L)`. -/
theorem vector_multiplier_from_shadow {r : ℕ} (H Ghat : ℂ → Fin r → ℂ)
    (hH_smooth : ∀ j : Fin r, ContDiffOn ℝ ∞ (fun z ↦ H z j) {z : ℂ | 0 < z.im})
    (ρT ρS : Matrix (Fin r) (Fin r) ℂ) (hρT : IsUnit ρT.det) (hρS : IsUnit ρS.det)
    (hHT : ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) ModularGroup.T τ = (ρT *ᵥ H (τ : ℂ)) j)
    (hHS : ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) ModularGroup.S τ = (ρS *ᵥ H (τ : ℂ)) j)
    (hxi : ∀ (j : Fin r) (τ : ℍ), xiHalf (fun z ↦ H z j) (τ : ℂ) = Ghat (τ : ℂ) j)
    (hGhat_hol : ∀ j : Fin r, DifferentiableOn ℂ (fun z ↦ Ghat z j) {z : ℂ | 0 < z.im})
    (hGhat_indep : LinearIndependent ℂ (fun j : Fin r ↦ fun τ : ℍ ↦ Ghat (τ : ℂ) j))
    {L : ℕ} (hLpos : 0 < L) (hL8 : 8 ∣ L)
    (hGhat_law : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ (j : Fin r) (τ : ℍ),
      slashThreeHalves (fun w : ℍ ↦ Ghat (w : ℂ) j) γ τ = nuTheta γ * Ghat (τ : ℂ) j) :
    ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = nuTheta γ * H (τ : ℂ) j ∧
      H ((γ • τ : ℍ) : ℂ) j =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * H (τ : ℂ) j := by
  -- Step 1: Every `γ ∈ SL(2, ℤ)` acts on `H` by a constant matrix `R`
  have hrep : ∀ γ : SL(2, ℤ), ∃ R : Matrix (Fin r) (Fin r) ℂ,
      ∀ (j : Fin r) (τ : ℍ), slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = (R *ᵥ H (τ : ℂ)) j := by
    have hword : ∀ w : List (SL(2, ℤ)),
        (∀ g ∈ w, g = ModularGroup.S ∨ g = ModularGroup.T) →
        ∃ R : Matrix (Fin r) (Fin r) ℂ,
          ∀ (j : Fin r) (τ : ℍ),
            slashHalf (fun u : ℍ ↦ H (u : ℂ) j) w.prod τ = (R *ᵥ H (τ : ℂ)) j := by
      intro w
      induction w with
      | nil =>
        intro _
        refine ⟨1, fun j τ ↦ ?_⟩
        unfold slashHalf
        have h1 : sqrtBranch (((1 : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((1 : SL(2, ℤ)) 1 1 : ℂ)) = 1 := by
          have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
          have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
          rw [h10, h11]; simp only [Int.cast_zero, zero_mul, Int.cast_one, zero_add]
          exact MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp) (by ring)
        rw [List.prod_nil, h1, inv_one, one_mul, one_smul, Matrix.one_mulVec]
      | cons g ws ih =>
        intro hmem
        obtain ⟨R', hR'⟩ := ih fun x hx ↦ hmem x (List.mem_cons_of_mem g hx)
        have hg : ∃ Rg : Matrix (Fin r) (Fin r) ℂ,
            ∀ (j : Fin r) (τ : ℍ), slashHalf (fun u : ℍ ↦ H (u : ℂ) j) g τ = (Rg *ᵥ H (τ : ℂ)) j := by
          rcases hmem g List.mem_cons_self with rfl | rfl
          · exact ⟨ρS, hHS⟩
          · exact ⟨ρT, hHT⟩
        obtain ⟨Rg, hRg⟩ := hg
        let κ : ℂ := MockTheta.FifthOrderVector.Theta.kappa g ws.prod
        have hκ_sq : κ * κ = 1 := by
          rcases (MockTheta.FifthOrderVector.Theta.slash_cocycle g ws.prod).1 with h | h <;>
            simp [κ, h]
        refine ⟨κ • (Rg * R'), fun j τ ↦ ?_⟩
        rw [List.prod_cons]
        have hcoc := (MockTheta.FifthOrderVector.Theta.slash_cocycle g ws.prod).2 (fun u : ℍ ↦ H (u : ℂ) j) τ
        have hfun : slashHalf (fun u : ℍ ↦ H (u : ℂ) j) g = fun u : ℍ ↦ (Rg *ᵥ H (u : ℂ)) j :=
          funext (hRg j)
        rw [hfun] at hcoc
        have hlin : slashHalf (fun u : ℍ ↦ (Rg *ᵥ H (u : ℂ)) j) ws.prod τ =
            ((Rg * R') *ᵥ H (τ : ℂ)) j := by
          unfold slashHalf
          simp only [mulVec, dotProduct, Finset.mul_sum]
          have hstep : ∑ k : Fin r, (sqrtBranch ((ws.prod 1 0 : ℂ) * (τ : ℂ) + (ws.prod 1 1 : ℂ)))⁻¹ *
              (Rg j k * H ((ws.prod • τ : ℍ) : ℂ) k) =
              ∑ k : Fin r, Rg j k * slashHalf (fun u : ℍ ↦ H (u : ℂ) k) ws.prod τ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            unfold slashHalf; ring
          rw [hstep]
          simp_rw [hR']
          simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hlin] at hcoc
        have hmul := congrArg (κ * ·) hcoc
        dsimp only [κ] at hmul hκ_sq ⊢
        rw [← mul_assoc, hκ_sq, one_mul] at hmul
        rw [← hmul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    intro γ
    obtain ⟨w, _, hw_mem, hw_prod⟩ := MockTheta.FifthOrderVector.Theta.SL2Z_positive_word γ
    rw [← hw_prod]
    exact hword w hw_mem
  -- Step 2: For `γ ∈ Γ(L)` (`8 ∣ L`), apply `xi_slash` and linear independence of `Ghat`
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro γ hγ j τ
  obtain ⟨R, hR⟩ := hrep γ
  have hR_star : ∀ (i k : Fin r), (R.map star) i k = if k = i then nuTheta γ else 0 := by
    intro i
    have heq_fn : (fun z : ℂ ↦ slashHalfC (fun w ↦ H w i) γ z) =ᶠ[nhds (τ : ℂ)]
        (fun z : ℂ ↦ (R *ᵥ H z) i) := by
      filter_upwards [hU_open.mem_nhds τ.im_pos] with z hz
      let w : ℍ := ⟨z, hz⟩
      have h1 : slashHalfC (fun u ↦ H u i) γ z = slashHalf (fun u : ℍ ↦ H (u : ℂ) i) γ w := by
        unfold slashHalfC slashHalf
        congr 2
        exact (UpperHalfPlane.coe_specialLinearGroup_apply γ w).symm
      rw [h1, hR i w]
    -- Apply `xi_slash` at every `w : ℍ`
    have hxi_eq : ∀ w : ℍ,
        (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i = nuTheta γ * Ghat (w : ℂ) i := by
      intro w
      have hev : (fun z : ℂ ↦ slashHalfC (fun u ↦ H u i) γ z) =ᶠ[nhds (w : ℂ)]
          (fun z : ℂ ↦ (R *ᵥ H z) i) := by
        filter_upwards [hU_open.mem_nhds w.im_pos] with z hz
        let u : ℍ := ⟨z, hz⟩
        have h1 : slashHalfC (fun v ↦ H v i) γ z = slashHalf (fun v : ℍ ↦ H (v : ℂ) i) γ u := by
          unfold slashHalfC slashHalf; congr 2
          exact (UpperHalfPlane.coe_specialLinearGroup_apply γ u).symm
        rw [h1, hR i u]
      have hxi_congr : xiHalf (slashHalfC (fun u ↦ H u i) γ) (w : ℂ) =
          xiHalf (fun z ↦ (R *ᵥ H z) i) (w : ℂ) := by
        unfold xiHalf MockTheta.LerchSums.wirtingerUBar
        rw [hev.fderiv_eq]
      have hL := xi_slash.1 (fun z ↦ H z i) (hH_smooth i) γ w
      have hR' := xi_slash.2 R H hH_smooth w i
      have hL' : slashThreeHalves (fun u : ℍ ↦ xiHalf (fun z ↦ H z i) (u : ℂ)) γ w =
          nuTheta γ * Ghat (w : ℂ) i := by
        have hfn : (fun u : ℍ ↦ xiHalf (fun z ↦ H z i) (u : ℂ)) = fun u : ℍ ↦ Ghat (u : ℂ) i :=
          funext (hxi i)
        rw [hfn, hGhat_law γ hγ i w]
      have hR'' : (R.map star *ᵥ fun k ↦ xiHalf (fun z ↦ H z k) (w : ℂ)) i =
          (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i := by
        simp_rw [hxi]
      rw [← hR'', ← hR', ← hxi_congr, hL, hL']
    have hlin_comb : ∑ k : Fin r,
        ((R.map star) i k - if k = i then nuTheta γ else 0) • (fun w : ℍ ↦ Ghat (w : ℂ) k) = 0 := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsub : ∑ k : Fin r, ((R.map star) i k - if k = i then nuTheta γ else 0) * Ghat (w : ℂ) k =
          (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i - nuTheta γ * Ghat (w : ℂ) i := by
        simp only [sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsub, hxi_eq w, sub_self]
    have hcoeff := (Fintype.linearIndependent_iff.mp hGhat_indep) _ hlin_comb
    intro k
    exact sub_eq_zero.mp (hcoeff k)
  -- Step 3: `nuTheta γ` is real (`±1`) on `Γ(L)` with `8 ∣ L`, so `R = nuTheta γ • 1`
  have hnu_real : star (nuTheta γ) = nuTheta γ := by
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have hL_dvd : (L : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    have h8_dvd : (8 : ℤ) ∣ (γ 1 1 - 1) := dvd_trans (Int.natCast_dvd_natCast.mpr hL8) hL_dvd
    have heps : MockTheta.FifthOrderVector.Theta.epsD (γ 1 1) = 1 := by
      unfold MockTheta.FifthOrderVector.Theta.epsD
      obtain ⟨q, hq⟩ := h8_dvd
      rw [if_pos (by omega)]
    unfold nuTheta
    rw [heps, inv_one, one_mul, Complex.star_def, map_intCast]
  have hR_eq : ∀ (i k : Fin r), R i k = if k = i then nuTheta γ else 0 := by
    intro i k
    have hst := hR_star i k
    rw [Matrix.map_apply] at hst
    have hst2 := congrArg star hst
    rw [star_star] at hst2
    rw [hst2]
    split_ifs <;> simp [hnu_real]
  have hslash : slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = nuTheta γ * H (τ : ℂ) j := by
    rw [hR j τ]
    simp only [mulVec, dotProduct, hR_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  refine ⟨hslash, ?_⟩
  have hsq_ne : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  unfold slashHalf at hslash
  have hmul := congrArg (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * ·) hslash
  dsimp only at hmul
  rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul] at hmul
  rw [hmul]; ring

/-- **Lemma 12.3.4** (`p14:lem:shiftindep`). Nonzero functions `u₁, …, u_r : ℍ → ℂ` with pairwise
distinct translation eigenvalues `u_k(τ + 1) = z_k u_k(τ)` are linearly independent over `ℂ`. -/
theorem linearIndependent_of_translation_eigen {r : ℕ} (u : Fin r → ℍ → ℂ)
    (hu_nz : ∀ k : Fin r, ∃ τ : ℍ, u k τ ≠ 0)
    (z : Fin r → ℂ) (hz_inj : Function.Injective z)
    (hu_shift : ∀ (k : Fin r) (τ : ℍ),
      u k ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ = z k * u k τ) :
    LinearIndependent ℂ u := by
  classical
  have hfin : ∀ (s : Finset (Fin r)) (c : Fin r → ℂ),
      (∀ τ : ℍ, ∑ k ∈ s, c k * u k τ = 0) → ∀ k ∈ s, c k = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ k hk; exact (Finset.notMem_empty k hk).elim
    | @insert a s ha ih =>
      intro c hsum
      have hdiff : ∀ τ : ℍ, ∑ k ∈ s, (c k * (z k - z a)) * u k τ = 0 := by
        intro τ
        let τ1 : ℍ := ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩
        have h1 := hsum τ1
        have h0 := hsum τ
        rw [Finset.sum_insert ha] at h1 h0
        have h1' : c a * z a * u a τ + ∑ k ∈ s, c k * z k * u k τ = 0 := by
          rw [hu_shift a τ] at h1
          have hs : ∑ k ∈ s, c k * u k τ1 = ∑ k ∈ s, c k * z k * u k τ :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hu_shift k τ]; ring
          rw [hs] at h1; linear_combination h1
        have hsub : ∑ k ∈ s, (c k * (z k - z a)) * u k τ =
            (c a * z a * u a τ + ∑ k ∈ s, c k * z k * u k τ) -
              z a * (c a * u a τ + ∑ k ∈ s, c k * u k τ) := by
          rw [mul_add, Finset.mul_sum]
          have : ∑ k ∈ s, (c k * (z k - z a)) * u k τ =
              ∑ k ∈ s, c k * z k * u k τ - ∑ k ∈ s, z a * (c k * u k τ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [this]; ring
        rw [hsub, h1', h0]; ring
      have hcs : ∀ k ∈ s, c k = 0 := by
        intro k hk
        have hmul := ih (fun j ↦ c j * (z j - z a)) hdiff k hk
        have hne : z k - z a ≠ 0 := sub_ne_zero.mpr fun heq ↦ ha (hz_inj heq ▸ hk)
        exact (mul_eq_zero.mp hmul).resolve_right hne
      have hca : c a = 0 := by
        obtain ⟨τ, hτ⟩ := hu_nz a
        have h0 := hsum τ
        rw [Finset.sum_insert ha] at h0
        have hs0 : ∑ k ∈ s, c k * u k τ = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hcs k hk, zero_mul]
        rw [hs0, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hτ
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hca
      · exact hcs k hks
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  refine hfin Finset.univ c (fun τ ↦ ?_) k (Finset.mem_univ k)
  have hτ := congrFun hc τ
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hτ

/-- **Lemma 12.3.5** (`p14:lem:leadingterm`). If `Λ ⊆ λ₀ + ℤ_≥0` is countable with `λ₀ ∈ Λ`,
`c_{λ₀} ≠ 0`, and `∑_{λ ∈ Λ} |c_λ| e^{-2πλ} < ∞`, then `u(τ) = ∑_{λ ∈ Λ} c_λ e(λ τ)` converges
absolutely for `Im τ ≥ 1` and `u(τ) ≠ 0` for `Im τ` sufficiently large (in particular `u ≠ 0`). -/
theorem nonvanishing_of_leading_term (Λ : Set ℝ) (hΛ_cnt : Λ.Countable)
    (c : Λ → ℂ) (l₀ : Λ)
    (hΛ_ge : ∀ l : Λ, ∃ k : ℕ, (l : ℝ) = (l₀ : ℝ) + (k : ℝ))
    (hc0 : c l₀ ≠ 0)
    (hsum : Summable (fun l : Λ ↦ ‖c l‖ * Real.exp (-2 * π * (l : ℝ)))) :
    let u : ℍ → ℂ := fun τ ↦ ∑' l : Λ, c l * ee ((l : ℝ) * (τ : ℂ))
    (∀ τ : ℍ, 1 ≤ (τ : ℂ).im → Summable (fun l : Λ ↦ ‖c l * ee ((l : ℝ) * (τ : ℂ))‖)) ∧
    (∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ τ : ℍ, y₀ ≤ (τ : ℂ).im → u τ ≠ 0) ∧
    (∃ τ : ℍ, u τ ≠ 0) := by
  classical
  dsimp only
  have hnorm_ee : ∀ (r : ℝ) (τ : ℍ),
      ‖ee ((r : ℂ) * (τ : ℂ))‖ = Real.exp (-2 * π * r * (τ : ℂ).im) := fun r τ ↦ by
    simp only [ee, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hterm_norm : ∀ (l : Λ) (τ : ℍ),
      ‖c l * ee ((l : ℝ) * (τ : ℂ))‖ =
        ‖c l‖ * Real.exp (-2 * π * (l : ℝ)) * Real.exp (-2 * π * (l : ℝ) * ((τ : ℂ).im - 1)) := by
    intro l τ
    rw [norm_mul, hnorm_ee (l : ℝ) τ, mul_assoc (‖c l‖), ← Real.exp_add]
    congr 2; ring
  have hpart1 : ∀ τ : ℍ, 1 ≤ (τ : ℂ).im →
      Summable (fun l : Λ ↦ ‖c l * ee ((l : ℝ) * (τ : ℂ))‖) := by
    intro τ hτ
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (hsum.mul_right (Real.exp (-2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1))))
    rw [hterm_norm l τ]
    obtain ⟨k, hk⟩ := hΛ_ge l
    have hle : -2 * π * (l : ℝ) * ((τ : ℂ).im - 1) ≤ -2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hy0 : (0 : ℝ) ≤ (τ : ℂ).im - 1 := by linarith
      rw [hk]
      nlinarith [Real.pi_pos, mul_nonneg hk0 hy0]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
  have hpart2 : ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ τ : ℍ, y₀ ≤ (τ : ℂ).im →
      (∑' l : Λ, c l * ee ((l : ℝ) * (τ : ℂ))) ≠ 0 := by
    set S : ℝ := ∑' l : Λ, ‖c l‖ * Real.exp (-2 * π * (l : ℝ))
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun l ↦ by positivity
    set a₀ : ℝ := ‖c l₀‖ * Real.exp (-2 * π * (l₀ : ℝ))
    have ha₀_pos : 0 < a₀ := mul_pos (norm_pos_iff.mpr hc0) (Real.exp_pos _)
    let y₀ : ℝ := max 1 (1 + Real.log ((S + 1) / a₀) / (2 * π) + 1)
    refine ⟨y₀, le_max_left _ _, fun τ hτ ↦ ?_⟩
    have hτ1 : 1 ≤ (τ : ℂ).im := le_trans (le_max_left _ _) hτ
    have hsumm_n := hpart1 τ hτ1
    have hsumm : Summable (fun l : Λ ↦ c l * ee ((l : ℝ) * (τ : ℂ))) := hsumm_n.of_norm
    -- Split off the `l = l₀` term
    have hsplit : (∑' l : Λ, c l * ee ((l : ℝ) * (τ : ℂ))) =
        c l₀ * ee ((l₀ : ℝ) * (τ : ℂ)) +
          ∑' l : Λ, if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ)) :=
      hsumm.tsum_eq_add_tsum_ite l₀
    -- Bound the tail
    have htail_norm :
        ‖∑' l : Λ, if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))‖ ≤
          Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) * S := by
      have hite_summ : Summable (fun l : Λ ↦ ‖if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl) hsumm_n
      have hmaj : ∀ l : Λ,
          ‖if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))‖ ≤
            Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) *
              (‖c l‖ * Real.exp (-2 * π * (l : ℝ))) := by
        intro l
        by_cases hl : l = l₀
        · simp only [hl, ↓reduceIte, norm_zero]; positivity
        · simp only [hl, ↓reduceIte]
          rw [hterm_norm l τ, mul_comm (Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)))]
          obtain ⟨k, hk⟩ := hΛ_ge l
          have hk_ne : k ≠ 0 := by
            intro hk0
            apply hl
            apply Subtype.ext
            simp [hk, hk0]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk_ne
          have hy0 : (0 : ℝ) ≤ (τ : ℂ).im - 1 := by linarith
          have hle : -2 * π * (l : ℝ) * ((τ : ℂ).im - 1) ≤
              -2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1) := by
            rw [hk]; nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) hy0]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      calc
        ‖∑' l : Λ, if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))‖
            ≤ ∑' l : Λ, ‖if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))‖ :=
              norm_tsum_le_tsum_norm hite_summ
        _ ≤ ∑' l : Λ, Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) *
              (‖c l‖ * Real.exp (-2 * π * (l : ℝ))) :=
              hite_summ.tsum_le_tsum hmaj (hsum.mul_left _)
        _ = Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) * S := tsum_mul_left
    -- Compare tail bound against leading term norm
    have hlead : ‖c l₀ * ee ((l₀ : ℝ) * (τ : ℂ))‖ =
        a₀ * Real.exp (-2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1)) := hterm_norm l₀ τ
    have hlt : Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) * S <
        a₀ * Real.exp (-2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1)) := by
      have hexp_split : Real.exp (-2 * π * ((l₀ : ℝ) + 1) * ((τ : ℂ).im - 1)) =
          Real.exp (-2 * π * ((τ : ℂ).im - 1)) * Real.exp (-2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, mul_right_comm]
      have hpos_e : 0 < Real.exp (-2 * π * (l₀ : ℝ) * ((τ : ℂ).im - 1)) := Real.exp_pos _
      apply mul_lt_mul_of_pos_right _ hpos_e
      have hy_ge : 1 + Real.log ((S + 1) / a₀) / (2 * π) + 1 ≤ (τ : ℂ).im :=
        le_trans (le_max_right _ _) hτ
      have harg : Real.log ((S + 1) / a₀) < 2 * π * ((τ : ℂ).im - 1) := by
        have hpi : 0 < 2 * π := by positivity
        have h1 : Real.log ((S + 1) / a₀) / (2 * π) < (τ : ℂ).im - 1 := by linarith
        linarith [(div_lt_iff₀ hpi).mp h1]
      have hexp_gt : (S + 1) / a₀ < Real.exp (2 * π * ((τ : ℂ).im - 1)) := by
        calc (S + 1) / a₀ = Real.exp (Real.log ((S + 1) / a₀)) :=
              (Real.exp_log (div_pos (by linarith) ha₀_pos)).symm
          _ < Real.exp (2 * π * ((τ : ℂ).im - 1)) := Real.exp_lt_exp.mpr harg
      have hinv : Real.exp (-2 * π * ((τ : ℂ).im - 1)) * ((S + 1) / a₀) < 1 := by
        rw [show -2 * π * ((τ : ℂ).im - 1) = -(2 * π * ((τ : ℂ).im - 1)) by ring, Real.exp_neg]
        have hepos : 0 < Real.exp (2 * π * ((τ : ℂ).im - 1)) := Real.exp_pos _
        rw [inv_mul_lt_iff₀ hepos, mul_one]
        exact hexp_gt
      have hS1 : Real.exp (-2 * π * ((τ : ℂ).im - 1)) * S <
          Real.exp (-2 * π * ((τ : ℂ).im - 1)) * (S + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
      have hSa : Real.exp (-2 * π * ((τ : ℂ).im - 1)) * (S + 1) < a₀ := by
        have := mul_lt_mul_of_pos_right hinv ha₀_pos
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ ha₀_pos.ne'] at this
        exact this
      exact lt_trans hS1 hSa
    intro hzero
    rw [hsplit] at hzero
    have htail_eq : (∑' l : Λ, if l = l₀ then 0 else c l * ee ((l : ℝ) * (τ : ℂ))) =
        -(c l₀ * ee ((l₀ : ℝ) * (τ : ℂ))) := eq_neg_of_add_eq_zero_right hzero
    rw [htail_eq, norm_neg, hlead] at htail_norm
    linarith
  refine ⟨hpart1, hpart2, ?_⟩
  obtain ⟨y₀, hy₀1, hy₀⟩ := hpart2
  refine ⟨⟨(y₀ : ℂ) * I, by simp; linarith⟩, hy₀ _ (by simp)⟩

end MockTheta.ThirdSeventhVectors

namespace MockTheta.ThirdSeventhVectors.Third

open MockTheta.ThirdSeventhVectors.Theta

/-! ### Rows 12.4.1–12.4.2: Third-order vector on `Γ(216)` and `f, ω` on `Γ(216)` / `Γ(432)` -/

private lemma thirdTheta_series_ne_zero (w : ℤ → ℂ) (a : ℝ) (n₀ : ℤ)
    (hw_bd : ∀ n : ℤ, ‖w n‖ ≤ 2) (hw₀ : w n₀ ≠ 0) (ha₀ : (n₀ : ℝ) + a ≠ 0)
    (hgap : ∀ n : ℤ, n ≠ n₀ → w n ≠ 0 →
      ((n₀ : ℝ) + a) ^ 2 + (1 / 3 : ℝ) ≤ ((n : ℝ) + a) ^ 2) :
    ∃ τ : ℍ,
      (∑' n : ℤ, w n * ((n : ℂ) + (a : ℂ)) *
        cexp (3 * π * I * ((n : ℂ) + (a : ℂ)) ^ 2 * (τ : ℂ))) ≠ 0 := by
  classical
  have hnorm_term : ∀ (n : ℤ) (y : ℝ),
      ‖w n * ((n : ℂ) + (a : ℂ)) *
        cexp (3 * π * I * ((n : ℂ) + (a : ℂ)) ^ 2 * ((y : ℂ) * I))‖ =
        ‖w n‖ * |(n : ℝ) + a| * Real.exp (-3 * π * ((n : ℝ) + a) ^ 2 * y) := fun n y ↦ by
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hna : ‖(n : ℂ) + (a : ℂ)‖ = |(n : ℝ) + a| := by
      have : ((n : ℂ) + (a : ℂ)) = (((n : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hna]
    refine congrArg (‖w n‖ * |(n : ℝ) + a| * Real.exp ·) ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pow_two, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.intCast_re, Complex.intCast_im]
    ring
  have h3_1 : (0 : ℝ) < ((3 : ℂ) * (((1 : ℝ) : ℂ) * I)).im := by simp
  have hS : Summable (fun n : ℤ ↦ 2 * |(n : ℝ) + a| * Real.exp (-3 * π * ((n : ℝ) + a) ^ 2)) := by
    have h := (MockTheta.LerchSums.unaryTheta_summable a 0 h3_1).mul_left 2
    refine h.congr fun n ↦ ?_
    unfold MockTheta.LerchSums.unaryThetaTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * (3 * (((1 : ℝ) : ℂ) * I)) +
        2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * ((0 : ℝ) : ℂ)).re = -3 * π * ((n : ℝ) + a) ^ 2 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, pow_two, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre]; ring
  set e₀ : ℝ := ((n₀ : ℝ) + a) ^ 2
  set S : ℝ := ∑' n : ℤ, 2 * |(n : ℝ) + a| * Real.exp (-3 * π * ((n : ℝ) + a) ^ 2)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  set a₀ : ℝ := ‖w n₀‖ * |(n₀ : ℝ) + a| * Real.exp (-3 * π * e₀)
  have ha₀_pos : 0 < a₀ := mul_pos (mul_pos (norm_pos_iff.mpr hw₀) (abs_pos.mpr ha₀)) (Real.exp_pos _)
  let y : ℝ := max 1 (1 + Real.log ((S + 1) / a₀) / π + 1)
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  let τ : ℍ := ⟨(y : ℂ) * I, by simp [hy_pos]⟩
  refine ⟨τ, ?_⟩
  let term : ℤ → ℂ := fun n ↦
    w n * ((n : ℂ) + (a : ℂ)) * cexp (3 * π * I * ((n : ℂ) + (a : ℂ)) ^ 2 * (τ : ℂ))
  have hsumm_norm : Summable (fun n : ℤ ↦ ‖term n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hS
    dsimp only [term, τ]
    rw [hnorm_term n y]
    have h1 : ‖w n‖ * |(n : ℝ) + a| ≤ 2 * |(n : ℝ) + a| :=
      mul_le_mul_of_nonneg_right (hw_bd n) (abs_nonneg _)
    have h2 : Real.exp (-3 * π * ((n : ℝ) + a) ^ 2 * y) ≤ Real.exp (-3 * π * ((n : ℝ) + a) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ 3 * π * ((n : ℝ) + a) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hsplit : (∑' n : ℤ, term n) = term n₀ + ∑' n : ℤ, if n = n₀ then 0 else term n :=
    hsumm_norm.of_norm.tsum_eq_add_tsum_ite n₀
  have hlead : ‖term n₀‖ = a₀ * Real.exp (-3 * π * e₀ * (y - 1)) := by
    dsimp only [term, τ]
    rw [hnorm_term n₀ y]
    simp only [a₀, e₀, mul_assoc]
    congr 2
    rw [← Real.exp_add]; congr 1; ring
  have htail : ‖∑' n : ℤ, if n = n₀ then 0 else term n‖ ≤
      Real.exp (-π * (y - 1)) * Real.exp (-3 * π * e₀ * (y - 1)) * S := by
    have hsn : Summable (fun n : ℤ ↦ ‖if n = n₀ then 0 else term n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl) hsumm_norm
    calc ‖∑' n : ℤ, if n = n₀ then 0 else term n‖
        ≤ ∑' n : ℤ, ‖if n = n₀ then 0 else term n‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℤ, Real.exp (-π * (y - 1)) * Real.exp (-3 * π * e₀ * (y - 1)) *
            (2 * |(n : ℝ) + a| * Real.exp (-3 * π * ((n : ℝ) + a) ^ 2)) := by
          refine hsn.tsum_le_tsum (fun n ↦ ?_) (hS.mul_left _)
          by_cases hn : n = n₀
          · simp only [hn, ↓reduceIte, norm_zero]; positivity
          · simp only [hn, ↓reduceIte]
            by_cases hwn : w n = 0
            · simp only [term, hwn, zero_mul, norm_zero]; positivity
            · dsimp only [term, τ]
              rw [hnorm_term n y]
              have hge := hgap n hn hwn
              have hexp : Real.exp (-3 * π * ((n : ℝ) + a) ^ 2 * y) ≤
                  Real.exp (-π * (y - 1)) * Real.exp (-3 * π * e₀ * (y - 1)) *
                    Real.exp (-3 * π * ((n : ℝ) + a) ^ 2) := by
                rw [← Real.exp_add, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hy0 : 0 ≤ y - 1 := by linarith
                have hdiff : 0 ≤ ((n : ℝ) + a) ^ 2 - (e₀ + 1 / 3) := by linarith
                nlinarith [Real.pi_pos, mul_nonneg hdiff hy0]
              have hw2 : ‖w n‖ * |(n : ℝ) + a| ≤ 2 * |(n : ℝ) + a| :=
                mul_le_mul_of_nonneg_right (hw_bd n) (abs_nonneg _)
              have hmul := mul_le_mul hw2 hexp (Real.exp_pos _).le (by positivity)
              linarith
      _ = Real.exp (-π * (y - 1)) * Real.exp (-3 * π * e₀ * (y - 1)) * S := tsum_mul_left
  have hlt : Real.exp (-π * (y - 1)) * Real.exp (-3 * π * e₀ * (y - 1)) * S <
      a₀ * Real.exp (-3 * π * e₀ * (y - 1)) := by
    rw [mul_right_comm]
    apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
    have hy_ge : 1 + Real.log ((S + 1) / a₀) / π + 1 ≤ y := le_max_right _ _
    have harg : Real.log ((S + 1) / a₀) < π * (y - 1) := by
      have h1 : Real.log ((S + 1) / a₀) / π < y - 1 := by linarith
      linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
    have hexp_gt : (S + 1) / a₀ < Real.exp (π * (y - 1)) := by
      calc (S + 1) / a₀ = Real.exp (Real.log ((S + 1) / a₀)) :=
            (Real.exp_log (div_pos (by linarith) ha₀_pos)).symm
        _ < Real.exp (π * (y - 1)) := Real.exp_lt_exp.mpr harg
    have hinv : Real.exp (-π * (y - 1)) * ((S + 1) / a₀) < 1 := by
      rw [show -π * (y - 1) = -(π * (y - 1)) by ring, Real.exp_neg]
      rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]; exact hexp_gt
    have hS1 : Real.exp (-π * (y - 1)) * S < Real.exp (-π * (y - 1)) * (S + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    have hSa : Real.exp (-π * (y - 1)) * (S + 1) < a₀ := by
      have := mul_lt_mul_of_pos_right hinv ha₀_pos
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ ha₀_pos.ne'] at this; exact this
    exact lt_trans hS1 hSa
  intro hzero
  change ∑' n : ℤ, term n = 0 at hzero
  rw [hsplit] at hzero
  have hneg := eq_neg_of_add_eq_zero_right hzero
  rw [hneg, norm_neg, hlead] at htail
  linarith

/-- **Theorem 12.4.1** (`p14:thm:third`). Zwegers' completed third-order vector `𝐇 = 𝐅 - 𝐆`
(`MockTheta.ThirdOrder.thirdOrderCompletion`) transforms with `ν_θ` on `Γ(216)`:
`H_j(γ • τ) = ν_θ(γ) √(c τ + d) H_j(τ)` for all `γ ∈ Γ(216)`, `j ∈ Fin 3`, `τ ∈ ℍ`. -/
theorem vector_principal {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 216)
    (j : Fin 3) (τ : ℍ) :
    thirdOrderCompletion ((γ • τ : ℍ) : ℂ) j =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        thirdOrderCompletion (τ : ℂ) j := by
  let Ghat : ℂ → Fin 3 → ℂ := fun z i ↦ -2 * (Real.sqrt 6 : ℂ) * MockTheta.ThirdOrder.thirdOrderThetaTilde z i
  let ρT : Matrix (Fin 3) (Fin 3) ℂ := MockTheta.ThirdOrder.thirdOrderT
  let ρS : Matrix (Fin 3) (Fin 3) ℂ := cexp (-(π * I / 4)) • MockTheta.ThirdOrder.thirdOrderS
  have hρT : IsUnit ρT.det := by
    rw [isUnit_iff_ne_zero]
    have hdet : ρT.det =
        -((MockTheta.ThirdOrder.zeta 24)⁻¹ * MockTheta.ThirdOrder.zeta 3 * MockTheta.ThirdOrder.zeta 3) := by
      simp [ρT, MockTheta.ThirdOrder.thirdOrderT, Matrix.det_fin_three]
    rw [hdet]
    have hz24 : MockTheta.ThirdOrder.zeta 24 ≠ 0 := Complex.exp_ne_zero _
    have hz3 : MockTheta.ThirdOrder.zeta 3 ≠ 0 := Complex.exp_ne_zero _
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hz24) hz3) hz3)
  have hρS : IsUnit ρS.det := by
    rw [isUnit_iff_ne_zero]
    have hSdet : MockTheta.ThirdOrder.thirdOrderS.det = 1 := by
      simp [MockTheta.ThirdOrder.thirdOrderS, Matrix.det_fin_three]
    simp only [ρS, Matrix.det_smul, Fintype.card_fin, hSdet, mul_one]
    exact pow_ne_zero 3 (Complex.exp_ne_zero _)
  have hHT : ∀ (i : Fin 3) (w : ℍ),
      slashHalf (fun u : ℍ ↦ thirdOrderCompletion (u : ℂ) i) ModularGroup.T w =
        (ρT *ᵥ thirdOrderCompletion (w : ℂ)) i := by
    intro i w
    unfold slashHalf
    dsimp only
    have hTact : ((ModularGroup.T • w : ℍ) : ℂ) = (w : ℂ) + 1 := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.T 0 0 = 1 := rfl
      have h01 : ModularGroup.T 0 1 = 1 := rfl
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h00, h01, h10, h11]; simp
    have hsq1 : sqrtBranch ((ModularGroup.T 1 0 : ℂ) * (w : ℂ) + (ModularGroup.T 1 1 : ℂ)) = 1 := by
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h10, h11]; simp only [Int.cast_zero, zero_mul, Int.cast_one, zero_add]
      exact MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp) (by ring)
    rw [hsq1, inv_one, one_mul, hTact]
    exact congrFun (MockTheta.ThirdOrder.thirdOrder_completion.2.1 (w : ℂ) w.im_pos) i
  have hHS : ∀ (i : Fin 3) (w : ℍ),
      slashHalf (fun u : ℍ ↦ thirdOrderCompletion (u : ℂ) i) ModularGroup.S w =
        (ρS *ᵥ thirdOrderCompletion (w : ℂ)) i := by
    intro i w
    unfold slashHalf
    dsimp only
    have hSact : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.S 0 0 = 0 := rfl
      have h01 : ModularGroup.S 0 1 = -1 := rfl
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h00, h01, h10, h11]; simp
    have hden : (ModularGroup.S 1 0 : ℂ) * (w : ℂ) + (ModularGroup.S 1 1 : ℂ) = (w : ℂ) := by
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h10, h11]; simp
    rw [hSact, hden]
    have hS := congrFun (MockTheta.ThirdOrder.thirdOrder_completion.2.2.1 (w : ℂ) w.im_pos) i
    rw [hS, Pi.smul_apply, smul_eq_mul, (MockTheta.LerchSums.sqrt_neg_I_mul w).1]
    have hwne : sqrtBranch (w : ℂ) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (UpperHalfPlane.ne_zero w)
    simp only [ρS, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    field_simp [hwne]
  have hxi : ∀ (i : Fin 3) (w : ℍ),
      xiHalf (fun z ↦ thirdOrderCompletion z i) (w : ℂ) = Ghat (w : ℂ) i := by
    intro i w
    have h := MockTheta.ThirdOrder.thirdOrder_shadow.1 (w : ℂ) w.im_pos i
    exact h.1.trans h.2
  have hGhat_hol : ∀ i : Fin 3, DifferentiableOn ℂ (fun z ↦ Ghat z i) {z : ℂ | 0 < z.im} := by
    intro i
    dsimp only [Ghat]
    refine (differentiableOn_const _).mul ?_
    fin_cases i
    · exact MockTheta.ThirdOrder.thirdOrderTheta_differentiableOn 1
    · exact MockTheta.ThirdOrder.thirdOrderTheta_differentiableOn 0
    · exact (MockTheta.ThirdOrder.thirdOrderTheta_differentiableOn 2).neg
  have hGhat_indep : LinearIndependent ℂ (fun i : Fin 3 ↦ fun w : ℍ ↦ Ghat (w : ℂ) i) := by
    let u : Fin 3 → ℍ → ℂ := ![
      fun w ↦ MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 1,
      fun w ↦ MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 0 + MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 2,
      fun w ↦ MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 0 - MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 2]
    let eig : Fin 3 → ℂ := ![MockTheta.ThirdOrder.zeta 24, MockTheta.ThirdOrder.zeta 6, -MockTheta.ThirdOrder.zeta 6]
    have heig_inj : Function.Injective eig := by
      have hne : ∀ a b : ℝ, 0 < b - a → b - a < 1 → ee (a : ℂ) ≠ ee (b : ℂ) := by
        intro a b hpos hlt heq
        have h1 : cexp (2 * π * I * ((b - a : ℝ) : ℂ)) = 1 := by
          simp only [ee] at heq
          rw [show 2 * π * I * ((b - a : ℝ) : ℂ) = 2 * π * I * (b : ℂ) - 2 * π * I * (a : ℂ) by
            push_cast; ring, Complex.exp_sub, ← heq, div_self (Complex.exp_ne_zero _)]
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hmC : ((b - a : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hm)
        have hmR : b - a = (m : ℝ) := by exact_mod_cast hmC
        have h0 : (0 : ℤ) < m := by
          have : (0 : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast this
        have h1' : m < 1 := by
          have : (m : ℝ) < 1 := by linarith
          exact_mod_cast this
        omega
      have hz24_eq : MockTheta.ThirdOrder.zeta 24 = ee ((1 / 24 : ℝ) : ℂ) := by
        simp only [MockTheta.ThirdOrder.zeta, ee]; congr 1; push_cast; ring
      have hz6_eq : MockTheta.ThirdOrder.zeta 6 = ee ((1 / 6 : ℝ) : ℂ) := by
        simp only [MockTheta.ThirdOrder.zeta, ee]; congr 1; push_cast; ring
      have hnz6_eq : -MockTheta.ThirdOrder.zeta 6 = ee ((2 / 3 : ℝ) : ℂ) := by
        simp only [MockTheta.ThirdOrder.zeta, ee]
        have h1 : 2 * π * I * ((2 / 3 : ℝ) : ℂ) = 2 * π * I / 6 + π * I := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      intro i₁ i₂ h
      fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exfalso
      · exact hne (1 / 24) (1 / 6) (by norm_num) (by norm_num) (by
          simpa [eig, hz24_eq, hz6_eq] using h)
      · exact hne (1 / 24) (2 / 3) (by norm_num) (by norm_num) (by
          simpa [eig, hz24_eq, hnz6_eq] using h)
      · exact hne (1 / 24) (1 / 6) (by norm_num) (by norm_num) (by
          simpa [eig, hz24_eq, hz6_eq] using h.symm)
      · exact hne (1 / 6) (2 / 3) (by norm_num) (by norm_num) (by
          rw [← hz6_eq, ← hnz6_eq]; exact h)
      · exact hne (1 / 24) (2 / 3) (by norm_num) (by norm_num) (by
          rw [← hz24_eq, ← hnz6_eq]; exact h.symm)
      · exact hne (1 / 6) (2 / 3) (by norm_num) (by norm_num) (by
          rw [← hz6_eq, ← hnz6_eq]; exact h.symm)
    have hu_shift : ∀ (i : Fin 3) (w : ℍ),
        u i ⟨(w : ℂ) + 1, by simpa using w.im_pos⟩ = eig i * u i w := by
      intro i w
      have hT := MockTheta.ThirdOrder.thirdOrderTheta_transform.1 (w : ℂ) w.im_pos
      have h0 : MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 0 =
          MockTheta.ThirdOrder.zeta 6 * MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 2 := by
        simpa [MockTheta.ThirdOrder.thirdOrderThetaT, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrFun hT 0
      have h1 : MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 1 =
          MockTheta.ThirdOrder.zeta 24 * MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 1 := by
        simpa [MockTheta.ThirdOrder.thirdOrderThetaT, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrFun hT 1
      have h2 : MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 2 =
          MockTheta.ThirdOrder.zeta 6 * MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 0 := by
        simpa [MockTheta.ThirdOrder.thirdOrderThetaT, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
          congrFun hT 2
      fin_cases i
      · simpa [u, eig] using h1
      · change MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 0 +
            MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 2 = _
        rw [h0, h2]; simp [u, eig]; ring
      · change MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 0 -
            MockTheta.ThirdOrder.thirdOrderTheta ((w : ℂ) + 1) 2 = _
        rw [h0, h2]; simp [u, eig]; ring
    have hsumm0 : ∀ (a : ℝ) (w : ℍ),
        Summable (fun n : ℤ ↦ ((n : ℂ) + (a : ℂ)) *
          cexp (3 * π * I * ((n : ℂ) + (a : ℂ)) ^ 2 * (w : ℂ))) := by
      intro a w
      have h3w : 0 < ((3 : ℂ) * (w : ℂ)).im := by simp; exact w.im_pos
      have h := (MockTheta.LerchSums.unaryTheta_summable a 0 h3w).of_norm
      refine h.congr fun n ↦ ?_
      unfold MockTheta.LerchSums.unaryThetaTerm
      push_cast; congr 2; ring
    have hsumm0_alt : ∀ (w : ℍ),
        Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) *
          cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * (w : ℂ))) := by
      intro w
      have h := (hsumm0 (1 / 3) w).norm
      refine Summable.of_norm ?_
      refine h.congr fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
      push_cast; rfl
    have hu_nz : ∀ i : Fin 3, ∃ w : ℍ, u i w ≠ 0 := by
      intro i
      fin_cases i
      · obtain ⟨w, hw⟩ := thirdTheta_series_ne_zero (fun _ ↦ (1 : ℂ)) (1 / 6) 0
          (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (fun n hn _ ↦ by
            rcases (show (1 : ℤ) ≤ n ∨ n ≤ -1 by omega) with h | h
            · have hR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -1 := by exact_mod_cast h
              nlinarith)
        refine ⟨w, ?_⟩
        change -∑' n : ℤ, ((n : ℂ) + 1 / 6) * cexp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * (w : ℂ)) ≠ 0
        rw [neg_ne_zero]
        simpa using hw
      · obtain ⟨w, hw⟩ := thirdTheta_series_ne_zero (fun n ↦ (-1 : ℂ) ^ n + 1) (1 / 3) 0
          (fun n ↦ by
            calc ‖(-1 : ℂ) ^ n + 1‖ ≤ ‖(-1 : ℂ) ^ n‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ = 2 := by rw [norm_zpow, norm_neg, norm_one, _root_.one_zpow]; norm_num)
          (by norm_num) (by norm_num) (fun n hn hwn ↦ by
            have heven : Even n := by
              by_contra hodd
              rw [Int.not_even_iff_odd] at hodd
              apply hwn
              rw [hodd.neg_one_zpow]; ring
            obtain ⟨k, hk⟩ := heven
            rcases (show (2 : ℤ) ≤ n ∨ n ≤ -2 by omega) with h | h
            · have hR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -2 := by exact_mod_cast h
              nlinarith)
        refine ⟨w, ?_⟩
        change MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 0 + MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 2 ≠ 0
        simp only [MockTheta.ThirdOrder.thirdOrderTheta, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [← (hsumm0_alt w).tsum_add (by simpa using hsumm0 (1 / 3) w)]
        convert hw using 1
        refine tsum_congr fun n ↦ ?_
        push_cast; ring
      · obtain ⟨w, hw⟩ := thirdTheta_series_ne_zero (fun n ↦ (-1 : ℂ) ^ n - 1) (1 / 3) (-1)
          (fun n ↦ by
            calc ‖(-1 : ℂ) ^ n - 1‖ ≤ ‖(-1 : ℂ) ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_zpow, norm_neg, norm_one, _root_.one_zpow]; norm_num)
          (by norm_num) (by norm_num) (fun n hn hwn ↦ by
            have hodd : Odd n := by
              by_contra hev
              rw [Int.not_odd_iff_even] at hev
              apply hwn
              rw [hev.neg_one_zpow]; ring
            obtain ⟨k, hk⟩ := hodd
            rcases (show (1 : ℤ) ≤ n ∨ n ≤ -3 by omega) with h | h
            · have hR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -3 := by exact_mod_cast h
              nlinarith)
        refine ⟨w, ?_⟩
        change MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 0 - MockTheta.ThirdOrder.thirdOrderTheta (w : ℂ) 2 ≠ 0
        simp only [MockTheta.ThirdOrder.thirdOrderTheta, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [← (hsumm0_alt w).tsum_sub (by simpa using hsumm0 (1 / 3) w)]
        convert hw using 1
        refine tsum_congr fun n ↦ ?_
        push_cast; ring
    have hu_indep : LinearIndependent ℂ u :=
      linearIndependent_of_translation_eigen u hu_nz eig heig_inj hu_shift
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff_u : ∀ i : Fin 3, (![(-2 * (Real.sqrt 6 : ℂ)) * c 0,
        (-2 * (Real.sqrt 6 : ℂ)) * ((c 1 - c 2) / 2),
        (-2 * (Real.sqrt 6 : ℂ)) * ((c 1 + c 2) / 2)] : Fin 3 → ℂ) i = 0 := by
      refine (Fintype.linearIndependent_iff.mp hu_indep) _ ?_
      funext w
      have hw := congrFun hc w
      simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Ghat, MockTheta.ThirdOrder.thirdOrderThetaTilde, u] at hw ⊢
      linear_combination hw
    have hsq6 : (-2 * (Real.sqrt 6 : ℂ)) ≠ 0 := by
      simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 6 by norm_num)]
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (hcoeff_u 0)).resolve_left hsq6
    have hc12a : (c 1 - c 2) / 2 = 0 := (mul_eq_zero.mp (hcoeff_u 1)).resolve_left hsq6
    have hc12b : (c 1 + c 2) / 2 = 0 := (mul_eq_zero.mp (hcoeff_u 2)).resolve_left hsq6
    intro i
    fin_cases i
    · exact hc0
    · change c 1 = 0; linear_combination hc12a + hc12b
    · change c 2 = 0; linear_combination hc12b - hc12a
  have hGhat_law : ∀ γ' ∈ CongruenceSubgroup.Gamma 216, ∀ (i : Fin 3) (w : ℍ),
      slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) i) γ' w = nuTheta γ' * Ghat (w : ℂ) i := by
    have hup := (unary_principal (N := 6) (M := 3) (by norm_num) ⟨3, by norm_num⟩ (by norm_num)).2 (r := 1)
    have h216 : 2 * 6 ^ 2 * 3 = 216 := by norm_num
    rw [h216] at hup
    intro γ' hγ' i w
    fin_cases i
    · have hG := hup ![2 * (Real.sqrt 6 : ℂ)] ![1] ![0] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 0) =
          (fun u : ℍ ↦ ∑ k : Fin 1, ![2 * (Real.sqrt 6 : ℂ)] k *
            unaryTheta ((![1] k : ℤ) / (6 : ℕ)) ((![0] k : ℤ) / (6 : ℕ)) ((3 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.ThirdOrder.thirdOrderThetaTilde, Fin.sum_univ_one,
          Matrix.cons_val_zero]
        rw [(MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta u.im_pos).2.1]
        unfold MockTheta.ThirdOrder.Theta
        norm_num
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 0) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 0) w
      rw [hfn]; exact hG
    · have hG := hup ![-2 * (Real.sqrt 6 : ℂ) * cexp (-π * I / 3)] ![2] ![3] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 1) =
          (fun u : ℍ ↦ ∑ k : Fin 1, ![-2 * (Real.sqrt 6 : ℂ) * cexp (-π * I / 3)] k *
            unaryTheta ((![2] k : ℤ) / (6 : ℕ)) ((![3] k : ℤ) / (6 : ℕ)) ((3 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.ThirdOrder.thirdOrderThetaTilde, Fin.sum_univ_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [(MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta u.im_pos).1]
        unfold MockTheta.ThirdOrder.Theta
        norm_num; ring
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 1) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 1) w
      rw [hfn]; exact hG
    · have hG := hup ![2 * (Real.sqrt 6 : ℂ)] ![2] ![0] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 2) =
          (fun u : ℍ ↦ ∑ k : Fin 1, ![2 * (Real.sqrt 6 : ℂ)] k *
            unaryTheta ((![2] k : ℤ) / (6 : ℕ)) ((![0] k : ℤ) / (6 : ℕ)) ((3 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.ThirdOrder.thirdOrderThetaTilde, Fin.sum_univ_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
        rw [(MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta u.im_pos).2.2]
        unfold MockTheta.ThirdOrder.Theta
        norm_num
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 2) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 2) w
      rw [hfn]; exact hG
  exact (vector_multiplier_from_shadow thirdOrderCompletion Ghat MockTheta.ThirdOrder.thirdOrder_completion.1
    ρT ρS hρT hρS hHT hHS hxi hGhat_hol hGhat_indep
    (by norm_num) ⟨27, by norm_num⟩ hGhat_law γ hγ j τ).2

/-- Completion `ĥ_f(τ) := H₁(τ)` of `q^{-1/24} f(q)` (Corollary `12.4.2`). -/
noncomputable def hHat_f (τ : ℍ) : ℂ :=
  thirdOrderCompletion (τ : ℂ) 0

/-- Completion `ĥ_ω(τ) := ½ H₂(2τ)` of `q^{2/3} ω(q)` (Corollary `12.4.2`). -/
noncomputable def hHat_omega (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) * thirdOrderCompletion (2 * (τ : ℂ)) 1

/-- **Corollary 12.4.2** (`p14:cor:fomega`). `ĥ_f = H₁` has holomorphic part `q^{-1/24} f(q)`
and transforms with `ν_θ` on `Γ(216)`; `ĥ_ω(τ) = ½ H₂(2τ)` has holomorphic part `q^{2/3} ω(q)`
and transforms with `ν_θ` on `Γ(432)`. -/
theorem f_omega_principal :
    (∀ τ : ℍ,
      hHat_f τ + thirdOrderEichler (τ : ℂ) 0 =
        ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdOrder .f (ee (τ : ℂ)) ∧
      hHat_omega τ + (1 / 2 : ℂ) * thirdOrderEichler (2 * (τ : ℂ)) 1 =
        ee ((2 / 3 : ℂ) * (τ : ℂ)) * thirdOrder .omega (ee (τ : ℂ))) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 216, ∀ τ : ℍ,
      slashHalf hHat_f γ τ = nuTheta γ * hHat_f τ) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 432, ∀ τ : ℍ,
      slashHalf hHat_omega γ τ = nuTheta γ * hHat_omega τ) := by
  have hcomp_slash : ∀ (j : Fin 3) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma 216 → ∀ τ : ℍ,
      slashHalf (fun w : ℍ ↦ thirdOrderCompletion (w : ℂ) j) γ τ =
        nuTheta γ * thirdOrderCompletion (τ : ℂ) j := by
    intro j γ hγ τ
    have h := vector_principal hγ j τ
    have hsb_ne : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
    unfold slashHalf
    dsimp only
    rw [h]
    field_simp [hsb_ne]
  refine ⟨fun τ ↦ ⟨?_, ?_⟩, fun γ hγ τ ↦ hcomp_slash 0 γ hγ τ, fun γ hγ τ ↦ ?_⟩
  · unfold hHat_f thirdOrderCompletion
    simp only [Pi.sub_apply, sub_add_cancel, MockTheta.ThirdOrder.thirdOrderVector,
      Matrix.cons_val_zero, ee]
    exact congrArg₂ (· * ·) (congrArg cexp (by ring))
      (congrArg (thirdOrder .f) (congrArg cexp (by ring)))
  · unfold hHat_omega thirdOrderCompletion
    simp only [Pi.sub_apply]
    have hlin : (1 / 2 : ℂ) * (MockTheta.ThirdOrder.thirdOrderVector (2 * (τ : ℂ)) 1 -
          thirdOrderEichler (2 * (τ : ℂ)) 1) +
        (1 / 2 : ℂ) * thirdOrderEichler (2 * (τ : ℂ)) 1 =
        (1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderVector (2 * (τ : ℂ)) 1 := by ring
    rw [hlin]
    simp only [MockTheta.ThirdOrder.thirdOrderVector, Matrix.cons_val_one, Matrix.cons_val_zero, ee]
    have h1 : (1 / 2 : ℂ) * (2 * cexp (2 * π * I * (2 * (τ : ℂ)) / 3) *
        thirdOrder .omega (cexp (π * I * (2 * (τ : ℂ))))) =
        cexp (2 * π * I * (2 * (τ : ℂ)) / 3) * thirdOrder .omega (cexp (π * I * (2 * (τ : ℂ)))) := by
      ring
    rw [h1]
    exact congrArg₂ (· * ·) (congrArg cexp (by ring))
      (congrArg (thirdOrder .omega) (congrArg cexp (by ring)))
  · -- Dilation by `2` from `Γ(216)` to `Γ(432)`
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : (432 : ℤ) ∣ (γ 0 0 - 1) := by
      have h0 : ((γ 0 0 - 1 : ℤ) : ZMod 432) = 0 := by push_cast; rw [hmem.1, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 432).mp h0
    have hb_dvd : (432 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 432).mp hmem.2.1
    have hc_dvd : (432 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 432).mp hmem.2.2.1
    have hd_dvd : (432 : ℤ) ∣ (γ 1 1 - 1) := by
      have h0 : ((γ 1 1 - 1 : ℤ) : ZMod 432) = 0 := by push_cast; rw [hmem.2.2.2, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 432).mp h0
    obtain ⟨c', hc'⟩ := hc_dvd
    let c2 : ℤ := 216 * c'
    have hc_eq : γ 1 0 = 2 * c2 := by simp only [c2]; rw [hc']; ring
    let γ2 : SL(2, ℤ) :=
      ⟨!![γ 0 0, 2 * γ 0 1; c2, γ 1 1], by
        rw [Matrix.det_fin_two_of]
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
        rw [hc_eq] at hdet; linarith⟩
    have h216_dvd : (216 : ℤ) ∣ 432 := ⟨2, by norm_num⟩
    have hγ2_mem : γ2 ∈ CongruenceSubgroup.Gamma 216 := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod 216) = 1
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) 216).mpr (dvd_trans h216_dvd ha_dvd)
        push_cast at hz; exact sub_eq_zero.mp hz
      · change ((2 * γ 0 1 : ℤ) : ZMod 216) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_trans h216_dvd hb_dvd) 2
      · change ((c2 : ℤ) : ZMod 216) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c', rfl⟩
      · change ((γ 1 1 : ℤ) : ZMod 216) = 1
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) 216).mpr (dvd_trans h216_dvd hd_dvd)
        push_cast at hz; exact sub_eq_zero.mp hz
    let τ2 : ℍ := scaleUHP 2 (by norm_num) τ
    have hτ2_coe : (τ2 : ℂ) = 2 * (τ : ℂ) := by
      change ((2 : ℕ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ); push_cast; ring
    have hdenom : (γ2 1 0 : ℂ) * (τ2 : ℂ) + (γ2 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      rw [hτ2_coe]
      change (c2 : ℂ) * (2 * (τ : ℂ)) + (γ 1 1 : ℂ) = _
      have hcC : (γ 1 0 : ℂ) = 2 * (c2 : ℂ) := by exact_mod_cast hc_eq
      rw [hcC]; ring
    have hact : (2 : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ2 • τ2 : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      have hden_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
      change (2 : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
        ((γ 0 0 : ℂ) * (τ2 : ℂ) + ((2 * γ 0 1 : ℤ) : ℂ)) /
          ((γ2 1 0 : ℂ) * (τ2 : ℂ) + (γ2 1 1 : ℂ))
      rw [hdenom, hτ2_coe]
      field_simp [hden_ne]; push_cast; ring
    have hG2 := hcomp_slash 1 γ2 hγ2_mem τ2
    have hnu : nuTheta γ2 = nuTheta γ := by
      have hd_mod8 : (γ 1 1) % 8 = 1 := by
        obtain ⟨k, hk⟩ := hd_dvd; omega
      have hjac2 : jacobiSym 2 (γ 1 1).natAbs = 1 := by
        have hodd : Odd (γ 1 1).natAbs := Nat.odd_iff.mpr (by omega)
        rw [(MockTheta.FifthOrderVector.Theta.jacobi_basic.2.2.2.2.2 (γ 1 1).natAbs hodd).2]
        have hmod8 : (γ 1 1).natAbs % 8 = 1 ∨ (γ 1 1).natAbs % 8 = 7 := by omega
        rcases hmod8 with h | h
        · obtain ⟨k, hk⟩ : ∃ k, (γ 1 1).natAbs = 8 * k + 1 := ⟨(γ 1 1).natAbs / 8, by omega⟩
          rw [hk]
          have hdiv : ((8 * k + 1) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + k) := by
            have h1 : (8 * k + 1) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + k)) := Nat.sub_eq_of_eq_add (by ring)
            omega
          rw [hdiv, pow_mul]; norm_num
        · obtain ⟨k, hk⟩ : ∃ k, (γ 1 1).natAbs = 8 * k + 7 := ⟨(γ 1 1).natAbs / 8, by omega⟩
          rw [hk]
          have hdiv : ((8 * k + 7) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + 7 * k + 3) := by
            have h1 : (8 * k + 7) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + 7 * k + 3)) :=
              Nat.sub_eq_of_eq_add (by ring)
            omega
          rw [hdiv, pow_mul]; norm_num
      unfold nuTheta MockTheta.FifthOrderVector.Theta.extJacobiSym
      change (MockTheta.FifthOrderVector.Theta.epsD (γ 1 1))⁻¹ *
          ((if c2 < 0 ∧ γ 1 1 < 0 then -jacobiSym c2 (γ 1 1).natAbs
            else jacobiSym c2 (γ 1 1).natAbs : ℤ) : ℂ) =
        (MockTheta.FifthOrderVector.Theta.epsD (γ 1 1))⁻¹ *
          ((if γ 1 0 < 0 ∧ γ 1 1 < 0 then -jacobiSym (γ 1 0) (γ 1 1).natAbs
            else jacobiSym (γ 1 0) (γ 1 1).natAbs : ℤ) : ℂ)
      have hjac_mul : jacobiSym (2 * c2) (γ 1 1).natAbs = jacobiSym c2 (γ 1 1).natAbs := by
        rw [jacobiSym.mul_left, hjac2, one_mul]
      rw [hc_eq, hjac_mul]
      have hsgn : (2 * c2 < 0) ↔ (c2 < 0) := by omega
      simp only [hsgn]
    unfold slashHalf at hG2 ⊢
    dsimp only at hG2
    unfold hHat_omega
    rw [hact, ← hdenom, ← hτ2_coe, ← hnu]
    linear_combination (1 / 2 : ℂ) * hG2

end MockTheta.ThirdSeventhVectors.Third

namespace MockTheta.ThirdSeventhVectors.Seventh

open MockTheta.ThirdSeventhVectors.Theta

/-! ### Rows 12.5.1–12.5.2: Seventh-order vector and functions on `Γ(74088)` -/

private lemma conj_unaryTheta_neg_conj (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    conj (unaryTheta a b (-conj τ)) = unaryTheta a (-b) τ := by
  have _ := hτ
  unfold unaryTheta
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  unfold MockTheta.LerchSums.unaryThetaTerm
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, map_neg, starRingEnd_self_apply]
  push_cast; ring

private lemma conj_g7_neg_conj {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    conj (MockTheta.SeventhOrder.g7 (-conj τ) i) = MockTheta.SeventhOrder.g7 τ i := by
  have h21 : 0 < (21 * τ).im := by simp; linarith
  have hshift : ∀ a : ℝ,
      unaryTheta a (-(1 / 2 : ℝ)) (21 * τ) =
        cexp (-2 * π * I * (a : ℂ)) * unaryTheta a (1 / 2) (21 * τ) := fun a ↦ by
    have h1 := MockTheta.LerchSums.unaryTheta_add_one_right a (-(1 / 2 : ℝ)) h21
    have h12 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [h12] at h1
    have hmul := congrArg (cexp (-2 * π * I * (a : ℂ)) * ·) h1
    rw [← mul_assoc, ← Complex.exp_add, show -2 * π * I * (a : ℂ) + 2 * π * I * (a : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul] at hmul
    exact hmul.symm
  have hconj21 : (21 : ℂ) * (-conj τ) = -conj (21 * τ) := by
    simp only [map_mul, map_ofNat]; ring
  have hzeta_conj : ∀ (n : ℕ) (k : ℤ),
      conj (MockTheta.SeventhOrder.zeta n ^ k) = cexp (-2 * π * I * (k : ℂ) / (n : ℂ)) := fun n k ↦ by
    unfold MockTheta.SeventhOrder.zeta
    rw [map_zpow₀, ← Complex.exp_conj, ← Complex.exp_int_mul]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
    ring
  have hzeta_eq : ∀ (n : ℕ) (k : ℤ),
      MockTheta.SeventhOrder.zeta n ^ k = cexp (2 * π * I * (k : ℂ) / (n : ℂ)) := fun n k ↦ by
    unfold MockTheta.SeventhOrder.zeta
    rw [← Complex.exp_int_mul]; ring_nf
  have hphase : ∀ (k a_num : ℤ),
      (84 : ℤ) ∣ (-k - 2 * a_num - k) →
      conj (MockTheta.SeventhOrder.zeta 84 ^ k) * cexp (-2 * π * I * (((a_num : ℝ) / 42 : ℝ) : ℂ)) =
        MockTheta.SeventhOrder.zeta 84 ^ k := by
    intro k a_num ⟨m, hm⟩
    rw [hzeta_conj, hzeta_eq, ← Complex.exp_add]
    simp only [Nat.cast_ofNat]
    have harg : -2 * π * I * (k : ℂ) / 84 + -2 * π * I * (((a_num : ℝ) / 42 : ℝ) : ℂ) =
        2 * π * I * (k : ℂ) / 84 + (m : ℂ) * (2 * π * I) := by
      have hmC : ((-k - 2 * a_num - k : ℤ) : ℂ) = (84 : ℂ) * (m : ℂ) := by exact_mod_cast hm
      push_cast at hmC ⊢
      linear_combination (2 * π * I / 84) * hmC
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  fin_cases i
  · show conj (MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) (21 * (-conj τ)) +
        MockTheta.SeventhOrder.zeta 84 * unaryTheta (41 / 42) (1 / 2) (21 * (-conj τ))) =
      MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) (21 * τ) +
        MockTheta.SeventhOrder.zeta 84 * unaryTheta (41 / 42) (1 / 2) (21 * τ)
    rw [map_add, map_mul, map_mul, hconj21, conj_unaryTheta_neg_conj _ _ h21,
      conj_unaryTheta_neg_conj _ _ h21, hshift, hshift, ← mul_assoc, ← mul_assoc]
    have hp1 := hphase (-13) 13 ⟨0, by norm_num⟩
    have hp2 := hphase 1 41 ⟨-1, by norm_num⟩
    simp only [zpow_one, Int.cast_ofNat] at hp1 hp2
    rw [hp1, hp2]
  · show conj (MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ) * unaryTheta (11 / 42) (1 / 2) (21 * (-conj τ)) +
        MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ) * unaryTheta (25 / 42) (1 / 2) (21 * (-conj τ))) =
      MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ) * unaryTheta (11 / 42) (1 / 2) (21 * τ) +
        MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ) * unaryTheta (25 / 42) (1 / 2) (21 * τ)
    rw [map_add, map_mul, map_mul, hconj21, conj_unaryTheta_neg_conj _ _ h21,
      conj_unaryTheta_neg_conj _ _ h21, hshift, hshift, ← mul_assoc, ← mul_assoc]
    have hp1 := hphase 73 11 ⟨-2, by norm_num⟩
    have hp2 := hphase 59 25 ⟨-2, by norm_num⟩
    simp only [Int.cast_ofNat] at hp1 hp2
    rw [hp1, hp2]
  · show conj (MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ) * unaryTheta (23 / 42) (1 / 2) (21 * (-conj τ)) +
        MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ) * unaryTheta (37 / 42) (1 / 2) (21 * (-conj τ))) =
      MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ) * unaryTheta (23 / 42) (1 / 2) (21 * τ) +
        MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ) * unaryTheta (37 / 42) (1 / 2) (21 * τ)
    rw [map_add, map_mul, map_mul, hconj21, conj_unaryTheta_neg_conj _ _ h21,
      conj_unaryTheta_neg_conj _ _ h21, hshift, hshift, ← mul_assoc, ← mul_assoc]
    have hp1 := hphase 61 23 ⟨-2, by norm_num⟩
    have hp2 := hphase 47 37 ⟨-2, by norm_num⟩
    simp only [Int.cast_ofNat] at hp1 hp2
    rw [hp1, hp2]

private lemma unaryTheta_21_shift (k : ℤ) (hk : Odd k) (τ : ℂ) :
    unaryTheta ((k : ℝ) / 42) (1 / 2) (21 * (τ + 1)) =
      ee (((k : ℝ) ^ 2 / 168 : ℝ) : ℂ) * unaryTheta ((k : ℝ) / 42) (1 / 2) (21 * τ) := by
  unfold unaryTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  unfold MockTheta.LerchSums.unaryThetaTerm
  rw [mul_left_comm (ee _)]
  congr 1
  rw [ee, ← Complex.exp_add]
  obtain ⟨r, hr⟩ := hk
  let m : ℤ := 10 * n ^ 2 + n * r + n * (n + 1) / 2
  have hm_eq : (21 : ℤ) * n ^ 2 + k * n = 2 * (10 * n ^ 2 + n * r + n * (n + 1) / 2) := by
    have heven : Even (n * (n + 1)) := Int.even_mul_succ_self n
    obtain ⟨t, ht⟩ := heven
    have hdiv : n * (n + 1) / 2 = t := by omega
    rw [hdiv, hr]; linear_combination ht
  have harg : π * I * (((n : ℝ) + (k : ℝ) / 42 : ℝ) : ℂ) ^ 2 * (21 * (τ + 1)) +
      2 * π * I * (((n : ℝ) + (k : ℝ) / 42 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      (2 * π * I * (((k : ℝ) ^ 2 / 168 : ℝ) : ℂ) +
        (π * I * (((n : ℝ) + (k : ℝ) / 42 : ℝ) : ℂ) ^ 2 * (21 * τ) +
          2 * π * I * (((n : ℝ) + (k : ℝ) / 42 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) +
      (m : ℂ) * (2 * π * I) := by
    have hmC : ((21 * n ^ 2 + k * n : ℤ) : ℂ) = (2 : ℂ) * (m : ℂ) := by
      dsimp only [m]; exact_mod_cast hm_eq
    push_cast at hmC ⊢
    linear_combination (π * I) * hmC
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma unaryTheta_pair_ne_zero (c₁ c₂ : ℂ) (a₁ a₂ : ℝ) (n₁ : ℤ)
    (hc₁ : c₁ ≠ 0) (ha₁ : (n₁ : ℝ) + a₁ ≠ 0)
    (hstrict₁ : ∀ n : ℤ, n ≠ n₁ → ((n₁ : ℝ) + a₁) ^ 2 + (1 / 21 : ℝ) ≤ ((n : ℝ) + a₁) ^ 2)
    (hstrict₂ : ∀ n : ℤ, ((n₁ : ℝ) + a₁) ^ 2 + (1 / 21 : ℝ) ≤ ((n : ℝ) + a₂) ^ 2) :
    ∃ τ : ℍ, c₁ * unaryTheta a₁ (1 / 2) (21 * (τ : ℂ)) +
      c₂ * unaryTheta a₂ (1 / 2) (21 * (τ : ℂ)) ≠ 0 := by
  classical
  have hnorm_term : ∀ (a : ℝ) (n : ℤ) (y : ℝ),
      ‖MockTheta.LerchSums.unaryThetaTerm a (1 / 2) n ((21 : ℂ) * ((y : ℂ) * I))‖ =
        |(n : ℝ) + a| * Real.exp (-21 * π * ((n : ℝ) + a) ^ 2 * y) := fun a n y ↦ by
    unfold MockTheta.LerchSums.unaryThetaTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    have hI2 : I ^ 2 = -1 := I_sq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pow_two, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have h21_1 : (0 : ℝ) < ((21 : ℂ) * ((1 : ℝ) * I)).im := by simp
  have hS₁ : Summable (fun n : ℤ ↦ |(n : ℝ) + a₁| * Real.exp (-21 * π * ((n : ℝ) + a₁) ^ 2)) := by
    have h := MockTheta.LerchSums.unaryTheta_summable a₁ (1 / 2) h21_1
    refine h.congr fun n ↦ ?_
    simpa [mul_one] using hnorm_term a₁ n 1
  have hS₂ : Summable (fun n : ℤ ↦ |(n : ℝ) + a₂| * Real.exp (-21 * π * ((n : ℝ) + a₂) ^ 2)) := by
    have h := MockTheta.LerchSums.unaryTheta_summable a₂ (1 / 2) h21_1
    refine h.congr fun n ↦ ?_
    simpa [mul_one] using hnorm_term a₂ n 1
  set e₀ : ℝ := ((n₁ : ℝ) + a₁) ^ 2
  set S : ℝ := ‖c₁‖ * (∑' n : ℤ, |(n : ℝ) + a₁| * Real.exp (-21 * π * ((n : ℝ) + a₁) ^ 2)) +
    ‖c₂‖ * (∑' n : ℤ, |(n : ℝ) + a₂| * Real.exp (-21 * π * ((n : ℝ) + a₂) ^ 2))
  have hS_nonneg : 0 ≤ S := add_nonneg
    (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity))
    (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity))
  set a₀ : ℝ := ‖c₁‖ * |(n₁ : ℝ) + a₁| * Real.exp (-21 * π * e₀)
  have ha₀_pos : 0 < a₀ := mul_pos (mul_pos (norm_pos_iff.mpr hc₁) (abs_pos.mpr ha₁)) (Real.exp_pos _)
  let y : ℝ := max 1 (1 + Real.log ((S + 1) / a₀) / π + 1)
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  let τ : ℍ := ⟨(y : ℂ) * I, by simp [hy_pos]⟩
  refine ⟨τ, ?_⟩
  have h21y : 0 < ((21 : ℂ) * (τ : ℂ)).im := by simp [τ]; linarith
  have hsu₁ := (MockTheta.LerchSums.unaryTheta_summable a₁ (1 / 2) h21y).of_norm
  have hsu₂ := (MockTheta.LerchSums.unaryTheta_summable a₂ (1 / 2) h21y).of_norm
  have hsplit : unaryTheta a₁ (1 / 2) (21 * (τ : ℂ)) =
      MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n₁ (21 * (τ : ℂ)) +
        ∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ)) :=
    hsu₁.tsum_eq_add_tsum_ite n₁
  have hlead : ‖c₁ * MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n₁ (21 * (τ : ℂ))‖ =
      a₀ * Real.exp (-21 * π * e₀ * (y - 1)) := by
    rw [norm_mul, hnorm_term a₁ n₁ y]
    simp only [a₀, e₀, mul_assoc]
    congr 2
    rw [← Real.exp_add]; congr 1; ring
  have hbound_exp : ∀ (a : ℝ) (n : ℤ), e₀ + 1 / 21 ≤ ((n : ℝ) + a) ^ 2 →
      Real.exp (-21 * π * ((n : ℝ) + a) ^ 2 * y) ≤
        Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
          Real.exp (-21 * π * ((n : ℝ) + a) ^ 2) := by
    intro a n hge
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy0 : 0 ≤ y - 1 := by linarith
    have hdiff : 0 ≤ ((n : ℝ) + a) ^ 2 - (e₀ + 1 / 21) := by linarith
    nlinarith [Real.pi_pos, mul_nonneg hdiff hy0]
  have htail₁ :
      ‖∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))‖ ≤
        Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
          ∑' n : ℤ, |(n : ℝ) + a₁| * Real.exp (-21 * π * ((n : ℝ) + a₁) ^ 2) := by
    have hsn : Summable (fun n : ℤ ↦
        ‖if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl) (MockTheta.LerchSums.unaryTheta_summable a₁ (1 / 2) h21y)
    calc
      ‖∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))‖
          ≤ ∑' n : ℤ, ‖if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℤ, Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
            (|(n : ℝ) + a₁| * Real.exp (-21 * π * ((n : ℝ) + a₁) ^ 2)) := by
            refine hsn.tsum_le_tsum (fun n ↦ ?_) (hS₁.mul_left _)
            by_cases hn : n = n₁
            · simp only [hn, ↓reduceIte, norm_zero]; positivity
            · simp only [hn, ↓reduceIte]
              rw [hnorm_term a₁ n y]
              have hb := hbound_exp a₁ n (hstrict₁ n hn)
              have hmul := mul_le_mul_of_nonneg_left hb (abs_nonneg ((n : ℝ) + a₁))
              linarith
      _ = _ := tsum_mul_left
  have htail₂ :
      ‖unaryTheta a₂ (1 / 2) (21 * (τ : ℂ))‖ ≤
        Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
          ∑' n : ℤ, |(n : ℝ) + a₂| * Real.exp (-21 * π * ((n : ℝ) + a₂) ^ 2) := by
    have hsn := MockTheta.LerchSums.unaryTheta_summable a₂ (1 / 2) h21y
    calc
      ‖unaryTheta a₂ (1 / 2) (21 * (τ : ℂ))‖
          ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.unaryThetaTerm a₂ (1 / 2) n (21 * (τ : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℤ, Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
            (|(n : ℝ) + a₂| * Real.exp (-21 * π * ((n : ℝ) + a₂) ^ 2)) := by
            refine hsn.tsum_le_tsum (fun n ↦ ?_) (hS₂.mul_left _)
            rw [hnorm_term a₂ n y]
            have hb := hbound_exp a₂ n (hstrict₂ n)
            have hmul := mul_le_mul_of_nonneg_left hb (abs_nonneg ((n : ℝ) + a₂))
            linarith
      _ = _ := tsum_mul_left
  have htail_tot :
      ‖c₁ * (∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))) +
        c₂ * unaryTheta a₂ (1 / 2) (21 * (τ : ℂ))‖ ≤
      Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) * S := by
    calc
      ‖c₁ * (∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))) +
          c₂ * unaryTheta a₂ (1 / 2) (21 * (τ : ℂ))‖
          ≤ ‖c₁‖ * ‖∑' n : ℤ, if n = n₁ then 0 else MockTheta.LerchSums.unaryThetaTerm a₁ (1 / 2) n (21 * (τ : ℂ))‖ +
            ‖c₂‖ * ‖unaryTheta a₂ (1 / 2) (21 * (τ : ℂ))‖ := by
              rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖c₁‖ * (Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
            ∑' n : ℤ, |(n : ℝ) + a₁| * Real.exp (-21 * π * ((n : ℝ) + a₁) ^ 2)) +
          ‖c₂‖ * (Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) *
            ∑' n : ℤ, |(n : ℝ) + a₂| * Real.exp (-21 * π * ((n : ℝ) + a₂) ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left htail₁ (norm_nonneg _))
              (mul_le_mul_of_nonneg_left htail₂ (norm_nonneg _))
      _ = Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) * S := by
            simp only [S]; ring
  have hlt : Real.exp (-π * (y - 1)) * Real.exp (-21 * π * e₀ * (y - 1)) * S <
      a₀ * Real.exp (-21 * π * e₀ * (y - 1)) := by
    rw [mul_right_comm]
    apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
    have hy_ge : 1 + Real.log ((S + 1) / a₀) / π + 1 ≤ y := le_max_right _ _
    have harg : Real.log ((S + 1) / a₀) < π * (y - 1) := by
      have h1 : Real.log ((S + 1) / a₀) / π < y - 1 := by linarith
      linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
    have hexp_gt : (S + 1) / a₀ < Real.exp (π * (y - 1)) := by
      calc (S + 1) / a₀ = Real.exp (Real.log ((S + 1) / a₀)) :=
            (Real.exp_log (div_pos (by linarith) ha₀_pos)).symm
        _ < Real.exp (π * (y - 1)) := Real.exp_lt_exp.mpr harg
    have hinv : Real.exp (-π * (y - 1)) * ((S + 1) / a₀) < 1 := by
      rw [show -π * (y - 1) = -(π * (y - 1)) by ring, Real.exp_neg]
      rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]; exact hexp_gt
    have hS1 : Real.exp (-π * (y - 1)) * S < Real.exp (-π * (y - 1)) * (S + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    have hSa : Real.exp (-π * (y - 1)) * (S + 1) < a₀ := by
      have := mul_lt_mul_of_pos_right hinv ha₀_pos
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ ha₀_pos.ne'] at this; exact this
    exact lt_trans hS1 hSa
  intro hzero
  rw [hsplit, mul_add, add_assoc] at hzero
  have hneg := eq_neg_of_add_eq_zero_right hzero
  rw [hneg, norm_neg, hlead] at htail_tot
  linarith

/-- **Theorem 12.5.1** (`p14:thm:seventh`). The completed seventh-order vector `H₇ = F₇ - G₇`
(`MockTheta.SeventhOrder.H7`) transforms with `ν_θ` on `Γ(74088)`:
`H_{7, j}(γ • τ) = ν_θ(γ) √(c τ + d) H_{7, j}(τ)` for all `γ ∈ Γ(74088)`, `j ∈ Fin 3`, `τ ∈ ℍ`. -/
theorem vector_principal {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 74088)
    (j : Fin 3) (τ : ℍ) :
    H7 ((γ • τ : ℍ) : ℂ) j =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * H7 (τ : ℂ) j := by
  let Ghat : ℂ → Fin 3 → ℂ := fun z i ↦ -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.g7 z i
  let ρT : Matrix (Fin 3) (Fin 3) ℂ := MockTheta.SeventhOrder.T7Diag
  let ρS : Matrix (Fin 3) (Fin 3) ℂ := cexp (-(π * I / 4)) • MockTheta.SeventhOrder.M7C
  have hρT : IsUnit ρT.det := by
    rw [isUnit_iff_ne_zero]
    simp only [ρT, MockTheta.SeventhOrder.T7Diag, Matrix.det_diagonal, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _))
      (zpow_ne_zero _ (Complex.exp_ne_zero _))) (zpow_ne_zero _ (Complex.exp_ne_zero _))
  have hρS : IsUnit ρS.det := by
    rw [isUnit_iff_ne_zero]
    have hM2 : MockTheta.SeventhOrder.M7C * MockTheta.SeventhOrder.M7C = 1 := by
      ext i k
      simp only [MockTheta.SeventhOrder.M7C, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum]
      have h := congrFun (congrFun MockTheta.SeventhOrder.M7_sq.2 i) k
      simp only [Matrix.mul_apply] at h
      rw [h]
      by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
    have hMdet : MockTheta.SeventhOrder.M7C.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hM2
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    simp only [ρS, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 3 (Complex.exp_ne_zero _)) hMdet
  have hHT : ∀ (i : Fin 3) (w : ℍ),
      slashHalf (fun u : ℍ ↦ H7 (u : ℂ) i) ModularGroup.T w = (ρT *ᵥ H7 (w : ℂ)) i := by
    intro i w
    unfold slashHalf
    dsimp only
    have hTact : ((ModularGroup.T • w : ℍ) : ℂ) = (w : ℂ) + 1 := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.T 0 0 = 1 := rfl
      have h01 : ModularGroup.T 0 1 = 1 := rfl
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h00, h01, h10, h11]; simp
    have hsq1 : sqrtBranch ((ModularGroup.T 1 0 : ℂ) * (w : ℂ) + (ModularGroup.T 1 1 : ℂ)) = 1 := by
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h10, h11]; simp only [Int.cast_zero, zero_mul, Int.cast_one, zero_add]
      exact MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp) (by ring)
    rw [hsq1, inv_one, one_mul, hTact]
    exact congrFun (MockTheta.SeventhOrder.H7_T w.im_pos) i
  have hHS : ∀ (i : Fin 3) (w : ℍ),
      slashHalf (fun u : ℍ ↦ H7 (u : ℂ) i) ModularGroup.S w = (ρS *ᵥ H7 (w : ℂ)) i := by
    intro i w
    unfold slashHalf
    dsimp only
    have hSact : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.S 0 0 = 0 := rfl
      have h01 : ModularGroup.S 0 1 = -1 := rfl
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h00, h01, h10, h11]; simp
    have hden : (ModularGroup.S 1 0 : ℂ) * (w : ℂ) + (ModularGroup.S 1 1 : ℂ) = (w : ℂ) := by
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h10, h11]; simp
    rw [hSact, hden]
    have hS := congrFun (MockTheta.SeventhOrder.H7_S w.im_pos) i
    rw [hS, Pi.smul_apply, smul_eq_mul, (MockTheta.LerchSums.sqrt_neg_I_mul w).1]
    have hwne : sqrtBranch (w : ℂ) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (UpperHalfPlane.ne_zero w)
    simp only [ρS, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    field_simp [hwne]
  have hxi : ∀ (i : Fin 3) (w : ℍ), xiHalf (fun z ↦ H7 z i) (w : ℂ) = Ghat (w : ℂ) i := by
    intro i w
    unfold xiHalf
    rw [(MockTheta.SeventhOrder.G7_dbar w.im_pos i).2, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, conj_g7_neg_conj w.im_pos i]
    have hsq : (Real.sqrt (w : ℂ).im : ℂ) * (Real.sqrt (21 / (2 * (w : ℂ).im)) : ℂ) =
        (Real.sqrt 42 / 2 : ℝ) := by
      have hw0 : (0 : ℝ) ≤ (w : ℂ).im := w.im_pos.le
      have hR : Real.sqrt (w : ℂ).im * Real.sqrt (21 / (2 * (w : ℂ).im)) = Real.sqrt 42 / 2 := by
        rw [← Real.sqrt_mul hw0]
        have heq : (w : ℂ).im * (21 / (2 * (w : ℂ).im)) = 42 / 4 := by
          field_simp [w.im_pos.ne']; ring
        rw [heq, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      exact_mod_cast hR
    dsimp only [Ghat]
    have hI2 : I ^ 2 = -1 := I_sq
    push_cast at hsq ⊢
    linear_combination (2 * I * I * MockTheta.SeventhOrder.g7 (w : ℂ) i) * hsq +
      ((Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.g7 (w : ℂ) i) * hI2
  have hGhat_hol : ∀ i : Fin 3, DifferentiableOn ℂ (fun z ↦ Ghat z i) {z : ℂ | 0 < z.im} := by
    have hu : ∀ a b : ℝ, DifferentiableOn ℂ (fun z : ℂ ↦ unaryTheta a b (21 * z)) {z : ℂ | 0 < z.im} :=
      fun a b ↦ (MockTheta.LerchSums.unaryTheta_differentiableOn a b).comp
        (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ (21 : ℂ) * z) {z : ℂ | 0 < z.im})
        (fun z hz ↦ by show 0 < ((21 : ℂ) * z).im; simp; exact hz)
    have hpair : ∀ (c₀ c₁ c₂ : ℂ) (a₁ a₂ : ℝ),
        DifferentiableOn ℂ (fun z : ℂ ↦ c₀ * (c₁ * unaryTheta a₁ (1 / 2) (21 * z) +
          c₂ * unaryTheta a₂ (1 / 2) (21 * z))) {z : ℂ | 0 < z.im} := fun c₀ c₁ c₂ a₁ a₂ ↦
      (differentiableOn_const c₀).mul
        (((differentiableOn_const c₁).mul (hu a₁ (1 / 2))).add
          ((differentiableOn_const c₂).mul (hu a₂ (1 / 2))))
    intro i
    fin_cases i
    · exact hpair _ _ _ _ _
    · exact hpair _ _ _ _ _
    · exact hpair _ _ _ _ _
  have hGhat_indep : LinearIndependent ℂ (fun i : Fin 3 ↦ fun w : ℍ ↦ Ghat (w : ℂ) i) := by
    let eig : Fin 3 → ℂ := ![ee (1 / 168 : ℂ), ee (121 / 168 : ℂ), ee (25 / 168 : ℂ)]
    have heig_inj : Function.Injective eig := by
      have hne : ∀ a b : ℝ, 0 < b - a → b - a < 1 → ee (a : ℂ) ≠ ee (b : ℂ) := by
        intro a b hpos hlt heq
        have h1 : cexp (2 * π * I * ((b - a : ℝ) : ℂ)) = 1 := by
          simp only [ee] at heq
          rw [show 2 * π * I * ((b - a : ℝ) : ℂ) = 2 * π * I * (b : ℂ) - 2 * π * I * (a : ℂ) by
            push_cast; ring, Complex.exp_sub, ← heq, div_self (Complex.exp_ne_zero _)]
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hmC : ((b - a : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hm)
        have hmR : b - a = (m : ℝ) := by exact_mod_cast hmC
        have h0 : (0 : ℤ) < m := by
          have : (0 : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast this
        have h1' : m < 1 := by
          have : (m : ℝ) < 1 := by linarith
          exact_mod_cast this
        omega
      intro i₁ i₂ h
      fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exfalso
      · exact hne (1 / 168) (121 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h)
      · exact hne (1 / 168) (25 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h)
      · exact hne (1 / 168) (121 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h.symm)
      · exact hne (25 / 168) (121 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h.symm)
      · exact hne (1 / 168) (25 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h.symm)
      · exact hne (25 / 168) (121 / 168) (by norm_num) (by norm_num) (by simpa [eig] using h)
    have hee_mod : ∀ (a b : ℂ) (m : ℤ), a = b + (m : ℂ) → ee a = ee b := by
      intro a b m hab
      simp only [ee, hab]
      rw [mul_add, Complex.exp_add, show 2 * π * I * (m : ℂ) = (m : ℂ) * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hu_shift : ∀ (i : Fin 3) (w : ℍ),
        Ghat (⟨(w : ℂ) + 1, by simpa using w.im_pos⟩ : ℍ) i = eig i * Ghat (w : ℂ) i := by
      intro i w
      dsimp only [Ghat]
      fin_cases i
      · show -(Real.sqrt 42 : ℂ) *
            (MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) (21 * ((w : ℂ) + 1)) +
              MockTheta.SeventhOrder.zeta 84 * unaryTheta (41 / 42) (1 / 2) (21 * ((w : ℂ) + 1))) = _
        have h1 := unaryTheta_21_shift 13 ⟨6, by norm_num⟩ (w : ℂ)
        have h2 := unaryTheta_21_shift 41 ⟨20, by norm_num⟩ (w : ℂ)
        norm_num at h1 h2
        rw [h1, h2, hee_mod (169 / 168) (1 / 168) 1 (by norm_num),
          hee_mod (1681 / 168) (1 / 168) 10 (by norm_num)]
        simp [eig, MockTheta.SeventhOrder.g7]; ring
      · show -(Real.sqrt 42 : ℂ) *
            (MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ) * unaryTheta (11 / 42) (1 / 2) (21 * ((w : ℂ) + 1)) +
              MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ) * unaryTheta (25 / 42) (1 / 2) (21 * ((w : ℂ) + 1))) = _
        have h1 := unaryTheta_21_shift 11 ⟨5, by norm_num⟩ (w : ℂ)
        have h2 := unaryTheta_21_shift 25 ⟨12, by norm_num⟩ (w : ℂ)
        norm_num at h1 h2
        rw [h1, h2, hee_mod (625 / 168) (121 / 168) 3 (by norm_num)]
        simp [eig, MockTheta.SeventhOrder.g7]; ring
      · show -(Real.sqrt 42 : ℂ) *
            (MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ) * unaryTheta (23 / 42) (1 / 2) (21 * ((w : ℂ) + 1)) +
              MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ) * unaryTheta (37 / 42) (1 / 2) (21 * ((w : ℂ) + 1))) = _
        have h1 := unaryTheta_21_shift 23 ⟨11, by norm_num⟩ (w : ℂ)
        have h2 := unaryTheta_21_shift 37 ⟨18, by norm_num⟩ (w : ℂ)
        norm_num at h1 h2
        rw [h1, h2, hee_mod (529 / 168) (25 / 168) 3 (by norm_num),
          hee_mod (1369 / 168) (25 / 168) 8 (by norm_num)]
        simp [eig, MockTheta.SeventhOrder.g7]; ring
    have hu_nz : ∀ i : Fin 3, ∃ w : ℍ, Ghat (w : ℂ) i ≠ 0 := by
      have hsq42 : -(Real.sqrt 42 : ℂ) ≠ 0 := by
        simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 42 by norm_num)]
      intro i
      fin_cases i
      · obtain ⟨w, hw⟩ := unaryTheta_pair_ne_zero (MockTheta.SeventhOrder.zeta 84)
          (MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ)) (41 / 42) (13 / 42) (-1)
          (Complex.exp_ne_zero _) (by norm_num)
          (fun n hn ↦ by
            rcases (show (0 : ℤ) ≤ n ∨ n ≤ -2 by omega) with h | h
            · have hR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -2 := by exact_mod_cast h
              nlinarith)
          (fun n ↦ by
            rcases (show (0 : ℤ) ≤ n ∨ n ≤ -1 by omega) with h | h
            · have hR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -1 := by exact_mod_cast h
              nlinarith)
        exact ⟨w, mul_ne_zero hsq42 (by simpa [MockTheta.SeventhOrder.g7, add_comm] using hw)⟩
      · obtain ⟨w, hw⟩ := unaryTheta_pair_ne_zero (MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ))
          (MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ)) (11 / 42) (25 / 42) 0
          (zpow_ne_zero _ (Complex.exp_ne_zero _)) (by norm_num)
          (fun n hn ↦ by
            rcases (show (1 : ℤ) ≤ n ∨ n ≤ -1 by omega) with h | h
            · have hR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -1 := by exact_mod_cast h
              nlinarith)
          (fun n ↦ by
            rcases (show (0 : ℤ) ≤ n ∨ n ≤ -1 by omega) with h | h
            · have hR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -1 := by exact_mod_cast h
              nlinarith)
        exact ⟨w, mul_ne_zero hsq42 (by simpa [MockTheta.SeventhOrder.g7] using hw)⟩
      · obtain ⟨w, hw⟩ := unaryTheta_pair_ne_zero (MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ))
          (MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ)) (37 / 42) (23 / 42) (-1)
          (zpow_ne_zero _ (Complex.exp_ne_zero _)) (by norm_num)
          (fun n hn ↦ by
            rcases (show (0 : ℤ) ≤ n ∨ n ≤ -2 by omega) with h | h
            · have hR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -2 := by exact_mod_cast h
              nlinarith)
          (fun n ↦ by
            rcases (show (0 : ℤ) ≤ n ∨ n ≤ -1 by omega) with h | h
            · have hR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n : ℝ) ≤ -1 := by exact_mod_cast h
              nlinarith)
        exact ⟨w, mul_ne_zero hsq42 (by simpa [MockTheta.SeventhOrder.g7, add_comm] using hw)⟩
    exact linearIndependent_of_translation_eigen (fun i w ↦ Ghat (w : ℂ) i) hu_nz eig heig_inj hu_shift
  have hGhat_law : ∀ γ' ∈ CongruenceSubgroup.Gamma 74088, ∀ (i : Fin 3) (w : ℍ),
      slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) i) γ' w = nuTheta γ' * Ghat (w : ℂ) i := by
    have hup := (unary_principal (N := 42) (M := 21) (by norm_num) ⟨21, by norm_num⟩ (by norm_num)).2 (r := 2)
    have h74 : 2 * 42 ^ 2 * 21 = 74088 := by norm_num
    rw [h74] at hup
    intro γ' hγ' i w
    fin_cases i
    · have hG := hup ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ),
          -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84] ![13, 41] ![21, 21] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 0) =
          (fun u : ℍ ↦ ∑ k : Fin 2,
            ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (-13 : ℤ),
              -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84] k *
            unaryTheta ((![13, 41] k : ℤ) / (42 : ℕ)) ((![21, 21] k : ℤ) / (42 : ℕ))
              ((21 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.SeventhOrder.g7, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num; ring
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 0) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 0) w
      rw [hfn]; exact hG
    · have hG := hup ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ),
          -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ)] ![11, 25] ![21, 21] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 1) =
          (fun u : ℍ ↦ ∑ k : Fin 2,
            ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (73 : ℤ),
              -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (59 : ℤ)] k *
            unaryTheta ((![11, 25] k : ℤ) / (42 : ℕ)) ((![21, 21] k : ℤ) / (42 : ℕ))
              ((21 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.SeventhOrder.g7, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num; ring
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 1) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 1) w
      rw [hfn]; exact hG
    · have hG := hup ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ),
          -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ)] ![23, 37] ![21, 21] γ' hγ' w
      have hfn : (fun u : ℍ ↦ Ghat (u : ℂ) 2) =
          (fun u : ℍ ↦ ∑ k : Fin 2,
            ![-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (61 : ℤ),
              -(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (47 : ℤ)] k *
            unaryTheta ((![23, 37] k : ℤ) / (42 : ℕ)) ((![21, 21] k : ℤ) / (42 : ℕ))
              ((21 : ℕ) * (u : ℂ))) := by
        funext u
        simp only [Ghat, MockTheta.SeventhOrder.g7, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num; ring
      change slashThreeHalves (fun u : ℍ ↦ Ghat (u : ℂ) 2) γ' w =
        nuTheta γ' * (fun u : ℍ ↦ Ghat (u : ℂ) 2) w
      rw [hfn]; exact hG
  exact (vector_multiplier_from_shadow H7 Ghat MockTheta.SeventhOrder.H7_modular.1
    ρT ρS hρT hρS hHT hHS hxi hGhat_hol hGhat_indep
    (by norm_num) ⟨9261, by norm_num⟩ hGhat_law γ hγ j τ).2

/-- Completion `ĥ_{ℱ₀}(τ) := H_{7, 1}(τ)` (Corollary `12.5.2`). -/
noncomputable def hHat_sevF0 (τ : ℍ) : ℂ := H7 (τ : ℂ) 0

/-- Completion `ĥ_{ℱ₂}(τ) := H_{7, 2}(τ)` (Corollary `12.5.2`). -/
noncomputable def hHat_sevF2 (τ : ℍ) : ℂ := H7 (τ : ℂ) 1

/-- Completion `ĥ_{ℱ₁}(τ) := H_{7, 3}(τ)` (Corollary `12.5.2`). -/
noncomputable def hHat_sevF1 (τ : ℍ) : ℂ := H7 (τ : ℂ) 2

/-- **Corollary 12.5.2** (`p14:cor:sevenfun`). The three seventh-order completions
`ĥ_{ℱ₀} = H_{7,1}`, `ĥ_{ℱ₂} = H_{7,2}`, `ĥ_{ℱ₁} = H_{7,3}` have holomorphic parts
`q^{-1/168} ℱ₀`, `q^{47/168} ℱ₂`, `q^{-25/168} ℱ₁` and satisfy `ĥ | γ = ν_θ(γ) ĥ` on `Γ(74088)`. -/
theorem functions_principal :
    (∀ τ : ℍ,
      hHat_sevF0 τ + G7 (τ : ℂ) 0 =
        ee (-(1 / 168 : ℂ) * (τ : ℂ)) * MockTheta.SeventhOrder.F0 (ee (τ : ℂ)) ∧
      hHat_sevF2 τ + G7 (τ : ℂ) 1 =
        ee ((47 / 168 : ℂ) * (τ : ℂ)) * MockTheta.SeventhOrder.F2 (ee (τ : ℂ)) ∧
      hHat_sevF1 τ + G7 (τ : ℂ) 2 =
        ee (-(25 / 168 : ℂ) * (τ : ℂ)) * MockTheta.SeventhOrder.F1 (ee (τ : ℂ))) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 74088, ∀ τ : ℍ,
      slashHalf hHat_sevF0 γ τ = nuTheta γ * hHat_sevF0 τ ∧
      slashHalf hHat_sevF2 γ τ = nuTheta γ * hHat_sevF2 τ ∧
      slashHalf hHat_sevF1 γ τ = nuTheta γ * hHat_sevF1 τ) := by
  refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · have hF := MockTheta.SeventhOrder.F7_eq_H7_add_G7 τ.im_pos
    have h0 := (congrFun hF 0).symm
    have h1 := (congrFun hF 1).symm
    have h2 := (congrFun hF 2).symm
    refine ⟨?_, ?_, ?_⟩
    · simpa [hHat_sevF0, MockTheta.SeventhOrder.F7, ee, neg_div, mul_assoc] using h0
    · simpa [hHat_sevF2, MockTheta.SeventhOrder.F7, ee, mul_assoc] using h1
    · simpa [hHat_sevF1, MockTheta.SeventhOrder.F7, ee, neg_div, mul_assoc] using h2
  · have hslash : ∀ j : Fin 3,
        slashHalf (fun w : ℍ ↦ H7 (w : ℂ) j) γ τ = nuTheta γ * H7 (τ : ℂ) j := fun j ↦ by
      unfold slashHalf
      dsimp only
      have hs_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
        intro h0
        have him : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)).im = 0 := by rw [h0]; simp
        simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero] at him
        have hc : (γ 1 0 : ℤ) = 0 := by
          have : (γ 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt τ.im_pos)
          exact_mod_cast this
        have hd : (γ 1 1 : ℤ) = 0 := by
          rw [hc] at h0; simp at h0; exact h0
        have hdet := γ.2
        rw [Matrix.det_fin_two] at hdet
        simp [hc, hd] at hdet
      have hsq : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
        fun h ↦ hs_ne (by
          rw [← MockTheta.LerchSums.sqrtBranch_sq ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)), h]; ring)
      rw [vector_principal hγ j τ]
      field_simp [hsq]
    exact ⟨hslash 0, hslash 1, hslash 2⟩

end MockTheta.ThirdSeventhVectors.Seventh
