import Mathlib

/-!
# Wirtinger derivatives and the Cauchy–Riemann bridge

Shared definitions (used by `LerchSums`, `ThirdOrder`, `SeventhOrder`, `FifthOrder`, `SeventeenFunctions`, `HarmonicMaass` and `ThirdSeventhVectors`).
TeX: Remark `p1:rem:wirtinger` (Chapter 2, §2.5 The correction term `R`).

For `f : ℂ → ℂ`, real-differentiable at `u`, with `L = fderiv ℝ f u`
(so `∂f/∂x = L 1`, `∂f/∂y = L i`):
`∂f/∂ū = ½ (∂_x + i ∂_y) f = (L 1 + i L i) / 2` (`wirtingerUBar`) and
`∂f/∂u = ½ (∂_x - i ∂_y) f = (L 1 - i L i) / 2` (`wirtingerU`).
The file proves the Cauchy–Riemann bridge (the input "holomorphy of a `C¹` function with
`∂_{τ̄} = 0`" of the TeX's table of standard inputs) and the two identities of the remark: with
`τ = x + i y ∈ ℍ`, `u = a τ - b` (`a, b ∈ ℝ`) and `∂_a, ∂_b` the partial derivatives of
`(a, b) ↦ f (a τ - b)`, `∂/∂ū = (i / 2y) (∂_a + τ ∂_b)` and `∂/∂u = (-i / 2y) (∂_a + τ̄ ∂_b)`.

## Main declarations
* `MockTheta.LerchSums.wirtingerUBar`, `MockTheta.LerchSums.wirtingerU` — the Wirtinger derivatives.
* `MockTheta.LerchSums.wirtingerUBar_eq_zero_iff` — `∂f/∂ū (u) = 0 ↔ f` is complex-differentiable at `u`
  (for `f` real-differentiable at `u`).
* `MockTheta.LerchSums.differentiableOn_of_wirtingerUBar_eq_zero` — the version on open sets.
* `MockTheta.LerchSums.wirtingerU_eq_deriv` — `∂f/∂u = f'` for holomorphic `f`.
* `MockTheta.LerchSums.wirtingerUBar_eq_partial_ab`, `MockTheta.LerchSums.wirtingerU_eq_partial_ab` — the
  two identities of Remark `p1:rem:wirtinger`.

## Numbered statements
None; the remark has no row of its own. The file is a dependency of row 2.5.7
`correctionR_summable_and_derivs`. The remark's Lean note names `MockTheta.wirtingerU`,
`MockTheta.wirtingerUBar`; here they are `MockTheta.LerchSums.wirtingerU`, `MockTheta.LerchSums.wirtingerUBar`.
-/

namespace MockTheta.LerchSums

open Complex
open scoped UpperHalfPlane ComplexConjugate

/-- The anti-holomorphic Wirtinger derivative `∂f/∂ū = ½ (∂_x + i ∂_y) f`. -/
noncomputable def wirtingerUBar (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (fderiv ℝ f u 1 + I * fderiv ℝ f u I) / 2

/-- The holomorphic Wirtinger derivative `∂f/∂u = ½ (∂_x - i ∂_y) f`. -/
noncomputable def wirtingerU (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (fderiv ℝ f u 1 - I * fderiv ℝ f u I) / 2

/-- An `ℝ`-linear map `ℂ → ℂ` is determined by its values at `1` and `i`. -/
theorem realLinear_apply (L : ℂ →L[ℝ] ℂ) (z : ℂ) : L z = z.re * L 1 + z.im * L I := by
  conv_lhs => rw [← re_add_im z]
  rw [show (z.re : ℂ) + z.im * I = z.re • (1 : ℂ) + z.im • I by simp [real_smul],
    map_add, map_smul, map_smul, real_smul, real_smul]

/-! ## The Cauchy–Riemann bridge -/

/-- For complex-differentiable `f`, the `ℝ`-derivative is `ℂ`-linear: `L i = i L 1`. -/
private lemma fderiv_I_of_differentiableAt {f : ℂ → ℂ} {u : ℂ} (h : DifferentiableAt ℂ f u) :
    fderiv ℝ f u I = I * fderiv ℝ f u 1 := by
  rw [h.fderiv_restrictScalars ℝ]
  simp

/-- Holomorphic functions have `∂f/∂ū = 0`. -/
theorem wirtingerUBar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {u : ℂ}
    (h : DifferentiableAt ℂ f u) : wirtingerUBar f u = 0 := by
  rw [wirtingerUBar, fderiv_I_of_differentiableAt h]
  linear_combination fderiv ℝ f u 1 / 2 * I_sq

/-- For holomorphic `f`, `∂f/∂u = f'`. -/
theorem wirtingerU_eq_deriv {f : ℂ → ℂ} {u : ℂ} (h : DifferentiableAt ℂ f u) :
    wirtingerU f u = deriv f u := by
  rw [wirtingerU, fderiv_I_of_differentiableAt h, ← fderiv_apply_one_eq_deriv,
    h.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  linear_combination -(fderiv ℂ f u 1) / 2 * I_sq

/-- **Cauchy–Riemann.** For `f` real-differentiable at `u`:
`∂f/∂ū (u) = 0` if and only if `f` is complex-differentiable at `u`. -/
theorem wirtingerUBar_eq_zero_iff {f : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℝ f u) :
    wirtingerUBar f u = 0 ↔ DifferentiableAt ℂ f u := by
  refine ⟨fun h ↦ ?_, wirtingerUBar_eq_zero_of_differentiableAt⟩
  set L := fderiv ℝ f u
  have hLI : L I = I * L 1 := by
    rw [wirtingerUBar] at h
    linear_combination (-2 * I) * h + L I * I_sq
  refine (differentiableAt_iff_restrictScalars ℝ hf).mpr
    ⟨(ContinuousLinearMap.id ℂ ℂ).smulRight (L 1), ?_⟩
  ext1 z
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [realLinear_apply L z, hLI]
  conv_lhs => rw [← re_add_im z]
  ring

/-- **Cauchy–Riemann on open sets.** A function that is real-differentiable on an open set `U`
with `∂f/∂ū = 0` on `U` is holomorphic on `U`. -/
theorem differentiableOn_of_wirtingerUBar_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (h0 : ∀ u ∈ U, wirtingerUBar f u = 0) :
    DifferentiableOn ℂ f U := fun u hu ↦
  ((wirtingerUBar_eq_zero_iff (hf.differentiableAt (hU.mem_nhds hu))).mp
    (h0 u hu)).differentiableWithinAt

/-! ## The two identities of Remark `p1:rem:wirtinger` -/

/-- The `a`-partial derivative of `(a, b) ↦ f (a τ - b)` is `L τ`, `L = fderiv ℝ f (a τ - b)`. -/
private lemma hasDerivAt_partial_a {f : ℂ → ℂ} (τ : ℂ) (a b : ℝ)
    (hf : DifferentiableAt ℝ f (a * τ - b)) :
    HasDerivAt (fun s : ℝ ↦ f (s * τ - b)) (fderiv ℝ f (a * τ - b) τ) a := by
  have hg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * τ - b) τ a :=
    (((hasDerivAt_id a).ofReal_comp.mul_const τ).sub_const (b : ℂ)).congr_deriv (by simp)
  exact hf.hasFDerivAt.comp_hasDerivAt a hg

/-- The `b`-partial derivative of `(a, b) ↦ f (a τ - b)` is `-L 1`, `L = fderiv ℝ f (a τ - b)`. -/
private lemma hasDerivAt_partial_b {f : ℂ → ℂ} (τ : ℂ) (a b : ℝ)
    (hf : DifferentiableAt ℝ f (a * τ - b)) :
    HasDerivAt (fun s : ℝ ↦ f (a * τ - s)) (-fderiv ℝ f (a * τ - b) 1) b := by
  have hg : HasDerivAt (fun s : ℝ ↦ (a : ℂ) * τ - s) (-1) b :=
    ((hasDerivAt_id b).ofReal_comp.const_sub ((a : ℂ) * τ)).congr_deriv (by simp)
  have h : HasDerivAt (fun s : ℝ ↦ f (a * τ - s)) (fderiv ℝ f (a * τ - b) (-1)) b :=
    hf.hasFDerivAt.comp_hasDerivAt b hg
  exact h.congr_deriv (map_neg _ _)

/-- **Remark `p1:rem:wirtinger`, first identity.** With `τ = x + i y ∈ ℍ` and `u = a τ - b`:
`∂f/∂ū = (i / 2y) (∂_a + τ ∂_b)`, where `∂_a, ∂_b` are the partial derivatives of
`(a, b) ↦ f (a τ - b)`. -/
theorem wirtingerUBar_eq_partial_ab (f : ℂ → ℂ) (τ : ℍ) (a b : ℝ)
    (hf : DifferentiableAt ℝ f (a * τ - b)) :
    wirtingerUBar f (a * τ - b) =
      I / (2 * τ.im) * (deriv (fun s : ℝ ↦ f (s * τ - b)) a +
        τ * deriv (fun s : ℝ ↦ f (a * τ - s)) b) := by
  have ha := hasDerivAt_partial_a (τ : ℂ) a b hf
  have hb := hasDerivAt_partial_b (τ : ℂ) a b hf
  rw [ha.deriv, hb.deriv, wirtingerUBar, realLinear_apply _ (τ : ℂ), UpperHalfPlane.coe_im]
  have hy : ((τ.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  set L := fderiv ℝ f (a * τ - b)
  set x := (τ : ℂ).re with hx
  set y := τ.im with hy'
  have hτ : (τ : ℂ) = x + y * I := by
    rw [hx, hy', ← UpperHalfPlane.coe_im]
    exact (re_add_im (τ : ℂ)).symm
  rw [hτ]
  field_simp
  linear_combination (y * L 1) * I_sq

/-- **Remark `p1:rem:wirtinger`, second identity.** With `τ = x + i y ∈ ℍ` and `u = a τ - b`:
`∂f/∂u = (-i / 2y) (∂_a + τ̄ ∂_b)`. -/
theorem wirtingerU_eq_partial_ab (f : ℂ → ℂ) (τ : ℍ) (a b : ℝ)
    (hf : DifferentiableAt ℝ f (a * τ - b)) :
    wirtingerU f (a * τ - b) =
      -I / (2 * τ.im) * (deriv (fun s : ℝ ↦ f (s * τ - b)) a +
        conj (τ : ℂ) * deriv (fun s : ℝ ↦ f (a * τ - s)) b) := by
  have ha := hasDerivAt_partial_a (τ : ℂ) a b hf
  have hb := hasDerivAt_partial_b (τ : ℂ) a b hf
  rw [ha.deriv, hb.deriv, wirtingerU, realLinear_apply _ (τ : ℂ), UpperHalfPlane.coe_im]
  have hy : ((τ.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  have hτ : conj (τ : ℂ) = (τ : ℂ).re - τ.im * I := by
    apply Complex.ext <;> simp
  set L := fderiv ℝ f (a * τ - b)
  rw [hτ]
  field_simp
  linear_combination (τ.im * L 1) * I_sq

end MockTheta.LerchSums
