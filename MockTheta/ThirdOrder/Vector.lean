import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Defs
import MockTheta.ThirdOrder.Theta
import MockTheta.ThirdOrder.Watson

/-!
# The vector `𝐅` and its modularity defect

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.4 The vector `𝐅` and its modularity defect; §3.6 The defect as a period integral.

Zwegers' vector `𝐅` built from `f`, `ω`, the Mordell-type integrals `j₁, j₂, j₃` and the defect vector
`𝐑`; Zwegers Lemma 3.2 (the `T`-law of `𝐅` and the second component of its `S`-law), the branch
identity for `√(-i(-1/w))`-type factors, and Zwegers Lemma 3.3: the defect is a period integral of the
unary theta vector `𝐠`, the integrals converging absolutely.

## Main declarations
* `MockTheta.ThirdOrder.thirdOrderVector` — the vector `𝐅` (Definition of §3.4).
* `MockTheta.ThirdOrder.jIntegrals`, `MockTheta.ThirdOrder.jIntegrals_integrable` — the integrals `j₁, j₂, j₃`.
* `MockTheta.ThirdOrder.defectVector` — the defect `𝐑`.
* `MockTheta.ThirdOrder.thirdOrderT`, `MockTheta.ThirdOrder.thirdOrderVector_transform` — Zwegers Lemma 3.2.
* `MockTheta.ThirdOrder.sqrt_neg_inv_identity` — the branch identity.
* `MockTheta.ThirdOrder.defect_eq_periodIntegral` — Zwegers Lemma 3.3.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.4.1`, `3.4.2`, `3.4.3`,
`3.4.4`, `3.6.3`, `3.6.4`.

Rows 3.6.1 (`p2:lem:gaussrecall`) and 3.6.2 (`p2:lem:pf3`) restate `LerchSums` statements and are not
redeclared: `MockTheta.LerchSums.gaussian_over_linear` (row 2.7.5) and
`MockTheta.LerchSums.hyperbolic_three_expansions`, `_cosh`, `_sinh` (row 2.7.8, from
`MockTheta.LerchSums.hyperbolic_partialFractions`, row 2.7.7), all in `MockTheta.LerchSums.Period`.
-/

namespace MockTheta.ThirdOrder

open Complex Real MeasureTheory Set Matrix
open MockTheta.LerchSums (sqrtBranch verticalRayIntegral)

/-! ### Row 3.4.1: Zwegers' vector `𝐅` (`p2:def:F`) -/

/-- **Definition 3.4.1** (`p2:def:F`, Zwegers Def. 3.1). For `τ ∈ ℍ`, `q = e^{2πiτ}`,
`𝐅(τ) = (q^{-1/24} f(q), 2 q^{1/3} ω(q^{1/2}), 2 q^{1/3} ω(-q^{1/2}))ᵀ` with `q^{1/2} = e^{πiτ}`,
`q^{1/3} = e^{2πiτ/3}`, `q^{-1/24} = e^{-πiτ/12}`. -/
noncomputable def thirdOrderVector (τ : ℂ) : Fin 3 → ℂ :=
  ![cexp (-π * I * τ / 12) * thirdOrder .f (cexp (2 * π * I * τ)),
    2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (cexp (π * I * τ)),
    2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (-cexp (π * I * τ))]

/-! ### Row 3.4.2: Mordell-type integrals (`p2:def:j`) -/

/-- Integrands of `j₁, j₂, j₃` (`p2:def:j`, Zwegers (3.5)), indexed by `0, 1, 2`:
`e^{3πiτx²} sin(2πτx)/sin(3πτx)`, `e^{3πiτx²} cos(πτx)/cos(3πτx)`,
`e^{3πiτx²} sin(πτx)/sin(3πτx)`. -/
noncomputable def jIntegrand (τ : ℂ) : Fin 3 → ℝ → ℂ :=
  ![fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (2 * π * τ * x) / Complex.sin (3 * π * τ * x)),
    fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.cos (π * τ * x) / Complex.cos (3 * π * τ * x)),
    fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (π * τ * x) / Complex.sin (3 * π * τ * x))]

/-- **Definition 3.4.2** (`p2:def:j`). `(j₁(τ), j₂(τ), j₃(τ)) = (∫_0^∞ …)` (indices `0, 1, 2`). -/
noncomputable def jIntegrals (τ : ℂ) : Fin 3 → ℂ :=
  fun k ↦ ∫ x in Ioi (0 : ℝ), jIntegrand τ k x

private lemma sin_sq_norm (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = (Real.sin z.re * Real.cosh z.im) ^ 2 + (Real.cos z.re * Real.sinh z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  ring

private lemma cos_sq_norm (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = (Real.cos z.re * Real.cosh z.im) ^ 2 + (Real.sin z.re * Real.sinh z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.cos_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  ring

private lemma sinh_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have h := sin_sq_norm z
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  have : Real.sinh z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin z.re), sq_nonneg (Real.sinh z.im)]
  exact abs_le.2 (abs_le_of_sq_le_sq' this (norm_nonneg _))

private lemma sinh_le_norm_cos (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.cos z‖ := by
  have h := cos_sq_norm z
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  have : Real.sinh z.im ^ 2 ≤ ‖Complex.cos z‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.cos z.re), sq_nonneg (Real.sinh z.im)]
  exact abs_le.2 (abs_le_of_sq_le_sq' this (norm_nonneg _))

private lemma norm_sin_le_cosh (z : ℂ) : ‖Complex.sin z‖ ≤ Real.cosh z.im := by
  have h := sin_sq_norm z
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  have : ‖Complex.sin z‖ ^ 2 ≤ Real.cosh z.im ^ 2 := by
    nlinarith [sq_nonneg (Real.sin z.re), sq_nonneg (Real.cos z.re), sq_nonneg (Real.sinh z.im)]
  exact (abs_le_of_sq_le_sq' this (Real.cosh_pos _).le).2

private lemma norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have h := cos_sq_norm z
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  have : ‖Complex.cos z‖ ^ 2 ≤ Real.cosh z.im ^ 2 := by
    nlinarith [sq_nonneg (Real.sin z.re), sq_nonneg (Real.cos z.re), sq_nonneg (Real.sinh z.im)]
  exact (abs_le_of_sq_le_sq' this (Real.cosh_pos _).le).2

private lemma cosh_le_exp (y : ℝ) (hy : 0 ≤ y) : Real.cosh y ≤ Real.exp y := by
  rw [Real.cosh_eq]; have := Real.exp_le_exp.2 (show -y ≤ y by linarith); linarith

private lemma exp_le_four_sinh {y : ℝ} (hy : 1 ≤ y) : Real.exp y ≤ 4 * Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 2 ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith
  linarith

/-- `Im (c π τ x) = c π v x` for real `c, x`. -/
private lemma im_mul (c x : ℝ) (τ : ℂ) : ((c : ℂ) * π * τ * x).im = c * π * τ.im * x := by
  simp

private lemma quot_tail_bound {τ : ℂ} (hτ : 0 < τ.im) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {x : ℝ} (hx : 1 ≤ b * π * τ.im * x) {num den : ℂ → ℂ}
    (hnum : ∀ z, ‖num z‖ ≤ Real.cosh z.im) (hden : ∀ z, |Real.sinh z.im| ≤ ‖den z‖) :
    ‖num ((a : ℂ) * π * τ * x) / den ((b : ℂ) * π * τ * x)‖ ≤ 4 := by
  have hb : 0 ≤ b := ha.trans hab
  have hx0 : 0 ≤ x := by
    by_contra h; push Not at h
    have : b * π * τ.im * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hb Real.pi_pos.le) hτ.le) h.le
    linarith
  have hya : 0 ≤ a * π * τ.im * x := by have := Real.pi_pos; positivity
  have hsinh : 0 < Real.sinh (b * π * τ.im * x) := Real.sinh_pos_iff.2 (by linarith)
  have hd : Real.sinh (b * π * τ.im * x) ≤ ‖den ((b : ℂ) * π * τ * x)‖ := by
    have := hden ((b : ℂ) * π * τ * x); rw [im_mul, abs_of_pos hsinh] at this; exact this
  have hn : ‖num ((a : ℂ) * π * τ * x)‖ ≤ Real.exp (a * π * τ.im * x) := by
    have := hnum ((a : ℂ) * π * τ * x); rw [im_mul] at this
    exact this.trans (cosh_le_exp _ hya)
  have hmono : Real.exp (a * π * τ.im * x) ≤ Real.exp (b * π * τ.im * x) :=
    Real.exp_le_exp.2 (by have := Real.pi_pos; nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hτ.le) hx0])
  rw [norm_div, div_le_iff₀ (hsinh.trans_le hd)]
  have h4 := exp_le_four_sinh hx
  nlinarith


private lemma sin_pos_norm {τ : ℂ} (hτ : 0 < τ.im) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Complex.sin ((c : ℂ) * π * τ * x) ≠ 0 := by
  intro h
  have := sinh_le_norm_sin ((c : ℂ) * π * τ * x)
  rw [h, norm_zero, im_mul] at this
  have : 0 < Real.sinh (c * π * τ.im * x) := Real.sinh_pos_iff.2 (by have := Real.pi_pos; positivity)
  linarith [abs_nonneg (Real.sinh (c * π * τ.im * x)), le_abs_self (Real.sinh (c * π * τ.im * x))]

private lemma cos_pos_norm {τ : ℂ} (hτ : 0 < τ.im) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Complex.cos ((c : ℂ) * π * τ * x) ≠ 0 := by
  intro h
  have := sinh_le_norm_cos ((c : ℂ) * π * τ * x)
  rw [h, norm_zero, im_mul] at this
  have : 0 < Real.sinh (c * π * τ.im * x) := Real.sinh_pos_iff.2 (by have := Real.pi_pos; positivity)
  linarith [abs_nonneg (Real.sinh (c * π * τ.im * x)), le_abs_self (Real.sinh (c * π * τ.im * x))]

private lemma sin_three (w : ℂ) : Complex.sin (3 * w) = Complex.sin w * (1 + 2 * Complex.cos (2 * w)) := by
  rw [Complex.sin_three_mul, Complex.cos_two_mul, Complex.cos_sq']; ring

private lemma cos_three (w : ℂ) : Complex.cos (3 * w) = Complex.cos w * (2 * Complex.cos (2 * w) - 1) := by
  rw [Complex.cos_three_mul, Complex.cos_two_mul]; ring

/-- The two denominators do not vanish on `[0, ∞)`. -/
private lemma den_ne {τ : ℂ} (hτ : 0 < τ.im) {x : ℝ} (hx : 0 ≤ x) :
    1 + 2 * Complex.cos (2 * (π * τ * x)) ≠ 0 ∧ 2 * Complex.cos (2 * (π * τ * x)) - 1 ≠ 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · have h3 := sin_pos_norm hτ (c := 3) (by norm_num) hx
    have h3' := cos_pos_norm hτ (c := 3) (by norm_num) hx
    rw [show ((3 : ℝ) : ℂ) * π * τ * x = 3 * (π * τ * x) by push_cast; ring] at h3 h3'
    rw [sin_three] at h3; rw [cos_three] at h3'
    exact ⟨right_ne_zero_of_mul h3, right_ne_zero_of_mul h3'⟩
  · simp; norm_num

private lemma norm_gauss (τ : ℂ) (x : ℝ) :
    ‖cexp (3 * π * I * τ * (x : ℂ) ^ 2)‖ = Real.exp (-(3 * π * τ.im) * x ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  rw [show 3 * (π : ℂ) * I * τ * (x : ℂ) ^ 2 = ((3 * π * x ^ 2 : ℝ) : ℂ) * (I * τ) by push_cast; ring,
    Complex.re_ofReal_mul]
  simp; ring

private lemma X0_tail {τ : ℂ} (hτ : 0 < τ.im) {x : ℝ} (hx : 1 / (π * τ.im) < x) :
    1 ≤ 3 * π * τ.im * x := by
  have hp : 0 < π * τ.im := mul_pos Real.pi_pos hτ
  rw [div_lt_iff₀ hp] at hx
  nlinarith

/-- Tail: `cexp(3πiτx²) · num(aπτx)/den(bπτx)` is integrable on `(X₀, ∞)`, `X₀ = 1/(πv)`. -/
private lemma tail_integrable {τ : ℂ} (hτ : 0 < τ.im) {a : ℝ} (ha : 0 ≤ a) (ha3 : a ≤ 3)
    {num den : ℂ → ℂ} (hnum : ∀ z, ‖num z‖ ≤ Real.cosh z.im)
    (hden : ∀ z, |Real.sinh z.im| ≤ ‖den z‖)
    (hcont : ContinuousOn (fun x : ℝ ↦ num ((a : ℂ) * π * τ * x) / den ((3 : ℝ) * π * τ * x))
      (Ioi (1 / (π * τ.im)))) :
    IntegrableOn (fun x : ℝ ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (num ((a : ℂ) * π * τ * x) / den ((3 : ℝ) * π * τ * x))) (Ioi (1 / (π * τ.im))) := by
  have hgauss : IntegrableOn (fun x : ℝ ↦ 4 * Real.exp (-(3 * π * τ.im) * x ^ 2))
      (Ioi (1 / (π * τ.im))) :=
    ((integrable_exp_neg_mul_sq (by have := Real.pi_pos; positivity : 0 < 3 * π * τ.im)).const_mul
      4).integrableOn
  refine Integrable.mono' hgauss ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable ((by fun_prop : Continuous (fun x : ℝ ↦
      cexp (3 * π * I * τ * (x : ℂ) ^ 2))).continuousOn.mul hcont) measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [norm_mul, norm_gauss]
    have hq := quot_tail_bound hτ ha ha3 (X0_tail hτ hx) hnum hden
    nlinarith [Real.exp_pos (-(3 * π * τ.im) * x ^ 2)]

/-- Head: `cexp(3πiτx²) · G(x)` with `G` continuous on `[0, X₀]`, equal to `f` on `(0, X₀]`. -/
private lemma head_integrable {τ : ℂ} {X₀ : ℝ} {f G : ℝ → ℂ} (hG : ContinuousOn G (Icc 0 X₀))
    (hfG : ∀ x ∈ Ioc 0 X₀, f x = cexp (3 * π * I * τ * (x : ℂ) ^ 2) * G x) :
    IntegrableOn f (Ioc 0 X₀) := by
  have hc : ContinuousOn (fun x : ℝ ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) * G x) (Icc 0 X₀) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2))).continuousOn.mul hG
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun x hx ↦ (hfG x hx).symm)
    measurableSet_Ioc

private lemma split_Ioi {τ : ℂ} (hτ : 0 < τ.im) {f : ℝ → ℂ}
    (h1 : IntegrableOn f (Ioc 0 (1 / (π * τ.im)))) (h2 : IntegrableOn f (Ioi (1 / (π * τ.im)))) :
    IntegrableOn f (Ioi 0) := by
  have hX : 0 ≤ 1 / (π * τ.im) := by have := Real.pi_pos; positivity
  rw [← Ioc_union_Ioi_eq_Ioi hX]; exact h1.union h2

private lemma ccos (c : ℂ) : Continuous (fun x : ℝ ↦ Complex.cos (c * x)) :=
  Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma csin (c : ℂ) : Continuous (fun x : ℝ ↦ Complex.sin (c * x)) :=
  Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma ccos2 (τ : ℂ) : Continuous (fun x : ℝ ↦ Complex.cos (2 * (π * τ * x))) := by
  have := ccos (2 * (π * τ)); simpa only [mul_assoc] using this

private lemma Xpos {τ : ℂ} (hτ : 0 < τ.im) : (0 : ℝ) < 1 / (π * τ.im) := by
  have := Real.pi_pos; positivity

private lemma jInt0 {τ : ℂ} (hτ : 0 < τ.im) : IntegrableOn (jIntegrand τ 0) (Ioi 0) := by
  set f : ℝ → ℂ := fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (((2 : ℝ) : ℂ) * π * τ * x) / Complex.sin (((3 : ℝ) : ℂ) * π * τ * x)) with hfdef
  have hf : jIntegrand τ 0 = f := by funext x; simp [jIntegrand, hfdef]
  set G : ℝ → ℂ := fun x ↦ 2 * Complex.cos (π * τ * x) / (1 + 2 * Complex.cos (2 * (π * τ * x)))
    with hGdef
  have hc1 : Continuous (fun x : ℝ ↦ 2 * Complex.cos (π * τ * x)) :=
    continuous_const.mul (ccos (π * τ))
  have hc2 : Continuous (fun x : ℝ ↦ 1 + 2 * Complex.cos (2 * (π * τ * x))) :=
    continuous_const.add (continuous_const.mul (ccos2 τ))
  have hG : ContinuousOn G (Icc 0 (1 / (π * τ.im))) :=
    hc1.continuousOn.div hc2.continuousOn fun x hx ↦ (den_ne hτ hx.1).1
  have hhead : IntegrableOn f (Ioc 0 (1 / (π * τ.im))) := by
    refine head_integrable (τ := τ) hG fun x hx ↦ ?_
    have hs := sin_pos_norm hτ (c := 1) one_pos hx.1
    have hd := (den_ne hτ hx.1.le).1
    rw [show ((1 : ℝ) : ℂ) * π * τ * x = π * τ * x by push_cast; ring] at hs
    simp only [hfdef, hGdef]
    rw [show ((2 : ℝ) : ℂ) * π * τ * x = 2 * (π * τ * x) by push_cast; ring,
      show ((3 : ℝ) : ℂ) * π * τ * x = 3 * (π * τ * x) by push_cast; ring,
      Complex.sin_two_mul, sin_three]
    congr 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.sin (((2 : ℝ) : ℂ) * π * τ * x) /
      Complex.sin (((3 : ℝ) : ℂ) * π * τ * x)) (Ioi (1 / (π * τ.im))) :=
    (csin _).continuousOn.div (csin _).continuousOn
      fun x hx ↦ sin_pos_norm hτ (by norm_num) ((Xpos hτ).trans hx)
  rw [hf]
  exact split_Ioi hτ hhead (tail_integrable hτ (by norm_num) (by norm_num) norm_sin_le_cosh
    sinh_le_norm_sin hcont)

private lemma jInt1 {τ : ℂ} (hτ : 0 < τ.im) : IntegrableOn (jIntegrand τ 1) (Ioi 0) := by
  set f : ℝ → ℂ := fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.cos (((1 : ℝ) : ℂ) * π * τ * x) / Complex.cos (((3 : ℝ) : ℂ) * π * τ * x)) with hfdef
  have hf : jIntegrand τ 1 = f := by funext x; simp [jIntegrand, hfdef]
  set G : ℝ → ℂ := fun x ↦ 1 / (2 * Complex.cos (2 * (π * τ * x)) - 1) with hGdef
  have hc2 : Continuous (fun x : ℝ ↦ 2 * Complex.cos (2 * (π * τ * x)) - 1) :=
    (continuous_const.mul (ccos2 τ)).sub continuous_const
  have hG : ContinuousOn G (Icc 0 (1 / (π * τ.im))) :=
    (continuousOn_const (c := (1 : ℂ))).div hc2.continuousOn fun x hx ↦ (den_ne hτ hx.1).2
  have hhead : IntegrableOn f (Ioc 0 (1 / (π * τ.im))) := by
    refine head_integrable (τ := τ) hG fun x hx ↦ ?_
    have hs := cos_pos_norm hτ (c := 1) one_pos hx.1
    have hd := (den_ne hτ hx.1.le).2
    rw [show ((1 : ℝ) : ℂ) * π * τ * x = π * τ * x by push_cast; ring] at hs
    simp only [hfdef, hGdef]
    rw [show ((1 : ℝ) : ℂ) * π * τ * x = π * τ * x by push_cast; ring,
      show ((3 : ℝ) : ℂ) * π * τ * x = 3 * (π * τ * x) by push_cast; ring, cos_three]
    congr 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.cos (((1 : ℝ) : ℂ) * π * τ * x) /
      Complex.cos (((3 : ℝ) : ℂ) * π * τ * x)) (Ioi (1 / (π * τ.im))) :=
    (ccos _).continuousOn.div (ccos _).continuousOn
      fun x hx ↦ cos_pos_norm hτ (by norm_num) ((Xpos hτ).trans hx)
  rw [hf]
  exact split_Ioi hτ hhead (tail_integrable hτ (by norm_num) (by norm_num) norm_cos_le_cosh
    sinh_le_norm_cos hcont)

private lemma jInt2 {τ : ℂ} (hτ : 0 < τ.im) : IntegrableOn (jIntegrand τ 2) (Ioi 0) := by
  set f : ℝ → ℂ := fun x ↦ cexp (3 * π * I * τ * (x : ℂ) ^ 2) *
      (Complex.sin (((1 : ℝ) : ℂ) * π * τ * x) / Complex.sin (((3 : ℝ) : ℂ) * π * τ * x)) with hfdef
  have hf : jIntegrand τ 2 = f := by funext x; simp [jIntegrand, hfdef]
  set G : ℝ → ℂ := fun x ↦ 1 / (1 + 2 * Complex.cos (2 * (π * τ * x))) with hGdef
  have hc2 : Continuous (fun x : ℝ ↦ 1 + 2 * Complex.cos (2 * (π * τ * x))) :=
    continuous_const.add (continuous_const.mul (ccos2 τ))
  have hG : ContinuousOn G (Icc 0 (1 / (π * τ.im))) :=
    (continuousOn_const (c := (1 : ℂ))).div hc2.continuousOn fun x hx ↦ (den_ne hτ hx.1).1
  have hhead : IntegrableOn f (Ioc 0 (1 / (π * τ.im))) := by
    refine head_integrable (τ := τ) hG fun x hx ↦ ?_
    have hs := sin_pos_norm hτ (c := 1) one_pos hx.1
    have hd := (den_ne hτ hx.1.le).1
    rw [show ((1 : ℝ) : ℂ) * π * τ * x = π * τ * x by push_cast; ring] at hs
    simp only [hfdef, hGdef]
    rw [show ((1 : ℝ) : ℂ) * π * τ * x = π * τ * x by push_cast; ring,
      show ((3 : ℝ) : ℂ) * π * τ * x = 3 * (π * τ * x) by push_cast; ring, sin_three]
    congr 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.sin (((1 : ℝ) : ℂ) * π * τ * x) /
      Complex.sin (((3 : ℝ) : ℂ) * π * τ * x)) (Ioi (1 / (π * τ.im))) :=
    (csin _).continuousOn.div (csin _).continuousOn
      fun x hx ↦ sin_pos_norm hτ (by norm_num) ((Xpos hτ).trans hx)
  rw [hf]
  exact split_Ioi hτ hhead (tail_integrable hτ (by norm_num) (by norm_num) norm_sin_le_cosh
    sinh_le_norm_sin hcont)

/-- **Definition 3.4.2** (`p2:def:j`), convergence: for `τ ∈ ℍ` the three integrals converge
absolutely. -/
theorem jIntegrals_integrable {τ : ℂ} (hτ : 0 < τ.im) (k : Fin 3) :
    IntegrableOn (jIntegrand τ k) (Ioi 0) := by
  fin_cases k
  · exact jInt0 hτ
  · exact jInt1 hτ
  · exact jInt2 hτ

/-! ### Row 3.4.3: The defect `𝐑` (`p2:def:R3`) -/

/-- **Definition 3.4.3** (`p2:def:R3`). `𝐑(τ) = 4√3 √(-iτ) (j₂(τ), -j₁(τ), j₃(τ))ᵀ`
(principal square root). -/
noncomputable def defectVector (τ : ℂ) : Fin 3 → ℂ :=
  (4 * (Real.sqrt 3 : ℂ) * sqrtBranch (-I * τ)) •
    ![jIntegrals τ 1, -jIntegrals τ 0, jIntegrals τ 2]

/-! ### Helpers for row 3.4.4 -/

private lemma fv_sqrt_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (sqrtBranch w).re := by
  have hnn : 0 ≤ (sqrtBranch w).re := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hsq := MockTheta.LerchSums.sqrtBranch_sq w
    have := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, ← h] at this
    nlinarith [sq_nonneg (sqrtBranch w).im]

private lemma fv_exp_two_pi_I (z : ℂ) : cexp (2 * π * I * (z + 1)) = cexp (2 * π * I * z) := by
  rw [show 2 * π * I * (z + 1) = 2 * π * I * z + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma fv_exp_pi_I (z : ℂ) : cexp (π * I * (z + 1)) = -cexp (π * I * z) := by
  rw [show π * I * (z + 1) = π * I * z + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-! ### Row 3.4.4: Zwegers Lemma 3.2 (`p2:lem:Fmod`) -/

/-- The `T`-matrix of `𝐅` and `𝐆` (`p2:eq:FT`): `[[ζ₂₄⁻¹, 0, 0], [0, 0, ζ₃], [0, ζ₃, 0]]`. -/
noncomputable def thirdOrderT : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(zeta 24)⁻¹, 0, 0; 0, 0, zeta 3; 0, zeta 3, 0]

/-- **Lemma 3.4.4** (`p2:lem:Fmod`, Zwegers Lemma 3.2: `T`-law and second component of the
`S`-law). For `τ ∈ ℍ`, `𝐅(τ + 1) = [[ζ₂₄⁻¹,0,0],[0,0,ζ₃],[0,ζ₃,0]] 𝐅(τ)` and
`(1/√(-iτ)) f₁(-1/τ) = f₀(τ) - 4√3 √(-iτ) j₁(τ)`. -/
theorem thirdOrderVector_transform {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrderVector (τ + 1) = thirdOrderT *ᵥ thirdOrderVector τ ∧
    1 / sqrtBranch (-I * τ) * thirdOrderVector (-1 / τ) 1 =
      thirdOrderVector τ 0 - 4 * (Real.sqrt 3 : ℂ) * sqrtBranch (-I * τ) * jIntegrals τ 0 := by
  refine ⟨?_, ?_⟩
  · have hz3 : zeta 3 = cexp (2 * π * I / 3) := by simp [zeta]
    have hz24 : (zeta 24)⁻¹ = cexp (-π * I / 12) := by
      rw [zeta, ← Complex.exp_neg]; congr 1; push_cast; ring
    ext i
    fin_cases i
    · simp only [thirdOrderVector, thirdOrderT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp
      rw [hz24, fv_exp_two_pi_I, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
    · simp only [thirdOrderVector, thirdOrderT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp
      rw [hz3, fv_exp_pi_I]
      rw [show 2 * ↑π * I * (τ + 1) / 3 = 2 * π * I / 3 + 2 * π * I * τ / 3 by ring, Complex.exp_add]
      ring
    · simp only [thirdOrderVector, thirdOrderT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp
      rw [hz3, fv_exp_pi_I, neg_neg]
      rw [show 2 * ↑π * I * (τ + 1) / 3 = 2 * π * I / 3 + 2 * π * I * τ / 3 by ring, Complex.exp_add]
      ring
  · set α : ℂ := -2 * π * I * τ with hαdef
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
    have hα : 0 < α.re := by
      rw [hαdef]; simp [mul_re]; nlinarith [Real.pi_pos]
    have hW := (watson_f_omega hα).2.1
    have hw : 0 < (-I * τ).re := by simp; exact hτ
    have hs0 := fv_sqrt_re_pos hw
    have hsne : sqrtBranch (-I * τ) ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
    -- `√(2π/α) = 1/√(-iτ)`
    have hr1 : sqrtBranch (2 * π / α) = 1 / sqrtBranch (-I * τ) := by
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
      · rw [one_div, Complex.inv_re]
        exact div_pos hs0 (Complex.normSq_pos.2 hsne)
      · rw [div_pow, MockTheta.LerchSums.sqrtBranch_sq, hαdef]
        field_simp
    -- `√(3α/(2π)) = √3 √(-iτ)`
    have hr2 : sqrtBranch (3 * α / (2 * π)) = (Real.sqrt 3 : ℂ) * sqrtBranch (-I * τ) := by
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
      · rw [Complex.re_ofReal_mul]; exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hs0
      · rw [mul_pow, MockTheta.LerchSums.sqrtBranch_sq, ← ofReal_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hαdef]
        push_cast
        field_simp
    -- the integral is `j₁(τ)`
    have hJ : watsonJ1 α = jIntegrals τ 0 := by
      unfold watsonJ1 jIntegrals
      congr 1
      funext t
      simp only [watsonJ1Integrand, jIntegrand, Matrix.cons_val_zero]
      have h1 : Complex.sinh (α * t) = Complex.sin (2 * π * τ * t) * -I := by
        rw [show α * (t : ℂ) = -((2 * π * τ * t) * I) by rw [hαdef]; ring, Complex.sinh_neg,
          Complex.sinh_mul_I]; ring
      have h2 : Complex.sinh (3 * α * t / 2) = Complex.sin (3 * π * τ * t) * -I := by
        rw [show 3 * α * (t : ℂ) / 2 = -((3 * π * τ * t) * I) by rw [hαdef]; ring, Complex.sinh_neg,
          Complex.sinh_mul_I]; ring
      rw [h1, h2, mul_div_mul_right _ _ (neg_ne_zero.2 I_ne_zero)]
      rw [show -(3 / 2) * α * (t : ℂ) ^ 2 = 3 * π * I * τ * (t : ℂ) ^ 2 by rw [hαdef]; ring]
      ring
    rw [hr1, hr2, hJ] at hW
    -- identify the terms with `f₀(τ)` and `f₁(-1/τ)`
    have hl : cexp (α / 24) * thirdOrder .f (cexp (-α)) = thirdOrderVector τ 0 := by
      simp only [thirdOrderVector, Matrix.cons_val_zero]
      rw [hαdef]; congr 2 <;> [ring_nf; (congr 1; ring)]
    have hf1 : cexp (-4 * (π ^ 2 / α) / 3) * thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) * 2 =
        thirdOrderVector (-1 / τ) 1 := by
      simp only [thirdOrderVector, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hαdef]
      have e1 : -4 * ((π : ℂ) ^ 2 / (-2 * π * I * τ)) / 3 = 2 * π * I * (-1 / τ) / 3 := by
        field_simp; ring_nf; rw [I_sq]; ring
      have e2 : -2 * ((π : ℂ) ^ 2 / (-2 * π * I * τ)) = π * I * (-1 / τ) := by
        field_simp; ring_nf; rw [I_sq]; ring
      rw [e1, e2]; ring
    rw [hl] at hW
    rw [← hf1, hW]; ring

/-! ### Row 3.6.3: A branch identity (`p2:lem:branch`) -/

/-- The principal root of a number with positive real part lies in `|arg| < π/4`. -/
private lemma sqrt_sector {X : ℂ} (hX : 0 < X.re) :
    |(sqrtBranch X).im| < (sqrtBranch X).re := by
  have hre0 : 0 ≤ (sqrtBranch X).re := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have h2 := congrArg Complex.re (MockTheta.LerchSums.sqrtBranch_sq X)
  rw [pow_two, Complex.mul_re] at h2
  have : (sqrtBranch X).im ^ 2 < (sqrtBranch X).re ^ 2 := by nlinarith
  exact abs_lt.2 (abs_lt_of_sq_lt_sq' this hre0)

private lemma re_mul_pos_of_sector' {a b : ℂ} (ha : |a.im| < a.re) (hb : |b.im| < b.re) :
    0 < (a * b).re := by
  rw [Complex.mul_re]
  have h1 : |a.im * b.im| < a.re * b.re := by
    rw [abs_mul]
    exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
  have := le_abs_self (a.im * b.im)
  linarith

private lemma negI_re {z : ℂ} : (-I * z).re = z.im := by simp

/-- **Lemma 3.6.3** (`p2:lem:branch`). For `w, τ ∈ ℍ`, `-i(-1/w - 1/τ)` has positive real part
and `√(-i(-1/w - 1/τ)) = √(-i(w + τ)) / (√(-iw) √(-iτ))` (principal square roots). -/
theorem sqrt_neg_inv_identity {w τ : ℂ} (hw : 0 < w.im) (hτ : 0 < τ.im) :
    0 < (-I * (-1 / w - 1 / τ)).re ∧
    sqrtBranch (-I * (-1 / w - 1 / τ)) =
      sqrtBranch (-I * (w + τ)) / (sqrtBranch (-I * w) * sqrtBranch (-I * τ)) := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hinv : ∀ z : ℂ, 0 < z.im → 0 < (-1 / z).im := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
    rw [show (-1 / z).im = z.im / Complex.normSq z by simp [Complex.div_im]; ring]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  have hpos : 0 < (-I * (-1 / w - 1 / τ)).re := by
    rw [negI_re, show -1 / w - 1 / τ = -1 / w + -1 / τ by ring, Complex.add_im]
    linarith [hinv w hw, hinv τ hτ]
  refine ⟨hpos, ?_⟩
  set v := sqrtBranch (-I * (-1 / w - 1 / τ))
  set b := sqrtBranch (-I * w)
  set c := sqrtBranch (-I * τ)
  have hv := sqrt_sector hpos
  have hb := sqrt_sector (X := -I * w) (by rw [negI_re]; exact hw)
  have hc := sqrt_sector (X := -I * τ) (by rw [negI_re]; exact hτ)
  have hb0 : b ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero (by simpa using hw0)
  have hc0 : c ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero (by simpa using hτ0)
  have hP : sqrtBranch (-I * (w + τ)) = v * b * c := by
    refine MockTheta.LerchSums.sqrtBranch_eq_of_sq ?_ ?_
    · set u := v * b
      have hu : 0 < u.re := re_mul_pos_of_sector' hv hb
      have hsq : (u * c) ^ 2 = -I * (w + τ) := by
        simp only [u, mul_pow, v, b, c, MockTheta.LerchSums.sqrtBranch_sq]
        field_simp
        ring_nf
        rw [Complex.I_sq]; ring
      have hXre : 0 < ((u * c) ^ 2).re := by rw [hsq, negI_re]; simp; linarith
      by_contra hneg
      push Not at hneg
      have h2 : ((u * c) ^ 2).re = (u * c).re ^ 2 - (u * c).im ^ 2 := by
        simp [pow_two, Complex.mul_re]
      rw [h2] at hXre
      have hlt : |(u * c).im| < -(u * c).re := by
        have : (u * c).im ^ 2 < (u * c).re ^ 2 := by linarith
        have h' : -(-(u * c).re) < (u * c).im ∧ (u * c).im < -(u * c).re :=
          abs_lt_of_sq_lt_sq' (by rw [neg_sq]; exact this) (by linarith)
        exact abs_lt.2 h'
      rw [Complex.mul_re, Complex.mul_im] at hlt
      rw [abs_lt] at hc
      rcases le_or_gt 0 u.im with h | h
      · have := (abs_lt.1 hlt).2
        nlinarith [mul_nonneg h (by linarith : 0 ≤ c.re - c.im), mul_pos hu (by linarith : 0 < c.re + c.im)]
      · have := (abs_lt.1 hlt).1
        nlinarith [mul_pos (neg_pos.2 h) (by linarith : 0 < c.re + c.im), mul_pos hu (by linarith : 0 < c.re - c.im)]
    · simp only [mul_pow, v, b, c, MockTheta.LerchSums.sqrtBranch_sq]
      field_simp
      ring_nf
      rw [Complex.I_sq]; ring
  rw [hP]; field_simp

/-! ### Row 3.6.4: The defect as a period integral (`p2:lem:Rperiod`) -/

section Rperiod
open Filter Topology

private lemma sq_mul_exp_le' {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-c * x) ≤ 4 / c ^ 2 := by
  have h1 : c * x / 2 ≤ Real.exp (c * x / 2) := by linarith [Real.add_one_le_exp (c * x / 2)]
  have h2 : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
    have : Real.exp (c * x) = Real.exp (c * x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-c * x)]

/-- A uniform bound for `‖G_j(it)‖`: a constant on `(0, 1/3]` plus an exponential tail. -/
private lemma theta_axis_bound (j : Fin 3) : ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧ ∀ s : ℝ, 0 < s →
    ‖thirdOrderTheta ((s : ℂ) * I) j‖ ≤
      (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) s + K' * Real.exp (-(π / 12) * s) := by
  obtain ⟨C, c, hC, hc, hcusp⟩ := thirdOrderTheta_transform.2.2.2 j 0
  obtain ⟨C', hC'⟩ := thirdOrderTheta_decay_from j (show (0 : ℝ) < 1 / 3 by norm_num)
  refine ⟨C * (4 / c ^ 2), |C'|, by positivity, abs_nonneg _, fun s hs ↦ ?_⟩
  rcases le_or_gt s (1 / 3) with h3 | h3
  · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) (1 / 3) from ⟨hs, h3⟩)]
    have hb := hcusp s ⟨hs, h3⟩
    simp only [Rat.cast_zero, zero_add] at hb
    set x := s⁻¹ with hx
    have hx1 : 1 ≤ x := by rw [hx]; exact (one_le_inv₀ hs).2 (by linarith)
    have hpow : s ^ (-(3 / 2 : ℝ)) ≤ x ^ 2 := by
      rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, ← hx]
      calc x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x ^ 2 := by norm_cast
    have hexp : Real.exp (-c / s) = Real.exp (-c * x) := by rw [hx, div_eq_mul_inv]
    have := Real.exp_pos (-(π / 12) * s)
    calc ‖thirdOrderTheta ((s : ℂ) * I) j‖ ≤ C * s ^ (-(3 / 2 : ℝ)) * Real.exp (-c / s) := hb
      _ ≤ C * (x ^ 2 * Real.exp (-c * x)) := by rw [hexp, mul_assoc]; gcongr
      _ ≤ C * (4 / c ^ 2) := by gcongr; exact sq_mul_exp_le' hc (by linarith)
      _ ≤ C * (4 / c ^ 2) + |C'| * Real.exp (-(π / 12) * s) := by
          have := abs_nonneg C'; nlinarith
  · rw [indicator_of_notMem (fun h ↦ by linarith [h.2]), zero_add]
    have hb := hC' ((s : ℂ) * I) (by simp; linarith)
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at hb
    calc ‖thirdOrderTheta ((s : ℂ) * I) j‖ ≤ C' * Real.exp (-π * s / 12) := hb
      _ ≤ |C'| * Real.exp (-(π / 12) * s) := by
          rw [show -π * s / 12 = -(π / 12) * s by ring]; gcongr; exact le_abs_self _

/-- `t ↦ ‖G_j(it)‖` is integrable on `(0, ∞)`. -/
private lemma theta_axis_integrable (j : Fin 3) :
    IntegrableOn (fun t : ℝ ↦ ‖thirdOrderTheta (0 + (t : ℂ) * I) j‖) (Ioi 0) := by
  obtain ⟨K, K', hK, hK', hb⟩ := theta_axis_bound j
  have hgint : IntegrableOn (fun t : ℝ ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) t +
      K' * Real.exp (-(π / 12) * t)) (Ioi 0) := by
    refine Integrable.add ?_ ((exp_neg_integrableOn_Ioi 0 (show 0 < π / 12 by positivity)).const_mul K')
    exact (integrable_indicator_iff measurableSet_Ioc).2 ((integrableOn_const (by simp)).restrict)
  have hc : ContinuousOn (fun t : ℝ ↦ ‖thirdOrderTheta (0 + (t : ℂ) * I) j‖) (Ioi 0) :=
    ((thirdOrderTheta_continuousOn j).comp (by fun_prop) fun t ht ↦ by
      simp only [mem_ofPred_eq]; simpa using ht).norm
  refine Integrable.mono' hgint (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
  rw [norm_norm, zero_add]; exact hb t ht

private lemma sqrtBranch_eq_cpow'' (w : ℂ) : sqrtBranch w = w ^ (1 / 2 : ℂ) := by
  simp [LerchSums.sqrtBranch, Complex.sqrt]

/-- Holomorphy of the period integral `τ ↦ ∫_0^∞ G_j(it)/√(-i(it+τ)) dt` on `ℍ`. -/
private lemma periodIntegral_differentiableAt (j : Fin 3) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    DifferentiableAt ℂ (fun τ ↦ ∫ t in Ioi (0 : ℝ),
      thirdOrderTheta (0 + t * I) j / sqrtBranch (-I * ((0 + t * I) + τ))) τ₀ := by
  set δ := τ₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball : ∀ σ ∈ Metric.ball τ₀ δ, δ < σ.im := by
    intro σ hσ
    have h0 : dist σ τ₀ < δ := hσ
    rw [dist_eq_norm] at h0
    have h1 := (abs_im_le_norm (σ - τ₀)).trans_lt h0
    rw [sub_im, abs_lt] at h1; linarith
  have hre : ∀ (t : ℝ) (σ : ℂ), (-I * ((0 + t * I) + σ)).re = t + σ.im := by intro t σ; simp
  have hslit : ∀ t : ℝ, 0 ≤ t → ∀ σ : ℂ, 0 < σ.im → -I * ((0 + t * I) + σ) ∈ slitPlane := by
    intro t ht σ hσ; rw [mem_slitPlane_iff]; left; rw [hre]; linarith
  have hnormw : ∀ (t : ℝ) (σ : ℂ), t + σ.im ≤ ‖-I * ((0 + t * I) + σ)‖ := by
    intro t σ; rw [← hre]; exact re_le_norm _
  set g : ℝ → ℂ := fun t ↦ thirdOrderTheta (0 + t * I) j with hg
  have hgc : ContinuousOn g (Ioi 0) :=
    (thirdOrderTheta_continuousOn j).comp (by fun_prop) fun t ht ↦ by
      simp only [mem_ofPred_eq]; simpa using ht
  have hgint := theta_axis_integrable j
  have hF : ∀ (t : ℝ) (σ : ℂ), thirdOrderTheta (0 + t * I) j /
      sqrtBranch (-I * ((0 + t * I) + σ)) = g t * (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ)) := by
    intro t σ; rw [sqrtBranch_eq_cpow'', Complex.cpow_neg, div_eq_mul_inv]
  simp_rw [hF]
  have hcpow : ∀ (σ : ℂ) (e : ℂ), 0 < σ.im →
      ContinuousOn (fun t : ℝ ↦ (-I * ((0 + t * I) + σ)) ^ e) (Ioi 0) := by
    intro σ e hσ t ht
    have ht' : (0 : ℝ) < t := ht
    exact ((continuousAt_cpow_const (b := e) (hslit t ht'.le σ hσ)).comp
      (f := fun t : ℝ ↦ -I * ((0 + t * I) + σ))
      (by fun_prop : Continuous fun t : ℝ ↦ -I * ((0 + t * I) + σ)).continuousAt).continuousWithinAt
  have hmeas : ∀ᶠ σ in 𝓝 τ₀, AEStronglyMeasurable (fun t : ℝ ↦ g t *
      (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ))) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hδ0] with σ hσ
    exact (hgc.mul (hcpow σ _ (hδ0.trans (hball σ hσ)))).aestronglyMeasurable measurableSet_Ioi
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi 0))
    (F := fun σ (t : ℝ) ↦ g t * (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ)))
    (F' := fun σ (t : ℝ) ↦ g t *
      ((-(1 / 2 : ℂ)) * (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ) - 1) * (-I)))
    (bound := fun t : ℝ ↦ ‖g t‖ * (δ ^ (-(3 / 2 : ℝ))))
    (Metric.ball_mem_nhds τ₀ hδ0) hmeas ?_ ?_ ?_ ?_ ?_
  · exact hd.2.differentiableAt
  · -- integrability at `τ₀`
    refine Integrable.mono' (hgint.mul_const (δ ^ (-(1 / 2 : ℝ))))
      ((hgc.mul (hcpow τ₀ _ hτ₀)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ0
      ((by linarith : δ ≤ t + τ₀.im).trans (hnormw t τ₀)) (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
      (norm_nonneg _)
  · exact (hgc.mul ((continuousOn_const.mul (hcpow τ₀ _ hτ₀)).mul continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht σ hσ ↦ ?_)
    have ht' : (0 : ℝ) < t := ht
    have hσ' := hball σ hσ
    rw [show (-(1 / 2 : ℂ)) - 1 = ((-(3 / 2)) : ℝ) by push_cast; ring]
    simp only [norm_mul, norm_neg, norm_I, mul_one, norm_cpow_real]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h1]
    have hn : t + σ.im ≤ ‖(0 + t * I) + σ‖ := by simpa using hnormw t σ
    have h2 : ‖(0 + t * I) + σ‖ ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ0 ((by linarith : δ ≤ t + σ.im).trans hn) (by norm_num)
    have h3 : 0 ≤ ‖(0 + t * I) + σ‖ ^ (-(3 / 2) : ℝ) := by positivity
    have h4 := norm_nonneg (g t)
    rw [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_nonneg h4 h3]
  · exact hgint.mul_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht σ hσ ↦ ?_)
    have ht' : (0 : ℝ) < t := ht
    have hσ' := hball σ hσ
    have hw : HasDerivAt (fun σ : ℂ ↦ -I * ((0 + t * I) + σ)) (-I) σ := by
      simpa using ((hasDerivAt_id σ).const_add (0 + t * I)).const_mul (-I)
    exact (hw.cpow_const (hslit t ht'.le σ (hδ0.trans hσ'))).const_mul _

open Metric in
/-- Holomorphy of a parametric integral from a uniform bound on a closed ball (Cauchy estimates). -/
private lemma differentiableAt_integral_of_holo {S : Set ℝ} (hS : MeasurableSet S)
    {F : ℂ → ℝ → ℂ} {τ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hholo : ∀ x ∈ S, DifferentiableOn ℂ (fun σ ↦ F σ x) (closedBall τ₀ (2 * r)))
    (hmeas : ∀ σ ∈ closedBall τ₀ (2 * r), AEStronglyMeasurable (F σ) (volume.restrict S))
    {b : ℝ → ℝ} (hb : IntegrableOn b S)
    (hbound : ∀ x ∈ S, ∀ σ ∈ closedBall τ₀ (2 * r), ‖F σ x‖ ≤ b x) :
    DifferentiableAt ℂ (fun σ ↦ ∫ x in S, F σ x) τ₀ := by
  have hsub : ∀ σ ∈ ball τ₀ r, closedBall σ r ⊆ closedBall τ₀ (2 * r) := by
    intro σ hσ z hz
    rw [mem_closedBall] at hz ⊢; rw [mem_ball] at hσ
    calc dist z τ₀ ≤ dist z σ + dist σ τ₀ := dist_triangle _ _ _
      _ ≤ 2 * r := by linarith
  have hder : ∀ x ∈ S, ∀ σ ∈ ball τ₀ r,
      HasDerivAt (fun σ ↦ F σ x) (deriv (fun σ ↦ F σ x) σ) σ := by
    intro x hx σ hσ
    have : closedBall τ₀ (2 * r) ∈ 𝓝 σ := by
      refine mem_of_superset (ball_mem_nhds σ hr) ?_
      exact (ball_subset_closedBall).trans (hsub σ hσ)
    exact ((hholo x hx).differentiableAt this).hasDerivAt
  have hdb : ∀ x ∈ S, ∀ σ ∈ ball τ₀ r, ‖deriv (fun σ ↦ F σ x) σ‖ ≤ b x / r := by
    intro x hx σ hσ
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun z hz ↦ ?_
    · exact (hholo x hx).diffContOnCl_ball (hsub σ hσ)
    · exact hbound x hx z (hsub σ hσ (sphere_subset_closedBall hz))
  -- measurability of the derivative at `τ₀` as a limit of difference quotients
  have hF'meas : AEStronglyMeasurable (fun x ↦ deriv (fun σ ↦ F σ x) τ₀) (volume.restrict S) := by
    set h : ℕ → ℂ := fun n ↦ ((r / (n + 2) : ℝ) : ℂ) with hh
    have hh0 : ∀ n, h n ≠ 0 := fun n ↦ by
      simp only [hh, ne_eq, ofReal_eq_zero]; positivity
    have hhmem : ∀ n, τ₀ + h n ∈ closedBall τ₀ (2 * r) := by
      intro n
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hhlim : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ hh0 n⟩
      have : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
      exact (Complex.continuous_ofReal.tendsto 0).comp this
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n x ↦ (h n)⁻¹ * (F (τ₀ + h n) x - F τ₀ x)) (fun n ↦ ?_) ?_
    · exact ((hmeas _ (hhmem n)).sub (hmeas τ₀ (mem_closedBall_self (by positivity)))).const_mul _
    · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx ↦ ?_)
      have := ((hder x hx τ₀ (mem_ball_self hr)).tendsto_slope_zero).comp hhlim
      simpa only [Function.comp_def, smul_eq_mul] using this
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict S) (F := F) (F' := fun σ x ↦ deriv (fun σ ↦ F σ x) σ)
    (bound := fun x ↦ b x / r) (ball_mem_nhds τ₀ hr)
    (eventually_of_mem (ball_mem_nhds τ₀ (by positivity : (0 : ℝ) < 2 * r))
      fun σ hσ ↦ hmeas σ (ball_subset_closedBall hσ)) ?_ hF'meas ?_ (hb.div_const r) ?_
  · exact hd.2.differentiableAt
  · exact Integrable.mono' hb (hmeas τ₀ (mem_closedBall_self (by positivity)))
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx ↦
        hbound x hx τ₀ (mem_closedBall_self (by positivity))))
  · exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx σ hσ ↦ hdb x hx σ hσ)
  · exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx σ hσ ↦ hder x hx σ hσ)

open Metric in
/-- Uniform bound for `num(aπσx)/den(3πσx)` on a closed ball in `ℍ`, `x > 0`, given a continuous
`Q` with `num(aw)/den(3w) = Q(w)` near the origin. -/
private lemma ratio_uniform_bound {τ₀ : ℂ} {R m : ℝ} (hm : 0 < m)
    (hIm : ∀ σ ∈ closedBall τ₀ R, m ≤ σ.im)
    {a : ℝ} (ha : 0 ≤ a) (ha3 : a ≤ 3) {num den Q : ℂ → ℂ}
    (hnum : ∀ z, ‖num z‖ ≤ Real.cosh z.im) (hden : ∀ z, |Real.sinh z.im| ≤ ‖den z‖)
    (hQ : ContinuousOn (fun p : ℂ × ℝ ↦ Q (π * p.1 * p.2)) (closedBall τ₀ R ×ˢ Icc 0 (1 / (π * m))))
    (heq : ∀ σ ∈ closedBall τ₀ R, ∀ x : ℝ, 0 < x →
      num ((a : ℂ) * π * σ * x) / den ((3 : ℝ) * π * σ * x) = Q (π * σ * x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ ∈ closedBall τ₀ R, ∀ x : ℝ, 0 < x →
      ‖num ((a : ℂ) * π * σ * x) / den ((3 : ℝ) * π * σ * x)‖ ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall τ₀ R |>.prod isCompact_Icc).exists_bound_of_continuousOn hQ
  refine ⟨max K₀ 4, by positivity, fun σ hσ x hx ↦ ?_⟩
  rcases le_or_gt x (1 / (π * m)) with h | h
  · rw [heq σ hσ x hx]
    exact (hK₀ (σ, x) ⟨hσ, ⟨hx.le, h⟩⟩).trans (le_max_left _ _)
  · have hσm := hIm σ hσ
    have hσ0 : 0 < σ.im := hm.trans_le hσm
    have hx1 : 1 ≤ 3 * π * σ.im * x := by
      have hp : 0 < π * m := mul_pos Real.pi_pos hm
      rw [div_lt_iff₀ hp] at h
      nlinarith [Real.pi_pos]
    exact (quot_tail_bound hσ0 ha ha3 hx1 hnum hden).trans (le_max_right _ _)

open Metric in
/-- Holomorphy of `j_k` on `ℍ`. -/
private lemma jIntegrals_differentiableAt (k : Fin 3) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    DifferentiableAt ℂ (fun τ ↦ jIntegrals τ k) τ₀ := by
  set r := τ₀.im / 4 with hr
  set m := τ₀.im / 2 with hmdef
  have hr0 : 0 < r := by positivity
  have hm : 0 < m := by positivity
  have hIm : ∀ σ ∈ closedBall τ₀ (2 * r), m ≤ σ.im := by
    intro σ hσ
    rw [mem_closedBall, dist_eq_norm] at hσ
    have h1 := (abs_im_le_norm (σ - τ₀)).trans hσ
    rw [sub_im, abs_le] at h1; linarith
  have hpos : ∀ σ ∈ closedBall τ₀ (2 * r), 0 < σ.im := fun σ hσ ↦ hm.trans_le (hIm σ hσ)
  -- the ratio, per `k`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x →
      ‖jIntegrand σ k x‖ ≤ K * Real.exp (-(3 * π * m) * x ^ 2) := by
    have hg : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ,
        ‖cexp (3 * π * I * σ * (x : ℂ) ^ 2)‖ ≤ Real.exp (-(3 * π * m) * x ^ 2) := by
      intro σ hσ x
      rw [norm_gauss]; apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg x)) (sub_nonneg.2 (hIm σ hσ))]
    have hcont : ∀ (Q : ℂ → ℂ) (num den : ℂ → ℂ), Continuous num → Continuous den →
        (∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 ≤ x → den (π * σ * x) ≠ 0) →
        (Q = fun w ↦ num w / den w) →
        ContinuousOn (fun p : ℂ × ℝ ↦ Q (π * p.1 * p.2))
          (closedBall τ₀ (2 * r) ×ˢ Icc 0 (1 / (π * m))) := by
      intro Q num den hn hd hne hQ
      subst hQ
      refine ContinuousOn.div (hn.comp (by fun_prop)).continuousOn
        (hd.comp (by fun_prop)).continuousOn fun p hp ↦ hne p.1 hp.1 p.2 hp.2.1
    fin_cases k
    · have heq : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x →
          Complex.sin ((((2 : ℝ) : ℂ)) * π * σ * x) / Complex.sin (((3 : ℝ) : ℂ) * π * σ * x) =
            (fun w ↦ 2 * Complex.cos w / (1 + 2 * Complex.cos (2 * w))) (π * σ * x) := by
        intro σ hσ x hx
        have hs := sin_pos_norm (hpos σ hσ) (c := 1) one_pos hx
        rw [show ((1 : ℝ) : ℂ) * π * σ * x = π * σ * x by push_cast; ring] at hs
        have hd := (den_ne (hpos σ hσ) hx.le).1
        rw [show ((2 : ℝ) : ℂ) * π * σ * x = 2 * (π * σ * x) by push_cast; ring,
          show ((3 : ℝ) : ℂ) * π * σ * x = 3 * (π * σ * x) by push_cast; ring, sin_three,
          Complex.sin_two_mul]
        field_simp
      obtain ⟨K, hK0, hK⟩ := ratio_uniform_bound hm hIm (a := 2) (num := Complex.sin)
        (den := Complex.sin) (Q := fun w ↦ 2 * Complex.cos w / (1 + 2 * Complex.cos (2 * w))) (by norm_num) (by norm_num) norm_sin_le_cosh sinh_le_norm_sin
        (hcont (fun w ↦ 2 * Complex.cos w / (1 + 2 * Complex.cos (2 * w))) (fun w ↦ 2 * Complex.cos w) (fun w ↦ 1 + 2 * Complex.cos (2 * w)) (by fun_prop) (by fun_prop)
          (fun σ hσ x hx ↦ (den_ne (hpos σ hσ) hx).1) rfl) heq
      refine ⟨K, hK0, fun σ hσ x hx ↦ ?_⟩
      simp only [jIntegrand, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [norm_mul]
      have := hK σ hσ x hx
      rw [show (((2 : ℝ) : ℂ)) * π * σ * x = 2 * π * σ * x by push_cast; ring,
        show ((3 : ℝ) : ℂ) * π * σ * x = 3 * π * σ * x by push_cast; ring] at this
      calc _ ≤ Real.exp (-(3 * π * m) * x ^ 2) * K :=
            mul_le_mul (hg σ hσ x) this (norm_nonneg _) (Real.exp_pos _).le
        _ = K * Real.exp (-(3 * π * m) * x ^ 2) := by ring
    · have heq : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x →
          Complex.cos ((((1 : ℝ) : ℂ)) * π * σ * x) / Complex.cos (((3 : ℝ) : ℂ) * π * σ * x) =
            (fun w ↦ 1 / (2 * Complex.cos (2 * w) - 1)) (π * σ * x) := by
        intro σ hσ x hx
        have hs := cos_pos_norm (hpos σ hσ) (c := 1) one_pos hx
        rw [show ((1 : ℝ) : ℂ) * π * σ * x = π * σ * x by push_cast; ring] at hs
        have hd := (den_ne (hpos σ hσ) hx.le).2
        rw [show ((1 : ℝ) : ℂ) * π * σ * x = π * σ * x by push_cast; ring,
          show ((3 : ℝ) : ℂ) * π * σ * x = 3 * (π * σ * x) by push_cast; ring, cos_three]
        field_simp
      obtain ⟨K, hK0, hK⟩ := ratio_uniform_bound hm hIm (a := 1) (num := Complex.cos)
        (den := Complex.cos) (Q := fun w ↦ 1 / (2 * Complex.cos (2 * w) - 1)) (by norm_num) (by norm_num) norm_cos_le_cosh sinh_le_norm_cos
        (hcont (fun w ↦ 1 / (2 * Complex.cos (2 * w) - 1)) (fun _ ↦ 1) (fun w ↦ 2 * Complex.cos (2 * w) - 1) (by fun_prop) (by fun_prop)
          (fun σ hσ x hx ↦ (den_ne (hpos σ hσ) hx).2) rfl) heq
      refine ⟨K, hK0, fun σ hσ x hx ↦ ?_⟩
      simp only [jIntegrand, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [norm_mul]
      have := hK σ hσ x hx
      rw [show (((1 : ℝ) : ℂ)) * π * σ * x = π * σ * x by push_cast; ring,
        show ((3 : ℝ) : ℂ) * π * σ * x = 3 * π * σ * x by push_cast; ring] at this
      calc _ ≤ Real.exp (-(3 * π * m) * x ^ 2) * K :=
            mul_le_mul (hg σ hσ x) this (norm_nonneg _) (Real.exp_pos _).le
        _ = K * Real.exp (-(3 * π * m) * x ^ 2) := by ring
    · have heq : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x →
          Complex.sin ((((1 : ℝ) : ℂ)) * π * σ * x) / Complex.sin (((3 : ℝ) : ℂ) * π * σ * x) =
            (fun w ↦ 1 / (1 + 2 * Complex.cos (2 * w))) (π * σ * x) := by
        intro σ hσ x hx
        have hs := sin_pos_norm (hpos σ hσ) (c := 1) one_pos hx
        rw [show ((1 : ℝ) : ℂ) * π * σ * x = π * σ * x by push_cast; ring] at hs
        have hd := (den_ne (hpos σ hσ) hx.le).1
        rw [show ((1 : ℝ) : ℂ) * π * σ * x = π * σ * x by push_cast; ring,
          show ((3 : ℝ) : ℂ) * π * σ * x = 3 * (π * σ * x) by push_cast; ring, sin_three]
        field_simp
      obtain ⟨K, hK0, hK⟩ := ratio_uniform_bound hm hIm (a := 1) (num := Complex.sin)
        (den := Complex.sin) (Q := fun w ↦ 1 / (1 + 2 * Complex.cos (2 * w))) (by norm_num) (by norm_num) norm_sin_le_cosh sinh_le_norm_sin
        (hcont (fun w ↦ 1 / (1 + 2 * Complex.cos (2 * w))) (fun _ ↦ 1) (fun w ↦ 1 + 2 * Complex.cos (2 * w)) (by fun_prop) (by fun_prop)
          (fun σ hσ x hx ↦ (den_ne (hpos σ hσ) hx).1) rfl) heq
      refine ⟨K, hK0, fun σ hσ x hx ↦ ?_⟩
      simp only [jIntegrand, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [norm_mul]
      have := hK σ hσ x hx
      rw [show (((1 : ℝ) : ℂ)) * π * σ * x = π * σ * x by push_cast; ring,
        show ((3 : ℝ) : ℂ) * π * σ * x = 3 * π * σ * x by push_cast; ring] at this
      calc _ ≤ Real.exp (-(3 * π * m) * x ^ 2) * K :=
            mul_le_mul (hg σ hσ x) this (norm_nonneg _) (Real.exp_pos _).le
        _ = K * Real.exp (-(3 * π * m) * x ^ 2) := by ring
  show DifferentiableAt ℂ (fun τ ↦ ∫ x in Ioi (0 : ℝ), jIntegrand τ k x) τ₀
  have hs3 : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x → Complex.sin (3 * π * σ * x) ≠ 0 := by
    intro σ hσ x hx
    have := sin_pos_norm (hpos σ hσ) (c := 3) (by norm_num) hx
    rwa [show ((3 : ℝ) : ℂ) * π * σ * x = 3 * π * σ * x by push_cast; ring] at this
  have hc3 : ∀ σ ∈ closedBall τ₀ (2 * r), ∀ x : ℝ, 0 < x → Complex.cos (3 * π * σ * x) ≠ 0 := by
    intro σ hσ x hx
    have := cos_pos_norm (hpos σ hσ) (c := 3) (by norm_num) hx
    rwa [show ((3 : ℝ) : ℂ) * π * σ * x = 3 * π * σ * x by push_cast; ring] at this
  refine differentiableAt_integral_of_holo measurableSet_Ioi hr0 (fun x hx σ hσ ↦ ?_)
    (fun σ hσ ↦ ?_) (b := fun x ↦ K * Real.exp (-(3 * π * m) * x ^ 2))
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 3 * π * m)).const_mul K).integrableOn
    (fun x hx σ hσ ↦ hK σ hσ x hx)
  · have hx0 : (0 : ℝ) < x := hx
    refine DifferentiableAt.differentiableWithinAt ?_
    fin_cases k
    · exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2)) σ).mul
        ((by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ Complex.sin (2 * π * σ * x)) σ).div
          (by fun_prop) (hs3 σ hσ x hx0))
    · exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2)) σ).mul
        ((by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ Complex.cos (π * σ * x)) σ).div
          (by fun_prop) (hc3 σ hσ x hx0))
    · exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2)) σ).mul
        ((by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ Complex.sin (π * σ * x)) σ).div
          (by fun_prop) (hs3 σ hσ x hx0))
  · fin_cases k
    · exact (by fun_prop : Measurable (fun x : ℝ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2) *
        (Complex.sin (2 * π * σ * x) / Complex.sin (3 * π * σ * x)))).aestronglyMeasurable
    · exact (by fun_prop : Measurable (fun x : ℝ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2) *
        (Complex.cos (π * σ * x) / Complex.cos (3 * π * σ * x)))).aestronglyMeasurable
    · exact (by fun_prop : Measurable (fun x : ℝ ↦ cexp (3 * π * I * σ * (x : ℂ) ^ 2) *
        (Complex.sin (π * σ * x) / Complex.sin (3 * π * σ * x)))).aestronglyMeasurable

private lemma sqrtBranch_ofReal_pos' {x : ℝ} (hx : 0 ≤ x) : sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [sqrtBranch_eq_cpow'', show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

/-- `M`-permutation data of the `S`-law: `(M 𝐠)_j = ε_j G_{σ j}`. -/
private def sPerm : Fin 3 → Fin 3 := ![1, 0, 2]
private def sSign : Fin 3 → ℂ := ![1, 1, -1]

private lemma theta_S_axis (j : Fin 3) {u : ℝ} (hu : 0 < u) :
    thirdOrderTheta (0 + ((u⁻¹ : ℝ) : ℂ) * I) j =
      -((u * Real.sqrt u : ℝ) : ℂ) * (sSign j * thirdOrderTheta (0 + (u : ℂ) * I) (sPerm j)) := by
  have hw : 0 < ((u : ℂ) * I).im := by simpa using hu
  have hS := thirdOrderTheta_transform.2.1 _ hw
  have hpt : (0 : ℂ) + ((u⁻¹ : ℝ) : ℂ) * I = -1 / ((u : ℂ) * I) := by
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast; field_simp; simp
  have hfac : (-I * ((u : ℂ) * I)) * sqrtBranch (-I * ((u : ℂ) * I)) = ((u * Real.sqrt u : ℝ) : ℂ) := by
    rw [show -I * ((u : ℂ) * I) = (u : ℂ) by rw [mul_comm (u : ℂ), ← mul_assoc]; simp,
      sqrtBranch_ofReal_pos' hu.le]; push_cast; ring
  rw [hpt, hS, hfac, zero_add]
  fin_cases j <;> simp [sPerm, sSign, thirdOrderS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Self-duality of the period integral on the imaginary axis (Step 1 at `τ = i/t`). -/
private lemma period_dual (j : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
        sqrtBranch (-I * (0 + (s : ℂ) * I + ((t⁻¹ : ℝ) : ℂ) * I)) =
      -((Real.sqrt t : ℝ) : ℂ) * sSign j * ∫ u in Ioi (0 : ℝ),
        thirdOrderTheta (0 + (u : ℂ) * I) (sPerm j) /
          sqrtBranch (-I * (0 + (u : ℂ) * I + (t : ℂ) * I)) := by
  have hden : ∀ a b : ℝ, -I * (0 + (a : ℂ) * I + (b : ℂ) * I) = ((a + b : ℝ) : ℂ) := by
    intro a b; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [← integral_comp_rpow_Ioi _ (show (-1 : ℝ) ≠ 0 by norm_num), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : (0 : ℝ) < u := hu
  rw [Real.rpow_neg_one, show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hu0.le,
    show (u ^ (2 : ℝ)) = u ^ 2 by norm_cast, abs_neg, abs_one, one_mul, hden, hden,
    sqrtBranch_ofReal_pos' (by positivity), sqrtBranch_ofReal_pos' (by positivity),
    theta_S_axis j hu0]
  have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsum : Real.sqrt (u⁻¹ + t⁻¹) = Real.sqrt (u + t) / (Real.sqrt u * Real.sqrt t) := by
    rw [show u⁻¹ + t⁻¹ = (u + t) / (u * t) by field_simp; ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_mul hu0.le]
  have h1 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have h2 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h3 : 0 < Real.sqrt (u + t) := Real.sqrt_pos.2 (by linarith)
  rw [hsum]
  rw [Complex.real_smul]
  push_cast
  generalize thirdOrderTheta (0 + (u : ℂ) * I) (sPerm j) = G
  have h1' : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have h3' : ((Real.sqrt (u + t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hsu' : ((Real.sqrt u : ℝ) : ℂ) ^ 2 = u := by exact_mod_cast hsu
  field_simp
  rw [← hsu']

private def rayC : Fin 3 → ℂ := ![1, -1, 1]

/-- Steps 1, 2: the ray formula `(eq:Pray)` for every `t > 0` implies row 3.6.4. -/
private lemma defect_eq_of_ray
    (hray : ∀ t : ℝ, 0 < t → ∀ j : Fin 3, ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC j * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j)
    {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    defectVector τ j = -2 * I * (Real.sqrt 3 : ℂ) *
      verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) 0 := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  set Lf : ℂ → ℂ := fun τ ↦ defectVector τ j with hLf
  set Kf : ℂ → ℂ := fun τ ↦ -2 * I * (Real.sqrt 3 : ℂ) *
    verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) 0 with hKf
  show Lf τ = Kf τ
  have hsq : ∀ σ ∈ U, DifferentiableAt ℂ (fun τ ↦ sqrtBranch (-I * τ)) σ := by
    intro σ hσ
    have hslit : -I * σ ∈ slitPlane := by
      have hσ' : 0 < σ.im := hσ
      rw [mem_slitPlane_iff]; left; simpa using hσ'
    simp_rw [sqrtBranch_eq_cpow'']
    exact (differentiableAt_id.const_mul (-I)).cpow_const hslit
  have hLd : DifferentiableOn ℂ Lf U := by
    intro σ hσ
    refine DifferentiableAt.differentiableWithinAt ?_
    have hj := fun k ↦ jIntegrals_differentiableAt k hσ
    fin_cases j <;> simp only [hLf, defectVector, Pi.smul_apply, smul_eq_mul] <;>
      [exact ((hsq σ hσ).const_mul _).mul (hj 1);
       exact ((hsq σ hσ).const_mul _).mul (hj 0).neg;
       exact ((hsq σ hσ).const_mul _).mul (hj 2)]
  have hKd : DifferentiableOn ℂ Kf U := fun σ hσ ↦ by
    simp only [hKf, verticalRayIntegral]
    exact ((periodIntegral_differentiableAt j hσ).const_mul I).const_mul _ |>.differentiableWithinAt
  have hax : ∀ s : ℝ, 0 < s → Lf (s * I) = Kf (s * I) := by
    intro s hs
    set t := s⁻¹ with htdef
    have ht : 0 < t := inv_pos.2 hs
    have hst : s = t⁻¹ := by rw [htdef, inv_inv]
    have hd := period_dual j ht
    have hr := hray t ht (sPerm j)
    simp only [hKf, verticalRayIntegral]
    rw [hst, hd, hr]
    have hsqt : sqrtBranch (-I * (((t⁻¹ : ℝ) : ℂ) * I)) = ((Real.sqrt t⁻¹ : ℝ) : ℂ) := by
      rw [show -I * (((t⁻¹ : ℝ) : ℂ) * I) = ((t⁻¹ : ℝ) : ℂ) by
        rw [mul_comm (((t⁻¹ : ℝ) : ℂ)), ← mul_assoc]; simp]
      exact sqrtBranch_ofReal_pos' (by positivity)
    have h1 : Real.sqrt t⁻¹ = Real.sqrt t / t := by
      rw [Real.sqrt_inv, eq_div_iff ht.ne']
      field_simp
      rw [Real.sq_sqrt ht.le]
    simp only [hLf, defectVector, Pi.smul_apply, smul_eq_mul, hsqt, h1]
    have hsq3 : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    fin_cases j <;> simp [sPerm, sSign, rayC] <;> field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hfreq : ∃ᶠ z in 𝓝[≠] I, Lf z = Kf z := by
    have ht : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝[≠] (1 : ℝ)) (𝓝[≠] I) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * I)) :=
          ((continuous_ofReal.mul continuous_const).tendsto (1 : ℝ))
        rw [ofReal_one, one_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro h
        apply hs
        have := congrArg Complex.im h
        simpa using this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs
      using hax s hs
  exact (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hKd.analyticOnNhd hUo)
    (convex_halfSpace_im_gt 0).isPreconnected (show I ∈ U by simp [hU]) hfreq hτ

/-- Step 5 input (`lem:gaussrecall` at `τ = 3it`): for `ρ ≠ 0`, `t > 0`,
`∫_ℝ e^{-3πtw²}/(w - iρ) dw = πρi ∫_0^∞ e^{-πρ²s}/√(s + 3t) ds`. -/
private lemma gauss_linear {ρ : ℝ} (hρ : ρ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) / (w - I * ρ) =
      π * ρ * I * ∫ s in Ioi (0 : ℝ),
        ((Real.exp (-π * ρ ^ 2 * s) : ℝ) : ℂ) / ((Real.sqrt (s + 3 * t) : ℝ) : ℂ) := by
  have h3 : 0 < ((3 * t : ℝ) * I : ℂ).im := by simp; linarith
  have hg := LerchSums.gaussian_over_linear (r := -ρ) (neg_ne_zero.2 hρ) h3
  have hl : (fun w : ℝ ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) / (w - I * ρ)) =
      fun w : ℝ ↦ cexp (π * I * ((3 * t : ℝ) * I : ℂ) * (w : ℂ) ^ 2) / (w + I * ((-ρ : ℝ) : ℂ)) := by
    funext w
    congr 1
    · rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    · push_cast; ring
  have hint : ∫ s in Ioi (0 : ℝ), cexp (π * I * ((-ρ : ℝ) : ℂ) ^ 2 * (0 + (s : ℂ) * I)) /
      sqrtBranch (-I * (0 + (s : ℂ) * I + ((3 * t : ℝ) * I : ℂ))) =
      ∫ s in Ioi (0 : ℝ), ((Real.exp (-π * ρ ^ 2 * s) : ℝ) : ℂ) /
        ((Real.sqrt (s + 3 * t) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : (0 : ℝ) < s := hs
    have e1 : -I * (0 + (s : ℂ) * I + ((3 * t : ℝ) * I : ℂ)) = ((s + 3 * t : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have e2 : π * I * ((-ρ : ℝ) : ℂ) ^ 2 * (0 + (s : ℂ) * I) = ((-π * ρ ^ 2 * s : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e1, e2, sqrtBranch_ofReal_pos' (by positivity), Complex.ofReal_exp]
  rw [hl, hg, verticalRayIntegral, hint]
  push_cast; ring

/-- Per-term integration by parts on `(a, ∞)`. -/
private lemma ibp_term {r T a : ℝ} (hr : r ≠ 0) (hT : 0 < T) (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ))) (Ioi a) ∧
    IntegrableOn (fun s ↦ Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ))) (Ioi a) ∧
    r * ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ)) =
      Real.exp (-π * r ^ 2 * a) * (a + T) ^ (-(1 / 2 : ℝ)) / (π * r) -
        1 / (2 * π * r) * ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)) := by
  have hc : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  have hpos : ∀ s ∈ Ici a, 0 < s + T := fun s hs ↦ by have : a ≤ s := hs; linarith
  -- domination by `C e^{-π r² s}`
  have hexp : IntegrableOn (fun s ↦ Real.exp (-(π * r ^ 2) * s)) (Ioi a) :=
    exp_neg_integrableOn_Ioi a hc
  have hcont : ∀ e : ℝ, ContinuousOn (fun s ↦ Real.exp (-π * r ^ 2 * s) * (s + T) ^ e) (Ici a) :=
    fun e ↦ (by fun_prop : Continuous fun s ↦ Real.exp (-π * r ^ 2 * s)).continuousOn.mul
      (fun s hs ↦ ((continuous_id.add continuous_const).continuousAt.rpow_const
        (Or.inl (hpos s hs).ne')).continuousWithinAt)
  have hint : ∀ e : ℝ, e ≤ 0 →
      IntegrableOn (fun s ↦ Real.exp (-π * r ^ 2 * s) * (s + T) ^ e) (Ioi a) := by
    intro e he
    refine Integrable.mono' (hexp.mul_const ((a + T) ^ e))
      ((hcont e).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_))
    have hs' : a ≤ s := le_of_lt hs
    have h1 : 0 < s + T := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show -(π * r ^ 2) * s = -π * r ^ 2 * s by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he)
      (Real.exp_pos _).le
  have h1 := hint (-(1 / 2)) (by norm_num)
  have h3 := hint (-(3 / 2)) (by norm_num)
  refine ⟨h1, h3, ?_⟩
  -- FTC for `F(s) = -e^{-πr²s}(s+T)^{-1/2}/(πr²)`
  set F : ℝ → ℝ := fun s ↦ -(Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ))) / (π * r ^ 2)
    with hF
  have hderiv : ∀ s ∈ Ici a, HasDerivAt F
      (Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ)) +
        1 / (2 * π * r ^ 2) * (Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)))) s := by
    intro s hs
    have hsT := hpos s hs
    have he : HasDerivAt (fun s ↦ Real.exp (-π * r ^ 2 * s)) (Real.exp (-π * r ^ 2 * s) * (-π * r ^ 2)) s := by
      have := ((hasDerivAt_id' s).const_mul (-π * r ^ 2)).exp
      rwa [mul_one] at this
    have hp : HasDerivAt (fun s ↦ (s + T) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (s + T) ^ (-(1 / 2 : ℝ) - 1)) s := by
      have := ((hasDerivAt_id' s).add_const T).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hsT.ne')
      rwa [one_mul] at this
    have := ((he.mul hp).neg).div_const (π * r ^ 2)
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num] at this
    convert this using 1
    have hc' : π * r ^ 2 ≠ 0 := hc.ne'
    field_simp
    ring
  have hFt : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun s ↦ Real.exp (-π * r ^ 2 * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -π * r ^ 2 < 0 by
        nlinarith [Real.pi_pos]))
      simpa [Function.comp_def] using this
    have hb : ∀ᶠ s in atTop, (s + T) ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact Real.rpow_le_rpow_of_nonpos hT (by linarith) (by norm_num)
    have hp : ∀ᶠ s in atTop, 0 ≤ (s + T) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact Real.rpow_nonneg (by linarith) _
    have hprod : Tendsto (fun s ↦ Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (by filter_upwards [hp] with s hs; exact mul_nonneg (Real.exp_pos _).le hs)
        (by filter_upwards [hb] with s hs; exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
        (by simpa using h0.mul_const (T ^ (-(1 / 2 : ℝ))))
    simpa [hF] using (hprod.neg).div_const (π * r ^ 2)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h1.add (h3.const_mul _)) hFt
  rw [integral_add h1 (h3.const_mul _), integral_const_mul] at hftc
  have : ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ)) =
      -F a - 1 / (2 * π * r ^ 2) * ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)) := by
    linarith
  rw [this, hF]
  field_simp

/-- `∑_n |n + ρ|^k e^{-πa(n+ρ)²} < ∞` for `a > 0`, `k ≤ 1`. -/
private lemma gauss_shift_summable {a : ℝ} (ha : 0 < a) (ρ : ℝ) {k : ℕ} (hk : k ≤ 1) :
    Summable (fun n : ℤ ↦ |(n : ℝ) + ρ| ^ k * Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2)) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound (a * |ρ|) ha 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound (a * |ρ|) ha 1
  simp only [Int.cast_abs, pow_zero, one_mul, pow_one] at h0 h1
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((h1.add (h0.mul_left (|ρ| + 1))))
  set E := Real.exp (-π * (a * (n : ℝ) ^ 2 - 2 * (a * |ρ|) * |(n : ℝ)|)) with hE
  have hexp : Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2) ≤ E := by
    apply Real.exp_le_exp.2
    have h2 : -(|ρ| * |(n : ℝ)|) ≤ ρ * n := by
      rw [← abs_mul]; exact neg_abs_le _
    have key : a * (n : ℝ) ^ 2 - 2 * (a * |ρ|) * |(n : ℝ)| ≤ a * ((n : ℝ) + ρ) ^ 2 := by
      nlinarith [sq_nonneg ρ, mul_le_mul_of_nonneg_left h2 ha.le, mul_nonneg ha.le (sq_nonneg ρ)]
    nlinarith [mul_le_mul_of_nonneg_left key Real.pi_pos.le]
  have hE0 : 0 < E := Real.exp_pos _
  have habs : |(n : ℝ) + ρ| ≤ |(n : ℝ)| + |ρ| := abs_add_le _ _
  have hn0 := abs_nonneg (n : ℝ)
  have hρ0 := abs_nonneg ρ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · simp only [pow_zero, one_mul]
    nlinarith [mul_nonneg hn0 hE0.le]
  · simp only [pow_one]
    have := mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)
    nlinarith [mul_nonneg hn0 hE0.le]

/-- The pair bound: `|φ(m+ρ) - φ(m-ρ)| ≤ 6ρ/(m-ρ)²` for `φ(x) = e^{-πax²}/x`, `a ≥ 0`, `m ≥ 1`. -/
private lemma pair_bound {a ρ : ℝ} (ha : 0 ≤ a) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {m : ℝ} (hm : 1 ≤ m) :
    |Real.exp (-π * a * (m + ρ) ^ 2) / (m + ρ) - Real.exp (-π * a * (m - ρ) ^ 2) / (m - ρ)| ≤
      6 * ρ / (m - ρ) ^ 2 := by
  set φ : ℝ → ℝ := fun x ↦ Real.exp (-π * a * x ^ 2) / x with hφ
  have hx0 : 0 < m - ρ := by linarith
  have hd : ∀ x ∈ Icc (m - ρ) (m + ρ), HasDerivAt φ
      (-(Real.exp (-π * a * x ^ 2) * (1 / x ^ 2 + 2 * π * a))) x := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le hx0 hx.1
    have he : HasDerivAt (fun x ↦ Real.exp (-π * a * x ^ 2))
        (Real.exp (-π * a * x ^ 2) * (-π * a * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (-π * a)).exp
      simpa [mul_comm] using this
    have := he.div (hasDerivAt_id' x) hx'.ne'
    convert this using 1
    field_simp
    ring
  have hb : ∀ x ∈ Icc (m - ρ) (m + ρ), ‖deriv φ x‖ ≤ 3 / (m - ρ) ^ 2 := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le hx0 hx.1
    rw [(hd x hx).deriv, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set y := π * a * x ^ 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hey : y * Real.exp (-y) ≤ 1 := by
      have := Real.add_one_le_exp y
      have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-y), Real.exp_pos y]
    have h1 : Real.exp (-π * a * x ^ 2) = Real.exp (-y) := by rw [hy]; ring_nf
    have hx2 : (m - ρ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0.le hx.1 2
    have hxx : 0 < x ^ 2 := by positivity
    rw [h1]
    have hmain : Real.exp (-y) * (1 / x ^ 2 + 2 * π * a) ≤ 3 / x ^ 2 := by
      have : Real.exp (-y) * (2 * π * a) = 2 / x ^ 2 * (y * Real.exp (-y)) := by
        rw [hy]; field_simp
      have he1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [mul_add, this]
      have : 2 / x ^ 2 * (y * Real.exp (-y)) ≤ 2 / x ^ 2 := by
        have := div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hxx.le
        nlinarith
      have : Real.exp (-y) * (1 / x ^ 2) ≤ 1 / x ^ 2 := by
        have := div_nonneg zero_le_one hxx.le
        nlinarith
      have h3 : 3 / x ^ 2 = 1 / x ^ 2 + 2 / x ^ 2 := by ring
      linarith
    exact hmain.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hx2)
  have := (convex_Icc (m - ρ) (m + ρ)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hd x hx).differentiableAt) hb (left_mem_Icc.2 (by linarith))
    (right_mem_Icc.2 (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show m + ρ - (m - ρ) = 2 * ρ by ring,
    abs_of_pos (by linarith : 0 < 2 * ρ)] at this
  calc _ = |φ (m + ρ) - φ (m - ρ)| := rfl
    _ ≤ 3 / (m - ρ) ^ 2 * (2 * ρ) := this
    _ = 6 * ρ / (m - ρ) ^ 2 := by ring

/-- Finite symmetric sums as paired sums. -/
private lemma sum_Icc_pair (g : ℤ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n =
      ∑ m ∈ Finset.range (M + 1), (g m + g (-(m : ℤ))) - g 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hs, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ _ (M + 1)]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

/-- `|n + ρ| ≥ ρ` for `0 < ρ ≤ 1/2`. -/
private lemma abs_shift_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (n : ℤ) : ρ ≤ |(n : ℝ) + ρ| := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- `∑_n 1/|n + ρ|³ < ∞`. -/
private lemma summable_inv_cube {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    Summable (fun n : ℤ ↦ 1 / |(n : ℝ) + ρ| ^ 3) := by
  have hb := (summable_one_div_int_pow (p := 3)).2 (by norm_num)
  have hb' : Summable (fun n : ℤ ↦ 8 * |1 / (n : ℝ) ^ 3|) := (hb.abs).mul_left 8
  refine Summable.of_norm_bounded_eventually hb' ?_
  refine Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_singleton_iff]
  by_contra h0
  apply (lt_irrefl _ (lt_of_lt_of_le hn ?_))
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have h2 : |(n : ℝ)| / 2 ≤ |(n : ℝ) + ρ| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (-ρ)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hρ0] at this; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_div, abs_one, abs_pow]
  have h3 : (|(n : ℝ)| / 2) ^ 3 ≤ |(n : ℝ) + ρ| ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : 0 < |(n : ℝ)| ^ 3 := by positivity
  have h5 : 0 < |(n : ℝ) + ρ| := lt_of_lt_of_le hρ0 (abs_shift_ge hρ0 hρ1 n)
  rw [div_le_iff₀ (pow_pos h5 3)]
  calc 1 = 8 * (1 / |(n : ℝ)| ^ 3) * ((|(n : ℝ)| / 2) ^ 3) := by field_simp; ring
    _ ≤ 8 * (1 / |(n : ℝ)| ^ 3) * |(n : ℝ) + ρ| ^ 3 := by gcongr

/-- `∫_{(a,∞)} h → ∫_{(0,∞)} h` as `a ↓ 0`. -/
private lemma tendsto_setIntegral_Ioi {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0)) :
    Tendsto (fun a ↦ ∫ s in Ioi a, h s) (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, h s)) := by
  have heq : ∀ a : ℝ, 0 ≤ a → ∫ s in Ioi a, h s = ∫ s in Ioi 0, (Ioi a).indicator h s := by
    intro a ha
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Ioi_subset_Ioi ha)]
  have hlim : Tendsto (fun a ↦ ∫ s in Ioi 0, (Ioi a).indicator h s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi 0, h s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖h s‖) ?_ ?_ hh.norm ?_
    · exact Eventually.of_forall fun a ↦ (hh.aestronglyMeasurable.indicator measurableSet_Ioi)
    · exact Eventually.of_forall fun a ↦ Eventually.of_forall fun s ↦ by
        exact norm_indicator_le_norm_self _ _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      have hs0 : (0 : ℝ) < s := hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs0] with a ha
      rw [indicator_of_mem (show s ∈ Ioi a from ha.2)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (heq a (le_of_lt ha)).symm

/-- Bounds for `D(r, a) = ∫_{(a,∞)} e^{-πr²s}(s+T)^{-3/2} ds`. -/
private lemma D_bound {r T a : ℝ} (hr : r ≠ 0) (hT : 0 < T) (ha : 0 ≤ a) :
    0 ≤ ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)) ∧
    ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)) ≤
      T ^ (-(3 / 2 : ℝ)) * Real.exp (-π * r ^ 2 * a) / (π * r ^ 2) := by
  have hc : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  obtain ⟨-, h3, -⟩ := ibp_term hr hT ha
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_, ?_⟩
  · have : 0 < s + T := by have : a < s := hs; linarith
    positivity
  · have hexp : IntegrableOn (fun s ↦ Real.exp (-π * r ^ 2 * s)) (Ioi a) := by
      have := exp_neg_integrableOn_Ioi a hc
      refine this.congr_fun (fun s _ ↦ by ring_nf) measurableSet_Ioi
    calc ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ))
        ≤ ∫ s in Ioi a, Real.exp (-π * r ^ 2 * s) * T ^ (-(3 / 2 : ℝ)) := by
          refine setIntegral_mono_on h3 (hexp.mul_const _) measurableSet_Ioi fun s hs ↦ ?_
          have : a < s := hs
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT (by linarith)
            (by norm_num)) (Real.exp_pos _).le
      _ = T ^ (-(3 / 2 : ℝ)) * Real.exp (-π * r ^ 2 * a) / (π * r ^ 2) := by
          rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) a]
          field_simp

/-- **Step 5.** Symmetric summation of the Gaussian-recall terms against `∫_0^∞ Θ f`. -/
private theorem step5 {ε : ℤ → ℝ} (hε : ∀ n, |ε n| = 1) (hεs : ∀ n, ε (-n) = ε n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {T : ℝ} (hT : 0 < T)
    (hΘ : IntegrableOn (fun s ↦ (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
      Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s)) * (s + T) ^ (-(1 / 2 : ℝ))) (Ioi 0)) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ε n * ((n : ℝ) + ρ) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s) * (s + T) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s)) * (s + T) ^ (-(1 / 2 : ℝ)))) := by
  set r : ℤ → ℝ := fun n ↦ (n : ℝ) + ρ with hr
  have hrabs : ∀ n, ρ ≤ |r n| := abs_shift_ge hρ0 hρ1
  have hr0 : ∀ n, r n ≠ 0 := fun n h ↦ by have := hrabs n; rw [h, abs_zero] at this; linarith
  set f : ℝ → ℝ := fun s ↦ (s + T) ^ (-(1 / 2 : ℝ)) with hf
  set D : ℤ → ℝ → ℝ := fun n a ↦
    ∫ s in Ioi a, Real.exp (-π * r n ^ 2 * s) * (s + T) ^ (-(3 / 2 : ℝ)) with hD
  set g : ℝ → ℤ → ℝ := fun a n ↦ ε n * Real.exp (-π * r n ^ 2 * a) / r n with hg
  set P : ℝ → ℕ → ℝ := fun a m ↦ g a m + g a (-(m : ℤ)) with hP
  set B : ℤ → ℝ := fun n ↦ ε n / r n * D n 0 with hB
  -- bounds
  have hDb : ∀ n (a : ℝ), 0 ≤ a → |D n a| ≤ T ^ (-(3 / 2 : ℝ)) / π * (1 / |r n| ^ 2) := by
    intro n a ha
    obtain ⟨h0, h1⟩ := D_bound (hr0 n) hT ha
    rw [abs_of_nonneg h0]
    refine h1.trans ?_
    have hr2 : 0 < r n ^ 2 := by have := sq_pos_of_ne_zero (hr0 n); positivity
    rw [sq_abs, div_mul_div_comm, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : Real.exp (-π * r n ^ 2 * a) ≤ 1 := Real.exp_le_one_iff.2 (by
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg (r n))) ha])
    have := Real.rpow_nonneg hT.le (-(3 / 2 : ℝ))
    nlinarith
  have hcube := summable_inv_cube hρ0 hρ1
  have hBdom : ∀ n (a : ℝ), 0 ≤ a → |ε n / r n * D n a| ≤ T ^ (-(3 / 2 : ℝ)) / π * (1 / |r n| ^ 3) := by
    intro n a ha
    have hra : 0 < |r n| := lt_of_lt_of_le hρ0 (hrabs n)
    rw [abs_mul, abs_div, hε n]
    calc 1 / |r n| * |D n a| ≤ 1 / |r n| * (T ^ (-(3 / 2 : ℝ)) / π * (1 / |r n| ^ 2)) :=
          mul_le_mul_of_nonneg_left (hDb n a ha) (by positivity)
      _ = T ^ (-(3 / 2 : ℝ)) / π * (1 / |r n| ^ 3) := by field_simp
  have hBsum : Summable B := by
    refine Summable.of_norm_bounded (hcube.mul_left (T ^ (-(3 / 2 : ℝ)) / π)) fun n ↦ ?_
    rw [Real.norm_eq_abs]; exact hBdom n 0 le_rfl
  -- the pairs
  set dd : ℕ → ℝ := fun m ↦ if m = 0 then 2 / ρ else 6 * ρ / ((m : ℝ) - ρ) ^ 2 with hdd
  have hPb : ∀ (a : ℝ), 0 ≤ a → ∀ m : ℕ, |P a m| ≤ dd m := by
    intro a ha m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [hP, hg, hr, hdd, ↓reduceIte, Nat.cast_zero, Int.cast_zero, neg_zero, zero_add]
      rw [← two_mul, abs_mul, abs_div, abs_mul, hε 0, abs_two, abs_of_pos hρ0,
        abs_of_pos (Real.exp_pos _), one_mul]
      have : Real.exp (-π * ρ ^ 2 * a) ≤ 1 := Real.exp_le_one_iff.2 (by
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ρ)) ha])
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ0]; linarith
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hpb := pair_bound ha hρ0 hρ1 hm1
      simp only [hP, hg, hr, hdd, (Nat.pos_iff_ne_zero.1 hm), ↓reduceIte]
      rw [show ((-(m : ℤ) : ℤ) : ℝ) + ρ = -((m : ℝ) - ρ) by push_cast; ring, hεs, Int.cast_natCast,
        neg_sq, div_neg, ← sub_eq_add_neg,
        show ε (m : ℤ) * Real.exp (-π * ((m : ℝ) + ρ) ^ 2 * a) / ((m : ℝ) + ρ) -
          ε (m : ℤ) * Real.exp (-π * ((m : ℝ) - ρ) ^ 2 * a) / ((m : ℝ) - ρ) =
          ε (m : ℤ) * (Real.exp (-π * a * ((m : ℝ) + ρ) ^ 2) / ((m : ℝ) + ρ) -
            Real.exp (-π * a * ((m : ℝ) - ρ) ^ 2) / ((m : ℝ) - ρ)) by ring_nf, abs_mul, hε, one_mul]
      exact hpb
  have hddsum : Summable dd := by
    have hb : Summable (fun m : ℕ ↦ 24 * ρ * (1 / (m : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
    refine Summable.of_norm_bounded_eventually hb ?_
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton 0).subset fun m hm ↦ ?_)
    simp only [Set.mem_ofPred_eq, not_le] at hm
    simp only [Set.mem_singleton_iff]
    by_contra h0
    apply (lt_irrefl _ (lt_of_lt_of_le hm ?_))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    simp only [hdd, h0, ↓reduceIte]
    have hmr : (m : ℝ) / 2 ≤ (m : ℝ) - ρ := by linarith
    have h2 : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hmr 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by nlinarith)]
    calc 6 * ρ = 24 * ρ * (1 / (m : ℝ) ^ 2) * ((m : ℝ) / 2) ^ 2 := by field_simp; ring
      _ ≤ 24 * ρ * (1 / (m : ℝ) ^ 2) * ((m : ℝ) - ρ) ^ 2 := by gcongr
  have hPlim : Tendsto (fun a ↦ ∑' m, P a m) (𝓝[>] 0) (𝓝 (∑' m, P 0 m)) := by
    refine tendsto_tsum_of_dominated_convergence hddsum (fun m ↦ ?_) ?_
    · have : Continuous fun a ↦ P a m := by simp only [hP, hg]; fun_prop
      exact this.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha m
      rw [Real.norm_eq_abs]; exact hPb a (le_of_lt ha) m
  have hP0sum : Summable (P 0) :=
    Summable.of_norm_bounded hddsum fun m ↦ by rw [Real.norm_eq_abs]; exact hPb 0 le_rfl m
  set S₀ : ℝ := ∑' m, P 0 m - g 0 0 with hS₀
  -- the right-hand side
  have hterm : ∀ n : ℤ, ε n * r n * ∫ s in Ioi (0 : ℝ), Real.exp (-π * r n ^ 2 * s) * f s =
      T ^ (-(1 / 2 : ℝ)) / π * g 0 n - 1 / (2 * π) * B n := by
    intro n
    obtain ⟨-, -, h⟩ := ibp_term (hr0 n) hT le_rfl
    rw [mul_assoc, h]
    simp only [hg, hB, hD, mul_zero, Real.exp_zero, zero_add]
    have := hr0 n
    field_simp
  have hRHS : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ε n * r n *
      ∫ s in Ioi (0 : ℝ), Real.exp (-π * r n ^ 2 * s) * f s) atTop
      (𝓝 (T ^ (-(1 / 2 : ℝ)) / π * S₀ - 1 / (2 * π) * ∑' n, B n)) := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_pair]
    have h1 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), P 0 m) atTop (𝓝 (∑' m, P 0 m)) :=
      hP0sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), (B m + B (-(m : ℤ)))) atTop
        (𝓝 (∑' n, B n + B 0)) :=
      hBsum.hasSum.nat_add_neg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h1' := (h1.sub_const (g 0 0)).const_mul (T ^ (-(1 / 2 : ℝ)) / π)
    have h2' := (h2.sub_const (B 0)).const_mul (1 / (2 * π))
    simp only [hP, add_sub_cancel_right] at h1' h2' ⊢
    exact h1'.sub h2'
  -- the left-hand side at height `a > 0`
  have hgsum : ∀ a : ℝ, 0 < a → Summable (g a) := by
    intro a ha
    refine Summable.of_norm_bounded ((gauss_shift_summable ha ρ (k := 0) (by norm_num)).mul_left
      (1 / ρ)) fun n ↦ ?_
    simp only [hg, Real.norm_eq_abs, pow_zero, one_mul]
    have hra : 0 < |r n| := lt_of_lt_of_le hρ0 (hrabs n)
    rw [abs_div, abs_mul, hε, one_mul, abs_of_pos (Real.exp_pos _)]
    rw [show -π * r n ^ 2 * a = -π * a * ((n : ℝ) + ρ) ^ 2 by simp only [hr]; ring]
    rw [div_le_iff₀ hra]
    have := Real.exp_pos (-π * a * ((n : ℝ) + ρ) ^ 2)
    calc Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2) = 1 / ρ * Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2) * ρ := by
          field_simp
      _ ≤ 1 / ρ * Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2) * |r n| := by gcongr; exact hrabs n
  have hAb : ∀ n (a : ℝ), 0 ≤ a →
      ∫ s in Ioi a, Real.exp (-π * r n ^ 2 * s) * f s ≤
        T ^ (-(1 / 2 : ℝ)) * Real.exp (-π * r n ^ 2 * a) / (π * r n ^ 2) := by
    intro n a ha
    have hc : 0 < π * r n ^ 2 := by have := sq_pos_of_ne_zero (hr0 n); positivity
    obtain ⟨h1, -, -⟩ := ibp_term (hr0 n) hT ha
    have hexp : IntegrableOn (fun s ↦ Real.exp (-π * r n ^ 2 * s)) (Ioi a) := by
      have := exp_neg_integrableOn_Ioi a hc
      refine this.congr_fun (fun s _ ↦ by ring_nf) measurableSet_Ioi
    calc ∫ s in Ioi a, Real.exp (-π * r n ^ 2 * s) * f s
        ≤ ∫ s in Ioi a, Real.exp (-π * r n ^ 2 * s) * T ^ (-(1 / 2 : ℝ)) := by
          refine setIntegral_mono_on h1 (hexp.mul_const _) measurableSet_Ioi fun s hs ↦ ?_
          have : a < s := hs
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT (by linarith)
            (by norm_num)) (Real.exp_pos _).le
      _ = T ^ (-(1 / 2 : ℝ)) * Real.exp (-π * r n ^ 2 * a) / (π * r n ^ 2) := by
          rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) a]
          field_simp
  have hIa : ∀ a : ℝ, 0 < a → ∫ s in Ioi a, (∑' n : ℤ, ε n * r n * Real.exp (-π * r n ^ 2 * s)) * f s =
      f a / π * ∑' n, g a n - 1 / (2 * π) * ∑' n, ε n / r n * D n a := by
    intro a ha
    have hF : ∀ n, IntegrableOn (fun s ↦ ε n * r n * Real.exp (-π * r n ^ 2 * s) * f s) (Ioi a) :=
      fun n ↦ by
        obtain ⟨h1, -, -⟩ := ibp_term (hr0 n) hT ha.le
        have h2 : IntegrableOn (fun s ↦ ε n * r n * (Real.exp (-π * r n ^ 2 * s) * f s)) (Ioi a) :=
          h1.const_mul _
        simpa only [mul_assoc] using h2
    have hFsum : Summable (fun n ↦ ∫ s in Ioi a, ‖ε n * r n * Real.exp (-π * r n ^ 2 * s) * f s‖) := by
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((gauss_shift_summable ha ρ (k := 0) (by norm_num)).mul_left (T ^ (-(1 / 2 : ℝ)) / (π * ρ)))
      have hra : 0 < |r n| := lt_of_lt_of_le hρ0 (hrabs n)
      have heq : (fun s ↦ ‖ε n * r n * Real.exp (-π * r n ^ 2 * s) * f s‖) =ᵐ[volume.restrict (Ioi a)]
          fun s ↦ |r n| * (Real.exp (-π * r n ^ 2 * s) * f s) := by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
        have : a < s := hs
        have hfs : 0 ≤ f s := Real.rpow_nonneg (by linarith) _
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hε, one_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg hfs, mul_assoc]
      rw [integral_congr_ae heq, integral_const_mul]
      calc |r n| * ∫ s in Ioi a, Real.exp (-π * r n ^ 2 * s) * f s
          ≤ |r n| * (T ^ (-(1 / 2 : ℝ)) * Real.exp (-π * r n ^ 2 * a) / (π * r n ^ 2)) :=
            mul_le_mul_of_nonneg_left (hAb n a ha.le) hra.le
        _ = T ^ (-(1 / 2 : ℝ)) / (π * |r n|) * Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2) := by
            rw [show -π * r n ^ 2 * a = -π * a * ((n : ℝ) + ρ) ^ 2 by simp only [hr]; ring,
              ← sq_abs (r n)]
            field_simp
        _ ≤ T ^ (-(1 / 2 : ℝ)) / (π * ρ) * (|(n : ℝ) + ρ| ^ 0 * Real.exp (-π * a * ((n : ℝ) + ρ) ^ 2)) := by
            rw [pow_zero, one_mul]
            gcongr
            exact hrabs n
    have hfub := integral_tsum_of_summable_integral_norm hF hFsum
    simp_rw [← tsum_mul_right]
    rw [← hfub]
    have hper : ∀ n, ∫ s in Ioi a, ε n * r n * Real.exp (-π * r n ^ 2 * s) * f s =
        f a / π * g a n - 1 / (2 * π) * (ε n / r n * D n a) := by
      intro n
      obtain ⟨-, -, h⟩ := ibp_term (hr0 n) hT ha.le
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
      simp only [← mul_assoc] at h ⊢
      rw [mul_assoc (ε n), h]
      simp only [hg, hD, hf]
      have := hr0 n
      field_simp
    simp_rw [hper]
    have hDsum : Summable (fun n ↦ ε n / r n * D n a) :=
      Summable.of_norm_bounded (hcube.mul_left (T ^ (-(3 / 2 : ℝ)) / π)) fun n ↦ by
        rw [Real.norm_eq_abs]; exact hBdom n a ha.le
    rw [Summable.tsum_sub ((hgsum a ha).mul_left _) (hDsum.mul_left _), tsum_mul_left, tsum_mul_left]
  -- limits as `a ↓ 0`
  have hfl : Tendsto f (𝓝[>] 0) (𝓝 (T ^ (-(1 / 2 : ℝ)))) := by
    have : ContinuousAt f 0 := by
      simp only [hf]
      exact ((continuous_id.add continuous_const).continuousAt).rpow_const (Or.inl (by simp; linarith))
    simpa [hf] using this.tendsto.mono_left nhdsWithin_le_nhds
  have hgl : Tendsto (fun a ↦ ∑' n, g a n) (𝓝[>] 0) (𝓝 S₀) := by
    have hg0 : Tendsto (fun a ↦ g a 0) (𝓝[>] 0) (𝓝 (g 0 0)) := by
      have : Continuous fun a ↦ g a 0 := by simp only [hg]; fun_prop
      exact this.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine (hPlim.sub hg0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h := ((hgsum a ha).hasSum.nat_add_neg).tsum_eq
    simp only [hP]
    rw [h]; ring
  have hDl : Tendsto (fun a ↦ ∑' n, ε n / r n * D n a) (𝓝[>] 0) (𝓝 (∑' n, B n)) := by
    refine tendsto_tsum_of_dominated_convergence (hcube.mul_left (T ^ (-(3 / 2 : ℝ)) / π))
      (fun n ↦ ?_) ?_
    · obtain ⟨-, h3, -⟩ := ibp_term (hr0 n) hT le_rfl
      exact (tendsto_setIntegral_Ioi h3).const_mul _
    · filter_upwards [self_mem_nhdsWithin] with a ha n
      rw [Real.norm_eq_abs]; exact hBdom n a (le_of_lt ha)
  have hI : Tendsto (fun a ↦ ∫ s in Ioi a, (∑' n : ℤ, ε n * r n * Real.exp (-π * r n ^ 2 * s)) * f s)
      (𝓝[>] 0) (𝓝 (T ^ (-(1 / 2 : ℝ)) / π * S₀ - 1 / (2 * π) * ∑' n, B n)) := by
    refine (((hfl.div_const π).mul hgl).sub (hDl.const_mul _)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hIa a ha).symm
  have hval := tendsto_nhds_unique (tendsto_setIntegral_Ioi hΘ) hI
  rw [hval]
  exact hRHS

private lemma sum_Icc_pair' {E : Type*} [AddCommGroup E] (g : ℤ → E) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n =
      ∑ m ∈ Finset.range (M + 1), (g m + g (-(m : ℤ))) - g 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hs, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ _ (M + 1)]
    · push_cast; abel
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

/-- Symmetric partial sums of a summable family over `ℤ` converge to its sum. -/
private lemma tendsto_sum_Icc {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {g : ℤ → E}
    (hg : Summable g) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n) atTop (𝓝 (∑' n, g n)) := by
  simp_rw [sum_Icc_pair']
  have h := hg.hasSum.nat_add_neg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa using h.sub_const (g 0)

private lemma summable_inv_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    Summable (fun n : ℤ ↦ 1 / |(n : ℝ) + ρ| ^ 2) := by
  have hb := (summable_one_div_int_pow (p := 2)).2 (by norm_num)
  have hb' : Summable (fun n : ℤ ↦ 4 * |1 / (n : ℝ) ^ 2|) := (hb.abs).mul_left 4
  refine Summable.of_norm_bounded_eventually hb' ?_
  refine Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_singleton_iff]
  by_contra h0
  apply (lt_irrefl _ (lt_of_lt_of_le hn ?_))
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have h2 : |(n : ℝ)| / 2 ≤ |(n : ℝ) + ρ| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (-ρ)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hρ0] at this; linarith
  have h5 : 0 < |(n : ℝ) + ρ| := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_div, abs_one, abs_pow,
    div_le_iff₀ (pow_pos h5 2)]
  have h3 : (|(n : ℝ)| / 2) ^ 2 ≤ |(n : ℝ) + ρ| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 0 < |(n : ℝ)| ^ 2 := by positivity
  calc 1 = 4 * (1 / |(n : ℝ)| ^ 2) * ((|(n : ℝ)| / 2) ^ 2) := by field_simp; ring
    _ ≤ 4 * (1 / |(n : ℝ)| ^ 2) * |(n : ℝ) + ρ| ^ 2 := by gcongr

/-- **Step 4.** Interchange of the symmetric sum with `∫_ℝ` against `e^{-3πtw²}`. -/
private theorem step4 {ε : ℤ → ℝ} (hε : ∀ n, |ε n| = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t) (L : ℝ → ℂ)
    (hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (ε n : ℂ) / (w - I * ((n : ℝ) + ρ))) atTop (𝓝 (L w))) :
    Integrable (fun w : ℝ ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * L w) ∧
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (ε n : ℂ) *
        ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) / (w - I * ((n : ℝ) + ρ)))
      atTop (𝓝 (∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * L w)) := by
  set r : ℤ → ℝ := fun n ↦ (n : ℝ) + ρ with hr
  have hrabs : ∀ n : ℤ, ρ ≤ |r n| := by
    intro n
    rcases le_or_gt 0 n with h | h
    · have : (0 : ℝ) ≤ n := by exact_mod_cast h
      simp only [hr]; rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      simp only [hr]; rw [abs_of_neg (by linarith)]; linarith
  have hr0 : ∀ n, r n ≠ 0 := fun n h ↦ by have := hrabs n; rw [h, abs_zero] at this; linarith
  set e : ℝ → ℂ := fun w ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) with he
  have hc : 0 < 3 * π * t := by positivity
  have heint : Integrable e := by
    have := (integrable_exp_neg_mul_sq hc).ofReal (𝕜 := ℂ)
    refine this.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [he]; congr 2; ring
  have hwe : Integrable (fun w : ℝ ↦ |w| * Real.exp (-3 * π * t * w ^ 2)) := by
    have := (integrable_mul_exp_neg_mul_sq hc).norm
    refine this.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; congr 2; ring
  have hden : ∀ (n : ℤ) (w : ℝ), (r n : ℝ) ≤ ‖(w : ℂ) - I * r n‖ ∨ True := fun _ _ ↦ Or.inr trivial
  have hnorm : ∀ (n : ℤ) (w : ℝ), |r n| ≤ ‖(w : ℂ) - I * r n‖ := by
    intro n w
    have := abs_im_le_norm ((w : ℂ) - I * r n)
    simpa using this
  have hne : ∀ (n : ℤ) (w : ℝ), (w : ℂ) - I * r n ≠ 0 := by
    intro n w h
    have := hnorm n w; rw [h, norm_zero] at this
    linarith [hrabs n]
  set b : ℤ → ℝ → ℂ := fun n w ↦ (ε n : ℂ) * (1 / ((w : ℂ) - I * r n) + 1 / (I * r n)) with hb
  have hbb : ∀ n w, ‖b n w‖ ≤ |w| * (1 / |r n| ^ 2) := by
    intro n w
    have hrn : (r n : ℂ) ≠ 0 := by exact_mod_cast hr0 n
    have heq : b n w = (ε n : ℂ) * w / (((w : ℂ) - I * r n) * (I * r n)) := by
      simp only [hb]; field_simp [hne n w]; ring
    rw [heq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, hε, one_mul]
    have hra : 0 < |r n| := lt_of_lt_of_le hρ0 (hrabs n)
    rw [div_le_iff₀ (mul_pos (lt_of_lt_of_le hra (hnorm n w)) hra)]
    have := hnorm n w
    calc |w| = |w| * (1 / |r n| ^ 2) * (|r n| * |r n|) := by field_simp
      _ ≤ |w| * (1 / |r n| ^ 2) * (‖(w : ℂ) - I * r n‖ * |r n|) := by gcongr
  have hsq := summable_inv_sq hρ0 hρ1
  have hbsum : ∀ w, Summable (fun n ↦ b n w) := fun w ↦
    Summable.of_norm_bounded (hsq.mul_left |w|) (fun n ↦ hbb n w)
  -- the constants
  have hcM : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (ε n : ℂ) * (1 / (I * r n))) atTop (𝓝 (∑' n, b n w - L w)) := by
    intro w hw
    refine ((tendsto_sum_Icc (hbsum w)).sub (hL w hw)).congr fun M ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hb, hr]; push_cast; ring
  set C₀ := ∑' n, b n 1 - L 1 with hC₀
  have hLw : ∀ w : ℝ, w ≠ 0 → L w = ∑' n, b n w - C₀ := by
    intro w hw
    have := tendsto_nhds_unique (hcM w hw) (hcM 1 one_ne_zero)
    rw [hC₀, ← this]; ring
  -- integrals
  have hbint : ∀ n, Integrable (fun w ↦ e w * b n w) := by
    intro n
    refine Integrable.mono' (hwe.mul_const (1 / |r n| ^ 2)) ?_ (Eventually.of_forall fun w ↦ ?_)
    · have hc1 : Continuous (fun w : ℝ ↦ b n w) := by
        simp only [hb]
        exact continuous_const.mul (((continuous_const.div (Complex.continuous_ofReal.sub
          continuous_const) (fun w ↦ hne n w))).add continuous_const)
      exact (heint.aestronglyMeasurable.mul hc1.aestronglyMeasurable)
    · rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-3 * π * t * w ^ 2) * ‖b n w‖ ≤ Real.exp (-3 * π * t * w ^ 2) * (|w| * (1 / |r n| ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbb n w) (Real.exp_pos _).le
        _ = |w| * Real.exp (-3 * π * t * w ^ 2) * (1 / |r n| ^ 2) := by ring
  have hbintsum : Summable (fun n ↦ ∫ w, ‖e w * b n w‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsq.mul_left (∫ w, |w| * Real.exp (-3 * π * t * w ^ 2)))
    rw [← integral_mul_const]
    refine integral_mono (hbint n).norm (hwe.mul_const _) fun w ↦ ?_
    rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-3 * π * t * w ^ 2) * ‖b n w‖ ≤ Real.exp (-3 * π * t * w ^ 2) * (|w| * (1 / |r n| ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbb n w) (Real.exp_pos _).le
      _ = |w| * Real.exp (-3 * π * t * w ^ 2) * (1 / |r n| ^ 2) := by ring
  have hfub := integral_tsum_of_summable_integral_norm hbint hbintsum
  have hTint : Integrable (fun w ↦ ∑' n, e w * b n w) := by
    refine Integrable.mono' (hwe.mul_const (∑' n, 1 / |r n| ^ 2)) ?_
      (Eventually.of_forall fun w ↦ ?_)
    · refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ℤ)))
        (f := fun s w ↦ ∑ n ∈ s, e w * b n w) (fun s ↦ ?_) (Eventually.of_forall fun w ↦ ?_)
      · exact Finset.aestronglyMeasurable_fun_sum s fun n _ ↦ (hbint n).aestronglyMeasurable
      · exact ((hbsum w).mul_left (e w)).hasSum
    · have hs : Summable (fun n ↦ ‖e w * b n w‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hsq.mul_left (|w| * Real.exp (-3 * π * t * w ^ 2)))
        rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-3 * π * t * w ^ 2) * ‖b n w‖ ≤
              Real.exp (-3 * π * t * w ^ 2) * (|w| * (1 / |r n| ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbb n w) (Real.exp_pos _).le
          _ = |w| * Real.exp (-3 * π * t * w ^ 2) * (1 / |r n| ^ 2) := by ring
      refine (norm_tsum_le_tsum_norm hs).trans ?_
      rw [← tsum_mul_left]
      refine hs.tsum_le_tsum (fun n ↦ ?_) (hsq.mul_left _)
      rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-3 * π * t * w ^ 2) * ‖b n w‖ ≤
            Real.exp (-3 * π * t * w ^ 2) * (|w| * (1 / |r n| ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbb n w) (Real.exp_pos _).le
        _ = |w| * Real.exp (-3 * π * t * w ^ 2) * (1 / |r n| ^ 2) := by ring
  have hLint : ∫ w, e w * L w = (∑' n, ∫ w, e w * b n w) - C₀ * ∫ w, e w := by
    have hae : (fun w ↦ e w * L w) =ᵐ[volume] fun w ↦ (∑' n, e w * b n w) - C₀ * e w := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with w hw
      rw [hLw w hw, tsum_mul_left]; ring
    rw [integral_congr_ae hae, integral_sub hTint (heint.const_mul _), integral_const_mul, ← hfub]
  clear_value b
  have hterm : ∀ n : ℤ, (ε n : ℂ) * ∫ w : ℝ, e w / ((w : ℂ) - I * r n) =
      (∫ w, e w * b n w) - (ε n : ℂ) * (1 / (I * r n)) * ∫ w, e w := by
    intro n
    have hai : Integrable (fun w : ℝ ↦ e w / ((w : ℂ) - I * r n)) := by
      refine Integrable.mono' (heint.norm.div_const ρ) ?_ (Eventually.of_forall fun w ↦ ?_)
      · have hecont : Continuous e := by simp only [he]; fun_prop
        exact (hecont.div (by fun_prop) (hne n)).aestronglyMeasurable
      · rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hρ0 ((hrabs n).trans (hnorm n w))
    have h := integral_sub (hbint n) (heint.const_mul ((ε n : ℂ) * (1 / (I * r n))))
    rw [integral_const_mul] at h
    rw [← integral_const_mul, ← h]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [hb]
    ring
  have hsumI : Summable (fun n ↦ ∫ w, e w * b n w) :=
    Summable.of_norm_bounded hbintsum fun n ↦ norm_integral_le_integral_norm _
  have hterm' : ∀ n : ℤ, (ε n : ℂ) * ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) /
      ((w : ℂ) - I * (((n : ℝ) : ℂ) + (ρ : ℂ))) =
      (∫ w, e w * b n w) - (ε n : ℂ) * (1 / (I * r n)) * ∫ w, e w := by
    intro n
    have := hterm n
    simp only [he, hr] at this ⊢
    push_cast at this ⊢
    exact this
  have hLi : Integrable (fun w ↦ e w * L w) := by
    have hae : (fun w ↦ e w * L w) =ᵐ[volume] fun w ↦ (∑' n, e w * b n w) - C₀ * e w := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with w hw
      rw [hLw w hw, tsum_mul_left]; ring
    exact (hTint.sub (heint.const_mul _)).congr hae.symm
  refine ⟨hLi, ?_⟩
  rw [hLint]
  refine ((tendsto_sum_Icc hsumI).sub ((hcM 1 one_ne_zero).mul_const (∫ w, e w))).congr fun M ↦ ?_
  simp only [hterm']
  rw [Finset.sum_sub_distrib, Finset.sum_mul]

/-- Steps 3–5 combined: `∫_ℝ e^{-3πtw²} hyp(w) dw = (√3/3) ∫_0^∞ Θ(σ)(σ+3t)^{-1/2} dσ`. -/
private lemma glue_ray {ε : ℤ → ℝ} (hε : ∀ n, |ε n| = 1) (hεs : ∀ n, ε (-n) = ε n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {t : ℝ} (ht : 0 < t) (hyp : ℝ → ℂ) (L : ℝ → ℂ)
    (hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (ε n : ℂ) / (w - I * ((n : ℝ) + ρ))) atTop (𝓝 (L w)))
    (hhyp : ∀ w : ℝ, w ≠ 0 → hyp w = -(I * Real.sqrt 3 / (6 * π)) * (L w + L (-w)))
    (hΘ : IntegrableOn (fun s ↦ (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
      Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s)) * (s + 3 * t) ^ (-(1 / 2 : ℝ))) (Ioi 0)) :
    ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * hyp w =
      ((Real.sqrt 3 / 3 : ℝ) : ℂ) * ((∫ s in Ioi (0 : ℝ), (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s)) * (s + 3 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  set e : ℝ → ℂ := fun w ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) with he
  obtain ⟨hLi, hlim⟩ := step4 hε hρ0 hρ1 ht L hL
  have h5 := step5 hε hεs hρ0 hρ1 (show 0 < 3 * t by positivity) hΘ
  set c : ℂ := I * Real.sqrt 3 / (6 * π) with hc
  -- evenness
  have heven : ∫ w : ℝ, e w * L (-w) = ∫ w : ℝ, e w * L w := by
    have := integral_neg_eq_self (fun w : ℝ ↦ e w * L w) volume
    simp only [he, neg_sq] at this ⊢
    exact this
  have hLi' : Integrable (fun w : ℝ ↦ e w * L (-w)) := by
    have := hLi.comp_neg
    refine this.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [he, neg_sq]
  have hint : ∫ w : ℝ, e w * hyp w = -(2 * c) * ∫ w : ℝ, e w * L w := by
    have hae : (fun w ↦ e w * hyp w) =ᵐ[volume] fun w ↦ -c * (e w * L w + e w * L (-w)) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with w hw
      rw [hhyp w hw]; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_add hLi hLi', heven]; ring
  -- each term via the Gaussian recall
  have hr0 : ∀ n : ℤ, (n : ℝ) + ρ ≠ 0 := fun n h ↦ by
    have := abs_shift_ge hρ0 hρ1 n; rw [h, abs_zero] at this; linarith
  have hterm : ∀ n : ℤ, (ε n : ℂ) * ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) /
      (w - I * ((n : ℝ) + ρ)) =
      π * I * (((ε n * ((n : ℝ) + ρ) * ∫ s in Ioi (0 : ℝ),
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s) * (s + 3 * t) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) := by
    intro n
    have hg := gauss_linear (hr0 n) ht
    have hreal : ∫ s in Ioi (0 : ℝ), ((Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s) : ℝ) : ℂ) /
        ((Real.sqrt (s + 3 * t) : ℝ) : ℂ) = ((∫ s in Ioi (0 : ℝ),
          Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s) * (s + 3 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : (0 : ℝ) < s := hs
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      push_cast; ring
    push_cast at hg hreal ⊢
    rw [hg, hreal]
    push_cast; ring
  have hlimC := hlim
  simp_rw [hterm, ← Finset.mul_sum] at hlimC
  have h5C : Tendsto (fun M : ℕ ↦ π * I * (((∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      ε n * ((n : ℝ) + ρ) * ∫ s in Ioi (0 : ℝ),
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s) * (s + 3 * t) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))
      atTop (𝓝 (π * I * ((∫ s in Ioi (0 : ℝ), (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * s)) * (s + 3 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp h5).const_mul _
  simp only [Complex.ofReal_sum] at h5C
  have hEL := tendsto_nhds_unique hlimC h5C
  rw [hint, hEL, ← mul_assoc]
  refine congrArg (· * _) ?_
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hc]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The left-hand side of the ray formula, generically: if `G_j(is) = κ Θ(3s)` then
`∫_0^∞ G_j(is)/√(s+t) ds = κ (√3/3) ∫_0^∞ Θ(σ)(σ+3t)^{-1/2} dσ`. -/
private lemma lhs_generic (j : Fin 3) {ε : ℤ → ℝ} {ρ : ℝ} {κ : ℂ} (hκ : ‖κ‖ = 1)
    (hG : ∀ s : ℝ, 0 < s → thirdOrderTheta (0 + (s : ℂ) * I) j =
      κ * (((∑' n : ℤ, ε n * ((n : ℝ) + ρ) * Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * (3 * s))) : ℝ) : ℂ))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun σ ↦ (∑' n : ℤ, ε n * ((n : ℝ) + ρ) * Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * σ)) *
      (σ + 3 * t) ^ (-(1 / 2 : ℝ))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      κ * ((Real.sqrt 3 / 3 : ℝ) : ℂ) * ((∫ σ in Ioi (0 : ℝ), (∑' n : ℤ, ε n * ((n : ℝ) + ρ) *
        Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * σ)) * (σ + 3 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  set Θ : ℝ → ℝ := fun σ ↦ ∑' n : ℤ, ε n * ((n : ℝ) + ρ) * Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * σ)
    with hΘ
  have hκκ : starRingEnd ℂ κ * κ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hκ]; simp
  have hΘeq : ∀ σ : ℝ, 0 < σ → Θ σ = (starRingEnd ℂ κ * thirdOrderTheta (0 + ((σ / 3 : ℝ) : ℂ) * I) j).re := by
    intro σ hσ
    rw [hG (σ / 3) (by positivity), ← mul_assoc, hκκ, one_mul, show 3 * (σ / 3) = σ by ring,
      Complex.ofReal_re]
  have hcont : ContinuousOn Θ (Ioi 0) := by
    have hc : ContinuousOn (fun σ : ℝ ↦ (starRingEnd ℂ κ *
        thirdOrderTheta (0 + ((σ / 3 : ℝ) : ℂ) * I) j).re) (Ioi 0) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
        ((thirdOrderTheta_continuousOn j).comp (by fun_prop) fun σ hσ ↦ by
          have : (0 : ℝ) < σ := hσ
          simp only [mem_ofPred_eq]; simp; positivity))
    exact hc.congr fun σ hσ ↦ hΘeq σ hσ
  have hnorm : ∀ σ : ℝ, 0 < σ → |Θ σ| = ‖thirdOrderTheta (0 + ((1 / 3 * σ : ℝ) : ℂ) * I) j‖ := by
    intro σ hσ
    rw [hG (1 / 3 * σ) (by positivity), norm_mul, hκ, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show 3 * (1 / 3 * σ) = σ by ring]
  have hGint : IntegrableOn (fun σ : ℝ ↦ ‖thirdOrderTheta (0 + ((1 / 3 * σ : ℝ) : ℂ) * I) j‖) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff
      (fun s : ℝ ↦ ‖thirdOrderTheta (0 + (s : ℂ) * I) j‖) 0 (show (0 : ℝ) < 1 / 3 by norm_num)).2
      (by simpa using theta_axis_integrable j)
    exact this
  have hpow : ∀ σ : ℝ, 0 < σ → (σ + 3 * t) ^ (-(1 / 2 : ℝ)) ≤ (3 * t) ^ (-(1 / 2 : ℝ)) :=
    fun σ hσ ↦ Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hint : IntegrableOn (fun σ ↦ Θ σ * (σ + 3 * t) ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
    refine Integrable.mono' (hGint.mul_const ((3 * t) ^ (-(1 / 2 : ℝ))))
      ((hcont.mul (fun σ hσ ↦ ((continuous_id.add continuous_const).continuousAt.rpow_const
        (Or.inl (by have : (0 : ℝ) < σ := hσ; exact (show (0 : ℝ) < σ + 3 * t by positivity).ne'))).continuousWithinAt)).aestronglyMeasurable
          measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    have hσ0 : (0 : ℝ) < σ := hσ
    rw [Real.norm_eq_abs, abs_mul, hnorm σ hσ0, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_mul_of_nonneg_left (hpow σ hσ0) (norm_nonneg _)
  refine ⟨hint, ?_⟩
  -- the scaling `σ = 3s`
  have hscale : ∫ σ in Ioi (0 : ℝ), Θ σ * (σ + 3 * t) ^ (-(1 / 2 : ℝ)) =
      3 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * ∫ s in Ioi (0 : ℝ), Θ (3 * s) * (s + t) ^ (-(1 / 2 : ℝ)) := by
    have := integral_comp_mul_left_Ioi' (fun σ ↦ Θ σ * (σ + 3 * t) ^ (-(1 / 2 : ℝ))) 0
      (show (0 : ℝ) < 3 by norm_num)
    rw [mul_zero, smul_eq_mul] at this
    rw [← this, mul_assoc]
    refine congrArg (3 * ·) ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : (0 : ℝ) < s := hs
    rw [show 3 * s + 3 * t = 3 * (s + t) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have hlhs : ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
      sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      κ * ((∫ s in Ioi (0 : ℝ), Θ (3 * s) * (s + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : (0 : ℝ) < s := hs
    rw [hG s hs0, show -I * (0 + (s : ℂ) * I + (t : ℂ) * I) = ((s + t : ℝ) : ℂ) by
      push_cast; ring_nf; rw [Complex.I_sq]; ring, sqrtBranch_ofReal_pos' (by positivity),
      Complex.ofReal_mul, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Complex.ofReal_inv,
      div_eq_mul_inv, mul_assoc]
  rw [hlhs, hscale]
  have h3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 3 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs30 : 0 < Real.sqrt 3 := by positivity
  rw [h3]
  push_cast
  have : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs30.ne'
  field_simp

/-- The right-hand side of the ray formula, generically. -/
private lemma rhs_generic (j : Fin 3) {t : ℝ} (ht : 0 < t) (hyp : ℝ → ℂ)
    (hj : ∀ x : ℝ, 0 < x → jIntegrand (((t⁻¹ : ℝ) : ℂ) * I) j x =
      ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) * hyp (t⁻¹ * x))
    (heven : ∀ w : ℝ, hyp (-w) = hyp w)
    (hint : Integrable (fun w : ℝ ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * hyp w)) :
    2 / t * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j =
      ∫ w : ℝ, ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * hyp w := by
  set g : ℝ → ℂ := fun w ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * hyp w with hg
  have hJ : jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j = t * ∫ w in Ioi (0 : ℝ), g w := by
    have h1 : jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j = ∫ x in Ioi (0 : ℝ), g (t⁻¹ * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hj x hx
    rw [h1, integral_comp_mul_left_Ioi g 0 (inv_pos.2 ht), mul_zero, inv_inv, Complex.real_smul]
  have hsplit : ∫ w : ℝ, g w = 2 * ∫ w in Ioi (0 : ℝ), g w := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
    have hneg : ∫ w in Iic (0 : ℝ), g w = ∫ w in Ioi (0 : ℝ), g w := by
      rw [← neg_zero, ← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      simp only [hg, neg_sq, heven]
    rw [hneg]; ring
  rw [hJ, hsplit]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- The ray formula for one component, from its theta, partial-fraction and trigonometric data. -/
private lemma ray_component (j : Fin 3) {ε : ℤ → ℝ} (hε : ∀ n, |ε n| = 1)
    (hεs : ∀ n, ε (-n) = ε n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hG : ∀ s : ℝ, 0 < s → thirdOrderTheta (0 + (s : ℂ) * I) j =
      rayC j * (((∑' n : ℤ, ε n * ((n : ℝ) + ρ) * Real.exp (-π * ((n : ℝ) + ρ) ^ 2 * (3 * s))) : ℝ) : ℂ))
    (hκ : ‖rayC j‖ = 1) (hyp : ℝ → ℂ) (L : ℝ → ℂ)
    (hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (ε n : ℂ) / (w - I * ((n : ℝ) + ρ))) atTop (𝓝 (L w)))
    (hhyp : ∀ w : ℝ, w ≠ 0 → hyp w = -(I * Real.sqrt 3 / (6 * π)) * (L w + L (-w)))
    (heven : ∀ w : ℝ, hyp (-w) = hyp w)
    (hj : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → jIntegrand (((t⁻¹ : ℝ) : ℂ) * I) j x =
      ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) * hyp (t⁻¹ * x))
    {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC j * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j := by
  obtain ⟨hΘ, hlhs⟩ := lhs_generic j hκ hG ht
  have hglue := glue_ray hε hεs hρ0 hρ1 ht hyp L hL hhyp hΘ
  obtain ⟨hLi, -⟩ := step4 hε hρ0 hρ1 ht L hL
  have hint : Integrable (fun w : ℝ ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * hyp w) := by
    have hLi' : Integrable (fun w : ℝ ↦ ((Real.exp (-3 * π * t * w ^ 2) : ℝ) : ℂ) * L (-w)) := by
      refine hLi.comp_neg.congr (Eventually.of_forall fun w ↦ ?_)
      simp only [neg_sq]
    refine ((hLi.add hLi').const_mul (-(I * Real.sqrt 3 / (6 * π)))).congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with w hw
    rw [hhyp w hw, Pi.add_apply]; ring
  have hrhs := rhs_generic j ht hyp (hj t ht) heven hint
  rw [hlhs, show 2 / (t : ℂ) * rayC j * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j =
    rayC j * (2 / t * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j) by ring, hrhs, hglue]
  ring

private lemma neg_one_zpow_real_abs (n : ℤ) : |(-1 : ℝ) ^ n| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, _root_.one_zpow]

private lemma neg_one_zpow_real_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]

/-- `cexp(3πi r² (is)) = e^{-π r² (3s)}`. -/
private lemma cexp_axis (r s : ℝ) :
    cexp (3 * π * I * (r : ℂ) ^ 2 * (0 + (s : ℂ) * I)) =
      ((Real.exp (-π * r ^ 2 * (3 * s)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma sinh_real_ne {a w : ℝ} (ha : a ≠ 0) (hw : w ≠ 0) :
    Complex.sinh (a * π * (w : ℂ)) ≠ 0 := by
  rw [show (a : ℂ) * π * (w : ℂ) = ((a * π * w : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sinh]
  exact_mod_cast (Real.sinh_eq_zero.not.2 (by have := Real.pi_pos; positivity))

/-- The ray formula for `G₀` (`sinh 2πy / sinh 3πy`, `ε = (-1)ⁿ`, `ρ = 1/3`). -/
private lemma ray0 {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) 0 /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC 0 * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) 0 := by
  set hyp : ℝ → ℂ := fun w ↦ Complex.sinh (2 * π * (w : ℂ)) / Complex.sinh (3 * π * (w : ℂ))
    with hhypdef
  set L : ℝ → ℂ := fun w ↦ limUnder atTop (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    (((-1 : ℝ) ^ n : ℝ) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) with hLdef
  have hconv : ∀ w : ℝ, (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((-1 : ℝ) ^ n : ℝ) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) =
      fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ n / ((w : ℂ) - I * ((n : ℂ) + 1 / 3)) := by
    intro w; funext M; refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
  have hexp : ∀ w : ℝ, w ≠ 0 → ∃ L₁ L₂ : ℂ,
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        (-1 : ℂ) ^ n / ((w : ℂ) - I * ((n : ℂ) + 1 / 3))) atTop (𝓝 L₁) ∧
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        (-1 : ℂ) ^ n / (-(w : ℂ) - I * ((n : ℂ) + 1 / 3))) atTop (𝓝 L₂) ∧
      hyp w = -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
    intro w hw
    have hy : Complex.sinh (3 * π * (w : ℂ)) ≠ 0 := by
      have := sinh_real_ne (a := 3) (by norm_num) hw
      simpa using this
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := LerchSums.hyperbolic_three_expansions hy
    exact ⟨L₁, L₂, h1, h2, heq⟩
  have hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((-1 : ℝ) ^ n : ℝ) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) atTop (𝓝 (L w)) := by
    intro w hw
    obtain ⟨L₁, -, h1, -, -⟩ := hexp w hw
    rw [hconv] at ⊢
    have := h1.limUnder_eq
    simp only [hLdef, hconv w, this]
    exact h1
  have hhyp : ∀ w : ℝ, w ≠ 0 → hyp w = -(I * Real.sqrt 3 / (6 * π)) * (L w + L (-w)) := by
    intro w hw
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := hexp w hw
    have e1 : L w = L₁ := by simp only [hLdef, hconv w]; exact h1.limUnder_eq
    have e2 : L (-w) = L₂ := by
      simp only [hLdef, hconv (-w)]
      push_cast
      exact h2.limUnder_eq
    rw [heq, e1, e2]; ring
  have hG : ∀ s : ℝ, 0 < s → thirdOrderTheta (0 + (s : ℂ) * I) 0 =
      rayC 0 * (((∑' n : ℤ, (-1 : ℝ) ^ n * ((n : ℝ) + 1 / 3) *
        Real.exp (-π * ((n : ℝ) + 1 / 3) ^ 2 * (3 * s))) : ℝ) : ℂ) := by
    intro s hs
    simp only [thirdOrderTheta, rayC, Matrix.cons_val_zero, one_mul]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show ((n : ℂ) + 1 / 3) = (((n : ℝ) + 1 / 3 : ℝ) : ℂ) by push_cast; ring, cexp_axis]
    push_cast; ring
  have heven : ∀ w : ℝ, hyp (-w) = hyp w := by
    intro w; simp only [hhypdef]; push_cast
    rw [show 2 * (π : ℂ) * -(w : ℂ) = -(2 * π * w) by ring,
      show 3 * (π : ℂ) * -(w : ℂ) = -(3 * π * w) by ring, Complex.sinh_neg, Complex.sinh_neg,
      neg_div_neg_eq]
  have hj : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → jIntegrand (((t⁻¹ : ℝ) : ℂ) * I) 0 x =
      ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) * hyp (t⁻¹ * x) := by
    intro t ht x hx
    simp only [jIntegrand, Matrix.cons_val_zero, hhypdef]
    have e1 : cexp (3 * π * I * (((t⁻¹ : ℝ) : ℂ) * I) * (x : ℂ) ^ 2) =
        ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      field_simp; ring_nf; rw [Complex.I_sq]; ring
    have e2 : ∀ a : ℝ, Complex.sin (a * π * (((t⁻¹ : ℝ) : ℂ) * I) * x) =
        Complex.sinh (a * π * (((t⁻¹ * x : ℝ)) : ℂ)) * I := by
      intro a
      rw [← Complex.sin_mul_I]; congr 1; push_cast; ring
    rw [e1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      e2, e2, mul_div_mul_right _ _ Complex.I_ne_zero]
  exact ray_component 0 neg_one_zpow_real_abs neg_one_zpow_real_neg (by norm_num) (by norm_num)
    hG (by simp [rayC]) hyp L hL hhyp heven hj ht

/-- The ray formula for `G₂` (`sinh πy / sinh 3πy`, `ε = 1`, `ρ = 1/3`). -/
private lemma ray2 {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) 2 /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC 2 * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) 2 := by
  set hyp : ℝ → ℂ := fun w ↦ Complex.sinh (π * (w : ℂ)) / Complex.sinh (3 * π * (w : ℂ))
    with hhypdef
  set L : ℝ → ℂ := fun w ↦ limUnder atTop (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) with hLdef
  have hconv : ∀ w : ℝ, (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) =
      fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, 1 / ((w : ℂ) - I * ((n : ℂ) + 1 / 3)) := by
    intro w; funext M; refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
  have hexp : ∀ w : ℝ, w ≠ 0 → ∃ L₁ L₂ : ℂ,
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        1 / ((w : ℂ) - I * ((n : ℂ) + 1 / 3))) atTop (𝓝 L₁) ∧
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        1 / (-(w : ℂ) - I * ((n : ℂ) + 1 / 3))) atTop (𝓝 L₂) ∧
      hyp w = -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
    intro w hw
    have hy : Complex.sinh (3 * π * (w : ℂ)) ≠ 0 := by
      have := sinh_real_ne (a := 3) (by norm_num) hw
      simpa using this
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := LerchSums.hyperbolic_three_expansions_sinh hy
    exact ⟨L₁, L₂, h1, h2, heq⟩
  have hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)))) atTop (𝓝 (L w)) := by
    intro w hw
    obtain ⟨L₁, -, h1, -, -⟩ := hexp w hw
    rw [hconv] at ⊢
    have := h1.limUnder_eq
    simp only [hLdef, hconv w, this]
    exact h1
  have hhyp : ∀ w : ℝ, w ≠ 0 → hyp w = -(I * Real.sqrt 3 / (6 * π)) * (L w + L (-w)) := by
    intro w hw
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := hexp w hw
    have e1 : L w = L₁ := by simp only [hLdef, hconv w]; exact h1.limUnder_eq
    have e2 : L (-w) = L₂ := by
      simp only [hLdef, hconv (-w)]
      push_cast
      exact h2.limUnder_eq
    rw [heq, e1, e2]; ring
  have hG : ∀ s : ℝ, 0 < s → thirdOrderTheta (0 + (s : ℂ) * I) 2 =
      rayC 2 * (((∑' n : ℤ, (1 : ℝ) * ((n : ℝ) + 1 / 3) *
        Real.exp (-π * ((n : ℝ) + 1 / 3) ^ 2 * (3 * s))) : ℝ) : ℂ) := by
    intro s hs
    simp only [thirdOrderTheta, rayC, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show ((n : ℂ) + 1 / 3) = (((n : ℝ) + 1 / 3 : ℝ) : ℂ) by push_cast; ring, cexp_axis]
    push_cast; ring
  have heven : ∀ w : ℝ, hyp (-w) = hyp w := by
    intro w; simp only [hhypdef]; push_cast
    rw [show (π : ℂ) * -(w : ℂ) = -(π * w) by ring,
      show 3 * (π : ℂ) * -(w : ℂ) = -(3 * π * w) by ring, Complex.sinh_neg, Complex.sinh_neg,
      neg_div_neg_eq]
  have hj : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → jIntegrand (((t⁻¹ : ℝ) : ℂ) * I) 2 x =
      ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) * hyp (t⁻¹ * x) := by
    intro t ht x hx
    simp only [jIntegrand, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hhypdef]
    have e1 : cexp (3 * π * I * (((t⁻¹ : ℝ) : ℂ) * I) * (x : ℂ) ^ 2) =
        ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      field_simp; ring_nf; rw [Complex.I_sq]; ring
    have e2 : ∀ a : ℝ, Complex.sin (a * π * (((t⁻¹ : ℝ) : ℂ) * I) * x) =
        Complex.sinh (a * π * (((t⁻¹ * x : ℝ)) : ℂ)) * I := by
      intro a
      rw [← Complex.sin_mul_I]; congr 1; push_cast; ring
    rw [e1, show (π : ℂ) * (((t⁻¹ : ℝ) : ℂ) * I) * x = ((1 : ℝ) : ℂ) * π * (((t⁻¹ : ℝ) : ℂ) * I) * x by
      push_cast; ring, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      e2, e2, mul_div_mul_right _ _ Complex.I_ne_zero]
    simp only [Complex.ofReal_one, one_mul]
  exact ray_component 2 (ε := fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ rfl) (by norm_num) (by norm_num)
    hG (by simp [rayC]) hyp L hL hhyp heven hj ht

/-- The ray formula for `G₁` (`cosh πy / cosh 3πy`, `ε = 1`, `ρ = 1/6`). -/
private lemma ray1 {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) 1 /
        sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC 1 * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) 1 := by
  set hyp : ℝ → ℂ := fun w ↦ Complex.cosh (π * (w : ℂ)) / Complex.cosh (3 * π * (w : ℂ))
    with hhypdef
  set L : ℝ → ℂ := fun w ↦ limUnder atTop (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ)))) with hLdef
  have hconv : ∀ w : ℝ, (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ)))) =
      fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, 1 / ((w : ℂ) - I * ((n : ℂ) + 1 / 6)) := by
    intro w; funext M; refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
  have hexp : ∀ w : ℝ, w ≠ 0 → ∃ L₁ L₂ : ℂ,
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        1 / ((w : ℂ) - I * ((n : ℂ) + 1 / 6))) atTop (𝓝 L₁) ∧
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        1 / (-(w : ℂ) - I * ((n : ℂ) + 1 / 6))) atTop (𝓝 L₂) ∧
      hyp w = -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
    intro w hw
    have hy : Complex.cosh (3 * π * (w : ℂ)) ≠ 0 := by
      rw [show (3 : ℂ) * π * (w : ℂ) = ((3 * π * w : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cosh]
      exact_mod_cast (Real.cosh_pos _).ne'
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := LerchSums.hyperbolic_three_expansions_cosh hy
    exact ⟨L₁, L₂, h1, h2, heq⟩
  have hL : ∀ w : ℝ, w ≠ 0 → Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (((1 : ℝ)) : ℂ) / ((w : ℂ) - I * (((n : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ)))) atTop (𝓝 (L w)) := by
    intro w hw
    obtain ⟨L₁, -, h1, -, -⟩ := hexp w hw
    rw [hconv] at ⊢
    have := h1.limUnder_eq
    simp only [hLdef, hconv w, this]
    exact h1
  have hhyp : ∀ w : ℝ, w ≠ 0 → hyp w = -(I * Real.sqrt 3 / (6 * π)) * (L w + L (-w)) := by
    intro w hw
    obtain ⟨L₁, L₂, h1, h2, heq⟩ := hexp w hw
    have e1 : L w = L₁ := by simp only [hLdef, hconv w]; exact h1.limUnder_eq
    have e2 : L (-w) = L₂ := by
      simp only [hLdef, hconv (-w)]
      push_cast
      exact h2.limUnder_eq
    rw [heq, e1, e2]; ring
  have hG : ∀ s : ℝ, 0 < s → thirdOrderTheta (0 + (s : ℂ) * I) 1 =
      rayC 1 * (((∑' n : ℤ, (1 : ℝ) * ((n : ℝ) + 1 / 6) *
        Real.exp (-π * ((n : ℝ) + 1 / 6) ^ 2 * (3 * s))) : ℝ) : ℂ) := by
    intro s hs
    simp only [thirdOrderTheta, rayC, Matrix.cons_val_one, Matrix.cons_val_zero, neg_mul, one_mul]
    rw [Complex.ofReal_tsum, neg_inj]
    refine tsum_congr fun n ↦ ?_
    rw [show ((n : ℂ) + 1 / 6) = (((n : ℝ) + 1 / 6 : ℝ) : ℂ) by push_cast; ring, cexp_axis]
    push_cast; ring
  have heven : ∀ w : ℝ, hyp (-w) = hyp w := by
    intro w; simp only [hhypdef]; push_cast
    rw [show (π : ℂ) * -(w : ℂ) = -(π * w) by ring,
      show 3 * (π : ℂ) * -(w : ℂ) = -(3 * π * w) by ring, Complex.cosh_neg, Complex.cosh_neg]
  have hj : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → jIntegrand (((t⁻¹ : ℝ) : ℂ) * I) 1 x =
      ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) * hyp (t⁻¹ * x) := by
    intro t ht x hx
    simp only [jIntegrand, Matrix.cons_val_one, Matrix.cons_val_zero, hhypdef]
    have e1 : cexp (3 * π * I * (((t⁻¹ : ℝ) : ℂ) * I) * (x : ℂ) ^ 2) =
        ((Real.exp (-3 * π * t * (t⁻¹ * x) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      field_simp; ring_nf; rw [Complex.I_sq]; ring
    have e2 : ∀ a : ℝ, Complex.cos (a * π * (((t⁻¹ : ℝ) : ℂ) * I) * x) =
        Complex.cosh (a * π * (((t⁻¹ * x : ℝ)) : ℂ)) := by
      intro a
      rw [← Complex.cos_mul_I]; congr 1; push_cast; ring
    rw [e1, show (π : ℂ) * (((t⁻¹ : ℝ) : ℂ) * I) * x = ((1 : ℝ) : ℂ) * π * (((t⁻¹ : ℝ) : ℂ) * I) * x by
      push_cast; ring, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      e2, e2]
    simp only [Complex.ofReal_one, one_mul]
  exact ray_component 1 (ε := fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ rfl) (by norm_num) (by norm_num)
    hG (by simp [rayC]) hyp L hL hhyp heven hj ht

end Rperiod

/-- **Lemma 3.6.4** (`p2:lem:Rperiod`, Zwegers Lemma 3.3). For `τ ∈ ℍ`,
`𝐑(τ) = -2i√3 ∫_0^{i∞} 𝐠(z) / √(-i(z + τ)) dz`, componentwise along the imaginary axis, the
integrals converging absolutely. -/
theorem defect_eq_periodIntegral {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    IntegrableOn (fun t : ℝ ↦
      thirdOrderTheta (0 + (t : ℂ) * I) j / sqrtBranch (-I * (0 + (t : ℂ) * I + τ))) (Ioi 0) ∧
    defectVector τ j =
      -2 * I * (Real.sqrt 3 : ℂ) *
        verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) 0 := by
  have hray : ∀ t : ℝ, 0 < t → ∀ j : Fin 3, ∫ s in Ioi (0 : ℝ), thirdOrderTheta (0 + (s : ℂ) * I) j /
      sqrtBranch (-I * (0 + (s : ℂ) * I + (t : ℂ) * I)) =
      2 / t * rayC j * jIntegrals (((t⁻¹ : ℝ) : ℂ) * I) j := by
    intro t ht j
    fin_cases j
    · exact ray0 ht
    · exact ray1 ht
    · exact ray2 ht
  refine ⟨?_, defect_eq_of_ray hray hτ j⟩
  -- absolute integrability on the imaginary axis
  have hsv : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
  have hre : ∀ t : ℝ, (-I * (0 + (t : ℂ) * I + τ)).re = t + τ.im := by intro t; simp
  have hlow : ∀ t : ℝ, 0 ≤ t → Real.sqrt τ.im ≤ ‖sqrtBranch (-I * (0 + (t : ℂ) * I + τ))‖ := by
    intro t ht
    have h := congrArg norm (LerchSums.sqrtBranch_sq (-I * (0 + (t : ℂ) * I + τ)))
    rw [norm_pow] at h
    rw [← Real.sqrt_sq (norm_nonneg (sqrtBranch _)), h]
    apply Real.sqrt_le_sqrt
    calc τ.im ≤ t + τ.im := by linarith
      _ = (-I * (0 + (t : ℂ) * I + τ)).re := (hre t).symm
      _ ≤ ‖-I * (0 + (t : ℂ) * I + τ)‖ := re_le_norm _
  have hslit : ∀ t : ℝ, 0 ≤ t → -I * (0 + (t : ℂ) * I + τ) ∈ slitPlane := by
    intro t ht; rw [mem_slitPlane_iff]; left; rw [hre]; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ thirdOrderTheta (0 + (t : ℂ) * I) j /
      sqrtBranch (-I * (0 + (t : ℂ) * I + τ))) (Ioi 0) := by
    refine ContinuousOn.div ((thirdOrderTheta_continuousOn j).comp (by fun_prop) fun t ht ↦ ?_)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · simp only [mem_ofPred_eq]; simpa using ht
    · have ht' : (0 : ℝ) < t := ht
      simp_rw [sqrtBranch_eq_cpow'']
      exact ((continuousAt_cpow_const (b := (1 / 2 : ℂ)) (hslit t ht'.le)).comp
        (f := fun t : ℝ ↦ -I * (0 + (t : ℂ) * I + τ))
        (by fun_prop : Continuous fun t : ℝ ↦ -I * (0 + (t : ℂ) * I + τ)).continuousAt).continuousWithinAt
    · have ht' : (0 : ℝ) < t := ht
      intro h
      have := hlow t ht'.le
      rw [h, norm_zero] at this
      linarith
  refine Integrable.mono' ((theta_axis_integrable j).div_const (Real.sqrt τ.im))
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht ↦ ?_))
  have ht' : (0 : ℝ) < t := ht
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hsv (hlow t ht'.le)

end MockTheta.ThirdOrder
