import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.Kernel.Wirtinger
import MockTheta.LerchSums.CorrectionR
import MockTheta.LerchSums.Period

/-!
# The series `R_{a,b}`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.8 Bridge to Chapter 4: the series `R_{a,b}`.

The series `R_{a,b}(τ) = ∑_{ν ∈ a + ℤ} sgn(ν) β(2ν²y) e^{-πiν²τ - 2πiνb}` (Zwegers 4.1), the weight-`1/2`
Casimir-type operator and its factorisation through Wirtinger derivatives, and Zwegers'
Proposition 4.2: for `a ∈ (0, 1)`, `R_{a,b}` is a specialisation of `R`, equals a period integral of
`g_{a,b}`, is bounded and has a limit as `τ` tends vertically to any rational `ξ` (its value is not
determined), has the stated `∂_τ̄`-derivative, and is an eigenfunction of the Casimir operator with
eigenvalue `3/16`.

## Main declarations
* `MockTheta.LerchSums.Rab` — Definition `p1:def:Rab` (with `Rab_summable`, `Rab_tendstoLocallyUniformlyOn`).
* `MockTheta.LerchSums.casimirHalf` — Definition `p1:def:casimir`.
* `MockTheta.LerchSums.casimirHalf_factored` — Lemma `p1:lem:casimir-factor`.
* `MockTheta.LerchSums.Rab_eq_correctionR` — Proposition `p1:prop:Rab`(1).
* `MockTheta.LerchSums.Rab_eq_periodIntegral` — Proposition `p1:prop:Rab`(2).
* `MockTheta.LerchSums.Rab_bounded_at_cusp`, `MockTheta.LerchSums.Rab_tendsto_at_cusp` — Proposition
  `p1:prop:Rab`(3).
* `MockTheta.LerchSums.wirtingerUBar_Rab` — Proposition `p1:prop:Rab`(4).
* `MockTheta.LerchSums.Rab_casimir_eigen` — Proposition `p1:prop:Rab`(5).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.8.1`, `2.8.2`, `2.8.3`,
`2.8.4`.

`∂_τ`, `∂_τ̄` are the Wirtinger derivatives `wirtingerU`, `wirtingerUBar` of
`MockTheta.Kernel.Wirtinger`. The sum over `ν ∈ a + ℤ` is indexed by `n : ℤ`, `ν = n + a`;
`Real.sign 0 = 0`, so the term `ν = 0` is `0` as the TeX requires.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate ContDiff

/-! ## Row 2.8.1 (`p1:def:Rab`) -/

/-- The term of `R_{a,b}` at `ν = n + a`: `sgn(ν) β(2ν²y) e^{-πiν²τ - 2πiνb}`. -/
noncomputable def RabTerm (a b : ℝ) (n : ℤ) (τ : ℂ) : ℂ :=
  ((Real.sign (n + a) * betaFn (2 * (n + a) ^ 2 * τ.im) : ℝ) : ℂ) *
    cexp (-π * I * ((n + a : ℝ) : ℂ) ^ 2 * τ - 2 * π * I * ((n + a : ℝ) : ℂ) * b)

/-- **Definition 2.8.1** (`p1:def:Rab`, Zwegers 4.1). For `a, b ∈ ℝ`, `τ ∈ ℍ`, `y = Im τ`,
`R_{a,b}(τ) = Σ_{ν ∈ a + ℤ} sgn(ν) β(2ν²y) e^{-πiν²τ - 2πiνb}`. -/
noncomputable def Rab (a b : ℝ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, RabTerm a b n τ

/-! ### Auxiliary lemmas for row 2.8.1 -/

/-- `Σ_n e^{-πT(n + c)²} < ∞` for `T > 0`. -/
private lemma summable_gauss_shift' (c : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + c) ^ 2 * T) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (h0.mul_left (Real.exp (π * T * c ^ 2)))
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hsq : (n : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 2 * c)]
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le hT.le)
  nlinarith

private lemma norm_RabTerm_le (a b : ℝ) (n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) {T : ℝ} (hT : T ≤ τ.im) :
    ‖RabTerm a b n τ‖ ≤ Real.exp (-π * ((n : ℝ) + a) ^ 2 * T) := by
  rw [RabTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, abs_mul]
  have hx : 0 ≤ 2 * ((n : ℝ) + a) ^ 2 * τ.im := by positivity
  have h1 : |Real.sign ((n : ℝ) + a)| ≤ 1 := by
    rcases Real.sign_apply_eq ((n : ℝ) + a) with h | h | h <;> simp [h]
  have h2 := betaFn_le_exp hx
  have h3 := betaFn_nonneg hx
  have hre : (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2 * τ - 2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re
      = π * ((n : ℝ) + a) ^ 2 * τ.im := by
    simp [pow_two]
  rw [hre, abs_of_nonneg h3]
  calc |Real.sign ((n : ℝ) + a)| * betaFn (2 * ((n : ℝ) + a) ^ 2 * τ.im) *
        Real.exp (π * ((n : ℝ) + a) ^ 2 * τ.im)
      ≤ 1 * Real.exp (-π * (2 * ((n : ℝ) + a) ^ 2 * τ.im)) *
        Real.exp (π * ((n : ℝ) + a) ^ 2 * τ.im) := by gcongr
    _ = Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by rw [one_mul, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hT (mul_nonneg Real.pi_pos.le (sq_nonneg ((n : ℝ) + a)))
        nlinarith

/-- Definition 2.8.1: the series converges absolutely on `ℍ`. -/
theorem Rab_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦ ‖RabTerm a b n τ‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_RabTerm_le a b n hτ le_rfl)
    (summable_gauss_shift' a hτ)

/-- Definition 2.8.1: the series converges locally uniformly on `ℍ`. -/
theorem Rab_tendstoLocallyUniformlyOn (a b : ℝ) :
    TendstoLocallyUniformlyOn (fun (s : Finset ℤ) (τ : ℂ) ↦ ∑ n ∈ s, RabTerm a b n τ)
      (Rab a b) atTop {τ : ℂ | 0 < τ.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun τ₀ hτ₀ ↦ ?_
  have hτ₀' : (0 : ℝ) < τ₀.im := hτ₀
  refine ⟨{τ : ℂ | τ₀.im / 2 < τ.im}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp; linarith)), ?_⟩
  exact tendstoUniformlyOn_tsum (f := fun n τ ↦ RabTerm a b n τ)
    (summable_gauss_shift' a (half_pos hτ₀'))
    fun n τ hτ ↦ norm_RabTerm_le a b n (by have : τ₀.im / 2 < τ.im := hτ; linarith) (le_of_lt hτ)

/-! ## Row 2.8.2 (`p1:def:casimir`) -/

/-- **Definition 2.8.2** (`p1:def:casimir`). The weight-`1/2` Casimir operator
`Ω_{1/2} = -4y² ∂²/∂τ∂τ̄ + iy ∂/∂τ̄ + 3/16`, on functions of `τ = x + iy ∈ ℍ`. -/
noncomputable def casimirHalf (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -4 * (τ.im : ℂ) ^ 2 * wirtingerU (wirtingerUBar f) τ + I * τ.im * wirtingerUBar f τ +
    3 / 16 * f τ

/-! ## Row 2.8.3 (`p1:lem:casimir-factor`) -/

/-! ### Auxiliary lemmas for row 2.8.3 -/

/-- Product rule for `∂/∂u`. -/
private lemma wirtingerU_mul {s h : ℂ → ℂ} {u : ℂ} (hs : DifferentiableAt ℝ s u)
    (hh : DifferentiableAt ℝ h u) :
    wirtingerU (fun σ ↦ s σ * h σ) u = s u * wirtingerU h u + h u * wirtingerU s u := by
  have hp : HasFDerivAt (fun σ ↦ s σ * h σ) _ u := hs.hasFDerivAt.mul hh.hasFDerivAt
  simp only [wirtingerU, hp.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- `∂/∂τ √(Im τ) = -i/(4√y)`. -/
private lemma wirtingerU_sqrt_im {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ))
      (ofRealCLM.comp ((1 / (2 * Real.sqrt τ.im)) • Complex.imCLM)) τ ∧
    wirtingerU (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ)) τ = -I / (4 * Real.sqrt τ.im) := by
  have h1 : HasFDerivAt (fun σ : ℂ ↦ Real.sqrt σ.im) ((1 / (2 * Real.sqrt τ.im)) • Complex.imCLM) τ := by
    have := (Real.hasDerivAt_sqrt hτ.ne').hasFDerivAt.comp τ Complex.imCLM.hasFDerivAt
    refine this.congr_fderiv ?_
    ext v; simp; ring
  have h2 := ofRealCLM.hasFDerivAt.comp τ h1
  refine ⟨h2, ?_⟩
  rw [wirtingerU, show (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ)) = ofRealCLM ∘ fun σ ↦ Real.sqrt σ.im from rfl,
    h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.imCLM_apply,
    one_im, I_im, smul_eq_mul, mul_zero, mul_one, ofRealCLM_apply]
  have hq : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  push_cast
  field_simp
  ring


/-- **Lemma 2.8.3** (`p1:lem:casimir-factor`). On `C^∞(ℍ)`,
`Ω_{1/2} = 3/16 - 4y^{3/2} ∂_τ ∘ √y ∘ ∂_τ̄`, `√y` meaning multiplication by `√(Im τ)`. -/
theorem casimirHalf_factored {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {τ : ℂ | 0 < τ.im})
    {τ : ℂ} (hτ : 0 < τ.im) :
    casimirHalf f τ =
      3 / 16 * f τ - 4 * ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        wirtingerU (fun σ ↦ (Real.sqrt σ.im : ℂ) * wirtingerUBar f σ) τ := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hτU : {τ : ℂ | 0 < τ.im} ∈ 𝓝 τ := hU.mem_nhds hτ
  -- `∂f/∂τ̄` is real-differentiable at `τ`
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) τ :=
    ((hf.fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn (by simp)).differentiableAt hτU
  have hh : DifferentiableAt ℝ (wirtingerUBar f) τ := by
    have h1 : DifferentiableAt ℝ (fun σ ↦ fderiv ℝ f σ 1) τ :=
      hfd.clm_apply (differentiableAt_const _)
    have h2 : DifferentiableAt ℝ (fun σ ↦ fderiv ℝ f σ I) τ :=
      hfd.clm_apply (differentiableAt_const _)
    have h3 : DifferentiableAt ℝ (fun σ ↦ (fderiv ℝ f σ 1 + I * fderiv ℝ f σ I) / 2) τ :=
      by simpa [div_eq_mul_inv] using (h1.add (h2.const_mul I)).mul_const (2⁻¹ : ℂ)
    exact h3
  obtain ⟨hs, hsU⟩ := wirtingerU_sqrt_im hτ
  rw [wirtingerU_mul hs.differentiableAt hh, hsU, casimirHalf]
  have hq : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
  have hpow : τ.im ^ (3 / 2 : ℝ) = τ.im * Real.sqrt τ.im := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt τ.im : ℂ) ^ 2 = τ.im := by
    rw [← ofReal_pow, Real.sq_sqrt hτ.le]
  rw [hpow]
  push_cast
  have hq' : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  linear_combination (64 * (τ.im : ℂ) * wirtingerU (wirtingerUBar f) τ) * hsq

/-! ### Helpers for row 2.8.4 -/
private lemma cexp_neg_pi_I_half (n : ℤ) : cexp (-(π * I * ((n : ℂ) + 1 / 2))) * (-1 : ℂ) ^ n = -I := by
  have h : cexp (π * I * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n * I := by
    rw [show π * I * ((n : ℂ) + 1 / 2) = n * (π * I) + π / 2 * I by ring, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  rw [Complex.exp_neg, h]
  have hne : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp
  linear_combination I_sq

private theorem Rab_eq_correctionR' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Rab a b τ =
      I * cexp (-π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b) *
        correctionR (((a : ℂ) - 1 / 2) * τ + b + 1 / 2) τ := by
  set A : ℝ := a - 1 / 2 with hAdef
  have hA : |A| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]
  set u : ℂ := ((a : ℂ) - 1 / 2) * τ + b + 1 / 2 with hudef
  have hcoord : coordA u τ = A := by
    simp only [coordA, hudef, add_im, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im,
      div_ofNat_re, div_ofNat_im, zero_mul, add_zero, sub_zero, zero_div, mul_zero, hAdef]
    rw [show (a - 1 / 2) * τ.im = A * τ.im from rfl, mul_div_assoc, div_self hτ.ne', mul_one]
  set X : ℂ := π * I * (A : ℂ) ^ 2 * τ + 2 * π * I * A * b with hXdef
  have hterm : ∀ n : ℤ, correctionRTerm n u τ = -I * cexp X * RabTerm a b n τ := by
    intro n
    set μ : ℝ := (n : ℝ) + a with hμdef
    have hμ0 : μ ≠ 0 := by
      intro h; simp only [hμdef] at h
      have h1 : (n : ℝ) = -a := by linarith
      have h2 : (-1 : ℝ) < n := by rw [h1]; linarith [ha.2]
      have h3 : (n : ℝ) < 0 := by rw [h1]; linarith [ha.1]
      have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
      have h5 : n < 0 := by exact_mod_cast h3
      omega
    have hνμ : (n : ℝ) + 1 / 2 + A = μ := by simp only [hμdef, hAdef]; ring
    have hsign : Real.sign ((n : ℝ) + 1 / 2) = Real.sign μ := by
      rcases lt_or_gt_of_ne hμ0 with hn | hn
      · have h0 : (n : ℝ) < 0 := by simp only [hμdef] at hn; linarith [ha.1]
        have h0' : n ≤ -1 := by
          have : n < 0 := by exact_mod_cast h0
          omega
        have h1 : (n : ℝ) + 1 / 2 < 0 := by
          have : (n : ℝ) ≤ -1 := by exact_mod_cast h0'
          linarith
        rw [Real.sign_of_neg hn, Real.sign_of_neg h1]
      · have h0 : (-1 : ℝ) < n := by simp only [hμdef] at hn; linarith [ha.2]
        have h0' : 0 ≤ n := by
          have : (-1 : ℤ) < n := by exact_mod_cast h0
          omega
        have h1 : 0 < (n : ℝ) + 1 / 2 := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast h0'
          linarith
        rw [Real.sign_of_pos hn, Real.sign_of_pos h1]
    have hE : errE ((((n : ℝ) + 1 / 2 + coordA u τ) * Real.sqrt (2 * τ.im) : ℝ) : ℂ) =
        ((Real.sign μ * (1 - betaFn (2 * μ ^ 2 * τ.im)) : ℝ) : ℂ) := by
      rw [hcoord, hνμ, errE_eq_sgn_beta]
      have hq : 0 < Real.sqrt (2 * τ.im) := Real.sqrt_pos.2 (by linarith)
      have hs : Real.sign (μ * Real.sqrt (2 * τ.im)) = Real.sign μ := by
        rcases lt_or_gt_of_ne hμ0 with hn | hn
        · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_neg_of_pos hn hq)]
        · rw [Real.sign_of_pos hn, Real.sign_of_pos (mul_pos hn hq)]
      rw [hs, mul_pow, Real.sq_sqrt (by linarith)]
      congr 3; ring
    have hexp : cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) =
        cexp (-π * I * ((μ : ℝ) : ℂ) ^ 2 * τ - 2 * π * I * ((μ : ℝ) : ℂ) * b) * cexp X *
          cexp (-(π * I * ((n : ℂ) + 1 / 2))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [hudef, hXdef, hμdef, hAdef]; push_cast; ring
    rw [correctionRTerm, hE, hsign, hexp, RabTerm]
    rw [show (n : ℝ) + a = μ from rfl]
    have hk := cexp_neg_pi_I_half n
    calc ((Real.sign μ : ℝ) - ((Real.sign μ * (1 - betaFn (2 * μ ^ 2 * τ.im)) : ℝ) : ℂ)) *
          (-1 : ℂ) ^ n * (cexp (-π * I * ((μ : ℝ) : ℂ) ^ 2 * τ - 2 * π * I * ((μ : ℝ) : ℂ) * b) *
            cexp X * cexp (-(π * I * ((n : ℂ) + 1 / 2))))
        = ((Real.sign μ * betaFn (2 * μ ^ 2 * τ.im) : ℝ) : ℂ) *
            cexp (-π * I * ((μ : ℝ) : ℂ) ^ 2 * τ - 2 * π * I * ((μ : ℝ) : ℂ) * b) * cexp X *
            (cexp (-(π * I * ((n : ℂ) + 1 / 2))) * (-1 : ℂ) ^ n) := by push_cast; ring
      _ = _ := by rw [hk]; ring
  have hX : cexp X * cexp (-X) = 1 := by rw [← Complex.exp_add]; simp
  unfold Rab correctionR
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hterm n]
  have e : -π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b = -X := by
    simp only [hXdef, hAdef]; push_cast; ring
  rw [e]
  linear_combination (RabTerm a b n τ * cexp X * cexp (-X)) * I_sq + (-(RabTerm a b n τ)) * hX


private theorem Rab_eq_periodIntegral' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    Rab a b τ =
      -I * verticalRayIntegral
        (fun z ↦ unaryTheta a (-b) z / sqrtBranch (-I * (z + τ))) (-conj τ) := by
  have ha' : a - 1 / 2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hP := correctionR_eq_periodIntegral hτ ha' (-b - 1 / 2)
  simp only [sub_add_cancel] at hP
  rw [hP, Rab_eq_correctionR' ha b hτ]
  have hu : ((a - 1 / 2 : ℝ) : ℂ) * τ - ((-b - 1 / 2 : ℝ) : ℂ) = ((a : ℂ) - 1 / 2) * τ + b + 1 / 2 := by
    push_cast; ring
  rw [hu]
  have he : -π * I * ((a - 1 / 2 : ℝ) : ℂ) ^ 2 * τ + 2 * π * I * ((a - 1 / 2 : ℝ) : ℂ) *
      (((-b - 1 / 2 : ℝ) : ℂ) + 1 / 2) =
      -π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b := by
    push_cast; ring
  rw [he]; ring

/-- `β'(x) = -x^{-1/2} e^{-πx}` for `x > 0`. -/
private lemma hasDerivAt_betaFn {x : ℝ} (hx : 0 < x) :
    HasDerivAt betaFn (-(x ^ (-(1 / 2 : ℝ)) * Real.exp (-π * x))) x := by
  set g : ℝ → ℝ := fun u ↦ u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u) with hg
  set c := x / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcx : c < x := by linarith
  have hint : IntegrableOn g (Ioi c) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi c Real.pi_pos).const_mul (c ^ (-(1 / 2 : ℝ))))
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
      have hu' : 0 < u := hc0.trans hu
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl hu'.ne')).mul
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-π * u)).continuousAt).continuousWithinAt
    · have hu' : c < u := hu
      have hu0 : 0 < u := hc0.trans hu'
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hg]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hc0 hu'.le (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
        (Real.exp_pos _).le
  have hcont : ContinuousAt g x :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).mul
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-π * u)).continuousAt
  have heq : betaFn =ᶠ[𝓝 x] fun s ↦ (∫ u in Ioi c, g u) - ∫ u in c..s, g u := by
    filter_upwards [lt_mem_nhds hcx] with s hs
    rw [betaFn, intervalIntegral.integral_of_le hs.le, ← Ioc_union_Ioi_eq_Ioi hs.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs.le))]
    ring
  have hii : IntervalIntegrable g volume c x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx.le).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 x) := by
    refine ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (fun u hu ↦ ?_) x (by simpa using hx)
    have hu' : 0 < u := hu
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hu'.ne')).mul
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-π * u)).continuousAt).continuousWithinAt
  exact ((intervalIntegral.integral_hasDerivAt_right hii hmeas hcont).const_sub _).congr_of_eventuallyEq heq


private lemma summable_gauss_shift'' (c : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + c) ^ 2 * T) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (h0.mul_left (Real.exp (π * T * c ^ 2)))
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hsq : (n : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 2 * c)]
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le hT.le)
  nlinarith

private lemma summable_sq_gauss_shift (c : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ) + c|) ^ 2 * Real.exp (-π * ((n : ℝ) + c) ^ 2 * T) := by
  have hT2 : 0 < T / 2 := half_pos hT
  have hg := summable_gauss_shift'' c hT2
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hg.mul_left (2 + 4 / (π * T)))
  set x := (n : ℝ) + c
  have h1 : (1 + |x|) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1)]
  have h2 : x ^ 2 * Real.exp (-π * x ^ 2 * T) ≤ 2 / (π * T) * Real.exp (-π * x ^ 2 * (T / 2)) := by
    have hpT : 0 < π * T := by positivity
    set z := π * T * x ^ 2 / 2 with hz
    have hz0 : 0 ≤ z := by positivity
    have hze : z * Real.exp (-z) ≤ 1 := by
      have h1 : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      have h2 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-z)]
    have e1 : x ^ 2 = 2 / (π * T) * z := by rw [hz]; field_simp
    have e2 : Real.exp (-π * x ^ 2 * T) = Real.exp (-z) * Real.exp (-π * x ^ 2 * (T / 2)) := by
      rw [← Real.exp_add, hz]; ring_nf
    rw [e2]
    nth_rewrite 1 [e1]
    have := Real.exp_pos (-π * x ^ 2 * (T / 2))
    calc 2 / (π * T) * z * (Real.exp (-z) * Real.exp (-π * x ^ 2 * (T / 2)))
        = 2 / (π * T) * (z * Real.exp (-z)) * Real.exp (-π * x ^ 2 * (T / 2)) := by ring
      _ ≤ 2 / (π * T) * 1 * Real.exp (-π * x ^ 2 * (T / 2)) := by gcongr
      _ = _ := by ring
  have h4 : Real.exp (-π * x ^ 2 * T) ≤ Real.exp (-π * x ^ 2 * (T / 2)) := by
    apply Real.exp_le_exp.2
    have h : 0 ≤ π * x ^ 2 * T := by positivity
    linarith
  calc (1 + |x|) ^ 2 * Real.exp (-π * x ^ 2 * T)
      ≤ (2 + 2 * x ^ 2) * Real.exp (-π * x ^ 2 * T) := by gcongr
    _ = 2 * Real.exp (-π * x ^ 2 * T) + 2 * (x ^ 2 * Real.exp (-π * x ^ 2 * T)) := by ring
    _ ≤ 2 * Real.exp (-π * x ^ 2 * (T / 2)) + 2 * (2 / (π * T) * Real.exp (-π * x ^ 2 * (T / 2))) := by
        gcongr
    _ = _ := by ring

private theorem wirtingerUBar_Rab' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    wirtingerUBar (Rab a b) τ = -I / (Real.sqrt (2 * τ.im) : ℂ) * unaryTheta a (-b) (-conj τ) := by
  have hμ0 : ∀ n : ℤ, (n : ℝ) + a ≠ 0 := by
    intro n h
    have h1 : (n : ℝ) = -a := by linarith
    have h2 : (-1 : ℝ) < n := by rw [h1]; linarith [ha.2]
    have h3 : (n : ℝ) < 0 := by rw [h1]; linarith [ha.1]
    have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 0 := by exact_mod_cast h3
    omega
  -- the factors of a term
  set H : ℤ → ℝ → ℝ := fun n y ↦ Real.sign ((n : ℝ) + a) * betaFn (2 * ((n : ℝ) + a) ^ 2 * y)
    with hHdef
  set Hd : ℤ → ℝ → ℝ := fun n y ↦ Real.sign ((n : ℝ) + a) *
    (-((2 * ((n : ℝ) + a) ^ 2 * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (2 * ((n : ℝ) + a) ^ 2 * y)))) *
      (2 * ((n : ℝ) + a) ^ 2) with hHddef
  set g : ℤ → ℂ → ℂ := fun n σ ↦ cexp (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2 * σ -
    2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) with hgdef
  set gd : ℤ → ℂ → ℂ := fun n σ ↦ g n σ * (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2) with hgddef
  have hRab : ∀ n σ, RabTerm a b n σ = (H n σ.im : ℂ) * g n σ := fun n σ ↦ rfl
  have hH : ∀ n (y : ℝ), 0 < y → HasDerivAt (H n) (Hd n y) y := by
    intro n y hy
    have hx : 0 < 2 * ((n : ℝ) + a) ^ 2 * y := by
      have := sq_pos_of_ne_zero (hμ0 n); positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * ((n : ℝ) + a) ^ 2 * y) (2 * ((n : ℝ) + a) ^ 2) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * ((n : ℝ) + a) ^ 2)
    have h3 := ((hasDerivAt_betaFn hx).comp y h1).const_mul (Real.sign ((n : ℝ) + a))
    exact h3.congr_deriv (by simp only [hHddef]; ring)
  have hg : ∀ n σ, HasDerivAt (g n) (gd n σ) σ := by
    intro n σ
    have := (((hasDerivAt_id σ).const_mul (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2)).sub_const
      (2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b)).cexp
    simp only [id, mul_one] at this
    exact this
  -- the derivative of a term
  set D : ℤ → ℂ → ℂ →L[ℝ] ℂ := fun n σ ↦
    (H n σ.im : ℂ) • ((ContinuousLinearMap.toSpanSingleton ℂ (gd n σ)).restrictScalars ℝ) +
      g n σ • (ofRealCLM.comp (Hd n σ.im • Complex.imCLM)) with hDdef
  have hD : ∀ n σ, 0 < σ.im → HasFDerivAt (fun σ ↦ RabTerm a b n σ) (D n σ) σ := by
    intro n σ hσ
    have h1 : HasFDerivAt (fun σ : ℂ ↦ (H n σ.im : ℂ)) (ofRealCLM.comp (Hd n σ.im • Complex.imCLM)) σ := by
      have := ofRealCLM.hasFDerivAt.comp σ ((hH n σ.im hσ).hasFDerivAt.comp σ Complex.imCLM.hasFDerivAt)
      refine this.congr_fderiv ?_
      ext v; simp [mul_comm]
    have h2 : HasFDerivAt (g n) ((ContinuousLinearMap.toSpanSingleton ℂ (gd n σ)).restrictScalars ℝ) σ :=
      (hg n σ).hasFDerivAt.restrictScalars ℝ
    have := h1.mul h2
    simp only [hRab]
    exact this
  -- bounds
  set y₀ := τ.im
  set ε := y₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  set s : Set ℂ := Metric.ball τ ε with hsdef
  have hs_im : ∀ σ ∈ s, ε < σ.im := by
    intro σ hσ
    have h0 : dist σ τ < ε := hσ
    rw [dist_eq_norm] at h0
    have h1 := (abs_im_le_norm (σ - τ)).trans_lt h0
    rw [sub_im, abs_lt] at h1; linarith
  set K : ℝ := π + Real.sqrt 2 * ε ^ (-(1 / 2 : ℝ)) with hKdef
  have hbound : ∀ n σ, σ ∈ s → ‖D n σ‖ ≤
      K * ((1 + |(n : ℝ) + a|) ^ 2 * Real.exp (-π * ((n : ℝ) + a) ^ 2 * ε)) := by
    intro n σ hσ
    have hy := hs_im σ hσ
    have hy0 : 0 < σ.im := hε.trans hy
    set μ := (n : ℝ) + a
    have hμ : 0 < |μ| := abs_pos.2 (hμ0 n)
    have hx : 0 < 2 * μ ^ 2 * σ.im := by have := sq_pos_of_ne_zero (hμ0 n); positivity
    have hgn : ‖g n σ‖ = Real.exp (π * μ ^ 2 * σ.im) := by
      simp only [hgdef]; rw [Complex.norm_exp]; congr 1
      simp only [sub_re, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, neg_im, mul_im, pow_two,
        re_ofNat, im_ofNat]
      ring
    have hHn : |H n σ.im| ≤ Real.exp (-π * (2 * μ ^ 2 * σ.im)) := by
      simp only [hHdef]; rw [abs_mul]
      have h1 : |Real.sign μ| ≤ 1 := by rcases Real.sign_apply_eq μ with h | h | h <;> simp [h]
      rw [abs_of_nonneg (betaFn_nonneg hx.le)]
      calc |Real.sign μ| * betaFn (2 * μ ^ 2 * σ.im) ≤ 1 * Real.exp (-π * (2 * μ ^ 2 * σ.im)) :=
            mul_le_mul h1 (betaFn_le_exp hx.le) (betaFn_nonneg hx.le) zero_le_one
        _ = _ := one_mul _
    have hHdn : |Hd n σ.im| ≤ Real.sqrt 2 * |μ| * σ.im ^ (-(1 / 2 : ℝ)) *
        Real.exp (-π * (2 * μ ^ 2 * σ.im)) := by
      simp only [hHddef]
      have h1 : |Real.sign μ| ≤ 1 := by rcases Real.sign_apply_eq μ with h | h | h <;> simp [h]
      have hpow : (2 * μ ^ 2 * σ.im) ^ (-(1 / 2 : ℝ)) * (2 * μ ^ 2) =
          Real.sqrt 2 * |μ| * σ.im ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hy0.le, Real.mul_rpow (by norm_num) (sq_nonneg μ),
          Real.rpow_neg (by norm_num), Real.rpow_neg (sq_nonneg μ), ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
        have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
        field_simp
        rw [Real.sq_sqrt (by norm_num), sq_abs]
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * μ ^ 2)]
      calc |Real.sign μ| * ((2 * μ ^ 2 * σ.im) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-π * (2 * μ ^ 2 * σ.im))) * (2 * μ ^ 2)
          ≤ 1 * ((2 * μ ^ 2 * σ.im) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (2 * μ ^ 2 * σ.im))) *
            (2 * μ ^ 2) := by gcongr
        _ = _ := by rw [one_mul, mul_right_comm, hpow]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [hDdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hgd : ‖gd n σ‖ = Real.exp (π * μ ^ 2 * σ.im) * (π * μ ^ 2) := by
      simp only [hgddef]
      rw [norm_mul, hgn, norm_mul, norm_mul, norm_neg, Complex.norm_real, norm_I, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, sq_abs,
        mul_one]
    calc ‖(H n σ.im : ℂ) * (v * gd n σ) + g n σ * ((Hd n σ.im * v.im : ℝ) : ℂ)‖
        ≤ |H n σ.im| * (‖v‖ * ‖gd n σ‖) + ‖g n σ‖ * (|Hd n σ.im| * ‖v‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            gcongr; exact abs_im_le_norm v
      _ ≤ _ := by
          rw [hgd, hgn]
          have e1 : Real.exp (-π * (2 * μ ^ 2 * σ.im)) * Real.exp (π * μ ^ 2 * σ.im) =
              Real.exp (-π * μ ^ 2 * σ.im) := by rw [← Real.exp_add]; ring_nf
          have e2 : Real.exp (-π * μ ^ 2 * σ.im) ≤ Real.exp (-π * μ ^ 2 * ε) := by
            apply Real.exp_le_exp.2
            have := mul_le_mul_of_nonneg_left hy.le (mul_nonneg Real.pi_pos.le (sq_nonneg μ))
            nlinarith
          have e3 : σ.im ^ (-(1 / 2 : ℝ)) ≤ ε ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hε hy.le (by norm_num)
          have hv := norm_nonneg v
          have hE0 := Real.exp_pos (-π * μ ^ 2 * σ.im)
          have h1 : |H n σ.im| * (‖v‖ * (Real.exp (π * μ ^ 2 * σ.im) * (π * μ ^ 2))) ≤
              π * μ ^ 2 * Real.exp (-π * μ ^ 2 * ε) * ‖v‖ := by
            calc |H n σ.im| * (‖v‖ * (Real.exp (π * μ ^ 2 * σ.im) * (π * μ ^ 2)))
                ≤ Real.exp (-π * (2 * μ ^ 2 * σ.im)) * (‖v‖ * (Real.exp (π * μ ^ 2 * σ.im) *
                  (π * μ ^ 2))) := by gcongr
              _ = π * μ ^ 2 * (Real.exp (-π * (2 * μ ^ 2 * σ.im)) * Real.exp (π * μ ^ 2 * σ.im)) *
                  ‖v‖ := by ring
              _ ≤ _ := by rw [e1]; gcongr
          have h2 : Real.exp (π * μ ^ 2 * σ.im) * (|Hd n σ.im| * ‖v‖) ≤
              Real.sqrt 2 * |μ| * ε ^ (-(1 / 2 : ℝ)) * Real.exp (-π * μ ^ 2 * ε) * ‖v‖ := by
            calc Real.exp (π * μ ^ 2 * σ.im) * (|Hd n σ.im| * ‖v‖)
                ≤ Real.exp (π * μ ^ 2 * σ.im) * (Real.sqrt 2 * |μ| * σ.im ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-π * (2 * μ ^ 2 * σ.im)) * ‖v‖) := by gcongr
              _ = Real.sqrt 2 * |μ| * σ.im ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-π * (2 * μ ^ 2 * σ.im)) * Real.exp (π * μ ^ 2 * σ.im)) * ‖v‖ := by ring
              _ ≤ _ := by rw [e1]; gcongr
          have h3 : π * μ ^ 2 + Real.sqrt 2 * |μ| * ε ^ (-(1 / 2 : ℝ)) ≤ K * (1 + |μ|) ^ 2 := by
            rw [hKdef]
            have hs2 : 0 ≤ Real.sqrt 2 * ε ^ (-(1 / 2 : ℝ)) := by positivity
            nlinarith [sq_abs μ, abs_nonneg μ, Real.pi_pos]
          calc _ ≤ π * μ ^ 2 * Real.exp (-π * μ ^ 2 * ε) * ‖v‖ +
                Real.sqrt 2 * |μ| * ε ^ (-(1 / 2 : ℝ)) * Real.exp (-π * μ ^ 2 * ε) * ‖v‖ :=
                add_le_add h1 h2
            _ = (π * μ ^ 2 + Real.sqrt 2 * |μ| * ε ^ (-(1 / 2 : ℝ))) *
                Real.exp (-π * μ ^ 2 * ε) * ‖v‖ := by ring
            _ ≤ K * (1 + |μ|) ^ 2 * Real.exp (-π * μ ^ 2 * ε) * ‖v‖ := by gcongr
            _ = _ := by ring
  have hsum := (summable_sq_gauss_shift a hε).mul_left K
  have hτs : τ ∈ s := Metric.mem_ball_self hε
  have hF := hasFDerivAt_tsum_of_isPreconnected (f := fun n σ ↦ RabTerm a b n σ) (f' := D) hsum
    Metric.isOpen_ball (convex_ball τ ε).isPreconnected
    (fun n σ hσ ↦ hD n σ (hε.trans (hs_im σ hσ))) hbound hτs
    ((Rab_summable a b hτ).of_norm) hτs
  have hDsum : Summable fun n ↦ D n τ := Summable.of_norm_bounded hsum fun n ↦ hbound n τ hτs
  -- the Wirtinger derivative, termwise
  have happ : ∀ v, (∑' n, D n τ) v = ∑' n, D n τ v := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hDsum
  have hs' : ∀ v, Summable fun n ↦ D n τ v := fun v ↦ hDsum.mapL (ContinuousLinearMap.apply ℝ ℂ v)
  have hterm : ∀ n, (D n τ 1 + I * D n τ I) / 2 =
      -I / (Real.sqrt (2 * τ.im) : ℂ) * unaryThetaTerm a (-b) n (-conj τ) := by
    intro n
    set μ := (n : ℝ) + a
    have hμ : 0 < |μ| := abs_pos.2 (hμ0 n)
    simp only [hDdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul, one_im,
      I_im, mul_zero, ofReal_zero, add_zero, one_mul, mul_one]
    have hq : 0 < Real.sqrt (2 * τ.im) := Real.sqrt_pos.2 (by linarith)
    set q : ℝ := Real.sqrt (2 * τ.im) with hqdef
    set e : ℝ := Real.exp (-π * (2 * μ ^ 2 * τ.im)) with hedef
    have hHdR : Hd n τ.im = -2 * μ / q * e := by
      simp only [hHddef]
      have hx : 0 < 2 * μ ^ 2 * τ.im := by have := sq_pos_of_ne_zero (hμ0 n); positivity
      have hpow : (2 * μ ^ 2 * τ.im) ^ (-(1 / 2 : ℝ)) = 1 / (|μ| * q) := by
        rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, show 2 * μ ^ 2 * τ.im = μ ^ 2 * (2 * τ.im) by ring,
          Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs, one_div]
      have hsμ : Real.sign μ * μ ^ 2 = μ * |μ| := by
        rcases lt_or_gt_of_ne (hμ0 n) with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      rw [hpow, ← hedef]
      calc Real.sign μ * -(1 / (|μ| * q) * e) * (2 * μ ^ 2)
          = -(Real.sign μ * μ ^ 2) * 2 * e * (|μ|⁻¹ * q⁻¹) := by ring
        _ = -(μ * |μ|) * 2 * e * (|μ|⁻¹ * q⁻¹) := by rw [hsμ]
        _ = -2 * μ / q * e := by field_simp
    have hHdC : ((Hd n τ.im : ℝ) : ℂ) = -2 * (μ : ℂ) / (q : ℂ) * (e : ℂ) := by
      rw [hHdR]; push_cast; ring
    rw [hHdC]
    have hexp : g n τ * (e : ℂ) =
        cexp (π * I * ((μ : ℝ) : ℂ) ^ 2 * (-conj τ) + 2 * π * I * ((μ : ℝ) : ℂ) * ((-b : ℝ) : ℂ)) := by
      simp only [hgdef, hedef]
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      apply Complex.ext <;> simp [pow_two] <;> ring
    rw [unaryThetaTerm, ← hexp]
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    linear_combination ((H n τ.im : ℂ) * gd n τ / 2) * I_sq
  rw [wirtingerUBar, show Rab a b = fun σ ↦ ∑' n, RabTerm a b n σ from rfl, hF.fderiv, happ, happ,
    ← tsum_mul_left, ← (hs' 1).tsum_add ((hs' I).mul_left I), ← tsum_div_const,
    tsum_congr hterm, tsum_mul_left]
  rfl


/-- `∂/∂τ [G(-τ̄)] = 0` for `G` holomorphic at `-τ̄`. -/
private lemma wirtingerU_comp_neg_conj {G : ℂ → ℂ} {τ : ℂ} (hG : DifferentiableAt ℂ G (-conj τ)) :
    wirtingerU (fun σ ↦ G (-conj σ)) τ = 0 := by
  have hφ : HasFDerivAt (fun σ : ℂ ↦ -conj σ) (-(conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap) τ :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.neg
  have h : HasFDerivAt (fun σ ↦ G (-conj σ)) _ τ := (hG.hasFDerivAt.restrictScalars ℝ).comp τ hφ
  rw [wirtingerU, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, map_neg, ContinuousLinearMap.coe_restrictScalars',
    conj_I, neg_neg]
  rw [show (fderiv ℂ G (-conj τ)) I = I * (fderiv ℂ G (-conj τ)) 1 by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]]
  linear_combination (-(fderiv ℂ G (-conj τ) 1) / 2) * I_sq

private theorem Rab_casimir_eigen' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ContDiffOn ℝ ∞ (Rab a b) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (Rab a b) τ = 3 / 16 * Rab a b τ := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  -- smoothness, from (1) and Lemma 2.5.7
  have hsm : ContDiffOn ℝ ∞ (Rab a b) {τ : ℂ | 0 < τ.im} := by
    have h1 : ContDiffOn ℝ ∞ (fun τ : ℂ ↦ correctionR (((a : ℂ) - 1 / 2) * τ + b + 1 / 2) τ)
        {τ : ℂ | 0 < τ.im} := by
      have hq : ContDiff ℝ ∞ (fun τ : ℂ ↦ (((a : ℂ) - 1 / 2) * τ + b + 1 / 2, τ)) := by
        have : ContDiff ℂ ∞ (fun τ : ℂ ↦ (((a : ℂ) - 1 / 2) * τ + b + 1 / 2, τ)) :=
          (((contDiff_const.mul contDiff_id).add contDiff_const).add contDiff_const).prodMk contDiff_id
        exact this.restrict_scalars ℝ
      exact ContDiffOn.comp (g := fun p : ℂ × ℂ ↦ correctionR p.1 p.2)
        (f := fun τ : ℂ ↦ (((a : ℂ) - 1 / 2) * τ + b + 1 / 2, τ)) (t := {p : ℂ × ℂ | 0 < p.2.im})
        correctionR_contDiffOn hq.contDiffOn (fun τ hτ ↦ hτ)
    have h2 : ContDiff ℝ ∞ (fun τ : ℂ ↦
        I * cexp (-π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b)) := by
      have : ContDiff ℂ ∞ (fun τ : ℂ ↦
          I * cexp (-π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b)) :=
        contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const).cexp
      exact this.restrict_scalars ℝ
    have h3 : ContDiffOn ℝ ∞ (fun τ : ℂ ↦
        I * cexp (-π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b) *
          correctionR (((a : ℂ) - 1 / 2) * τ + b + 1 / 2) τ) {τ : ℂ | 0 < τ.im} :=
      h2.contDiffOn.mul h1
    exact ContDiffOn.congr h3 fun τ hτ ↦ Rab_eq_correctionR' ha b hτ
  refine ⟨hsm, fun τ hτ ↦ ?_⟩
  rw [casimirHalf_factored hsm hτ]
  -- `√y ∂R_{a,b}/∂τ̄ = (-i/√2) g_{a,-b}(-τ̄)` near `τ`
  have hev : (fun σ ↦ (Real.sqrt σ.im : ℂ) * wirtingerUBar (Rab a b) σ) =ᶠ[𝓝 τ]
      fun σ ↦ (-I / (Real.sqrt 2 : ℂ)) * unaryTheta a (-b) (-conj σ) := by
    filter_upwards [hU.mem_nhds hτ] with σ hσ
    have hσ' : 0 < σ.im := hσ
    rw [wirtingerUBar_Rab' ha b hσ']
    have h2 : (Real.sqrt (2 * σ.im) : ℂ) = Real.sqrt 2 * Real.sqrt σ.im := by
      rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
    have hs : (Real.sqrt σ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hσ').ne'
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    rw [h2]; field_simp
  have hzero : wirtingerU (fun σ ↦ (Real.sqrt σ.im : ℂ) * wirtingerUBar (Rab a b) σ) τ = 0 := by
    rw [wirtingerU, hev.fderiv_eq, ← wirtingerU]
    have hgd : DifferentiableAt ℂ (unaryTheta a (-b)) (-conj τ) :=
      (unaryTheta_differentiableOn a (-b)).differentiableAt
        (hU.mem_nhds (show 0 < (-conj τ).im by simpa using hτ))
    have := wirtingerU_comp_neg_conj (hgd.const_mul (-I / (Real.sqrt 2 : ℂ)))
    exact this
  rw [hzero]; ring


/-! ### Part (3): radial limits -/

private lemma norm_unaryThetaTerm'' (a b : ℝ) (n : ℤ) (τ : ℂ) :
    ‖unaryThetaTerm a b n τ‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  rw [unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, pow_two, mul_im, re_ofNat,
    im_ofNat]
  ring

/-- Exponential decay of `g_{a,b}` at `i∞`, for `a ∉ ℤ` (`a ∈ (0, 1)`). -/
private lemma unaryTheta_decay' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ w.im → ‖unaryTheta a b w‖ ≤ C * Real.exp (-c * w.im) := by
  set δ : ℝ := min a (1 - a) with hδ
  have hδ0 : 0 < δ := lt_min ha.1 (by linarith [ha.2])
  have hgap : ∀ n : ℤ, δ ≤ |(n : ℝ) + a| := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith [ha.1])]; exact (min_le_left _ _).trans (by linarith)
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [abs_of_neg (by linarith [ha.2])]; exact (min_le_right _ _).trans (by linarith)
  have hsum : Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1) := by
    have := unaryTheta_summable a 0 (τ := I) (by simp)
    refine this.congr fun n ↦ ?_
    rw [norm_unaryThetaTerm'']; simp
  refine ⟨Real.exp (π * δ ^ 2) * ∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1),
    π * δ ^ 2, by positivity, fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have hb : ∀ n : ℤ, ‖unaryThetaTerm a b n w‖ ≤ Real.exp (π * δ ^ 2) *
      Real.exp (-(π * δ ^ 2) * w.im) * (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
    intro n
    rw [norm_unaryThetaTerm'']
    have hν2 : δ ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
      rw [← sq_abs ((n : ℝ) + a)]; exact pow_le_pow_left₀ hδ0.le (hgap n) 2
    have : Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) ≤
        Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hν2 (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ w.im - 1))
      nlinarith
    calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im)
        ≤ |(n : ℝ) + a| * (Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by gcongr
      _ = _ := by ring
  calc ‖unaryTheta a b w‖ ≤ ∑' n : ℤ, ‖unaryThetaTerm a b n w‖ :=
        norm_tsum_le_tsum_norm (unaryTheta_summable a b hw0)
    _ ≤ ∑' n : ℤ, Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
          (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) :=
        (unaryTheta_summable a b hw0).tsum_le_tsum hb (hsum.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

private lemma sqrtBranch_ofReal'' {r : ℝ} (hr : 0 ≤ r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [sqrtBranch, Complex.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]; norm_num

private lemma setIntegral_Ioi_shift'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : ∫ u in Ioi x, f u = ∫ v in Ioi 0, f (x + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ x]
  congr 1; funext v
  simp only [indicator, mem_Ioi]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The integrand of `(eq:Rabparam)` and the representation `R_{a,b}(ξ + it) = ∫_0^∞ F_t`. -/
private lemma Rab_param {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) {t : ℝ} (ht : 0 < t) :
    Rab a b ((ξ : ℂ) + t * I) = ∫ v in Ioi (0 : ℝ), (Ioi t).indicator
      (fun v ↦ unaryTheta a (-b) (-(ξ : ℂ) + v * I) / (Real.sqrt (v + t) : ℂ)) v := by
  have hτ : 0 < ((ξ : ℂ) + t * I).im := by simpa using ht
  rw [Rab_eq_periodIntegral' ha b hτ, verticalRayIntegral, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi ht.le), setIntegral_Ioi_shift'' _ t, ← mul_assoc,
    show -I * I = 1 by rw [neg_mul, ← sq, I_sq, neg_neg], one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : (0 : ℝ) < s := hs
  have h1 : -conj ((ξ : ℂ) + t * I) + s * I = -(ξ : ℂ) + ((t + s : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have h2 : -I * ((-conj ((ξ : ℂ) + t * I) + s * I) + ((ξ : ℂ) + t * I)) = (((t + s) + t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [h1, show -(ξ : ℂ) + ((t + s : ℝ) : ℂ) * I + ((ξ : ℂ) + t * I) =
    -conj ((ξ : ℂ) + t * I) + s * I + ((ξ : ℂ) + t * I) by rw [h1], h2,
    sqrtBranch_ofReal'' (by linarith)]


/-- The dominated-convergence data of the proof of (3). -/
private lemma Rab_cusp_data {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    IntegrableOn (fun v : ℝ ↦ ‖unaryTheta a (-b) (-(ξ : ℂ) + v * I)‖ / Real.sqrt v) (Ioi 0) ∧
    ContinuousOn (fun v : ℝ ↦ unaryTheta a (-b) (-(ξ : ℂ) + v * I)) (Ioi 0) := by
  set G : ℝ → ℂ := fun v ↦ unaryTheta a (-b) (-(ξ : ℂ) + v * I) with hGdef
  have hGc : ContinuousOn G (Ioi 0) := by
    refine (unaryTheta_differentiableOn a (-b)).continuousOn.comp (by fun_prop) fun v hv ↦ ?_
    have : (0 : ℝ) < v := hv
    simpa using this
  refine ⟨?_, hGc⟩
  have hΦc : ContinuousOn (fun v : ℝ ↦ ‖G v‖ / Real.sqrt v) (Ioi 0) :=
    hGc.norm.div Real.continuous_sqrt.continuousOn fun v hv ↦ (Real.sqrt_pos.2 hv).ne'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · -- near `0`: the cusp bound of Lemma 2.7.9
    obtain ⟨C, c, hC, hc, hb⟩ := unaryTheta_cusp_bound a (-b) (-ξ)
    refine IntegrableOn.of_bound (by simp) ((hΦc.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) (C * (4 / c ^ 2)) ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun v hv ↦ ?_))
    have hv0 : 0 < v := hv.1
    have hbv := hb v hv
    rw [show ((-ξ : ℚ) : ℂ) = -(ξ : ℂ) by push_cast; ring] at hbv
    have hq : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set x := v⁻¹ with hx
    have hx0 : 0 < x := inv_pos.2 hv0
    have e1 : v ^ (-(3 / 2 : ℝ)) / Real.sqrt v = x ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hv0, hx, ← Real.rpow_natCast, Real.inv_rpow hv0.le,
        ← Real.rpow_neg hv0.le]
      norm_num
    have hkey : v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) / Real.sqrt v = x ^ 2 * Real.exp (-c * x) := by
      rw [mul_div_right_comm, e1, div_eq_mul_inv (-c)]
    have hx2 : x ^ 2 * Real.exp (-c * x) ≤ 4 / c ^ 2 := by
      have h1 : c * x / 2 ≤ Real.exp (c * x / 2) := by linarith [Real.add_one_le_exp (c * x / 2)]
      have h2 : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
        have : Real.exp (c * x) = Real.exp (c * x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
      have h3 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (-c * x)]
    calc ‖G v‖ / Real.sqrt v ≤ C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) / Real.sqrt v := by
          gcongr
      _ = C * (x ^ 2 * Real.exp (-c * x)) := by rw [← hkey]; ring
      _ ≤ C * (4 / c ^ 2) := by gcongr
  · -- near `i∞`: exponential decay
    obtain ⟨C, c, hc, hd⟩ := unaryTheta_decay' ha (-b)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 1 hc).const_mul |C|)
      ((hΦc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv ↦ ?_))
    have hv1 : 1 < v := hv
    have hw : 1 ≤ (-(ξ : ℂ) + v * I).im := by simp; linarith
    have hdv := hd _ hw
    simp only [add_im, neg_im, ratCast_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, neg_zero,
      zero_add, mul_one, mul_zero, add_zero] at hdv
    have hq : 1 ≤ Real.sqrt v := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hv1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖G v‖ / Real.sqrt v ≤ ‖G v‖ := div_le_self (norm_nonneg _) hq
      _ ≤ C * Real.exp (-c * v) := hdv
      _ ≤ |C| * Real.exp (-c * v) := by gcongr; exact le_abs_self _

private lemma Rab_cusp_lim {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    Tendsto (fun t : ℝ ↦ Rab a b ((ξ : ℂ) + t * I)) (𝓝[>] 0)
      (𝓝 (∫ v in Ioi (0 : ℝ), unaryTheta a (-b) (-(ξ : ℂ) + v * I) / (Real.sqrt v : ℂ))) ∧
    ∀ t : ℝ, 0 < t → ‖Rab a b ((ξ : ℂ) + t * I)‖ ≤
      ∫ v in Ioi (0 : ℝ), ‖unaryTheta a (-b) (-(ξ : ℂ) + v * I)‖ / Real.sqrt v := by
  obtain ⟨hΦ, hGc⟩ := Rab_cusp_data ha b ξ
  set G : ℝ → ℂ := fun v ↦ unaryTheta a (-b) (-(ξ : ℂ) + v * I) with hGdef
  set F : ℝ → ℝ → ℂ := fun t ↦ (Ioi t).indicator (fun v ↦ G v / (Real.sqrt (v + t) : ℂ)) with hFdef
  have hmeas : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) := by
    intro t ht
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
    refine ContinuousOn.aestronglyMeasurable (hGc.div (by fun_prop) fun v hv ↦ ?_) measurableSet_Ioi
    have : (0 : ℝ) < v := hv
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hbd : ∀ t : ℝ, 0 < t → ∀ v ∈ Ioi (0 : ℝ), ‖F t v‖ ≤ ‖G v‖ / Real.sqrt v := by
    intro t ht v hv
    have hv0 : (0 : ℝ) < v := hv
    simp only [hFdef, indicator]
    split_ifs with h
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 hv0)
        (Real.sqrt_le_sqrt (by linarith))
    · rw [norm_zero]; positivity
  have hrep : ∀ t : ℝ, 0 < t → Rab a b ((ξ : ℂ) + t * I) = ∫ v in Ioi (0 : ℝ), F t v :=
    fun t ht ↦ Rab_param ha b ξ ht
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (l := 𝓝[>] (0 : ℝ)) (F := F) (f := fun v ↦ G v / (Real.sqrt v : ℂ))
      (fun v ↦ ‖G v‖ / Real.sqrt v)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hmeas t (le_of_lt ht))
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hbd t ht)))
      hΦ
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv ↦ ?_)
        have hv0 : (0 : ℝ) < v := hv
        have hc : Tendsto (fun t : ℝ ↦ G v / (Real.sqrt (v + t) : ℂ)) (𝓝 0)
            (𝓝 (G v / (Real.sqrt (v + 0) : ℂ))) := by
          refine tendsto_const_nhds.div ?_ (by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne')
          exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
            (continuous_const.add continuous_id))).tendsto 0
        rw [add_zero] at hc
        refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hv0] with t ht
        simp only [hFdef, indicator, mem_Ioi, if_pos ht.2])
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hrep t ht).symm
  · rw [hrep t ht]
    exact norm_integral_le_of_norm_le hΦ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall (hbd t ht)))

private theorem Rab_bounded_at_cusp' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ‖Rab a b ((ξ : ℂ) + v * I)‖ ≤ C := by
  obtain ⟨-, hb⟩ := Rab_cusp_lim ha b ξ
  exact ⟨_, by filter_upwards [self_mem_nhdsWithin] with t ht using hb t ht⟩

private theorem Rab_tendsto_at_cusp' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ L : ℂ, Tendsto (fun v : ℝ ↦ Rab a b ((ξ : ℂ) + v * I)) (𝓝[>] 0) (𝓝 L) :=
  ⟨_, (Rab_cusp_lim ha b ξ).1⟩

/-! ## Row 2.8.4 (`p1:prop:Rab`) -/

/-- **Proposition 2.8.4(1)** (`p1:prop:Rab`, Zwegers 4.2). For `a ∈ (0, 1)`, `b ∈ ℝ`, `τ ∈ ℍ`,
`R_{a,b}(τ) = i e^{-πi(a - 1/2)²τ - 2πi(a - 1/2)b} R((a - 1/2)τ + b + 1/2; τ)`. -/
theorem Rab_eq_correctionR {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Rab a b τ =
      I * cexp (-π * I * ((a : ℂ) - 1 / 2) ^ 2 * τ - 2 * π * I * ((a : ℂ) - 1 / 2) * b) *
        correctionR (((a : ℂ) - 1 / 2) * τ + b + 1 / 2) τ :=
  Rab_eq_correctionR' ha b hτ

/-- **Proposition 2.8.4(2)**. `R_{a,b}(τ) = -i ∫_{-τ̄}^{i∞} g_{a,-b}(z) / √(-i(z + τ)) dz`. -/
theorem Rab_eq_periodIntegral {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    Rab a b τ =
      -I * verticalRayIntegral
        (fun z ↦ unaryTheta a (-b) z / sqrtBranch (-I * (z + τ))) (-conj τ) :=
  Rab_eq_periodIntegral' ha b hτ

/-- **Proposition 2.8.4(3)**, first part. For `ξ ∈ ℚ`, `R_{a,b}(τ)` is bounded as `τ ↓ ξ`
(vertically within `ℍ`). -/
theorem Rab_bounded_at_cusp {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ C : ℝ, ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), ‖Rab a b ((ξ : ℂ) + v * I)‖ ≤ C :=
  Rab_bounded_at_cusp' ha b ξ

/-- Proposition 2.8.4(3), second part. The radial limit `L_{a,b}(ξ) = lim_{τ↓ξ} R_{a,b}(τ)`
exists in `ℂ` (nothing is claimed about its value). -/
theorem Rab_tendsto_at_cusp {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ L : ℂ, Tendsto (fun v : ℝ ↦ Rab a b ((ξ : ℂ) + v * I)) (𝓝[>] 0) (𝓝 L) :=
  Rab_tendsto_at_cusp' ha b ξ

/-- **Proposition 2.8.4(4)**. `∂/∂τ̄ R_{a,b}(τ) = (-i/√(2y)) g_{a,-b}(-τ̄)`. -/
theorem wirtingerUBar_Rab {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    wirtingerUBar (Rab a b) τ = -I / (Real.sqrt (2 * τ.im) : ℂ) * unaryTheta a (-b) (-conj τ) :=
  wirtingerUBar_Rab' ha b hτ

/-- **Proposition 2.8.4(5)**. `τ ↦ R_{a,b}(τ)` is an eigenfunction of `Ω_{1/2}` with
eigenvalue `3/16`: it is `C^∞` on `ℍ` and `Ω_{1/2} R_{a,b} = (3/16) R_{a,b}`. -/
theorem Rab_casimir_eigen {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ContDiffOn ℝ ∞ (Rab a b) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (Rab a b) τ = 3 / 16 * Rab a b τ :=
  Rab_casimir_eigen' ha b

end MockTheta.LerchSums
