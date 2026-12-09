import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.Kernel.Wirtinger
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Mordell
import MockTheta.LerchSums.Theta

/-!
# The correction term `R`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.5 The correction term `R`.

The entire function `E(z) = 2 ∫_0^z e^{-πw²} dw`, the function `β(x)`, the non-holomorphic
correction `R(u; τ) = ∑_{ν ∈ 1/2 + ℤ} (-1)^{ν - 1/2} (sgn ν - E((ν + a)√(2y))) e^{-πiν²τ - 2πiνu}`
(`y = Im τ`, `a = Im u / Im τ`), its
convergence and smoothness with the Wirtinger derivatives in `ū` and `τ̄` (Zwegers 1.8), and its
elliptic (Zwegers 1.9) and modular (Zwegers 1.10) transformation laws.

## Main declarations
* `MockTheta.LerchSums.errE` — Definition `p1:def:E`; Lemma `p1:lem:E-basic` is `errE_differentiable`,
  `errE_neg`, `errE_eq_tsum`, `deriv_errE`, `errE_tendsto_atTop`, `errE_tendsto_atBot`.
* `MockTheta.LerchSums.betaFn` — Definition `p1:def:beta`.
* `MockTheta.LerchSums.errE_eq_sgn_beta` — Lemma `p1:lem:E-beta` (Zwegers 1.7).
* `MockTheta.LerchSums.correctionR` — Definition `p1:def:R`.
* `MockTheta.LerchSums.correctionR_summable`, `MockTheta.LerchSums.correctionR_contDiffOn`,
  `MockTheta.LerchSums.wirtingerUBar_correctionR`, `MockTheta.LerchSums.wirtingerUBar_correctionR_tau` —
  Lemma `p1:lem:R-conv` (equations `(eq:dRdu)`, `(eq:dRdtau)`).
* `MockTheta.LerchSums.correctionR_add_one`, `MockTheta.LerchSums.correctionR_add_tau`,
  `MockTheta.LerchSums.correctionR_neg` — Proposition `p1:prop:R-ell`.
* `MockTheta.LerchSums.correctionR_tau_add_one`, `MockTheta.LerchSums.correctionR_S` — Proposition
  `p1:prop:R-mod`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.5.1`, `2.5.2`, `2.5.3`,
`2.5.4`, `2.5.5`, `2.5.7`, `2.5.8`, `2.5.9`.

Derivatives in `ū` and `τ̄` are the Wirtinger derivative `wirtingerUBar` of
`MockTheta.Kernel.Wirtinger` (Remark `p1:rem:wirtinger`). The sum over `ν ∈ 1/2 + ℤ` is indexed by
`n : ℤ`, `ν = n + 1/2`, so `(-1)^{ν - 1/2} = (-1)ⁿ`.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate ContDiff

/-! ## Row 2.5.1 (`p1:def:E`) -/

/-- **Definition 2.5.1** (`p1:def:E`). `E(z) = 2 ∫_0^z e^{-πu²} du`, the integral taken along
the segment `[0, z]`. -/
noncomputable def errE (z : ℂ) : ℂ :=
  2 * ∫ t in (0 : ℝ)..1, cexp (-π * (t * z) ^ 2) * z

/-! ## Row 2.5.2 (`p1:lem:E-basic`) -/

/-- The integrand of `E` and its `z`-derivative. -/
private lemma hasDerivAt_errE_integrand (t : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ ↦ cexp (-π * ((t : ℂ) * z) ^ 2) * z)
      (cexp (-π * ((t : ℂ) * z) ^ 2) * (1 - 2 * π * (t : ℂ) ^ 2 * z ^ 2)) z := by
  have h1 : HasDerivAt (fun z : ℂ ↦ -π * ((t : ℂ) * z) ^ 2) (-π * (2 * ((t : ℂ) * z) * t)) z := by
    have := ((hasDerivAt_id z).const_mul (t : ℂ)).pow 2
    simpa using this.const_mul (-(π : ℂ))
  exact (h1.cexp.mul (hasDerivAt_id' z)).congr_deriv (by ring)

/-- `d/dt [t e^{-π(tz)²}] = e^{-π(tz)²}(1 - 2πt²z²)`. -/
private lemma hasDerivAt_errE_primitive (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * cexp (-π * ((t : ℂ) * z) ^ 2))
      (cexp (-π * ((t : ℂ) * z) ^ 2) * (1 - 2 * π * (t : ℂ) ^ 2 * z ^ 2)) t := by
  have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := hasDerivAt_id t |>.ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ ↦ -π * ((t : ℂ) * z) ^ 2) (-π * (2 * ((t : ℂ) * z) * z)) t := by
    have := (hc.mul_const z).pow 2
    simpa using this.const_mul (-(π : ℂ))
  exact (hc.mul h1.cexp).congr_deriv (by ring)

/-- `E'(z) = 2 e^{-πz²}`. -/
private lemma hasDerivAt_errE (z : ℂ) : HasDerivAt errE (2 * cexp (-π * z ^ 2)) z := by
  have hF'c : Continuous (fun p : ℂ × ℝ ↦
      cexp (-π * ((p.2 : ℂ) * p.1) ^ 2) * (1 - 2 * π * (p.2 : ℂ) ^ 2 * p.1 ^ 2)) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'c.continuousOn
  have hFc : ∀ x : ℂ, Continuous (fun t : ℝ ↦ cexp (-π * ((t : ℂ) * x) ^ 2) * x) :=
    fun x ↦ ((continuous_const.mul ((continuous_ofReal.mul continuous_const).pow 2)).cexp).mul
      continuous_const
  have hF'z : Continuous (fun t : ℝ ↦
      cexp (-π * ((t : ℂ) * z) ^ 2) * (1 - 2 * π * (t : ℂ) ^ 2 * z ^ 2)) :=
    ((continuous_const.mul ((continuous_ofReal.mul continuous_const).pow 2)).cexp).mul
      (continuous_const.sub ((continuous_const.mul (continuous_ofReal.pow 2)).mul continuous_const))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun x (t : ℝ) ↦ cexp (-π * ((t : ℂ) * x) ^ 2) * x)
    (F' := fun x (t : ℝ) ↦ cexp (-π * ((t : ℂ) * x) ^ 2) * (1 - 2 * π * (t : ℂ) ^ 2 * x ^ 2))
    (x₀ := z) (bound := fun _ ↦ C) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x ↦ (hFc x).aestronglyMeasurable)
    ((hFc z).intervalIntegrable 0 1) hF'z.aestronglyMeasurable
    (Eventually.of_forall fun t ht x hx ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ ↦ hasDerivAt_errE_integrand t x)
  have hftc : ∫ t in (0 : ℝ)..1,
      cexp (-π * ((t : ℂ) * z) ^ 2) * (1 - 2 * π * (t : ℂ) ^ 2 * z ^ 2) = cexp (-π * z ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_errE_primitive z t)
      (hF'z.intervalIntegrable 0 1)]
    simp
  have := key.2.const_mul 2
  rw [hftc] at this
  exact this

private lemma errE_neg' (z : ℂ) : errE (-z) = -errE z := by
  unfold errE
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show ((t : ℂ) * -z) ^ 2 = ((t : ℂ) * z) ^ 2 by ring]; ring

/-- For real `t ≠ 0`, `E(t) = 2 ∫_0^t e^{-πu²} du`. -/
private lemma errE_ofReal_eq {t : ℝ} (ht : t ≠ 0) :
    errE t = ((2 * ∫ u in (0 : ℝ)..t, Real.exp (-π * u ^ 2) : ℝ) : ℂ) := by
  unfold errE
  have hpt : ∀ s : ℝ, cexp (-π * ((s : ℂ) * (t : ℂ)) ^ 2) * (t : ℂ) =
      (t : ℂ) * ((Real.exp (-π * (t * s) ^ 2) : ℝ) : ℂ) := by
    intro s; push_cast; ring_nf
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp (-π * u ^ 2)) ht]
  simp only [mul_zero, mul_one, smul_eq_mul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp

private lemma tendsto_integral_gauss :
    Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Real.exp (-π * u ^ 2)) atTop (𝓝 (1 / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn tendsto_id
  rw [integral_gaussian_Ioi, div_self Real.pi_ne_zero, Real.sqrt_one] at h
  exact h

/-- **Lemma 2.5.2** (`p1:lem:E-basic`). `E` is entire. -/
theorem errE_differentiable : Differentiable ℂ errE := by
  exact fun z ↦ (hasDerivAt_errE z).differentiableAt

/-- Lemma 2.5.2: `E` is odd. -/
theorem errE_neg (z : ℂ) : errE (-z) = -errE z := by
  unfold errE
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show ((t : ℂ) * -z) ^ 2 = ((t : ℂ) * z) ^ 2 by ring]; ring

/-- Lemma 2.5.2: the two expressions of Definition 2.5.1 agree,
`E(z) = Σ_{n ≥ 0} (-π)ⁿ z^{2n+1} / (n! (n + 1/2))`. -/
theorem errE_eq_tsum (z : ℂ) :
    errE z = ∑' n : ℕ, (-π : ℂ) ^ n * z ^ (2 * n + 1) / (n.factorial * ((n : ℂ) + 1 / 2)) := by
  -- termwise integration of the exponential series
  let f : ℕ → C(ℝ, ℂ) := fun n ↦
    ⟨fun s ↦ (-π : ℂ) ^ n * z ^ (2 * n + 1) / n.factorial * (s : ℂ) ^ (2 * n),
      by fun_prop⟩
  have hpt : ∀ s : ℝ, cexp (-π * ((s : ℂ) * z) ^ 2) * z = ∑' n, f n s := by
    intro s
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [f, ContinuousMap.coe_mk]
    ring
  have hsum : Summable fun n : ℕ ↦
      ‖(f n).restrict (⟨uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (π * ‖z‖ ^ 2)).mul_right ‖z‖)
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun ⟨s, hs⟩ ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
    simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    have hs1 : |s| ^ (2 * n) ≤ 1 := pow_le_one₀ (abs_nonneg _)
      (by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2])
    rw [pow_succ, mul_pow, pow_mul]
    have : 0 ≤ π ^ n * ((‖z‖ ^ 2) ^ n * ‖z‖) / (n.factorial : ℝ) := by positivity
    calc π ^ n * ((‖z‖ ^ 2) ^ n * ‖z‖) / (n.factorial : ℝ) * |s| ^ (2 * n)
        ≤ π ^ n * ((‖z‖ ^ 2) ^ n * ‖z‖) / (n.factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hs1 this
      _ = _ := by ring
  unfold errE
  rw [intervalIntegral.integral_congr (fun s _ ↦ hpt s),
    ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [f, ContinuousMap.coe_mk]
  rw [intervalIntegral.integral_const_mul]
  have hpow : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (2 * n) = 1 / (2 * n + 1) := by
    have := intervalIntegral.integral_ofReal (a := 0) (b := 1) (μ := volume)
      (f := fun s : ℝ ↦ s ^ (2 * n))
    push_cast at this
    rw [this, integral_pow]
    push_cast; simp
  rw [hpow]
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have h3 : ((n : ℂ) + 1 / 2) ≠ 0 := by
    intro h; apply h2; linear_combination 2 * h
  field_simp

/-- Lemma 2.5.2: `E'(z) = 2e^{-πz²}`. -/
theorem deriv_errE (z : ℂ) : deriv errE z = 2 * cexp (-π * z ^ 2) := by
  exact (hasDerivAt_errE z).deriv

/-- Lemma 2.5.2: `E(t) → 1` as `t → +∞`, `t` real. -/
theorem errE_tendsto_atTop : Tendsto (fun t : ℝ ↦ errE t) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_integral_gauss.const_mul 2)
  rw [show ((2 * (1 / 2) : ℝ) : ℂ) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (errE_ofReal_eq ht.ne').symm

/-- Lemma 2.5.2: `E(t) → -1` as `t → -∞`, `t` real. -/
theorem errE_tendsto_atBot : Tendsto (fun t : ℝ ↦ errE t) atBot (𝓝 (-1)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_integral_gauss.const_mul 2)
  rw [show ((2 * (1 / 2) : ℝ) : ℂ) = 1 by norm_num] at h
  have h2 := (h.comp tendsto_neg_atBot_atTop).neg
  refine h2.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  simp only [Function.comp_apply]
  rw [← errE_ofReal_eq (by linarith : -t ≠ 0), Complex.ofReal_neg, errE_neg', neg_neg]

/-! ## Row 2.5.3 (`p1:def:beta`) -/

/-- **Definition 2.5.3** (`p1:def:beta`). For `x ≥ 0`, `β(x) = ∫_x^∞ u^{-1/2} e^{-πu} du`. -/
noncomputable def betaFn (x : ℝ) : ℝ :=
  ∫ u in Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)

/-! ## Row 2.5.4 (`p1:lem:E-beta`) -/

/-- On `x > 0`: `2x · (x²)^{-1/2} e^{-πx²} = 2e^{-πx²}`. -/
private lemma betaFn_subst_eq {x : ℝ} (hx : 0 < x) :
    (2 * x ^ ((2 : ℝ) - 1)) • ((x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * x ^ (2 : ℝ))) =
      2 * Real.exp (-π * x ^ 2) := by
  have h1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
  have h2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  have h3 : (x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
    rw [← Real.rpow_mul hx.le]; norm_num; exact Real.rpow_neg_one x
  rw [h1, h3, h2, smul_eq_mul]
  field_simp

/-- `β(t²) = 2 ∫_t^∞ e^{-πw²} dw` for `t ≥ 0`. -/
private lemma betaFn_sq {t : ℝ} (ht : 0 ≤ t) :
    betaFn (t ^ 2) = 2 * ∫ w in Ioi t, Real.exp (-π * w ^ 2) := by
  unfold betaFn
  have h := integral_comp_rpow_Ioi_of_pos' (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u))
    (p := 2) two_pos (c := t ^ 2) (by positivity)
  have hc : (t ^ 2) ^ (2 : ℝ)⁻¹ = t := by
    rw [show (t ^ 2) = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht]; norm_num
  rw [hc] at h
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  exact betaFn_subst_eq (lt_of_le_of_lt ht hx)

/-- `u^{-1/2} e^{-πu}` is integrable on `(0, ∞)`. -/
private lemma integrableOn_betaFn_integrand :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  refine ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul 2).integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  simp only [abs_two]
  exact (betaFn_subst_eq hx).symm

private lemma two_integral_gauss_Ioi : 2 * ∫ w in Ioi (0 : ℝ), Real.exp (-π * w ^ 2) = 1 := by
  rw [integral_gaussian_Ioi, div_self Real.pi_ne_zero, Real.sqrt_one]; norm_num

/-- `2∫_0^t + 2∫_t^∞ = 1` for `t ≥ 0`. -/
private lemma gauss_split {t : ℝ} (ht : 0 ≤ t) :
    2 * (∫ w in (0 : ℝ)..t, Real.exp (-π * w ^ 2)) + 2 * ∫ w in Ioi t, Real.exp (-π * w ^ 2) =
      1 := by
  have hint := (integrable_exp_neg_mul_sq Real.pi_pos)
  rw [← two_integral_gauss_Ioi, ← mul_add, intervalIntegral.integral_of_le ht,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Ioc_union_Ioi_eq_Ioi ht]

/-- `∫_x^∞ f(u) du = ∫_0^∞ f(v + x) dv`. -/
private lemma setIntegral_Ioi_eq_shift (f : ℝ → ℝ) (x : ℝ) :
    ∫ u in Ioi x, f u = ∫ v in Ioi 0, f (v + x) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ x]
  congr 1; funext v
  simp only [indicator, mem_Ioi]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma errE_pos_eq {t : ℝ} (ht : 0 < t) : errE t = ((1 - betaFn (t ^ 2) : ℝ) : ℂ) := by
  rw [errE_ofReal_eq ht.ne', betaFn_sq ht.le]
  have := gauss_split ht.le
  congr 1; linarith

/-- **Lemma 2.5.4** (`p1:lem:E-beta`, Zwegers 1.7). For `z ∈ ℝ`,
`E(z) = sgn(z) (1 - β(z²))`. -/
theorem errE_eq_sgn_beta (z : ℝ) : errE z = ((Real.sign z * (1 - betaFn (z ^ 2)) : ℝ) : ℂ) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have e : errE (z : ℂ) = -errE ((-z : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, errE_neg, neg_neg]
    rw [e, errE_pos_eq (by linarith : 0 < -z), Real.sign_of_neg hz, show (-z) ^ 2 = z ^ 2 by ring]
    push_cast; ring
  · simp [errE]
  · rw [errE_pos_eq hz, Real.sign_of_pos hz, one_mul]

/-- Lemma 2.5.4: `0 ≤ β(x)` for `x ≥ 0`. -/
theorem betaFn_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ betaFn x := by
  unfold betaFn
  refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (hx.trans (le_of_lt hu)) _) (Real.exp_pos _).le

/-- Lemma 2.5.4: `β(x) ≤ e^{-πx}` for `x ≥ 0`. -/
theorem betaFn_le_exp {x : ℝ} (hx : 0 ≤ x) : betaFn x ≤ Real.exp (-π * x) := by
  have h0 : betaFn 0 = 1 := by
    have := betaFn_sq (le_refl (0 : ℝ))
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at this
    rw [this, two_integral_gauss_Ioi]
  unfold betaFn
  rw [setIntegral_Ioi_eq_shift]
  calc ∫ v in Ioi 0, (v + x) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (v + x))
      ≤ ∫ v in Ioi 0, Real.exp (-π * x) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-π * v)) := by
        refine integral_mono_of_nonneg ?_ (integrableOn_betaFn_integrand.const_mul _) ?_
        · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.1 hv]) _) (Real.exp_pos _).le)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv ↦ ?_)
          have hv : 0 < v := hv
          have h1 : (v + x) ^ (-(1 / 2 : ℝ)) ≤ v ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hv (by linarith) (by norm_num)
          have h2 : Real.exp (-π * (v + x)) = Real.exp (-π * x) * Real.exp (-π * v) := by
            rw [← Real.exp_add]; ring_nf
          simp only
          rw [h2]
          nlinarith [Real.exp_pos (-π * x), Real.exp_pos (-π * v),
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos (-π * x)).le
              (Real.exp_pos (-π * v)).le)]
    _ = Real.exp (-π * x) := by
        rw [integral_const_mul]
        have : ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-π * v) = 1 := h0
        rw [this, mul_one]

/-- Lemma 2.5.4: `β(0) = 1`. -/
theorem betaFn_zero : betaFn 0 = 1 := by
  have := betaFn_sq (le_refl (0 : ℝ))
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at this
  rw [this, two_integral_gauss_Ioi]

/-! ## Row 2.5.5 (`p1:def:R`) -/

/-- The term of `R` at `ν = n + 1/2`:
`{sgn(ν) - E((ν + a)√(2y))} (-1)^{ν - 1/2} e^{-πiν²τ - 2πiνu}`, `a = Im u / Im τ`, `y = Im τ`. -/
noncomputable def correctionRTerm (n : ℤ) (u τ : ℂ) : ℂ :=
  ((Real.sign ((n : ℝ) + 1 / 2) : ℂ) -
      errE ((((n : ℝ) + 1 / 2 + coordA u τ) * Real.sqrt (2 * τ.im) : ℝ) : ℂ)) *
    (-1 : ℂ) ^ n *
    cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u)

/-- **Definition 2.5.5** (`p1:def:R`). For `u ∈ ℂ`, `τ ∈ ℍ`, with `y = Im τ`, `a = Im u / Im τ`,
`R(u; τ) = Σ_{ν ∈ 1/2 + ℤ} {sgn(ν) - E((ν + a)√(2y))} (-1)^{ν - 1/2} e^{-πiν²τ - 2πiνu}`. -/
noncomputable def correctionR (u τ : ℂ) : ℂ :=
  ∑' n : ℤ, correctionRTerm n u τ

/-! ## Row 2.5.7: auxiliary lemmas (Steps 1–4 of the proof of `p1:lem:R-conv`) -/

section Generic
open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- From an eventual summable bound and a bound for each index, a summable bound for all. -/
private lemma summable_bound_of_eventually {α : Type*} {a : ℤ → α → ℝ} {v : ℤ → ℝ} (hv : Summable v)
    (hev : ∀ᶠ n in cofinite, ∀ x, a n x ≤ v n) (hC : ∀ n, ∃ C, ∀ x, a n x ≤ C) :
    ∃ w : ℤ → ℝ, Summable w ∧ ∀ n x, a n x ≤ w n := by
  choose C hC using hC
  set S := (eventually_cofinite.1 hev).toFinset
  refine ⟨fun n ↦ |v n| + if n ∈ S then |C n| else 0, hv.abs.add ?_, fun n x ↦ ?_⟩
  · exact summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn]
  · by_cases hn : n ∈ S
    · simp only [hn, ite_true]
      linarith [hC n x, le_abs_self (C n), abs_nonneg (v n)]
    · simp only [hn, ite_false, add_zero]
      have : ∀ x, a n x ≤ v n := by
        by_contra h; exact hn (by simpa [S] using h)
      exact (this x).trans (le_abs_self _)

/-- Cutoff of a locally-bounded family of smooth functions. -/
private lemma exists_cutoff_family {U : Set E} (hU : IsOpen U) (f : ℤ → E → F)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, ∃ v : ℤ → ℝ, Summable v ∧
      ∀ᶠ n in cofinite, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f n) U x‖ ≤ v n)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ρ > 0, ∃ g : ℤ → E → F, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, ∀ x ∈ ball x₀ ρ, g n x = f n x) ∧
      ∀ k : ℕ, ∃ v : ℤ → ℝ, Summable v ∧ ∀ n x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ v n := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχs : tsupport χ = closedBall x₀ r := χ.tsupport_eq
  have hK : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hzero : ∀ (n : ℤ) x, x ∉ closedBall x₀ r →
      (fun y ↦ χ y • f n y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro n x hx
    have hx' : x ∉ tsupport χ := hχs ▸ hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
    simp [hy]
  have hgs : ∀ n, ContDiff ℝ ∞ (fun x ↦ χ x • f n x) := by
    intro n
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul ((hf n).contDiffAt (hU.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero n x fun h ↦ hx (hrU h))
  refine ⟨r / 2, half_pos hr, fun n x ↦ χ x • f n x, hgs, ?_, ?_⟩
  · intro n x hx
    have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [this]
  · intro k
    have hCχ : ∀ i : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ C := fun i ↦
      ((χ.contDiff (n := i)).continuous_iteratedFDeriv').bounded_above_of_compact_support
        (χ.hasCompactSupport.iteratedFDeriv i)
    choose Cχ hCχ using hCχ
    have hb' := fun i ↦ hb (closedBall x₀ r) hrU hK i
    choose v hvs hv using hb'
    have hev : ∀ᶠ n in cofinite, ∀ i ∈ Finset.range (k + 1), ∀ x ∈ closedBall x₀ r,
        ‖iteratedFDerivWithin ℝ i (f n) U x‖ ≤ v i n :=
      (Finset.eventually_all _).2 fun i _ ↦ hv i
    refine summable_bound_of_eventually
      (v := fun n ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cχ i * v (k - i) n)
      (summable_sum fun i _ ↦ (hvs (k - i)).mul_left _) ?_ fun n ↦ ?_
    · filter_upwards [hev] with n hn x
      by_cases hx : x ∈ closedBall x₀ r
      · have hxU := hrU hx
        rw [← iteratedFDerivWithin_of_isOpen k hU hxU]
        refine (norm_iteratedFDerivWithin_smul_le χ.contDiff.contDiffOn (hf n) hU.uniqueDiffOn
          hxU (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [iteratedFDerivWithin_of_isOpen i hU hxU]
        have h1 := hCχ i x
        have h2 := hn (k - i) (Finset.mem_range.2 (by omega)) x hx
        have hc : (0 : ℝ) ≤ k.choose i := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
          (mul_nonneg hc ((norm_nonneg _).trans h1))
      · rw [((hzero n x hx).iteratedFDeriv ℝ k).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ k (fun _ : E ↦ (0 : F)) x = 0 := by
          exact congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := F) (n := k)) x
        rw [h0, norm_zero]
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have h1 := hCχ i x₀
        have h2 := hn (k - i) (Finset.mem_range.2 (by simp at hi; omega)) x₀
          (mem_closedBall_self hr.le)
        exact mul_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans h1))
          ((norm_nonneg _).trans h2)
    · exact ((hgs n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((χ.hasCompactSupport.smul_right).iteratedFDeriv k)

/-- A series of smooth functions on an open set with local summable bounds on all derivatives is
smooth there, with termwise first derivative. -/
private lemma contDiffOn_tsum_of_local [CompleteSpace F] {U : Set E} (hU : IsOpen U) (f : ℤ → E → F)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, ∃ v : ℤ → ℝ, Summable v ∧
      ∀ᶠ n in cofinite, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k (f n) U x‖ ≤ v n) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑' n, f n x) U ∧
      ∀ x ∈ U, Summable (fun n ↦ fderiv ℝ (f n) x) ∧
        HasFDerivAt (fun x ↦ ∑' n, f n x) (∑' n, fderiv ℝ (f n) x) x := by
  have key : ∀ x₀ ∈ U, ContDiffAt ℝ ∞ (fun x ↦ ∑' n, f n x) x₀ ∧
      Summable (fun n ↦ fderiv ℝ (f n) x₀) ∧
        HasFDerivAt (fun x ↦ ∑' n, f n x) (∑' n, fderiv ℝ (f n) x₀) x₀ := by
    intro x₀ hx₀
    obtain ⟨ρ, hρ, g, hg, hgf, hgb⟩ := exists_cutoff_family hU f hf hb hx₀
    choose v hvs hv using hgb
    have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
    have heq : (fun x ↦ ∑' n, g n x) =ᶠ[𝓝 x₀] fun x ↦ ∑' n, f n x := by
      filter_upwards [hball] with x hx
      exact tsum_congr fun n ↦ hgf n x hx
    have hfg : ∀ n, fderiv ℝ (g n) x₀ = fderiv ℝ (f n) x₀ := fun n ↦ by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hball] with x hx using hgf n x hx
    have hcd : ContDiff ℝ ∞ (fun x ↦ ∑' n, g n x) :=
      contDiff_tsum hg (fun k _ ↦ hvs k) fun k n x _ ↦ hv k n x
    have hd1 : ∀ n x, ‖fderiv ℝ (g n) x‖ ≤ v 1 n := fun n x ↦ by
      simpa [norm_iteratedFDeriv_one] using hv 1 n x
    have hs0 : Summable fun n ↦ g n x₀ := by
      refine Summable.of_norm_bounded (hvs 0) fun n ↦ ?_
      simpa [norm_iteratedFDeriv_zero] using hv 0 n x₀
    have hfd := hasFDerivAt_tsum (hvs 1) (fun n x ↦ ((hg n).differentiable
      (by simp)).differentiableAt.hasFDerivAt) hd1 hs0 x₀
    refine ⟨hcd.contDiffAt.congr_of_eventuallyEq heq.symm, ?_, ?_⟩
    · simp_rw [← hfg]
      exact Summable.of_norm_bounded (hvs 1) fun n ↦ hd1 n x₀
    · simp_rw [← hfg]
      exact hfd.congr_of_eventuallyEq heq.symm
  exact ⟨fun x hx ↦ (key x hx).1.contDiffWithinAt, fun x hx ↦ (key x hx).2⟩

end Generic

/-- `(1 + x)^N e^{-δx²} ≤ N! e^{1 + 1/δ} e^{-x}` for `x ≥ 0`. -/
private lemma poly_mul_gauss_le_exp {δ : ℝ} (hδ : 0 < δ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ N * Real.exp (-δ * x ^ 2) ≤
      N.factorial * Real.exp (1 + 1 / δ) * Real.exp (-x) := by
  have h1 : (1 + x) ^ N ≤ N.factorial * Real.exp (1 + x) := by
    have := Real.pow_div_factorial_le_exp (1 + x) (by linarith : 0 ≤ 1 + x) N
    have hf : (0 : ℝ) < N.factorial := by positivity
    rw [div_le_iff₀ hf] at this; linarith
  have h2 : 1 + x + -δ * x ^ 2 ≤ 1 + 1 / δ + -x := by
    have : 0 ≤ δ * (x - 1 / δ) ^ 2 := by positivity
    have e : δ * (x - 1 / δ) ^ 2 = δ * x ^ 2 - 2 * x + 1 / δ := by field_simp; ring
    linarith
  calc (1 + x) ^ N * Real.exp (-δ * x ^ 2)
      ≤ N.factorial * Real.exp (1 + x) * Real.exp (-δ * x ^ 2) := by gcongr
    _ = N.factorial * Real.exp (1 + x + -δ * x ^ 2) := by rw [Real.exp_add (1 + x)]; ring
    _ ≤ N.factorial * Real.exp (1 + 1 / δ + -x) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- `Σ_{n ∈ ℤ} (1 + |n + 1/2|)^N e^{-δ (n + 1/2)²} < ∞`. -/
private lemma summable_poly_gauss {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ) + 1 / 2|) ^ N * Real.exp (-δ * ((n : ℝ) + 1 / 2) ^ 2) := by
  have hexp : Summable fun n : ℤ ↦ Real.exp (-|(n : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using Real.summable_exp_neg_nat
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((hexp.mul_left (N.factorial * Real.exp (1 + 1 / δ) * Real.exp (1 / 2))))
  have h := poly_mul_gauss_le_exp hδ N (abs_nonneg ((n : ℝ) + 1 / 2))
  rw [sq_abs] at h
  refine h.trans ?_
  have : Real.exp (-|(n : ℝ) + 1 / 2|) ≤ Real.exp (1 / 2) * Real.exp (-|(n : ℝ)|) := by
    rw [← Real.exp_add]; gcongr
    have := abs_sub_abs_le_abs_sub (n : ℝ) (-(1/2))
    have h2 : |(n:ℝ) - -(1/2)| = |(n : ℝ) + 1 / 2| := by ring_nf
    rw [h2] at this; norm_num at this ⊢; linarith
  calc _ ≤ (N.factorial * Real.exp (1 + 1 / δ)) * (Real.exp (1 / 2) * Real.exp (-|(n : ℝ)|)) := by
        gcongr
    _ = _ := by ring


private lemma norm_correctionR_exp (n : ℤ) (u τ : ℂ) :
    ‖cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u)‖ =
      Real.exp (π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im + 2 * π * ((n : ℝ) + 1 / 2) * u.im) := by
  rw [Complex.norm_exp]
  congr 1
  have : ((n : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  simp only [sub_re, mul_re, neg_re, ofReal_re, I_re, ofReal_im, I_im, neg_im, mul_im, pow_two, re_ofNat, im_ofNat]
  ring

/-- `|E(t)| ≤ 1` for real `t`. -/
private lemma norm_errE_ofReal_le (t : ℝ) : ‖errE t‖ ≤ 1 := by
  rw [errE_eq_sgn_beta, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h0 := betaFn_nonneg (sq_nonneg t)
  have h1 := (betaFn_le_exp (sq_nonneg t)).trans (Real.exp_le_one_iff.2
    (by nlinarith [Real.pi_pos, sq_nonneg t]))
  have hs : |Real.sign t| ≤ 1 := by
    rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
  calc |Real.sign t| * |1 - betaFn (t ^ 2)| ≤ 1 * 1 := by
        gcongr; rw [abs_le]; constructor <;> linarith
    _ = 1 := by ring

/-- Same-sign case: `|sgn ν - E((ν + a)√(2y))| = β(2(ν + a)²y) ≤ e^{-2π(ν + a)²y}`. -/
private lemma norm_sgn_sub_errE_le {ν s y : ℝ} (hy : 0 < y) (hνs : 0 < ν * s) :
    ‖((Real.sign ν : ℝ) : ℂ) - errE ((s * Real.sqrt (2 * y) : ℝ) : ℂ)‖ ≤
      Real.exp (-2 * π * s ^ 2 * y) := by
  have hq : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.2 (by linarith)
  have hsign : Real.sign (s * Real.sqrt (2 * y)) = Real.sign ν := by
    rcases lt_or_gt_of_ne (show ν ≠ 0 by rintro rfl; simp at hνs) with hν | hν
    · have hs : s < 0 := by nlinarith
      rw [Real.sign_of_neg hν, Real.sign_of_neg (mul_neg_of_neg_of_pos hs hq)]
    · have hs : 0 < s := by nlinarith
      rw [Real.sign_of_pos hν, Real.sign_of_pos (mul_pos hs hq)]
  have hsq : (s * Real.sqrt (2 * y)) ^ 2 = 2 * s ^ 2 * y := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [errE_eq_sgn_beta, hsign, hsq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hν1 : |Real.sign ν| = 1 := by
    rcases lt_or_gt_of_ne (show ν ≠ 0 by rintro rfl; simp at hνs) with hν | hν
    · simp [Real.sign_of_neg hν]
    · simp [Real.sign_of_pos hν]
  have hx : 0 ≤ 2 * s ^ 2 * y := by positivity
  rw [show Real.sign ν - Real.sign ν * (1 - betaFn (2 * s ^ 2 * y)) =
    Real.sign ν * betaFn (2 * s ^ 2 * y) by ring, abs_mul, hν1, one_mul,
    abs_of_nonneg (betaFn_nonneg hx)]
  refine (betaFn_le_exp hx).trans (le_of_eq ?_)
  ring_nf

private lemma correctionRTerm_eq (n : ℤ) (u τ : ℂ) :
    correctionRTerm n u τ =
      (((Real.sign ((n : ℝ) + 1 / 2) : ℝ) : ℂ) -
        errE (((((n : ℝ) + 1 / 2 + coordA u τ) * Real.sqrt (2 * τ.im)) : ℝ) : ℂ)) * (-1 : ℂ) ^ n *
      cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) := rfl

/-- Step 1 of Lemma 2.5.7, same-sign case:
`|T_ν| ≤ e^{-πy((ν + a)² + a²)}` when `ν(ν + a) > 0`. -/
private lemma norm_correctionRTerm_le_exp (n : ℤ) {u τ : ℂ} (hy : 0 < τ.im)
    (h : 0 < ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2 + coordA u τ)) :
    ‖correctionRTerm n u τ‖ ≤
      Real.exp (-π * τ.im * (((n : ℝ) + 1 / 2 + coordA u τ) ^ 2 + coordA u τ ^ 2)) := by
  rw [correctionRTerm_eq, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_correctionR_exp]
  have hG := norm_sgn_sub_errE_le hy h
  have him : u.im = coordA u τ * τ.im := by unfold coordA; field_simp
  calc _ ≤ Real.exp (-2 * π * ((n : ℝ) + 1 / 2 + coordA u τ) ^ 2 * τ.im) *
        Real.exp (π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im + 2 * π * ((n : ℝ) + 1 / 2) * u.im) := by
        gcongr
    _ = _ := by rw [← Real.exp_add, him]; congr 1; ring

/-- Step 1 of Lemma 2.5.7: `|T_ν| ≤ 2` everywhere on `ℂ × ℍ`. -/
private lemma norm_correctionRTerm_le_two (n : ℤ) {u τ : ℂ} (hy : 0 < τ.im) :
    ‖correctionRTerm n u τ‖ ≤ 2 := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set a := coordA u τ
  by_cases h : 0 < ν * (ν + a)
  · refine (norm_correctionRTerm_le_exp n hy h).trans ?_
    refine (Real.exp_le_one_iff.2 ?_).trans (by norm_num)
    rw [neg_mul, neg_mul, neg_nonpos]; positivity
  · push Not at h
    rw [correctionRTerm_eq, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
      norm_correctionR_exp]
    have him : u.im = a * τ.im := by simp only [a]; unfold coordA; field_simp
    have hG : ‖((Real.sign ν : ℝ) : ℂ) - errE ((((ν + a) * Real.sqrt (2 * τ.im)) : ℝ) : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖((Real.sign ν : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        rcases Real.sign_apply_eq ν with h | h | h <;> simp [h]
      linarith [norm_errE_ofReal_le ((ν + a) * Real.sqrt (2 * τ.im))]
    have hE : Real.exp (π * ν ^ 2 * τ.im + 2 * π * ν * u.im) ≤ 1 := by
      rw [Real.exp_le_one_iff, him]
      have : π * ν ^ 2 * τ.im + 2 * π * ν * (a * τ.im) = π * τ.im * (2 * (ν * (ν + a)) - ν ^ 2) := by
        ring
      rw [this]
      have : 2 * (ν * (ν + a)) - ν ^ 2 ≤ 0 := by nlinarith [sq_nonneg ν]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    exact (mul_le_mul hG hE (by positivity) (by norm_num)).trans (by norm_num)


/-- All but finitely many `ν = n + 1/2` satisfy `C ≤ |ν|`. -/
private lemma eventually_le_abs_half (C : ℝ) :
    ∀ᶠ n : ℤ in cofinite, C ≤ |(n : ℝ) + 1 / 2| := by
  refine eventually_cofinite.2 ((Set.finite_Icc (-⌈C⌉ - 1) ⌈C⌉).subset fun n hn ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le, abs_lt] at hn
  have h1 : (n : ℝ) ≤ ⌈C⌉ := by linarith [Int.le_ceil C]
  have h2 : ((-⌈C⌉ - 1 : ℤ) : ℝ) ≤ n := by push_cast; linarith [Int.le_ceil C]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

/-- For `|a| < c ≤ |ν|/2`: `ν(ν + a) > 0` and `(ν + a)² ≥ ν²/4`. -/
private lemma large_nu {ν a c : ℝ} (ha : |a| < c) (hν : 2 * c ≤ |ν|) :
    0 < ν * (ν + a) ∧ ν ^ 2 / 4 ≤ (ν + a) ^ 2 := by
  have hc : 0 < c := (abs_nonneg a).trans_lt ha
  rcases le_or_gt 0 ν with h | h
  · rw [abs_of_nonneg h] at hν
    have := (abs_lt.1 ha)
    constructor <;> nlinarith
  · rw [abs_of_neg h] at hν
    have := (abs_lt.1 ha)
    constructor <;> nlinarith

/-- The tail bound of Step 1: for `|a| < c`, `y > ε` and `|ν| ≥ 2c`,
`|T_ν| ≤ e^{-(πε/4)ν²}`. -/
private lemma norm_correctionRTerm_le_tail {c ε : ℝ} (hε : 0 < ε) (n : ℤ) {u τ : ℂ}
    (ha : |coordA u τ| < c) (hy : ε < τ.im) (hn : 2 * c ≤ |(n : ℝ) + 1 / 2|) :
    ‖correctionRTerm n u τ‖ ≤ Real.exp (-(π * ε / 4) * ((n : ℝ) + 1 / 2) ^ 2) := by
  obtain ⟨h1, h2⟩ := large_nu ha hn
  refine (norm_correctionRTerm_le_exp n (hε.trans hy) h1).trans (Real.exp_le_exp.2 ?_)
  have hy' : 0 < τ.im := hε.trans hy
  have := sq_nonneg (coordA u τ)
  have h3 : ε * (((n : ℝ) + 1 / 2) ^ 2 / 4) ≤ τ.im * (((n : ℝ) + 1 / 2 + coordA u τ) ^ 2 +
      coordA u τ ^ 2) := by
    calc ε * (((n : ℝ) + 1 / 2) ^ 2 / 4) ≤ τ.im * (((n : ℝ) + 1 / 2 + coordA u τ) ^ 2) := by
          gcongr
      _ ≤ _ := by nlinarith
  nlinarith [Real.pi_pos]





/-- `‖D^j (exp ∘ L)‖ ≤ |exp(L p)| ‖L‖^j` for an `ℝ`-linear `L`. -/
private lemma norm_iteratedFDeriv_cexp_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℂ) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j (fun p ↦ cexp (L p)) p‖ ≤ ‖cexp (L p)‖ * ‖L‖ ^ j := by
  have hexp : ContDiff ℝ ∞ (cexp : ℂ → ℂ) := (Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ
  rw [show (fun p ↦ cexp (L p)) = cexp ∘ L from rfl,
    L.iteratedFDeriv_comp_right hexp p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  rw [← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) (𝕜' := ℂ)
    (Complex.contDiff_exp (n := j)).contDiffAt]
  simp only [Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  rfl

/-- The derivatives of the Gaussian: `(d/dt)^m [c e^{-πt²}] = c P_m(t) e^{-πt²}`. -/
private lemma iteratedDeriv_gauss (m : ℕ) : ∃ P : Polynomial ℝ, ∀ c : ℂ,
    iteratedDeriv m (fun t : ℝ ↦ c * cexp (-π * (t : ℂ) ^ 2)) =
      fun t ↦ c * ((P.eval t : ℝ) : ℂ) * cexp (-π * (t : ℂ) ^ 2) := by
  induction m with
  | zero => exact ⟨1, fun c ↦ by funext t; simp⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - Polynomial.C (2 * π) * Polynomial.X * P, fun c ↦ ?_⟩
    rw [iteratedDeriv_succ, hP c]
    funext t
    have h1 : HasDerivAt (fun t : ℝ ↦ ((P.eval t : ℝ) : ℂ)) (((Polynomial.derivative P).eval t : ℝ) : ℂ) t :=
      (P.hasDerivAt t).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ ↦ cexp (-π * (t : ℂ) ^ 2))
        (cexp (-π * (t : ℂ) ^ 2) * (-π * (2 * (t : ℂ)))) t := by
      have := ((hasDerivAt_id t).ofReal_comp.pow 2).const_mul (-(π : ℂ))
      simpa using this.cexp
    have h3 : HasDerivAt (fun t : ℝ ↦ c * ((P.eval t : ℝ) : ℂ) * cexp (-π * (t : ℂ) ^ 2))
        (c * (((Polynomial.derivative P).eval t : ℝ) : ℂ) * cexp (-π * (t : ℂ) ^ 2) +
          c * ((P.eval t : ℝ) : ℂ) * (cexp (-π * (t : ℂ) ^ 2) * (-π * (2 * (t : ℂ))))) t :=
      (h1.const_mul c).mul h2
    rw [h3.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring

/-- A polynomial is bounded by `C (1 + |t|)^d`. -/
private lemma abs_eval_le (P : Polynomial ℝ) (t : ℝ) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
      (1 + |t|) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  gcongr
  calc |t| ^ i ≤ (1 + |t|) ^ i := by gcongr; linarith
    _ ≤ (1 + |t|) ^ P.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi'


/-- The factor `t ↦ (sgn ν - E(t)) σ` of the summand of `R`. -/
private noncomputable def factorH (ν : ℝ) (σ : ℂ) (t : ℝ) : ℂ :=
  (((Real.sign ν : ℝ) : ℂ) - errE (t : ℂ)) * σ

private lemma contDiff_errE_ofReal : ContDiff ℝ ∞ (fun t : ℝ ↦ errE (t : ℂ)) :=
  ((errE_differentiable.contDiff (n := ∞)).restrict_scalars ℝ).comp ofRealCLM.contDiff

private lemma contDiff_factorH (ν : ℝ) (σ : ℂ) : ContDiff ℝ ∞ (factorH ν σ) :=
  (contDiff_const.sub contDiff_errE_ofReal).mul contDiff_const

private lemma deriv_factorH (ν : ℝ) (σ : ℂ) :
    deriv (factorH ν σ) = fun t : ℝ ↦ (-2 * σ) * cexp (-π * (t : ℂ) ^ 2) := by
  funext t
  have h : HasDerivAt (fun t : ℝ ↦ errE (t : ℂ)) (2 * cexp (-π * (t : ℂ) ^ 2)) t := by
    have := (errE_differentiable (t : ℂ)).hasDerivAt
    rw [deriv_errE] at this
    exact this.comp_ofReal
  have h2 : HasDerivAt (factorH ν σ) ((0 - 2 * cexp (-π * (t : ℂ) ^ 2)) * σ) t :=
    ((hasDerivAt_const t _).sub h).mul_const σ
  rw [h2.deriv]; ring

private lemma norm_cexp_gauss (t : ℝ) : ‖cexp (-π * (t : ℂ) ^ 2)‖ = Real.exp (-π * t ^ 2) := by
  rw [show -π * (t : ℂ) ^ 2 = ((-π * t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

/-- Bounds for the derivatives of `factorH`, in the same-sign case `νt > 0`. -/
private lemma factorH_bound (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∃ D : ℕ, ∀ (ν : ℝ) (σ : ℂ), ‖σ‖ = 1 →
    ∀ t : ℝ, 0 < ν * t → ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (factorH ν σ) t‖ ≤ C * (1 + |t|) ^ D * Real.exp (-π * t ^ 2) := by
  choose P hP using iteratedDeriv_gauss
  set S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range ((P m).natDegree + 1), |(P m).coeff j|
  have hS : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨1 + ∑ m ∈ Finset.range k, 2 * S m, ?_, ∑ m ∈ Finset.range k, (P m).natDegree,
    fun ν σ hσ t ht i hi ↦ ?_⟩
  · have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range k) ↦ mul_nonneg zero_le_two (hS m)
    linarith
  have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hsum : 0 ≤ ∑ m ∈ Finset.range k, 2 * S m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg zero_le_two (hS m)
  have hpow : 1 ≤ (1 + |t|) ^ (∑ m ∈ Finset.range k, (P m).natDegree) := one_le_pow₀ h1t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases i with _ | m
  · -- order 0
    simp only [iteratedDeriv_zero, factorH, norm_mul, hσ, mul_one]
    have h := norm_sgn_sub_errE_le (s := t) (y := 1 / 2) (by norm_num) ht
    rw [show Real.sqrt (2 * (1 / 2)) = 1 by norm_num, mul_one] at h
    refine h.trans ?_
    rw [show -2 * π * t ^ 2 * (1 / 2) = -π * t ^ 2 by ring]
    calc Real.exp (-π * t ^ 2) = 1 * 1 * Real.exp (-π * t ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [iteratedDeriv_succ', deriv_factorH, hP m (-2 * σ)]
    have hm : m ∈ Finset.range k := Finset.mem_range.2 (by omega)
    rw [norm_mul, norm_mul, norm_cexp_gauss, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      hσ, mul_one]
    have hb := abs_eval_le (P m) t
    have hdeg : (1 + |t|) ^ (P m).natDegree ≤
        (1 + |t|) ^ (∑ m ∈ Finset.range k, (P m).natDegree) :=
      pow_le_pow_right₀ h1t (Finset.single_le_sum (f := fun m ↦ (P m).natDegree)
        (fun _ _ ↦ Nat.zero_le _) hm)
    have hSm : 2 * S m ≤ 1 + ∑ m ∈ Finset.range k, 2 * S m := by
      have := Finset.single_le_sum (fun m _ ↦ mul_nonneg zero_le_two (hS m)) hm
      linarith
    have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [h2]
    calc 2 * |(P m).eval t| * Real.exp (-π * t ^ 2)
        ≤ 2 * (S m * (1 + |t|) ^ (P m).natDegree) * Real.exp (-π * t ^ 2) := by gcongr
      _ = (2 * S m) * (1 + |t|) ^ (P m).natDegree * Real.exp (-π * t ^ 2) := by ring
      _ ≤ _ := by gcongr



/-! ### Smoothness of the summands -/

/-- The open set `ℂ × ℍ`. -/
private def setUH : Set (ℂ × ℂ) := {p | 0 < p.2.im}

private lemma isOpen_setUH : IsOpen setUH :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)

private lemma contDiff_im2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.2.im) :=
  Complex.imCLM.contDiff.comp contDiff_snd

private lemma contDiff_im1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1.im) :=
  Complex.imCLM.contDiff.comp contDiff_fst

/-- `w₁ = √(2y)`. -/
private noncomputable def wOne (p : ℂ × ℂ) : ℝ := Real.sqrt (2 * p.2.im)

/-- `w₂ = a √(2y)`. -/
private noncomputable def wTwo (p : ℂ × ℂ) : ℝ := p.1.im / p.2.im * Real.sqrt (2 * p.2.im)

/-- The argument of `E` in the summand: `(ν + a)√(2y)`. -/
private noncomputable def gArg (ν : ℝ) (p : ℂ × ℂ) : ℝ := (ν + p.1.im / p.2.im) * Real.sqrt (2 * p.2.im)

private lemma gArg_eq (ν : ℝ) : gArg ν = fun p ↦ ν • wOne p + wTwo p := by
  funext p; simp only [gArg, wOne, wTwo, smul_eq_mul]; ring

private lemma contDiffOn_wOne : ContDiffOn ℝ ∞ wOne setUH :=
  ((contDiff_const.mul contDiff_im2).contDiffOn).sqrt fun p hp ↦ by
    have : 0 < p.2.im := hp
    positivity

private lemma contDiffOn_wTwo : ContDiffOn ℝ ∞ wTwo setUH :=
  (contDiff_im1.contDiffOn.div contDiff_im2.contDiffOn fun _ hp ↦ ne_of_gt hp).mul
    contDiffOn_wOne

private lemma contDiffOn_gArg (ν : ℝ) : ContDiffOn ℝ ∞ (gArg ν) setUH := by
  rw [gArg_eq]; exact (contDiffOn_wOne.const_smul ν).add contDiffOn_wTwo

/-- The linear exponent `(u, τ) ↦ -πiν²τ - 2πiνu`. -/
private noncomputable def linExp (ν : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  (-π * I * ν ^ 2) • ContinuousLinearMap.snd ℝ ℂ ℂ + (-2 * π * I * ν) • ContinuousLinearMap.fst ℝ ℂ ℂ

private lemma linExp_apply (ν : ℂ) (p : ℂ × ℂ) :
    linExp ν p = -π * I * ν ^ 2 * p.2 - 2 * π * I * ν * p.1 := by
  simp only [linExp, add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

private lemma norm_linExp_le (ν : ℝ) : ‖linExp (ν : ℂ)‖ ≤ 2 * π * (1 + |ν|) ^ 2 := by
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_smul_le (-π * I * (ν : ℂ) ^ 2) (ContinuousLinearMap.snd ℝ ℂ ℂ))
    (norm_smul_le (-2 * π * I * (ν : ℂ)) (ContinuousLinearMap.fst ℝ ℂ ℂ))).trans ?_
  have h1 : ‖(-π * I * (ν : ℂ) ^ 2)‖ = π * ν ^ 2 := by
    simp [abs_of_pos Real.pi_pos, sq_abs]
  have h2 : ‖(-2 * π * I * (ν : ℂ))‖ = 2 * π * |ν| := by
    simp [abs_of_pos Real.pi_pos]
  rw [h1, h2]
  have hs := ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ
  have hf := ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ
  have hν := abs_nonneg ν
  calc π * ν ^ 2 * ‖ContinuousLinearMap.snd ℝ ℂ ℂ‖ + 2 * π * |ν| * ‖ContinuousLinearMap.fst ℝ ℂ ℂ‖
      ≤ π * ν ^ 2 * 1 + 2 * π * |ν| * 1 := by gcongr
    _ ≤ 2 * π * (1 + |ν|) ^ 2 := by
      rw [← sq_abs ν]; nlinarith [Real.pi_pos, sq_nonneg |ν|]

private lemma correctionRTerm_fun_eq (n : ℤ) :
    (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) = fun p ↦
      factorH ((n : ℝ) + 1 / 2) ((-1 : ℂ) ^ n) (gArg ((n : ℝ) + 1 / 2) p) *
        cexp (linExp (((n : ℝ) + 1 / 2 : ℝ) : ℂ) p) := by
  funext p
  rw [correctionRTerm_eq, linExp_apply]
  simp only [factorH, gArg, coordA]
  push_cast
  ring_nf

private lemma contDiffOn_correctionRTerm (n : ℤ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) setUH := by
  rw [correctionRTerm_fun_eq]
  exact ((contDiff_factorH _ _).comp_contDiffOn (contDiffOn_gArg _)).mul
    (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (linExp _).contDiff).contDiffOn


/-- Derivatives of `(ν + a)√(2y)` on a compact subset of `ℂ × ℍ` are `O(1 + |ν|)`. -/
private lemma gArg_deriv_bound {K : Set (ℂ × ℂ)} (hKU : K ⊆ setUH) (hK : IsCompact K) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ν : ℝ), ∀ p ∈ K, ∀ i ≤ k,
      ‖iteratedFDerivWithin ℝ i (gArg ν) setUH p‖ ≤ (1 + |ν|) * B := by
  have hU : UniqueDiffOn ℝ setUH := isOpen_setUH.uniqueDiffOn
  have hb : ∀ i : ℕ, ∃ B, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ i wOne setUH p‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ i wTwo setUH p‖ ≤ B := by
    intro i
    obtain ⟨B₁, h₁⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_wOne.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU).mono hKU)
    obtain ⟨B₂, h₂⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_wTwo.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU).mono hKU)
    refine ⟨max B₁ B₂, fun p hp ↦ ⟨?_, ?_⟩⟩
    · simpa using (h₁ p hp).trans (le_max_left _ _)
    · simpa using (h₂ p hp).trans (le_max_right _ _)
  choose B hB using hb
  have hB0 : ∀ i, ∀ p ∈ K, 0 ≤ B i := fun i p hp ↦ (norm_nonneg _).trans (hB i p hp).1
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), |B i|, ?_, fun ν p hp i hi ↦ ?_⟩
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k + 1)) ↦ abs_nonneg (B i)
    linarith
  have hpU := hKU hp
  have hw1 : ContDiffWithinAt ℝ i wOne setUH p :=
    (contDiffOn_wOne p hpU).of_le (by exact_mod_cast le_top)
  have hw2 : ContDiffWithinAt ℝ i wTwo setUH p :=
    (contDiffOn_wTwo p hpU).of_le (by exact_mod_cast le_top)
  rw [gArg_eq, show (fun p ↦ ν • wOne p + wTwo p) = ν • wOne + wTwo from rfl,
    iteratedFDerivWithin_add_apply (f := ν • wOne) (g := wTwo) (hw1.const_smul ν) hw2 hU hpU,
    iteratedFDerivWithin_const_smul_apply hw1 hU hpU]
  have hBi : B i ≤ ∑ i ∈ Finset.range (k + 1), |B i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have h1 := (hB i p hp).1
  have h2 := (hB i p hp).2
  have h0 := hB0 i p hp
  calc ‖ν • iteratedFDerivWithin ℝ i wOne setUH p + iteratedFDerivWithin ℝ i wTwo setUH p‖
      ≤ |ν| * B i + B i := by
        refine (norm_add_le _ _).trans (add_le_add ?_ h2)
        rw [norm_smul, Real.norm_eq_abs]; gcongr
    _ ≤ (1 + |ν|) * (1 + ∑ i ∈ Finset.range (k + 1), |B i|) := by
        have := abs_nonneg ν
        nlinarith

private lemma norm_cexp_linExp (ν : ℝ) (p : ℂ × ℂ) :
    ‖cexp (linExp (ν : ℂ) p)‖ = Real.exp (π * ν ^ 2 * p.2.im + 2 * π * ν * p.1.im) := by
  rw [linExp_apply, Complex.norm_exp]
  congr 1
  simp only [sub_re, mul_re, neg_re, ofReal_re, I_re, ofReal_im, I_im, neg_im, mul_im, pow_two,
    re_ofNat, im_ofNat]
  ring

/-- Step 2 of Lemma 2.5.7: summable bounds for the derivatives of the summands on compact
subsets of `ℂ × ℍ`. -/
private lemma correctionRTerm_deriv_bound {K : Set (ℂ × ℂ)} (hKU : K ⊆ setUH) (hK : IsCompact K)
    (k : ℕ) : ∃ v : ℤ → ℝ, Summable v ∧ ∀ᶠ n in cofinite, ∀ p ∈ K,
      ‖iteratedFDerivWithin ℝ k (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) setUH p‖ ≤ v n := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, summable_zero, Eventually.of_forall fun n p hp ↦ hp.elim⟩
  obtain ⟨p₀, hp₀K, hp₀⟩ := hK.exists_isMinOn hKne contDiff_im2.continuous.continuousOn
  set ε := p₀.2.im with hεdef
  have hε : 0 < ε := hKU hp₀K
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn contDiff_im2.continuous.continuousOn
  have hacont : ContinuousOn (fun p : ℂ × ℂ ↦ p.1.im / p.2.im) K :=
    contDiff_im1.continuous.continuousOn.div contDiff_im2.continuous.continuousOn
      fun p hp ↦ ne_of_gt (hKU hp)
  obtain ⟨c₀, hc₀⟩ := hK.exists_bound_of_continuousOn hacont
  set c := |c₀| + 1 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨B, hB1, hB⟩ := gArg_deriv_bound hKU hK k
  obtain ⟨C, hC1, D, hCD⟩ := factorH_bound k
  set A := (1 + c) * (1 + Real.sqrt (2 * Y)) with hAdef
  set M := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * i.factorial) * C * A ^ D * B ^ k *
    (2 * π) ^ k with hMdef
  set δ := π * ε / 4 with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨fun n ↦ M * ((1 + |(n : ℝ) + 1 / 2|) ^ (D + 3 * k) *
      Real.exp (-δ * ((n : ℝ) + 1 / 2) ^ 2)),
    (summable_poly_gauss hδ _).mul_left M, ?_⟩
  filter_upwards [eventually_le_abs_half (2 * c)] with n hn p hp
  set ν : ℝ := (n : ℝ) + 1 / 2 with hνdef
  set X := 1 + |ν| with hXdef
  have hX1 : 1 ≤ X := by simp [hXdef]
  have hpU := hKU hp
  have hy : 0 < p.2.im := hpU
  have hεy : ε ≤ p.2.im := hp₀ hp
  have hyY : p.2.im ≤ Y := (le_abs_self _).trans (by simpa using hY p hp)
  set a := p.1.im / p.2.im with hadef
  have ha : |a| < c := by
    have := hc₀ p hp
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self c₀]
  obtain ⟨hνs, hs2⟩ := large_nu ha hn
  set t := gArg ν p with htdef
  have hq : 0 < Real.sqrt (2 * p.2.im) := Real.sqrt_pos.2 (by linarith)
  have ht : t = (ν + a) * Real.sqrt (2 * p.2.im) := rfl
  have hνt : 0 < ν * t := by rw [ht, ← mul_assoc]; positivity
  have hU : UniqueDiffOn ℝ setUH := isOpen_setUH.uniqueDiffOn
  -- Faà di Bruno for `factorH ∘ gArg`
  have hG : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i
      (fun p ↦ factorH ν ((-1 : ℂ) ^ n) (gArg ν p)) setUH p‖ ≤
        i.factorial * (C * (1 + |t|) ^ D * Real.exp (-π * t ^ 2)) * (X * B) ^ i := by
    intro i hi
    have hσ : ‖(-1 : ℂ) ^ n‖ = 1 := by simp
    exact norm_iteratedFDerivWithin_comp_le (contDiff_factorH ν _).contDiffOn (contDiffOn_gArg ν)
      (by exact_mod_cast le_top) uniqueDiffOn_univ hU (mapsTo_univ _ _) hpU
      (fun j hj ↦ by
        rw [iteratedFDerivWithin_univ]; exact hCD ν _ hσ t hνt j (hj.trans hi))
      (fun j hj1 hj ↦ (hB ν p hp j (hj.trans hi)).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hX1 hB1) (by omega)))
  have hE : ∀ j, ‖iteratedFDerivWithin ℝ j (fun p ↦ cexp (linExp (ν : ℂ) p)) setUH p‖ ≤
      ‖cexp (linExp (ν : ℂ) p)‖ * ‖linExp (ν : ℂ)‖ ^ j := by
    intro j
    rw [iteratedFDerivWithin_of_isOpen j isOpen_setUH hpU]
    exact norm_iteratedFDeriv_cexp_comp_le _ j p
  -- the four elementary estimates
  have f1 : (1 + |t|) ^ D ≤ (X * A) ^ D := by
    gcongr
    have hs : |ν + a| ≤ |ν| + c := (abs_add_le _ _).trans (by linarith)
    have hsq : Real.sqrt (2 * p.2.im) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt (by linarith)
    have hq0 : 0 ≤ Real.sqrt (2 * Y) := Real.sqrt_nonneg _
    rw [ht, abs_mul, abs_of_pos hq]
    have h1 : |ν + a| * Real.sqrt (2 * p.2.im) ≤ (|ν| + c) * Real.sqrt (2 * Y) :=
      mul_le_mul hs hsq hq.le (by positivity)
    have hν0 := abs_nonneg ν
    simp only [hXdef, hAdef]
    nlinarith [mul_nonneg hν0 hc.le, mul_nonneg (mul_nonneg hν0 hc.le) hq0, mul_nonneg hν0 hq0]
  have f2 : ∀ i ≤ k, (X * B) ^ i ≤ (X * B) ^ k := fun i hi ↦
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hX1 hB1) hi
  have hL := norm_linExp_le ν
  have hL1 : 1 ≤ 2 * π * X ^ 2 := by
    have : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    nlinarith [Real.pi_gt_three]
  have f3 : ∀ i ≤ k, ‖linExp (ν : ℂ)‖ ^ (k - i) ≤ (2 * π * X ^ 2) ^ k := fun i hi ↦
    (pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hL1 (Nat.sub_le _ _))
  have f4 : Real.exp (-π * t ^ 2) * ‖cexp (linExp (ν : ℂ) p)‖ ≤ Real.exp (-δ * ν ^ 2) := by
    rw [norm_cexp_linExp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hts : t ^ 2 = 2 * (ν + a) ^ 2 * p.2.im := by
      rw [ht, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have him : p.1.im = a * p.2.im := by simp only [hadef]; field_simp
    rw [hts, him]
    have h3 : ε * (ν ^ 2 / 4) ≤ p.2.im * ((ν + a) ^ 2 + a ^ 2) := by
      have := sq_nonneg a
      calc ε * (ν ^ 2 / 4) ≤ p.2.im * (ν + a) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith
    have key : -π * (2 * (ν + a) ^ 2 * p.2.im) + (π * ν ^ 2 * p.2.im + 2 * π * ν * (a * p.2.im)) =
        -π * (p.2.im * ((ν + a) ^ 2 + a ^ 2)) := by ring
    rw [key, hδdef]
    have := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
    linarith
  -- Leibniz
  rw [correctionRTerm_fun_eq]
  refine (norm_iteratedFDerivWithin_mul_le
    ((contDiff_factorH _ _).comp_contDiffOn (contDiffOn_gArg _))
    (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (linExp _).contDiff).contDiffOn
    hU hpU (by exact_mod_cast le_top)).trans ?_
  rw [hMdef]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hGi := hG i hi'
  have hEi := hE (k - i)
  have hC0 : 0 ≤ C := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by linarith
  have hX0 : 0 ≤ X := by linarith
  calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i
          (fun p ↦ factorH ν ((-1 : ℂ) ^ n) (gArg ν p)) setUH p‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun p ↦ cexp (linExp (ν : ℂ) p)) setUH p‖
      ≤ (k.choose i : ℝ) * (i.factorial * (C * (1 + |t|) ^ D * Real.exp (-π * t ^ 2)) *
          (X * B) ^ i) * (‖cexp (linExp (ν : ℂ) p)‖ * ‖linExp (ν : ℂ)‖ ^ (k - i)) := by
        gcongr
    _ = (k.choose i : ℝ) * i.factorial * C * (1 + |t|) ^ D * (X * B) ^ i *
          ‖linExp (ν : ℂ)‖ ^ (k - i) *
          (Real.exp (-π * t ^ 2) * ‖cexp (linExp (ν : ℂ) p)‖) := by ring
    _ ≤ (k.choose i : ℝ) * i.factorial * C * (X * A) ^ D * (X * B) ^ k *
          (2 * π * X ^ 2) ^ k * Real.exp (-δ * ν ^ 2) := by
        have hP1 : 0 ≤ (k.choose i : ℝ) * i.factorial * C := mul_nonneg (by positivity) hC0
        have hT1 : 0 ≤ (k.choose i : ℝ) * i.factorial * C * (X * A) ^ D :=
          mul_nonneg hP1 (by positivity)
        have hT2 : 0 ≤ (k.choose i : ℝ) * i.factorial * C * (X * A) ^ D * (X * B) ^ k :=
          mul_nonneg hT1 (by positivity)
        have hT3 : 0 ≤ (k.choose i : ℝ) * i.factorial * C * (X * A) ^ D * (X * B) ^ k *
            (2 * π * X ^ 2) ^ k := mul_nonneg hT2 (by positivity)
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left f1 hP1) (f2 i hi')
          (by positivity) hT1) (f3 i hi') (by positivity) hT2) f4 (by positivity) hT3
    _ = _ := by
        rw [show D + 3 * k = D + k + 2 * k by ring, pow_add, pow_add, pow_mul, mul_pow, mul_pow,
          mul_pow]
        ring


/-- `∂/∂w̄` of `w ↦ Σ f_n(q(w))` is the sum of the `∂/∂w̄` of the terms, given a termwise
first derivative of the sum at `q(z)`. -/
private lemma wirtingerUBar_tsum_comp {f : ℤ → ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hsum : Summable fun n ↦ fderiv ℝ (f n) p)
    (hF : HasFDerivAt (fun p ↦ ∑' n, f n p) (∑' n, fderiv ℝ (f n) p) p)
    (hfd : ∀ n, DifferentiableAt ℝ (f n) p) {q : ℂ → ℂ × ℂ} {Q : ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
    (hq : HasFDerivAt q Q z) (hqz : q z = p) :
    wirtingerUBar (fun w ↦ ∑' n, f n (q w)) z = ∑' n, wirtingerUBar (fun w ↦ f n (q w)) z := by
  subst hqz
  have h1 : fderiv ℝ (fun w ↦ ∑' n, f n (q w)) z = (∑' n, fderiv ℝ (f n) (q z)).comp Q :=
    (hF.comp z hq).fderiv
  have h2 : ∀ n, fderiv ℝ (fun w ↦ f n (q w)) z = (fderiv ℝ (f n) (q z)).comp Q := fun n ↦
    ((hfd n).hasFDerivAt.comp z hq).fderiv
  have happ : ∀ v, (∑' n, fderiv ℝ (f n) (q z)) v = ∑' n, fderiv ℝ (f n) (q z) v := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hsum
  have hs : ∀ v, Summable fun n ↦ fderiv ℝ (f n) (q z) v := fun v ↦
    hsum.mapL (ContinuousLinearMap.apply ℝ ℂ v)
  simp only [wirtingerUBar, h1, h2, ContinuousLinearMap.comp_apply, happ]
  rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left I), tsum_div_const]

/-- `∂/∂w̄ [H(φ(w)) g(w)] = (i c H'/2) g` when `φ` is real-valued with `φ'(1) = 0`, `φ'(i) = c`,
and `g` is holomorphic. -/
private lemma wirtingerUBar_comp_real_mul {H : ℝ → ℂ} {Hd : ℂ} {φ : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    {c : ℝ} {g : ℂ → ℂ} {u : ℂ} (hφ : HasFDerivAt φ L u) (h1 : L 1 = 0) (hI : L I = c)
    (hH : HasDerivAt H Hd (φ u)) (hg : DifferentiableAt ℂ g u) :
    wirtingerUBar (fun w ↦ H (φ w) * g w) u = I * c * Hd / 2 * g u := by
  have hHφ := hH.hasFDerivAt.comp u hφ
  have hg' : HasFDerivAt g ((fderiv ℂ g u).restrictScalars ℝ) u :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hprod : HasFDerivAt (fun w ↦ H (φ w) * g w) _ u := hHφ.mul hg'
  rw [wirtingerUBar, hprod.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, h1, hI, smul_eq_mul, Function.comp_apply,
    zero_smul]
  have hI' : (fderiv ℂ g u) I = I * (fderiv ℂ g u) 1 := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [hI']
  simp only [real_smul]
  linear_combination (H (φ u) * (fderiv ℂ g u) 1 / 2) * I_sq

/-- `(eq:theta-c)` with `ν ↦ -ν`: `Σ_ν (-1)^{ν-1/2} e^{πiν²τ' - 2πiνw} = i ϑ(w; τ')`. -/
private lemma tsum_sign_exp_eq_theta (w τ' : ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ' -
      2 * π * I * ((n : ℂ) + 1 / 2) * w) = I * jacobiTheta w τ' := by
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by ring, fun n ↦ by ring⟩
  rw [← e.tsum_eq, jacobiTheta, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [e, Equiv.coe_fn_mk, jacobiThetaTerm]
  have hsign : (-1 : ℂ) ^ (-m - 1) = -(-1 : ℂ) ^ m := by
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow, (show Odd (-m - 1) by
        rcases h with ⟨k, hk⟩; exact ⟨-k - 1, by omega⟩).neg_one_zpow]
    · rw [h.neg_one_zpow, (show Even (-m - 1) by
        rcases h with ⟨k, hk⟩; exact ⟨-k - 1, by omega⟩).neg_one_zpow, neg_neg]
  have hexp : cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ' + 2 * π * I * ((m : ℂ) + 1 / 2) * (w + 1 / 2)) =
      cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ' + 2 * π * I * ((m : ℂ) + 1 / 2) * w) *
        (-1 : ℂ) ^ m * I := by
    have hsplit : π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ' + 2 * π * I * ((m : ℂ) + 1 / 2) * (w + 1 / 2) =
        (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ' + 2 * π * I * ((m : ℂ) + 1 / 2) * w) +
          ((m : ℂ) * (π * I) + π / 2 * I) := by ring
    rw [hsplit, Complex.exp_add _ ((m : ℂ) * (π * I) + π / 2 * I),
      Complex.exp_add ((m : ℂ) * (π * I)), Complex.exp_int_mul, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
    ring
  rw [hsign, hexp]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `e^{-πt²} e^{-πiν²τ - 2πiνu} = e^{-2πa²y} e^{-πiν²τ̄ - 2πiνū}` for `t = (ν + a)√(2y)`. -/
private lemma exp_gArg_linExp (ν : ℝ) (u τ : ℂ) (hy : 0 < τ.im) :
    cexp (-π * ((gArg ν (u, τ) : ℝ) : ℂ) ^ 2) * cexp (linExp (ν : ℂ) (u, τ)) =
      ((Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) : ℝ) : ℂ) *
        cexp (-π * I * (ν : ℂ) ^ 2 * conj τ - 2 * π * I * ν * conj u) := by
  have hts : gArg ν (u, τ) ^ 2 = 2 * (ν + coordA u τ) ^ 2 * τ.im := by
    simp only [gArg, coordA]
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have him : u.im = coordA u τ * τ.im := by unfold coordA; field_simp
  rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add, linExp_apply]
  congr 1
  rw [← Complex.ofReal_pow, hts]
  apply Complex.ext
  · simp only [add_re, sub_re, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, neg_im, mul_im,
      conj_re, conj_im, pow_two, re_ofNat, im_ofNat, ofReal_mul, ofReal_add, ofReal_ofNat, add_im]
    rw [him]; ring
  · simp only [add_re, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, neg_im, mul_im,
      conj_re, conj_im, pow_two, re_ofNat, im_ofNat, ofReal_mul, ofReal_add, ofReal_ofNat, add_im,
      sub_im]
    rw [him]; ring


/-! ### The statements of Lemma 2.5.7 -/

private lemma correctionR_series_props :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ ∑' n, correctionRTerm n p.1 p.2) setUH ∧
      ∀ p ∈ setUH, Summable (fun n ↦ fderiv ℝ (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) p) ∧
        HasFDerivAt (fun p : ℂ × ℂ ↦ ∑' n, correctionRTerm n p.1 p.2)
          (∑' n, fderiv ℝ (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) p) p :=
  contDiffOn_tsum_of_local isOpen_setUH (fun n p ↦ correctionRTerm n p.1 p.2)
    contDiffOn_correctionRTerm fun _ hKU hK k ↦ correctionRTerm_deriv_bound hKU hK k

private lemma differentiableAt_correctionRTerm (n : ℤ) {p : ℂ × ℂ} (hp : p ∈ setUH) :
    DifferentiableAt ℝ (fun p : ℂ × ℂ ↦ correctionRTerm n p.1 p.2) p :=
  ((contDiffOn_correctionRTerm n).contDiffAt (isOpen_setUH.mem_nhds hp)).differentiableAt
    (by simp)

/-- `H = factorH` has derivative `-2σ e^{-πt²}`. -/
private lemma hasDerivAt_factorH (ν : ℝ) (σ : ℂ) (t : ℝ) :
    HasDerivAt (factorH ν σ) ((-2 * σ) * cexp (-π * (t : ℂ) ^ 2)) t := by
  have := ((contDiff_factorH ν σ).differentiable (by simp) t).hasDerivAt
  rwa [deriv_factorH] at this

/-! ## Row 2.5.7 (`p1:lem:R-conv`) -/

/-- **Lemma 2.5.7** (`p1:lem:R-conv`, Zwegers 1.8). For `c, ε > 0` the series of `R` converges
absolutely on `{(u, τ) | |a| < c, y > ε}`. -/
theorem correctionR_summable {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {u τ : ℂ}
    (ha : |coordA u τ| < c) (hy : ε < τ.im) :
    Summable (fun n : ℤ ↦ ‖correctionRTerm n u τ‖) := by
  refine Summable.of_norm_bounded_eventually
    (by simpa using summable_poly_gauss (by positivity : 0 < π * ε / 4) 0) ?_
  filter_upwards [eventually_le_abs_half (2 * c)] with n hn
  rw [norm_norm]
  simpa using norm_correctionRTerm_le_tail hε n ha hy hn

/-- Lemma 2.5.7: the convergence is uniform on `{(u, τ) ∈ ℂ × ℍ | |a| < c, y > ε}`. -/
theorem correctionR_tendstoUniformlyOn {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    TendstoUniformlyOn (fun (s : Finset ℤ) (p : ℂ × ℂ) ↦ ∑ n ∈ s, correctionRTerm n p.1 p.2)
      (fun p ↦ correctionR p.1 p.2) atTop
      {p : ℂ × ℂ | |coordA p.1 p.2| < c ∧ ε < p.2.im} := by
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually
    (by simpa using summable_poly_gauss (by positivity : 0 < π * ε / 4) 0) ?_
  filter_upwards [eventually_le_abs_half (2 * c)] with n hn
  intro p hp
  simpa using norm_correctionRTerm_le_tail hε n hp.1 hp.2 hn

/-- Lemma 2.5.7: `R` is `C^∞` in the real variables `(Re u, Im u, x, y)` on `ℂ × ℍ`. -/
theorem correctionR_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ correctionR p.1 p.2) {p : ℂ × ℂ | 0 < p.2.im} :=
  correctionR_series_props.1

/-- Lemma 2.5.7, equation `(eq:dRdu)`:
`∂R/∂ū (u; τ) = √2 y^{-1/2} e^{-2πa²y} ϑ(ū; -τ̄)`. -/
theorem wirtingerUBar_correctionR (u τ : ℂ) (hτ : 0 < τ.im) :
    wirtingerUBar (fun w ↦ correctionR w τ) u =
      ((Real.sqrt 2 * τ.im ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) : ℝ) :
          ℂ) *
        jacobiTheta (conj u) (-conj τ) := by
  have hp : (u, τ) ∈ setUH := hτ
  obtain ⟨hsum, hF⟩ := correctionR_series_props.2 (u, τ) hp
  have h := wirtingerUBar_tsum_comp hsum hF (fun n ↦ differentiableAt_correctionRTerm n hp)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u τ) rfl
  rw [show (fun w ↦ correctionR w τ) = fun w ↦ ∑' n, correctionRTerm n (w, τ).1 (w, τ).2 from rfl,
    h]
  set c : ℝ := Real.sqrt (2 * τ.im) / τ.im with hcdef
  have hterm : ∀ n : ℤ, wirtingerUBar (fun w ↦ correctionRTerm n (w, τ).1 (w, τ).2) u =
      (-I * (c : ℂ) * ((Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (-conj τ) -
          2 * π * I * ((n : ℂ) + 1 / 2) * conj u)) := by
    intro n
    set ν : ℝ := (n : ℝ) + 1 / 2 with hνdef
    have hfun : (fun w ↦ correctionRTerm n (w, τ).1 (w, τ).2) = fun w ↦
        factorH ν ((-1 : ℂ) ^ n) (gArg ν (w, τ)) * cexp (linExp (ν : ℂ) (w, τ)) :=
      funext fun w ↦ congrFun (correctionRTerm_fun_eq n) (w, τ)
    rw [hfun]
    have hφeq : (fun w : ℂ ↦ gArg ν (w, τ)) =
        fun w ↦ ν * Real.sqrt (2 * τ.im) + (c • Complex.imCLM) w := by
      funext w
      simp only [gArg, hcdef, smul_apply, Complex.imCLM_apply, smul_eq_mul]
      ring
    have hφ : HasFDerivAt (fun w : ℂ ↦ gArg ν (w, τ)) (c • Complex.imCLM) u := by
      rw [hφeq]
      exact ((hasFDerivAt_const _ u).add (c • Complex.imCLM).hasFDerivAt).congr_fderiv (zero_add _)
    have hg : DifferentiableAt ℂ (fun w ↦ cexp (linExp (ν : ℂ) (w, τ))) u := by
      simp only [linExp_apply]; fun_prop
    rw [wirtingerUBar_comp_real_mul (c := c) hφ (by simp) (by simp) (hasDerivAt_factorH ν _ _) hg]
    have hid := exp_gArg_linExp ν u τ hτ
    calc I * (c : ℂ) * (-2 * (-1 : ℂ) ^ n * cexp (-π * ((gArg ν (u, τ) : ℝ) : ℂ) ^ 2)) / 2 *
          cexp (linExp (ν : ℂ) (u, τ))
        = -I * (c : ℂ) * (-1 : ℂ) ^ n * (cexp (-π * ((gArg ν (u, τ) : ℝ) : ℂ) ^ 2) *
            cexp (linExp (ν : ℂ) (u, τ))) := by ring
      _ = _ := by
        rw [hid, hνdef]
        generalize Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) = E
        push_cast; ring_nf
  rw [tsum_congr hterm, tsum_mul_left, tsum_sign_exp_eq_theta]
  have hy : 0 < τ.im := hτ
  have hc : c = Real.sqrt 2 * τ.im ^ (-(1 / 2 : ℝ)) := by
    rw [hcdef, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    have hsy : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  rw [hc]
  generalize Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) = E
  generalize τ.im ^ (-(1 / 2 : ℝ)) = Y
  push_cast
  linear_combination (-(Real.sqrt 2 : ℂ) * (Y : ℂ) * (E : ℂ) * jacobiTheta (conj u) (-conj τ)) * I_sq

/-- Lemma 2.5.7, equation `(eq:dRdtau)`: with `a, b` fixed and `u = aτ - b`,
`∂/∂τ̄ R(aτ - b; τ) = (-i/√(2y)) e^{-2πa²y} Σ_ν (-1)^{ν-1/2} (ν + a) e^{-πiν²τ̄ - 2πiνū}`. -/
theorem wirtingerUBar_correctionR_tau (a b : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    wirtingerUBar (fun σ ↦ correctionR (a * σ - b) σ) τ =
      -I / (Real.sqrt (2 * τ.im) : ℂ) * (Real.exp (-2 * π * a ^ 2 * τ.im) : ℂ) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2 + a) *
          cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * conj τ -
            2 * π * I * ((n : ℂ) + 1 / 2) * conj (a * τ - b)) := by
  set q : ℂ → ℂ × ℂ := fun σ ↦ ((a : ℂ) * σ - b, σ) with hqdef
  have hp : q τ ∈ setUH := hτ
  obtain ⟨hsum, hF⟩ := correctionR_series_props.2 (q τ) hp
  have hq : DifferentiableAt ℝ q τ := by simp only [hqdef]; fun_prop
  have h := wirtingerUBar_tsum_comp hsum hF (fun n ↦ differentiableAt_correctionRTerm n hp)
    hq.hasFDerivAt rfl
  rw [show (fun σ ↦ correctionR (a * σ - b) σ) =
    fun σ ↦ ∑' n, correctionRTerm n (q σ).1 (q σ).2 from rfl, h]
  have hsq : 0 < Real.sqrt (2 * τ.im) := Real.sqrt_pos.2 (by linarith)
  have hcoord : coordA (a * τ - b) τ = a := by
    simp only [coordA, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
    field_simp
  -- the derivative of `σ ↦ √(2 Im σ)` at `τ`
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (2 * τ.im))) (2 * τ.im) :=
    Real.hasDerivAt_sqrt (by linarith)
  have hlin : HasFDerivAt (fun σ : ℂ ↦ 2 * σ.im) ((2 : ℝ) • Complex.imCLM) τ :=
    ((2 : ℝ) • Complex.imCLM).hasFDerivAt
  have hsqrt := hs.hasFDerivAt.comp τ hlin
  have hterm : ∀ n : ℤ, wirtingerUBar (fun σ ↦ correctionRTerm n (q σ).1 (q σ).2) τ =
      (-I / (Real.sqrt (2 * τ.im) : ℂ) * (Real.exp (-2 * π * a ^ 2 * τ.im) : ℂ)) *
        ((-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2 + a) *
          cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * conj τ -
            2 * π * I * ((n : ℂ) + 1 / 2) * conj (a * τ - b))) := by
    intro n
    set ν : ℝ := (n : ℝ) + 1 / 2 with hνdef
    have hfun : (fun σ ↦ correctionRTerm n (q σ).1 (q σ).2) = fun σ ↦
        factorH ν ((-1 : ℂ) ^ n) (gArg ν (q σ)) * cexp (linExp (ν : ℂ) (q σ)) :=
      funext fun σ ↦ congrFun (correctionRTerm_fun_eq n) (q σ)
    rw [hfun]
    -- near `τ`, `gArg ν (q σ) = (ν + a) √(2 Im σ)`
    have hev : (fun σ ↦ gArg ν (q σ)) =ᶠ[𝓝 τ] fun σ ↦ (ν + a) * Real.sqrt (2 * σ.im) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show τ ∈ {σ : ℂ | (0 : ℝ) < σ.im} from hτ)] with σ hσ
      have hσ' : (0 : ℝ) < σ.im := hσ
      simp only [gArg, hqdef, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
      congr 2
      field_simp
    have hφ := ((hsqrt.const_mul (ν + a)).congr_of_eventuallyEq hev)
    have hg : DifferentiableAt ℂ (fun σ ↦ cexp (linExp (ν : ℂ) (q σ))) τ := by
      simp only [linExp_apply, hqdef]; fun_prop
    rw [wirtingerUBar_comp_real_mul (c := (ν + a) / Real.sqrt (2 * τ.im)) hφ
      (by simp) (by simp; field_simp) (hasDerivAt_factorH ν _ _) hg]
    have hid := exp_gArg_linExp ν (a * τ - b) τ hτ
    rw [hcoord] at hid
    calc I * (((ν + a) / Real.sqrt (2 * τ.im) : ℝ) : ℂ) *
          (-2 * (-1 : ℂ) ^ n * cexp (-π * ((gArg ν (q τ) : ℝ) : ℂ) ^ 2)) / 2 *
          cexp (linExp (ν : ℂ) (q τ))
        = -I * (((ν + a) / Real.sqrt (2 * τ.im) : ℝ) : ℂ) * (-1 : ℂ) ^ n *
            (cexp (-π * ((gArg ν (a * τ - b, τ) : ℝ) : ℂ) ^ 2) *
              cexp (linExp (ν : ℂ) (a * τ - b, τ))) := by simp only [hqdef]; ring
      _ = _ := by
        rw [hid, hνdef]
        generalize Real.exp (-2 * π * a ^ 2 * τ.im) = E
        have hsq' : (Real.sqrt (2 * τ.im) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
        push_cast
        field_simp
  rw [tsum_congr hterm, tsum_mul_left]

/-! ## Row 2.5.8 (`p1:prop:R-ell`) -/

/-- `e^{2πiν} = -1` for `ν ∈ 1/2 + ℤ`. -/
private lemma cexp_two_pi_I_half (n : ℤ) : cexp (2 * π * I * ((n : ℂ) + 1 / 2)) = -1 := by
  rw [show 2 * π * I * ((n : ℂ) + 1 / 2) = n * (2 * π * I) + π * I by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma correctionRTerm_add_one (n : ℤ) (u τ : ℂ) :
    correctionRTerm n (u + 1) τ = -correctionRTerm n u τ := by
  have ha : coordA (u + 1) τ = coordA u τ := by simp [coordA]
  have he : cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1)) =
      -cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
    have h := cexp_two_pi_I_half n
    rw [show -π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1) =
      (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) -
        2 * π * I * ((n : ℂ) + 1 / 2) by ring, Complex.exp_sub, h]
    ring
  rw [correctionRTerm, correctionRTerm, ha, he]; ring



private lemma correctionRTerm_neg (n : ℤ) (u τ : ℂ) :
    correctionRTerm (-n - 1) (-u) τ = correctionRTerm n u τ := by
  have ha : coordA (-u) τ = -coordA u τ := by simp [coordA, neg_div]
  have hsign : (-1 : ℂ) ^ (-n - 1) = -(-1 : ℂ) ^ n := by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow, (show Odd (-n - 1) by
        rcases h with ⟨k, hk⟩; exact ⟨-k - 1, by omega⟩).neg_one_zpow]
    · rw [h.neg_one_zpow, (show Even (-n - 1) by
        rcases h with ⟨k, hk⟩; exact ⟨-k - 1, by omega⟩).neg_one_zpow, neg_neg]
  have hν : ((-n - 1 : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by push_cast; ring
  have harg : ((((-n - 1 : ℤ) : ℝ) + 1 / 2 + coordA (-u) τ) * Real.sqrt (2 * τ.im) : ℝ) =
      -((((n : ℝ) + 1 / 2 + coordA u τ) * Real.sqrt (2 * τ.im) : ℝ)) := by
    rw [ha]; push_cast; ring
  have hexp : -π * I * (((-n - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ -
      2 * π * I * (((-n - 1 : ℤ) : ℂ) + 1 / 2) * -u =
      -π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u := by
    push_cast; ring
  rw [correctionRTerm, correctionRTerm, harg, hν, hsign, hexp, Complex.ofReal_neg, errE_neg,
    Real.sign_neg]
  push_cast; ring



/-- The series of `R` converges absolutely at every point of `ℂ × ℍ`. -/
private lemma summable_correctionRTerm (u τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ correctionRTerm n u τ :=
  (correctionR_summable (c := |coordA u τ| + 1) (ε := τ.im / 2) (by positivity) (by positivity)
    (by linarith) (by linarith)).of_norm

private lemma sign_half_sub (m : ℤ) :
    Real.sign ((m : ℝ) + 1 / 2) - Real.sign (((m - 1 : ℤ) : ℝ) + 1 / 2) =
      if m = 0 then 2 else 0 := by
  split_ifs with h
  · subst h; norm_num [Real.sign_of_pos, Real.sign_of_neg]
  · rcases lt_or_gt_of_ne h with h | h
    · have h1 : (m : ℝ) + 1 / 2 < 0 := by
        have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      have h2 : ((m - 1 : ℤ) : ℝ) + 1 / 2 < 0 := by push_cast; linarith
      rw [Real.sign_of_neg h1, Real.sign_of_neg h2]; ring
    · have h1 : 0 < (m : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        linarith
      have h2 : 0 < ((m - 1 : ℤ) : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        push_cast; linarith
      rw [Real.sign_of_pos h1, Real.sign_of_pos h2]; ring

/-- Proof of Proposition 2.5.8(2), termwise after `ν ↦ ν - 1`. -/
private lemma correctionRTerm_shift (m : ℤ) (u τ : ℂ) (hτ : 0 < τ.im) :
    correctionRTerm m u τ + cexp (-2 * π * I * u - π * I * τ) * correctionRTerm (m - 1) (u + τ) τ =
      (if m = 0 then 2 else 0) * (-1 : ℂ) ^ m *
        cexp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
  have ha : coordA (u + τ) τ = coordA u τ + 1 := by
    simp only [coordA, add_im]; field_simp
  have harg : ((((m - 1 : ℤ) : ℝ) + 1 / 2 + coordA (u + τ) τ) * Real.sqrt (2 * τ.im) : ℝ) =
      (((m : ℝ) + 1 / 2 + coordA u τ) * Real.sqrt (2 * τ.im) : ℝ) := by
    rw [ha]; push_cast; ring
  have hsign : (-1 : ℂ) ^ (m - 1) = -(-1 : ℂ) ^ m := by
    rw [zpow_sub_one₀ (by norm_num)]; simp
  have hexp : cexp (-2 * π * I * u - π * I * τ) * cexp (-π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ -
      2 * π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) * (u + τ)) =
      cexp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hs := sign_half_sub m
  rw [correctionRTerm, correctionRTerm, harg, hsign]
  calc _ = (((Real.sign ((m : ℝ) + 1 / 2) : ℝ) : ℂ) -
        ((Real.sign (((m - 1 : ℤ) : ℝ) + 1 / 2) : ℝ) : ℂ)) * (-1 : ℂ) ^ m *
        cexp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
        rw [← hexp]; ring
    _ = _ := by
        rw [← Complex.ofReal_sub, hs]
        split_ifs <;> push_cast <;> ring


/-- **Proposition 2.5.8(1)** (`p1:prop:R-ell`, Zwegers 1.9). `R(u + 1) = -R(u)`. -/
theorem correctionR_add_one (u τ : ℂ) (hτ : 0 < τ.im) :
    correctionR (u + 1) τ = -correctionR u τ := by
  unfold correctionR
  rw [← tsum_neg]
  exact tsum_congr fun n ↦ correctionRTerm_add_one n u τ

/-- **Proposition 2.5.8(2)**. `R(u) + e^{-2πiu - πiτ} R(u + τ) = 2e^{-πiu - πiτ/4}`. -/
theorem correctionR_add_tau (u τ : ℂ) (hτ : 0 < τ.im) :
    correctionR u τ + cexp (-2 * π * I * u - π * I * τ) * correctionR (u + τ) τ =
      2 * cexp (-π * I * u - π * I * τ / 4) := by
  unfold correctionR
  have h1 := summable_correctionRTerm u τ hτ
  have h2 : Summable fun m : ℤ ↦
      cexp (-2 * π * I * u - π * I * τ) * correctionRTerm (m - 1) (u + τ) τ :=
    (((Equiv.subRight (1 : ℤ)).summable_iff).2 (summable_correctionRTerm (u + τ) τ hτ)).mul_left _
  rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq
    (fun n ↦ cexp (-2 * π * I * u - π * I * τ) * correctionRTerm n (u + τ) τ)]
  simp only [Equiv.subRight_apply]
  rw [← h1.tsum_add h2]
  rw [tsum_congr fun m ↦ correctionRTerm_shift m u τ hτ, tsum_eq_single 0 (fun m hm ↦ by simp [hm])]
  simp only [↓reduceIte, zpow_zero, mul_one]
  congr 2
  push_cast
  ring

/-- **Proposition 2.5.8(3)**. `R(-u) = R(u)`. -/
theorem correctionR_neg (u τ : ℂ) (hτ : 0 < τ.im) :
    correctionR (-u) τ = correctionR u τ := by
  unfold correctionR
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by ring, fun n ↦ by ring⟩
  rw [← e.tsum_eq]
  exact tsum_congr fun n ↦ correctionRTerm_neg n u τ

/-! ## Row 2.5.9 (`p1:prop:R-mod`) -/

private lemma correctionRTerm_tau_add_one (n : ℤ) (u τ : ℂ) :
    correctionRTerm n u (τ + 1) = cexp (-π * I / 4) * correctionRTerm n u τ := by
  have ha : coordA u (τ + 1) = coordA u τ := by simp [coordA]
  have him : (τ + 1).im = τ.im := by simp
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have he : cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) - 2 * π * I * ((n : ℂ) + 1 / 2) * u) =
      cexp (-π * I / 4) *
        cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
    have hk' : ((n : ℂ) * (n + 1)) = 2 * (k : ℂ) := by
      rw [← two_mul] at hk; exact_mod_cast hk
    rw [show -π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) - 2 * π * I * ((n : ℂ) + 1 / 2) * u =
      (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * u) + -π * I / 4 +
        (-k : ℤ) * (2 * π * I) by push_cast; linear_combination (-π * I) * hk',
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_comm]
  rw [correctionRTerm, correctionRTerm, ha, him, he]; ring



/-! ### Proof of Proposition 2.5.9(2) -/

private lemma wirtingerUBar_add' {f g : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℝ f u)
    (hg : DifferentiableAt ℝ g u) :
    wirtingerUBar (fun w ↦ f w + g w) u = wirtingerUBar f u + wirtingerUBar g u := by
  have h : HasFDerivAt (fun w ↦ f w + g w) _ u := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [wirtingerUBar, h.fderiv, add_apply]
  ring

/-- `∂(P G)/∂ū = P ∂G/∂ū` for holomorphic `P`. -/
private lemma wirtingerUBar_holo_mul {P G : ℂ → ℂ} {u : ℂ} (hP : DifferentiableAt ℂ P u)
    (hG : DifferentiableAt ℝ G u) :
    wirtingerUBar (fun w ↦ P w * G w) u = P u * wirtingerUBar G u := by
  have hP' : HasFDerivAt P ((fderiv ℂ P u).restrictScalars ℝ) u :=
    hP.hasFDerivAt.restrictScalars ℝ
  have hprod : HasFDerivAt (fun w ↦ P w * G w) _ u := hP'.mul hG.hasFDerivAt
  rw [wirtingerUBar, wirtingerUBar, hprod.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  have hI : (fderiv ℂ P u) I = I * (fderiv ℂ P u) 1 := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [hI]
  linear_combination (G u * (fderiv ℂ P u) 1 / 2) * I_sq

/-- Chain rule: `∂/∂ū [F(u c)] = c̄ (∂F/∂ū)(u c)`. -/
private lemma wirtingerUBar_comp_mul_const {F : ℂ → ℂ} {u c : ℂ}
    (hF : DifferentiableAt ℝ F (u * c)) :
    wirtingerUBar (fun w ↦ F (w * c)) u = conj c * wirtingerUBar F (u * c) := by
  have hm := (hasDerivAt_mul_const (x := u) c).hasFDerivAt.restrictScalars ℝ
  have hc : HasFDerivAt (fun w ↦ F (w * c)) _ u := hF.hasFDerivAt.comp u hm
  rw [wirtingerUBar, wirtingerUBar, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  set L := fderiv ℝ F (u * c)
  rw [realLinear_apply L c, realLinear_apply L (I * c)]
  have h1 : (I * c).re = -c.im := by simp
  have h2 : (I * c).im = c.re := by simp
  rw [h1, h2]
  conv_rhs => rw [show conj c = (c.re : ℂ) - c.im * I by apply Complex.ext <;> simp]
  push_cast
  linear_combination ((c.im : ℂ) * L I / 2) * I_sq


private lemma sqrtBranch_neg_I_mul_re_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (sqrtBranch (-I * τ)).re := by
  rw [sqrtBranch, Complex.sqrt, cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  have h1 : (-I * τ).re = τ.im := by simp
  have h2 : 0 ≤ ‖-I * τ‖ := norm_nonneg _
  rw [h1]; linarith

/-- `√(iτ̄) = conj √(-iτ)`. -/
private lemma sqrtBranch_I_mul_conj {τ : ℂ} (hτ : 0 < τ.im) :
    sqrtBranch (I * conj τ) = conj (sqrtBranch (-I * τ)) := by
  apply sqrtBranch_eq_of_sq
  · simpa using sqrtBranch_neg_I_mul_re_pos hτ
  · rw [← map_pow, sqrtBranch_sq]; simp

/-- The real identity behind the exponential part of `(eq:cancel)`. -/
private lemma S_real_identity (u τ : ℂ) (hτ : 0 < τ.im) :
    (u ^ 2 / τ).im + coordA (u / τ) (-1 / τ) ^ 2 * (-1 / τ).im = coordA u τ ^ 2 * τ.im := by
  have hN : 0 < normSq τ := normSq_pos.2 fun h ↦ by rw [h] at hτ; simp at hτ
  have hy : τ.im ≠ 0 := hτ.ne'
  simp only [coordA, div_im, pow_two, mul_re, mul_im, neg_re, neg_im, one_re, one_im]
  rw [Complex.normSq_apply] at hN ⊢
  field_simp
  rw [show -(τ.re * 0) - -τ.im = τ.im by ring]
  field_simp
  ring

/-- Exponential part of `(eq:cancel)`: `e^{πiu²/τ - πiū²/τ̄} e^{-2πa'²y'} = e^{-2πa²y}`. -/
private lemma S_exp_identity (u τ : ℂ) (hτ : 0 < τ.im) :
    cexp (π * I * u ^ 2 / τ) * cexp (-π * I * conj u ^ 2 / conj τ) *
        ((Real.exp (-2 * π * coordA (u / τ) (-1 / τ) ^ 2 * (-1 / τ).im) : ℝ) : ℂ) =
      ((Real.exp (-2 * π * coordA u τ ^ 2 * τ.im) : ℝ) : ℂ) := by
  have hw : (-π : ℂ) * I * conj u ^ 2 / conj τ = -π * I * conj (u ^ 2 / τ) := by
    simp only [map_div₀, map_pow]; ring
  have hw' : (π : ℂ) * I * u ^ 2 / τ = π * I * (u ^ 2 / τ) := by ring
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hw, hw']
  congr 1
  have hsub : u ^ 2 / τ - conj (u ^ 2 / τ) = 2 * ((u ^ 2 / τ).im : ℂ) * I := by
    rw [Complex.sub_conj]; push_cast; ring
  have h := S_real_identity u τ hτ
  calc π * I * (u ^ 2 / τ) + -π * I * conj (u ^ 2 / τ) +
        ((-2 * π * coordA (u / τ) (-1 / τ) ^ 2 * (-1 / τ).im : ℝ) : ℂ)
      = π * I * (u ^ 2 / τ - conj (u ^ 2 / τ)) +
        ((-2 * π * coordA (u / τ) (-1 / τ) ^ 2 * (-1 / τ).im : ℝ) : ℂ) := by ring
    _ = (((-2 * π) * ((u ^ 2 / τ).im + coordA (u / τ) (-1 / τ) ^ 2 * (-1 / τ).im) : ℝ) : ℂ) := by
        rw [hsub]; push_cast; linear_combination ((2 : ℂ) * π * ((u ^ 2 / τ).im : ℂ)) * I_sq
    _ = _ := by rw [h]; push_cast; ring


private lemma differentiableAt_correctionR {w τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℝ (fun z ↦ correctionR z τ) w := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  have h := ((correctionR_contDiffOn.contDiffAt (hU.mem_nhds (show (w, τ) ∈
    {p : ℂ × ℂ | 0 < p.2.im} from hτ))).differentiableAt (by simp))
  exact h.comp w (by fun_prop : DifferentiableAt ℝ (fun z : ℂ ↦ (z, τ)) w)


/-- **Proposition 2.5.9(1)** (`p1:prop:R-mod`, Zwegers 1.10). `R(u; τ + 1) = e^{-πi/4} R(u; τ)`.
-/
theorem correctionR_tau_add_one (u τ : ℂ) (hτ : 0 < τ.im) :
    correctionR u (τ + 1) = cexp (-π * I / 4) * correctionR u τ := by
  unfold correctionR
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ correctionRTerm_tau_add_one n u τ

/-- **Proposition 2.5.9(2)**. `(1/√(-iτ)) e^{πiu²/τ} R(u/τ; -1/τ) + R(u; τ) = h(u; τ)`. -/
theorem correctionR_S (u τ : ℂ) (hτ : 0 < τ.im) :
    1 / sqrtBranch (-I * τ) * cexp (π * I * u ^ 2 / τ) * correctionR (u / τ) (-1 / τ) +
        correctionR u τ =
      mordellH u τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hN : 0 < normSq τ := normSq_pos.2 hτ0
  set σ : ℂ := -1 / τ with hσdef
  have hσim : σ.im = τ.im / normSq τ := by
    simp only [hσdef, div_im, neg_re, neg_im, one_re, one_im]; ring
  have hσ : 0 < σ.im := by rw [hσim]; positivity
  set s := sqrtBranch (-I * τ) with hsdef
  have hs0 : s ≠ 0 := sqrtBranch_ne_zero (by simpa using hτ0)
  set htil : ℂ → ℂ := fun z ↦
    1 / s * cexp (π * I * z ^ 2 / τ) * correctionR (z / τ) σ + correctionR z τ with hdef
  -- Step 1: (E1)
  have hE1 : MordellE1 htil τ := by
    intro z
    have hR1 := correctionR_add_one z τ hτ
    have hadd := correctionR_add_tau ((z + 1) / τ) σ hσ
    rw [show (z + 1) / τ + σ = z / τ by rw [hσdef]; field_simp; ring] at hadd
    have hA : cexp (π * I * (z + 1) ^ 2 / τ) * cexp (-π * I * ((z + 1) / τ) - π * I * σ / 4) =
        cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; rw [hσdef]; field_simp; ring
    have hB : cexp (π * I * (z + 1) ^ 2 / τ) * cexp (-2 * π * I * ((z + 1) / τ) - π * I * σ) =
        cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; rw [hσdef]; field_simp; ring
    simp only [hdef]
    linear_combination (1 / s * cexp (π * I * (z + 1) ^ 2 / τ)) * hadd + hR1 +
      (-correctionR (z / τ) σ / s) * hB + (2 / s) * hA
  -- Step 2: (E2)
  have hE2 : MordellE2 htil τ := by
    intro z
    have hRt := correctionR_add_tau z τ hτ
    have h1 := correctionR_add_one (z / τ) σ hσ
    rw [show z / τ + 1 = (z + τ) / τ by field_simp] at h1
    have hC : cexp (-2 * π * I * z - π * I * τ) * cexp (π * I * (z + τ) ^ 2 / τ) =
        cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    simp only [hdef]
    linear_combination hRt +
      (cexp (-2 * π * I * z - π * I * τ) * cexp (π * I * (z + τ) ^ 2 / τ) / s) * h1 +
      (-correctionR (z / τ) σ / s) * hC
  -- Step 3: `htil` is holomorphic
  have hP : ∀ w, DifferentiableAt ℂ (fun z ↦ 1 / s * cexp (π * I * z ^ 2 / τ)) w := fun w ↦
    (differentiableAt_const _).mul ((((differentiableAt_pow 2).const_mul (π * I)).div_const τ).cexp)
  have hF2 : ∀ w, DifferentiableAt ℝ (fun z ↦ correctionR (z * τ⁻¹) σ) w := by
    intro w
    have h1 : DifferentiableAt ℝ (fun z ↦ correctionR z σ) (w * τ⁻¹) :=
      differentiableAt_correctionR hσ
    have h2 : DifferentiableAt ℝ (fun z : ℂ ↦ z * τ⁻¹) w :=
      (hasDerivAt_mul_const τ⁻¹).differentiableAt.restrictScalars ℝ
    exact h1.comp w h2
  have hhtil : htil = fun z ↦ (1 / s * cexp (π * I * z ^ 2 / τ)) * correctionR (z * τ⁻¹) σ +
      correctionR z τ := by
    funext z; simp only [hdef, div_eq_mul_inv]
  have hdiffR : ∀ w, DifferentiableAt ℝ htil w := fun w ↦ by
    rw [hhtil]
    exact (((hP w).restrictScalars ℝ).mul (hF2 w)).add (differentiableAt_correctionR hτ)
  have hwirt : ∀ w, wirtingerUBar htil w = 0 := by
    intro w
    have hd1 : DifferentiableAt ℝ
        (fun z ↦ 1 / s * cexp (π * I * z ^ 2 / τ) * correctionR (z * τ⁻¹) σ) w :=
      ((hP w).restrictScalars ℝ).mul (hF2 w)
    rw [hhtil, wirtingerUBar_add' hd1 (differentiableAt_correctionR hτ),
      wirtingerUBar_holo_mul (hP w) (hF2 w),
      wirtingerUBar_comp_mul_const (differentiableAt_correctionR hσ),
      wirtingerUBar_correctionR _ _ hσ, wirtingerUBar_correctionR _ _ hτ, ← div_eq_mul_inv]
    -- the theta function at modulus `σ`
    set T : ℂ := -conj τ with hTdef
    have hT : 0 < T.im := by simp [hTdef, hτ]
    have hT' : 0 < (-1 / T).im := by
      have h1 : (-1 / T).im = T.im / normSq T := by
        simp only [div_im, neg_re, neg_im, one_re, one_im]; ring
      have : 0 < normSq T := normSq_pos.2 fun h ↦ by rw [h] at hT; simp at hT
      rw [h1]; positivity
    have hth : jacobiTheta (conj (w / τ)) (-conj σ) =
        I * conj s * cexp (-π * I * conj w ^ 2 / conj τ) * jacobiTheta (conj w) (-conj τ) := by
      have hS := jacobiTheta_S (conj w) T hT
      have hneg := jacobiTheta_neg (conj w / T) (-1 / T) hT'
      have e1 : conj (w / τ) = -(conj w / T) := by
        simp only [hTdef, map_div₀]; field_simp
      have e2 : -conj σ = -1 / T := by
        simp only [hTdef, hσdef, map_div₀, map_neg, map_one]; field_simp
      have e3 : sqrtBranch (-I * T) = conj s := by
        rw [hsdef, ← sqrtBranch_I_mul_conj hτ, hTdef]; ring_nf
      have e4 : cexp (π * I * conj w ^ 2 / T) = cexp (-π * I * conj w ^ 2 / conj τ) := by
        congr 1; rw [hTdef]; field_simp
      rw [e1, e2, hneg, hS, e3, e4]
      ring
    rw [hth]
    -- `(Im σ)^{-1/2} = |τ| y^{-1/2}`
    have hpow : σ.im ^ (-(1 / 2 : ℝ)) = ‖τ‖ * τ.im ^ (-(1 / 2 : ℝ)) := by
      rw [hσim, Real.div_rpow hτ.le hN.le, Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow,
        Complex.norm_def]
      have : 0 < Real.sqrt (normSq τ) := Real.sqrt_pos.2 hN
      field_simp
    have hnorm : ((‖τ‖ : ℝ) : ℂ) = s * conj s := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, hsdef, sqrtBranch_sq]
      simp
    have hs2 : conj s ^ 2 = I * conj τ := by rw [← map_pow, hsdef, sqrtBranch_sq]; simp
    have hexp := S_exp_identity w τ hτ
    have hcτ : conj τ ≠ 0 := (map_ne_zero _).2 hτ0
    rw [hpow]
    generalize Real.exp (-2 * π * coordA (w / τ) (-1 / τ) ^ 2 * (-1 / τ).im) = E' at hexp ⊢
    generalize Real.exp (-2 * π * coordA w τ ^ 2 * τ.im) = E at hexp ⊢
    generalize τ.im ^ (-(1 / 2 : ℝ)) = Y
    push_cast
    rw [hnorm]
    rw [map_inv₀]
    calc 1 / s * cexp (π * I * w ^ 2 / τ) * ((conj τ)⁻¹ * (↑√2 * (s * conj s * ↑Y) * ↑E' *
          (I * conj s * cexp (-π * I * conj w ^ 2 / conj τ) *
            jacobiTheta (conj w) (-conj τ)))) +
          ↑√2 * ↑Y * ↑E * jacobiTheta (conj w) (-conj τ)
        = ↑√2 * ↑Y * jacobiTheta (conj w) (-conj τ) *
            ((cexp (π * I * w ^ 2 / τ) * cexp (-π * I * conj w ^ 2 / conj τ) * ↑E') *
              (I * conj s ^ 2 / conj τ) + ↑E) := by field_simp
      _ = 0 := by
        rw [hexp, hs2]; field_simp
        linear_combination (↑√2 * ↑Y * jacobiTheta (conj w) (-conj τ) * ↑E) * I_sq
  have hdiff : Differentiable ℂ htil := fun w ↦
    (wirtingerUBar_eq_zero_iff (hdiffR w)).1 (hwirt w)
  -- Step 4: Proposition 2.2.11
  have := congrFun (mordellH_unique τ hτ htil hdiff hE1 hE2) u
  simpa [hdef] using this

end MockTheta.LerchSums
