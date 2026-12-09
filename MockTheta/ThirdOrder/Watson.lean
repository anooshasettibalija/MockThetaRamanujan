import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.ThirdOrder.Defs
import MockTheta.ThirdOrder.Appell

/-!
# Watson's transformation theorem

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.3 Watson's transformation theorem (Theorem `p2:thm:watson`).

For `Re α > 0`, `q = e^{-α}`: the integral `J₁(α) = ∫_0^∞ e^{-3αx²/2} sinh(αx) / sinh(3αx/2) dx`
converges absolutely and Watson's identity relates `f(q)` to `ω(e^{-2π²/α})` and `J₁(α)`. The proof
goes through a contour representation with `π / sin πz`, residues, rearrangement, an eta value, and
the identity theorem to pass from real `α > 0` to `Re α > 0`; on the way it shows that `f` and `ω`
are holomorphic on the unit disc.

## Main declarations
* `MockTheta.ThirdOrder.watsonJ1Integrand`, `MockTheta.ThirdOrder.watsonJ1` — the integral `J₁(α)`.
* `MockTheta.ThirdOrder.watson_f_omega` — Theorem `p2:thm:watson` (Watson 1936).
* `MockTheta.ThirdOrder.thirdOrder_f_omega_differentiableOn` — `f` and `ω` are holomorphic on the unit disc.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.3.1`, `8.13.1`.

Row 8.13.1 (`p7:thm:wm`) restates Watson's transformation and uses `watson_f_omega`.
-/

namespace MockTheta.ThirdOrder

open Complex Real MeasureTheory Set
open MockTheta.LerchSums (sqrtBranch)

/-- The integrand `e^{-3αt²/2} sinh(αt) / sinh(3αt/2)` of `J₁(α)` (`p2:thm:watson`). -/
noncomputable def watsonJ1Integrand (α : ℂ) (t : ℝ) : ℂ :=
  Complex.sinh (α * t) / Complex.sinh (3 * α * t / 2) * cexp (-(3 / 2) * α * (t : ℂ) ^ 2)

/-- `J₁(α) = ∫_0^∞ e^{-3αx²/2} sinh(αx) / sinh(3αx/2) dx` (`p2:thm:watson`). -/
noncomputable def watsonJ1 (α : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), watsonJ1Integrand α t

/-! ### Staged proof of row 3.3.1, Step 8 (a): absolute convergence of `J₁` for `Re α > 0` -/

private lemma wt_sq_norm_sinh (u v : ℝ) :
    ‖Complex.sinh (u + v * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.sin v ^ 2 := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_cos, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  nlinarith [h1, h2]

private lemma wt_sq_norm_cosh (u v : ℝ) :
    ‖Complex.cosh (u + v * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.cos v ^ 2 := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_cos, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  nlinarith [h1, h2]

/-- `|sinh w| ≥ |sinh (Re w)|`. -/
private lemma wt_sinh_re_le (w : ℂ) : |Real.sinh w.re| ≤ ‖Complex.sinh w‖ := by
  have h := wt_sq_norm_sinh w.re w.im
  rw [re_add_im] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin w.im)])

/-- `|cosh w| ≤ cosh (Re w)`. -/
private lemma wt_norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  have h := wt_sq_norm_cosh w.re w.im
  rw [re_add_im] at h
  have h1 := Real.cosh_sq w.re
  have h2 := Real.cos_sq_le_one w.im
  have hc := Real.cosh_pos w.re
  nlinarith [norm_nonneg (Complex.cosh w)]

/-- `|sinh z| ≤ |z| cosh (Re z)`. -/
private lemma wt_norm_sinh_le (z : ℂ) : ‖Complex.sinh z‖ ≤ ‖z‖ * Real.cosh z.re := by
  let s : Set ℂ := {w | |w.re| ≤ |z.re|}
  have hsdef : ∀ w, w ∈ s ↔ |w.re| ≤ |z.re| := fun w => Iff.rfl
  have hs : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    show |(a • x + b • y).re| ≤ |z.re|
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc |a * x.re + b * y.re| ≤ a * |x.re| + b * |y.re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |z.re| + b * |z.re| :=
          add_le_add (mul_le_mul_of_nonneg_left ((hsdef x).1 hx) ha)
            (mul_le_mul_of_nonneg_left ((hsdef y).1 hy) hb)
      _ = |z.re| := by rw [← add_mul, hab, one_mul]
  have h0 : (0 : ℂ) ∈ s := (hsdef 0).2 (by simp)
  have hz : z ∈ s := (hsdef z).2 le_rfl
  have := hs.norm_image_sub_le_of_norm_deriv_le (f := Complex.sinh) (𝕜 := ℂ)
    (fun x _ => Complex.differentiable_sinh x) (fun x hx => by
      rw [Complex.deriv_sinh]
      exact (wt_norm_cosh_le x).trans (Real.cosh_le_cosh.2 ((hsdef x).1 hx))) h0 hz
  rw [Complex.sinh_zero, sub_zero, sub_zero] at this
  linarith [this, mul_comm (Real.cosh z.re) ‖z‖]

/-- Uniform bound for the integrand of `J₁` on `{a ≤ Re α, |α| ≤ A}`. -/
private lemma wt_bound {α : ℂ} {a A : ℝ} (ha : 0 < a) (hre : a ≤ α.re) (hA : ‖α‖ ≤ A) {t : ℝ}
    (ht : 0 < t) :
    ‖watsonJ1Integrand α t‖ ≤ 2 * A / (3 * a) * Real.exp (A * t - 3 / 2 * a * t ^ 2) := by
  unfold watsonJ1Integrand
  have hre0 : 0 < α.re := lt_of_lt_of_le ha hre
  have hαA : α.re ≤ A := (Complex.re_le_norm α).trans hA
  have hA0 : 0 < A := lt_of_lt_of_le hre0 hαA
  have hcosh : Real.cosh (α.re * t) ≤ Real.cosh (A * t) :=
    Real.cosh_le_cosh.2 (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; nlinarith)
  have hnum : ‖Complex.sinh (α * t)‖ ≤ A * t * Real.exp (A * t) := by
    refine (wt_norm_sinh_le _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hre' : (α * (t : ℂ)).re = α.re * t := by simp
    rw [hre']
    have hce : Real.cosh (A * t) ≤ Real.exp (A * t) := by
      rw [Real.cosh_eq]
      have h2 : Real.exp (-(A * t)) ≤ Real.exp (A * t) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    have hfin : ‖α‖ * t * Real.cosh (α.re * t) ≤ A * t * Real.exp (A * t) := by
      gcongr
      exact hcosh.trans hce
    exact hfin
  have hden : 3 * a * t / 2 ≤ ‖Complex.sinh (3 * α * t / 2)‖ := by
    refine le_trans ?_ (wt_sinh_re_le _)
    have h1 : (3 * α * (t : ℂ) / 2).re = 3 * α.re * t / 2 := by simp <;> ring
    rw [h1, abs_of_pos (Real.sinh_pos_iff.2 (by positivity))]
    exact le_trans (by nlinarith) (Real.self_le_sinh_iff.2 (by positivity))
  have hexpe : -(3 / 2) * α * (t : ℂ) ^ 2 = ((-(3 / 2) * t ^ 2 : ℝ) : ℂ) * α := by
    push_cast; ring
  have hexp : ‖cexp (-(3 / 2) * α * (t : ℂ) ^ 2)‖ ≤ Real.exp (-(3 / 2) * a * t ^ 2) := by
    rw [Complex.norm_exp, hexpe, Complex.re_ofReal_mul]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg t]
  have hden0 : 0 < 3 * a * t / 2 := by positivity
  rw [norm_mul, norm_div]
  have hn0 : (0 : ℝ) ≤ A * t * Real.exp (A * t) := by positivity
  refine (mul_le_mul (div_le_div₀ hn0 hnum hden0 hden) hexp (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  rw [show A * t - 3 / 2 * a * t ^ 2 = A * t + -(3 / 2) * a * t ^ 2 by ring, Real.exp_add]
  field_simp

private lemma wt_dom_integrable {a A : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ 2 * A / (3 * a) * Real.exp (A * t - 3 / 2 * a * t ^ 2)) (Ioi 0) := by
  have hg := (integrable_exp_neg_mul_sq (b := 3 / 2 * a) (by positivity)).comp_sub_right (A / (3 * a))
  have heq : (fun t : ℝ ↦ 2 * A / (3 * a) * Real.exp (A * t - 3 / 2 * a * t ^ 2)) =
      fun t ↦ (2 * A / (3 * a) * Real.exp (A ^ 2 / (6 * a))) *
        Real.exp (-(3 / 2 * a) * (t - A / (3 * a)) ^ 2) := by
    funext t
    rw [mul_assoc (2 * A / (3 * a)), ← Real.exp_add]
    congr 2
    field_simp; ring
  rw [heq]
  exact (hg.const_mul _).integrableOn

/-- **Stage (Watson, Step 8)**: the integral `J₁(α)` converges absolutely for `Re α > 0`. -/
private lemma wt_integrable {α : ℂ} (hα : 0 < α.re) : IntegrableOn (watsonJ1Integrand α) (Ioi 0) := by
  have hc : ContinuousOn (watsonJ1Integrand α) (Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hne : Complex.sinh (3 * α * t / 2) ≠ 0 := by
      intro h0
      have := wt_sinh_re_le (3 * α * t / 2)
      rw [h0, norm_zero] at this
      have h1 : (3 * α * (t : ℂ) / 2).re = 3 * α.re * t / 2 := by simp <;> ring
      rw [h1, abs_of_pos (Real.sinh_pos_iff.2 (by positivity))] at this
      linarith [Real.sinh_pos_iff.2 (show 0 < 3 * α.re * t / 2 by positivity)]
    unfold watsonJ1Integrand
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : Continuous fun t : ℝ ↦ Complex.sinh (α * t) :=
      Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_ofReal)
    have c2 : Continuous fun t : ℝ ↦ Complex.sinh (3 * α * t / 2) :=
      Complex.continuous_sinh.comp ((continuous_const.mul Complex.continuous_ofReal).div_const _)
    have c3 : Continuous fun t : ℝ ↦ cexp (-(3 / 2) * α * (t : ℂ) ^ 2) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
    exact (c1.continuousAt.div c2.continuousAt hne).mul c3.continuousAt
  refine (wt_dom_integrable (a := α.re) (A := ‖α‖) hα).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  exact wt_bound hα le_rfl le_rfl ht

/-! ### Staged proof of row 3.3.1, Step 8 (b): `J₁` is holomorphic on `Re α > 0` -/

open Metric Filter Topology in
/-- Holomorphy of a parametric integral from a uniform bound on a closed ball (Cauchy estimates);
a copy of the helper of the same name in `ThirdOrder/Vector.lean`. -/
private lemma wt_differentiableAt_integral_of_holo {S : Set ℝ} (hS : MeasurableSet S)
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


private lemma wt_sinh_ne {α : ℂ} (hα : 0 < α.re) {t : ℝ} (ht : 0 < t) :
    Complex.sinh (3 * α * t / 2) ≠ 0 := by
  intro h0
  have := wt_sinh_re_le (3 * α * t / 2)
  rw [h0, norm_zero] at this
  have h1 : (3 * α * (t : ℂ) / 2).re = 3 * α.re * t / 2 := by simp <;> ring
  rw [h1, abs_of_pos (Real.sinh_pos_iff.2 (by positivity))] at this
  linarith [Real.sinh_pos_iff.2 (show 0 < 3 * α.re * t / 2 by positivity)]

open Metric in
/-- **Stage (Watson, Step 8)**: `J₁` is holomorphic on `Re α > 0`. -/
private lemma wt_differentiableAt {α₀ : ℂ} (hα₀ : 0 < α₀.re) : DifferentiableAt ℂ watsonJ1 α₀ := by
  set r := α₀.re / 4 with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ α ∈ closedBall α₀ (2 * r), α₀.re / 2 ≤ α.re ∧ ‖α‖ ≤ ‖α₀‖ + 2 * r := by
    intro α hα
    rw [mem_closedBall, dist_eq_norm] at hα
    have h1 := Complex.abs_re_le_norm (α - α₀)
    rw [Complex.sub_re] at h1
    constructor
    · have := (abs_le.1 (h1.trans hα)).1; linarith
    · calc ‖α‖ = ‖(α - α₀) + α₀‖ := by ring_nf
        _ ≤ ‖α - α₀‖ + ‖α₀‖ := norm_add_le _ _
        _ ≤ ‖α₀‖ + 2 * r := by linarith
  have hpos : ∀ α ∈ closedBall α₀ (2 * r), 0 < α.re := fun α hα => by
    linarith [(hball α hα).1]
  unfold watsonJ1
  refine wt_differentiableAt_integral_of_holo measurableSet_Ioi hr0 (fun t ht => ?_) (fun α hα => ?_)
    (wt_dom_integrable (a := α₀.re / 2) (A := ‖α₀‖ + 2 * r) (by positivity))
    (fun t ht α hα => wt_bound (by positivity) (hball α hα).1 (hball α hα).2 ht)
  · intro α hα
    have ht0 : (0 : ℝ) < t := ht
    have d1 : DifferentiableAt ℂ (fun σ : ℂ ↦ Complex.sinh (σ * t)) α :=
      Complex.differentiable_sinh.differentiableAt.comp α (differentiableAt_id.mul_const _)
    have d2 : DifferentiableAt ℂ (fun σ : ℂ ↦ Complex.sinh (3 * σ * t / 2)) α :=
      Complex.differentiable_sinh.differentiableAt.comp α
        (((differentiableAt_id.const_mul (3 : ℂ)).mul_const _).div_const _)
    have d3 : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (-(3 / 2) * σ * (t : ℂ) ^ 2)) α :=
      Complex.differentiable_exp.differentiableAt.comp α
        ((differentiableAt_id.const_mul _).mul_const _)
    exact ((d1.div d2 (wt_sinh_ne (hpos α hα) ht0)).mul d3).differentiableWithinAt
  · exact (wt_integrable (hpos α hα)).aestronglyMeasurable

/-! ### Staged proof of row 3.3.1, Step 8 (c): `f` and `ω` are holomorphic on `|q| < 1` -/

/-- Copy of `poch3_inv_norm_bdd` (`ThirdOrder/Defs.lean`). -/
private theorem wt_poch_inv_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q s : ℂ), ‖q‖ ≤ r → ‖s‖ = 1 → ∀ (a d k : ℕ), 1 ≤ a → 1 ≤ d →
      ‖(BaileyChain.qPochhammer (s * q ^ a) (q ^ d) k)⁻¹‖ ≤ M := by
  let f : ℕ → ℝ := fun j ↦ 1 - r ^ (j + 1)
  have hf_pos : ∀ j : ℕ, 0 < f j := fun j ↦ by
    simp only [f]; have h : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j); linarith
  have hf_le1 : ∀ j : ℕ, f j ≤ 1 := fun j ↦ by
    simp only [f]; linarith [pow_nonneg hr0 (j + 1)]
  have hsum : Summable (fun j : ℕ ↦ ‖-(r ^ (j + 1))‖) := by
    have hgeom : Summable (fun j : ℕ ↦ r * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left r
    refine hgeom.congr fun j ↦ ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), pow_succ']
  have hmult : Multipliable f :=
    multipliable_one_sub_of_summable (f := fun j : ℕ ↦ r ^ (j + 1)) (by
      simpa only [norm_neg] using hsum)
  have hP_ne : (∏' j : ℕ, f j) ≠ 0 := by
    have hterm : ∀ j : ℕ, 1 + -(r ^ (j + 1)) ≠ 0 := fun j ↦ by
      have := hf_pos j; simp only [f] at this; linarith
    simpa only [f, sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hterm hsum
  have hP_pos : 0 < ∏' j : ℕ, f j :=
    lt_of_le_of_ne (tprod_nonneg fun j ↦ (hf_pos j).le) (Ne.symm hP_ne)
  have hanti : Antitone (fun k : ℕ ↦ ∏ j ∈ Finset.range k, f j) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hf_pos j).le) (hf_le1 k)
  have hP_le : ∀ k : ℕ, ∏' j : ℕ, f j ≤ ∏ j ∈ Finset.range k, f j := fun k ↦
    hanti.le_of_tendsto hmult.hasProd.tendsto_prod_nat k
  refine ⟨(∏' j : ℕ, f j)⁻¹, inv_pos.mpr hP_pos, fun q s hqr hs a d k ha hd ↦ ?_⟩
  have hlow : ∏' j : ℕ, f j ≤ ‖BaileyChain.qPochhammer (s * q ^ a) (q ^ d) k‖ := by
    refine (hP_le k).trans ?_
    induction k with
    | zero => simp [BaileyChain.qPochhammer]
    | succ k ih =>
      rw [Finset.prod_range_succ, MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul]
      have hfac : f k ≤ ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖ := by
        have h1 : ‖s * q ^ a * (q ^ d) ^ k‖ ≤ r ^ (k + 1) := by
          rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
          have hle1 : ‖q‖ ^ (a + d * k) ≤ r ^ (a + d * k) :=
            pow_le_pow_left₀ (norm_nonneg q) hqr _
          have hidx : k + 1 ≤ a + d * k := by nlinarith
          exact hle1.trans (pow_le_pow_of_le_one hr0 hr1.le hidx)
        have htri : 1 - ‖s * q ^ a * (q ^ d) ^ k‖ ≤ ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖ := by
          simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (s * q ^ a * (q ^ d) ^ k)
        simp only [f]; linarith
      exact mul_le_mul ih hfac (hf_pos k).le (norm_nonneg _)
  rw [norm_inv]
  exact inv_anti₀ hP_pos hlow

private lemma wt_poch_ne {q s : ℂ} (hq : ‖q‖ < 1) (hs : ‖s‖ = 1) (a d k : ℕ) (ha : 1 ≤ a) :
    BaileyChain.qPochhammer (s * q ^ a) (q ^ d) k ≠ 0 := by
  unfold BaileyChain.qPochhammer
  rw [Finset.prod_ne_zero_iff]
  intro j _ h0
  have h1 : ‖s * q ^ a * (q ^ d) ^ j‖ < 1 := by
    rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have : s * q ^ a * (q ^ d) ^ j = 1 := by linear_combination -h0
  rw [this, norm_one] at h1; exact lt_irrefl _ h1

private lemma wt_poch_diff (s : ℂ) (a d k : ℕ) :
    Differentiable ℂ (fun q : ℂ ↦ BaileyChain.qPochhammer (s * q ^ a) (q ^ d) k) := by
  unfold BaileyChain.qPochhammer
  fun_prop

/-- Holomorphy of a series `∑ q^{e n} / (s q^a; q^d)_{m n}^2` on the unit disc. -/
private lemma wt_series_diff (s : ℂ) (hs : ‖s‖ = 1) (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (e m : ℕ → ℕ) (he : ∀ n, n ≤ e n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) / BaileyChain.qPochhammer (s * q ^ a) (q ^ d) (m n) ^ 2)
      (Metric.ball 0 1) := by
  intro q₀ hq₀
  rw [Metric.mem_ball, dist_zero_right] at hq₀
  set r := (‖q₀‖ + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hq₀r : ‖q₀‖ < r := by linarith
  obtain ⟨M, hM, hMb⟩ := wt_poch_inv_bdd hr0 hr1
  have hU : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hD : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) /
      BaileyChain.qPochhammer (s * q ^ a) (q ^ d) (m n) ^ 2) (Metric.ball 0 r) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n ↦ M ^ 2 * r ^ n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _) (fun n => ?_) hU (fun n q hq => ?_)
    · intro q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact ((differentiableAt_id.pow _).div ((wt_poch_diff s a d (m n)).differentiableAt.pow 2)
        (pow_ne_zero _ (wt_poch_ne (by linarith) hs a d (m n) ha))).differentiableWithinAt
    · rw [Metric.mem_ball, dist_zero_right] at hq
      rw [norm_div, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow, mul_comm]
      have h1 : ‖q‖ ^ (e n) ≤ r ^ n :=
        (pow_le_pow_left₀ (norm_nonneg q) hq.le _).trans
          (pow_le_pow_of_le_one hr0 hr1.le (he n))
      have h2 : ‖BaileyChain.qPochhammer (s * q ^ a) (q ^ d) (m n)‖⁻¹ ≤ M := by
        rw [← norm_inv]; exact hMb q s hq.le hs a d (m n) ha hd
      have h3 : ‖BaileyChain.qPochhammer (s * q ^ a) (q ^ d) (m n)‖⁻¹ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      exact mul_le_mul h3 h1 (by positivity) (by positivity)
  exact (hD.differentiableAt (hU.mem_nhds (by simpa using hq₀r))).differentiableWithinAt

/-- **Stage (Watson, Step 8)**: `f` and `ω` are holomorphic on the unit disc. -/
private lemma wt_thirdOrder_diff :
    DifferentiableOn ℂ (thirdOrder .f) (Metric.ball 0 1) ∧
    DifferentiableOn ℂ (thirdOrder .omega) (Metric.ball 0 1) := by
  constructor
  · have := wt_series_diff (-1) (by simp) 1 1 le_rfl le_rfl (fun n ↦ n ^ 2) (fun n ↦ n)
      (fun n => by nlinarith)
    refine this.congr fun q _ => ?_
    unfold thirdOrder thirdOrderTerm
    simp
  · have := wt_series_diff 1 (by simp) 1 2 le_rfl (by norm_num) (fun n ↦ 2 * n * (n + 1))
      (fun n ↦ n + 1) (fun n => by nlinarith)
    refine this.congr fun q _ => ?_
    unfold thirdOrder thirdOrderTerm
    simp

/-! ### Staged proof of row 3.3.1, Step 8 (d): from real `α > 0` to `Re α > 0` (identity theorem) -/

private lemma wt_sqrt_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (sqrtBranch w).re := by
  have hnn : 0 ≤ (sqrtBranch w).re := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hsq := MockTheta.LerchSums.sqrtBranch_sq w
    have := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, ← h] at this
    nlinarith [sq_nonneg (sqrtBranch w).im]

private lemma wt_sqrt_diff {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ sqrtBranch w := by
  have : sqrtBranch = fun z ↦ z ^ (2⁻¹ : ℂ) := by
    funext z; rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]
  rw [this]
  exact differentiableAt_id.cpow_const (Or.inl hw)

private lemma wt_re_div_pos {c : ℝ} (hc : 0 < c) {α : ℂ} (hα : 0 < α.re) : 0 < ((c : ℂ) / α).re := by
  have hα0 : α ≠ 0 := fun h => by rw [h] at hα; simp at hα
  have e : ((c : ℂ) / α).re = c * α.re / Complex.normSq α := by
    rw [Complex.div_re]; simp
  rw [e]
  exact div_pos (mul_pos hc hα) (Complex.normSq_pos.2 hα0)

private lemma wt_exp_neg_mem {z : ℂ} (hz : 0 < z.re) : cexp (-z) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
  simp only [Complex.neg_re]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- The left side of Watson's identity. -/
private noncomputable def wtL (α : ℂ) : ℂ := cexp (α / 24) * thirdOrder .f (cexp (-α))

/-- The right side of Watson's identity (first form). -/
private noncomputable def wtR (α : ℂ) : ℂ :=
  2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
    thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) + 4 * sqrtBranch (3 * α / (2 * π)) * watsonJ1 α

private lemma wt_H_open : IsOpen {α : ℂ | 0 < α.re} := isOpen_lt continuous_const Complex.continuous_re

private lemma wtL_diff : DifferentiableOn ℂ wtL {α : ℂ | 0 < α.re} := by
  intro α hα
  have hα' : 0 < α.re := hα
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold wtL
  refine (Complex.differentiable_exp.differentiableAt.comp α (differentiableAt_id.div_const _)).mul ?_
  have hm := wt_exp_neg_mem hα'
  exact DifferentiableAt.comp (g := thirdOrder .f) (f := fun α : ℂ ↦ cexp (-α)) α
    (wt_thirdOrder_diff.1.differentiableAt (Metric.isOpen_ball.mem_nhds hm))
    (Complex.differentiable_exp.differentiableAt.comp α differentiableAt_id.neg)

private lemma wtR_diff : DifferentiableOn ℂ wtR {α : ℂ | 0 < α.re} := by
  intro α hα
  have hα' : 0 < α.re := hα
  have hα0 : α ≠ 0 := fun h => by rw [h] at hα'; simp at hα'
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : 0 < ((2 * π : ℝ) / α : ℂ).re := wt_re_div_pos (by positivity) hα'
  have h2 : 0 < ((π ^ 2 : ℝ) / α : ℂ).re := wt_re_div_pos (by positivity) hα'
  have h3 : 0 < (3 * α / (2 * π)).re := by
    rw [show 3 * α / (2 * π) = ((3 / (2 * π) : ℝ) : ℂ) * α by push_cast; field_simp,
      Complex.re_ofReal_mul]
    positivity
  have e1 : (2 * π / α : ℂ) = ((2 * π : ℝ) : ℂ) / α := by push_cast; ring
  have e2 : (2 * (π ^ 2 / α) : ℂ) = 2 * (((π ^ 2 : ℝ) : ℂ) / α) := by push_cast; ring
  have hinv : DifferentiableAt ℂ (fun α : ℂ ↦ 1 / α) α :=
    (differentiableAt_const _).div differentiableAt_id hα0
  have hd1 : DifferentiableAt ℂ (fun α : ℂ ↦ sqrtBranch (2 * π / α)) α :=
    (wt_sqrt_diff (by rw [e1]; exact h1)).comp α ((differentiableAt_const _).div differentiableAt_id hα0)
  have hd2 : DifferentiableAt ℂ (fun α : ℂ ↦ cexp (-4 * (π ^ 2 / α) / 3)) α :=
    Complex.differentiable_exp.differentiableAt.comp α
      (((differentiableAt_const _).mul ((differentiableAt_const _).div differentiableAt_id hα0)).div_const _)
  have h2' : 0 < (2 * (π ^ 2 / α) : ℂ).re := by
    rw [e2]
    have : (2 * (((π ^ 2 : ℝ) : ℂ) / α)).re = 2 * (((π ^ 2 : ℝ) : ℂ) / α).re := by
      simp [Complex.mul_re]
    rw [this]; linarith
  have hm : cexp (-2 * (π ^ 2 / α)) ∈ Metric.ball (0 : ℂ) 1 := by
    have := wt_exp_neg_mem h2'
    rwa [show -(2 * (π ^ 2 / α)) = -2 * (π ^ 2 / α) by ring] at this
  have hq : DifferentiableAt ℂ (fun α : ℂ ↦ (π : ℂ) ^ 2 / α) α :=
    (differentiableAt_const ((π : ℂ) ^ 2)).div differentiableAt_id hα0
  have hlin : DifferentiableAt ℂ (fun α : ℂ ↦ -2 * ((π : ℂ) ^ 2 / α)) α :=
    (differentiableAt_const (-2 : ℂ)).mul hq
  have hinner : DifferentiableAt ℂ (fun α : ℂ ↦ cexp (-2 * ((π : ℂ) ^ 2 / α))) α :=
    Complex.differentiable_exp.differentiableAt.comp α hlin
  have hω : DifferentiableAt ℂ (thirdOrder .omega) (cexp (-2 * ((π : ℂ) ^ 2 / α))) :=
    wt_thirdOrder_diff.2.differentiableAt (Metric.isOpen_ball.mem_nhds hm)
  have hd3 : DifferentiableAt ℂ (fun α : ℂ ↦ thirdOrder .omega (cexp (-2 * (π ^ 2 / α)))) α :=
    DifferentiableAt.comp (g := thirdOrder .omega) (f := fun α : ℂ ↦ cexp (-2 * ((π : ℂ) ^ 2 / α)))
      α hω hinner
  have hd4 : DifferentiableAt ℂ (fun α : ℂ ↦ sqrtBranch (3 * α / (2 * π))) α :=
    (wt_sqrt_diff h3).comp α ((differentiableAt_id.const_mul _).div_const _)
  have hd5 : DifferentiableAt ℂ watsonJ1 α := wt_differentiableAt hα'
  have hA : DifferentiableAt ℂ (fun α : ℂ ↦ 2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
      thirdOrder .omega (cexp (-2 * (π ^ 2 / α)))) α :=
    (((differentiableAt_const _).mul hd1).mul hd2).mul hd3
  have hB : DifferentiableAt ℂ (fun α : ℂ ↦ 4 * sqrtBranch (3 * α / (2 * π)) * watsonJ1 α) α :=
    ((differentiableAt_const _).mul hd4).mul hd5
  exact hA.add hB

open Filter Topology in
/-- **Stage (Watson, Step 8)**: the identity for real `α > 0` implies it for `Re α > 0`. -/
private lemma wt_extend (hreal : ∀ x : ℝ, 0 < x → wtL x = wtR x) {α : ℂ} (hα : 0 < α.re) :
    wtL α = wtR α := by
  have hpre : IsPreconnected {α : ℂ | 0 < α.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  have h1 : (1 : ℂ) ∈ {α : ℂ | 0 < α.re} := show (0 : ℝ) < (1 : ℂ).re by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), wtL z = wtR z := by
    have hlim : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at this
        have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp this
        rw [Complex.ofReal_one] at h
        exact h
      · show ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) ≠ 1
        intro h
        have h2 := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at h2
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    exact hlim.frequently (Frequently.of_forall fun n => hreal _ (by positivity))
  exact (wtL_diff.analyticOnNhd wt_H_open).eqOn_of_preconnected_of_frequently_eq
    (wtR_diff.analyticOnNhd wt_H_open) hpre h1 hfreq hα

/-- The two right-hand sides of Watson's identity agree. -/
private lemma wt_sqrt6 {α : ℂ} (hα : 0 < α.re) :
    2 * sqrtBranch (6 * α / π) = 4 * sqrtBranch (3 * α / (2 * π)) := by
  have h3 : 0 < (3 * α / (2 * π)).re := by
    rw [show 3 * α / (2 * π) = ((3 / (2 * π) : ℝ) : ℂ) * α by push_cast; field_simp,
      Complex.re_ofReal_mul]
    positivity
  have := MockTheta.LerchSums.sqrtBranch_eq_of_sq (v := 2 * sqrtBranch (3 * α / (2 * π)))
    (w := 6 * α / π) (by simp; linarith [wt_sqrt_re_pos h3]) (by
      rw [mul_pow, MockTheta.LerchSums.sqrtBranch_sq]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; ring)
  rw [this]; ring

/-! ### Staged proof of row 3.3.1, Step 6: `Ξ` is an eta value -/

private lemma wt_sin3 (j : ℕ) :
    Real.sin ((2 * (3 * j : ℕ) + 1) * π / 3) = Real.sqrt 3 / 2 ∧
    Real.sin ((2 * (3 * j + 1 : ℕ) + 1) * π / 3) = 0 ∧
    Real.sin ((2 * (3 * j + 2 : ℕ) + 1) * π / 3) = -(Real.sqrt 3 / 2) := by
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 * (3 * (j : ℝ)) + 1) * π / 3 = π / 3 + (j : ℕ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three]
  · rw [show (2 * (3 * (j : ℝ) + 1) + 1) * π / 3 = ((2 * j + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_nat_mul_pi]
  · rw [show (2 * (3 * (j : ℝ) + 2) + 1) * π / 3 = -(π / 3) + ((j + 1 : ℕ) : ℝ) * (2 * π) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_three]

private lemma wt_exp_sq_summable {β : ℝ} (hβ : 0 < β) (a b : ℕ) (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-((a * j + b : ℕ) : ℝ) ^ 2 * β / 6)) := by
  have hgeo : Summable (fun j : ℕ ↦ Real.exp (-β / 6) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) hgeo
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have h1 : (j : ℝ) ≤ ((a * j + b : ℕ) : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp
    · have hx : (j : ℝ) ≤ ((a * j + b : ℕ) : ℝ) := by
        have : j ≤ a * j + b := by nlinarith
        exact_mod_cast this
      have hx1 : (1 : ℝ) ≤ ((a * j + b : ℕ) : ℝ) := by
        have : 1 ≤ a * j + b := by nlinarith
        exact_mod_cast this
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ β / 6 by positivity)]

/-- The exponential `e^{-m²β/6}` as a complex number, `β = π²/α`. -/
private noncomputable def wtE (α : ℝ) (m : ℝ) : ℂ := (Real.exp (-m ^ 2 * (π ^ 2 / α) / 6) : ℂ)

/-- **Stage (Watson, Step 6)**: `Ξ = (√3/2) η(2πi/α)`, where
`Ξ = ∑_{n ≥ 0} (-1)ⁿ sin((2n+1)π/3) e^{-(2n+1)²β/6}`. -/
private lemma wt_Xi {α : ℝ} (hα : 0 < α) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (Real.sin ((2 * n + 1) * π / 3) : ℂ) * wtE α (2 * n + 1))
      ((Real.sqrt 3 / 2 : ℂ) * LerchSums.eta (2 * π * I / α)) := by
  have hβ0 : 0 < π ^ 2 / α := by positivity
  have hnorm : ∀ m : ℝ, ‖wtE α m‖ = Real.exp (-m ^ 2 * (π ^ 2 / α) / 6) := fun m => by
    rw [wtE, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  -- the pentagonal series at `σ = 2πi/α`
  have hσ : 0 < (2 * π * I / (α : ℂ)).im := by
    rw [show 2 * π * I / (α : ℂ) = ((2 * π / α : ℝ) : ℂ) * I by push_cast; ring]
    simp; positivity
  have hpent := (pentagonal).2 (2 * π * I / α) hσ
  have hterm : ∀ k : ℤ, (-1 : ℂ) ^ k *
      cexp (2 * π * I * (2 * π * I / α) * ((6 * k + 1 : ℤ) : ℂ) ^ 2 / 24) =
      (-1 : ℂ) ^ k * wtE α (6 * k + 1) := by
    intro k
    rw [wtE, Complex.ofReal_exp]
    congr 2
    have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  simp_rw [hterm] at hpent
  -- the two halves of the `ℤ`-sum
  have hsA : Summable (fun j : ℕ ↦ (-1 : ℂ) ^ j * wtE α (6 * j + 1)) := by
    refine Summable.of_norm_bounded (wt_exp_sq_summable hβ0 6 1 (by norm_num)) fun j => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm]; push_cast; rfl
  have hsB : Summable (fun j : ℕ ↦ -((-1 : ℂ) ^ j * wtE α (6 * j + 5))) := by
    refine Summable.of_norm_bounded (wt_exp_sq_summable hβ0 6 5 (by norm_num)) fun j => ?_
    rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm]; push_cast; rfl
  have hZ1 : HasSum (fun n : ℕ ↦ (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtE α (6 * k + 1)) n)
      (∑' j : ℕ, (-1 : ℂ) ^ j * wtE α (6 * j + 1)) := by
    have e : (fun n : ℕ ↦ (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtE α (6 * k + 1)) n) =
        fun j : ℕ ↦ (-1 : ℂ) ^ j * wtE α (6 * j + 1) := by
      funext n
      show (-1 : ℂ) ^ (n : ℤ) * wtE α (6 * ((n : ℤ) : ℝ) + 1) = (-1 : ℂ) ^ n * wtE α (6 * n + 1)
      rw [zpow_natCast, Int.cast_natCast]
    rw [e]; exact hsA.hasSum
  have hz : ∀ j : ℕ, (-1 : ℂ) ^ (-((j : ℤ) + 1)) = -(-1 : ℂ) ^ j := by
    intro j
    rw [zpow_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ]
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> norm_num
  have hZ2 : HasSum (fun n : ℕ ↦ (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtE α (6 * k + 1)) (-(n + 1)))
      (∑' j : ℕ, -((-1 : ℂ) ^ j * wtE α (6 * j + 5))) := by
    have e : (fun n : ℕ ↦ (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtE α (6 * k + 1)) (-(n + 1))) =
        fun j : ℕ ↦ -((-1 : ℂ) ^ j * wtE α (6 * j + 5)) := by
      funext j
      show (-1 : ℂ) ^ (-((j : ℤ) + 1)) * wtE α (6 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) = _
      have he : wtE α (6 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) = wtE α (6 * j + 5) := by
        unfold wtE; congr 3; push_cast; ring
      rw [hz, he]; ring
    rw [e]; exact hsB.hasSum
  have hZ := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ (-1 : ℂ) ^ k * wtE α (6 * k + 1)) hZ1 hZ2
  have hT := hpent.unique hZ
  -- the `ℕ`-sum, split by residues mod 3
  set f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (Real.sin ((2 * n + 1) * π / 3) : ℂ) *
    wtE α (2 * n + 1) with hf
  have hm1 : ∀ j : ℕ, (-1 : ℂ) ^ (3 * j) = (-1 : ℂ) ^ j := fun j => by
    rw [pow_mul]; norm_num
  have hf0 : ∀ j : ℕ, f (3 * j) = (Real.sqrt 3 / 2 : ℂ) * ((-1 : ℂ) ^ j * wtE α (6 * j + 1)) := by
    intro j
    simp only [hf]
    rw [(wt_sin3 j).1, hm1]
    push_cast
    have : (2 * (3 * (j : ℝ)) + 1) = 6 * j + 1 := by ring
    rw [this]; ring
  have hf1 : ∀ j : ℕ, f (3 * j + 1) = 0 := by
    intro j
    simp only [hf]
    rw [(wt_sin3 j).2.1]; simp
  have hf2 : ∀ j : ℕ, f (3 * j + 2) = (Real.sqrt 3 / 2 : ℂ) * -((-1 : ℂ) ^ j * wtE α (6 * j + 5)) := by
    intro j
    simp only [hf]
    rw [(wt_sin3 j).2.2, pow_add, hm1]
    push_cast
    have : (2 * (3 * (j : ℝ) + 2) + 1) = 6 * j + 5 := by ring
    rw [this]; ring
  set fA : ℕ → ℂ := fun n ↦ if n % 3 = 0 then f n else 0
  set fB : ℕ → ℂ := fun n ↦ if n % 3 = 2 then f n else 0
  have hsplit : f = fun n ↦ fA n + fB n := by
    funext n
    simp only [fA, fB]
    have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3 with h | h | h
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      rw [show n = 3 * (n / 3) + 1 by omega, hf1]
    · rw [if_neg (by omega), if_pos h, zero_add]
  have hinj0 : Function.Injective (fun j : ℕ ↦ 3 * j) := fun a b h => by simpa using h
  have hinj2 : Function.Injective (fun j : ℕ ↦ 3 * j + 2) := fun a b h => by simpa using h
  have hfA : HasSum fA ((Real.sqrt 3 / 2 : ℂ) * ∑' j : ℕ, (-1 : ℂ) ^ j * wtE α (6 * j + 1)) := by
    refine (hinj0.hasSum_iff fun n hn => ?_).1 ?_
    · simp only [fA]; rw [if_neg]; intro h; exact hn ⟨n / 3, by simp only; omega⟩
    · convert hsA.hasSum.mul_left (Real.sqrt 3 / 2 : ℂ) using 1
      funext j; simp only [Function.comp, fA]; rw [if_pos (by omega), hf0]
  have hfB : HasSum fB ((Real.sqrt 3 / 2 : ℂ) * ∑' j : ℕ, -((-1 : ℂ) ^ j * wtE α (6 * j + 5))) := by
    refine (hinj2.hasSum_iff fun n hn => ?_).1 ?_
    · simp only [fB]; rw [if_neg]; intro h; exact hn ⟨n / 3, by simp only; omega⟩
    · convert hsB.hasSum.mul_left (Real.sqrt 3 / 2 : ℂ) using 1
      funext j; simp only [Function.comp, fB]; rw [if_pos (by omega), hf2]
  have hfin := hfA.add hfB
  rw [← hsplit, ← mul_add, ← hT] at hfin
  exact hfin

/-! ### Staged proof of row 3.3.1, Step 4: the residue sum is `ω` -/

private lemma wt_zpow_g3 {x : ℂ} (hx : x ≠ 0) (n : ℤ) :
    (x ^ 4) ^ (3 * n * (n + 1) / 2) = x ^ (6 * n * (n + 1)) := by
  have h2 : (2 : ℤ) ∣ 3 * n * (n + 1) := by
    have : (2 : ℤ) ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; ring⟩
      · exact ⟨n * (k + 1), by rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := this; exact ⟨3 * m, by rw [mul_assoc, hm]; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0), ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast; linear_combination -2 * hm

/-- **Stage (Watson, Step 4)**: the residue lattice sum is `ω(x²)(x⁴;x⁴)_∞`. -/
private lemma wt_S {x : ℂ} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦ (-1 : ℂ) ^ p * x ^ (6 * p * (p + 1)) * (1 + x ^ (4 * p + 2)) /
        (1 - x ^ (4 * p + 2)))
      (thirdOrder .omega (x ^ 2) * BaileyChain.qPochhammerInf (x ^ 4) (x ^ 4)) := by
  have hx : x ≠ 0 := norm_pos_iff.1 hx0
  have hQ0 : 0 < ‖x ^ 4‖ := by rw [norm_pow]; positivity
  have hQ1 : ‖x ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx1 (by norm_num)
  have hq0 : 0 < ‖x ^ 2‖ := by rw [norm_pow]; positivity
  have hq1 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx1 (by norm_num)
  have hω := (g3_omega_f hq0 hq1).1
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at hω
  have hζ : ∀ n : ℤ, x ^ 2 ≠ (x ^ 4) ^ n := by
    intro n h
    have := congrArg norm h
    rw [norm_pow, norm_zpow, norm_pow] at this
    have hlt : ‖x‖ ^ 2 ≠ (‖x‖ ^ 4) ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      intro h'
      have hinj := zpow_right_injective₀ hx0 (ne_of_lt hx1)
      have := hinj h'
      omega
    exact hlt this
  have hsum := g3_summable hQ0 hQ1 (pow_ne_zero 2 hx) hζ
  have hPne : BaileyChain.qPochhammerInf (x ^ 4) (x ^ 4) ≠ 0 :=
    BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1
  have htot : ∑' n : ℤ, g3Term (x ^ 2) (x ^ 4) n =
      thirdOrder .omega (x ^ 2) * BaileyChain.qPochhammerInf (x ^ 4) (x ^ 4) := by
    rw [hω, g3]; field_simp
  rw [← htot]
  have hfold := (hsum.of_norm).hasSum.nat_add_neg_add_one
  convert hfold using 1
  funext p
  -- the pair `p, -(p+1)`
  unfold g3Term
  have hw1 : x ^ (4 * p + 2) ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact absurd this (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hx1 (by omega)))
  have hw0 : x ^ (4 * p + 2) ≠ 0 := pow_ne_zero _ hx
  rw [wt_zpow_g3 hx, wt_zpow_g3 hx]
  have e1 : (6 * ((p : ℤ)) * ((p : ℤ) + 1)) = ((6 * p * (p + 1) : ℕ) : ℤ) := by push_cast; ring
  have e2 : (6 * (-((p : ℤ) + 1)) * (-((p : ℤ) + 1) + 1)) = ((6 * p * (p + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e1, e2, zpow_natCast]
  have hneg : (-1 : ℂ) ^ (-((p : ℤ) + 1)) = -(-1 : ℂ) ^ p := by
    rw [zpow_neg, show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
    rcases neg_one_pow_eq_or ℂ p with h | h <;> rw [h] <;> norm_num
  rw [hneg, zpow_natCast]
  have hz : x ^ 2 * (x ^ 4) ^ (-((p : ℤ) + 1)) = (x ^ (4 * p + 2))⁻¹ := by
    rw [zpow_neg, show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp
    ring
  have hw : x ^ 2 * (x ^ 4) ^ (p : ℤ) = x ^ (4 * p + 2) := by rw [zpow_natCast]; ring
  rw [hz, hw]
  set w := x ^ (4 * p + 2)
  set y := x ^ (6 * p * (p + 1))
  have hw1' : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
  have hw2 : (1 : ℂ) - w⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hw1; rw [← inv_inv w, ← h, inv_one]
  field_simp
  ring

/-! ### Staged proof of row 3.3.1, Step 7 and the reduction to the core identity -/

/-- `η(σ) = e^{2πiσ/24} (Q; Q)_∞` with `Q = e^{2πiσ}`. -/
private lemma wt_eta_poch (σ : ℂ) :
    LerchSums.eta σ = cexp (2 * π * I * σ / 24) *
      BaileyChain.qPochhammerInf (cexp (2 * π * I * σ)) (cexp (2 * π * I * σ)) := by
  unfold LerchSums.eta BaileyChain.qPochhammerInf
  congr 1
  refine tprod_congr fun n => ?_
  ring

private lemma wt_sqrt_real {r : ℝ} (hr : 0 ≤ r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr,
    Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

/-- **The core of Watson's theorem** (Steps 1–3 and 5 of `p2:thm:watson`, the contour
argument), for real `α > 0`, `β = π²/α`, `x = e^{-β}`:
`f(q)(q;q)_∞ = (4π/α) x^{3/2} ∑_{p ≥ 0} (-1)^p x^{6p(p+1)} (1 + x^{4p+2})/(1 - x^{4p+2})
  + 8 J₁(α) ∑_{n ≥ 0} (-1)ⁿ sin((2n+1)π/3) x^{(2n+1)²/6}`. -/
private def wtCore (α : ℝ) : Prop :=
  thirdOrder .f (cexp (-(α : ℂ))) * BaileyChain.qPochhammerInf (cexp (-(α : ℂ))) (cexp (-(α : ℂ))) =
    (4 * π / α : ℂ) * cexp (-(3 / 2) * ((π ^ 2 / α : ℝ) : ℂ)) *
      (∑' p : ℕ, (-1 : ℂ) ^ p * cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (6 * p * (p + 1)) *
        (1 + cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2)) /
          (1 - cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2))) +
    8 * watsonJ1 α * ∑' n : ℕ, (-1 : ℂ) ^ n * (Real.sin ((2 * n + 1) * π / 3) : ℂ) * wtE α (2 * n + 1)

/-- **Stage (Watson, Step 7)**: the core identity implies Watson's identity for real `α > 0`. -/
private lemma wt_assemble {α : ℝ} (hα : 0 < α) (hcore : wtCore α) : wtL α = wtR α := by
  set β : ℝ := π ^ 2 / α with hβ
  have hβ0 : 0 < β := by positivity
  set x : ℂ := cexp (-(β : ℂ)) with hx
  have hxn : ‖x‖ = Real.exp (-β) := by rw [hx, Complex.norm_exp]; simp
  have hx0 : 0 < ‖x‖ := by rw [hxn]; exact Real.exp_pos _
  have hx1 : ‖x‖ < 1 := by rw [hxn]; exact Real.exp_lt_one_iff.2 (by linarith)
  -- Step 4 and Step 6
  have hS := (wt_S hx0 hx1).tsum_eq
  have hX := (wt_Xi hα).tsum_eq
  unfold wtCore at hcore
  rw [hS, hX] at hcore
  -- the eta values
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set τ : ℂ := I * α / (2 * π) with hτ
  have hτim : 0 < τ.im := by
    rw [hτ, show I * (α : ℂ) / (2 * π) = ((α / (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
    exact div_pos hα (by positivity)
  have hS1 : -1 / τ = 2 * π * I / α := by
    rw [hτ]; have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; try ring_nf; try rw [I_sq]; try ring
  have hIτ : -I * τ = ((α / (2 * π) : ℝ) : ℂ) := by
    rw [hτ]; push_cast; ring_nf; try (rw [I_sq]; ring)
  have hηS := (LerchSums.eta_T_and_S τ hτim).2
  rw [hS1, hIτ, wt_sqrt_real (by positivity)] at hηS
  have hq : cexp (2 * π * I * τ) = cexp (-(α : ℂ)) := by
    congr 1; rw [hτ]; have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; try ring_nf; try rw [I_sq]; try ring
  have hq1 : cexp (2 * π * I * (2 * π * I / α)) = x ^ 4 := by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; rw [hβ]; push_cast; field_simp; try ring_nf; try rw [I_sq]; try ring
  have hητ := wt_eta_poch τ
  rw [hq] at hητ
  have hηS' := wt_eta_poch (2 * π * I / α)
  rw [hq1] at hηS'
  have he24 : cexp (2 * π * I * τ / 24) = cexp (-(α : ℂ) / 24) := by
    congr 1; rw [hτ]; have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; try ring_nf; try rw [I_sq]; try ring
  have he6 : cexp (2 * π * I * (2 * π * I / α) / 24) = cexp (-((β : ℂ) / 6)) := by
    congr 1; rw [hβ]; push_cast; field_simp; try ring_nf; try rw [I_sq]; try ring
  rw [he24] at hητ
  rw [he6] at hηS'
  -- name the pieces
  have hqn : ‖cexp (-(α : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp; exact hα
  have hPq : BaileyChain.qPochhammerInf (cexp (-(α : ℂ))) (cexp (-(α : ℂ))) ≠ 0 :=
    BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn
  set P := BaileyChain.qPochhammerInf (cexp (-(α : ℂ))) (cexp (-(α : ℂ))) with hP
  set P4 := BaileyChain.qPochhammerInf (x ^ 4) (x ^ 4) with hP4def
  set η' := LerchSums.eta (2 * π * I / α)
  set ητ := LerchSums.eta τ
  set F := thirdOrder .f (cexp (-(α : ℂ)))
  set W := thirdOrder .omega (x ^ 2)
  set J := watsonJ1 α
  set s1 : ℝ := Real.sqrt (α / (2 * π))
  set s2 : ℝ := Real.sqrt (2 * π / α)
  set s3 : ℝ := Real.sqrt (3 * α / (2 * π))
  set e6 := cexp (-((β : ℂ) / 6))
  set e32 := cexp (-(3 / 2) * (β : ℂ))
  set e24 := cexp (-(α : ℂ) / 24)
  have he6 : e6 ≠ 0 := Complex.exp_ne_zero _
  have hP4 : P4 = η' / e6 := by rw [hηS']; field_simp
  have hcore' : F * P = (4 * π / α : ℂ) * e32 * (W * (η' / e6)) + 8 * J * ((Real.sqrt 3 / 2 : ℂ) * η') := by
    rw [← hP4]; exact hcore
  rw [hηS, hητ] at hcore'
  have hF : F = (s1 : ℂ) * e24 * ((4 * π / α : ℂ) * (e32 / e6) * W + 4 * (Real.sqrt 3 : ℂ) * J) := by
    apply mul_right_cancel₀ hPq
    rw [hcore']
    field_simp
    ring
  -- the real constants
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h12 : s1 * s2 = 1 := by
    rw [← Real.sqrt_mul (by positivity), show α / (2 * π) * (2 * π / α) = 1 by field_simp,
      Real.sqrt_one]
  have hs12 : s1 * (4 * π / α) = 2 * s2 := by
    have hsq : s1 * s1 = α / (2 * π) := Real.mul_self_sqrt (by positivity)
    calc s1 * (4 * π / α) = s1 * (4 * π / α) * (s1 * s2) := by rw [h12, mul_one]
      _ = (s1 * s1) * (4 * π / α) * s2 := by ring
      _ = 2 * s2 := by rw [hsq]; field_simp; ring
  have hs13 : s1 * Real.sqrt 3 = s3 := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hs12C : (s1 : ℂ) * (4 * π / α : ℂ) = 2 * (s2 : ℂ) := by exact_mod_cast hs12
  have hs13C : (s1 : ℂ) * (Real.sqrt 3 : ℂ) = (s3 : ℂ) := by exact_mod_cast hs13
  have he1 : cexp ((α : ℂ) / 24) * e24 = 1 := by
    rw [← Complex.exp_add, show (α : ℂ) / 24 + -(α : ℂ) / 24 = 0 by ring, Complex.exp_zero]
  -- the right side in these terms
  unfold wtL wtR
  have hr1 : sqrtBranch (2 * π / (α : ℂ)) = (s2 : ℂ) := by
    rw [show (2 * π / (α : ℂ)) = ((2 * π / α : ℝ) : ℂ) by push_cast; ring, wt_sqrt_real (by positivity)]
  have hr2 : sqrtBranch (3 * (α : ℂ) / (2 * π)) = (s3 : ℂ) := by
    rw [show (3 * (α : ℂ) / (2 * π)) = ((3 * α / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      wt_sqrt_real (by positivity)]
  have hxx : cexp (-2 * ((π : ℂ) ^ 2 / α)) = x ^ 2 := by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; rw [hβ]; push_cast; ring
  have hex : cexp (-4 * ((π : ℂ) ^ 2 / α) / 3) = e32 / e6 := by
    rw [← Complex.exp_sub]; congr 1; rw [hβ]; push_cast; ring
  rw [hr1, hr2, hxx, hex]
  show cexp ((α : ℂ) / 24) * F = _
  rw [hF]
  calc cexp ((α : ℂ) / 24) * ((s1 : ℂ) * e24 * ((4 * π / α : ℂ) * (e32 / e6) * W +
        4 * (Real.sqrt 3 : ℂ) * J))
      = (cexp ((α : ℂ) / 24) * e24) * (((s1 : ℂ) * (4 * π / α : ℂ)) * (e32 / e6) * W +
          4 * ((s1 : ℂ) * (Real.sqrt 3 : ℂ)) * J) := by ring
    _ = _ := by rw [he1, hs12C, hs13C]; ring

/-- **Reduction of row 3.3.1 to its core** (Steps 1–3, 5): if `wtCore α` holds for every real
`α > 0`, then Watson's theorem holds as stated (all three conjuncts). -/
private lemma wt_watson_of_core (hcore : ∀ α : ℝ, 0 < α → wtCore α) {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (watsonJ1Integrand α) (Ioi 0) ∧
    cexp (α / 24) * thirdOrder .f (cexp (-α)) =
      2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
          thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) +
        4 * sqrtBranch (3 * α / (2 * π)) * watsonJ1 α ∧
    cexp (α / 24) * thirdOrder .f (cexp (-α)) =
      2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
          thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) +
        2 * sqrtBranch (6 * α / π) * watsonJ1 α := by
  have h1 : wtL α = wtR α := wt_extend (fun x hx => wt_assemble hx (hcore x hx)) hα
  refine ⟨wt_integrable hα, h1, ?_⟩
  rw [show 2 * sqrtBranch (6 * α / π) * watsonJ1 α = (2 * sqrtBranch (6 * α / π)) * watsonJ1 α by ring,
    wt_sqrt6 hα]
  exact h1

/-! ### Staged proof of row 3.3.1, Steps 2, 3, 5: shifting the line integral of `F_n` past the
poles `z_m = (2m+1)πi/(3α)` (principal value at `z_n`) -/

section WtShift

open Filter Topology
open MockTheta.LerchSums (HasRectPV rectBoundaryIntegral rectBoundaryIntegralPunct
  HasSimplePoleResidueWithin rect_residue_simple_poles hasSimplePoleResidue_div)

/-- Numerator of `F_n` (Step 1 of the proof of 3.3.1). -/
private noncomputable def wtN (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  4 * π * I * cexp ((2 * n + 1) * π * I * z - 3 / 2 * α * z ^ 2) * (2 * Complex.cosh (α * z) - 1)

/-- Denominator of `F_n`. -/
private noncomputable def wtD (α : ℝ) (z : ℂ) : ℂ := 2 * Complex.cosh (3 / 2 * α * z)

/-- `F_n(z) = 4πi e^{(2n+1)πiz - 3αz²/2} (2 cosh αz - 1) / (2 cosh (3αz/2))`. -/
private noncomputable def wtF (α : ℝ) (n : ℕ) (z : ℂ) : ℂ := wtN α n z / wtD α z

/-- `Im z_m = (2m+1)π/(3α)`. -/
private noncomputable def wty (α : ℝ) (m : ℕ) : ℝ := (2 * m + 1) * π / (3 * α)

/-- The poles `z_m = (2m+1)πi/(3α)`. -/
private noncomputable def wtz (α : ℝ) (m : ℕ) : ℂ := (wty α m : ℂ) * I

private lemma wtN_diff (α : ℝ) (n : ℕ) : Differentiable ℂ (wtN α n) := by
  unfold wtN; fun_prop

private lemma wtD_diff (α : ℝ) : Differentiable ℂ (wtD α) := by
  unfold wtD; fun_prop

private lemma wtD_deriv (α : ℝ) (z : ℂ) :
    deriv (wtD α) z = 3 * α * Complex.sinh (3 / 2 * α * z) := by
  have h : HasDerivAt (wtD α) (2 * (Complex.sinh (3 / 2 * α * z) * (3 / 2 * α))) z := by
    unfold wtD
    exact ((Complex.hasDerivAt_cosh _).comp z ((hasDerivAt_id z).const_mul (3 / 2 * (α : ℂ)) |>.congr_deriv
      (by simp))).const_mul 2
  rw [h.deriv]; ring

/-- `cosh w = 0` iff `w = (2k+1)πi/2`. -/
private lemma wt_cosh_eq_zero {w : ℂ} : Complex.cosh w = 0 ↔ ∃ k : ℤ, w = (2 * k + 1) * π / 2 * I := by
  have hw : Complex.cosh w = Complex.cos (-I * w) := by
    rw [← Complex.cosh_mul_I]; congr 1; ring_nf; rw [I_sq]; ring
  rw [hw, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have : w = I * (-I * w) := by ring_nf; rw [I_sq]; ring
    rw [this, hk]; ring
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    rw [hk]; ring_nf; rw [I_sq]; ring

/-- Zeros of `D` with `Im` in `[c, y_n]`, `c > 0`, are among `z_0, …, z_n`. -/
private lemma wtD_zero {α : ℝ} (hα : 0 < α) {n : ℕ} {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hz1 : c ≤ z.im) (hz2 : z.im ≤ wty α n) (hD : wtD α z = 0) : ∃ m ≤ n, z = wtz α m := by
  have hD' : Complex.cosh (3 / 2 * α * z) = 0 := by
    unfold wtD at hD; simpa using hD
  obtain ⟨k, hk⟩ := wt_cosh_eq_zero.1 hD'
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hz : z = ((2 * k + 1) * π / (3 * α) : ℝ) * I := by
    have : z = (3 / 2 * α * z) / (3 / 2 * α) := by field_simp
    rw [this, hk]; push_cast; field_simp
  have him : z.im = (2 * k + 1) * π / (3 * α) := by
    rw [hz, mul_I_im, ofReal_re]
  have hk0 : 0 ≤ k := by
    by_contra h
    have : (2 * (k : ℝ) + 1) < 0 := by
      have : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    have : (2 * k + 1) * π / (3 * α) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this Real.pi_pos) (by positivity)
    linarith
  have hkn : k ≤ n := by
    by_contra h
    have h' : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show (n : ℤ) + 1 ≤ k by omega)
    have : wty α n < z.im := by
      rw [him, wty]
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ Real.pi_pos
      linarith
    linarith
  refine ⟨k.toNat, by omega, ?_⟩
  rw [hz, wtz, wty]
  congr 3
  have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  rw [this]

private lemma wtD_wtz (α : ℝ) (hα : 0 < α) (m : ℕ) : wtD α (wtz α m) = 0 := by
  unfold wtD
  rw [show 3 / 2 * (α : ℂ) * wtz α m = (2 * (m : ℤ) + 1) * π / 2 * I by
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    unfold wtz wty; push_cast; field_simp]
  have := (wt_cosh_eq_zero (w := (2 * (m : ℤ) + 1) * π / 2 * I)).2 ⟨m, rfl⟩
  rw [this, mul_zero]

private lemma wt_sinh_wtz (α : ℝ) (hα : 0 < α) (m : ℕ) :
    Complex.sinh (3 / 2 * α * wtz α m) = (-1 : ℂ) ^ m * I := by
  rw [show 3 / 2 * (α : ℂ) * wtz α m = (((2 * m + 1) * π / 2 : ℝ) : ℂ) * I by
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    unfold wtz wty; push_cast; field_simp]
  rw [Complex.sinh_mul_I, ← ofReal_sin]
  congr 1
  rw [show (2 * (m : ℝ) + 1) * π / 2 = π / 2 + m * π by ring, Real.sin_add_nat_mul_pi,
    Real.sin_pi_div_two, mul_one]
  push_cast; ring

private lemma wtD_deriv_ne (α : ℝ) (hα : 0 < α) (m : ℕ) : deriv (wtD α) (wtz α m) ≠ 0 := by
  rw [wtD_deriv, wt_sinh_wtz α hα]
  have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have h1 : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero (by norm_num) this) (mul_ne_zero h1 I_ne_zero)

/-- The residue of `F_n` at `z_m` (Step 2). -/
private noncomputable def wtres (α : ℝ) (n : ℕ) (p : ℂ) : ℂ := wtN α n p / deriv (wtD α) p

private lemma wt_hasRes (α : ℝ) (hα : 0 < α) (n m : ℕ) {s : Set ℂ} (hs : wtz α m ∉ s) :
    HasSimplePoleResidueWithin (wtF α n) s (wtz α m) (wtres α n (wtz α m)) := by
  obtain ⟨L, hL⟩ := hasSimplePoleResidue_div (G := wtF α n)
    (Eventually.of_forall fun w => (wtN_diff α n) w) (Eventually.of_forall fun w => (wtD_diff α) w)
    (wtD_wtz α hα m) (wtD_deriv_ne α hα m) (Eventually.of_forall fun w => rfl)
  exact ⟨L, hL.mono_left (nhdsWithin_mono _ (fun w hw (h : w = wtz α m) => hs (h ▸ hw)))⟩

/-- `Ê_n = e^{-(2n+1)²β/6}` as a complex exponential. -/
private noncomputable def wtEh (α : ℝ) (n : ℕ) : ℂ :=
  cexp (-((2 * n + 1) ^ 2 * (π ^ 2 / α) / 6 : ℝ))

/-- `θ_n = (2n+1)π/3`. -/
private noncomputable def wtth (n : ℕ) : ℝ := (2 * n + 1) * π / 3

/-- Closed form of `F_n` on the line `Im z = Im z_n` (Step 5). -/
private lemma wtF_top (α : ℝ) (hα : 0 < α) (n : ℕ) (x : ℝ) :
    wtF α n (x + wtz α n) =
      4 * π * I * wtEh α n * cexp (-(3 / 2) * α * (x : ℂ) ^ 2) *
        (2 * Complex.cosh (α * x) * Real.cos (wtth n) +
          2 * I * Complex.sinh (α * x) * Real.sin (wtth n) - 1) /
        (2 * I * (-1 : ℂ) ^ n * Complex.sinh (3 / 2 * α * x)) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  unfold wtF wtN wtD
  have hexp : (2 * (n : ℂ) + 1) * π * I * (x + wtz α n) - 3 / 2 * α * (x + wtz α n) ^ 2 =
      (-((2 * n + 1) ^ 2 * (π ^ 2 / α) / 6 : ℝ) : ℂ) + (-(3 / 2) * α * (x : ℂ) ^ 2) := by
    unfold wtz wty; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have hc1 : Complex.cosh (α * (x + wtz α n)) =
      Complex.cosh (α * x) * Real.cos (wtth n) + Complex.sinh (α * x) * Real.sin (wtth n) * I := by
    rw [show (α : ℂ) * (x + wtz α n) = α * x + (wtth n : ℂ) * I by
      unfold wtz wty wtth; push_cast; field_simp]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ofReal_cos, ofReal_sin]; ring
  have hc2 : Complex.cosh (3 / 2 * α * (x + wtz α n)) =
      Complex.sinh (3 / 2 * α * x) * (-1 : ℂ) ^ n * I := by
    rw [show 3 / 2 * (α : ℂ) * (x + wtz α n) = 3 / 2 * α * x + (((2 * n + 1) * π / 2 : ℝ) : ℂ) * I by
      unfold wtz wty; push_cast; field_simp]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_sin,
      show (2 * (n : ℝ) + 1) * π / 2 = π / 2 + n * π by ring, Real.sin_add_nat_mul_pi,
      Real.cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    push_cast; ring
  rw [hexp, Complex.exp_add, hc1, hc2]
  unfold wtEh
  rcases eq_or_ne (Complex.sinh (3 / 2 * α * x)) 0 with h0 | h0
  · rw [h0]; simp
  · have h1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp

private lemma wt_neg1_sq (n : ℕ) : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- Symmetrisation on the top line: only the middle term survives. -/
private lemma wtF_top_sym (α : ℝ) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    wtF α n ((-x : ℝ) + wtz α n) + wtF α n (x + wtz α n) =
      2 * (4 * π * I * wtEh α n * (-1 : ℂ) ^ n * Real.sin (wtth n)) * watsonJ1Integrand α x := by
  rw [wtF_top α hα, wtF_top α hα]
  unfold watsonJ1Integrand
  push_cast
  have hs : Complex.sinh (3 / 2 * α * x) ≠ 0 := by
    rw [show (3 / 2 * (α : ℂ) * x) = ((3 / 2 * α * x : ℝ) : ℂ) by push_cast; ring, ← ofReal_sinh]
    have : 3 / 2 * α * x ≠ 0 := mul_ne_zero (by positivity) hx
    exact_mod_cast Real.sinh_ne_zero.2 this
  have hs' : Complex.sinh (3 * α * x / 2) = Complex.sinh (3 / 2 * α * x) := by ring_nf
  rw [hs', show (α : ℂ) * -x = -(α * x) by ring, show 3 / 2 * (α : ℂ) * -x = -(3 / 2 * α * x) by ring,
    Complex.cosh_neg, Complex.sinh_neg, Complex.sinh_neg, show (-(x : ℂ)) ^ 2 = (x : ℂ) ^ 2 by ring]
  have h1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hs'] at *
  field_simp
  rw [h2]; ring

private lemma wtD_top (α : ℝ) (hα : 0 < α) (n : ℕ) (x : ℝ) :
    wtD α (x + wtz α n) = 2 * (Complex.sinh (3 / 2 * α * x) * (-1 : ℂ) ^ n * I) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  unfold wtD
  rw [show 3 / 2 * (α : ℂ) * (x + wtz α n) = 3 / 2 * α * x + (((2 * n + 1) * π / 2 : ℝ) : ℂ) * I by
    unfold wtz wty; push_cast; field_simp]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cos, ← ofReal_sin,
    show (2 * (n : ℝ) + 1) * π / 2 = π / 2 + n * π by ring, Real.sin_add_nat_mul_pi,
    Real.cos_add_nat_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  push_cast; ring

private lemma wtF_top_contAt (α : ℝ) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun x : ℝ ↦ wtF α n (x + wtz α n)) x := by
  have hD : wtD α (x + wtz α n) ≠ 0 := by
    rw [wtD_top α hα]
    have hs : Complex.sinh (3 / 2 * α * x) ≠ 0 := by
      rw [show (3 / 2 * (α : ℂ) * x) = ((3 / 2 * α * x : ℝ) : ℂ) by push_cast; ring, ← ofReal_sinh]
      have : 3 / 2 * α * x ≠ 0 := mul_ne_zero (by positivity) hx
      exact_mod_cast Real.sinh_ne_zero.2 this
    have h1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hs h1) I_ne_zero)
  have hg : Continuous (fun x : ℝ ↦ (x : ℂ) + wtz α n) := by fun_prop
  unfold wtF
  exact ((wtN_diff α n).continuous.comp hg).continuousAt.div
    ((wtD_diff α).continuous.comp hg).continuousAt hD

private lemma wtF_top_contOn (α : ℝ) (hα : 0 < α) (n : ℕ) {a b : ℝ} (h0 : (0 : ℝ) ∉ Icc a b) :
    ContinuousOn (fun x : ℝ ↦ wtF α n (x + wtz α n)) (Icc a b) := fun x hx =>
  (wtF_top_contAt α hα n (fun h => h0 (h ▸ hx))).continuousWithinAt

/-- The punctured top integral (Step 5): only the middle term survives. -/
private lemma wt_top_punct (α : ℝ) (hα : 0 < α) (n : ℕ) {T ε : ℝ} (hε : 0 < ε) (hεT : ε < T) :
    ∫ x in Ioc (-T) T \ Ioo (-ε) ε, wtF α n (x + wtz α n) =
      2 * (4 * π * I * wtEh α n * (-1 : ℂ) ^ n * Real.sin (wtth n)) *
        ∫ x in ε..T, watsonJ1Integrand α x := by
  set h : ℝ → ℂ := fun x ↦ wtF α n (x + wtz α n) with hh
  have hset : Ioc (-T) T \ Ioo (-ε) ε = Ioc (-T) (-ε) ∪ Icc ε T := by
    ext x; simp only [mem_diff, mem_Ioc, mem_Ioo, mem_union, mem_Icc, not_and_or, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, Or.inl h2⟩
      · exact ⟨⟨by linarith, h2⟩, Or.inr h1⟩
  have hc1 : ContinuousOn h (Icc (-T) (-ε)) :=
    wtF_top_contOn α hα n (fun h0 => by have := h0.2; linarith)
  have hc2 : ContinuousOn h (Icc ε T) :=
    wtF_top_contOn α hα n (fun h0 => by have := h0.1; linarith)
  have hi1 : IntegrableOn h (Ioc (-T) (-ε)) :=
    (hc1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn h (Icc ε T) := hc2.integrableOn_Icc
  rw [hset, setIntegral_union (by
      rw [Set.disjoint_left]; intro x h1 h2; have := h1.2; have := h2.1; linarith)
    measurableSet_Icc hi1 hi2]
  rw [← intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hεT.le]
  rw [← intervalIntegral.integral_comp_neg (fun x ↦ h x)]
  have hneg : IntervalIntegrable (fun x ↦ h (-x)) volume ε T := by
    have : ContinuousOn (fun x ↦ h (-x)) (Icc ε T) := by
      refine hc1.comp (continuous_neg.continuousOn) ?_
      intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact this.intervalIntegrable_of_Icc hεT.le
  rw [← intervalIntegral.integral_add hneg (hc2.intervalIntegrable_of_Icc hεT.le),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hεT.le] at hx
  have hx0 : x ≠ 0 := by have := hx.1; intro h; linarith
  simp only [hh]
  have := wtF_top_sym α hα n hx0
  push_cast at this ⊢
  exact this

private lemma wt_norm_N_le (α : ℝ) (hα : 0 < α) (n : ℕ) (z : ℂ) (hy : 0 ≤ z.im) :
    ‖wtN α n z‖ ≤ 4 * π * Real.exp (-(3 / 2) * α * (z.re ^ 2 - z.im ^ 2)) *
      (2 * Real.cosh (α * z.re) + 1) := by
  unfold wtN
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have h4 : ‖(4 : ℂ) * π * I‖ = 4 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; norm_num
  rw [h4]
  have hre : ((2 * (n : ℂ) + 1) * π * I * z - 3 / 2 * α * z ^ 2).re =
      -(2 * n + 1) * π * z.im - 3 / 2 * α * (z.re ^ 2 - z.im ^ 2) := by
    simp [sq, mul_re, mul_im]; ring
  rw [hre]
  have he : Real.exp (-(2 * n + 1) * π * z.im - 3 / 2 * α * (z.re ^ 2 - z.im ^ 2)) ≤
      Real.exp (-(3 / 2) * α * (z.re ^ 2 - z.im ^ 2)) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ (2 * (n : ℝ) + 1) * π * z.im := by positivity
    linarith
  have hc : ‖2 * Complex.cosh (α * z) - 1‖ ≤ 2 * Real.cosh (α * z.re) + 1 := by
    calc ‖2 * Complex.cosh (α * z) - 1‖ ≤ ‖2 * Complex.cosh (α * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.cosh (α * z.re) + 1 := by
        rw [norm_mul, norm_one]
        have := wt_norm_cosh_le ((α : ℂ) * z)
        rw [show ((α : ℂ) * z).re = α * z.re by simp] at this
        norm_num; linarith
  have hpos : 0 ≤ 4 * π := by positivity
  calc 4 * π * Real.exp (-(2 * n + 1) * π * z.im - 3 / 2 * α * (z.re ^ 2 - z.im ^ 2)) *
        ‖2 * Complex.cosh (α * z) - 1‖
      ≤ 4 * π * Real.exp (-(3 / 2) * α * (z.re ^ 2 - z.im ^ 2)) * (2 * Real.cosh (α * z.re) + 1) := by
        gcongr

private lemma wt_norm_D_ge_cos (α : ℝ) (z : ℂ) :
    2 * |Real.cos (3 / 2 * α * z.im)| ≤ ‖wtD α z‖ := by
  unfold wtD
  have h := wt_sq_norm_cosh (3 / 2 * α * z.re) (3 / 2 * α * z.im)
  rw [show (((3 / 2 * α * z.re : ℝ) : ℂ) + ((3 / 2 * α * z.im : ℝ) : ℂ) * I) = 3 / 2 * α * z by
    push_cast; conv_rhs => rw [← re_add_im z]
    ring] at h
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have : |Real.cos (3 / 2 * α * z.im)| ≤ ‖Complex.cosh (3 / 2 * α * z)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinh (3 / 2 * α * z.re))])
  linarith

private lemma wt_norm_D_ge_sinh (α : ℝ) (z : ℂ) :
    2 * |Real.sinh (3 / 2 * α * z.re)| ≤ ‖wtD α z‖ := by
  unfold wtD
  have h := wt_sq_norm_cosh (3 / 2 * α * z.re) (3 / 2 * α * z.im)
  rw [show (((3 / 2 * α * z.re : ℝ) : ℂ) + ((3 / 2 * α * z.im : ℝ) : ℂ) * I) = 3 / 2 * α * z by
    push_cast; conv_rhs => rw [← re_add_im z]
    ring] at h
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have : |Real.sinh (3 / 2 * α * z.re)| ≤ ‖Complex.cosh (3 / 2 * α * z)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.cos (3 / 2 * α * z.im))])
  linarith

private lemma wt_gauss_int {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (A * t - b * t ^ 2)) := by
  have hg := ((integrable_exp_neg_mul_sq hb).comp_sub_right (A / (2 * b))).const_mul
    (Real.exp (A ^ 2 / (4 * b)))
  refine hg.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- `F_n` is integrable on the line `Im z = c` for `0 < c`, `3αc/2 < π/2` (Step 1). -/
private lemma wtF_bot_int (α : ℝ) (hα : 0 < α) (n : ℕ) {c : ℝ} (hc0 : 0 < c)
    (hc1 : 3 / 2 * α * c < π / 2) :
    Integrable (fun x : ℝ ↦ wtF α n (x + c * I)) := by
  have hcos : 0 < Real.cos (3 / 2 * α * c) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, mul_pos hα hc0], hc1⟩
  set K := 4 * π * Real.exp (3 / 2 * α * c ^ 2) / (2 * Real.cos (3 / 2 * α * c)) with hK
  have hD : ∀ x : ℝ, 2 * Real.cos (3 / 2 * α * c) ≤ ‖wtD α (x + c * I)‖ := fun x => by
    have := wt_norm_D_ge_cos α (x + c * I)
    rw [show ((x : ℂ) + c * I).im = c by simp, abs_of_pos hcos] at this
    exact this
  have hcont : Continuous (fun x : ℝ ↦ wtF α n (x + c * I)) := by
    rw [continuous_iff_continuousAt]; intro x
    have hg : Continuous (fun x : ℝ ↦ (x : ℂ) + c * I) := by fun_prop
    have hD0 : wtD α (x + c * I) ≠ 0 := by
      intro h; have := hD x; rw [h, norm_zero] at this; linarith
    exact ((wtN_diff α n).continuous.comp hg).continuousAt.div
      ((wtD_diff α).continuous.comp hg).continuousAt hD0
  have hg : Integrable (fun x : ℝ ↦ K * (Real.exp (α * x - 3 / 2 * α * x ^ 2) +
      Real.exp ((-α) * x - 3 / 2 * α * x ^ 2) + Real.exp (0 * x - 3 / 2 * α * x ^ 2))) := by
    have hb : 0 < 3 / 2 * α := by positivity
    exact (((wt_gauss_int hb α).add (wt_gauss_int hb (-α))).add (wt_gauss_int hb 0)).const_mul K
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  unfold wtF
  rw [norm_div]
  have hN := wt_norm_N_le α hα n (x + c * I) (by simp; exact hc0.le)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hN
  have hD2 := hD x
  have hDpos : 0 < 2 * Real.cos (3 / 2 * α * c) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hDpos hD2)]
  have hid : 4 * π * Real.exp (-(3 / 2) * α * (x ^ 2 - c ^ 2)) * (2 * Real.cosh (α * x) + 1) =
      K * (Real.exp (α * x - 3 / 2 * α * x ^ 2) + Real.exp ((-α) * x - 3 / 2 * α * x ^ 2) +
        Real.exp (0 * x - 3 / 2 * α * x ^ 2)) * (2 * Real.cos (3 / 2 * α * c)) := by
    have hK2 : K * (2 * Real.cos (3 / 2 * α * c)) = 4 * π * Real.exp (3 / 2 * α * c ^ 2) := by
      rw [hK, div_mul_cancel₀ _ (by positivity)]
    set E := Real.exp (-(3 / 2) * α * x ^ 2) with hE
    have e0 : Real.exp (-(3 / 2) * α * (x ^ 2 - c ^ 2)) = Real.exp (3 / 2 * α * c ^ 2) * E := by
      rw [hE, ← Real.exp_add]; ring_nf
    have e1 : Real.exp (α * x - 3 / 2 * α * x ^ 2) = Real.exp (α * x) * E := by
      rw [hE, ← Real.exp_add]; ring_nf
    have e2 : Real.exp ((-α) * x - 3 / 2 * α * x ^ 2) = Real.exp (-(α * x)) * E := by
      rw [hE, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (0 * x - 3 / 2 * α * x ^ 2) = E := by
      rw [hE]; ring_nf
    rw [e0, e1, e2, e3, Real.cosh_eq]
    calc 4 * π * (Real.exp (3 / 2 * α * c ^ 2) * E) *
          (2 * ((Real.exp (α * x) + Real.exp (-(α * x))) / 2) + 1)
        = (K * (2 * Real.cos (3 / 2 * α * c))) *
          (Real.exp (α * x) * E + Real.exp (-(α * x)) * E + E) := by rw [hK2]; ring
      _ = _ := by ring
  have hK0 : 0 ≤ K * (Real.exp (α * x - 3 / 2 * α * x ^ 2) + Real.exp ((-α) * x - 3 / 2 * α * x ^ 2) +
      Real.exp (0 * x - 3 / 2 * α * x ^ 2)) := by positivity
  calc ‖wtN α n (x + c * I)‖ ≤ _ := hN
    _ = _ := hid
    _ ≤ _ := mul_le_mul_of_nonneg_left hD2 hK0

/-- Pointwise bound on the vertical sides. -/
private lemma wtF_vert_bound (α : ℝ) (hα : 0 < α) (n : ℕ) {Y x y : ℝ} (hx : x ≠ 0)
    (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    ‖wtF α n (x + y * I)‖ ≤ 4 * π * Real.exp (3 / 2 * α * Y ^ 2) *
      (Real.exp (-(3 / 2) * α * x ^ 2) * (2 * Real.cosh (α * x) + 1)) /
        (2 * |Real.sinh (3 / 2 * α * x)|) := by
  unfold wtF
  rw [norm_div]
  have hN := wt_norm_N_le α hα n (x + y * I) (by simp; exact hy0)
  have hD := wt_norm_D_ge_sinh α (x + y * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hN hD
  have hs : 0 < 2 * |Real.sinh (3 / 2 * α * x)| := by
    have : Real.sinh (3 / 2 * α * x) ≠ 0 := Real.sinh_ne_zero.2 (mul_ne_zero (by positivity) hx)
    positivity
  apply div_le_div₀ (by positivity) _ hs hD
  calc _ ≤ _ := hN
    _ ≤ _ := by
      rw [show -(3 / 2) * α * (x ^ 2 - y ^ 2) = 3 / 2 * α * y ^ 2 + (-(3 / 2) * α * x ^ 2) by ring,
        Real.exp_add]
      have : Real.exp (3 / 2 * α * y ^ 2) ≤ Real.exp (3 / 2 * α * Y ^ 2) := by
        apply Real.exp_le_exp.2
        have : y ^ 2 ≤ Y ^ 2 := by nlinarith
        nlinarith
      calc 4 * π * (Real.exp (3 / 2 * α * y ^ 2) * Real.exp (-(3 / 2) * α * x ^ 2)) *
            (2 * Real.cosh (α * x) + 1)
          = 4 * π * Real.exp (3 / 2 * α * y ^ 2) *
            (Real.exp (-(3 / 2) * α * x ^ 2) * (2 * Real.cosh (α * x) + 1)) := by ring
        _ ≤ _ := by gcongr

/-- The vertical bound tends to `0`. -/
private lemma wt_vert_tendsto (α : ℝ) (hα : 0 < α) (Y : ℝ) :
    Tendsto (fun T : ℝ ↦ 4 * π * Real.exp (3 / 2 * α * Y ^ 2) *
      (Real.exp (-(3 / 2) * α * T ^ 2) * (2 * Real.cosh (α * T) + 1)) /
        (2 * |Real.sinh (3 / 2 * α * T)|)) atTop (𝓝 0) := by
  set s0 := Real.sinh (3 / 2 * α) with hs0
  have hs0p : 0 < s0 := Real.sinh_pos_iff.2 (by positivity)
  set C := 4 * π * Real.exp (3 / 2 * α * Y ^ 2) * 3 / (2 * s0)
  have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-(α / 2) * T)) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ ↦ -(α / 2) * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (r := -(α / 2)) (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hsT : s0 ≤ |Real.sinh (3 / 2 * α * T)| := by
    rw [abs_of_pos (Real.sinh_pos_iff.2 (by positivity))]
    exact Real.sinh_le_sinh.2 (by nlinarith)
  have hcosh : 2 * Real.cosh (α * T) + 1 ≤ 3 * Real.exp (α * T) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(α * T)) ≤ Real.exp (α * T) := Real.exp_le_exp.2 (by nlinarith)
    have : 1 ≤ Real.exp (α * T) := Real.one_le_exp (by positivity)
    linarith
  have hexp : Real.exp (-(3 / 2) * α * T ^ 2) * Real.exp (α * T) ≤ Real.exp (-(α / 2) * T) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_nonneg (mul_nonneg hα.le hT0.le) (sub_nonneg.2 hT)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hE : 0 ≤ Real.exp (-(3 / 2) * α * T ^ 2) := (Real.exp_pos _).le
  calc 4 * π * Real.exp (3 / 2 * α * Y ^ 2) * (Real.exp (-(3 / 2) * α * T ^ 2) *
        (2 * Real.cosh (α * T) + 1))
      ≤ 4 * π * Real.exp (3 / 2 * α * Y ^ 2) * (Real.exp (-(3 / 2) * α * T ^ 2) *
        (3 * Real.exp (α * T))) := by gcongr
    _ = 3 * (4 * π * Real.exp (3 / 2 * α * Y ^ 2)) *
        (Real.exp (-(3 / 2) * α * T ^ 2) * Real.exp (α * T)) := by ring
    _ ≤ 3 * (4 * π * Real.exp (3 / 2 * α * Y ^ 2)) * Real.exp (-(α / 2) * T) := by gcongr
    _ = C * Real.exp (-(α / 2) * T) * (2 * s0) := by
        simp only [C]; field_simp
    _ ≤ C * Real.exp (-(α / 2) * T) * (2 * |Real.sinh (3 / 2 * α * T)|) := by
        have : 0 ≤ C * Real.exp (-(α / 2) * T) := by positivity
        gcongr

private lemma wt_M_int (α : ℝ) (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (watsonJ1Integrand α) volume a b := by
  have hI : IntegrableOn (watsonJ1Integrand α) (Ioi 0) := wt_integrable (by simpa using hα)
  rw [intervalIntegrable_iff]
  refine hI.mono_set ?_
  intro x hx
  rcases le_total a b with h | h
  · rw [uIoc_of_le h] at hx; exact lt_of_le_of_lt ha hx.1
  · rw [uIoc_of_ge h] at hx; exact lt_of_le_of_lt hb hx.1

private lemma wt_M_norm_le (α : ℝ) (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    ‖watsonJ1Integrand α x‖ ≤ 1 := by
  unfold watsonJ1Integrand
  rw [show Complex.sinh (α * x) = ((Real.sinh (α * x) : ℝ) : ℂ) by push_cast; ring_nf,
    show Complex.sinh (3 * α * x / 2) = ((Real.sinh (3 * α * x / 2) : ℝ) : ℂ) by push_cast; ring_nf,
    show cexp (-(3 / 2) * α * (x : ℂ) ^ 2) = ((Real.exp (-(3 / 2) * α * x ^ 2) : ℝ) : ℂ) by
      push_cast; ring_nf]
  rw [← ofReal_div, ← ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 < Real.sinh (α * x) := Real.sinh_pos_iff.2 (by positivity)
  have h2 : Real.sinh (α * x) ≤ Real.sinh (3 * α * x / 2) := Real.sinh_le_sinh.2 (by nlinarith)
  have h3 : Real.exp (-(3 / 2) * α * x ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [abs_of_nonneg (by positivity)]
  calc Real.sinh (α * x) / Real.sinh (3 * α * x / 2) * Real.exp (-(3 / 2) * α * x ^ 2)
      ≤ 1 * 1 := by
        apply mul_le_mul _ h3 (by positivity) zero_le_one
        rw [div_le_one (by linarith)]; exact h2
    _ = 1 := by norm_num

private lemma wt_M_tail (α : ℝ) (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun ε ↦ ∫ x in ε..T, watsonJ1Integrand α x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..T, watsonJ1Integrand α x)) := by
  have heq : ∀ ε, 0 < ε → ∫ x in ε..T, watsonJ1Integrand α x =
      (∫ x in (0 : ℝ)..T, watsonJ1Integrand α x) - ∫ x in (0 : ℝ)..ε, watsonJ1Integrand α x :=
    fun ε hε => (intervalIntegral.integral_interval_sub_left (wt_M_int α hα le_rfl hT)
      (wt_M_int α hα le_rfl hε.le)).symm
  have h0 : Tendsto (fun ε ↦ ∫ x in (0 : ℝ)..ε, watsonJ1Integrand α x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_abs.tendsto' 0 0 (by simp)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (C := 1)
      (f := watsonJ1Integrand α) (fun x hx => by
        rw [uIoc_of_le hε.le] at hx; exact wt_M_norm_le α hα hx.1)
    simpa using this
  have := (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..T, watsonJ1Integrand α x)).sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (heq ε hε).symm

private lemma wty_lt (α : ℝ) (hα : 0 < α) {m k : ℕ} (h : m < k) : wty α m < wty α k := by
  unfold wty
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  have : (m : ℝ) < k := by exact_mod_cast h
  linarith

private lemma wty_le (α : ℝ) (hα : 0 < α) {m k : ℕ} (h : m ≤ k) : wty α m ≤ wty α k := by
  rcases h.lt_or_eq with h | h
  · exact (wty_lt α hα h).le
  · rw [h]

private lemma wty_pos (α : ℝ) (hα : 0 < α) (m : ℕ) : 0 < wty α m := by
  unfold wty; positivity

/-- **Steps 2, 3, 5** for one `n`: shifting `∫_{Im z = c} F_n` up to `Im z = Im z_n`. -/
private lemma wt_shift (α : ℝ) (hα : 0 < α) (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < wty α 0) :
    ∫ x : ℝ, wtF α n (x + c * I) =
      2 * π * I * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + π * I * wtres α n (wtz α n) +
        2 * (4 * π * I * wtEh α n * (-1 : ℂ) ^ n * Real.sin (wtth n)) * watsonJ1 α := by
  classical
  set Y := wty α n with hY
  have hcY : c < Y := lt_of_lt_of_le hc1 (wty_le α hα (Nat.zero_le n))
  have hc3 : 3 / 2 * α * c < π / 2 := by
    have : c < π / (3 * α) := by simpa [wty] using hc1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set K := 4 * π * I * wtEh α n * (-1 : ℂ) ^ n * Real.sin (wtth n) with hK
  set Sf : Finset ℂ := (Finset.range n).image (wtz α) with hSf
  set Sb : Finset ℂ := {wtz α n} with hSb
  have hinj : Function.Injective (wtz α) := by
    intro m k h
    have h' : wty α m = wty α k := by
      have := congrArg Complex.im h; simpa [wtz] using this
    rcases lt_trichotomy m k with hmk | hmk | hmk
    · exact absurd h' (wty_lt α hα hmk).ne
    · exact hmk
    · exact absurd h' (wty_lt α hα hmk).ne'
  have hwz_re : ∀ m, (wtz α m).re = 0 := fun m => by simp [wtz]
  have hwz_im : ∀ m, (wtz α m).im = wty α m := fun m => by simp [wtz]
  -- the poles of `D` in the closed strip
  have hpole : ∀ z : ℂ, c ≤ z.im → z.im ≤ Y → wtD α z = 0 → z ∈ (↑Sf ∪ ↑Sb : Set ℂ) := by
    intro z h1 h2 h3
    obtain ⟨m, hm, rfl⟩ := wtD_zero hα hc0 h1 h2 h3
    rcases hm.lt_or_eq with hm | hm
    · left; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩)
    · right; rw [hm]; simp [hSb]
  have hcontAt : ∀ z : ℂ, wtD α z ≠ 0 → ContinuousAt (wtF α n) z := fun z hz =>
    (wtN_diff α n).continuous.continuousAt.div (wtD_diff α).continuous.continuousAt hz
  have hdiffAt : ∀ z : ℂ, wtD α z ≠ 0 → DifferentiableAt ℂ (wtF α n) z := fun z hz =>
    ((wtN_diff α n) z).div ((wtD_diff α) z) hz
  -- the rectangle identity for each `T ≥ 1`
  have hrect : ∀ T : ℝ, 1 ≤ T →
      2 * π * I * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + π * I * wtres α n (wtz α n) =
        (∫ x in (-T)..T, wtF α n (x + c * I)) + I * (∫ y in c..Y, wtF α n (T + y * I)) -
          2 * K * (∫ x in (0 : ℝ)..T, watsonJ1Integrand α x) -
          I * (∫ y in c..Y, wtF α n ((-T : ℝ) + y * I)) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hPV := rect_residue_simple_poles (a := -T) (b := T) (c := c) (d := Y) (by linarith) hcY
      Sf Sb
      (by
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
        rw [mem_reProdIm, hwz_re, hwz_im]
        exact ⟨⟨by linarith, hT0⟩, ⟨lt_of_lt_of_le hc1 (wty_le α hα (Nat.zero_le m)),
          wty_lt α hα (Finset.mem_range.1 hm)⟩⟩)
      (by
        intro p hp
        rw [hSb, Finset.mem_singleton] at hp; subst hp
        rw [mem_reProdIm, hwz_re, hwz_im]
        exact ⟨⟨by linarith, hT0⟩, Or.inr rfl⟩)
      (wtF α n)
      (by
        intro z hz
        refine (hcontAt z fun h0 => hz.2 ?_).continuousWithinAt
        have hz1 := hz.1
        rw [mem_reProdIm] at hz1
        exact hpole z hz1.2.1 hz1.2.2 h0)
      (by
        intro w hw
        refine hdiffAt w fun h0 => ?_
        have hw' := hw.1; rw [mem_reProdIm] at hw'
        rcases hpole w hw'.2.1.le hw'.2.2.le h0 with h | h
        · exact hw.2 h
        · simp [hSb] at h; rw [h, hwz_im] at hw'; exact lt_irrefl _ hw'.2.2)
      (wtres α n)
      (by
        intro p hp
        have hp' : p ∈ (↑Sf ∪ ↑Sb : Set ℂ) := by simpa using hp
        have : ∃ m, p = wtz α m := by
          rcases Finset.mem_union.1 hp with h | h
          · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨m, rfl⟩
          · rw [hSb, Finset.mem_singleton] at h; exact ⟨n, h⟩
        obtain ⟨m, rfl⟩ := this
        exact wt_hasRes α hα n m (fun h => h.2 hp'))
    rw [Finset.sum_image (fun x _ y _ h => hinj h), hSb, Finset.sum_singleton] at hPV
    -- evaluate the punctured boundary integral for `0 < ε < T`
    have hpunct : ∀ ε, 0 < ε → ε < T →
        rectBoundaryIntegralPunct (wtF α n) (-T) T c Y ↑Sb ε =
          (∫ x in (-T)..T, wtF α n (x + c * I)) + I * (∫ y in c..Y, wtF α n (T + y * I)) -
            2 * K * (∫ x in ε..T, watsonJ1Integrand α x) -
            I * (∫ y in c..Y, wtF α n ((-T : ℝ) + y * I)) := by
      intro ε hε hεT
      unfold rectBoundaryIntegralPunct
      have hb : {p ∈ (↑Sb : Set ℂ) | p.im = c} = ∅ := by
        ext p; simp only [hSb, Finset.coe_singleton, mem_ofPred_eq, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        rintro rfl; rw [hwz_im]; exact hcY.ne'
      have ht : {p ∈ (↑Sb : Set ℂ) | p.im = Y} = {wtz α n} := by
        ext p; simp only [hSb, Finset.coe_singleton, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hwz_im n⟩
      rw [hb, ht, biUnion_empty, diff_empty, biUnion_singleton, hwz_re, zero_sub, zero_add,
        ← intervalIntegral.integral_of_le (by linarith)]
      have htop := wt_top_punct α hα n hε hεT
      have hYI : ∀ x : ℝ, (x : ℂ) + (Y : ℂ) * I = x + wtz α n := fun x => rfl
      simp only [hYI]
      rw [htop]
    have hlim : Tendsto (fun ε ↦ rectBoundaryIntegralPunct (wtF α n) (-T) T c Y ↑Sb ε) (𝓝[>] 0)
        (𝓝 ((∫ x in (-T)..T, wtF α n (x + c * I)) + I * (∫ y in c..Y, wtF α n (T + y * I)) -
            2 * K * (∫ x in (0 : ℝ)..T, watsonJ1Integrand α x) -
            I * (∫ y in c..Y, wtF α n ((-T : ℝ) + y * I)))) := by
      have h1 := ((wt_M_tail α hα hT0.le).const_mul (2 * K))
      have h2 := ((tendsto_const_nhds (x := (∫ x in (-T)..T, wtF α n (x + c * I)) +
        I * (∫ y in c..Y, wtF α n (T + y * I)))).sub h1).sub
        (tendsto_const_nhds (x := I * (∫ y in c..Y, wtF α n ((-T : ℝ) + y * I))))
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT0] with ε hε
      exact (hpunct ε hε.1 hε.2).symm
    exact tendsto_nhds_unique hPV hlim
  -- `T → ∞`
  set V : ℝ → ℝ := fun T ↦ 4 * π * Real.exp (3 / 2 * α * Y ^ 2) *
      (Real.exp (-(3 / 2) * α * T ^ 2) * (2 * Real.cosh (α * T) + 1)) /
        (2 * |Real.sinh (3 / 2 * α * T)|) with hV
  have hVlim : Tendsto V atTop (𝓝 0) := wt_vert_tendsto α hα Y
  have hvert : ∀ s : ℝ, s ≠ 0 → ∀ y ∈ Set.uIoc c Y, ‖wtF α n (s + y * I)‖ ≤ V |s| := by
    intro s hs y hy
    rw [uIoc_of_le hcY.le] at hy
    have := wtF_vert_bound α hα n (Y := Y) hs (by linarith [hy.1]) hy.2
    refine this.trans (le_of_eq ?_)
    simp only [hV]
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_sq, mul_neg, Real.cosh_neg, mul_neg, Real.sinh_neg, abs_neg]
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun T : ℝ ↦ ∫ y in c..Y, wtF α n ((σ * T : ℝ) + y * I)) atTop (𝓝 0) := by
    intro σ hσ
    have habs : ∀ T : ℝ, 0 < T → |σ * T| = T := fun T hT => by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hT]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hVlim.mul_const (|Y - c|))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hs : σ * T ≠ 0 := by
      rcases hσ with rfl | rfl <;> simp [hT.ne']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := Y)
      (f := fun y : ℝ ↦ wtF α n ((σ * T : ℝ) + y * I)) (C := V T) (fun y hy => by
        have := hvert (σ * T) hs y hy; rwa [habs T hT] at this)
    exact this
  have hR := hside 1 (Or.inl rfl)
  have hL := hside (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hR hL
  have hB : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..T, wtF α n (x + c * I)) atTop
      (𝓝 (∫ x : ℝ, wtF α n (x + c * I))) :=
    intervalIntegral_tendsto_integral (wtF_bot_int α hα n hc0 hc3) tendsto_neg_atTop_atBot tendsto_id
  have hM : Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, watsonJ1Integrand α x) atTop
      (𝓝 (watsonJ1 α)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (wt_integrable (by simpa using hα)) tendsto_id
  have hall := (((hB.add (hR.const_mul I)).sub (hM.const_mul (2 * K))).sub (hL.const_mul I))
  have hconst : Tendsto (fun T : ℝ ↦ (∫ x in (-T)..T, wtF α n (x + c * I)) +
      I * (∫ y in c..Y, wtF α n (T + y * I)) - 2 * K * (∫ x in (0 : ℝ)..T, watsonJ1Integrand α x) -
      I * (∫ y in c..Y, wtF α n ((-T : ℝ) + y * I))) atTop
      (𝓝 (2 * π * I * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + π * I * wtres α n (wtz α n))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hrect T hT
  have huniq := tendsto_nhds_unique hconst hall
  rw [huniq]; ring


/-! #### Steps 2–4: the residues `λ_{n,m}` and the rearranged residue sum -/

/-- `λ_{n,m}` in closed form (Step 2). -/
private lemma wtres_val (α : ℝ) (hα : 0 < α) (n m : ℕ) :
    wtres α n (wtz α m) = (4 * π / (3 * α) : ℂ) * (-1 : ℂ) ^ m *
      ((2 * Real.cos ((2 * m + 1) * π / 3) - 1 : ℝ) : ℂ) *
      cexp (-((π ^ 2 / α) * ((2 * n + 1) * (2 * m + 1) / 3 - (2 * m + 1) ^ 2 / 6)) : ℝ) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  unfold wtres
  rw [wtD_deriv, wt_sinh_wtz α hα]
  unfold wtN
  have hexp : (2 * (n : ℂ) + 1) * π * I * wtz α m - 3 / 2 * α * wtz α m ^ 2 =
      ((-((π ^ 2 / α) * ((2 * n + 1) * (2 * m + 1) / 3 - (2 * m + 1) ^ 2 / 6)) : ℝ) : ℂ) := by
    unfold wtz wty; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have hcosh : Complex.cosh (α * wtz α m) = Real.cos ((2 * m + 1) * π / 3) := by
    rw [show (α : ℂ) * wtz α m = (((2 * m + 1) * π / 3 : ℝ) : ℂ) * I by
      unfold wtz wty; push_cast; field_simp, Complex.cosh_mul_I, ofReal_cos]
  rw [hexp, hcosh]
  push_cast
  have h1 : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  field_simp
  rw [show ((-1 : ℂ) ^ m) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

/-- `ρ_m = e^{2πi z_m} = e^{-2(2m+1)β/3}`. -/
private noncomputable def wtrho (α : ℝ) (m : ℕ) : ℂ :=
  cexp (-(2 * (2 * m + 1) / 3 * (π ^ 2 / α)) : ℝ)

private lemma wtres_shift (α : ℝ) (hα : 0 < α) (m k : ℕ) :
    wtres α (m + k) (wtz α m) = wtres α m (wtz α m) * wtrho α m ^ k := by
  rw [wtres_val α hα, wtres_val α hα, wtrho, ← Complex.exp_nat_mul]
  have key : cexp ((-(π ^ 2 / α * ((2 * ((m + k : ℕ) : ℝ) + 1) * (2 * m + 1) / 3 -
      (2 * m + 1) ^ 2 / 6)) : ℝ) : ℂ) =
      cexp ((-(π ^ 2 / α * ((2 * (m : ℝ) + 1) * (2 * m + 1) / 3 - (2 * m + 1) ^ 2 / 6)) : ℝ) : ℂ) *
        cexp ((k : ℂ) * ((-(2 * (2 * m + 1) / 3 * (π ^ 2 / α)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [key]; ring

private lemma wt_cos_mod3 (m : ℕ) :
    2 * Real.cos ((2 * m + 1) * π / 3) - 1 =
      if m % 3 = 1 then -3 else 0 := by
  set p := m / 3
  have hshift : ∀ r : ℕ, m = 3 * p + r → (2 * (m : ℝ) + 1) * π / 3 =
      (2 * (r : ℝ) + 1) * π / 3 + (p : ℝ) * (2 * π) := fun r hr => by
    have : (m : ℝ) = 3 * p + r := by exact_mod_cast hr
    rw [this]; ring
  obtain h | h | h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  · rw [hshift 0 (by omega), Real.cos_add_nat_mul_two_pi, if_neg (by omega)]
    rw [show (2 * ((0 : ℕ) : ℝ) + 1) * π / 3 = π / 3 by push_cast; ring, Real.cos_pi_div_three]
    norm_num
  · rw [hshift 1 (by omega), Real.cos_add_nat_mul_two_pi, if_pos h]
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * π / 3 = π by push_cast; ring, Real.cos_pi]
    norm_num
  · rw [hshift 2 (by omega), Real.cos_add_nat_mul_two_pi, if_neg (by omega)]
    rw [show (2 * ((2 : ℕ) : ℝ) + 1) * π / 3 = -(π / 3) + ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_three]
    norm_num

/-- **Step 3 (rearrangement) + Step 4 (diagonal)**: the residue part of the sum over `n`. -/
private lemma wt_resid_sum (α : ℝ) (hα : 0 < α) :
    HasSum (fun n : ℕ ↦ 2 * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + wtres α n (wtz α n))
      ((4 * π / α : ℂ) * cexp (-(3 / 2) * ((π ^ 2 / α : ℝ) : ℂ)) *
        (∑' p : ℕ, (-1 : ℂ) ^ p * cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (6 * p * (p + 1)) *
          (1 + cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2)) /
            (1 - cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2)))) := by
  set β : ℝ := π ^ 2 / α with hβ
  have hβ0 : 0 < β := by positivity
  set rd : ℕ → ℂ := fun m ↦ wtres α m (wtz α m) with hrd
  set b : ℕ × ℕ → ℂ := fun x ↦ (if x.2 = 0 then 1 else 2) * wtres α (x.1 + x.2) (wtz α x.1) with hb
  have hρn : ∀ m, ‖wtrho α m‖ = Real.exp (-(2 * (2 * m + 1) / 3 * β)) := fun m => by
    rw [wtrho, Complex.norm_exp, ofReal_re]
  have hρ1 : ∀ m, ‖wtrho α m‖ < 1 := fun m => by
    rw [hρn]
    have : (0 : ℝ) < 2 * (2 * m + 1) / 3 := by positivity
    have := mul_pos this hβ0
    calc Real.exp (-(2 * (2 * m + 1) / 3 * β)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  -- bound on the diagonal
  have hrdn : ∀ m, ‖rd m‖ ≤ 4 * π / α * Real.exp (-β / 6) * Real.exp (-β / 3) ^ m := fun m => by
    simp only [hrd]
    rw [wtres_val α hα, wt_cos_mod3]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, ofReal_re, norm_pow, norm_neg, norm_one,
      one_pow, mul_one]
    have h4 : ‖(4 * π / (3 * α) : ℂ)‖ = 4 * π / (3 * α) := by
      rw [show (4 * π / (3 * α) : ℂ) = ((4 * π / (3 * α) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h4]
    have hc : ‖((if m % 3 = 1 then (-3 : ℝ) else 0 : ℝ) : ℂ)‖ ≤ 3 := by
      split_ifs <;> simp
    have he : Real.exp (-(β * ((2 * m + 1) * (2 * m + 1) / 3 - (2 * m + 1) ^ 2 / 6))) ≤
        Real.exp (-β / 6) * Real.exp (-β / 3) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg hβ0.le (mul_nonneg hm hm), mul_nonneg hβ0.le hm]
    calc 4 * π / (3 * α) * ‖((if m % 3 = 1 then (-3 : ℝ) else 0 : ℝ) : ℂ)‖ *
          Real.exp (-(β * ((2 * m + 1) * (2 * m + 1) / 3 - (2 * m + 1) ^ 2 / 6)))
        ≤ 4 * π / (3 * α) * 3 * (Real.exp (-β / 6) * Real.exp (-β / 3) ^ m) := by
          gcongr
      _ = _ := by field_simp
  have hbn : ∀ x : ℕ × ℕ, ‖b x‖ ≤ (2 * (4 * π / α * Real.exp (-β / 6))) *
      (Real.exp (-β / 3) ^ x.1 * Real.exp (-(2 / 3) * β) ^ x.2) := fun x => by
    simp only [hb]
    rw [wtres_shift α hα, norm_mul, norm_mul, norm_pow]
    have hc : ‖(if x.2 = 0 then (1 : ℂ) else 2)‖ ≤ 2 := by split_ifs <;> norm_num
    have hr : ‖wtrho α x.1‖ ^ x.2 ≤ Real.exp (-(2 / 3) * β) ^ x.2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [hρn]; apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
      nlinarith
    calc ‖(if x.2 = 0 then (1 : ℂ) else 2)‖ * (‖wtres α x.1 (wtz α x.1)‖ * ‖wtrho α x.1‖ ^ x.2)
        ≤ 2 * ((4 * π / α * Real.exp (-β / 6) * Real.exp (-β / 3) ^ x.1) *
          Real.exp (-(2 / 3) * β) ^ x.2) := by
          gcongr
          exact hrdn x.1
      _ = _ := by ring
  have hbs : Summable b := by
    refine Summable.of_norm_bounded ?_ hbn
    refine Summable.mul_left _ ?_
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) ?_) (fun _ => by positivity)
      (fun _ => by positivity)
    · rw [← Real.exp_zero]; apply Real.exp_lt_exp.2; linarith
    · rw [← Real.exp_zero]; apply Real.exp_lt_exp.2; nlinarith
  -- grouping by `m`: geometric series
  have hfib : ∀ m, HasSum (fun k ↦ b (m, k)) (rd m * (1 + wtrho α m) / (1 - wtrho α m)) := by
    intro m
    have hg := (hasSum_geometric_of_norm_lt_one (hρ1 m)).mul_left (2 * rd m)
    have hd := hasSum_ite_eq 0 (rd m)
    have h := hg.sub hd
    have h1 : 1 - wtrho α m ≠ 0 := by
      intro h0
      have h' : wtrho α m = 1 := (sub_eq_zero.1 h0).symm
      have := hρ1 m; rw [h', norm_one] at this; exact lt_irrefl _ this
    convert h using 1
    · funext k; simp only [hb, wtres_shift α hα]
      split_ifs with hk
      · subst hk; simp [hrd]; ring
      · simp [hrd]; ring
    · field_simp; ring
  have hm := hbs.hasSum.prod_fiberwise hfib
  -- grouping by `n`: the antidiagonals
  have hn : HasSum (fun n : ℕ ↦ 2 * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + wtres α n (wtz α n))
      (∑' x, b x) := by
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hbs.hasSum
    refine h1.sigma (fun n => ?_)
    have h3 := hasSum_fintype (fun c : Finset.HasAntidiagonal.antidiagonal n ↦ b (c : ℕ × ℕ))
    have hv : ∑ c : Finset.HasAntidiagonal.antidiagonal n, b (c : ℕ × ℕ) =
        2 * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + wtres α n (wtz α n) := by
      rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) b,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
      simp only [hb, Nat.sub_self, ite_true, one_mul, Nat.add_zero]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k < n := Finset.mem_range.1 hk
      rw [Nat.add_sub_cancel' hk'.le, if_neg (by omega)]
    rw [hv] at h3
    exact h3
  -- only `m ≡ 1 (mod 3)` contributes
  have hzero : ∀ x ∉ Set.range (fun p : ℕ ↦ 3 * p + 1),
      rd x * (1 + wtrho α x) / (1 - wtrho α x) = 0 := by
    intro x hx
    have : x % 3 ≠ 1 := fun h => hx ⟨x / 3, by simp only; omega⟩
    simp only [hrd]; rw [wtres_val α hα, wt_cos_mod3, if_neg this]; simp
  have hp := ((Function.Injective.hasSum_iff (g := fun p : ℕ ↦ 3 * p + 1)
    (fun a b h => by simpa using h) hzero).2 hm)
  have hval : ∀ p : ℕ, (fun x ↦ rd x * (1 + wtrho α x) / (1 - wtrho α x)) (3 * p + 1) =
      (4 * π / α : ℂ) * cexp (-(3 / 2) * (β : ℂ)) *
        ((-1 : ℂ) ^ p * cexp (-(β : ℂ)) ^ (6 * p * (p + 1)) * (1 + cexp (-(β : ℂ)) ^ (4 * p + 2)) /
          (1 - cexp (-(β : ℂ)) ^ (4 * p + 2))) := by
    intro p
    simp only [hrd]
    rw [wtres_val α hα, wt_cos_mod3, if_pos (by omega)]
    have hrho : wtrho α (3 * p + 1) = cexp (-(β : ℂ)) ^ (4 * p + 2) := by
      rw [wtrho, ← Complex.exp_nat_mul]; congr 1; rw [hβ]; push_cast; ring
    have hexp : cexp ((-(β * ((2 * ((3 * p + 1 : ℕ) : ℝ) + 1) * (2 * ((3 * p + 1 : ℕ) : ℝ) + 1) / 3 -
        (2 * ((3 * p + 1 : ℕ) : ℝ) + 1) ^ 2 / 6)) : ℝ)) =
        cexp (-(3 / 2) * (β : ℂ)) * cexp (-(β : ℂ)) ^ (6 * p * (p + 1)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hsign : (-1 : ℂ) ^ (3 * p + 1) = -(-1 : ℂ) ^ p := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hrho, hexp, hsign]
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    push_cast
    field_simp
  have hp' : HasSum (fun p : ℕ ↦ (4 * π / α : ℂ) * cexp (-(3 / 2) * (β : ℂ)) *
      ((-1 : ℂ) ^ p * cexp (-(β : ℂ)) ^ (6 * p * (p + 1)) * (1 + cexp (-(β : ℂ)) ^ (4 * p + 2)) /
        (1 - cexp (-(β : ℂ)) ^ (4 * p + 2)))) (∑' x, b x) := by
    convert hp using 1; funext p; exact (hval p).symm
  have hne : (4 * π / α : ℂ) * cexp (-(3 / 2) * (β : ℂ)) ≠ 0 := by
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) this) hα') (Complex.exp_ne_zero _)
  have hsum := (hp'.summable.mul_left ((4 * π / α : ℂ) * cexp (-(3 / 2) * (β : ℂ)))⁻¹)
  simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hsum
  rw [hp'.tsum_eq.symm.trans (tsum_mul_left)] at hn
  exact hn


/-! #### Step 1: the contour representation via `π / sin πz` -/

/-- `g(z) = e^{-3αz²/2} / cosh(αz/2)` (Step 1). -/
private noncomputable def wtg (α : ℝ) (z : ℂ) : ℂ :=
  cexp (-(3 / 2) * α * z ^ 2) / Complex.cosh (α * z / 2)

/-- `W(z) = (π / sin πz) g(z)` (Step 1). -/
private noncomputable def wtW (α : ℝ) (z : ℂ) : ℂ := π / Complex.sin (π * z) * wtg α z

private lemma wt_sq_norm_sin (u v : ℝ) :
    ‖Complex.sin (u + v * I)‖ ^ 2 = Real.sin u ^ 2 + Real.sinh v ^ 2 := by
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_cos, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq v
  have h2 := Real.sin_sq_add_cos_sq u
  nlinarith [h1, h2]

/-- `|cosh(αz/2)| ≥ cos(αc/2)` on the strip `|Im z| ≤ c`, `αc < π`. -/
private lemma wt_cosh_half_ge (α : ℝ) (hα : 0 < α) {c : ℝ} (hc : α * c < π) {z : ℂ}
    (hz : |z.im| ≤ c) : Real.cos (α * c / 2) ≤ ‖Complex.cosh (α * z / 2)‖ := by
  have h := wt_sq_norm_cosh (α * z.re / 2) (α * z.im / 2)
  rw [show (((α * z.re / 2 : ℝ) : ℂ) + ((α * z.im / 2 : ℝ) : ℂ) * I) = α * z / 2 by
    push_cast; conv_rhs => rw [← re_add_im z]
    ring] at h
  have hcos : Real.cos (α * c / 2) ≤ |Real.cos (α * z.im / 2)| := by
    have h1 : |α * z.im / 2| ≤ α * c / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hα, abs_two]
      have : α * |z.im| ≤ α * c := mul_le_mul_of_nonneg_left hz hα.le
      linarith
    have h2 : Real.cos (α * c / 2) ≤ Real.cos |α * z.im / 2| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
    rw [Real.cos_abs] at h2
    exact h2.trans (le_abs_self _)
  have : |Real.cos (α * z.im / 2)| ≤ ‖Complex.cosh (α * z / 2)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinh (α * z.re / 2))])
  linarith

private lemma wt_cos_half_pos (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 ≤ c) (hc : α * c < π) :
    0 < Real.cos (α * c / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, mul_nonneg hα.le hc0], by linarith⟩

/-- Bound for `g` on the strip `|Im z| ≤ c`. -/
private lemma wt_norm_g_le (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 ≤ c) (hc : α * c < π) {z : ℂ}
    (hz : |z.im| ≤ c) :
    ‖wtg α z‖ ≤ Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2) *
      Real.exp (-(3 / 2) * α * z.re ^ 2) := by
  unfold wtg
  rw [norm_div, Complex.norm_exp]
  have hre : (-(3 / 2) * (α : ℂ) * z ^ 2).re = -(3 / 2) * α * (z.re ^ 2 - z.im ^ 2) := by
    simp [sq, mul_re, mul_im]
  rw [hre]
  have hcpos := wt_cos_half_pos α hα hc0 hc
  have hch := wt_cosh_half_ge α hα hc hz
  have him2 : z.im ^ 2 ≤ c ^ 2 := by
    have := sq_abs z.im; rw [← this]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [div_le_iff₀ (lt_of_lt_of_le hcpos hch)]
  calc Real.exp (-(3 / 2) * α * (z.re ^ 2 - z.im ^ 2))
      = Real.exp (3 / 2 * α * z.im ^ 2) * Real.exp (-(3 / 2) * α * z.re ^ 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (3 / 2 * α * c ^ 2) * Real.exp (-(3 / 2) * α * z.re ^ 2) := by
        gcongr
    _ = Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2) * Real.exp (-(3 / 2) * α * z.re ^ 2) *
          Real.cos (α * c / 2) := by field_simp
    _ ≤ _ := by gcongr

private lemma wt_cosh_half_ne (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 ≤ c) (hc : α * c < π) {z : ℂ}
    (hz : |z.im| ≤ c) : Complex.cosh (α * z / 2) ≠ 0 := by
  intro h
  have := wt_cosh_half_ge α hα hc hz
  rw [h, norm_zero] at this
  linarith [wt_cos_half_pos α hα hc0 hc]

/-- `sin πz = 0` iff `z ∈ ℤ`. -/
private lemma wt_sin_pi_eq_zero {z : ℂ} : Complex.sin (π * z) = 0 ↔ ∃ k : ℤ, z = k := by
  rw [Complex.sin_eq_zero_iff]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by
      have := congrArg (· / (π : ℂ)) hk; field_simp at this; linear_combination this⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

private lemma wt_deriv_sin_pi (z : ℂ) :
    deriv (fun z : ℂ ↦ Complex.sin (π * z)) z = π * Complex.cos (π * z) := by
  have h := ((hasDerivAt_id z).const_mul (π : ℂ)).csin
  simp only [id, mul_one] at h
  rw [h.deriv]; ring

private lemma wtW_contAt (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 ≤ c) (hc : α * c < π) {z : ℂ}
    (hz : |z.im| ≤ c) (hs : Complex.sin (π * z) ≠ 0) : DifferentiableAt ℂ (wtW α) z := by
  have hch := wt_cosh_half_ne α hα hc0 hc hz
  have hsin : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin (π * z)) z :=
    ((differentiableAt_id).const_mul (π : ℂ)).csin
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (-(3 / 2) * α * z ^ 2)) z :=
    (((differentiableAt_id).pow 2).const_mul _).cexp
  have hcosh : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cosh (α * z / 2)) z :=
    (((differentiableAt_id).const_mul (α : ℂ)).div_const 2).ccosh
  have h := ((differentiableAt_const (π : ℂ)).div hsin hs).mul (hexp.div hcosh hch)
  exact h

/-- **Step 1, the rectangles**: the residue theorem for `W` on `[-N-½, N+½] × [-c, c]`. -/
private lemma wt_rect1 (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc : α * c < π) (N : ℕ) :
    rectBoundaryIntegral (wtW α) (-((N : ℝ) + 1 / 2)) ((N : ℝ) + 1 / 2) (-c) c =
      2 * π * I * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ k * wtg α k := by
  classical
  set b : ℝ := (N : ℝ) + 1 / 2 with hb
  set Sf : Finset ℂ := (Finset.Icc (-(N : ℤ)) N).image (fun k : ℤ ↦ (k : ℂ)) with hSf
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- zeros of `sin πz` in the closed rectangle
  have hpole : ∀ z : ℂ, z.re ∈ Icc (-b) b → Complex.sin (π * z) = 0 → z ∈ (↑Sf : Set ℂ) := by
    intro z hz h0
    obtain ⟨k, rfl⟩ := wt_sin_pi_eq_zero.1 h0
    simp only [intCast_re] at hz
    have h1 : -(N : ℤ) ≤ k := by
      have : (-(N : ℝ) - 1) < k := by linarith [hz.1]
      have : (-(N : ℤ) - 1) < k := by exact_mod_cast this
      omega
    have h2 : k ≤ N := by
      have : (k : ℝ) < N + 1 := by linarith [hz.2]
      have : k < (N : ℤ) + 1 := by exact_mod_cast this
      omega
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)
  have hrect := MockTheta.LerchSums.rect_residue_simple_poles_interior (a := -b) (b := b) (c := -c) (d := c)
    (by linarith) (by linarith) Sf
    (by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      rw [mem_reProdIm]; simp only [intCast_re, intCast_im]
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, hc0⟩⟩
      · have : (-(N : ℝ)) ≤ k := by exact_mod_cast h1
        linarith
      · have : (k : ℝ) ≤ N := by exact_mod_cast h2
        linarith)
    (wtW α)
    (by
      intro z hz
      have hz1 := hz.1; rw [mem_reProdIm] at hz1
      have him : |z.im| ≤ c := abs_le.2 hz1.2
      exact (wtW_contAt α hα hc0.le hc him (fun h0 => hz.2 (hpole z hz1.1 h0))).continuousAt.continuousWithinAt)
    (by
      intro w hw
      have hw1 := hw.1; rw [mem_reProdIm] at hw1
      have him : |w.im| ≤ c := abs_le.2 ⟨hw1.2.1.le, hw1.2.2.le⟩
      exact wtW_contAt α hα hc0.le hc him (fun h0 => hw.2 (hpole w ⟨hw1.1.1.le, hw1.1.2.le⟩ h0)))
    (fun p ↦ π * wtg α p / deriv (fun z : ℂ ↦ Complex.sin (π * z)) p)
    (by
      intro p hp
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      have hopen : IsOpen {w : ℂ | Complex.cosh (α * w / 2) ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      have hk : (k : ℂ) ∈ {w : ℂ | Complex.cosh (α * w / 2) ≠ 0} :=
        wt_cosh_half_ne α hα hc0.le hc (by simp; exact hc0.le)
      have hNd : ∀ᶠ w in 𝓝 (k : ℂ), DifferentiableAt ℂ (fun z ↦ π * wtg α z) w := by
        filter_upwards [hopen.mem_nhds hk] with w hw
        have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (-(3 / 2) * α * z ^ 2)) w :=
          (((differentiableAt_id).pow 2).const_mul _).cexp
        have hcosh : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cosh (α * z / 2)) w :=
          (((differentiableAt_id).const_mul (α : ℂ)).div_const 2).ccosh
        exact (differentiableAt_const (π : ℂ)).mul (hexp.div hcosh hw)
      have hDd : ∀ᶠ w in 𝓝 (k : ℂ), DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin (π * z)) w :=
        Eventually.of_forall fun w => ((differentiableAt_id).const_mul (π : ℂ)).csin
      have hderiv := wt_deriv_sin_pi (k : ℂ)
      have hcos : Complex.cos (π * k) = (-1 : ℂ) ^ k := by
        rw [show (π : ℂ) * k = ((k * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
          Real.cos_int_mul_pi]; push_cast; rfl
      obtain ⟨L, hL⟩ := hasSimplePoleResidue_div (G := wtW α) hNd hDd
        (by rw [show (π : ℂ) * k = (k : ℂ) * π by ring]; exact Complex.sin_int_mul_pi k)
        (by rw [hderiv, hcos]; exact mul_ne_zero hπ (zpow_ne_zero _ (by norm_num)))
        (Eventually.of_forall fun w => by unfold wtW; ring)
      refine ⟨L, hL.mono_left (nhdsWithin_mono _ ?_)⟩
      intro w hw hwk
      exact hw.2 (hwk ▸ Finset.mem_coe.2 hp))
  rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)] at hrect
  rw [hrect]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hderiv := wt_deriv_sin_pi (k : ℂ)
  have hcos : Complex.cos (π * k) = (-1 : ℂ) ^ k := by
    rw [show (π : ℂ) * k = ((k * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_int_mul_pi]; push_cast; rfl
  rw [hderiv, hcos]
  have h1 : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h2 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  field_simp
  linear_combination (-(wtg α k)) * h2

private lemma wtW_neg (α : ℝ) (z : ℂ) : wtW α (-z) = -wtW α z := by
  unfold wtW wtg
  rw [show (π : ℂ) * -z = -(π * z) by ring, Complex.sin_neg, show (α : ℂ) * -z / 2 = -(α * z / 2) by ring,
    Complex.cosh_neg, neg_sq]
  rw [div_neg]; ring

private lemma wt_norm_sin_ge_sinh {c : ℝ} (hc0 : 0 ≤ c) (x : ℝ) :
    Real.sinh (π * c) ≤ ‖Complex.sin (π * (x + c * I))‖ := by
  have h := wt_sq_norm_sin (π * x) (π * c)
  rw [show (((π * x : ℝ) : ℂ) + ((π * c : ℝ) : ℂ) * I) = π * (x + c * I) by push_cast; ring] at h
  have hs : 0 ≤ Real.sinh (π * c) := Real.sinh_nonneg_iff.2 (by positivity)
  calc Real.sinh (π * c) = √(Real.sinh (π * c) ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ √(‖Complex.sin (π * (x + c * I))‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h]; nlinarith [sq_nonneg (Real.sin (π * x))])
    _ = _ := Real.sqrt_sq (norm_nonneg _)

private lemma wt_norm_sin_half (N : ℕ) (y : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    1 ≤ ‖Complex.sin (π * ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I))‖ := by
  have h := wt_sq_norm_sin (π * (σ * ((N : ℝ) + 1 / 2))) (π * y)
  rw [show (((π * (σ * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I) =
    π * ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I) by push_cast; ring] at h
  have hsin : Real.sin (π * (σ * ((N : ℝ) + 1 / 2))) ^ 2 = 1 := by
    have h0 : Real.sin (π * ((N : ℝ) + 1 / 2)) ^ 2 = 1 := by
      rw [show π * ((N : ℝ) + 1 / 2) = π / 2 + N * π by ring, Real.sin_add_nat_mul_pi,
        Real.sin_pi_div_two, mul_one, ← pow_mul, mul_comm, pow_mul]; norm_num
    rcases hσ with rfl | rfl
    · simpa using h0
    · rw [show π * (-1 * ((N : ℝ) + 1 / 2)) = -(π * ((N : ℝ) + 1 / 2)) by ring, Real.sin_neg, neg_sq]
      exact h0
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(‖Complex.sin (π * ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I))‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h, hsin]; nlinarith [sq_nonneg (Real.sinh (π * y))])
    _ = _ := Real.sqrt_sq (norm_nonneg _)

private lemma wtW_top_int (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc : α * c < π) :
    Integrable (fun x : ℝ ↦ wtW α (x + c * I)) := by
  have hsh : 0 < Real.sinh (π * c) := Real.sinh_pos_iff.2 (by positivity)
  set C := π / Real.sinh (π * c) * (Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2))
  have him : ∀ x : ℝ, |((x : ℂ) + c * I).im| ≤ c := fun x => by simp [abs_of_pos hc0]
  have hcont : Continuous (fun x : ℝ ↦ wtW α (x + c * I)) := by
    rw [continuous_iff_continuousAt]; intro x
    have hs : Complex.sin (π * (x + c * I)) ≠ 0 := by
      intro h; have := wt_norm_sin_ge_sinh hc0.le x; rw [h, norm_zero] at this; linarith
    exact ContinuousAt.comp (g := wtW α) (f := fun x : ℝ ↦ (x : ℂ) + c * I) (x := x)
      (wtW_contAt α hα hc0.le hc (him x) hs).continuousAt (by fun_prop)
  have hg : Integrable (fun x : ℝ ↦ C * Real.exp (0 * x - 3 / 2 * α * x ^ 2)) :=
    (wt_gauss_int (by positivity : 0 < 3 / 2 * α) 0).const_mul C
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  unfold wtW
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h1 := wt_norm_sin_ge_sinh hc0.le x
  have h2 := wt_norm_g_le α hα hc0.le hc (him x)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at h2
  have he : Real.exp (0 * x - 3 / 2 * α * x ^ 2) = Real.exp (-(3 / 2) * α * x ^ 2) := by ring_nf
  rw [he]
  calc π / ‖Complex.sin (π * (x + c * I))‖ * ‖wtg α (x + c * I)‖
      ≤ π / Real.sinh (π * c) * (Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2) *
          Real.exp (-(3 / 2) * α * x ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- **Step 1** (contour representation, before expanding `1/sin`):
`2πi ∑_{k ∈ ℤ} (-1)^k g(k) = -2 ∫_ℝ W(x + ic) dx`. -/
private lemma wt_step1_rect (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc : α * c < π) (N : ℕ) :
    2 * π * I * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ k * wtg α k =
      -2 * (∫ x in (-((N : ℝ) + 1 / 2))..((N : ℝ) + 1 / 2), wtW α (x + c * I)) +
        I * ((∫ y in (-c)..c, wtW α (((N : ℝ) + 1 / 2 : ℝ) + y * I)) -
          ∫ y in (-c)..c, wtW α ((-((N : ℝ) + 1 / 2) : ℝ) + y * I)) := by
  have h := wt_rect1 α hα hc0 hc N
  unfold rectBoundaryIntegral at h
  have e1 : (fun x : ℝ ↦ wtW α (x + (-c : ℝ) * I)) = fun x : ℝ ↦ -wtW α ((-x : ℝ) + c * I) := by
    funext x; rw [← wtW_neg]; congr 1; push_cast; ring
  have e2 := intervalIntegral.integral_comp_neg (a := -((N : ℝ) + 1 / 2)) (b := (N : ℝ) + 1 / 2)
    (fun x : ℝ ↦ wtW α (x + c * I))
  simp only [neg_neg] at e2
  have hodd : (∫ x in (-((N : ℝ) + 1 / 2))..((N : ℝ) + 1 / 2), wtW α (x + (-c : ℝ) * I)) =
      -∫ x in (-((N : ℝ) + 1 / 2))..((N : ℝ) + 1 / 2), wtW α (x + c * I) := by
    rw [e1, intervalIntegral.integral_neg]
    congr 1
  rw [hodd] at h
  rw [← h]; ring

private lemma wt_side_bound (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc : α * c < π) (N : ℕ)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {y : ℝ} (hy : |y| ≤ c) :
    ‖wtW α ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I)‖ ≤
      π * (Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2)) *
        Real.exp (-(3 / 2) * α * ((N : ℝ) + 1 / 2) ^ 2) := by
  have him : |(((σ * ((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I).im| ≤ c := by simpa using hy
  have hs1 := wt_norm_sin_half N y σ hσ
  have hg := wt_norm_g_le α hα hc0.le hc him
  have hre : (((σ * ((N : ℝ) + 1 / 2) : ℝ) : ℂ) + y * I).re = σ * ((N : ℝ) + 1 / 2) := by simp
  rw [hre, show (σ * ((N : ℝ) + 1 / 2)) ^ 2 = ((N : ℝ) + 1 / 2) ^ 2 by
    rcases hσ with rfl | rfl <;> ring] at hg
  unfold wtW
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc π / ‖Complex.sin (π * ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I))‖ *
        ‖wtg α ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I)‖
      ≤ π / 1 * (Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2) *
          Real.exp (-(3 / 2) * α * ((N : ℝ) + 1 / 2) ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- **Step 1** (contour representation, before expanding `1/sin`):
`2πi ∑_{k ∈ ℤ} (-1)^k g(k) = -2 ∫_ℝ W(x + ic) dx`. -/
private lemma wt_step1 (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc : α * c < π) {s : ℂ}
    (hs : HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtg α k) s) :
    2 * π * I * s = -2 * ∫ x : ℝ, wtW α (x + c * I) := by
  have hbN_top : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ k * wtg α k) atTop
      (𝓝 s) := by
    refine hs.comp (Filter.tendsto_atTop_finset_of_monotone ?_ ?_)
    · intro m n hmn; exact Finset.Icc_subset_Icc (by omega) (by omega)
    · intro k; exact ⟨k.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have htop : Tendsto (fun N : ℕ ↦ ∫ x in (-((N : ℝ) + 1 / 2))..((N : ℝ) + 1 / 2), wtW α (x + c * I))
      atTop (𝓝 (∫ x : ℝ, wtW α (x + c * I))) :=
    intervalIntegral_tendsto_integral (wtW_top_int α hα hc0 hc) (tendsto_neg_atTop_atBot.comp hbN_top)
      hbN_top
  set C := Real.exp (3 / 2 * α * c ^ 2) / Real.cos (α * c / 2) with hC
  have hdec : Tendsto (fun N : ℕ ↦ π * C * Real.exp (-(3 / 2) * α * ((N : ℝ) + 1 / 2) ^ 2) * |c - -c|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ -(3 / 2) * α * ((N : ℝ) + 1 / 2) ^ 2) atTop atBot :=
      ((tendsto_pow_atTop two_ne_zero).comp hbN_top).const_mul_atTop_of_neg
        (r := -(3 / 2) * α) (by nlinarith)
    have := ((Real.tendsto_exp_atBot.comp h1).const_mul (π * C)).mul_const (|c - -c|)
    simpa using this
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun N : ℕ ↦ ∫ y in (-c)..c, wtW α ((σ * ((N : ℝ) + 1 / 2) : ℝ) + y * I)) atTop
        (𝓝 0) := by
    intro σ hσ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun N => ?_) hdec
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    have hy' : |y| ≤ c := by
      rw [uIoc_of_le (by linarith)] at hy; exact abs_le.2 ⟨hy.1.le, hy.2⟩
    exact wt_side_bound α hα hc0 hc N σ hσ hy'
  have hR := hside 1 (Or.inl rfl)
  have hL := hside (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hR hL
  have hall := (htop.const_mul (-2)).add ((hR.sub hL).const_mul I)
  have hlhs := hsum.const_mul (2 * π * I)
  have := tendsto_nhds_unique hlhs
    (hall.congr' (Eventually.of_forall fun N => (wt_step1_rect α hα hc0 hc N).symm))
  rw [this]; simp


/-! #### Step 1 (rest) and the assembly of the core identity -/

/-- `2 · (Appell term at q = e^{-α}) = (-1)^k g(k)`. -/
private lemma wt_appell_term (α : ℝ) (hα : 0 < α) (k : ℤ) :
    2 * appellATerm (cexp (-(α : ℂ))) k = (-1 : ℂ) ^ k * wtg α k := by
  unfold appellATerm wtg
  have hdiv : ((k * (3 * k + 1) / 2 : ℤ) : ℂ) = (k : ℂ) * (3 * k + 1) / 2 := by
    have h2 : (2 : ℤ) ∣ k * (3 * k + 1) := by
      obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
      exact ⟨m + k * k, by linear_combination hm⟩
    obtain ⟨m, hm⟩ := h2
    rw [hm, Int.mul_ediv_cancel_left _ two_ne_zero]
    have : ((k * (3 * k + 1) : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by rw [hm]
    push_cast at this ⊢
    linear_combination -this / 2
  have hch : Complex.cosh ((α : ℂ) * k / 2) = (cexp (α * k / 2) + cexp (-(α * k / 2))) / 2 := by
    rw [← Complex.two_cosh]; ring
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, hdiv, hch]
  have h1 : (1 : ℂ) + cexp (k * -(α : ℂ)) = cexp (-(α * k / 2)) * (cexp (α * k / 2) + cexp (-(α * k / 2))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show -((α : ℂ) * k / 2) + α * k / 2 = 0 by ring, Complex.exp_zero,
      show -((α : ℂ) * k / 2) + -(α * k / 2) = k * -(α : ℂ) by ring]
  rw [h1]
  have hne1 : cexp (-((α : ℂ) * k / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : cexp ((α : ℂ) * k / 2) + cexp (-((α : ℂ) * k / 2)) ≠ 0 := by
    rw [show cexp ((α : ℂ) * k / 2) + cexp (-((α : ℂ) * k / 2)) =
      ((Real.exp (α * k / 2) + Real.exp (-(α * k / 2)) : ℝ) : ℂ) by push_cast; ring_nf]
    exact_mod_cast (by positivity : (0 : ℝ) < Real.exp (α * k / 2) + Real.exp (-(α * k / 2))).ne'
  have hsplit : cexp ((k : ℂ) * (3 * k + 1) / 2 * -(α : ℂ)) =
      cexp (-(3 / 2) * α * (k : ℂ) ^ 2) * cexp (-((α : ℂ) * k / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit]
  field_simp

/-- **Step 1, input**: `∑_{k ∈ ℤ} (-1)^k g(k) = f(q)(q;q)_∞`, `q = e^{-α}`. -/
private lemma wt_appell_sum (α : ℝ) (hα : 0 < α) :
    HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k * wtg α k)
      (thirdOrder .f (cexp (-(α : ℂ))) * BaileyChain.qPochhammerInf (cexp (-(α : ℂ))) (cexp (-(α : ℂ)))) := by
  have hq : ‖cexp (-(α : ℂ))‖ < 1 := by rw [Complex.norm_exp]; simp; exact hα
  have hq0 : 0 < ‖cexp (-(α : ℂ))‖ := by rw [Complex.norm_exp]; exact Real.exp_pos _
  obtain ⟨hs, hf⟩ := f_eq_appellLerch hq0 hq
  have hP := BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h := (hs.of_norm.hasSum).mul_left 2
  simp only [wt_appell_term α hα] at h
  convert h using 1
  rw [hf]; field_simp

private lemma wtF_geom (α : ℝ) (n : ℕ) (z : ℂ) :
    wtF α n z = wtF α 0 z * cexp (2 * π * I * z) ^ n := by
  unfold wtF wtN
  rw [← Complex.exp_nat_mul]
  have : cexp ((2 * (n : ℂ) + 1) * π * I * z - 3 / 2 * α * z ^ 2) =
      cexp ((2 * ((0 : ℕ) : ℂ) + 1) * π * I * z - 3 / 2 * α * z ^ 2) * cexp (n * (2 * π * I * z)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

private lemma wt_cosh_triple (u : ℂ) : Complex.cosh u * (2 * Complex.cosh (2 * u) - 1) =
    Complex.cosh (3 * u) := by
  rw [Complex.cosh_three_mul, Complex.cosh_two_mul]
  have := Complex.cosh_sq u
  linear_combination (-2 * Complex.cosh u) * this

/-- **Step 1, expansion**: on `Im z = c`, `-W(z) = ∑_{n ≥ 0} F_n(z)`. -/
private lemma wt_expand (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < wty α 0) {z : ℂ}
    (hzc : z.im = c) :
    HasSum (fun n : ℕ ↦ wtF α n z) (-wtW α z) := by
  have hc3 : 3 / 2 * α * c < π / 2 := by
    have : c < π / (3 * α) := by simpa [wty] using hc1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hcπ : α * c < π := by nlinarith [Real.pi_pos]
  have him : |z.im| ≤ c := by rw [hzc, abs_of_pos hc0]
  have hv0 : cexp (π * I * z) ≠ 0 := Complex.exp_ne_zero _
  have hre : (π * I * z).re = -(π * c) := by
    rw [← hzc]; simp [mul_re]
  have hvn : ‖cexp (π * I * z)‖ = Real.exp (-(π * c)) := by
    rw [Complex.norm_exp, hre]
  have hu : cexp (2 * π * I * z) = cexp (π * I * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hun : ‖cexp (π * I * z) ^ 2‖ < 1 := by
    rw [norm_pow, hvn, ← Real.exp_nat_mul]
    calc Real.exp ((2 : ℕ) * -(π * c)) < Real.exp 0 := Real.exp_lt_exp.2 (by
          push_cast; nlinarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  have h1u : 1 - cexp (π * I * z) ^ 2 ≠ 0 := by
    intro h; have : cexp (π * I * z) ^ 2 = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hun; exact lt_irrefl _ hun
  have hgeom := (hasSum_geometric_of_norm_lt_one hun).mul_left (wtF α 0 z)
  rw [← hu] at hgeom
  have hterm : (fun n : ℕ ↦ wtF α n z) = fun n ↦ wtF α 0 z * cexp (2 * π * I * z) ^ n :=
    funext fun n => wtF_geom α n z
  rw [hterm, hu]
  rw [hu] at hgeom
  convert hgeom using 1
  -- the sum
  have hsin : Complex.sin (π * z) = ((cexp (π * I * z))⁻¹ - cexp (π * I * z)) * I / 2 := by
    have hd : Complex.sin (π * z) = (cexp (-(π * z) * I) - cexp ((π * z) * I)) * I / 2 := rfl
    have e1 : cexp (-(π * z) * I) = (cexp (π * I * z))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have e2 : cexp ((π * z) * I) = cexp (π * I * z) := by
      congr 1; ring
    rw [hd, e1, e2]
  have hsin0 : Complex.sin (π * z) ≠ 0 := by
    intro h; have := wt_norm_sin_ge_sinh hc0.le z.re
    rw [← hzc, re_add_im, h, norm_zero] at this
    rw [hzc] at this
    linarith [Real.sinh_pos_iff.2 (by positivity : 0 < π * c)]
  have hD0 : Complex.cosh (3 / 2 * α * z) ≠ 0 := by
    intro h
    have := wt_norm_D_ge_cos α z
    rw [wtD, h, mul_zero, norm_zero] at this
    have hcos : 0 < Real.cos (3 / 2 * α * z.im) := by
      rw [hzc]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, mul_pos hα hc0], hc3⟩
    linarith [abs_pos.2 hcos.ne']
  have hCh0 := wt_cosh_half_ne α hα hc0.le hcπ him
  have htri := wt_cosh_triple ((α : ℂ) * z / 2)
  rw [show 2 * ((α : ℂ) * z / 2) = α * z by ring, show 3 * ((α : ℂ) * z / 2) = 3 / 2 * α * z by ring]
    at htri
  have h2C : 2 * Complex.cosh (α * z) - 1 ≠ 0 := by
    intro h; rw [h, mul_zero] at htri; exact hD0 htri.symm
  have hvv : (cexp (π * I * z))⁻¹ - cexp (π * I * z) ≠ 0 := by
    intro h; apply hsin0; rw [hsin, h]; ring
  unfold wtF wtN wtD wtW wtg
  rw [hsin, ← htri]
  have hexp : cexp ((2 * ((0 : ℕ) : ℂ) + 1) * π * I * z - 3 / 2 * α * z ^ 2) =
      cexp (π * I * z) * cexp (-(3 / 2) * α * z ^ 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  field_simp
  have h2C' : 2 * Complex.cosh (z * α) - 1 ≠ 0 := by rwa [mul_comm z]
  have hCh' : Complex.cosh (z * α / 2) ≠ 0 := by rwa [mul_comm z]
  rw [I_sq]
  field_simp
  ring

/-- **Step 1, Fubini**: `∑_n ∫ F_n(x + ic) dx = -∫ W(x + ic) dx`. -/
private lemma wt_fubini (α : ℝ) (hα : 0 < α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < wty α 0) :
    HasSum (fun n : ℕ ↦ ∫ x : ℝ, wtF α n (x + c * I)) (-∫ x : ℝ, wtW α (x + c * I)) := by
  have hc3 : 3 / 2 * α * c < π / 2 := by
    have : c < π / (3 * α) := by simpa [wty] using hc1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hnorm : ∀ n : ℕ, ∀ x : ℝ, ‖wtF α n (x + c * I)‖ =
      ‖wtF α 0 (x + c * I)‖ * Real.exp (-(2 * π * c)) ^ n := fun n x => by
    have hre : (2 * π * I * ((x : ℂ) + c * I)).re = -(2 * π * c) := by simp [mul_re]
    rw [wtF_geom, norm_mul, norm_pow, Complex.norm_exp, hre]
  have hI : ∀ n : ℕ, ∫ x : ℝ, ‖wtF α n (x + c * I)‖ =
      (∫ x : ℝ, ‖wtF α 0 (x + c * I)‖) * Real.exp (-(2 * π * c)) ^ n := fun n => by
    rw [← integral_mul_const]; congr 1; funext x; exact hnorm n x
  have hsum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖wtF α n (x + c * I)‖) := by
    have hlt : Real.exp (-(2 * π * c)) < 1 := by
      calc Real.exp (-(2 * π * c)) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
        _ = 1 := Real.exp_zero
    exact ((summable_geometric_of_lt_one (by positivity) hlt).mul_left
      (∫ x : ℝ, ‖wtF α 0 (x + c * I)‖)).congr (fun n => (hI n).symm)
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun n : ℕ ↦ fun x : ℝ ↦ wtF α n (x + c * I)) (fun n => wtF_bot_int α hα n hc0 hc3) hsum
  rw [← integral_neg]
  convert h using 2
  funext x
  exact ((wt_expand α hα hc0 hc1 (z := (x : ℂ) + c * I) (by simp)).tsum_eq).symm

/-- **The core identity** `wtCore α` for real `α > 0` (Steps 1–5 assembled). -/
private lemma wt_core (α : ℝ) (hα : 0 < α) : wtCore α := by
  set c : ℝ := π / (6 * α) with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c < wty α 0 := by
    have : π / (6 * α) < π / (3 * α) :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    simpa [wty, hcdef] using this
  have hcπ : α * c < π := by
    rw [hcdef, mul_div_assoc', mul_comm α π, mul_div_mul_right _ _ hα.ne']
    linarith [Real.pi_pos]
  set s := thirdOrder .f (cexp (-(α : ℂ))) * BaileyChain.qPochhammerInf (cexp (-(α : ℂ))) (cexp (-(α : ℂ)))
  have hs := wt_appell_sum α hα
  have h1 := wt_step1 α hα hc0 hcπ hs
  have hF := wt_fubini α hα hc0 hc1
  -- `∑_n ∫ F_n = π i s`
  have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hval : -∫ x : ℝ, wtW α (x + c * I) = π * I * s := by linear_combination -h1 / 2
  rw [hval] at hF
  -- each integral by `wt_shift`
  set R := fun n : ℕ ↦ 2 * ∑ m ∈ Finset.range n, wtres α n (wtz α m) + wtres α n (wtz α n)
  set T := fun n : ℕ ↦ (-1 : ℂ) ^ n * (Real.sin ((2 * n + 1) * π / 3) : ℂ) * wtE α (2 * n + 1)
  have hsplit : ∀ n : ℕ, ∫ x : ℝ, wtF α n (x + c * I) = π * I * (R n + 8 * watsonJ1 α * T n) := by
    intro n
    rw [wt_shift α hα n hc0 hc1]
    simp only [R, T, wtE, wtEh, wtth]
    push_cast
    ring_nf
  simp_rw [hsplit] at hF
  have hF' : HasSum (fun n ↦ R n + 8 * watsonJ1 α * T n) s := by
    have := hF.mul_left (π * I)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hπI, one_mul] at this
    exact this
  have hRes := wt_resid_sum α hα
  have hT := hF'.sub hRes
  have hT' : HasSum (fun n ↦ 8 * watsonJ1 α * T n) (s - (4 * π / α : ℂ) *
      cexp (-(3 / 2) * ((π ^ 2 / α : ℝ) : ℂ)) *
        (∑' p : ℕ, (-1 : ℂ) ^ p * cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (6 * p * (p + 1)) *
          (1 + cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2)) /
            (1 - cexp (-((π ^ 2 / α : ℝ) : ℂ)) ^ (4 * p + 2)))) := by
    convert hT using 1; funext n; ring
  have htsum := hT'.tsum_eq
  rw [tsum_mul_left] at htsum
  unfold wtCore
  linear_combination -htsum

end WtShift

/-- Auxiliary (used by rows 3.8.2/3.8.3): `f` and `ω` are holomorphic on the unit disc
(public wrapper of the Step 8 staging lemma). -/
theorem thirdOrder_f_omega_differentiableOn :
    DifferentiableOn ℂ (thirdOrder .f) (Metric.ball 0 1) ∧
    DifferentiableOn ℂ (thirdOrder .omega) (Metric.ball 0 1) :=
  wt_thirdOrder_diff

/-! ### Row 3.3.1: Watson's transformation theorem (`p2:thm:watson`) -/

/-- **Theorem 3.3.1** (`p2:thm:watson`, Watson 1936). Let `Re α > 0`, `q = e^{-α}`, `β = π²/α`,
`q₁ = e^{-β}`. Then the integral `J₁(α)` converges absolutely and
`q^{-1/24} f(q) = 2 √(2π/α) q₁^{4/3} ω(q₁²) + 4 √(3α/(2π)) J₁(α)
               = 2 √(2π/α) q₁^{4/3} ω(q₁²) + 2 √(6α/π) J₁(α)`,
with `q^{-1/24} = e^{α/24}`, `q₁^{4/3} = e^{-4β/3}` and principal square roots. -/
theorem watson_f_omega {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (watsonJ1Integrand α) (Ioi 0) ∧
    cexp (α / 24) * thirdOrder .f (cexp (-α)) =
      2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
          thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) +
        4 * sqrtBranch (3 * α / (2 * π)) * watsonJ1 α ∧
    cexp (α / 24) * thirdOrder .f (cexp (-α)) =
      2 * sqrtBranch (2 * π / α) * cexp (-4 * (π ^ 2 / α) / 3) *
          thirdOrder .omega (cexp (-2 * (π ^ 2 / α))) +
        2 * sqrtBranch (6 * α / π) * watsonJ1 α := by
  exact wt_watson_of_core wt_core hα

end MockTheta.ThirdOrder
