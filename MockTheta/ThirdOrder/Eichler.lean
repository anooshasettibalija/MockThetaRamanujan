import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.Kernel.Wirtinger
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Theta
import MockTheta.ThirdOrder.Vector

/-!
# The Eichler integral `𝐆` and the main theorem

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.7 The Eichler integral `𝐆`; §3.8 Main theorem.

The non-holomorphic Eichler integral `𝐆(τ) = 2i√3 ∫_{-τ̄}^{i∞} 𝐠̃(z) / √(-i(z + τ)) dz`
(`𝐠̃ = (G₁, G₀, -G₂)ᵀ`), primitives of its
integrand and their limits, Zwegers Lemma 3.5 (transformation of `𝐆`), the full `S`-law of `𝐅`,
smoothness and `∂/∂τ̄` of `𝐆`, Zwegers Theorem 3.6 for the completion `𝐇 = 𝐅 - 𝐆` (vector-valued
transformation law and Casimir eigenfunction), its shadow under `ξ_{1/2}` and growth at the cusps, and
boundedness of `𝐆` at the cusps.

## Main declarations
* `MockTheta.ThirdOrder.thirdOrderThetaTilde`, `MockTheta.ThirdOrder.thirdOrderEichler` — Definition of `𝐆`
  (with `thirdOrderEichler_integrable`).
* `MockTheta.ThirdOrder.eichlerIntegrand_primitive_limits` — primitives of the integrand.
* `MockTheta.ThirdOrder.thirdOrderEichler_transform` — Zwegers Lemma 3.5.
* `MockTheta.ThirdOrder.thirdOrderVector_S_components` — the full `S`-law of `𝐅`.
* `MockTheta.ThirdOrder.thirdOrderEichler_smooth`, `MockTheta.ThirdOrder.thirdOrderEichler_dbar` — smoothness
  and `∂/∂τ̄` of `𝐆`.
* `MockTheta.ThirdOrder.thirdOrderCompletion`, `MockTheta.ThirdOrder.thirdOrder_completion` — Zwegers
  Theorem 3.6.
* `MockTheta.ThirdOrder.xiHalf`, `MockTheta.ThirdOrder.thirdOrder_shadow` — the shadow of `𝐇` and its growth.
* `MockTheta.ThirdOrder.thirdOrderEichler_bounded` — boundedness of `𝐆` at `i∞` and at rational cusps.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.7.1`, `3.7.2`, `3.7.3`,
`3.7.4`, `3.8.1`, `3.8.2`, `3.8.3`, `3.8.4`.
-/

namespace MockTheta.ThirdOrder

open Complex Real MeasureTheory Set Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch verticalRayIntegral casimirHalf wirtingerU wirtingerUBar)

/-! ### Row 3.7.1: The Eichler integral `𝐆` (`p2:def:Geichler`) -/

/-- The permuted, sign-twisted theta vector `𝐠̃ = (G₁, G₀, -G₂)ᵀ` (`p2:def:Geichler`). -/
noncomputable def thirdOrderThetaTilde (z : ℂ) : Fin 3 → ℂ :=
  ![thirdOrderTheta z 1, thirdOrderTheta z 0, -thirdOrderTheta z 2]

/-- **Definition 3.7.1** (`p2:def:Geichler`, Zwegers Def. 3.4). For `τ ∈ ℍ ∪ ℚ`,
`𝐆(τ) = 2i√3 ∫_{-τ̄}^{i∞} (G₁(z), G₀(z), -G₂(z))ᵀ / √(-i(z + τ)) dz` along the vertical ray
`z = -τ̄ + it`, `t ≥ 0` (principal square root). -/
noncomputable def thirdOrderEichler (τ : ℂ) : Fin 3 → ℂ :=
  fun j ↦ 2 * I * (Real.sqrt 3 : ℂ) *
    verticalRayIntegral (fun z ↦ thirdOrderThetaTilde z j / sqrtBranch (-I * (z + τ))) (-conj τ)

private lemma sqrtBranch_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [LerchSums.sqrtBranch, Complex.sqrt]
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr,
    Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

/-- `‖G̃_j(z)‖ = ‖G_k(z)‖` for a permuted index `k`. -/
private lemma norm_thetaTilde (j : Fin 3) : ∃ k : Fin 3, ∀ z : ℂ,
    ‖thirdOrderThetaTilde z j‖ = ‖thirdOrderTheta z k‖ := by
  fin_cases j
  · exact ⟨1, fun z ↦ rfl⟩
  · exact ⟨0, fun z ↦ rfl⟩
  · exact ⟨2, fun z ↦ by simp [thirdOrderThetaTilde]⟩

private lemma thetaTilde_continuousOn (j : Fin 3) :
    ContinuousOn (fun z ↦ thirdOrderThetaTilde z j) {z : ℂ | 0 < z.im} := by
  fin_cases j
  · exact thirdOrderTheta_continuousOn 1
  · exact thirdOrderTheta_continuousOn 0
  · exact (thirdOrderTheta_continuousOn 2).neg

/-- **Definition 3.7.1** (`p2:def:Geichler`), convergence: for `τ ∈ ℍ` and for `τ ∈ ℚ` the
defining integral converges absolutely. -/
theorem thirdOrderEichler_integrable {τ : ℂ} (hτ : 0 < τ.im ∨ ∃ ξ : ℚ, τ = ξ) (j : Fin 3) :
    IntegrableOn (fun t : ℝ ↦
      thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) j /
        sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ))) (Ioi 0) := by
  obtain ⟨k, hk⟩ := norm_thetaTilde j
  rcases hτ with hτ | ⟨ξ, rfl⟩
  · -- `τ ∈ ℍ`: the denominator is `√(2 Im τ + t)`
    set v := τ.im with hv
    have hden : ∀ t : ℝ, -I * (-conj τ + (t : ℂ) * I + τ) = ((2 * v + t : ℝ) : ℂ) := by
      intro t; apply Complex.ext <;> simp [hv] <;> ring
    have him : ∀ t : ℝ, (-conj τ + (t : ℂ) * I).im = v + t := by intro t; simp [hv]
    simp_rw [hden]
    have hcont : ContinuousOn (fun t : ℝ ↦ thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) j /
        sqrtBranch ((2 * v + t : ℝ) : ℂ)) (Ioi 0) := by
      refine ContinuousOn.div ((thetaTilde_continuousOn j).comp (by fun_prop) fun t ht ↦ ?_) ?_ ?_
      · simp only [mem_setOf_eq, him]; have : (0 : ℝ) < t := ht; linarith
      · refine ContinuousOn.congr (f := fun t : ℝ ↦ ((Real.sqrt (2 * v + t) : ℝ) : ℂ))
          (by fun_prop) fun t ht ↦ ?_
        have : (0 : ℝ) < t := ht
        exact sqrtBranch_ofReal_nonneg (by linarith)
      · intro t ht
        have : (0 : ℝ) < t := ht
        rw [sqrtBranch_ofReal_nonneg (by linarith)]
        exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    obtain ⟨C, hC⟩ := thirdOrderTheta_decay_from k hτ
    have hs : 0 < Real.sqrt (2 * v) := Real.sqrt_pos.2 (by linarith)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (show 0 < π / 12 by positivity)).const_mul
      (|C| / Real.sqrt (2 * v))) (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht0 : (0 : ℝ) < t := ht
    rw [norm_div, hk, sqrtBranch_ofReal_nonneg (by linarith), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 (by linarith))]
    have h1 := hC (-conj τ + (t : ℂ) * I) (by rw [him]; linarith)
    rw [him] at h1
    have h2 : Real.sqrt (2 * v) ≤ Real.sqrt (2 * v + t) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.exp (-π * (v + t) / 12) ≤ Real.exp (-(π / 12) * t) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    calc ‖thirdOrderTheta (-conj τ + (t : ℂ) * I) k‖ / Real.sqrt (2 * v + t)
        ≤ (|C| * Real.exp (-(π / 12) * t)) / Real.sqrt (2 * v) := by
          apply div_le_div₀ (by positivity) _ hs h2
          calc _ ≤ C * Real.exp (-π * (v + t) / 12) := h1
            _ ≤ |C| * Real.exp (-π * (v + t) / 12) := by gcongr; exact le_abs_self _
            _ ≤ |C| * Real.exp (-(π / 12) * t) := by gcongr
      _ = |C| / Real.sqrt (2 * v) * Real.exp (-(π / 12) * t) := by ring
  · -- `τ = ξ ∈ ℚ`: the path is `-ξ + it` and the denominator is `√t`
    have hpt : ∀ t : ℝ, -conj (ξ : ℂ) + (t : ℂ) * I = (((-ξ : ℚ) : ℂ)) + (t : ℂ) * I := by
      intro t; apply Complex.ext <;> simp
    have hden : ∀ t : ℝ, -I * (-conj (ξ : ℂ) + (t : ℂ) * I + ξ) = (t : ℂ) := by
      intro t; apply Complex.ext <;> simp
    simp_rw [hden, hpt]
    have hcont : ContinuousOn (fun t : ℝ ↦ thirdOrderThetaTilde (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) j /
        sqrtBranch (t : ℂ)) (Ioi 0) := by
      refine ContinuousOn.div ((thetaTilde_continuousOn j).comp (by fun_prop) fun t ht ↦ ?_) ?_ ?_
      · simp only [mem_setOf_eq]; simpa using ht
      · refine ContinuousOn.congr (f := fun t : ℝ ↦ ((Real.sqrt t : ℝ) : ℂ))
          (by fun_prop) fun t ht ↦ sqrtBranch_ofReal_nonneg (le_of_lt ht)
      · intro t ht
        rw [sqrtBranch_ofReal_nonneg (le_of_lt ht)]
        exact_mod_cast (Real.sqrt_pos.2 ht).ne'
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    refine IntegrableOn.union ?_ ?_
    · -- near `0`: the cusp bound of row 3.5.5
      obtain ⟨C, c, hC, hc, hb⟩ := thirdOrderTheta_transform.2.2.2 k (-ξ)
      refine IntegrableOn.of_bound (by simp) ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) (C * (4 / c ^ 2)) ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun v hv ↦ ?_))
      have hv0 : 0 < v := hv.1
      have hbv := hb v hv
      have hq : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
      rw [norm_div, hk, sqrtBranch_ofReal_nonneg hv0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hq]
      set x := v⁻¹ with hx
      have hx0 : 0 < x := inv_pos.2 hv0
      have e1 : v ^ (-(3 / 2 : ℝ)) / Real.sqrt v = x ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hv0, hx, ← Real.rpow_natCast, Real.inv_rpow hv0.le,
          ← Real.rpow_neg hv0.le]
        norm_num
      have hkey : v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) / Real.sqrt v =
          x ^ 2 * Real.exp (-c * x) := by
        rw [mul_div_right_comm, e1, div_eq_mul_inv (-c)]
      have hx2 : x ^ 2 * Real.exp (-c * x) ≤ 4 / c ^ 2 := by
        have h1 : c * x / 2 ≤ Real.exp (c * x / 2) := by linarith [Real.add_one_le_exp (c * x / 2)]
        have h2 : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
          have : Real.exp (c * x) = Real.exp (c * x / 2) ^ 2 := by
            rw [← Real.exp_nat_mul]; ring_nf
          rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
        have h3 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.exp_pos (-c * x)]
      calc ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + (v : ℂ) * I) k‖ / Real.sqrt v
          ≤ C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) / Real.sqrt v := by gcongr
        _ = C * (x ^ 2 * Real.exp (-c * x)) := by rw [← hkey]; ring
        _ ≤ C * (4 / c ^ 2) := by gcongr
    · -- near `i∞`: exponential decay
      obtain ⟨C, hC⟩ := thirdOrderTheta_decay_from k (show (0 : ℝ) < 1 / 3 by norm_num)
      have hs : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.2 (by norm_num)
      refine Integrable.mono' ((exp_neg_integrableOn_Ioi (1 / 3)
        (show 0 < π / 12 by positivity)).const_mul (|C| / Real.sqrt (1 / 3)))
        ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
      have ht3 : (1 / 3 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      rw [norm_div, hk, sqrtBranch_ofReal_nonneg ht0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.2 ht0)]
      have h1 := hC (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) (by simp; linarith)
      simp only [add_im, ratCast_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one,
        mul_zero, add_zero, zero_add] at h1
      have h2 : Real.sqrt (1 / 3) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht3.le
      calc ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) k‖ / Real.sqrt t
          ≤ (|C| * Real.exp (-(π / 12) * t)) / Real.sqrt (1 / 3) := by
            apply div_le_div₀ (by positivity) _ hs h2
            calc _ ≤ C * Real.exp (-π * t / 12) := h1
              _ ≤ |C| * Real.exp (-π * t / 12) := by gcongr; exact le_abs_self _
              _ = |C| * Real.exp (-(π / 12) * t) := by ring_nf
        _ = |C| / Real.sqrt (1 / 3) * Real.exp (-(π / 12) * t) := by ring

/-! ### Row 3.7.2: Primitives of the Eichler integrand (`p2:lem:Gprim`) -/

/-- Horizontal/general Lipschitz estimate above height `T ≥ 1`. -/
private lemma lip_above {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {C c : ℝ}
    (hc : 0 < c) (hd : ∀ w : ℂ, 1 ≤ w.im → ‖deriv F w‖ ≤ C * Real.exp (-c * w.im)) {T : ℝ}
    (hT : 1 ≤ T) {w₁ w₂ : ℂ} (h₁ : T ≤ w₁.im) (h₂ : T ≤ w₂.im) :
    ‖F w₂ - F w₁‖ ≤ C * Real.exp (-c * T) * ‖w₂ - w₁‖ := by
  have hconv : Convex ℝ {z : ℂ | T ≤ z.im} :=
    (convex_Ici T).linear_preimage Complex.imLm
  refine hconv.norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ ?_) (fun z hz ↦ ?_) h₁ h₂
  · have hz' : (0 : ℝ) < z.im := by simp only [mem_setOf_eq] at hz; linarith
    exact hF.differentiableAt (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hz')
  · simp only [mem_setOf_eq] at hz
    refine (hd z (by linarith)).trans ?_
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hd z (by linarith)); exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC

private lemma ray_data {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {C c : ℝ}
    (hc : 0 < c) (hd : ∀ w : ℂ, 1 ≤ w.im → ‖deriv F w‖ ≤ C * Real.exp (-c * w.im)) {P : ℂ}
    (hP : 0 < P.im) :
    IntegrableOn (fun t : ℝ ↦ deriv F (P + t * I)) (Ioi 0) ∧
    Tendsto (fun T : ℝ ↦ F (P + T * I)) atTop
      (𝓝 (F P + I * ∫ t in Ioi (0 : ℝ), deriv F (P + t * I))) ∧
    (1 ≤ P.im → ‖∫ t in Ioi (0 : ℝ), deriv F (P + t * I)‖ ≤ |C| / c * Real.exp (-c * P.im)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdc : ContinuousOn (deriv F) {z : ℂ | 0 < z.im} := (hF.deriv hopen).continuousOn
  have hpath : ∀ t : ℝ, 0 ≤ t → 0 < (P + t * I).im := fun t ht ↦ by simp; linarith
  have hgc : ContinuousOn (fun t : ℝ ↦ deriv F (P + t * I)) (Ici 0) :=
    hdc.comp (by fun_prop) fun t ht ↦ hpath t ht
  have hbd : ∀ t : ℝ, 1 ≤ t → ‖deriv F (P + t * I)‖ ≤ |C| * Real.exp (-c * t) := by
    intro t ht
    have him : (P + t * I).im = P.im + t := by simp
    refine (hd _ (by rw [him]; linarith)).trans ?_
    rw [him]
    calc C * Real.exp (-c * (P.im + t)) ≤ |C| * Real.exp (-c * (P.im + t)) := by
          gcongr; exact le_abs_self _
      _ ≤ |C| * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)
  have hint : IntegrableOn (fun t : ℝ ↦ deriv F (P + t * I)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · exact ((hgc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine Integrable.mono' ((exp_neg_integrableOn_Ioi 1 hc).const_mul |C|)
        ((hgc.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
      exact hbd t (le_of_lt ht)
  refine ⟨hint, ?_, fun h1 ↦ ?_⟩
  · have hftc : ∀ T : ℝ, 0 ≤ T → F (P + T * I) =
        F P + (∫ t in (0 : ℝ)..T, deriv F (P + t * I)) * I := by
      intro T hT
      have hder : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ ↦ F (P + t * I))
          (deriv F (P + t * I) * I) t := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have hFd : HasDerivAt F (deriv F (P + t * I)) (P + t * I) :=
          (hF.differentiableAt (hopen.mem_nhds (hpath t ht.1))).hasDerivAt
        have hlin : HasDerivAt (fun u : ℂ ↦ P + u * I) I (t : ℂ) := by
          simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add P
        exact (hFd.comp (t : ℂ) hlin).comp_ofReal
      have hii : IntervalIntegrable (fun t : ℝ ↦ deriv F (P + t * I) * I) volume 0 T :=
        ((hgc.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).mul
          continuousOn_const).intervalIntegrable
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hii
      rw [intervalIntegral.integral_mul_const] at this
      rw [this]; simp
    have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
    refine Tendsto.congr' (f₁ := fun T : ℝ ↦ F P + (∫ t in (0 : ℝ)..T, deriv F (P + t * I)) * I) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact (hftc T hT).symm
    · rw [mul_comm I]
      exact tendsto_const_nhds.add (hlim.mul_const I)
  · have hb2 : ∀ t : ℝ, 0 < t → ‖deriv F (P + t * I)‖ ≤
        |C| * Real.exp (-c * P.im) * Real.exp (-c * t) := by
      intro t ht
      have him : (P + t * I).im = P.im + t := by simp
      refine (hd _ (by rw [him]; linarith)).trans ?_
      rw [him, mul_assoc, ← Real.exp_add, show -c * P.im + -c * t = -c * (P.im + t) by ring]
      gcongr; exact le_abs_self _
    have hbi : IntegrableOn (fun t : ℝ ↦ |C| * Real.exp (-c * P.im) * Real.exp (-c * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hc).const_mul _
    refine (norm_integral_le_of_norm_le hbi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht ↦ hb2 t ht))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp

/-- A function on `ℍ` whose derivative decays exponentially at `i∞` has a limit there, and its
vertical ray integrals of `F'` are `L - F(P)`. -/
private lemma limit_at_infty {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {C c : ℝ}
    (hc : 0 < c) (hd : ∀ w : ℂ, 1 ≤ w.im → ‖deriv F w‖ ≤ C * Real.exp (-c * w.im)) :
    ∃ L : ℂ, Tendsto F (comap Complex.im atTop) (𝓝 L) ∧
      ∀ P : ℂ, 0 < P.im → IntegrableOn (fun t : ℝ ↦ deriv F (P + t * I)) (Ioi 0) ∧
        I * ∫ t in Ioi (0 : ℝ), deriv F (P + t * I) = L - F P := by
  set L : ℂ := F I + I * ∫ t in Ioi (0 : ℝ), deriv F (I + t * I) with hL
  have hLP : ∀ P : ℂ, 0 < P.im → F P + I * ∫ t in Ioi (0 : ℝ), deriv F (P + t * I) = L := by
    intro P hP
    have h1 := (ray_data hF hc hd hP).2.1
    have h2 := (ray_data hF hc hd (P := I) (by simp)).2.1
    have hdiff : Tendsto (fun T : ℝ ↦ F (P + T * I) - F (I + T * I)) atTop (𝓝 0) := by
      have hb : Tendsto (fun T : ℝ ↦ |C| * Real.exp (-c * T) * ‖P - I‖) atTop (𝓝 0) := by
        have := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (show -c < 0 by linarith))).const_mul |C|).mul_const ‖P - I‖
        simpa using this
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 1] with T hT
      have := lip_above hF hc hd hT (w₁ := I + T * I) (w₂ := P + T * I) (by simp)
        (by simp; linarith)
      calc ‖F (P + T * I) - F (I + T * I)‖ ≤ C * Real.exp (-c * T) * ‖P + T * I - (I + T * I)‖ :=
            this
        _ ≤ |C| * Real.exp (-c * T) * ‖P - I‖ := by
            rw [show P + T * I - (I + T * I) = P - I by ring]
            gcongr; exact le_abs_self _
    have := tendsto_nhds_unique (h1.sub h2) hdiff
    rw [hL]; linear_combination this
  refine ⟨L, ?_, fun P hP ↦ ⟨(ray_data hF hc hd hP).1, by rw [← hLP P hP]; ring⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun w : ℂ ↦ |C| / c * Real.exp (-c * w.im)) (comap Complex.im atTop) (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -c < 0 by linarith))).comp (tendsto_comap (f := Complex.im) (x := (atTop : Filter ℝ)))).const_mul
        (|C| / c)
    simpa [Function.comp_def] using this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  have hev : ∀ᶠ w : ℂ in comap Complex.im atTop, 1 ≤ w.im :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hev] with w hw
  have hw0 : 0 < w.im := by linarith
  rw [← hLP w hw0, show F w - (F w + I * ∫ t in Ioi (0 : ℝ), deriv F (w + t * I)) =
    -(I * ∫ t in Ioi (0 : ℝ), deriv F (w + t * I)) by ring, norm_neg, norm_mul, Complex.norm_I,
    one_mul]
  exact (ray_data hF hc hd hw0).2.2 hw

/-- `x² e^{-cx} ≤ 4/c²` for `x ≥ 0`. -/
private lemma sq_mul_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-c * x) ≤ 4 / c ^ 2 := by
  have h1 : c * x / 2 ≤ Real.exp (c * x / 2) := by linarith [Real.add_one_le_exp (c * x / 2)]
  have h2 : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
    have : Real.exp (c * x) = Real.exp (c * x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (-c * x) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-c * x)]

private lemma norm_sqrtBranch (z : ℂ) : ‖sqrtBranch z‖ = Real.sqrt ‖z‖ := by
  have h := congrArg norm (LerchSums.sqrtBranch_sq z)
  rw [norm_pow] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_lower {τ z : ℂ} (hz : 0 ≤ z.im) :
    Real.sqrt τ.im ≤ ‖sqrtBranch (-I * (z + τ))‖ := by
  rw [norm_sqrtBranch]
  apply Real.sqrt_le_sqrt
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc τ.im ≤ (z + τ).im := by simp; linarith
    _ ≤ |(z + τ).im| := le_abs_self _
    _ ≤ ‖z + τ‖ := abs_im_le_norm _

/-- `‖G_j(-1/w)‖ = ‖w‖^{3/2} ‖G_k(w)‖` (row 3.5.5, `S`-law). -/
private lemma norm_theta_S (j : Fin 3) : ∃ k : Fin 3, ∀ w : ℂ, 0 < w.im →
    ‖thirdOrderTheta (-1 / w) j‖ = ‖w‖ * Real.sqrt ‖w‖ * ‖thirdOrderTheta w k‖ := by
  have hfac : ∀ w : ℂ, ‖-((-I * w) * sqrtBranch (-I * w))‖ = ‖w‖ * Real.sqrt ‖w‖ := by
    intro w
    rw [norm_neg, norm_mul, norm_sqrtBranch, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hS := fun w (hw : 0 < w.im) ↦ thirdOrderTheta_transform.2.1 w hw
  fin_cases j
  · refine ⟨1, fun w hw ↦ ?_⟩
    rw [hS w hw, Pi.smul_apply, smul_eq_mul, norm_mul, hfac]
    simp [thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨0, fun w hw ↦ ?_⟩
    rw [hS w hw, Pi.smul_apply, smul_eq_mul, norm_mul, hfac]
    simp [thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨2, fun w hw ↦ ?_⟩
    rw [hS w hw, Pi.smul_apply, smul_eq_mul, norm_mul, hfac]
    simp [thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three]

/-- **Lemma 3.7.2** (`p2:lem:Gprim`). Fix `τ ∈ ℍ` and a component `j`, and let `Ψ` be a primitive
on `ℍ` of `k_τ(z) = G_j(z) / √(-i(z + τ))`. Then
(a) `Ψ(i∞) = lim Ψ(z)` as `Im z → ∞` with `|Re z| ≤ B` exists, independently of `B > 0`;
(b) `Ψ(0) = lim Ψ(z)` as `z → 0` with `|Re(-1/z)| ≤ B` exists, independently of `B > 0`, and
`Ψ(0) = lim_{ε↓0} Ψ(iε)`.
Consequently `∫_P^{i∞} k_τ dz = Ψ(i∞) - Ψ(P)` along the vertical ray for every `P ∈ ℍ`, and
`∫_0^{i∞} k_τ dz = Ψ(i∞) - Ψ(0)` along the imaginary axis. -/
theorem eichlerIntegrand_primitive_limits {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) (Ψ : ℂ → ℂ)
    (hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im})
    (hΨ' : ∀ z : ℂ, 0 < z.im → deriv Ψ z = thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) :
    ∃ Linf L0 : ℂ,
      (∀ B : ℝ, 0 < B →
        Tendsto Ψ (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}) (𝓝 Linf)) ∧
      (∀ B : ℝ, 0 < B →
        Tendsto Ψ (𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B}] 0) (𝓝 L0)) ∧
      Tendsto (fun ε : ℝ ↦ Ψ (ε * I)) (𝓝[>] 0) (𝓝 L0) ∧
      (∀ P : ℂ, 0 < P.im →
        verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) P =
          Linf - Ψ P) ∧
      verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) 0 =
        Linf - L0 := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsv : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
  -- `‖Ψ'‖` on `ℍ`
  have hnormΨ : ∀ z : ℂ, 0 < z.im → ‖deriv Ψ z‖ ≤ ‖thirdOrderTheta z j‖ / Real.sqrt τ.im := by
    intro z hz
    rw [hΨ' z hz, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hsv (sqrt_lower hz.le)
  -- (a): decay of `Ψ'` at `i∞`
  obtain ⟨Cj, hCj⟩ := thirdOrderTheta_decay_from j one_pos
  have hdΨ : ∀ w : ℂ, 1 ≤ w.im → ‖deriv Ψ w‖ ≤
      (|Cj| / Real.sqrt τ.im) * Real.exp (-(π / 12) * w.im) := by
    intro w hw
    refine (hnormΨ w (by linarith)).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hsv.le
    calc ‖thirdOrderTheta w j‖ ≤ Cj * Real.exp (-π * w.im / 12) := hCj w hw
      _ ≤ |Cj| * Real.exp (-(π / 12) * w.im) := by
          rw [show -π * w.im / 12 = -(π / 12) * w.im by ring]; gcongr; exact le_abs_self _
  obtain ⟨Linf, hLinf, hray⟩ := limit_at_infty hΨ (by positivity : 0 < π / 12) hdΨ
  -- (b): `Φ(w) = Ψ(-1/w)`
  set Φ : ℂ → ℂ := fun w ↦ Ψ (-1 / w) with hΦ
  have hinvH : ∀ w : ℂ, 0 < w.im → 0 < (-1 / w).im := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hw (normSq_pos.2 hw0)
  have hΦd : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} := by
    refine hΨ.comp (fun w hw ↦ ?_) (fun w hw ↦ hinvH w hw)
    have hw0 : w ≠ 0 := fun h ↦ by simp only [mem_setOf_eq] at hw; rw [h] at hw; simp at hw
    exact (((differentiableAt_const _).div differentiableAt_id hw0)).differentiableWithinAt
  have hΦderiv : ∀ w : ℂ, 0 < w.im → deriv Φ w = deriv Ψ (-1 / w) * (w ^ 2)⁻¹ := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    have h1 : HasDerivAt (fun w : ℂ ↦ -1 / w) ((w ^ 2)⁻¹) w := by
      have := (hasDerivAt_inv hw0).neg
      simp only [neg_neg] at this
      convert this using 1
      funext x; simp [div_eq_mul_inv]
    have h2 : HasDerivAt Ψ (deriv Ψ (-1 / w)) (-1 / w) :=
      (hΨ.differentiableAt (hopen.mem_nhds (hinvH w hw))).hasDerivAt
    exact (h2.comp w h1).deriv
  obtain ⟨k, hk⟩ := norm_theta_S j
  obtain ⟨Ck, hCk⟩ := thirdOrderTheta_decay_from k one_pos
  have hdΦ : ∀ w : ℂ, 1 ≤ w.im → ‖deriv Φ w‖ ≤
      (|Ck| / Real.sqrt τ.im) * Real.exp (-(π / 12) * w.im) := by
    intro w hw
    have hw0 : 0 < w.im := by linarith
    have hwn : 1 ≤ ‖w‖ := hw.trans ((le_abs_self _).trans (abs_im_le_norm w))
    have hwn0 : 0 < ‖w‖ := by linarith
    rw [hΦderiv w hw0, norm_mul, norm_inv, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hnormΨ _ (hinvH w hw0)) (by positivity)).trans ?_
    rw [hk w hw0]
    have hsq : 1 ≤ Real.sqrt ‖w‖ := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hwn
    have hG : ‖thirdOrderTheta w k‖ ≤ |Ck| * Real.exp (-(π / 12) * w.im) := by
      calc ‖thirdOrderTheta w k‖ ≤ Ck * Real.exp (-π * w.im / 12) := hCk w hw
        _ ≤ |Ck| * Real.exp (-(π / 12) * w.im) := by
            rw [show -π * w.im / 12 = -(π / 12) * w.im by ring]; gcongr; exact le_abs_self _
    have hred : ‖w‖ * Real.sqrt ‖w‖ * ‖thirdOrderTheta w k‖ / Real.sqrt τ.im * (‖w‖ ^ 2)⁻¹ =
        ‖thirdOrderTheta w k‖ / Real.sqrt τ.im / (Real.sqrt ‖w‖) := by
      have h2 : Real.sqrt ‖w‖ ^ 2 = ‖w‖ := Real.sq_sqrt hwn0.le
      have h3 : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.2 hwn0
      generalize Real.sqrt ‖w‖ = r at h2 h3 ⊢
      rw [← h2]
      field_simp
    rw [hred, div_mul_eq_mul_div]
    calc ‖thirdOrderTheta w k‖ / Real.sqrt τ.im / Real.sqrt ‖w‖
        ≤ ‖thirdOrderTheta w k‖ / Real.sqrt τ.im := div_le_self (by positivity) hsq
      _ ≤ |Ck| * Real.exp (-(π / 12) * w.im) / Real.sqrt τ.im :=
          div_le_div_of_nonneg_right hG hsv.le
  obtain ⟨L0, hL0, -⟩ := limit_at_infty hΦd (by positivity : 0 < π / 12) hdΦ
  have hΨΦ : ∀ z : ℂ, z ≠ 0 → Φ (-1 / z) = Ψ z := fun z hz ↦ by
    simp only [hΦ]; congr 1; field_simp
  have hεI : ∀ ε : ℝ, 0 < ε → -1 / ((ε : ℂ) * I) = ((ε⁻¹ : ℝ) : ℂ) * I := by
    intro ε hε
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
  have hlimε : Tendsto (fun ε : ℝ ↦ Ψ (ε * I)) (𝓝[>] 0) (𝓝 L0) := by
    have hmap : Tendsto (fun ε : ℝ ↦ -1 / ((ε : ℂ) * I)) (𝓝[>] 0) (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      refine tendsto_inv_nhdsGT_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Function.comp_apply, hεI ε hε]
      simp
    refine (hL0.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (ε : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast (ne_of_gt hε)) I_ne_zero
    exact hΨΦ _ hε0
  refine ⟨Linf, L0, fun B _ ↦ hLinf.mono_left inf_le_left, fun B hB ↦ ?_, hlimε,
    fun P hP ↦ ?_, ?_⟩
  · -- (b)
    have hmap : Tendsto (fun z : ℂ ↦ -1 / z) (𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B}] 0)
        (comap Complex.im atTop) := by
      rw [tendsto_comap_iff, tendsto_atTop]
      intro M
      set R := max M 0 + B + 1 with hR
      have hR0 : 0 < R := by positivity
      have hball : Metric.ball (0 : ℂ) R⁻¹ ∈
          𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B}] 0 :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (inv_pos.2 hR0))
      filter_upwards [self_mem_nhdsWithin, hball] with z hz hzb
      obtain ⟨hzim, hre⟩ := hz
      have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hzim; simp at hzim
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hzR : ‖z‖ < R⁻¹ := by simpa using hzb
      have hwn : R < ‖-1 / z‖ := by
        rw [norm_div, norm_neg, norm_one, lt_div_iff₀ hzn]
        calc R * ‖z‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hzR hR0
          _ = 1 := mul_inv_cancel₀ hR0.ne'
      have hwim := hinvH z hzim
      have hsplit := Complex.norm_le_abs_re_add_abs_im (-1 / z)
      rw [abs_of_pos hwim] at hsplit
      show M ≤ (-1 / z).im
      have := le_max_left M 0
      linarith
    refine (hL0.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
    exact hΨΦ z hz0
  · -- (d)
    rw [verticalRayIntegral, ← (hray P hP).2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have : 0 < (P + (t : ℂ) * I).im := by simp; have : (0 : ℝ) < t := ht; linarith
    exact (hΨ' _ this).symm
  · -- (e): the ray from `0`, by dominated convergence as `ε ↓ 0`
    have hdc : ContinuousOn (deriv Ψ) {z : ℂ | 0 < z.im} := (hΨ.deriv hopen).continuousOn
    obtain ⟨C, c, hC, hc, hcusp⟩ := thirdOrderTheta_transform.2.2.2 j 0
    obtain ⟨C', hC'⟩ := thirdOrderTheta_decay_from j (show (0 : ℝ) < 1 / 3 by norm_num)
    set K := C * (4 / c ^ 2) / Real.sqrt τ.im with hK
    set K' := |C'| / Real.sqrt τ.im with hK'
    have hK0 : 0 ≤ K := by positivity
    have hK'0 : 0 ≤ K' := by positivity
    set g : ℝ → ℝ := fun t ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) t +
      K' * Real.exp (-(π / 12) * t) with hg
    have hgint : IntegrableOn g (Ioi 0) := by
      refine Integrable.add ?_ ((exp_neg_integrableOn_Ioi 0
        (show 0 < π / 12 by positivity)).const_mul K')
      refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
      exact (integrableOn_const (by simp)).restrict
    have hbound : ∀ s t : ℝ, 0 < t → t ≤ s → ‖deriv Ψ ((s : ℂ) * I)‖ ≤ g t := by
      intro s t ht hts
      have hs : 0 < s := by linarith
      have hsim : 0 < ((s : ℂ) * I).im := by simpa using hs
      refine (hnormΨ _ hsim).trans ?_
      rcases le_or_gt s (1 / 3) with h3 | h3
      · have ht3 : t ∈ Ioc (0 : ℝ) (1 / 3) := ⟨ht, by linarith⟩
        have hgt : K ≤ g t := by
          simp only [hg, indicator_of_mem ht3]
          have := Real.exp_pos (-(π / 12) * t); nlinarith
        refine le_trans ?_ hgt
        have hb := hcusp s ⟨hs, h3⟩
        simp only [Rat.cast_zero, zero_add] at hb
        set x := s⁻¹ with hx
        have hx1 : 1 ≤ x := by rw [hx]; exact one_le_inv₀ hs |>.2 (by linarith)
        have hpow : s ^ (-(3 / 2 : ℝ)) ≤ x ^ 2 := by
          rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, ← hx]
          calc x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            _ = x ^ 2 := by norm_cast
        have hexp : Real.exp (-c / s) = Real.exp (-c * x) := by rw [hx, div_eq_mul_inv]
        have hx2 : x ^ 2 * Real.exp (-c * x) ≤ 4 / c ^ 2 := sq_mul_exp_le hc (by linarith)
        rw [hK]
        apply div_le_div_of_nonneg_right _ hsv.le
        calc ‖thirdOrderTheta ((s : ℂ) * I) j‖ ≤ C * s ^ (-(3 / 2 : ℝ)) * Real.exp (-c / s) := hb
          _ ≤ C * (x ^ 2 * Real.exp (-c * x)) := by
              rw [hexp, mul_assoc]; gcongr
          _ ≤ C * (4 / c ^ 2) := by gcongr
      · have hgt : K' * Real.exp (-(π / 12) * t) ≤ g t := by
          simp only [hg]
          have : 0 ≤ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) t :=
            indicator_nonneg (fun _ _ ↦ hK0) t
          linarith
        refine le_trans ?_ hgt
        have hb := hC' ((s : ℂ) * I) (by simp; linarith)
        simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at hb
        rw [hK', div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hsv.le
        calc ‖thirdOrderTheta ((s : ℂ) * I) j‖ ≤ C' * Real.exp (-π * s / 12) := hb
          _ ≤ |C'| * Real.exp (-π * s / 12) := by gcongr; exact le_abs_self _
          _ ≤ |C'| * Real.exp (-(π / 12) * t) := by
              gcongr; nlinarith [Real.pi_pos]
    have hpt : ∀ ε t : ℝ, ((ε : ℂ) * I + (t : ℂ) * I) = ((ε + t : ℝ) : ℂ) * I := by
      intro ε t; push_cast; ring
    have hlimL : Tendsto (fun ε : ℝ ↦ I * ∫ t in Ioi (0 : ℝ), deriv Ψ ((ε : ℂ) * I + (t : ℂ) * I))
        (𝓝[>] 0) (𝓝 (I * ∫ t in Ioi (0 : ℝ), deriv Ψ ((t : ℂ) * I))) := by
      refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hgint ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : (0 : ℝ) < ε := hε
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine hdc.comp (by fun_prop) fun t ht ↦ ?_
        show 0 < ((ε : ℂ) * I + (t : ℂ) * I).im
        have : (0 : ℝ) < t := ht
        simp; linarith
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : (0 : ℝ) < ε := hε
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := ht
        rw [hpt]
        exact hbound (ε + t) t ht0 (by linarith)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := ht
        have hat : ContinuousAt (deriv Ψ) ((t : ℂ) * I) :=
          hdc.continuousAt (hopen.mem_nhds (by simpa using ht0))
        have hpath : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * I + (t : ℂ) * I) 0 := by fun_prop
        have hcomp : ContinuousAt (fun ε : ℝ ↦ deriv Ψ ((ε : ℂ) * I + (t : ℂ) * I)) 0 := by
          refine ContinuousAt.comp (g := deriv Ψ) ?_ hpath
          simpa using hat
        simpa using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun ε : ℝ ↦ I * ∫ t in Ioi (0 : ℝ), deriv Ψ ((ε : ℂ) * I + (t : ℂ) * I))
        (𝓝[>] 0) (𝓝 (Linf - L0)) := by
      refine (tendsto_const_nhds.sub hlimε).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : (0 : ℝ) < ε := hε
      exact ((hray ((ε : ℂ) * I) (by simpa using hε0)).2).symm
    rw [verticalRayIntegral, ← tendsto_nhds_unique hlimL hlimR]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [zero_add]
    exact (hΨ' _ (by simpa using ht0)).symm

/-! ### Proof of row 3.7.3 -/

section GmodProof

private lemma thetaTilde_sub_one {u : ℂ} (hu : 0 < u.im) :
    thirdOrderThetaTilde (u - 1) 0 = (zeta 24)⁻¹ * thirdOrderThetaTilde u 0 ∧
    thirdOrderThetaTilde (u - 1) 1 = zeta 3 * thirdOrderThetaTilde u 2 ∧
    thirdOrderThetaTilde (u - 1) 2 = zeta 3 * thirdOrderThetaTilde u 1 := by
  have h := thirdOrderTheta_transform.1 (u - 1) (by simpa using hu)
  rw [sub_add_cancel] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [thirdOrderThetaT, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have h24 : zeta 24 ≠ 0 := Complex.exp_ne_zero _
  have h36 : zeta 3 * zeta 6 = -1 := by
    unfold zeta
    rw [← Complex.exp_add, show 2 * π * I / ((3 : ℕ) : ℂ) + 2 * π * I / ((6 : ℕ) : ℂ) = π * I by
      push_cast; ring, Complex.exp_pi_mul_I]
  simp only [thirdOrderThetaTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; field_simp
  · rw [h2]; linear_combination (thirdOrderTheta (u - 1) 0) * h36
  · rw [h0]; linear_combination (-thirdOrderTheta (u - 1) 2) * h36

private lemma eichler_T {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrderEichler (τ + 1) = thirdOrderT *ᵥ thirdOrderEichler τ := by
  have hint : ∀ t : ℝ, 0 < t → 0 < (-conj τ + (t : ℂ) * I).im := fun t ht ↦ by simp; linarith
  have key : ∀ (j k : Fin 3) (c : ℂ), (∀ t : ℝ, 0 < t →
      thirdOrderThetaTilde (-conj τ + (t : ℂ) * I - 1) j =
        c * thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) k) →
      thirdOrderEichler (τ + 1) j = c * thirdOrderEichler τ k := by
    intro j k c hc
    simp only [thirdOrderEichler, verticalRayIntegral]
    rw [show -conj (τ + 1) = -conj τ - 1 by simp; ring]
    have : ∫ t in Ioi (0 : ℝ), thirdOrderThetaTilde (-conj τ - 1 + (t : ℂ) * I) j /
          sqrtBranch (-I * (-conj τ - 1 + (t : ℂ) * I + (τ + 1))) =
        ∫ t in Ioi (0 : ℝ), c * (thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) k /
          sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [show -conj τ - 1 + (t : ℂ) * I = -conj τ + (t : ℂ) * I - 1 by ring, hc t ht,
        show -conj τ + (t : ℂ) * I - 1 + (τ + 1) = -conj τ + (t : ℂ) * I + τ by ring]
      ring
    rw [this, integral_const_mul]
    ring
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, thirdOrderT, Fin.sum_univ_three]
  · exact key 0 0 _ fun t ht ↦ (thetaTilde_sub_one (hint t ht)).1
  · exact key 1 2 _ fun t ht ↦ (thetaTilde_sub_one (hint t ht)).2.1
  · exact key 2 1 _ fun t ht ↦ (thetaTilde_sub_one (hint t ht)).2.2

/-- `sqrtBranch` is holomorphic on the right half-plane. -/
private lemma differentiableAt_sqrtBranch {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ sqrtBranch w := by
  have hslit : w ∈ Complex.slitPlane := Or.inl hw
  have hd : DifferentiableAt ℂ (fun v ↦ cexp (Complex.log v / 2)) w :=
    ((Complex.differentiableAt_log hslit).div_const 2).cexp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show w ∈ {b : ℂ | (0 : ℝ) < b.re} from hw)] with v hv
  exact LerchSums.sqrtBranch_eq_exp (fun h ↦ by rw [h] at hv; simp at hv)

/-- Every holomorphic function on `ℍ` has a primitive there (via the Cayley map and Morera on the
unit disc). -/
private lemma exists_primitive_uhp {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im}) :
    ∃ Ψ : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt Ψ (k z) z := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℂ → ℂ, D = fun w ↦ I * (1 + w) / (1 - w) := ⟨_, rfl⟩
  have hw1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw h ↦ by
    have : w = 1 := by linear_combination -h
    rw [this, Metric.mem_ball, dist_zero_right, norm_one] at hw; exact lt_irrefl _ hw
  have hD_im : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (D w).im := by
    intro w hw
    have hn : w.re ^ 2 + w.im ^ 2 < 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq] at hw
      have := Real.sqrt_lt' one_pos |>.1 hw
      linarith
    have hre : w.re < 1 := by nlinarith [sq_nonneg w.im]
    have hd' : 0 < (1 - w.re) * (1 - w.re) + (0 - w.im) * (0 - w.im) := by
      have : 0 < 1 - w.re := by linarith
      nlinarith [sq_nonneg w.im]
    rw [hDdef]
    simp only [Complex.div_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    rw [← sub_div]
    apply div_pos _ hd'
    nlinarith
  have hDd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt D (2 * I / (1 - w) ^ 2) w := by
    intro w hw
    have h1 := hw1 w hw
    have := (((hasDerivAt_id w).const_add 1).const_mul I).div
      ((hasDerivAt_id w).const_sub 1) h1
    rw [hDdef]
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hkD : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (fun w ↦ k (D w)) w := fun w hw ↦
    ((hk (D w) (hD_im w hw)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show D w ∈ {z : ℂ | (0 : ℝ) < z.im} from hD_im w hw))).comp w (hDd w hw).differentiableAt
  have hh : DifferentiableOn ℂ (fun w ↦ k (D w) * (2 * I / (1 - w) ^ 2)) (Metric.ball 0 1) := by
    intro w hw
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ 2) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2
    have hg : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * I / (1 - w) ^ 2) w :=
      (differentiableAt_const (2 * I)).div hpow (pow_ne_zero 2 (hw1 w hw))
    exact ((hkD w hw).mul hg).differentiableWithinAt
  obtain ⟨H, hH⟩ := hh.isExactOn_ball
  refine ⟨fun z ↦ H ((z - I) / (z + I)), fun z hz ↦ ?_⟩
  have hzI : z + I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hC : (z - I) / (z + I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.2 hzI),
      Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_lt_sqrt (by positivity)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im]
    nlinarith
  have hCd : HasDerivAt (fun z ↦ (z - I) / (z + I)) (2 * I / (z + I) ^ 2) z := by
    have := ((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I) hzI
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hcomp := (hH _ hC).comp z hCd
  refine hcomp.congr_deriv ?_
  have h1C : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
  have hDC : D ((z - I) / (z + I)) = z := by
    rw [hDdef]
    simp only
    rw [h1C, show 1 + (z - I) / (z + I) = 2 * z / (z + I) by field_simp; ring]
    field_simp
  simp only
  rw [hDC, h1C]
  field_simp

/-- Holomorphy of `k_σ(z) = G_j(z) / √(-i(z + σ))` on `ℍ`. -/
private lemma k_differentiableOn {σ : ℂ} (hσ : 0 < σ.im) (j : Fin 3) :
    DifferentiableOn ℂ (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + σ)))
      {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hre : 0 < (-I * (z + σ)).re := by simp; linarith
  have hne : sqrtBranch (-I * (z + σ)) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero (fun h ↦ by rw [h] at hre; simp at hre)
  refine (thirdOrderTheta_differentiableOn j z hz).div ?_ hne
  exact ((differentiableAt_sqrtBranch hre).comp z (by fun_prop)).differentiableWithinAt

private lemma primitive_k {σ : ℂ} (hσ : 0 < σ.im) (j : Fin 3) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → deriv Ψ z = thirdOrderTheta z j / sqrtBranch (-I * (z + σ)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_primitive_uhp (k_differentiableOn hσ j)
  exact ⟨Ψ, fun z hz ↦ (hΨ z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ (hΨ z hz).deriv⟩

/-- `w ↦ -1/w` sends the cusp-`0` filter of row 3.7.2(b) to the cusp-`i∞` filter of 3.7.2(a). -/
private lemma tendsto_neg_inv_cusp (B : ℝ) :
    Tendsto (fun w : ℂ ↦ -1 / w) (𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B}] 0)
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B}) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have hsub : {z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B} ⊆ {(0 : ℂ)}ᶜ := fun z hz h0 ↦ by
      rw [Set.mem_singleton_iff] at h0; rw [h0] at hz; simp at hz
    have hn : Tendsto (fun w : ℂ ↦ ‖-1 / w‖) (𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ B}] 0)
        atTop := by
      have h0 := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).mono_left
        (nhdsWithin_mono _ hsub)
      refine h0.congr fun w ↦ ?_
      rw [neg_div, norm_neg, one_div]
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-B) hn)
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    have him : 0 < (-1 / w).im := by
      rw [show (-1 / w).im = w.im / Complex.normSq w by simp [Complex.div_im]; ring]
      exact div_pos hw.1 (Complex.normSq_pos.2 hw0)
    have := Complex.norm_le_abs_re_add_abs_im (-1 / w)
    rw [abs_of_pos him] at this
    simp only [Function.comp]
    linarith [hw.2]
  · filter_upwards [self_mem_nhdsWithin] with w hw using hw.2

private lemma eichler_S_core {τ : ℂ} (hτ : 0 < τ.im) (j m : Fin 3) (s : ℂ) (hs : s ^ 2 = 1)
    (hθ : ∀ w : ℂ, 0 < w.im → thirdOrderTheta (-1 / w) m =
      -((-I * w) * sqrtBranch (-I * w)) * (s * thirdOrderTheta w j)) :
    s * verticalRayIntegral (fun z ↦ thirdOrderTheta z m / sqrtBranch (-I * (z + -1 / τ)))
        (-conj (-1 / τ)) =
      sqrtBranch (-I * τ) *
        (verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) (-conj τ) -
          verticalRayIntegral (fun z ↦ thirdOrderTheta z j / sqrtBranch (-I * (z + τ))) 0) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hinv : ∀ w : ℂ, 0 < w.im → 0 < (-1 / w).im := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    rw [show (-1 / w).im = w.im / Complex.normSq w by simp [Complex.div_im]; ring]
    exact div_pos hw (Complex.normSq_pos.2 hw0)
  have hσ' := hinv τ hτ
  obtain ⟨Ψ, hΨd, hΨ'⟩ := primitive_k hτ j
  obtain ⟨Ψ₂, hΨ₂d, hΨ₂'⟩ := primitive_k hσ' m
  obtain ⟨Li, L0, -, hL0, -, hP, h0⟩ := eichlerIntegrand_primitive_limits hτ j Ψ hΨd hΨ'
  obtain ⟨Li₂, -, hLi₂, -, -, hP₂, -⟩ := eichlerIntegrand_primitive_limits hσ' m Ψ₂ hΨ₂d hΨ₂'
  have hc0 : sqrtBranch (-I * τ) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
      (fun h ↦ by rw [h] at hτ; simp at hτ))
  have hΦd : ∀ w : ℂ, 0 < w.im → HasDerivAt (fun w ↦ s * Ψ₂ (-1 / w))
      (sqrtBranch (-I * τ) * (thirdOrderTheta w j / sqrtBranch (-I * (w + τ)))) w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    have hinvd : HasDerivAt (fun w : ℂ ↦ -1 / w) (1 / w ^ 2) w := by
      exact ((hasDerivAt_const w (-1 : ℂ)).div (hasDerivAt_id w) hw0).congr_deriv
        (by simp only [id]; field_simp; ring)
    have hΨ₂at : HasDerivAt Ψ₂
        (thirdOrderTheta (-1 / w) m / sqrtBranch (-I * (-1 / w + -1 / τ))) (-1 / w) := by
      have hd := (hΨ₂d _ (hinv w hw)).differentiableAt (hopen.mem_nhds (hinv w hw))
      rw [← hΨ₂' _ (hinv w hw)]
      exact hd.hasDerivAt
    refine ((hΨ₂at.comp w hinvd).const_mul s).congr_deriv ?_
    obtain ⟨-, hsq⟩ := sqrt_neg_inv_identity hw hτ
    have hA : sqrtBranch (-I * w) ≠ 0 :=
      LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0)
    have hwτ : w + τ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hB : sqrtBranch (-I * (w + τ)) ≠ 0 :=
      LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hwτ)
    have hsqw := LerchSums.sqrtBranch_sq (-I * w)
    rw [hθ w hw, show -1 / w + -1 / τ = -1 / w - 1 / τ by ring, hsq]
    have e : s * (-((-I * w) * sqrtBranch (-I * w)) * (s * thirdOrderTheta w j) /
        (sqrtBranch (-I * (w + τ)) / (sqrtBranch (-I * w) * sqrtBranch (-I * τ))) * (1 / w ^ 2)) =
        s ^ 2 * (-(-I * w)) * sqrtBranch (-I * w) ^ 2 * sqrtBranch (-I * τ) *
          thirdOrderTheta w j / (sqrtBranch (-I * (w + τ)) * w ^ 2) := by
      field_simp
    rw [e, hs, hsqw]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
  obtain ⟨c, hc⟩ := hopen.exists_eq_add_of_deriv_eq hconv.isPreconnected
    (fun w hw ↦ (hΦd w hw).differentiableAt.differentiableWithinAt)
    (hΨd.const_mul (sqrtBranch (-I * τ)))
    (fun w hw ↦ by
      rw [(hΦd w hw).deriv, deriv_const_mul _ ((hΨd w hw).differentiableAt (hopen.mem_nhds hw)),
        hΨ' w hw])
  set F := 𝓝[{z : ℂ | 0 < z.im ∧ |(-1 / z).re| ≤ 1}] (0 : ℂ) with hF
  haveI : F.NeBot := by
    have ht : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * I) (𝓝[>] 0) F := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * I)) :=
          (Complex.continuous_ofReal.tendsto 0).mul_const I
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : (0 : ℝ) < ε := hε
        refine ⟨by simpa using hε', ?_⟩
        have hre : (-1 / ((ε : ℂ) * I)).re = 0 := by
          rw [div_mul_eq_div_div, div_I]; simp
        rw [hre]; simp
    exact ht.neBot
  have hl1 : Tendsto (fun w ↦ s * Ψ₂ (-1 / w)) F (𝓝 (s * Li₂)) :=
    ((hLi₂ 1 one_pos).comp (tendsto_neg_inv_cusp 1)).const_mul s
  have hl2 : Tendsto (fun w ↦ sqrtBranch (-I * τ) * Ψ w + c) F
      (𝓝 (sqrtBranch (-I * τ) * L0 + c)) :=
    ((hL0 1 one_pos).const_mul _).add_const c
  have heq : s * Li₂ = sqrtBranch (-I * τ) * L0 + c := by
    refine tendsto_nhds_unique (hl1.congr' ?_) hl2
    filter_upwards [self_mem_nhdsWithin] with w hw using hc hw.1
  have hτc : 0 < (-conj τ).im := by simpa using hτ
  have hat := hc (show -conj τ ∈ {z : ℂ | 0 < z.im} from hτc)
  have hQ : -1 / (-conj τ) = -conj (-1 / τ) := by
    rw [map_div₀, map_neg, map_one]; ring
  simp only at hat
  rw [hQ] at hat
  rw [hP₂ _ (by rw [← hQ]; exact hinv _ hτc), hP _ hτc, h0]
  linear_combination heq - hat

private lemma vri_const_mul (f : ℂ → ℂ) (c P : ℂ) :
    verticalRayIntegral (fun z ↦ c * f z) P = c * verticalRayIntegral f P := by
  simp only [verticalRayIntegral, integral_const_mul]; ring

private lemma eichler_S {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / sqrtBranch (-I * τ)) • thirdOrderEichler (-1 / τ) =
      thirdOrderS *ᵥ thirdOrderEichler τ + defectVector τ := by
  have hS := thirdOrderTheta_transform.2.1
  have hc0 : sqrtBranch (-I * τ) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
      (fun h ↦ by rw [h] at hτ; simp at hτ))
  have hSv : ∀ v : Fin 3 → ℂ, (thirdOrderS *ᵥ v) 0 = v 1 ∧ (thirdOrderS *ᵥ v) 1 = v 0 ∧
      (thirdOrderS *ᵥ v) 2 = -v 2 := by
    intro v; simp [thirdOrderS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hθ : ∀ w : ℂ, 0 < w.im → ∀ m : Fin 3, thirdOrderTheta (-1 / w) m =
      -((-I * w) * sqrtBranch (-I * w)) * (thirdOrderS *ᵥ thirdOrderTheta w) m := fun w hw m ↦ by
    rw [hS w hw]; rfl
  have hneg : ∀ (σ P : ℂ) (k : Fin 3),
      verticalRayIntegral (fun z ↦ -thirdOrderTheta z k / sqrtBranch (-I * (z + σ))) P =
        -verticalRayIntegral (fun z ↦ thirdOrderTheta z k / sqrtBranch (-I * (z + σ))) P := by
    intro σ P k
    rw [show (fun z ↦ -thirdOrderTheta z k / sqrtBranch (-I * (z + σ))) =
      fun z ↦ (-1) * (thirdOrderTheta z k / sqrtBranch (-I * (z + σ))) by funext z; ring,
      vri_const_mul]
    ring
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  fin_cases j
  · show 1 / sqrtBranch (-I * τ) * thirdOrderEichler (-1 / τ) 0 =
      (thirdOrderS *ᵥ thirdOrderEichler τ) 0 + defectVector τ 0
    have core := eichler_S_core hτ 0 1 1 (by norm_num)
      (fun w hw ↦ by rw [hθ w hw 1, (hSv _).2.1]; ring)
    rw [(hSv _).1, (defect_eq_periodIntegral hτ 0).2]
    simp only [thirdOrderEichler, thirdOrderThetaTilde, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, one_mul] at core ⊢
    rw [one_div_mul_eq_div, div_eq_iff hc0, core]
    ring
  · show 1 / sqrtBranch (-I * τ) * thirdOrderEichler (-1 / τ) 1 =
      (thirdOrderS *ᵥ thirdOrderEichler τ) 1 + defectVector τ 1
    have core := eichler_S_core hτ 1 0 1 (by norm_num)
      (fun w hw ↦ by rw [hθ w hw 0, (hSv _).1]; ring)
    rw [(hSv _).2.1, (defect_eq_periodIntegral hτ 1).2]
    simp only [thirdOrderEichler, thirdOrderThetaTilde, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, one_mul] at core ⊢
    rw [one_div_mul_eq_div, div_eq_iff hc0, core]
    ring
  · show 1 / sqrtBranch (-I * τ) * thirdOrderEichler (-1 / τ) 2 =
      (thirdOrderS *ᵥ thirdOrderEichler τ) 2 + defectVector τ 2
    have core := eichler_S_core hτ 2 2 (-1) (by norm_num)
      (fun w hw ↦ by rw [hθ w hw 2, (hSv _).2.2]; ring)
    rw [(hSv _).2.2, (defect_eq_periodIntegral hτ 2).2]
    simp only [thirdOrderEichler, thirdOrderThetaTilde, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero] at core ⊢
    rw [hneg, hneg, one_div_mul_eq_div, div_eq_iff hc0]
    rw [show -verticalRayIntegral (fun z ↦ thirdOrderTheta z 2 / sqrtBranch (-I * (z + -1 / τ)))
      (-conj (-1 / τ)) = (-1) * verticalRayIntegral
        (fun z ↦ thirdOrderTheta z 2 / sqrtBranch (-I * (z + -1 / τ))) (-conj (-1 / τ)) by ring]
    rw [core]
    ring

end GmodProof

/-! ### Row 3.7.3: Zwegers Lemma 3.5 (`p2:lem:Gmod`) -/

/-- **Lemma 3.7.3** (`p2:lem:Gmod`, Zwegers Lemma 3.5). For `τ ∈ ℍ`,
`𝐆(τ + 1) = [[ζ₂₄⁻¹,0,0],[0,0,ζ₃],[0,ζ₃,0]] 𝐆(τ)` and
`(1/√(-iτ)) 𝐆(-1/τ) = [[0,1,0],[1,0,0],[0,0,-1]] 𝐆(τ) + 𝐑(τ)`. -/
theorem thirdOrderEichler_transform {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrderEichler (τ + 1) = thirdOrderT *ᵥ thirdOrderEichler τ ∧
    (1 / sqrtBranch (-I * τ)) • thirdOrderEichler (-1 / τ) =
      thirdOrderS *ᵥ thirdOrderEichler τ + defectVector τ :=
  ⟨eichler_T hτ, eichler_S hτ⟩

/-! ### Helpers for row 3.7.4: `A = 𝐅 - 𝐆` and its transformation laws -/

/-- `A = 𝐅 - 𝐆` (proof of row 3.7.4). -/
private noncomputable def fmA (w : ℂ) (i : Fin 3) : ℂ := thirdOrderVector w i - thirdOrderEichler w i

private lemma fm_re_sqrt_pos {w : ℂ} (hw : 0 < w.re) : 0 < (sqrtBranch w).re := by
  have hnn : 0 ≤ (sqrtBranch w).re := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hsq := MockTheta.LerchSums.sqrtBranch_sq w
    have := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, ← h] at this
    nlinarith [sq_nonneg (sqrtBranch w).im]

private lemma fm_sector {X : ℂ} (hX : 0 < X.re) : |(sqrtBranch X).im| < (sqrtBranch X).re := by
  have hre0 := (fm_re_sqrt_pos hX).le
  have h2 := congrArg Complex.re (MockTheta.LerchSums.sqrtBranch_sq X)
  rw [pow_two, Complex.mul_re] at h2
  have : (sqrtBranch X).im ^ 2 < (sqrtBranch X).re ^ 2 := by nlinarith
  exact abs_lt.2 (abs_lt_of_sq_lt_sq' this hre0)

private lemma fm_re_mul_pos {a b : ℂ} (ha : |a.im| < a.re) (hb : |b.im| < b.re) : 0 < (a * b).re := by
  rw [Complex.mul_re]
  have h1 : |a.im * b.im| < a.re * b.re := by
    rw [abs_mul]; exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
  have := le_abs_self (a.im * b.im)
  linarith

private lemma fm_negI_re {w : ℂ} (hw : 0 < w.im) : 0 < (-I * w).re := by simp; exact hw

private lemma fm_sqrt_ne {w : ℂ} (hw : 0 < w.im) : sqrtBranch (-I * w) ≠ 0 := fun h => by
  have := fm_re_sqrt_pos (fm_negI_re hw); rw [h] at this; simp at this

private lemma fm_inv_im {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have : (-1 / w).im = w.im / normSq w := by rw [neg_div, neg_im, one_div, inv_im]; ring
  rw [this]; exact div_pos hw (Complex.normSq_pos.2 hw0)

/-- (a): the `T`-law of `A`. -/
private lemma fm_T {w : ℂ} (hw : 0 < w.im) :
    fmA (w + 1) 0 = (zeta 24)⁻¹ * fmA w 0 ∧ fmA (w + 1) 1 = zeta 3 * fmA w 2 ∧
      fmA (w + 1) 2 = zeta 3 * fmA w 1 := by
  have hF := (thirdOrderVector_transform hw).1
  have hG := (thirdOrderEichler_transform hw).1
  have hF0 := congrFun hF 0; have hF1 := congrFun hF 1; have hF2 := congrFun hF 2
  have hG0 := congrFun hG 0; have hG1 := congrFun hG 1; have hG2 := congrFun hG 2
  simp [thirdOrderT, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hF0 hF1 hF2 hG0 hG1 hG2
  unfold fmA
  refine ⟨?_, ?_, ?_⟩
  · rw [hF0, hG0]; ring
  · rw [hF1, hG1]; ring
  · rw [hF2, hG2]; ring

/-- (b): `A₁(-1/w) = √(-iw) A₀(w)`. -/
private lemma fm_b {w : ℂ} (hw : 0 < w.im) :
    fmA (-1 / w) 1 = sqrtBranch (-I * w) * fmA w 0 := by
  have hF := (thirdOrderVector_transform hw).2
  have hG := congrFun (thirdOrderEichler_transform hw).2 1
  simp [thirdOrderS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, defectVector] at hG
  simp only [← neg_mul, ← neg_div] at hG
  have hs := fm_sqrt_ne hw
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hs] at hF
  rw [inv_mul_eq_iff_eq_mul₀ hs] at hG
  unfold fmA
  rw [hF, hG]; ring

private lemma fm_sqrt_inv {w : ℂ} (hw : 0 < w.im) :
    sqrtBranch (-I * (-1 / w)) = 1 / sqrtBranch (-I * w) := by
  have hs := fm_sqrt_ne hw
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
  · rw [one_div, Complex.inv_re]
    exact div_pos (fm_re_sqrt_pos (fm_negI_re hw)) (Complex.normSq_pos.2 hs)
  · rw [div_pow, MockTheta.LerchSums.sqrtBranch_sq]
    field_simp
    rw [I_sq]

/-- (c): `A₀(-1/w) = √(-iw) A₁(w)`. -/
private lemma fm_c {w : ℂ} (hw : 0 < w.im) :
    fmA (-1 / w) 0 = sqrtBranch (-I * w) * fmA w 1 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h := fm_b (fm_inv_im hw)
  rw [show -1 / (-1 / w) = w by field_simp, fm_sqrt_inv hw] at h
  have hs := fm_sqrt_ne hw
  rw [h, one_div, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private lemma fm_exp_pi4_sq : cexp (π * I / 4) ^ 2 = I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π * I / 4) = (π / 2 : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `√(-iu) √(-i(w-1)) = e^{πi/4} √(-iw)` for `u = w/(1-w)`. -/
private lemma fm_sqrt_prod {w : ℂ} (hw : 0 < w.im) (hu : 0 < (w / (1 - w)).im) :
    sqrtBranch (-I * (w / (1 - w))) * sqrtBranch (-I * (w - 1)) =
      cexp (π * I / 4) * sqrtBranch (-I * w) := by
  have h1w : 1 - w ≠ 0 := fun h => by
    have : w = 1 := by linear_combination -h
    rw [this] at hw; simp at hw
  have hw1 : 0 < (w - 1).im := by simpa using hw
  have hP : sqrtBranch w = sqrtBranch (-I * (w / (1 - w))) * sqrtBranch (-I * (w - 1)) := by
    apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
    · exact fm_re_mul_pos (fm_sector (fm_negI_re hu)) (fm_sector (fm_negI_re hw1))
    · rw [mul_pow, MockTheta.LerchSums.sqrtBranch_sq, MockTheta.LerchSums.sqrtBranch_sq]
      field_simp
      ring_nf; rw [I_sq]; ring
  have hQ : sqrtBranch w = cexp (π * I / 4) * sqrtBranch (-I * w) := by
    apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
    · have hsec := fm_sector (fm_negI_re hw)
      rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← ofReal_cos, ← ofReal_sin]
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [add_mul, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im]
      have h2 : 0 < Real.sqrt 2 / 2 := by positivity
      have := abs_lt.1 hsec
      nlinarith
    · rw [mul_pow, fm_exp_pi4_sq, MockTheta.LerchSums.sqrtBranch_sq]
      ring_nf; rw [I_sq]; ring
  rw [← hP, hQ]

private lemma fm_const : (zeta 3)⁻¹ * zeta 24 * (zeta 3)⁻¹ * cexp (π * I / 4) = -1 := by
  simp only [zeta, ← Complex.exp_neg, ← Complex.exp_add]
  rw [show -(2 * (π : ℂ) * I / ((3 : ℕ) : ℂ)) + 2 * π * I / ((24 : ℕ) : ℂ) +
      -(2 * π * I / ((3 : ℕ) : ℂ)) + π * I / 4 = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- (d): `A₂(-1/w) = -√(-iw) A₂(w)`. -/
private lemma fm_d {w : ℂ} (hw : 0 < w.im) :
    fmA (-1 / w) 2 = -sqrtBranch (-I * w) * fmA w 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 - w ≠ 0 := fun h => by
    have : w = 1 := by linear_combination -h
    rw [this] at hw; simp at hw
  have hw1 : 0 < (w - 1).im := by simpa using hw
  set u := w / (1 - w) with hudef
  have hu : 0 < u.im := by
    rw [hudef, Complex.div_im]
    have hN : 0 < normSq (1 - w) := Complex.normSq_pos.2 h1w
    simp only [sub_re, one_re, sub_im, one_im, zero_sub]
    rw [← sub_div] ; apply div_pos _ hN; nlinarith
  have hz3 : zeta 3 ≠ 0 := Complex.exp_ne_zero _
  have hz24 : zeta 24 ≠ 0 := Complex.exp_ne_zero _
  -- step 1
  have s1 := (fm_T (fm_inv_im hw)).2.1
  have e1 : -1 / w + 1 = -1 / u := by rw [hudef]; field_simp; ring
  rw [e1, fm_b hu] at s1
  -- step 4
  have s4 := (fm_T hu).1
  have e4 : u + 1 = -1 / (w - 1) := by
    rw [hudef]
    have : w - 1 ≠ 0 := fun h => h1w (by linear_combination -h)
    field_simp; ring
  rw [e4, fm_c hw1] at s4
  -- step 7
  have s7 := (fm_T hw1).2.2
  rw [show w - 1 + 1 = w by ring] at s7
  -- combine
  have hA : fmA (-1 / w) 2 = (zeta 3)⁻¹ * zeta 24 * (zeta 3)⁻¹ *
      (sqrtBranch (-I * u) * sqrtBranch (-I * (w - 1))) * fmA w 2 := by
    have a2 : fmA (-1 / w) 2 = (zeta 3)⁻¹ * (sqrtBranch (-I * u) * fmA u 0) := by
      rw [s1]; field_simp
    have a0 : fmA u 0 = zeta 24 * (sqrtBranch (-I * (w - 1)) * fmA (w - 1) 1) := by
      rw [s4]; field_simp
    have a1 : fmA (w - 1) 1 = (zeta 3)⁻¹ * fmA w 2 := by
      rw [s7]; field_simp
    rw [a2, a0, a1]; ring
  rw [hA, fm_sqrt_prod hw hu]
  have := fm_const
  linear_combination (sqrtBranch (-I * w) * fmA w 2) * this

private lemma fm_S_mulVec (v : Fin 3 → ℂ) : thirdOrderS *ᵥ v = ![v 1, v 0, -v 2] := by
  ext i; fin_cases i <;> simp [thirdOrderS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Row 3.7.4: The full `S`-law of `𝐅` (`p2:prop:Fmod13`) -/

/-- **Proposition 3.7.4** (`p2:prop:Fmod13`). For `τ ∈ ℍ`,
`(1/√(-iτ)) 𝐅(-1/τ) = [[0,1,0],[1,0,0],[0,0,-1]] 𝐅(τ) + 𝐑(τ)`. -/
theorem thirdOrderVector_S_components {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / sqrtBranch (-I * τ)) • thirdOrderVector (-1 / τ) =
      thirdOrderS *ᵥ thirdOrderVector τ + defectVector τ := by
  have hGS := (thirdOrderEichler_transform hτ).2
  rw [fm_S_mulVec] at hGS ⊢
  have hs := fm_sqrt_ne hτ
  have hss : 1 / sqrtBranch (-I * τ) * sqrtBranch (-I * τ) = 1 := by
    rw [one_div, inv_mul_cancel₀ hs]
  have hb := fm_b hτ; have hc := fm_c hτ; have hd := fm_d hτ
  unfold fmA at hb hc hd
  ext i
  have hGi := congrFun hGS i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hGi ⊢
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hGi ⊢
    linear_combination hGi + (1 / sqrtBranch (-I * τ)) * hc +
      (thirdOrderVector τ 1 - thirdOrderEichler τ 1) * hss
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hGi ⊢
    linear_combination hGi + (1 / sqrtBranch (-I * τ)) * hb +
      (thirdOrderVector τ 0 - thirdOrderEichler τ 0) * hss
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hGi ⊢
    linear_combination hGi + (1 / sqrtBranch (-I * τ)) * hd -
      (thirdOrderVector τ 2 - thirdOrderEichler τ 2) * hss

/-! ### Proof of row 3.8.1: `𝐆_j(τ) = -2 c_j R_{a_j, -b_j}(3τ)` (via `p2:lem:ident`) -/

private lemma g8_sqrt_ofReal {r : ℝ} (hr : 0 ≤ r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [LerchSums.sqrtBranch, Complex.sqrt]
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr,
    Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

private lemma g8_ray (τ : ℂ) (t : ℝ) (k : ℝ) :
    -I * (-conj (k * τ) + t * I + k * τ) = ((2 * k * τ.im + t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- The constants of `p2:lem:ident` for `𝐠̃ = (G₁, G₀, -G₂)`. -/
private noncomputable def g8c : Fin 3 → ℂ := ![-1, cexp (-π * I / 3), -1]
private noncomputable def g8a : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 3]
private noncomputable def g8b : Fin 3 → ℝ := ![0, 1 / 2, 0]

private lemma g8a_mem (j : Fin 3) : g8a j ∈ Ioo (0 : ℝ) 1 := by
  fin_cases j <;> simp [g8a] <;> norm_num

private lemma g8_tilde {z : ℂ} (hz : 0 < z.im) (j : Fin 3) :
    thirdOrderThetaTilde z j = g8c j * LerchSums.unaryTheta (g8a j) (g8b j) (3 * z) := by
  obtain ⟨h0, h1, h2⟩ := thirdOrderTheta_eq_unaryTheta hz
  fin_cases j
  · simp [thirdOrderThetaTilde, g8c, g8a, g8b, h1, Theta]
  · simp [thirdOrderThetaTilde, g8c, g8a, g8b, h0, Theta]
  · simp [thirdOrderThetaTilde, g8c, g8a, g8b, h2, Theta]

/-- The substitution `z ↦ 3z` on the vertical ray. -/
private lemma g8_subst (θ : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    verticalRayIntegral (fun z ↦ θ (3 * z) / sqrtBranch (-I * (z + τ))) (-conj τ) =
      (1 / (Real.sqrt 3 : ℂ)) *
        verticalRayIntegral (fun z ↦ θ z / sqrtBranch (-I * (z + 3 * τ))) (-conj (3 * τ)) := by
  unfold verticalRayIntegral
  set g : ℝ → ℂ := fun s ↦ θ (-conj (3 * τ) + s * I) / sqrtBranch (-I * (-conj (3 * τ) + s * I + 3 * τ))
  have h3 := integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
  rw [mul_zero] at h3
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have e1 : ∀ t ∈ Ioi (0 : ℝ), θ (3 * (-conj τ + t * I)) / sqrtBranch (-I * (-conj τ + t * I + τ)) =
      (Real.sqrt 3 : ℂ) * g (3 * t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have r1 : -I * (-conj τ + t * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have r3 : -I * (-conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
        ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have harg : 3 * (-conj τ + t * I) = -conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
      rw [map_mul, map_ofNat]; push_cast; ring
    simp only [g]
    rw [r1, r3, harg, g8_sqrt_ofReal (by positivity), g8_sqrt_ofReal (by positivity),
      Real.sqrt_mul (by norm_num)]
    have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul, h3, Complex.real_smul]
  have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
  have key : (Real.sqrt 3 : ℂ) * ((3 : ℝ)⁻¹ : ℝ) = 1 / (Real.sqrt 3 : ℂ) := by
    rw [eq_div_iff hs3']; push_cast; linear_combination (1 / 3 : ℂ) * h33
  rw [← mul_assoc (Real.sqrt 3 : ℂ), key]; ring

/-- `𝐆_j(τ) = -2 c_j R_{a_j, -b_j}(3τ)`. -/
private lemma g8_G_Rab {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    thirdOrderEichler τ j = -2 * g8c j * LerchSums.Rab (g8a j) (-g8b j) (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp; linarith
  have hR := LerchSums.Rab_eq_periodIntegral (g8a_mem j) (-g8b j) h3τ
  rw [neg_neg] at hR
  have hV : verticalRayIntegral (fun z ↦ thirdOrderThetaTilde z j / sqrtBranch (-I * (z + τ)))
      (-conj τ) = g8c j * verticalRayIntegral
        (fun z ↦ LerchSums.unaryTheta (g8a j) (g8b j) (3 * z) / sqrtBranch (-I * (z + τ))) (-conj τ) := by
    unfold verticalRayIntegral
    have hint : ∫ t in Ioi (0 : ℝ), thirdOrderThetaTilde (-conj τ + t * I) j /
        sqrtBranch (-I * (-conj τ + t * I + τ)) = g8c j * ∫ t in Ioi (0 : ℝ),
          LerchSums.unaryTheta (g8a j) (g8b j) (3 * (-conj τ + t * I)) /
            sqrtBranch (-I * (-conj τ + t * I + τ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (0 : ℝ) < t := ht
      have hz : 0 < (-conj τ + t * I).im := by simp; linarith
      rw [g8_tilde hz j]; ring
    rw [hint]; ring
  unfold thirdOrderEichler
  rw [hV, g8_subst _ hτ, hR]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

private lemma g8_shift (F : ℝ → ℂ) (y : ℝ) :
    ∫ s in Ioi y, F s = ∫ t in Ioi (0 : ℝ), F (t + y) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) _ y]
  congr 1; funext t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t + y ∈ Ioi y by simp; linarith),
      Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
  · rw [Set.indicator_of_notMem (show t + y ∉ Ioi y by simp; linarith),
      Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

/-! ### Row 3.8.1: `𝐆` is `C^∞`, and its `τ̄`-derivative (`p2:lem:Gsmooth`) -/

/-- **Lemma 3.8.1** (`p2:lem:Gsmooth`), first part. For `τ = x + iy ∈ ℍ`,
`𝐆(τ) = -2√3 ∫_y^∞ 𝐠̃(-x + is) / √(s + y) ds`, and `𝐆` is `C^∞` on `ℍ` (as a function of
`(x, y)`). -/
theorem thirdOrderEichler_smooth :
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      thirdOrderEichler τ j =
        -2 * (Real.sqrt 3 : ℂ) * ∫ s in Ioi τ.im,
          thirdOrderThetaTilde (-(τ.re : ℂ) + (s : ℂ) * I) j / (Real.sqrt (s + τ.im) : ℂ)) ∧
    (∀ j : Fin 3, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ thirdOrderEichler τ j) {τ : ℂ | 0 < τ.im}) := by
  refine ⟨fun τ hτ j => ?_, fun j => ?_⟩
  · unfold thirdOrderEichler verticalRayIntegral
    rw [g8_shift (fun s : ℝ ↦ thirdOrderThetaTilde (-(τ.re : ℂ) + (s : ℂ) * I) j /
      (Real.sqrt (s + τ.im) : ℂ)) τ.im]
    beta_reduce
    have hint : ∫ t in Ioi (0 : ℝ), thirdOrderThetaTilde (-conj τ + t * I) j /
          sqrtBranch (-I * (-conj τ + t * I + τ)) =
        ∫ t in Ioi (0 : ℝ), thirdOrderThetaTilde (-(τ.re : ℂ) + ((t + τ.im : ℝ) : ℂ) * I) j /
          (Real.sqrt (t + τ.im + τ.im) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (0 : ℝ) < t := ht
      have r1 : -I * (-conj τ + t * I + τ) = ((t + τ.im + τ.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have hz : -conj τ + t * I = -(τ.re : ℂ) + ((t + τ.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp <;> ring
      rw [r1, hz, g8_sqrt_ofReal (by positivity)]
    rw [hint]
    have hII : ∀ Z : ℂ, 2 * I * (Real.sqrt 3 : ℂ) * (I * Z) = -2 * (Real.sqrt 3 : ℂ) * Z :=
      fun Z => by ring_nf; rw [I_sq]; ring
    exact hII _
  · have hR := (LerchSums.Rab_casimir_eigen (g8a_mem j) (-g8b j)).1
    have hm0 : ContDiff ℂ ∞ (fun τ : ℂ ↦ 3 * τ) := contDiff_const.mul contDiff_id
    have hm : ContDiffOn ℝ ∞ (fun τ : ℂ ↦ 3 * τ) {τ : ℂ | 0 < τ.im} :=
      (hm0.restrict_scalars ℝ).contDiffOn
    have hc := contDiffOn_const (c := -2 * g8c j) |>.mul
      (hR.comp hm (fun τ hτ => by show 0 < (3 * τ).im; simp; exact hτ))
    exact hc.congr fun τ hτ => g8_G_Rab hτ j

/-- **Lemma 3.8.1** (`p2:lem:Gsmooth`), second part. For `τ = x + iy ∈ ℍ`,
`∂𝐆/∂τ̄ = ½(∂_x + i∂_y)𝐆 = (i√6/√y) 𝐠̃(-τ̄)`. -/
theorem thirdOrderEichler_dbar {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    wirtingerUBar (fun w ↦ thirdOrderEichler w j) τ =
      I * (Real.sqrt 6 : ℂ) / (Real.sqrt τ.im : ℂ) * thirdOrderThetaTilde (-conj τ) j := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3τ : 0 < (3 * τ).im := by simp; linarith
  have hR := (LerchSums.Rab_casimir_eigen (g8a_mem j) (-g8b j)).1
  have hRd : HasFDerivAt (LerchSums.Rab (g8a j) (-g8b j)) (fderiv ℝ (LerchSums.Rab (g8a j) (-g8b j)) (3 * τ)) (3 * τ) :=
    ((hR.contDiffAt (hU.mem_nhds h3τ)).differentiableAt (by simp)).hasFDerivAt
  have hm : HasFDerivAt (fun w : ℂ ↦ 3 * w)
      ((ContinuousLinearMap.toSpanSingleton ℂ (3 : ℂ)).restrictScalars ℝ) τ := by
    have := ((hasDerivAt_id τ).const_mul (3 : ℂ)).hasFDerivAt.restrictScalars ℝ
    simpa using this
  have hcomp := (hRd.comp τ hm).const_mul (-2 * g8c j)
  have heq : (fun w ↦ thirdOrderEichler w j) =ᶠ[𝓝 τ] fun w ↦ -2 * g8c j * LerchSums.Rab (g8a j) (-g8b j) (3 * w) :=
    Filter.eventually_of_mem (hU.mem_nhds hτ) fun w hw => g8_G_Rab hw j
  have hubR := LerchSums.wirtingerUBar_Rab (g8a_mem j) (-g8b j) h3τ
  rw [neg_neg] at hubR
  have hfd : fderiv ℝ (fun w ↦ thirdOrderEichler w j) τ =
      (-2 * g8c j) • (fderiv ℝ (LerchSums.Rab (g8a j) (-g8b j)) (3 * τ)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (3 : ℂ)).restrictScalars ℝ) := by
    rw [heq.fderiv_eq]; exact hcomp.fderiv
  have hlin : ∀ v : ℂ, fderiv ℝ (LerchSums.Rab (g8a j) (-g8b j)) (3 * τ) (3 * v) =
      3 * fderiv ℝ (LerchSums.Rab (g8a j) (-g8b j)) (3 * τ) v := fun v => by
    rw [show (3 : ℂ) * v = (3 : ℝ) • v by simp, ContinuousLinearMap.map_smul]; simp
  have hub : wirtingerUBar (fun w ↦ thirdOrderEichler w j) τ =
      -2 * g8c j * 3 * wirtingerUBar (LerchSums.Rab (g8a j) (-g8b j)) (3 * τ) := by
    unfold LerchSums.wirtingerUBar
    rw [hfd]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    rw [show (1 : ℂ) * 3 = 3 * 1 by ring, show I * 3 = 3 * I by ring, hlin, hlin]
    ring
  rw [hub, hubR]
  have hz : 0 < (-conj τ).im := by simp; exact hτ
  rw [g8_tilde hz j, show -conj (3 * τ) = 3 * -conj τ by rw [map_mul, map_ofNat]; ring]
  have him : (3 * τ).im = 3 * τ.im := by simp
  rw [him]
  have hy : (0 : ℝ) < τ.im := hτ
  have hs6 : Real.sqrt (2 * (3 * τ.im)) = Real.sqrt 6 * Real.sqrt τ.im := by
    rw [show 2 * (3 * τ.im) = 6 * τ.im by ring, Real.sqrt_mul (by norm_num)]
  rw [hs6]
  have h66 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs6' : (Real.sqrt 6 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsy : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  have h6 : (6 : ℂ) / (Real.sqrt 6 : ℂ) = Real.sqrt 6 := by rw [div_eq_iff hs6', h66]
  push_cast
  set θ := LerchSums.unaryTheta (g8a j) (g8b j) (3 * -conj τ)
  calc -2 * g8c j * 3 * (-I / ((Real.sqrt 6 : ℂ) * (Real.sqrt τ.im : ℂ)) * θ)
      = (6 / (Real.sqrt 6 : ℂ)) * I * g8c j * θ / (Real.sqrt τ.im : ℂ) := by field_simp; ring
    _ = (Real.sqrt 6 : ℂ) * I * g8c j * θ / (Real.sqrt τ.im : ℂ) := by rw [h6]
    _ = _ := by ring

/-! ### Row 3.8.2: Zwegers Theorem 3.6 (`p2:thm:main2`) -/

/-- The completion `𝐇 = 𝐅 - 𝐆` (`p2:thm:main2`). -/
noncomputable def thirdOrderCompletion (τ : ℂ) : Fin 3 → ℂ :=
  thirdOrderVector τ - thirdOrderEichler τ

private lemma hc_F_diff {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    DifferentiableAt ℂ (fun w ↦ thirdOrderVector w j) τ := by
  obtain ⟨hf, hω⟩ := thirdOrder_f_omega_differentiableOn
  have hb : ∀ c : ℝ, 0 < c → ‖cexp (c * π * I * τ)‖ < 1 := fun c hc => by
    rw [Complex.norm_exp]
    have : (c * π * I * τ).re = -(c * π * τ.im) := by simp [mul_re]
    rw [this]
    calc Real.exp (-(c * π * τ.im)) < Real.exp 0 := Real.exp_lt_exp.2 (by
          have := mul_pos (mul_pos hc Real.pi_pos) hτ; linarith)
      _ = 1 := Real.exp_zero
  have hball : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by simpa using hz
  fin_cases j
  · simp only [thirdOrderVector, Fin.zero_eta, Matrix.cons_val_zero]
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ := by fun_prop
    have h2 := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hball _ (by simpa using hb 2 two_pos)))).comp τ h1
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-π * I * w / 12)) τ).mul h2
  · simp only [thirdOrderVector, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * w)) τ := by fun_prop
    have h2 := (hω.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hball _ (by simpa using hb 1 one_pos)))).comp τ h1
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * cexp (2 * π * I * w / 3)) τ).mul h2
  · simp only [thirdOrderVector, Fin.reduceFinMk, Matrix.cons_val]
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ -cexp (π * I * w)) τ := by fun_prop
    have h2 := (hω.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hball _ (by rw [norm_neg]; simpa using hb 1 one_pos)))).comp τ h1
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * cexp (2 * π * I * w / 3)) τ).mul h2

private lemma hc_F_smooth (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun τ : ℂ ↦ thirdOrderVector τ j) {τ : ℂ | 0 < τ.im} := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun τ : ℂ ↦ thirdOrderVector τ j) {τ : ℂ | 0 < τ.im} :=
    fun τ hτ => (hc_F_diff hτ j).differentiableWithinAt
  exact (hd.contDiffOn hU).restrict_scalars ℝ

/-- `∂_u` of an antiholomorphic function `σ ↦ h(-σ̄)` vanishes. -/
private lemma hc_wirtingerU_anti {h : ℂ → ℂ} {τ : ℂ} (hh : DifferentiableAt ℂ h (-conj τ)) :
    wirtingerU (fun σ ↦ h (-conj σ)) τ = 0 := by
  have hc : HasFDerivAt (fun σ : ℂ ↦ -conj σ) (-(Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)) τ :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).neg
  have hcomp := (hh.hasFDerivAt.restrictScalars ℝ).comp τ hc
  rw [wirtingerU, show (fun σ ↦ h (-conj σ)) = h ∘ (fun σ ↦ -conj σ) from rfl, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [show conj (1 : ℂ) = 1 by simp, show conj I = -I by simp, neg_neg]
  have hlin : (fderiv ℂ h (-conj τ)) I = I * (fderiv ℂ h (-conj τ)) 1 := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [map_neg, hlin]
  linear_combination (-(fderiv ℂ h (-conj τ)) 1 / 2) * I_sq

private lemma hc_wirtingerUBar_sub {f g : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℝ f u)
    (hg : DifferentiableAt ℝ g u) :
    wirtingerUBar (fun σ ↦ f σ - g σ) u = wirtingerUBar f u - wirtingerUBar g u := by
  unfold wirtingerUBar
  rw [show (fun σ ↦ f σ - g σ) = f - g from rfl, fderiv_sub hf hg]
  simp only [sub_apply]
  ring

/-- **Theorem 3.8.2** (`p2:thm:main2`, Zwegers Thm. 3.6). `𝐇 = 𝐅 - 𝐆` is `C^∞` on `ℍ`,
`𝐇(τ + 1) = [[ζ₂₄⁻¹,0,0],[0,0,ζ₃],[0,ζ₃,0]] 𝐇(τ)`,
`𝐇(-1/τ) = √(-iτ) [[0,1,0],[1,0,0],[0,0,-1]] 𝐇(τ)`, and each component satisfies
`Ω_{1/2} H_j = (3/16) H_j`. -/
theorem thirdOrder_completion :
    (∀ j : Fin 3, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ thirdOrderCompletion τ j) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → thirdOrderCompletion (τ + 1) = thirdOrderT *ᵥ thirdOrderCompletion τ) ∧
    (∀ τ : ℂ, 0 < τ.im → thirdOrderCompletion (-1 / τ) =
      sqrtBranch (-I * τ) • (thirdOrderS *ᵥ thirdOrderCompletion τ)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      casimirHalf (fun w ↦ thirdOrderCompletion w j) τ = (3 / 16 : ℂ) * thirdOrderCompletion τ j) := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHj : ∀ j : Fin 3, (fun τ : ℂ ↦ thirdOrderCompletion τ j) =
      fun τ ↦ thirdOrderVector τ j - thirdOrderEichler τ j := fun j => rfl
  have hsmooth : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ thirdOrderCompletion τ j)
      {τ : ℂ | 0 < τ.im} := fun j => by
    rw [hHj]; exact (hc_F_smooth j).sub (thirdOrderEichler_smooth.2 j)
  refine ⟨hsmooth, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ j => ?_⟩
  · unfold thirdOrderCompletion
    rw [(thirdOrderVector_transform hτ).1, (thirdOrderEichler_transform hτ).1, Matrix.mulVec_sub]
  · ext i
    have hb := fm_b hτ; have hc := fm_c hτ; have hd := fm_d hτ
    unfold fmA at hb hc hd
    simp only [Pi.smul_apply, smul_eq_mul, fm_S_mulVec]
    unfold thirdOrderCompletion
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.sub_apply]; rw [hc]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]; rw [hb]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.sub_apply]; rw [hd]; ring
  · rw [MockTheta.LerchSums.casimirHalf_factored (hsmooth j) hτ]
    -- `√y ∂_τ̄ H_j = -i√6 θ̃(-τ̄)` near `τ`
    have heq : (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ) * wirtingerUBar (fun w ↦ thirdOrderCompletion w j) σ)
        =ᶠ[𝓝 τ] fun σ ↦ (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde (-conj σ) j := by
      filter_upwards [hU.mem_nhds hτ] with σ (hσ : 0 < σ.im)
      have hFd := (hc_F_diff hσ j).restrictScalars ℝ
      have hGd : DifferentiableAt ℝ (fun w ↦ thirdOrderEichler w j) σ :=
        ((thirdOrderEichler_smooth.2 j).contDiffAt (hU.mem_nhds hσ)).differentiableAt (by simp)
      rw [hHj j, hc_wirtingerUBar_sub hFd hGd,
        MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hc_F_diff hσ j),
        thirdOrderEichler_dbar hσ j]
      have hs : (Real.sqrt σ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hσ).ne'
      field_simp
      ring
    have hw : wirtingerU (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ) *
        wirtingerUBar (fun w ↦ thirdOrderCompletion w j) σ) τ = 0 := by
      unfold wirtingerU
      rw [heq.fderiv_eq]
      have := hc_wirtingerU_anti (τ := τ)
        (h := fun z ↦ (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde z j) (by
          have him : 0 < (-conj τ).im := by simp; exact hτ
          have hθ : ∀ k : Fin 3, DifferentiableAt ℂ (fun z ↦ thirdOrderTheta z k) (-conj τ) :=
            fun k => ((thirdOrderTheta_differentiableOn k).differentiableAt
              (hU.mem_nhds him))
          refine (differentiableAt_const _).mul ?_
          fin_cases j
          · simpa [thirdOrderThetaTilde] using hθ 1
          · simpa [thirdOrderThetaTilde] using hθ 0
          · simpa [thirdOrderThetaTilde] using (hθ 2).neg)
      unfold wirtingerU at this
      exact this
    rw [hw]; ring

/-! ### Row 3.8.3: Shadow and growth of `𝐇` (`p2:cor:shadow`) -/

/-- The operator `ξ_{1/2} h = 2i y^{1/2} \overline{∂_τ̄ h}` (`p2:cor:shadow`). -/
noncomputable def xiHalf (h : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * (Real.sqrt τ.im : ℂ) * conj (wirtingerUBar h τ)

/-! The statement and proof of row 3.8.3 are at the end of this file, after row 3.8.4
(`p2:lem:Gbounded`), which the proof uses. -/

/-! ### Row 3.8.4: Boundedness of `𝐆` (`p2:lem:Gbounded`) -/

/-- **Lemma 3.8.4** (`p2:lem:Gbounded`). (a) Each component of `𝐆` is bounded on `Im τ ≥ 1`.
(b) For every `ξ ∈ ℚ`, each component of `𝐆` is bounded on the ray `{ξ + iy : y > 0}` and
`lim_{y↓0} 𝐆(ξ + iy) = 𝐆(ξ)`, the value of Definition 3.7.1. -/
theorem thirdOrderEichler_bounded :
    (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ∀ j : Fin 3, ‖thirdOrderEichler τ j‖ ≤ C) ∧
    (∀ (ξ : ℚ) (j : Fin 3),
      (∃ C : ℝ, ∀ y : ℝ, 0 < y → ‖thirdOrderEichler ((ξ : ℂ) + y * I) j‖ ≤ C) ∧
      Tendsto (fun y : ℝ ↦ thirdOrderEichler ((ξ : ℂ) + y * I) j) (𝓝[>] 0)
        (𝓝 (thirdOrderEichler (ξ : ℂ) j))) := by
  have hc0 : ‖2 * I * (Real.sqrt 3 : ℂ)‖ = 2 * Real.sqrt 3 := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num
  refine ⟨?_, fun ξ j ↦ ?_⟩
  · -- (a) `Im τ ≥ 1`
    have hb : ∀ k : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im →
        ‖thirdOrderTheta z k‖ ≤ C * Real.exp (-π * z.im / 12) := by
      intro k
      obtain ⟨C, hC⟩ := thirdOrderTheta_decay_from k one_pos
      exact ⟨|C|, abs_nonneg _, fun z hz ↦ (hC z hz).trans (by gcongr; exact le_abs_self _)⟩
    choose C hC0 hC using hb
    set M := C 0 + C 1 + C 2 with hM
    have hM0 : ∀ k, C k ≤ M := by
      intro k; fin_cases k <;> simp [hM] <;> linarith [hC0 0, hC0 1, hC0 2]
    refine ⟨2 * Real.sqrt 3 * (M / Real.sqrt 2 * (12 / π)), fun τ hτ j ↦ ?_⟩
    obtain ⟨k, hk⟩ := norm_thetaTilde j
    set v := τ.im with hv
    have hden : ∀ t : ℝ, -I * (-conj τ + (t : ℂ) * I + τ) = ((2 * v + t : ℝ) : ℂ) := by
      intro t; apply Complex.ext <;> simp [hv] <;> ring
    have him : ∀ t : ℝ, (-conj τ + (t : ℂ) * I).im = v + t := by intro t; simp [hv]
    rw [thirdOrderEichler, verticalRayIntegral, norm_mul, hc0, norm_mul, Complex.norm_I, one_mul]
    gcongr
    have hint : IntegrableOn (fun t : ℝ ↦ M / Real.sqrt 2 * Real.exp (-(π / 12) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (show 0 < π / 12 by positivity)).const_mul _
    refine (norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
    · have ht0 : (0 : ℝ) < t := ht
      rw [hden, norm_div, hk, sqrtBranch_ofReal_nonneg (by linarith), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 (by linarith))]
      have h1 := hC k (-conj τ + (t : ℂ) * I) (by rw [him]; linarith)
      rw [him] at h1
      have h2 : Real.sqrt 2 ≤ Real.sqrt (2 * v + t) := Real.sqrt_le_sqrt (by linarith)
      have h3 : Real.exp (-π * (v + t) / 12) ≤ Real.exp (-(π / 12) * t) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      calc ‖thirdOrderTheta (-conj τ + (t : ℂ) * I) k‖ / Real.sqrt (2 * v + t)
          ≤ (M * Real.exp (-(π / 12) * t)) / Real.sqrt 2 := by
            apply div_le_div₀ (mul_nonneg (by linarith [hC0 0, hC0 1, hC0 2]) (Real.exp_pos _).le) _
              (Real.sqrt_pos.2 (by norm_num)) h2
            calc _ ≤ C k * Real.exp (-π * (v + t) / 12) := h1
              _ ≤ M * Real.exp (-(π / 12) * t) :=
                mul_le_mul (hM0 k) h3 (Real.exp_pos _).le (by linarith [hC0 0, hC0 1, hC0 2])
        _ = M / Real.sqrt 2 * Real.exp (-(π / 12) * t) := by ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (show -(π / 12) < 0 by
        linarith [Real.pi_pos]) 0]
      simp only [mul_zero, Real.exp_zero]
      apply le_of_eq
      field_simp
  · -- (b) the ray `ξ + iy`
    obtain ⟨k, hk⟩ := norm_thetaTilde j
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ,
        ∀ t, F t = thirdOrderThetaTilde (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) j := ⟨_, fun t ↦ rfl⟩
    have hFc : ContinuousOn F (Ioi 0) := by
      have : ContinuousOn (fun t : ℝ ↦ thirdOrderThetaTilde (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) j)
          (Ioi 0) :=
        (thetaTilde_continuousOn j).comp (by fun_prop) fun t ht ↦ by
          simp only [mem_setOf_eq]; simpa using ht
      exact this.congr fun t _ ↦ hF t
    have hFn : ∀ t, ‖F t‖ = ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + (t : ℂ) * I) k‖ := fun t ↦ by
      rw [hF, hk]
    -- the integral at height `y ≥ 0`
    have hval : ∀ y : ℝ, 0 ≤ y → thirdOrderEichler ((ξ : ℂ) + y * I) j = 2 * I * (Real.sqrt 3 : ℂ) *
        (I * ∫ t in Ioi (0 : ℝ), F (y + t) / ((Real.sqrt (2 * y + t) : ℝ) : ℂ)) := by
      intro y hy
      rw [thirdOrderEichler, verticalRayIntegral]
      refine congrArg (fun S ↦ 2 * I * (Real.sqrt 3 : ℂ) * (I * S))
        (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := ht
      have hpath : -conj ((ξ : ℂ) + y * I) + (t : ℂ) * I = ((-ξ : ℚ) : ℂ) + ((y + t : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hden : -I * (-conj ((ξ : ℂ) + y * I) + (t : ℂ) * I + ((ξ : ℂ) + y * I)) =
          ((2 * y + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      rw [hden, hpath, hF, sqrtBranch_ofReal_nonneg (by linarith)]
    -- a dominating function, uniform in `y ≥ 0`
    obtain ⟨C, c, hC, hc, hcusp⟩ := thirdOrderTheta_transform.2.2.2 k (-ξ)
    obtain ⟨C', hC'⟩ := thirdOrderTheta_decay_from k (show (0 : ℝ) < 1 / 3 by norm_num)
    set K := C * (4 / c ^ 2) with hK
    set K' := Real.sqrt 3 * |C'| with hK'
    have hK0 : 0 ≤ K := by positivity
    have hK'0 : 0 ≤ K' := by positivity
    set g : ℝ → ℝ := fun t ↦ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) t +
      K' * Real.exp (-(π / 12) * t) with hg
    have hgint : IntegrableOn g (Ioi 0) := by
      refine Integrable.add ?_ ((exp_neg_integrableOn_Ioi 0
        (show 0 < π / 12 by positivity)).const_mul K')
      refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
      exact (integrableOn_const (by simp)).restrict
    have hbound : ∀ y : ℝ, 0 ≤ y → ∀ t : ℝ, 0 < t →
        ‖F (y + t) / ((Real.sqrt (2 * y + t) : ℝ) : ℂ)‖ ≤ g t := by
      intro y hy t ht
      have hs : 0 < y + t := by linarith
      have hsq : Real.sqrt (y + t) ≤ Real.sqrt (2 * y + t) := Real.sqrt_le_sqrt (by linarith)
      have hsq0 : 0 < Real.sqrt (y + t) := Real.sqrt_pos.2 hs
      rw [norm_div, hFn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.2 (by linarith))]
      rcases le_or_gt (y + t) (1 / 3) with h3 | h3
      · have ht3 : t ∈ Ioc (0 : ℝ) (1 / 3) := ⟨ht, by linarith⟩
        have hgt : K ≤ g t := by
          simp only [hg, indicator_of_mem ht3]
          have := Real.exp_pos (-(π / 12) * t); nlinarith
        refine le_trans ?_ hgt
        have hb := hcusp (y + t) ⟨hs, h3⟩
        set x := (y + t)⁻¹ with hx
        have hx0 : 0 < x := inv_pos.2 hs
        have e1 : (y + t) ^ (-(3 / 2 : ℝ)) / Real.sqrt (y + t) = x ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs, hx, ← Real.rpow_natCast,
            Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
          norm_num
        have hkey : (y + t) ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (y + t)) / Real.sqrt (y + t) =
            x ^ 2 * Real.exp (-c * x) := by
          rw [mul_div_right_comm, e1, div_eq_mul_inv (-c)]
        calc ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + ((y + t : ℝ) : ℂ) * I) k‖ / Real.sqrt (2 * y + t)
            ≤ ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + ((y + t : ℝ) : ℂ) * I) k‖ / Real.sqrt (y + t) :=
              div_le_div_of_nonneg_left (norm_nonneg _) hsq0 hsq
          _ ≤ C * (y + t) ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (y + t)) / Real.sqrt (y + t) := by
              gcongr
          _ = C * (x ^ 2 * Real.exp (-c * x)) := by rw [← hkey]; ring
          _ ≤ K := by rw [hK]; gcongr; exact sq_mul_exp_le hc hx0.le
      · have hgt : K' * Real.exp (-(π / 12) * t) ≤ g t := by
          simp only [hg]
          have : 0 ≤ (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ ↦ K) t :=
            indicator_nonneg (fun _ _ ↦ hK0) t
          linarith
        refine le_trans ?_ hgt
        have hb := hC' (((-ξ : ℚ) : ℂ) + ((y + t : ℝ) : ℂ) * I) (by simp; linarith)
        simp only [add_im, ratCast_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one,
          mul_zero, add_zero, zero_add] at hb
        have h13 : Real.sqrt (1 / 3) ≤ Real.sqrt (2 * y + t) := Real.sqrt_le_sqrt (by linarith)
        have hs3 : Real.sqrt 3 * Real.sqrt (1 / 3) = 1 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        have hs13 : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.2 (by norm_num)
        have hexp : Real.exp (-π * (y + t) / 12) ≤ Real.exp (-(π / 12) * t) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        calc ‖thirdOrderTheta (((-ξ : ℚ) : ℂ) + ((y + t : ℝ) : ℂ) * I) k‖ / Real.sqrt (2 * y + t)
            ≤ (|C'| * Real.exp (-(π / 12) * t)) / Real.sqrt (1 / 3) := by
              apply div_le_div₀ (by positivity) _ hs13 h13
              calc _ ≤ C' * Real.exp (-π * (y + t) / 12) := hb
                _ ≤ |C'| * Real.exp (-π * (y + t) / 12) := by gcongr; exact le_abs_self _
                _ ≤ |C'| * Real.exp (-(π / 12) * t) := by gcongr
          _ = K' * Real.exp (-(π / 12) * t) := by
              rw [hK', div_eq_iff hs13.ne']
              linear_combination (-(|C'| * Real.exp (-(π / 12) * t))) * hs3
    clear_value g K K'
    have hnorm : ∀ S : ℂ, ‖2 * I * (Real.sqrt 3 : ℂ) * (I * S)‖ = 2 * Real.sqrt 3 * ‖S‖ := by
      intro S; rw [norm_mul, hc0, norm_mul, Complex.norm_I, one_mul]
    refine ⟨⟨2 * Real.sqrt 3 * ∫ t in Ioi (0 : ℝ), g t, fun y hy ↦ ?_⟩, ?_⟩
    · rw [hval y hy.le, hnorm]
      gcongr
      exact norm_integral_le_of_norm_le hgint ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t ht ↦ hbound y hy.le t ht))
    · have h0 : thirdOrderEichler (ξ : ℂ) j = 2 * I * (Real.sqrt 3 : ℂ) *
          (I * ∫ t in Ioi (0 : ℝ), F (0 + t) / ((Real.sqrt (2 * 0 + t) : ℝ) : ℂ)) := by
        rw [← hval 0 le_rfl]; simp
      rw [h0]
      refine Tendsto.congr' (f₁ := fun y : ℝ ↦ 2 * I * (Real.sqrt 3 : ℂ) *
        (I * ∫ t in Ioi (0 : ℝ), F (y + t) / ((Real.sqrt (2 * y + t) : ℝ) : ℂ))) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hval y (le_of_lt hy)).symm
      refine (tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_))
      refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hgint ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : (0 : ℝ) < y := hy
        have h1 : ContinuousOn (fun t : ℝ ↦ F (y + t)) (Ioi 0) :=
          hFc.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦ by
            show (0 : ℝ) < y + t; have : (0 : ℝ) < t := ht; linarith
        have h2 : ContinuousOn (fun t : ℝ ↦ ((Real.sqrt (2 * y + t) : ℝ) : ℂ)) (Ioi 0) :=
          (by fun_prop : Continuous fun t : ℝ ↦ ((Real.sqrt (2 * y + t) : ℝ) : ℂ)).continuousOn
        refine (h1.div h2 fun t ht ↦ ?_).aestronglyMeasurable measurableSet_Ioi
        have : (0 : ℝ) < t := ht
        exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun t ht ↦ hbound y (le_of_lt hy) t ht)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := ht
        have hFt : ContinuousAt F t := hFc.continuousAt (Ioi_mem_nhds ht0)
        have hn : ContinuousAt (fun y : ℝ ↦ F (y + t)) 0 := by
          have hadd : ContinuousAt (fun y : ℝ ↦ y + t) 0 :=
            (continuous_id.add continuous_const).continuousAt
          exact ContinuousAt.comp (f := fun y : ℝ ↦ y + t) (x := 0) (by simpa using hFt) hadd
        have hd : ContinuousAt (fun y : ℝ ↦ ((Real.sqrt (2 * y + t) : ℝ) : ℂ)) 0 :=
          (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
            ((continuous_const.mul continuous_id).add continuous_const))).continuousAt
        have hne : ((Real.sqrt (2 * 0 + t) : ℝ) : ℂ) ≠ 0 := by
          rw [mul_zero, zero_add]; exact_mod_cast (Real.sqrt_pos.2 ht0).ne'
        have hcont := hn.div hd hne
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Row 3.8.3 (`p2:cor:shadow`): helpers and the corollary -/

private lemma hc_sqrt_dbar {σ : ℂ} (hσ : 0 < σ.im) (j : Fin 3) :
    (Real.sqrt σ.im : ℂ) * wirtingerUBar (fun w ↦ thirdOrderCompletion w j) σ =
      (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde (-conj σ) j := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hFd := (hc_F_diff hσ j).restrictScalars ℝ
  have hGd : DifferentiableAt ℝ (fun w ↦ thirdOrderEichler w j) σ :=
    ((thirdOrderEichler_smooth.2 j).contDiffAt (hU.mem_nhds hσ)).differentiableAt (by simp)
  rw [show (fun w ↦ thirdOrderCompletion w j) = fun w ↦ thirdOrderVector w j - thirdOrderEichler w j
    from rfl, hc_wirtingerUBar_sub hFd hGd,
    MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hc_F_diff hσ j),
    thirdOrderEichler_dbar hσ j]
  have hs : (Real.sqrt σ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hσ).ne'
  field_simp
  ring

private lemma hc_harm {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) :
    wirtingerU (fun w ↦ (Real.sqrt w.im : ℂ) *
      wirtingerUBar (fun w' ↦ thirdOrderCompletion w' j) w) τ = 0 := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : (fun σ : ℂ ↦ (Real.sqrt σ.im : ℂ) * wirtingerUBar (fun w ↦ thirdOrderCompletion w j) σ)
      =ᶠ[𝓝 τ] fun σ ↦ (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde (-conj σ) j := by
    filter_upwards [hU.mem_nhds hτ] with σ (hσ : 0 < σ.im)
    exact hc_sqrt_dbar hσ j
  unfold wirtingerU
  rw [heq.fderiv_eq]
  have := hc_wirtingerU_anti (τ := τ)
    (h := fun z ↦ (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde z j) (by
      have him : 0 < (-conj τ).im := by simp; exact hτ
      have hθ : ∀ k : Fin 3, DifferentiableAt ℂ (fun z ↦ thirdOrderTheta z k) (-conj τ) :=
        fun k => ((thirdOrderTheta_differentiableOn k).differentiableAt (hU.mem_nhds him))
      refine (differentiableAt_const _).mul ?_
      fin_cases j
      · simpa [thirdOrderThetaTilde] using hθ 1
      · simpa [thirdOrderThetaTilde] using hθ 0
      · simpa [thirdOrderThetaTilde] using (hθ 2).neg)
  unfold wirtingerU at this
  exact this

/-- `G_j` has real coefficients: `\overline{G_j(-\bar z)} = G_j(z)`. -/
private lemma hc_theta_conj (z : ℂ) (j : Fin 3) :
    conj (thirdOrderTheta (-conj z) j) = thirdOrderTheta z j := by
  have he : ∀ (c : ℂ), conj c = c → ∀ n : ℤ,
      conj (cexp (3 * π * I * ((n : ℂ) + c) ^ 2 * -conj z)) =
        cexp (3 * π * I * ((n : ℂ) + c) ^ 2 * z) := fun c hc n => by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, map_pow, map_add, Complex.conj_conj, Complex.conj_I,
      Complex.conj_ofReal, map_intCast, map_ofNat, hc]
    ring
  have hν : ∀ (c : ℂ), conj c = c → ∀ n : ℤ, conj ((n : ℂ) + c) = (n : ℂ) + c := fun c hc n => by
    rw [map_add, map_intCast, hc]
  have h3 : conj ((1 : ℂ) / 3) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  have h6 : conj ((1 : ℂ) / 6) = 1 / 6 := by rw [map_div₀, map_one, map_ofNat]
  have hs : ∀ n : ℤ, conj ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := fun n => by
    rw [map_zpow₀, map_neg, map_one]
  fin_cases j
  · show conj (∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 *
        -conj z)) = ∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)
    refine (conj_tsum _).trans (tsum_congr fun n => ?_)
    rw [map_mul, map_mul, hs, hν _ h3, he _ h3]
  · show conj (-∑' n : ℤ, ((n : ℂ) + 1 / 6) * cexp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * -conj z)) =
        -∑' n : ℤ, ((n : ℂ) + 1 / 6) * cexp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z)
    rw [map_neg, neg_inj]
    refine (conj_tsum _).trans (tsum_congr fun n => ?_)
    rw [map_mul, hν _ h6, he _ h6]
  · show conj (∑' n : ℤ, ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * -conj z)) =
        ∑' n : ℤ, ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)
    refine (conj_tsum _).trans (tsum_congr fun n => ?_)
    rw [map_mul, hν _ h3, he _ h3]

private lemma hc_f_zero : thirdOrder .f 0 = 1 := by
  unfold thirdOrder
  rw [tsum_eq_single 0 (fun n hn => by
    simp only [thirdOrderTerm]
    rw [zero_pow (by positivity), zero_div])]
  simp [thirdOrderTerm, BaileyChain.qPochhammer]

private lemma hc_f_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℂ, ‖q‖ ≤ Real.exp (-(2 * π)) →
    ‖thirdOrder .f q - 1‖ ≤ K * ‖q‖ := by
  have hf := thirdOrder_f_omega_differentiableOn.1
  have hr : Real.exp (-(2 * π)) < 1 := by
    calc Real.exp (-(2 * π)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  have hd : DifferentiableOn ℂ (dslope (thirdOrder .f) 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (by simp))).2 hf
  have hsub : Metric.closedBall (0 : ℂ) (Real.exp (-(2 * π))) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-(2 * π)))).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  refine ⟨max K 0, le_max_right _ _, fun q hq => ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [hc_f_zero]; simp
  · have hmem : q ∈ Metric.closedBall (0 : ℂ) (Real.exp (-(2 * π))) := by simpa using hq
    have h1 := hK q hmem
    rw [dslope_of_ne _ hq0, slope_def_field, hc_f_zero, sub_zero] at h1
    have : thirdOrder .f q - 1 = q * ((thirdOrder .f q - 1) / q) := by field_simp
    rw [this, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (norm_nonneg _)

private lemma hc_omega_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℂ, ‖q‖ ≤ Real.exp (-π) →
    ‖thirdOrder .omega q‖ ≤ M := by
  have hω := thirdOrder_f_omega_differentiableOn.2
  have hr : Real.exp (-π) < 1 := by
    calc Real.exp (-π) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (hω.continuousOn.mono (Metric.closedBall_subset_ball hr))
  exact ⟨max M 0, le_max_right _ _, fun q hq => (hM q (by simpa using hq)).trans (le_max_left _ _)⟩

private lemma hc_growth : ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ∀ j : Fin 3,
    ‖thirdOrderCompletion τ j - ![cexp (-π * I * τ / 12), 0, 0] j‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := hc_f_bound
  obtain ⟨M, hM0, hM⟩ := hc_omega_bound
  obtain ⟨CG, hCG⟩ := thirdOrderEichler_bounded.1
  refine ⟨K + 2 * M + |CG|, fun τ hτ j => ?_⟩
  have hy : 0 < τ.im := by linarith
  have hGa : ‖thirdOrderEichler τ j‖ ≤ |CG| := (hCG τ hτ j).trans (le_abs_self _)
  have hq : ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re]
  have hp : ‖cexp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re]
  have hl : ‖cexp (-π * I * τ / 12)‖ = Real.exp (π * τ.im / 12) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re]
  have h3 : ‖cexp (2 * π * I * τ / 3)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * I * τ / 3).re = -(2 * π * τ.im / 3) := by simp [mul_re]; ring
    rw [this, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hqe : ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-(2 * π)) := by
    rw [hq]; apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
  have hpe : ‖cexp (π * I * τ)‖ ≤ Real.exp (-π) := by
    rw [hp]; apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
  have hCG0 : 0 ≤ |CG| := abs_nonneg _
  unfold thirdOrderCompletion
  fin_cases j
  · simp only [Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero]
    have hF : thirdOrderVector τ 0 = cexp (-π * I * τ / 12) * thirdOrder .f (cexp (2 * π * I * τ)) := rfl
    rw [hF]
    have h1 : ‖cexp (-π * I * τ / 12) * (thirdOrder .f (cexp (2 * π * I * τ)) - 1)‖ ≤ K := by
      rw [norm_mul, hl]
      calc Real.exp (π * τ.im / 12) * ‖thirdOrder .f (cexp (2 * π * I * τ)) - 1‖
          ≤ Real.exp (π * τ.im / 12) * (K * Real.exp (-(2 * π * τ.im))) := by
            gcongr; rw [← hq]; exact hK _ hqe
        _ = K * Real.exp (π * τ.im / 12 + -(2 * π * τ.im)) := by rw [Real.exp_add]; ring
        _ ≤ K * 1 := by
            gcongr; rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
        _ = K := mul_one K
    calc ‖cexp (-π * I * τ / 12) * thirdOrder .f (cexp (2 * π * I * τ)) - thirdOrderEichler τ 0 -
          cexp (-π * I * τ / 12)‖
        = ‖cexp (-π * I * τ / 12) * (thirdOrder .f (cexp (2 * π * I * τ)) - 1) -
            thirdOrderEichler τ 0‖ := by congr 1; ring
      _ ≤ ‖cexp (-π * I * τ / 12) * (thirdOrder .f (cexp (2 * π * I * τ)) - 1)‖ +
            ‖thirdOrderEichler τ 0‖ := norm_sub_le _ _
      _ ≤ K + |CG| := add_le_add h1 hGa
      _ ≤ K + 2 * M + |CG| := by linarith
  · simp only [Fin.mk_one, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    have hF : thirdOrderVector τ 1 = 2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (cexp (π * I * τ)) :=
      rfl
    rw [hF]
    have h1 : ‖2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (cexp (π * I * τ))‖ ≤ 2 * M := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := hM _ hpe
      calc 2 * ‖cexp (2 * π * I * τ / 3)‖ * ‖thirdOrder .omega (cexp (π * I * τ))‖ ≤ 2 * 1 * M := by
            gcongr
        _ = 2 * M := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * M + |CG| := add_le_add h1 hGa
      _ ≤ K + 2 * M + |CG| := by linarith
  · simp only [Fin.reduceFinMk, Pi.sub_apply, Matrix.cons_val, sub_zero]
    have hF : thirdOrderVector τ 2 =
        2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (-cexp (π * I * τ)) := rfl
    rw [hF]
    have h1 : ‖2 * cexp (2 * π * I * τ / 3) * thirdOrder .omega (-cexp (π * I * τ))‖ ≤ 2 * M := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := hM _ (by rw [norm_neg]; exact hpe)
      calc 2 * ‖cexp (2 * π * I * τ / 3)‖ * ‖thirdOrder .omega (-cexp (π * I * τ))‖ ≤ 2 * 1 * M := by
            gcongr
        _ = 2 * M := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * M + |CG| := add_le_add h1 hGa
      _ ≤ K + 2 * M + |CG| := by linarith

private lemma hc_norm_shadow (τ : ℂ) (j : Fin 3) :
    ‖-2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j‖ =
      2 * Real.sqrt 6 * ‖thirdOrderTheta τ (![1, 0, 2] j)‖ := by
  have h6 : ‖-2 * (Real.sqrt 6 : ℂ)‖ = 2 * Real.sqrt 6 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
  rw [norm_mul, h6]
  fin_cases j <;> simp [thirdOrderThetaTilde]

/-- **Corollary 3.8.3** (`p2:cor:shadow`). For `𝐇 = 𝐅 - 𝐆`:
(i) shadow: `ξ_{1/2} 𝐇 = -2√6 \overline{𝐠̃(-τ̄)} = -2√6 𝐠̃(τ)`;
(ii) harmonicity: `∂_τ(√y ∂_τ̄ 𝐇) = 0`;
(iii) growth: `𝐇(τ) - (q^{-1/24}, 0, 0)ᵀ` is bounded on `Im τ ≥ 1`;
(iv) each component of the shadow `-2√6 𝐠̃` is `O(e^{-π Im τ/12})` at `i∞` and
`O(v^{-3/2} e^{-c/v})` along `ξ + iv`, `v ↓ 0`, for every `ξ ∈ ℚ`. -/
theorem thirdOrder_shadow :
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      xiHalf (fun w ↦ thirdOrderCompletion w j) τ =
          -2 * (Real.sqrt 6 : ℂ) * conj (thirdOrderThetaTilde (-conj τ) j) ∧
        -2 * (Real.sqrt 6 : ℂ) * conj (thirdOrderThetaTilde (-conj τ) j) =
          -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      wirtingerU (fun w ↦ (Real.sqrt w.im : ℂ) *
        wirtingerUBar (fun w' ↦ thirdOrderCompletion w' j) w) τ = 0) ∧
    (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ∀ j : Fin 3,
      ‖thirdOrderCompletion τ j - ![cexp (-π * I * τ / 12), 0, 0] j‖ ≤ C) ∧
    (∀ j : Fin 3, ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
      ‖-2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j‖ ≤ C * Real.exp (-π * τ.im / 12)) ∧
    (∀ (j : Fin 3) (ξ : ℚ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ Ioc (0 : ℝ) (1 / 3),
      ‖-2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde ((ξ : ℂ) + v * I) j‖ ≤
        C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v)) := by
  have hT := thirdOrderTheta_transform
  have h6 : (0 : ℝ) < 2 * Real.sqrt 6 := by positivity
  refine ⟨fun τ hτ j => ⟨?_, ?_⟩, fun τ hτ j => hc_harm hτ j, hc_growth, fun j => ?_, fun j ξ => ?_⟩
  · have h := hc_sqrt_dbar hτ j
    have hs : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
    have hd : wirtingerUBar (fun w ↦ thirdOrderCompletion w j) τ =
        (-I * (Real.sqrt 6 : ℂ)) * thirdOrderThetaTilde (-conj τ) j / (Real.sqrt τ.im : ℂ) := by
      rw [← h]; field_simp
    unfold xiHalf
    rw [hd, map_div₀, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    field_simp
    ring_nf; rw [I_sq]; ring
  · have hcj : conj (thirdOrderThetaTilde (-conj τ) j) = thirdOrderThetaTilde τ j := by
      fin_cases j
      · exact hc_theta_conj τ 1
      · exact hc_theta_conj τ 0
      · show conj (-thirdOrderTheta (-conj τ) 2) = -thirdOrderTheta τ 2
        rw [map_neg, hc_theta_conj]
    rw [hcj]
  · obtain ⟨C, hC⟩ := hT.2.2.1 (![1, 0, 2] j)
    exact ⟨2 * Real.sqrt 6 * C, fun τ hτ => by
      rw [hc_norm_shadow, mul_assoc (2 * Real.sqrt 6)]
      exact mul_le_mul_of_nonneg_left (hC τ hτ) h6.le⟩
  · obtain ⟨C, c, hC, hc, h⟩ := hT.2.2.2 (![1, 0, 2] j) ξ
    refine ⟨2 * Real.sqrt 6 * C, c, by positivity, hc, fun v hv => ?_⟩
    rw [hc_norm_shadow]
    have := mul_le_mul_of_nonneg_left (h v hv) h6.le
    calc _ = 2 * Real.sqrt 6 * ‖thirdOrderTheta ((ξ : ℂ) + v * I) (![1, 0, 2] j)‖ := by ring
      _ ≤ _ := this
      _ = _ := by ring

end MockTheta.ThirdOrder
