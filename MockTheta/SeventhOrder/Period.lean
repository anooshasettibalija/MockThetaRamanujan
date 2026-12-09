import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.Kernel.Wirtinger
import MockTheta.LerchSums.Rab
import MockTheta.Kernel.UHPPrimitive
import MockTheta.SeventhOrder.Vector

/-!
# The period integral (Zwegers 4.6)

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.8 The period integral (Zwegers 4.6).

The rescaled period integral for `R_{a, b}(N τ)`, exponential decay of `g₇` at `i∞`, `G₇` as a period
integral of `g₇`, the shadows `∂_{τ̄} G₇` and `∂_{τ̄} H₇`, the `S`-transformation of `g₇`, and Zwegers'
Corollary 4.6 (the non-modularity of `F₇`: its `S`-defect is a period integral of `g₇`).

## Main declarations
* `MockTheta.SeventhOrder.Rab_scaled_period` — Lemma `p4:lem:rescale`.
* `MockTheta.SeventhOrder.g7_decay` — Lemma `p4:lem:g7decay`.
* `MockTheta.SeventhOrder.G7_period` — Proposition `p4:prop:G7period` (Zwegers eq. (4.3)).
* `MockTheta.SeventhOrder.G7_dbar` — Lemma `p4:lem:shadow`.
* `MockTheta.SeventhOrder.g7_S` — Lemma `p4:lem:g7S`.
* `MockTheta.SeventhOrder.F7_nonmodularity` — Theorem `p4:thm:46` (Zwegers Cor. 4.6).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.8.1`, `5.8.2`, `5.8.3`,
`5.8.4`, `5.8.5`, `5.8.8`.

Row 5.8.6 (`p4:lem:Hprimitive`, `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive`) is declared in
`MockTheta.Kernel.UHPPrimitive` and imported here.
-/

namespace MockTheta.SeventhOrder

open Complex Real Set Matrix
open MockTheta.LerchSums (unaryTheta Rab)
open MockTheta.LerchSums (sqrtBranch wirtingerUBar)

/-! ### Row 5.8.1: Rescaled period integral (`p4:lem:rescale`) -/

private lemma sqrtBranch_ofReal_pos {x : ℝ} (hx : 0 < x) :
    sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := by
  refine LerchSums.sqrtBranch_eq_of_sq (by simpa using Real.sqrt_pos.2 hx) ?_
  rw [← ofReal_pow, Real.sq_sqrt hx.le]

open MeasureTheory in
/-- **Lemma 5.8.1** (`p4:lem:rescale`). For `a ∈ (0, 1)`, `b ∈ ℝ`, `N > 0`, and `τ ∈ ℍ`,
`R_{a, b}(N τ) = -i √N ∫_{-τ̄}^{i∞} g_{a, -b}(N w) / √(-i (w + τ)) dw` along the vertical
ray `w(t) = -τ̄ + i t`, `t ∈ (0, ∞)`. -/
theorem Rab_scaled_period {a b N : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hN : 0 < N)
    {τ : ℂ} (hτ : 0 < τ.im) :
    Rab a b ((N : ℂ) * τ) =
      -I * (Real.sqrt N : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          (unaryTheta a (-b) ((N : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
            sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I := by
  have hNτ : 0 < ((N : ℂ) * τ).im := by simpa using mul_pos hN hτ
  rw [LerchSums.Rab_eq_periodIntegral ⟨ha0, ha1⟩ b hNτ]
  unfold LerchSums.verticalRayIntegral
  set y := τ.im with hy
  -- the integrand on the right, without the factor `I`
  set G : ℝ → ℂ := fun s ↦
    unaryTheta a (-b) ((N : ℂ) * (-starRingEnd ℂ τ + I * (s : ℂ))) / (Real.sqrt (2 * y + s) : ℂ)
    with hG
  set FL : ℝ → ℂ := fun t ↦ unaryTheta a (-b) (-(starRingEnd ℂ) ((N : ℂ) * τ) + (t : ℂ) * I) /
      sqrtBranch (-I * (-(starRingEnd ℂ) ((N : ℂ) * τ) + (t : ℂ) * I + (N : ℂ) * τ)) with hFL
  have hR : ∫ t in Ioi (0 : ℝ),
      (unaryTheta a (-b) ((N : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
        sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I =
      (∫ s in Ioi (0 : ℝ), G s) * I := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs' : (0 : ℝ) < s := hs
    have harg : -I * ((-starRingEnd ℂ τ + I * (s : ℂ)) + τ) = ((2 * y + s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hy] <;> ring
    simp only [hG]
    rw [harg, sqrtBranch_ofReal_pos (by linarith)]
  have hL : ∫ t in Ioi (0 : ℝ), FL t = (N : ℂ) * ∫ s in Ioi (0 : ℝ), FL (N * s) := by
    rw [integral_comp_mul_left_Ioi FL 0 hN, mul_zero, Complex.real_smul, ← mul_assoc, ofReal_inv,
      mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
  have hL2 : ∫ s in Ioi (0 : ℝ), FL (N * s) = (∫ s in Ioi (0 : ℝ), G s) / (Real.sqrt N : ℂ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs' : (0 : ℝ) < s := hs
    have harg : -I * (-(starRingEnd ℂ) ((N : ℂ) * τ) + ((N * s : ℝ) : ℂ) * I + (N : ℂ) * τ) =
        ((N * (2 * y + s) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hy] <;> ring
    have hz : -(starRingEnd ℂ) ((N : ℂ) * τ) + ((N * s : ℝ) : ℂ) * I =
        (N : ℂ) * (-starRingEnd ℂ τ + I * (s : ℂ)) := by
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    simp only [hFL, hG]
    rw [harg, hz, sqrtBranch_ofReal_pos (by positivity), Real.sqrt_mul hN.le]
    push_cast
    rw [div_div, mul_comm (Real.sqrt (2 * y + s) : ℂ)]
  rw [hR, hL, hL2]
  have hsN : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have hNN : (N : ℂ) = (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hN.le]
  rw [hNN]
  field_simp

/-! ### Row 5.8.2: Decay of `g₇` at `i∞` (`p4:lem:g7decay`) -/

private lemma norm_unaryThetaTerm_eq (a b : ℝ) (n : ℤ) (τ : ℂ) :
    ‖LerchSums.unaryThetaTerm a b n τ‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  rw [LerchSums.unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, pow_two, mul_im, re_ofNat,
    im_ofNat]
  ring

/-- Decay of `g_{a,b}` at `i∞`: if `m² ≤ ν²` for all `ν ∈ a + ℤ`, then for `Im τ ≥ T > 0`,
`‖g_{a,b}(τ)‖ ≤ C e^{-π m² Im τ}`. -/
private lemma unaryTheta_decay (a b m : ℝ) (hm : ∀ n : ℤ, m ^ 2 ≤ ((n : ℝ) + a) ^ 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, T ≤ τ.im →
      ‖unaryTheta a b τ‖ ≤ C * Real.exp (-π * m ^ 2 * τ.im) := by
  have hT' : 0 < ((T : ℂ) * I).im := by simpa using hT
  have hs := LerchSums.unaryTheta_summable a b hT'
  refine ⟨(∑' n : ℤ, ‖LerchSums.unaryThetaTerm a b n ((T : ℂ) * I)‖) * Real.exp (π * m ^ 2 * T),
    mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (Real.exp_pos _).le, fun τ hτ ↦ ?_⟩
  have hτ0 : 0 < τ.im := hT.trans_le hτ
  have hb : ∀ n : ℤ, ‖LerchSums.unaryThetaTerm a b n τ‖ ≤
      ‖LerchSums.unaryThetaTerm a b n ((T : ℂ) * I)‖ *
        (Real.exp (π * m ^ 2 * T) * Real.exp (-π * m ^ 2 * τ.im)) := by
    intro n
    have him : ((T : ℂ) * I).im = T := by simp
    rw [norm_unaryThetaTerm_eq, norm_unaryThetaTerm_eq, him,
      mul_assoc |(n : ℝ) + a| (Real.exp (-π * ((n : ℝ) + a) ^ 2 * T))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ((n : ℝ) + a))
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := hm n
    have h2 : 0 ≤ τ.im - T := sub_nonneg.2 hτ
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h2, Real.pi_pos]
  calc ‖unaryTheta a b τ‖ ≤ ∑' n : ℤ, ‖LerchSums.unaryThetaTerm a b n τ‖ :=
        norm_tsum_le_tsum_norm (LerchSums.unaryTheta_summable a b hτ0)
    _ ≤ ∑' n : ℤ, ‖LerchSums.unaryThetaTerm a b n ((T : ℂ) * I)‖ *
          (Real.exp (π * m ^ 2 * T) * Real.exp (-π * m ^ 2 * τ.im)) :=
        Summable.tsum_le_tsum hb (LerchSums.unaryTheta_summable a b hτ0) (hs.mul_right _)
    _ = _ := by rw [tsum_mul_right]; ring

/-- `ν ∈ k/42 + ℤ` with `42 ∤ k` has `|ν| ≥ 1/42`. -/
private lemma sq_ge_of_frac42 (k : ℤ) (hk : ¬ (42 : ℤ) ∣ k) (n : ℤ) :
    (1 / 42 : ℝ) ^ 2 ≤ ((n : ℝ) + ((k : ℝ) / 42)) ^ 2 := by
  have hne : (42 * n + k : ℤ) ≠ 0 := fun h ↦ hk ⟨-n, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((42 * n + k : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2 : (n : ℝ) + (k : ℝ) / 42 = ((42 * n + k : ℤ) : ℝ) / 42 := by push_cast; ring
  rw [h2, div_pow, div_pow, one_pow]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← sq_abs]; nlinarith

private lemma unaryTheta_decay42 (k : ℤ) (hk : ¬ (42 : ℤ) ∣ k) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖unaryTheta ((k : ℝ) / 42) b (21 * z)‖ ≤ C * Real.exp (-π * (1 / 84 : ℝ) * z.im) := by
  obtain ⟨C, hC, h⟩ := unaryTheta_decay ((k : ℝ) / 42) b (1 / 42) (sq_ge_of_frac42 k hk)
    (T := 21) (by norm_num)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h21 : (21 * z).im = 21 * z.im := by simp
  have := h (21 * z) (by rw [h21]; linarith)
  rw [h21] at this
  convert this using 3; ring

private lemma norm_zeta (n : ℕ) : ‖zeta n‖ = 1 := by
  unfold zeta
  rw [Complex.norm_exp]
  simp [Complex.div_re]

private lemma norm_zeta_zpow (n : ℕ) (k : ℤ) : ‖zeta n ^ k‖ = 1 := by
  rw [norm_zpow, norm_zeta, _root_.one_zpow]

/-- **Lemma 5.8.2** (`p4:lem:g7decay`). Exponential decay of each component of `g₇(z)` for
`Im z ≥ 1`, with rate `δ₀ = 1/84`. -/
theorem g7_decay :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ∀ i : Fin 3,
      ‖g7 z i‖ ≤ C * Real.exp (-π * (1 / 84 : ℝ) * z.im) := by
  have d : ∀ (k : ℤ), ¬ (42 : ℤ) ∣ k → ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖unaryTheta ((k : ℝ) / 42) b (21 * z)‖ ≤ C * Real.exp (-π * (1 / 84 : ℝ) * z.im) :=
    unaryTheta_decay42
  obtain ⟨C1, hC1, h1⟩ := d 13 (by decide) (1 / 2)
  obtain ⟨C2, hC2, h2⟩ := d 41 (by decide) (1 / 2)
  obtain ⟨C3, hC3, h3⟩ := d 11 (by decide) (1 / 2)
  obtain ⟨C4, hC4, h4⟩ := d 25 (by decide) (1 / 2)
  obtain ⟨C5, hC5, h5⟩ := d 23 (by decide) (1 / 2)
  obtain ⟨C6, hC6, h6⟩ := d 37 (by decide) (1 / 2)
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6, fun z hz i ↦ ?_⟩
  have e := Real.exp_pos (-π * (1 / 84 : ℝ) * z.im)
  specialize h1 z hz; specialize h2 z hz; specialize h3 z hz
  specialize h4 z hz; specialize h5 z hz; specialize h6 z hz
  simp only [Int.cast_ofNat] at h1 h2 h3 h4 h5 h6
  have p1 := mul_nonneg hC1 e.le; have p2 := mul_nonneg hC2 e.le; have p3 := mul_nonneg hC3 e.le
  have p4 := mul_nonneg hC4 e.le; have p5 := mul_nonneg hC5 e.le; have p6 := mul_nonneg hC6 e.le
  fin_cases i <;> simp only [g7, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    refine (norm_add_le _ _).trans ?_ <;>
    simp only [norm_mul, norm_zeta_zpow, norm_zeta, one_mul] <;> linarith

/-! ### Row 5.8.3: `G₇` as a period integral (`p4:prop:G7period`) -/

/-- The integrand `g_{k/42, b}(21 w) / √(-i(w + τ))` on the ray `w = -τ̄ + it` is integrable. -/
private lemma ray_integrable (k : ℤ) (hk : ¬ (42 : ℤ) ∣ k) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦
      unaryTheta ((k : ℝ) / 42) b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
        sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) (Ioi 0) := by
  set y := τ.im with hy
  obtain ⟨C, hC, hdec⟩ := unaryTheta_decay ((k : ℝ) / 42) b (1 / 42) (sq_ge_of_frac42 k hk)
    (T := 21 * y) (by positivity)
  have him : ∀ t : ℝ, ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))).im = 21 * (y + t) := by
    intro t; simp [hy]
  have harg : ∀ t : ℝ, -I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ) = ((2 * y + t : ℝ) : ℂ) := by
    intro t; apply Complex.ext <;> simp [hy] <;> ring
  set c : ℝ := π * (1 / 42) ^ 2 * 21 with hc
  have hc0 : 0 < c := by positivity
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ C / Real.sqrt (2 * y) * Real.exp (-c * y) * Real.exp (-c * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc0).const_mul _
  refine hint.mono' ?_ ?_
  · -- measurability: the integrand is continuous on `Ioi 0`
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hU : ∀ t ∈ Ioi (0 : ℝ),
        ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) ∈ {z : ℂ | 0 < z.im} := by
      intro t ht; simp only [Set.mem_ofPred_eq, him]; have : (0 : ℝ) < t := ht; positivity
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (LerchSums.unaryTheta_differentiableOn _ _).continuousOn.comp (by fun_prop) hU
    · refine ContinuousOn.congr (f := fun t : ℝ ↦ ((Real.sqrt (2 * y + t) : ℝ) : ℂ))
        (by fun_prop) fun t ht ↦ ?_
      have : (0 : ℝ) < t := ht
      simp only; rw [harg, sqrtBranch_ofReal_pos (by positivity)]
    · intro t ht
      have : (0 : ℝ) < t := ht
      rw [harg]; exact LerchSums.sqrtBranch_ne_zero (by exact_mod_cast (by positivity : (0:ℝ) < 2 * y + t).ne')
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [harg, sqrtBranch_ofReal_pos (by positivity), norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := hdec _ (by rw [him]; nlinarith)
    rw [him] at h1
    have hs : Real.sqrt (2 * y) ≤ Real.sqrt (2 * y + t) := Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.2 (by positivity)
    have he : Real.exp (-π * (1 / 42) ^ 2 * (21 * (y + t))) = Real.exp (-c * y) * Real.exp (-c * t) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    rw [he] at h1
    calc ‖unaryTheta ((k : ℝ) / 42) b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ)))‖ /
          Real.sqrt (2 * y + t)
        ≤ (C * (Real.exp (-c * y) * Real.exp (-c * t))) / Real.sqrt (2 * y) := by
          apply div_le_div₀ (by positivity) h1 hs0 hs
      _ = _ := by ring

/-- Splitting a two-term ray integral. -/
private lemma ray_combo (c₁ c₂ : ℂ) (a₁ a₂ b : ℝ) {τ : ℂ}
    (h₁ : MeasureTheory.IntegrableOn (fun t : ℝ ↦
      unaryTheta a₁ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
        sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) (Ioi 0))
    (h₂ : MeasureTheory.IntegrableOn (fun t : ℝ ↦
      unaryTheta a₂ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
        sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ),
      ((c₁ * unaryTheta a₁ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) +
        c₂ * unaryTheta a₂ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ)))) /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I =
    c₁ * (∫ t in Ioi (0 : ℝ), (unaryTheta a₁ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) +
    c₂ * (∫ t in Ioi (0 : ℝ), (unaryTheta a₂ b ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) := by
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only; ring
  · exact (h₁.mul_const I).const_mul c₁
  · exact (h₂.mul_const I).const_mul c₂

/-- **Proposition 5.8.3** (`p4:prop:G7period`, Zwegers eq. (4.3)). For `τ ∈ ℍ`,
`G₇(τ) = i √21 ∫_{-τ̄}^{i∞} g₇(z) / √(-i (z + τ)) dz` componentwise along the vertical ray
`z(t) = -τ̄ + i t`, `t ∈ (0, ∞)`. -/
theorem G7_period {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    G7 τ i =
      I * (Real.sqrt 21 : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          (g7 (-starRingEnd ℂ τ + I * (t : ℂ)) i /
            sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I := by
  have R := fun (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) ↦
    Rab_scaled_period (N := 21) ha0 ha1 (by norm_num) hτ (b := b)
  simp only [Complex.ofReal_ofNat] at R
  have hI := fun (k : ℤ) (hk : ¬ (42 : ℤ) ∣ k) (b : ℝ) ↦ ray_integrable k hk b hτ
  have i13 := hI 13 (by decide) (1 / 2); have i41 := hI 41 (by decide) (1 / 2)
  have i11 := hI 11 (by decide) (5 / 2); have i25 := hI 25 (by decide) (5 / 2)
  have i23 := hI 23 (by decide) (3 / 2); have i37 := hI 37 (by decide) (3 / 2)
  simp only [Int.cast_ofNat] at i13 i41 i11 i25 i23 i37
  have hW : ∀ t ∈ Ioi (0 : ℝ), 0 < (-starRingEnd ℂ τ + I * (t : ℂ)).im := by
    intro t ht; have : (0 : ℝ) < t := ht; simp; linarith
  fin_cases i
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    show -(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
        zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * τ)) = _
    rw [R _ _ (by norm_num) (by norm_num), R _ _ (by norm_num) (by norm_num)]
    simp only [neg_neg]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (f := fun t : ℝ ↦ (g7 (-starRingEnd ℂ τ + I * (t : ℂ)) 0 /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) (g := fun t : ℝ ↦
        ((zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) +
          zeta 84 * unaryTheta (41 / 42) (1 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ)))) /
            sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) (fun t _ ↦ rfl)]
    rw [ray_combo _ _ _ _ _ i13 i41]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    show -(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
        zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ)) = _
    rw [R _ _ (by norm_num) (by norm_num), R _ _ (by norm_num) (by norm_num)]
    simp only [neg_neg]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (f := fun t : ℝ ↦ (g7 (-starRingEnd ℂ τ + I * (t : ℂ)) 1 /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) (g := fun t : ℝ ↦
        ((zeta 84 ^ (29 : ℤ) * unaryTheta (11 / 42) (5 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) +
          zeta 84 ^ (-41 : ℤ) * unaryTheta (25 / 42) (5 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ)))) /
            sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I)
        (fun t ht ↦ by simp only; rw [(g7_normalisation (hW t ht)).2.1])]
    rw [ray_combo _ _ _ _ _ i11 i25]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    show -(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
        zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ)) = _
    rw [R _ _ (by norm_num) (by norm_num), R _ _ (by norm_num) (by norm_num)]
    simp only [neg_neg]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (f := fun t : ℝ ↦ (g7 (-starRingEnd ℂ τ + I * (t : ℂ)) 2 /
          sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I) (g := fun t : ℝ ↦
        ((zeta 28 ^ (5 : ℤ) * unaryTheta (23 / 42) (3 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ))) +
          zeta 28 ^ (-9 : ℤ) * unaryTheta (37 / 42) (3 / 2) ((21 : ℂ) * (-starRingEnd ℂ τ + I * (t : ℂ)))) /
            sqrtBranch (-I * ((-starRingEnd ℂ τ + I * (t : ℂ)) + τ))) * I)
        (fun t ht ↦ by simp only; rw [(g7_normalisation (hW t ht)).2.2])]
    rw [ray_combo _ _ _ _ _ i23 i37]
    ring

/-! ### Row 5.8.4: `g₇` is the shadow of `F₇` (`p4:lem:shadow`) -/

/-- `∂_τ̄ [f(cτ)] = c (∂_τ̄ f)(cτ)` for real `c`. -/
private lemma wirtingerUBar_comp_real_mul (c : ℝ) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f ((c : ℂ) * τ)) :
    wirtingerUBar (fun w ↦ f ((c : ℂ) * w)) τ = c * wirtingerUBar f ((c : ℂ) * τ) := by
  have hl : HasFDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c • ContinuousLinearMap.id ℝ ℂ) τ := by
    have := (hasFDerivAt_id (𝕜 := ℝ) τ).const_smul c
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [Complex.real_smul]
  have hc : HasFDerivAt (fun w ↦ f ((c : ℂ) * w))
      ((fderiv ℝ f ((c : ℂ) * τ)).comp (c • ContinuousLinearMap.id ℝ ℂ)) τ :=
    hf.hasFDerivAt.comp τ hl
  have hL : ∀ v : ℂ, fderiv ℝ f ((c : ℂ) * τ) ((c : ℂ) * v) = c * fderiv ℝ f ((c : ℂ) * τ) v :=
    fun v ↦ by simpa [Complex.real_smul] using (fderiv ℝ f ((c : ℂ) * τ)).map_smul c v
  unfold wirtingerUBar
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, Complex.real_smul]
  rw [hL 1, hL I]
  ring

/-- `∂_τ̄` of `-(c₁ f₁ + c₂ f₂)`. -/
private lemma wirtingerUBar_neg_lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerUBar (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      -(c₁ * wirtingerUBar f₁ τ + c₂ * wirtingerUBar f₂ τ) := by
  have h := ((h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)).neg
  unfold wirtingerUBar
  rw [show (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =
    -((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- `τ ↦ R_{a,b}(21τ)` is real-differentiable on `ℍ`. -/
private lemma Rab21_differentiableAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) : DifferentiableAt ℝ (Rab a b) (((21 : ℝ) : ℂ) * τ) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ((21 : ℝ) : ℂ) * τ ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; positivity
  exact ((LerchSums.Rab_casimir_eigen ha b).1.contDiffAt (hU.mem_nhds hmem)).differentiableAt
    (by simp)

/-- `∂_τ̄ [R_{a,b}(21τ)] = -i √(21/(2y)) g_{a,-b}(21(-τ̄))`. -/
private lemma wirtingerUBar_Rab21 {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    wirtingerUBar (fun w ↦ Rab a b (21 * w)) τ =
      -I * (Real.sqrt (21 / (2 * τ.im)) : ℂ) * unaryTheta a (-b) (21 * (-starRingEnd ℂ τ)) := by
  have h := wirtingerUBar_comp_real_mul 21 (Rab21_differentiableAt ha b hτ)
  simp only [Complex.ofReal_ofNat] at h
  rw [h, LerchSums.wirtingerUBar_Rab ha b (by simpa using mul_pos (by norm_num : (0:ℝ) < 21) hτ)]
  have him : ((21 : ℂ) * τ).im = 21 * τ.im := by simp
  have hconj : -(starRingEnd ℂ) ((21 : ℂ) * τ) = 21 * (-starRingEnd ℂ τ) := by
    simp only [map_mul, map_ofNat] <;> ring
  rw [him, hconj]
  have hy : 0 < τ.im := hτ
  have hs : Real.sqrt (2 * (21 * τ.im)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq : (21 : ℝ) / Real.sqrt (2 * (21 * τ.im)) = Real.sqrt (21 / (2 * τ.im)) := by
    rw [div_eq_iff hs, ← Real.sqrt_mul (by positivity),
      show 21 / (2 * τ.im) * (2 * (21 * τ.im)) = (21 : ℝ) ^ 2 by field_simp <;> ring,
      Real.sqrt_sq (by norm_num)]
  rw [← hsq]; push_cast; field_simp

/-- Each component of `F₇` is holomorphic on `ℍ`. -/
private lemma F7_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    DifferentiableAt ℂ (fun w ↦ F7 w i) τ := by
  obtain ⟨-, d0, d1, d2⟩ := F_eulerian
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by simp [Complex.mul_re] <;> ring
    rw [this]; nlinarith [Real.pi_pos]
  have hU : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ := by fun_prop
  have hF : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1} →
      DifferentiableAt ℂ (fun w : ℂ ↦ F (cexp (2 * π * I * w))) τ := fun F hF ↦
    (hF.differentiableAt (hU.mem_nhds hq)).comp τ hexp
  fin_cases i
  · exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * (-1 / 168 : ℂ) * w)) τ).mul
      (hF F0 d0))
  · exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * (47 / 168 : ℂ) * w)) τ).mul
      (hF F2 d2))
  · exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * (-25 / 168 : ℂ) * w)) τ).mul
      (hF F1 d1))

/-- `τ ↦ R_{a,b}(21τ)` is real-differentiable on `ℍ` (composed form). -/
private lemma Rab21_comp_differentiableAt {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) : DifferentiableAt ℝ (fun w ↦ Rab a b (21 * w)) τ := by
  have := (Rab21_differentiableAt ha b hτ).comp τ
    (by fun_prop : DifferentiableAt ℝ (fun w : ℂ ↦ ((21 : ℝ) : ℂ) * w) τ)
  simp only [Complex.ofReal_ofNat] at this
  exact this

private lemma G7_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    DifferentiableAt ℝ (fun w ↦ G7 w i) τ := by
  have d := fun (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) ↦ Rab21_comp_differentiableAt ha b hτ
  fin_cases i
  · exact (((d (13 / 42) (by norm_num) _).const_mul _).add
      ((d (41 / 42) (by norm_num) _).const_mul _)).neg
  · exact (((d (11 / 42) (by norm_num) _).const_mul _).add
      ((d (25 / 42) (by norm_num) _).const_mul _)).neg
  · exact (((d (23 / 42) (by norm_num) _).const_mul _).add
      ((d (37 / 42) (by norm_num) _).const_mul _)).neg

private lemma wirtingerUBar_sub' {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ)
    (hg : DifferentiableAt ℝ g τ) :
    wirtingerUBar (fun w ↦ f w - g w) τ = wirtingerUBar f τ - wirtingerUBar g τ := by
  unfold wirtingerUBar
  rw [show (fun w ↦ f w - g w) = f - g from rfl, (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sub_apply]
  ring

private lemma wirtingerUBar_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    wirtingerUBar f τ = wirtingerUBar g τ := by
  unfold wirtingerUBar; rw [h.fderiv_eq]

/-- **Lemma 5.8.4** (`p4:lem:shadow`). For `τ ∈ ℍ` (`y = Im τ`),
`∂_{τ̄} G₇(τ) = i √(21 / (2 y)) g₇(-τ̄)` and `∂_{τ̄} H₇(τ) = -i √(21 / (2 y)) g₇(-τ̄)`. -/
theorem G7_dbar {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    wirtingerUBar (fun w ↦ G7 w i) τ =
      I * (Real.sqrt (21 / (2 * τ.im)) : ℂ) * g7 (-starRingEnd ℂ τ) i ∧
    wirtingerUBar (fun w ↦ H7 w i) τ =
      -I * (Real.sqrt (21 / (2 * τ.im)) : ℂ) * g7 (-starRingEnd ℂ τ) i := by
  have hc : 0 < (-starRingEnd ℂ τ).im := by simpa using hτ
  have d := fun (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) ↦ Rab21_comp_differentiableAt ha b hτ
  have w := fun (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) ↦ wirtingerUBar_Rab21 ha b hτ
  have hG : wirtingerUBar (fun w ↦ G7 w i) τ =
      I * (Real.sqrt (21 / (2 * τ.im)) : ℂ) * g7 (-starRingEnd ℂ τ) i := by
    fin_cases i
    · show wirtingerUBar (fun w ↦ -(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * w) +
          zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * w))) τ = _
      rw [wirtingerUBar_neg_lin _ _ (d _ (by norm_num) _) (d _ (by norm_num) _),
        w _ (by norm_num), w _ (by norm_num)]
      simp only [neg_neg, Fin.zero_eta]
      show _ = _ * (zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) (21 * (-starRingEnd ℂ τ)) +
        zeta 84 * unaryTheta (41 / 42) (1 / 2) (21 * (-starRingEnd ℂ τ)))
      ring
    · show wirtingerUBar (fun w ↦ -(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * w) +
          zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * w))) τ = _
      rw [wirtingerUBar_neg_lin _ _ (d _ (by norm_num) _) (d _ (by norm_num) _),
        w _ (by norm_num), w _ (by norm_num)]
      simp only [neg_neg, Fin.mk_one]
      rw [(g7_normalisation hc).2.1]
      ring
    · show wirtingerUBar (fun w ↦ -(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * w) +
          zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * w))) τ = _
      rw [wirtingerUBar_neg_lin _ _ (d _ (by norm_num) _) (d _ (by norm_num) _),
        w _ (by norm_num), w _ (by norm_num)]
      simp only [neg_neg, Fin.reduceFinMk]
      rw [(g7_normalisation hc).2.2]
      ring
  refine ⟨hG, ?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : (fun w ↦ H7 w i) =ᶠ[nhds τ] fun w ↦ F7 w i - G7 w i := by
    filter_upwards [hU.mem_nhds hτ] with w hw
    have := congrFun (F7_eq_H7_add_G7 hw) i
    simp only [Pi.add_apply] at this
    rw [this]; ring
  rw [wirtingerUBar_congr heq,
    wirtingerUBar_sub' ((F7_differentiableAt hτ i).restrictScalars ℝ) (G7_differentiableAt hτ i),
    LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (F7_differentiableAt hτ i), hG]
  ring

/-! ### Row 5.8.5: `S`-transformation of `g₇` (`p4:lem:g7S`) -/

section G7SAux

private lemma H7_eventuallyEq {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    (fun w ↦ H7 w i) =ᶠ[nhds τ] fun w ↦ F7 w i - G7 w i := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hU.mem_nhds hτ] with w hw
  have := congrFun (F7_eq_H7_add_G7 hw) i
  simp only [Pi.add_apply] at this
  rw [this]; ring

private lemma H7_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    DifferentiableAt ℝ (fun w ↦ H7 w i) τ :=
  (((F7_differentiableAt hτ i).restrictScalars ℝ).sub
    (G7_differentiableAt hτ i)).congr_of_eventuallyEq (H7_eventuallyEq hτ i)

/-- Chain rule for `∂_τ̄` through a holomorphic map. -/
private lemma wirtingerUBar_comp_holo {f H : ℂ → ℂ} {f' τ : ℂ} (hf : HasDerivAt f f' τ)
    (hH : DifferentiableAt ℝ H (f τ)) :
    wirtingerUBar (fun w ↦ H (f w)) τ = starRingEnd ℂ f' * wirtingerUBar H (f τ) := by
  have hfR : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) τ :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hc := hH.hasFDerivAt.comp τ hfR
  unfold wirtingerUBar
  rw [show (fun w ↦ H (f w)) = H ∘ f from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul, one_mul]
  set L := fderiv ℝ H (f τ)
  have hdec : ∀ v : ℂ, L v = v.re * L 1 + v.im * L I := by
    intro v
    have : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [L.map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]
  rw [hdec f', hdec (I * f')]
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

/-- `∂_τ̄ (s · K) = s · ∂_τ̄ K` for holomorphic `s`. -/
private lemma wirtingerUBar_holo_mul {s K : ℂ → ℂ} {τ : ℂ} (hs : DifferentiableAt ℂ s τ)
    (hK : DifferentiableAt ℝ K τ) :
    wirtingerUBar (fun w ↦ s w * K w) τ = s τ * wirtingerUBar K τ := by
  have h := (hs.hasFDerivAt.restrictScalars ℝ).mul hK.hasFDerivAt
  unfold wirtingerUBar
  rw [show (fun w ↦ s w * K w) = s * K from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  have hI : fderiv ℂ s τ I = I * fderiv ℂ s τ 1 := by
    rw [← smul_eq_mul, ← (fderiv ℂ s τ).map_smul, smul_eq_mul, mul_one]
  rw [hI]
  ring_nf
  rw [Complex.I_sq]; ring

private lemma wirtingerUBar_sum3 (c : Fin 3 → ℂ) {K : Fin 3 → ℂ → ℂ} {τ : ℂ}
    (hK : ∀ j, DifferentiableAt ℝ (K j) τ) :
    wirtingerUBar (fun w ↦ ∑ j, c j * K j w) τ = ∑ j, c j * wirtingerUBar (K j) τ := by
  simp only [Fin.sum_univ_three]
  have h := (((hK 0).hasFDerivAt.const_mul (c 0)).add ((hK 1).hasFDerivAt.const_mul (c 1))).add
    ((hK 2).hasFDerivAt.const_mul (c 2))
  unfold wirtingerUBar
  rw [show (fun w ↦ c 0 * K 0 w + c 1 * K 1 w + c 2 * K 2 w) =
    (fun y ↦ c 0 * K 0 y) + (fun y ↦ c 1 * K 1 y) + (fun y ↦ c 2 * K 2 y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma sqrtBranch_re_pos' {w : ℂ} (hw : 0 < w.re) : 0 < (sqrtBranch w).re := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  rw [LerchSums.sqrtBranch_eq_exp hw0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))).1
    simp [Complex.div_im, Complex.log_im]; linarith [Real.pi_pos]
  · have := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))).2
    simp [Complex.div_im, Complex.log_im]; linarith [Real.pi_pos]

private lemma sqrtBranch_conj {w : ℂ} (hw : 0 < w.re) :
    sqrtBranch (starRingEnd ℂ w) = starRingEnd ℂ (sqrtBranch w) :=
  LerchSums.sqrtBranch_eq_of_sq (by simpa using sqrtBranch_re_pos' hw)
    (by rw [← map_pow, LerchSums.sqrtBranch_sq])

private lemma sqrtBranch_negI_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (fun w ↦ sqrtBranch (-I * w)) τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hslit : -I * τ ∈ slitPlane := Or.inl (by simpa using hτ)
  have hd : DifferentiableAt ℂ (fun w ↦ cexp (log (-I * w) / 2)) τ :=
    (((differentiableAt_log hslit).comp τ (by fun_prop)).div_const 2).cexp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hτ] with w hw
  have hw' : 0 < w.im := hw
  have : -I * w ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  exact LerchSums.sqrtBranch_eq_exp this

end G7SAux


/-- **Lemma 5.8.5** (`p4:lem:g7S`). For `z ∈ ℍ`,
`g₇(-1/z) = -M₇ (-i z)^{3/2} g₇(z)`, where `(-i z)^{3/2} = (-i z) √(-i z)`. -/
theorem g7_S {z : ℂ} (hz : 0 < z.im) :
    g7 (-1 / z) =
      -((-I * z) * sqrtBranch (-I * z)) • (M7C *ᵥ g7 z) := by
  set τ : ℂ := -starRingEnd ℂ z with hτdef
  have hτ : 0 < τ.im := by simpa [hτdef] using hz
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hfτ : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hf : HasDerivAt (fun w : ℂ ↦ -1 / w) (1 / τ ^ 2) τ := by
    have := (hasDerivAt_inv hτ0).neg
    convert this using 1
    · funext w; simp [div_eq_mul_inv]
    · field_simp
  ext i
  have hE : (fun w ↦ H7 (-1 / w) i) =ᶠ[nhds τ]
      fun w ↦ sqrtBranch (-I * w) * ∑ j, M7C i j * H7 w j := by
    filter_upwards [hU.mem_nhds hτ] with w hw
    have := congrFun (H7_S hw) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this
    exact this
  have hsumd : DifferentiableAt ℝ (fun w ↦ ∑ j, M7C i j * H7 w j) τ := by
    simp only [Fin.sum_univ_three]
    exact (((H7_differentiableAt hτ 0).const_mul _).add
      ((H7_differentiableAt hτ 1).const_mul _)).add ((H7_differentiableAt hτ 2).const_mul _)
  have hsum := wirtingerUBar_sum3 (M7C i) (K := fun j w ↦ H7 w j)
    (fun j ↦ H7_differentiableAt hτ j)
  have key := SeventhOrder.wirtingerUBar_congr hE
  rw [wirtingerUBar_comp_holo (H := fun w ↦ H7 w i) hf (H7_differentiableAt hfτ i),
    wirtingerUBar_holo_mul (sqrtBranch_negI_differentiableAt hτ) hsumd, hsum,
    Fin.sum_univ_three, (G7_dbar hfτ i).2, (G7_dbar hτ 0).2, (G7_dbar hτ 1).2,
    (G7_dbar hτ 2).2] at key
  have hτim : τ.im = z.im := by simp [hτdef]
  have hct : -starRingEnd ℂ τ = z := by simp [hτdef]
  have hw1 : -starRingEnd ℂ (-1 / τ) = -1 / z := by
    rw [hτdef]; simp only [map_div₀, map_neg, map_one, Complex.conj_conj]; field_simp
  have hcj : starRingEnd ℂ (1 / τ ^ 2) = 1 / z ^ 2 := by
    rw [hτdef]; simp only [map_div₀, map_pow, map_neg, map_one, Complex.conj_conj]; ring
  have him : (-1 / τ).im = z.im / Complex.normSq z := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring, hτim, hτdef]
    simp
  have hX : 0 < 21 / (2 * z.im) := by positivity
  have hsqrt : Real.sqrt (21 / (2 * (z.im / Complex.normSq z))) =
      ‖z‖ * Real.sqrt (21 / (2 * z.im)) := by
    rw [show 21 / (2 * (z.im / Complex.normSq z)) = Complex.normSq z * (21 / (2 * z.im)) by
      field_simp, Real.sqrt_mul (Complex.normSq_nonneg z), Complex.norm_def]
  have hre : 0 < (-I * z).re := by simpa using hz
  have hsτ : sqrtBranch (-I * τ) = starRingEnd ℂ (sqrtBranch (-I * z)) := by
    rw [show -I * τ = starRingEnd ℂ (-I * z) by simp [hτdef]]
    exact sqrtBranch_conj hre
  rw [hcj, him, hsqrt, hw1, hct, hτim, hsτ] at key
  have hnorm : ((‖z‖ : ℝ) : ℂ) = sqrtBranch (-I * z) * starRingEnd ℂ (sqrtBranch (-I * z)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, LerchSums.sqrtBranch_sq]
    simp
  have hr0 : sqrtBranch (-I * z) ≠ 0 := LerchSums.sqrtBranch_ne_zero (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hcr0 : starRingEnd ℂ (sqrtBranch (-I * z)) ≠ 0 := by simpa using hr0
  have hsX : (Real.sqrt (21 / (2 * z.im)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hX).ne'
  have hr2 := LerchSums.sqrtBranch_sq (-I * z)
  push_cast at key
  rw [hnorm] at key
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_three]
  generalize g7 (-1 / z) i = G at key ⊢
  generalize g7 z 0 = g0 at key ⊢
  generalize g7 z 1 = g1 at key ⊢
  generalize g7 z 2 = g2 at key ⊢
  generalize sqrtBranch (-I * z) = r at key hr0 hcr0 hr2 ⊢
  generalize starRingEnd ℂ r = cr at key hcr0
  have hzr : z = I * r ^ 2 := by linear_combination (-I) * hr2 + z * Complex.I_sq
  subst hzr
  field_simp at key ⊢
  linear_combination -key

/-! ### Row 5.8.8: Zwegers Corollary 4.6 — non-modularity of `F₇` (`p4:thm:46`) -/

section NonModAux1

private lemma sqrtBranch_continuousAt {w : ℂ} (hw : 0 < w.re) : ContinuousAt sqrtBranch w := by
  have hslit : w ∈ slitPlane := Or.inl hw
  have hd : ContinuousAt (fun v ↦ cexp (Complex.log v / 2)) w :=
    ((continuousAt_clog hslit).div_const 2).cexp
  refine hd.congr ?_
  have hU : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hU.mem_nhds hw] with v hv
  have hv' : 0 < v.re := hv
  exact (LerchSums.sqrtBranch_eq_exp (fun h ↦ by rw [h] at hv'; simp at hv')).symm

private lemma re_inv_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  rw [one_div, Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.2 hw0)

private lemma re_ne_zero_of_sq {g : ℂ} (h : 0 < (g ^ 2).re) : g.re ≠ 0 := by
  intro h0
  have : (g ^ 2).re = g.re ^ 2 - g.im ^ 2 := by simp [pow_two]
  rw [this, h0] at h; nlinarith [sq_nonneg g.im]

private lemma sqrt_ratio_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    0 < (sqrtBranch (u + v) / (sqrtBranch u * sqrtBranch v)).re := by
  set U : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * (u - 1) with hU
  set V : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * (v - 1) with hV
  have hUre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (U t).re := fun t ht ↦ by
    simp only [hU, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, Complex.sub_im, Complex.one_im]
    rw [show 1 + t * (u.re - 1) = (1 - t) + t * u.re by ring]
    rcases lt_or_eq_of_le ht.2 with h | h
    · have := mul_nonneg ht.1 hu.le; linarith
    · rw [h]; linarith
  have hVre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (V t).re := fun t ht ↦ by
    simp only [hV, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, Complex.sub_im, Complex.one_im]
    rw [show 1 + t * (v.re - 1) = (1 - t) + t * v.re by ring]
    rcases lt_or_eq_of_le ht.2 with h | h
    · have := mul_nonneg ht.1 hv.le; linarith
    · rw [h]; linarith
  set g : ℝ → ℂ := fun t ↦ sqrtBranch (U t + V t) / (sqrtBranch (U t) * sqrtBranch (V t))
    with hg
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (g t).re ≠ 0 := by
    intro t ht
    apply re_ne_zero_of_sq
    have hu0 : U t ≠ 0 := fun h ↦ by have := hUre t ht; rw [h] at this; simp at this
    have hv0 : V t ≠ 0 := fun h ↦ by have := hVre t ht; rw [h] at this; simp at this
    have hsq : g t ^ 2 = 1 / U t + 1 / V t := by
      simp only [hg, div_pow, mul_pow, LerchSums.sqrtBranch_sq]; field_simp; ring
    rw [hsq, Complex.add_re]
    exact add_pos (re_inv_pos (hUre t ht)) (re_inv_pos (hVre t ht))
  have hcont : ContinuousOn (fun t ↦ (g t).re) (Set.Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    intro t ht
    have hUV : 0 < (U t + V t).re := by rw [Complex.add_re]; linarith [hUre t ht, hVre t ht]
    have c1 : ContinuousAt (fun t : ℝ ↦ sqrtBranch (U t + V t)) t :=
      (sqrtBranch_continuousAt hUV).comp (f := fun t : ℝ ↦ U t + V t)
        (by simp only [hU, hV]; fun_prop)
    have c2 : ContinuousAt (fun t : ℝ ↦ sqrtBranch (U t)) t :=
      (sqrtBranch_continuousAt (hUre t ht)).comp (f := U) (by simp only [hU]; fun_prop)
    have c3 : ContinuousAt (fun t : ℝ ↦ sqrtBranch (V t)) t :=
      (sqrtBranch_continuousAt (hVre t ht)).comp (f := V) (by simp only [hV]; fun_prop)
    have hd : sqrtBranch (U t) * sqrtBranch (V t) ≠ 0 := mul_ne_zero
      (LerchSums.sqrtBranch_ne_zero fun h ↦ by have := hUre t ht; rw [h] at this; simp at this)
      (LerchSums.sqrtBranch_ne_zero fun h ↦ by have := hVre t ht; rw [h] at this; simp at this)
    exact (c1.div (c2.mul c3) hd).continuousWithinAt
  have h0 : 0 < (g 0).re := by
    have e1 : sqrtBranch 1 = 1 := LerchSums.sqrtBranch_eq_of_sq (by simp) (by simp)
    have e2 : sqrtBranch 2 = (Real.sqrt 2 : ℂ) :=
      LerchSums.sqrtBranch_eq_of_sq (by simp)
        (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp)
    simp only [hg, hU, hV, Complex.ofReal_zero, zero_mul, add_zero]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, e1, e2]; simp
  have h1 : g 1 = sqrtBranch (u + v) / (sqrtBranch u * sqrtBranch v) := by
    simp only [hg, hU, hV, Complex.ofReal_one, one_mul]; ring_nf
  rw [← h1]
  by_contra hneg
  rw [not_lt] at hneg
  have hlt : (g 1).re < 0 := lt_of_le_of_ne hneg (hne 1 ⟨by norm_num, le_rfl⟩)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one) hcont ⟨hlt.le, h0.le⟩
  exact hne t ht hzero

private lemma sqrt_inv_add {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    sqrtBranch (1 / u + 1 / v) = sqrtBranch (u + v) / (sqrtBranch u * sqrtBranch v) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hu; simp at hu
  have hv0 : v ≠ 0 := fun h ↦ by rw [h] at hv; simp at hv
  refine LerchSums.sqrtBranch_eq_of_sq (sqrt_ratio_re_pos hu hv) ?_
  rw [div_pow, mul_pow, LerchSums.sqrtBranch_sq, LerchSums.sqrtBranch_sq, LerchSums.sqrtBranch_sq]
  field_simp; ring

end NonModAux1

section NonModAux2

open MeasureTheory Filter Topology

/-- Real derivative of `t ↦ Φ(p + i t)`. -/
private lemma hasDerivAt_vert {Φ f : ℂ → ℂ} (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z)
    {p : ℂ} {t : ℝ} (ht : 0 < (p + I * (t : ℂ)).im) :
    HasDerivAt (fun s : ℝ ↦ Φ (p + I * (s : ℂ))) (f (p + I * (t : ℂ)) * I) t := by
  have h1 : HasDerivAt (fun w : ℂ ↦ p + I * w) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul I).const_add p
  have h2 := (hΦ _ ht).comp (t : ℂ) h1
  exact h2.comp_ofReal

/-- Real derivative of `t ↦ Φ(t + i u)`. -/
private lemma hasDerivAt_horiz {Φ f : ℂ → ℂ} (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z)
    {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Φ ((s : ℂ) + I * (u : ℂ))) (f ((t : ℂ) + I * (u : ℂ))) t := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w + I * (u : ℂ)) 1 (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).add_const (I * (u : ℂ))
  have h2 := (hΦ _ (by simpa using hu)).comp (t : ℂ) h1
  simpa using h2.comp_ofReal

/-- FTC along a vertical ray. -/
private lemma tendsto_vert {Φ f : ℂ → ℂ} (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im}) {p : ℂ} {a : ℝ} (hpa : 0 < p.im + a)
    (hint : IntegrableOn (fun t : ℝ ↦ f (p + I * (t : ℂ))) (Set.Ioi a)) :
    Tendsto (fun T : ℝ ↦ Φ (p + I * (T : ℂ))) atTop
      (𝓝 (Φ (p + I * (a : ℂ)) + ∫ t in Set.Ioi a, f (p + I * (t : ℂ)) * I)) := by
  have hmem : ∀ t : ℝ, a ≤ t → 0 < (p + I * (t : ℂ)).im := fun t ht ↦ by simp; linarith
  have hI : IntegrableOn (fun t : ℝ ↦ f (p + I * (t : ℂ)) * I) (Set.Ioi a) := hint.mul_const I
  have hlim : Tendsto (fun T : ℝ ↦ ∫ t in a..T, f (p + I * (t : ℂ)) * I) atTop
      (𝓝 (∫ t in Set.Ioi a, f (p + I * (t : ℂ)) * I)) :=
    intervalIntegral_tendsto_integral_Ioi a hI tendsto_id
  have heq : ∀ᶠ T in atTop, Φ (p + I * (a : ℂ)) + ∫ t in a..T, f (p + I * (t : ℂ)) * I =
      Φ (p + I * (T : ℂ)) := by
    filter_upwards [eventually_ge_atTop a] with T hT
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ Φ (p + I * (s : ℂ)))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact hasDerivAt_vert hΦ (hmem t ht.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (hI.mono_set Set.Ioc_subset_Ioi_self)
  exact (tendsto_const_nhds.add hlim).congr' heq

/-- The horizontal-segment bound. -/
private lemma norm_horiz_le {Φ f : ℂ → ℂ} (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z)
    {u : ℝ} (hu : 0 < u) (ξ B : ℝ)
    (hB : ∀ t ∈ Set.uIcc 0 ξ, ‖f ((t : ℂ) + I * (u : ℂ))‖ ≤ B) :
    ‖Φ ((ξ : ℂ) + I * (u : ℂ)) - Φ (I * (u : ℂ))‖ ≤ B * |ξ| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Φ ((s : ℂ) + I * (u : ℂ)))
    (fun t _ ↦ (hasDerivAt_horiz hΦ hu t).hasDerivWithinAt) hB (convex_uIcc 0 ξ)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- The limit at the lower end of the imaginary axis. -/
private lemma tendsto_axis_zero {Φ f : ℂ → ℂ} (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z)
    {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hint : IntegrableOn (fun t : ℝ ↦ f (I * (t : ℂ))) (Set.Ioc 0 u₀)) :
    Tendsto (fun u : ℝ ↦ Φ (I * (u : ℂ))) (𝓝[>] 0)
      (𝓝 (Φ (I * (u₀ : ℂ)) - ∫ t in (0 : ℝ)..u₀, f (I * (t : ℂ)) * I)) := by
  have hint' : IntegrableOn (fun t : ℝ ↦ f (I * (t : ℂ)) * I) (Set.uIcc 0 u₀) := by
    rw [Set.uIcc_of_le hu₀.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint.mul_const I
  have hc := intervalIntegral.continuousOn_primitive_interval_left hint'
  rw [Set.uIcc_of_le hu₀.le] at hc
  have hc0 := (hc 0 ⟨le_rfl, hu₀.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hu₀)
  have hlim : Tendsto (fun u : ℝ ↦ Φ (I * (u₀ : ℂ)) - ∫ t in u..u₀, f (I * (t : ℂ)) * I)
      (𝓝[>] 0) (𝓝 (Φ (I * (u₀ : ℂ)) - ∫ t in (0 : ℝ)..u₀, f (I * (t : ℂ)) * I)) :=
    tendsto_const_nhds.sub hc0.tendsto
  have hv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ Φ (I * (s : ℂ))) (f (I * (t : ℂ)) * I) t := by
    intro t ht
    have h := hasDerivAt_vert hΦ (p := 0) (t := t) (by simpa using ht)
    simpa only [zero_add] using h
  have hI : IntegrableOn (fun t : ℝ ↦ f (I * (t : ℂ)) * I) (Set.Ioc 0 u₀) := hint.mul_const I
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ Φ (I * (s : ℂ)))]
  · ring
  · intro t ht
    rw [Set.uIcc_of_le hu.2.le] at ht
    exact hv t (by linarith [hu.1, ht.1])
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2.le).2
      (hI.mono_set (Set.Ioc_subset_Ioc_left hu.1.le))

end NonModAux2

section NonModAux3

open MeasureTheory Filter Topology

private lemma uhp_isOpen : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma g7_holo (j : Fin 3) : DifferentiableOn ℂ (fun z ↦ g7 z j) {z : ℂ | 0 < z.im} := by
  have hθ : ∀ a b : ℝ, DifferentiableOn ℂ (fun z : ℂ ↦ unaryTheta a b (21 * z))
      {z : ℂ | 0 < z.im} := fun a b ↦
    (LerchSums.unaryTheta_differentiableOn a b).comp (by fun_prop)
      (fun z hz ↦ by show 0 < ((21 : ℂ) * z).im; simp; exact hz)
  fin_cases j <;>
    exact ((hθ _ _).const_mul _).add ((hθ _ _).const_mul _)

/-- The integrand `g₇(z)_j / √(-i(z + s))`. -/
private noncomputable def phi7 (s : ℂ) (j : Fin 3) (z : ℂ) : ℂ :=
  g7 z j / sqrtBranch (-I * (z + s))

private lemma negI_re_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-I * w).re := by simpa using hw

private lemma phi7_holo {s : ℂ} (hs : 0 < s.im) (j : Fin 3) :
    DifferentiableOn ℂ (phi7 s j) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hzs : 0 < (z + s).im := by simp; linarith
  have hsq : DifferentiableAt ℂ (fun w ↦ sqrtBranch (-I * (w + s))) z :=
    DifferentiableAt.comp (g := fun w ↦ sqrtBranch (-I * w)) (f := fun w ↦ w + s) z
      (sqrtBranch_negI_differentiableAt hzs) (by fun_prop)
  have hne : sqrtBranch (-I * (z + s)) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero fun h ↦ by have := negI_re_pos hzs; rw [h] at this; simp at this
  exact (((g7_holo j).differentiableAt (uhp_isOpen.mem_nhds hz)).div hsq hne).differentiableWithinAt

private lemma norm_sqrtBranch_ge {w : ℂ} (hw : 0 < w.re) : Real.sqrt w.re ≤ ‖sqrtBranch w‖ := by
  have h : ‖sqrtBranch w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, LerchSums.sqrtBranch_sq]
  rw [← Real.sqrt_sq (norm_nonneg (sqrtBranch w)), h]
  exact Real.sqrt_le_sqrt (Complex.re_le_norm w)

private lemma phi7_norm_le {s : ℂ} (hs : 0 < s.im) (j : Fin 3) {z : ℂ} (hz : 0 < z.im) :
    ‖phi7 s j z‖ ≤ ‖g7 z j‖ / Real.sqrt s.im := by
  have hzs : 0 < (z + s).im := by simp; linarith
  have h1 := norm_sqrtBranch_ge (negI_re_pos hzs)
  have h2 : Real.sqrt s.im ≤ Real.sqrt (-I * (z + s)).re :=
    Real.sqrt_le_sqrt (by simp; linarith)
  have h3 : 0 < Real.sqrt s.im := Real.sqrt_pos.2 hs
  unfold phi7
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) h3 (h2.trans h1)

private lemma exists_primitive {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    ∃ Φ : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (f z) z := by
  obtain ⟨Φ, hΦ, hd, -⟩ := upperHalfPlane_hasPrimitive hf
  refine ⟨Φ, fun z hz ↦ ?_⟩
  have := (hΦ.differentiableAt (uhp_isOpen.mem_nhds hz)).hasDerivAt
  rwa [hd z hz] at this

private lemma M7_entry_le (j k : Fin 3) : ‖M7C j k‖ ≤ 1 := by
  have h7 : (2 : ℝ) ≤ Real.sqrt 7 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hc : 2 / Real.sqrt 7 ≤ 1 := by rw [div_le_one (by positivity)]; exact h7
  have hc0 : 0 ≤ 2 / Real.sqrt 7 := by positivity
  have hb : ∀ x : ℝ, |2 / Real.sqrt 7 * Real.sin x| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_of_nonneg hc0]
    calc 2 / Real.sqrt 7 * |Real.sin x| ≤ 2 / Real.sqrt 7 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) hc0
      _ ≤ 1 := by linarith
  simp only [M7C, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
  fin_cases j <;> fin_cases k <;>
    simp only [M7, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, mul_neg, abs_neg] <;> exact hb _

private lemma norm_mulVec_le (v : Fin 3 → ℂ) (j : Fin 3) {B : ℝ} (hB : ∀ k, ‖v k‖ ≤ B) :
    ‖(M7C *ᵥ v) j‖ ≤ 3 * B := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e : ∀ k, ‖M7C j k * v k‖ ≤ B := fun k ↦ by
    rw [norm_mul]
    calc ‖M7C j k‖ * ‖v k‖ ≤ 1 * B :=
          mul_le_mul (M7_entry_le j k) (hB k) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  calc _ ≤ ‖M7C j 0 * v 0‖ + ‖M7C j 1 * v 1‖ + ‖M7C j 2 * v 2‖ := norm_add₃_le
    _ ≤ B + B + B := by linarith [e 0, e 1, e 2]
    _ = 3 * B := by ring

/-- The bound for `g₇` near `0` inside the cone `|Re ζ| ≤ K Im ζ`. -/
private lemma g7_cone_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : ℝ, ∀ ζ : ℂ, 0 < ζ.im → |ζ.re| ≤ K * ζ.im → ζ.im ≤ 1 / (1 + K ^ 2) →
      ∀ j : Fin 3, ‖g7 ζ j‖ ≤ D * Real.sqrt ζ.im := by
  obtain ⟨C, hC⟩ := g7_decay
  set κ : ℝ := π * (1 / 84 : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨6 * |C| * (1 + K ^ 2) ^ 2 / κ ^ 2, fun ζ hu hcone hsmall j ↦ ?_⟩
  set u := ζ.im with hudef
  have hK1 : 0 < 1 + K ^ 2 := by positivity
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [hudef] at hu
  set z : ℂ := -1 / ζ with hzdef
  have hns : Complex.normSq ζ ≤ (1 + K ^ 2) * u ^ 2 := by
    rw [Complex.normSq_apply]
    have : ζ.re * ζ.re ≤ (K * u) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcone 2
    nlinarith
  have hns0 : 0 < Complex.normSq ζ := Complex.normSq_pos.2 hζ0
  have hzim : z.im = u / Complex.normSq ζ := by
    rw [hzdef, show (-1 / ζ).im = ζ.im / Complex.normSq ζ by simp [Complex.div_im]; ring]
  have hzim_ge : 1 / ((1 + K ^ 2) * u) ≤ z.im := by
    rw [hzim, div_le_div_iff₀ (by positivity) hns0]; nlinarith
  have hz1 : 1 ≤ z.im := by
    refine le_trans ?_ hzim_ge
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (1 + K ^ 2) * u ≤ (1 + K ^ 2) * (1 / (1 + K ^ 2)) := by gcongr
      _ = 1 := by field_simp
  have hz : 0 < z.im := by linarith
  have hS := congrFun (g7_S hz) j
  have hζz : -1 / z = ζ := by rw [hzdef]; field_simp
  rw [hζz] at hS
  rw [hS]
  have hnz : ‖z‖ ≤ 1 / u := by
    rw [hzdef, norm_div, norm_neg, norm_one]
    exact div_le_div_of_nonneg_left zero_le_one hu
      (by rw [hudef]; exact Complex.abs_im_le_norm ζ |>.trans' (le_abs_self _))
  have hsq : ‖sqrtBranch (-I * z)‖ = Real.sqrt ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (sqrtBranch (-I * z))), ← norm_pow, LerchSums.sqrtBranch_sq]
    simp
  have hdec : ∀ k, ‖g7 z k‖ ≤ |C| * Real.exp (-κ * z.im) := fun k ↦ by
    have := hC z hz1 k
    refine this.trans (mul_le_mul (le_abs_self C) (le_of_eq (by rw [hκ]; ring_nf))
      (Real.exp_pos _).le (abs_nonneg _))
  have hexp : Real.exp (-κ * z.im) ≤ 2 * ((1 + K ^ 2) * u) ^ 2 / κ ^ 2 := by
    set x := κ * z.im with hxdef
    have hx : κ / ((1 + K ^ 2) * u) ≤ x := by
      rw [show κ / ((1 + K ^ 2) * u) = κ * (1 / ((1 + K ^ 2) * u)) by ring, hxdef]
      exact mul_le_mul_of_nonneg_left hzim_ge hκ0.le
    have hx0 : 0 < κ / ((1 + K ^ 2) * u) := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x)
    have hxpos : 0 < x := by linarith
    have h1 : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      rw [inv_div]; nlinarith [sq_nonneg x]
    have h2 : 2 / x ^ 2 ≤ 2 / (κ / ((1 + K ^ 2) * u)) ^ 2 := by
      gcongr
    calc Real.exp (-κ * z.im) = Real.exp (-x) := by rw [hxdef, neg_mul]
      _ ≤ 2 / (κ / ((1 + K ^ 2) * u)) ^ 2 := h1.trans h2
      _ = 2 * ((1 + K ^ 2) * u) ^ 2 / κ ^ 2 := by field_simp
  have hMv := norm_mulVec_le (g7 z) j hdec
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, norm_mul, norm_mul, hsq]
  simp only [norm_neg, Complex.norm_I, one_mul]
  have hzn0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hsz : Real.sqrt ‖z‖ ≤ Real.sqrt (1 / u) := Real.sqrt_le_sqrt hnz
  have hsu : Real.sqrt (1 / u) * u = Real.sqrt u := by
    rw [Real.sqrt_div' _ hu.le, Real.sqrt_one]; field_simp
    rw [Real.sq_sqrt hu.le]
  calc ‖z‖ * Real.sqrt ‖z‖ * ‖(M7C *ᵥ g7 z) j‖
      ≤ (1 / u) * Real.sqrt (1 / u) * (3 * (|C| * (2 * ((1 + K ^ 2) * u) ^ 2 / κ ^ 2))) := by
        gcongr
        exact hMv.trans (by gcongr)
    _ = 6 * |C| * (1 + K ^ 2) ^ 2 / κ ^ 2 * (Real.sqrt (1 / u) * u) := by
        field_simp; ring
    _ = _ := by rw [hsu]

end NonModAux3

section NonModAux4

open MeasureTheory Filter Topology

private lemma integrableOn_ray {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.im}) {B κ : ℝ}
    (hκ : 0 < κ) (hB : ∀ z : ℂ, 1 ≤ z.im → ‖f z‖ ≤ B * Real.exp (-κ * z.im)) {p : ℂ} {a : ℝ}
    (hpa : 0 < p.im + a) : IntegrableOn (fun t : ℝ ↦ f (p + I * (t : ℂ))) (Set.Ioi a) := by
  set T₁ := max a (1 - p.im) with hT₁
  have hc : ContinuousOn (fun t : ℝ ↦ f (p + I * (t : ℂ))) (Set.Ici a) :=
    hf.comp (by fun_prop) fun t ht ↦ by
      show 0 < (p + I * (t : ℂ)).im; simp; linarith [ht.out]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left a (1 - p.im))]
  refine IntegrableOn.union ?_ ?_
  · exact ((hc.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hint : IntegrableOn (fun t : ℝ ↦ |B| * Real.exp (-κ * p.im) * Real.exp (-κ * t))
        (Set.Ioi T₁) := (exp_neg_integrableOn_Ioi T₁ hκ).const_mul _
    refine hint.mono' ?_ ?_
    · exact (hc.mono fun t ht ↦ (le_max_left a _).trans (le_of_lt ht)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht' : T₁ < t := ht
      have h1 : 1 ≤ (p + I * (t : ℂ)).im := by
        simp; linarith [le_max_right a (1 - p.im)]
      refine (hB _ h1).trans ?_
      have : (p + I * (t : ℂ)).im = p.im + t := by simp
      rw [this, show -κ * (p.im + t) = -κ * p.im + -κ * t by ring, Real.exp_add, ← mul_assoc]
      gcongr; exact le_abs_self B

private lemma phi7_decay {s : ℂ} (hs : 0 < s.im) :
    ∃ B : ℝ, ∀ j : Fin 3, ∀ z : ℂ, 1 ≤ z.im →
      ‖phi7 s j z‖ ≤ B * Real.exp (-(π * (1 / 84 : ℝ)) * z.im) := by
  obtain ⟨C, hC⟩ := g7_decay
  refine ⟨|C| / Real.sqrt s.im, fun j z hz ↦ ?_⟩
  refine (phi7_norm_le hs j (by linarith)).trans ?_
  have h := (hC z hz j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  convert h using 2; ring

/-- The period integral at `s` in terms of a primitive. -/
private lemma G7_eq_primitive {s : ℂ} (hs : 0 < s.im) (j : Fin 3) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (phi7 s j z) z) :
    ∃ L : ℂ, Tendsto (fun T : ℝ ↦ Φ (-starRingEnd ℂ s + I * (T : ℂ))) atTop (𝓝 L) ∧
      G7 s j = I * (Real.sqrt 21 : ℂ) * (L - Φ (-starRingEnd ℂ s)) := by
  obtain ⟨B, hB⟩ := phi7_decay hs
  have hp : 0 < (-starRingEnd ℂ s).im + 0 := by simpa using hs
  have hint := integrableOn_ray (phi7_holo hs j).continuousOn (by positivity) (hB j) hp
  have hlim := tendsto_vert hΦ (phi7_holo hs j).continuousOn hp hint
  refine ⟨_, hlim, ?_⟩
  rw [G7_period hs j]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, add_sub_cancel_left]
  rfl

/-- The two limits of a primitive along the imaginary axis. -/
private lemma axis_primitive {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (phi7 τ j z) z) :
    ∃ Linf L0 : ℂ, Tendsto (fun T : ℝ ↦ Φ (I * (T : ℂ))) atTop (𝓝 Linf) ∧
      Tendsto (fun u : ℝ ↦ Φ (I * (u : ℂ))) (𝓝[>] 0) (𝓝 L0) ∧
      ∫ t in Set.Ioi (0 : ℝ), phi7 τ j (I * (t : ℂ)) * I = Linf - L0 := by
  obtain ⟨B, hB⟩ := phi7_decay hτ
  obtain ⟨D, hD⟩ := g7_cone_bound 0 le_rfl
  have hcont := (phi7_holo hτ j).continuousOn
  -- upper part
  have hp : 0 < (0 : ℂ).im + 1 := by simp
  have hint1 := integrableOn_ray hcont (by positivity) (hB j) hp
  have hlim1 := tendsto_vert hΦ hcont hp hint1
  simp only [zero_add] at hint1 hlim1
  -- lower part
  have hint0 : IntegrableOn (fun t : ℝ ↦ phi7 τ j (I * (t : ℂ))) (Set.Ioc 0 1) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ D / Real.sqrt τ.im) (Set.Ioc 0 1) :=
      integrableOn_const (by simp)
    refine hconst.mono' ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ ↦ phi7 τ j (I * (t : ℂ))) (Set.Ioc 0 1) :=
        hcont.comp (f := fun t : ℝ ↦ I * (t : ℂ)) (by fun_prop) fun t ht ↦ by
          show 0 < (I * (t : ℂ)).im; simpa using ht.1
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : 0 < (I * (t : ℂ)).im := by simpa using ht.1
      refine (phi7_norm_le hτ j ht0).trans ?_
      have hb := hD (I * (t : ℂ)) ht0 (by simp) (by simpa using ht.2) j
      have hs1 : Real.sqrt (I * (t : ℂ)).im ≤ 1 := by
        rw [Real.sqrt_le_one]; simpa using ht.2
      have hD0 : 0 ≤ D := by
        have := (norm_nonneg _).trans hb
        exact nonneg_of_mul_nonneg_left this (Real.sqrt_pos.2 ht0)
      refine div_le_div_of_nonneg_right (hb.trans ?_) (Real.sqrt_nonneg _)
      calc D * Real.sqrt (I * (t : ℂ)).im ≤ D * 1 := mul_le_mul_of_nonneg_left hs1 hD0
        _ = D := mul_one D
  have hlim0 := tendsto_axis_zero hΦ one_pos hint0
  simp only [Complex.ofReal_one, mul_one] at hlim0 hlim1
  refine ⟨_, _, hlim1, hlim0, ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint0.mul_const I)
      (hint1.mul_const I), ← intervalIntegral.integral_of_le zero_le_one]
  ring

end NonModAux4

section NonModAux5

open MeasureTheory Filter Topology

private lemma tendsto_exp_neg_add (κ c : ℝ) (hκ : 0 < κ) :
    Tendsto (fun T : ℝ ↦ Real.exp (-κ * (c + T))) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ ↦ κ * (c + T)) atTop atTop :=
    (tendsto_atTop_add_const_left _ c tendsto_id).const_mul_atTop hκ
  have h' : Tendsto (fun T : ℝ ↦ -κ * (c + T)) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp h).congr fun T ↦ ?_
    simp only [Function.comp]; ring
  exact Real.tendsto_exp_atBot.comp h'

/-- A ray from `p` and the imaginary axis have the same limit at `i∞`. -/
private lemma ray_axis_same {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (phi7 τ j z) z) {p : ℂ} (hp : 0 < p.im) {Linf : ℂ}
    (hLinf : Tendsto (fun T : ℝ ↦ Φ (I * (T : ℂ))) atTop (𝓝 Linf)) :
    Tendsto (fun T : ℝ ↦ Φ (p + I * (T : ℂ))) atTop (𝓝 Linf) := by
  obtain ⟨B, hB⟩ := phi7_decay hτ
  set κ : ℝ := π * (1 / 84 : ℝ)
  have hκ : 0 < κ := by positivity
  have h1 : Tendsto (fun T : ℝ ↦ Φ (I * ((p.im + T : ℝ) : ℂ))) atTop (𝓝 Linf) :=
    hLinf.comp (tendsto_atTop_add_const_left _ p.im tendsto_id)
  have h2 : Tendsto (fun T : ℝ ↦ Φ (((p.re : ℝ) : ℂ) + I * ((p.im + T : ℝ) : ℂ)) -
      Φ (I * ((p.im + T : ℝ) : ℂ))) atTop (𝓝 0) := by
    have hb : Tendsto (fun T : ℝ ↦ |B| * Real.exp (-κ * (p.im + T)) * |p.re|) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_add κ p.im hκ).const_mul |B|).mul_const |p.re|
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine norm_horiz_le hΦ (by linarith) _ _ fun t _ ↦ ?_
    have hz : 1 ≤ ((t : ℂ) + I * ((p.im + T : ℝ) : ℂ)).im := by simp; linarith
    refine (hB j _ hz).trans ?_
    have : ((t : ℂ) + I * ((p.im + T : ℝ) : ℂ)).im = p.im + T := by simp
    rw [this]; gcongr; exact le_abs_self B
  have h3 := h1.add h2
  simp only [add_zero, add_sub_cancel] at h3
  refine h3.congr fun T ↦ ?_
  congr 1; apply Complex.ext <;> simp

/-- The cone limit: `Φ(-1/(w + iT)) → L₀` as `T → ∞`. -/
private lemma cone_limit {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (phi7 τ j z) z) {L0 : ℂ}
    (hL0 : Tendsto (fun u : ℝ ↦ Φ (I * (u : ℂ))) (𝓝[>] 0) (𝓝 L0)) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun T : ℝ ↦ Φ (-1 / (w + I * (T : ℂ)))) atTop (𝓝 L0) := by
  set K : ℝ := |w.re| / w.im with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨D, hD⟩ := g7_cone_bound K hK0
  set W : ℝ → ℂ := fun T ↦ w + I * (T : ℂ) with hWdef
  have hWim : ∀ T : ℝ, (W T).im = w.im + T := fun T ↦ by simp [hWdef]
  have hWre : ∀ T : ℝ, (W T).re = w.re := fun T ↦ by simp [hWdef]
  set re : ℝ → ℝ := fun T ↦ (-1 / W T).re with hredef
  set u : ℝ → ℝ := fun T ↦ (-1 / W T).im with hudef
  have hWne : ∀ T : ℝ, 0 ≤ T → W T ≠ 0 := fun T hT h ↦ by
    have := hWim T; rw [h] at this; simp at this; linarith
  have hN : ∀ T : ℝ, 0 ≤ T → 0 < Complex.normSq (W T) := fun T hT ↦
    Complex.normSq_pos.2 (hWne T hT)
  have hre : ∀ T, re T = -w.re / Complex.normSq (W T) := fun T ↦ by
    simp only [hredef, Complex.div_re, hWre]; simp
  have hu : ∀ T, u T = (w.im + T) / Complex.normSq (W T) := fun T ↦ by
    simp only [hudef, Complex.div_im, hWim]; simp; ring
  have hupos : ∀ T, 0 ≤ T → 0 < u T := fun T hT ↦ by
    rw [hu]; exact div_pos (by linarith) (hN T hT)
  have hcone : ∀ T, 0 ≤ T → |re T| ≤ K * u T := fun T hT ↦ by
    rw [hre, hu, abs_div, abs_neg, abs_of_pos (hN T hT), hK, div_mul_div_comm,
      div_le_div_iff₀ (hN T hT) (mul_pos hw (hN T hT))]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg w.re) (hN T hT).le) hT]
  have hule : ∀ T, 0 ≤ T → u T ≤ 1 / (w.im + T) := fun T hT ↦ by
    rw [hu, div_le_div_iff₀ (hN T hT) (by linarith), one_mul]
    rw [Complex.normSq_apply, hWre, hWim]; nlinarith [mul_self_nonneg w.re]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hb : Tendsto (fun T : ℝ ↦ 1 / (w.im + T)) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ w.im tendsto_id)).congr
        fun T ↦ by simp [one_div]
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [eventually_ge_atTop 0] with T hT using (hupos T hT).le
    · filter_upwards [eventually_ge_atTop 0] with T hT using hule T hT
  have hu0' : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, by
      filter_upwards [eventually_ge_atTop 0] with T hT using hupos T hT⟩
  have h1 : Tendsto (fun T ↦ Φ (I * ((u T : ℝ) : ℂ))) atTop (𝓝 L0) := hL0.comp hu0'
  have hsmall : ∀ᶠ T in atTop, u T ≤ 1 / (1 + K ^ 2) :=
    (hu0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (1 + K ^ 2)))).mono
      fun T h ↦ h.le
  have h2 : Tendsto (fun T ↦ Φ (((re T : ℝ) : ℂ) + I * ((u T : ℝ) : ℂ)) -
      Φ (I * ((u T : ℝ) : ℂ))) atTop (𝓝 0) := by
    have hb : Tendsto (fun T ↦ D / Real.sqrt τ.im * Real.sqrt (u T) * (K * u T)) atTop (𝓝 0) := by
      have hs : Tendsto (fun T ↦ Real.sqrt (u T)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hu0
        rw [Real.sqrt_zero] at this; exact this
      simpa using ((hs.const_mul (D / Real.sqrt τ.im)).mul (hu0.const_mul K))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 0, hsmall] with T hT hTs
    have := norm_horiz_le hΦ (hupos T hT) (re T) (D / Real.sqrt τ.im * Real.sqrt (u T))
      fun t ht ↦ by
        have htre : |t| ≤ |re T| := by
          rcases le_total 0 (re T) with h | h
          · rw [Set.uIcc_of_le h] at ht
            rw [abs_of_nonneg ht.1, abs_of_nonneg h]; exact ht.2
          · rw [Set.uIcc_of_ge h] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
        have hz : 0 < ((t : ℂ) + I * ((u T : ℝ) : ℂ)).im := by simpa using hupos T hT
        refine (phi7_norm_le hτ j hz).trans ?_
        have hb := hD _ hz (by simpa using htre.trans (hcone T hT)) (by simpa using hTs) j
        rw [div_mul_eq_mul_div, mul_comm D]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        simpa [mul_comm] using hb
    refine this.trans ?_
    have hD0 : 0 ≤ D / Real.sqrt τ.im * Real.sqrt (u T) := by
      have hz : 0 < (I * ((u T : ℝ) : ℂ)).im := by simpa using hupos T hT
      have hb := hD _ hz (by simp; exact mul_nonneg hK0 (hupos T hT).le) (by simpa using hTs) j
      have := (norm_nonneg _).trans hb
      have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left this (Real.sqrt_pos.2 hz)
      positivity
    exact mul_le_mul_of_nonneg_left (hcone T hT) hD0
  have h3 := h1.add h2
  simp only [add_zero, add_sub_cancel] at h3
  refine h3.congr fun T ↦ ?_
  congr 1; apply Complex.ext <;> simp [hredef, hudef, hWdef]

end NonModAux5

section NonModAux6

open MeasureTheory Filter Topology

private lemma phi7_S {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) {ζ : ℂ} (hζ : 0 < ζ.im) :
    phi7 (-1 / τ) j (-1 / ζ) * (1 / ζ ^ 2) =
      sqrtBranch (-I * τ) * ∑ k, M7C j k * phi7 τ k ζ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h] at hζ; simp at hζ
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hS := congrFun (g7_S hζ) j
  have hζτ : 0 < (ζ + τ).im := by simp; linarith
  unfold phi7
  have harg : -I * (-1 / ζ + -1 / τ) = 1 / (-I * ζ) + 1 / (-I * τ) := by
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [harg, sqrt_inv_add (negI_re_pos hζ) (negI_re_pos hτ),
    show -I * ζ + -I * τ = -I * (ζ + τ) by ring, hS]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have ha := LerchSums.sqrtBranch_sq (-I * ζ)
  have hane : sqrtBranch (-I * ζ) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero fun h ↦ by have := negI_re_pos hζ; rw [h] at this; simp at this
  have hbne : sqrtBranch (-I * τ) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero fun h ↦ by have := negI_re_pos hτ; rw [h] at this; simp at this
  have hsne : sqrtBranch (-I * (ζ + τ)) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero fun h ↦ by have := negI_re_pos hζτ; rw [h] at this; simp at this
  generalize sqrtBranch (-I * ζ) = a at ha hane ⊢
  generalize sqrtBranch (-I * τ) = b at hbne ⊢
  generalize sqrtBranch (-I * (ζ + τ)) = s at hsne ⊢
  field_simp
  generalize M7C j 0 * g7 ζ 0 + M7C j 1 * g7 ζ 1 + M7C j 2 * g7 ζ 2 = X
  linear_combination (I * X) * ha + (-ζ * X) * Complex.I_sq

end NonModAux6

section NonModAux7

open MeasureTheory Filter Topology

private lemma hasDerivAt_neg_inv {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -1 / w) (1 / ζ ^ 2) ζ := by
  have := (hasDerivAt_inv hζ).neg
  convert this using 1
  · funext w; simp [div_eq_mul_inv]
  · field_simp

private lemma neg_one_div_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) : 0 < (-1 / ζ).im := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h] at hζ; simp at hζ
  rw [show (-1 / ζ).im = ζ.im / Complex.normSq ζ by simp [Complex.div_im]; ring]
  exact div_pos hζ (Complex.normSq_pos.2 hζ0)

private lemma primitive_relation {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 3) {Φ : Fin 3 → ℂ → ℂ}
    (hΦ : ∀ k z, 0 < z.im → HasDerivAt (Φ k) (phi7 τ k z) z) {Ψ : ℂ → ℂ}
    (hΨ : ∀ z : ℂ, 0 < z.im → HasDerivAt Ψ (phi7 (-1 / τ) j z) z) :
    ∃ κ : ℂ, ∀ ζ : ℂ, 0 < ζ.im →
      Ψ (-1 / ζ) = sqrtBranch (-I * τ) * ∑ k, M7C j k * Φ k ζ + κ := by
  set c := sqrtBranch (-I * τ)
  set κ := Ψ (-1 / I) - c * ∑ k, M7C j k * Φ k I
  refine ⟨κ, ?_⟩
  have hf : ∀ ζ : ℂ, 0 < ζ.im →
      HasDerivAt (fun ζ ↦ Ψ (-1 / ζ)) (phi7 (-1 / τ) j (-1 / ζ) * (1 / ζ ^ 2)) ζ := fun ζ hζ ↦
    (hΨ _ (neg_one_div_im_pos hζ)).comp ζ
      (hasDerivAt_neg_inv fun h ↦ by rw [h] at hζ; simp at hζ)
  have hg : ∀ ζ : ℂ, 0 < ζ.im → HasDerivAt (fun ζ ↦ c * ∑ k, M7C j k * Φ k ζ + κ)
      (c * ∑ k, M7C j k * phi7 τ k ζ) ζ := fun ζ hζ ↦ by
    simp only [Fin.sum_univ_three]
    exact (((((hΦ 0 ζ hζ).const_mul (M7C j 0)).add ((hΦ 1 ζ hζ).const_mul (M7C j 1))).add
      ((hΦ 2 ζ hζ).const_mul (M7C j 2))).const_mul c).add_const κ
  have hU := uhp_isOpen
  have heq := hU.eqOn_of_deriv_eq (convex_halfSpace_im_gt 0).isPreconnected
    (f := fun ζ ↦ Ψ (-1 / ζ)) (g := fun ζ ↦ c * ∑ k, M7C j k * Φ k ζ + κ)
    (fun ζ hζ ↦ (hf ζ hζ).differentiableAt.differentiableWithinAt)
    (fun ζ hζ ↦ (hg ζ hζ).differentiableAt.differentiableWithinAt)
    (fun ζ hζ ↦ by rw [(hf ζ hζ).deriv, (hg ζ hζ).deriv, phi7_S hτ j hζ])
    (show (0 : ℝ) < I.im by simp) (by simp only [κ]; ring)
  exact fun ζ hζ ↦ heq hζ

private lemma F7_T {τ : ℂ} : F7 (τ + 1) = T7Diag *ᵥ F7 τ := by
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hz : ∀ (k : ℤ) (n : ℕ), zeta n ^ k = cexp (2 * π * I * k / n) := fun k n ↦ by
    unfold zeta; rw [← Complex.exp_int_mul]; ring_nf
  ext i
  fin_cases i <;>
    simp only [F7, T7Diag, Matrix.mulVec_diagonal, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hq] <;>
    rw [hz, ← mul_assoc, ← Complex.exp_add] <;> congr 2 <;> push_cast <;> ring

end NonModAux7

private lemma M7C_sq : M7C * M7C = 1 := by
  have h : M7C = (Complex.ofRealHom).mapMatrix M7 := rfl
  rw [h, ← map_mul, M7_sq.2, map_one]


/-- **Theorem 5.8.8** (`p4:thm:46`, Zwegers Cor. 4.6). For `τ ∈ ℍ`,
`F₇(τ) - (1 / √(-i τ)) M₇ F₇(-1/τ) = i √21 ∫₀^{i∞} g₇(z) / √(-i (z + τ)) dz`
(along the imaginary axis `z = i t`, `t ∈ (0, ∞)`), together with the `T`-law
`F₇(τ + 1) = diag(ζ₁₆₈⁻¹, ζ₁₆₈⁴⁷, ζ₁₆₈⁻²⁵) F₇(τ)`. -/
theorem F7_nonmodularity {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ i : Fin 3,
      (F7 τ - (1 / sqrtBranch (-I * τ)) • (M7C *ᵥ F7 (-1 / τ))) i =
        I * (Real.sqrt 21 : ℂ) *
          ∫ t in Ioi (0 : ℝ),
            (g7 (I * (t : ℂ)) i / sqrtBranch (-I * (I * (t : ℂ) + τ))) * I) ∧
    F7 (τ + 1) = T7Diag *ᵥ F7 τ := by
  refine ⟨fun i ↦ ?_, F7_T⟩
  have hτ' : 0 < (-1 / τ).im := neg_one_div_im_pos hτ
  set c := sqrtBranch (-I * τ) with hcdef
  have hc0 : c ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero fun h ↦ by have := negI_re_pos hτ; rw [h] at this; simp at this
  choose Φ hΦ using fun k ↦ exists_primitive (phi7_holo hτ k)
  choose Ψ hΨ using fun k ↦ exists_primitive (phi7_holo hτ' k)
  choose Linf L0 hLinf hL0 hA using fun k ↦ axis_primitive hτ k (hΦ k)
  choose L hL hG using fun k ↦ G7_eq_primitive hτ k (hΦ k)
  choose L' hL' hG' using fun k ↦ G7_eq_primitive hτ' k (hΨ k)
  choose κ hκ using fun k ↦ primitive_relation hτ k hΦ (hΨ k)
  set p : ℂ := -starRingEnd ℂ τ with hpdef
  set p' : ℂ := -starRingEnd ℂ (-1 / τ) with hp'def
  have hp : 0 < p.im := by simpa [hpdef] using hτ
  have hp' : 0 < p'.im := by rw [hp'def, Complex.neg_im, Complex.conj_im, neg_neg]; exact hτ'
  have hpp : -1 / p = p' := by
    simp only [hpdef, hp'def, map_div₀, map_neg, map_one]; ring
  have hLeq : ∀ k, L k = Linf k := fun k ↦
    tendsto_nhds_unique (hL k) (ray_axis_same hτ k (hΦ k) hp (hLinf k))
  have hL'eq : ∀ k, L' k = c * ∑ l, M7C k l * L0 l + κ k := by
    intro k
    refine tendsto_nhds_unique (hL' k) ?_
    have hlim : ∀ l, Filter.Tendsto (fun T : ℝ ↦ Φ l (-1 / (p' + I * (T : ℂ)))) Filter.atTop
        (nhds (L0 l)) :=
      fun l ↦ cone_limit hτ l (hΦ l) (hL0 l) hp'
    have hsum : Filter.Tendsto (fun T : ℝ ↦ c * ∑ l, M7C k l * Φ l (-1 / (p' + I * (T : ℂ))) + κ k)
        Filter.atTop (nhds (c * ∑ l, M7C k l * L0 l + κ k)) := by
      simp only [Fin.sum_univ_three]
      exact (((((hlim 0).const_mul _).add ((hlim 1).const_mul _)).add
        ((hlim 2).const_mul _)).const_mul c).add_const _
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with T hT
    have hw : 0 < (p' + I * (T : ℂ)).im := by simp; linarith
    have hζ : 0 < (-1 / (p' + I * (T : ℂ))).im := neg_one_div_im_pos hw
    have := hκ k _ hζ
    have hw0 : p' + I * (T : ℂ) ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
    rw [show -1 / (-1 / (p' + I * (T : ℂ))) = p' + I * (T : ℂ) by field_simp] at this
    exact this.symm
  have hΨp' : ∀ k, Ψ k p' = c * ∑ l, M7C k l * Φ l p + κ k := fun k ↦ by
    rw [← hpp]; exact hκ k p hp
  set Y : Fin 3 → ℂ := fun l ↦ L0 l - Φ l p with hY
  have hG'v : G7 (-1 / τ) = (c * (I * (Real.sqrt 21 : ℂ))) • (M7C *ᵥ Y) := by
    ext k
    rw [hG' k, hL'eq k, hΨp' k]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hY]
    ring
  have hGv : G7 τ = (I * (Real.sqrt 21 : ℂ)) • fun l ↦ Linf l - Φ l p := by
    ext k; rw [hG k, hLeq k]; rfl
  have hFG : F7 τ - (1 / c) • (M7C *ᵥ F7 (-1 / τ)) =
      G7 τ - (1 / c) • (M7C *ᵥ G7 (-1 / τ)) := by
    have hS := H7_S hτ
    have h1 := F7_eq_H7_add_G7 hτ
    have h2 := F7_eq_H7_add_G7 hτ'
    have hH : (1 / c) • (M7C *ᵥ H7 (-1 / τ)) = H7 τ := by
      rw [hS, Matrix.mulVec_smul, Matrix.mulVec_mulVec, M7C_sq, Matrix.one_mulVec, smul_smul,
        one_div_mul_cancel hc0, one_smul]
    rw [h2, Matrix.mulVec_add, smul_add, hH, h1]
    abel
  have hMG : (1 / c) • (M7C *ᵥ G7 (-1 / τ)) = (I * (Real.sqrt 21 : ℂ)) • Y := by
    rw [hG'v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, M7C_sq, Matrix.one_mulVec, smul_smul,
      ← mul_assoc, one_div_mul_cancel hc0, one_mul]
  rw [hFG, hMG, hGv]
  have hAi := hA i
  simp only [phi7] at hAi
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hY]
  rw [show (fun t : ℝ ↦ g7 (I * (t : ℂ)) i / sqrtBranch (-I * (I * (t : ℂ) + τ)) * I) =
    fun t : ℝ ↦ g7 (I * (t : ℂ)) i / sqrtBranch (-I * (I * (t : ℂ) + τ)) * I from rfl, hAi]
  ring

end MockTheta.SeventhOrder
