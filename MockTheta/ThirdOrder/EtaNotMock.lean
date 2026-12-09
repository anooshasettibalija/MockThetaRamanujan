import MockTheta.ThirdOrder.MockUnnormalised
import MockTheta.ThirdSeventhVectors.Basic
import MockTheta.HarmonicMaass.Core

/-!
# `1/(q; q)_∞` is not a mock theta function

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions (Definition `p2:def:mock`,
l. 5607–5623); Definition `p6:def:R123` of Chapter 7 (l. 16147–16187).

`1/(q; q)_∞` is not a mock theta function: `IsMockTheta` fails
for it in EVERY normalisation `(γ, δ, c)`, so the existential quantifier in `IsMockTheta` does not
accept this modular form. The same holds for `IsMockThetaFull` and `IsMockThetaUnnormalised`.

Proof. `q^γ(1/(q^δ;q^δ)_∞ - c) = e(βτ) η(δτ)⁻¹ - c e(γτ)` with `β = γ + δ/24`. If `β = 0`, then
`η(δτ)⁻¹` is a cutter (weight `-1/2`) and (R3) fails. If `β ≠ 0`, then (R2) fails at `r = 0`:
`θ - e(βτ) η(δτ)⁻¹` has an exponential singularity for every cutter `θ` (`HarmonicMaass.cusp_comparison`).

## Main declarations
* `MockTheta.ThirdOrder.eta_inv_cutter` — `1/η` is a weakly holomorphic cutter of weight `-1/2`.
* `MockTheta.ThirdOrder.not_ramanujanConditions_inv_qPochhammerInf` — `RamanujanConditions` fails for
  `1/(q; q)_∞` for every `γ ∈ ℚ`, `δ ≥ 1`, `c ∈ ℂ`.
* `MockTheta.ThirdOrder.not_isMockTheta_inv_qPochhammerInf` — `¬ IsMockTheta (1/(q; q)_∞)`.
* `MockTheta.ThirdOrder.not_isMockThetaFull_inv_qPochhammerInf`,
  `MockTheta.ThirdOrder.not_isMockThetaUnnormalised_inv_qPochhammerInf` — the same for the two variants.

## Numbered statements
None; this file adds results that are not rows of `docs/STATEMENTS.md`. No other declaration is changed.

Comparison with the TeX. The TeX makes no statement about `1/(q; q)_∞`. `RamanujanConditions` is
Definition 7.2.5 (l. 16147–16187) for a FIXED `(γ, δ, c_M)`; `IsMockTheta` (Definition 3.1.1,
l. 5607–5623, which fixes no normalisation) quantifies existentially over `(γ, δ, c)`. The theorems
quantify over ALL `γ ∈ ℚ`, `δ ≥ 1`, `c ∈ ℂ`, so they negate the existential predicate, not only one
instance. Nothing is proved about other modular forms.
-/

open Complex Filter Topology Set
open scoped UpperHalfPlane MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee scaleUHP nuTheta)
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions
open MockTheta.BaileyChain (qPochhammerInf)

namespace MockTheta.ThirdOrder

open private weaklyHolomorphicCutter_to_part8 cpow_neg_half_eq_sqrtBranch_zpow_neg
  from MockTheta.SeventeenFunctions.R2Cutter
open private rc_star swPrin sw_prin_c sw_eval_split rc_sing_not_bdd from MockTheta.HarmonicMaass.Core

private lemma en_norm_ee (x : ℝ) (z : ℂ) : ‖ee ((x : ℂ) * z)‖ = Real.exp (-2 * Real.pi * x * z.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma en_ee_lt {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  have := en_norm_ee 1 z
  rw [ofReal_one, one_mul] at this
  rw [this, Real.exp_lt_one_iff]
  have hp := mul_pos Real.pi_pos hz
  linarith

private lemma en_eta (z : ℂ) : LerchSums.eta z = ee (z / 24) * qPochhammerInf (ee z) (ee z) := by
  unfold LerchSums.eta qPochhammerInf ee
  have h1 : 2 * (Real.pi : ℂ) * I * z / 24 = 2 * Real.pi * I * (z / 24) := by ring
  have h2 : ∏' n : ℕ, (1 - cexp (2 * Real.pi * I * z) ^ (n + 1)) =
      ∏' n : ℕ, (1 - cexp (2 * Real.pi * I * z) * cexp (2 * Real.pi * I * z) ^ n) :=
    tprod_congr fun n ↦ by rw [pow_succ']
  rw [h1, h2]

private lemma en_diff : DifferentiableOn ℂ (fun q ↦ (qPochhammerInf q q)⁻¹) (Metric.ball 0 1) := by
  have h : DifferentiableOn ℂ (fun q ↦ qPochhammerInf q q) (Metric.ball (0 : ℂ) 1) := by
    refine ModularForm.differentiableOn_tprod_one_sub_pow.congr fun q _ ↦ ?_
    exact tprod_congr fun n ↦ by rw [pow_succ']
  exact h.inv fun q hq ↦ BaileyChain.qPochhammerInf_self_ne_zero (by simpa using hq)

private lemma en_ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; ring

private lemma en_series : ∃ p : ℕ → ℂ, ∀ z : ℂ, 0 < z.im →
    HasSum (fun n : ℕ ↦ p n * ee ((n : ℂ) * z)) (qPochhammerInf (ee z) (ee z))⁻¹ := by
  refine ⟨fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (qPochhammerInf q q)⁻¹) 0,
    fun z hz ↦ ?_⟩
  have hT := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) en_diff
    (z := ee z) (by simpa using en_ee_lt hz)
  refine hT.congr_fun fun n ↦ ?_
  have : ee ((n : ℂ) * z) = ee z ^ n := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [this, sub_zero, smul_eq_mul, smul_eq_mul]; ring

/-- `η(γτ) = v √(cτ+d) η(τ)` with `v` independent of `τ`, `v ≠ 0`. -/
private lemma en_law (γ : SL(2, ℤ)) : ∃ v : ℂ, v ≠ 0 ∧ ∀ τ : ℍ,
    LerchSums.eta ((γ • τ : ℍ) : ℂ) =
      v * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * LerchSums.eta (τ : ℂ) := by
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  refine ⟨LerchSums.etaMultiplier γ I, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have := LerchSums.etaMultiplier_pow_24 γ hI
    rw [h] at this; norm_num at this
  · rw [LerchSums.etaMultiplier_const γ hI τ.im_pos]
    have h1 := LerchSums.eta_ne_zero (τ : ℂ) τ.im_pos
    have h2 := LerchSums.sqrtBranch_ne_zero (LerchSums.j_ne_zero γ τ)
    unfold LerchSums.etaMultiplier
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
    rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h2 h1)]

/-- `1/η` is in the class of cutters of Definition 7.2.5 (weight `-1/2`). -/
theorem eta_inv_cutter : WeaklyHolomorphicCutter (-1) (fun τ : ℍ ↦ (LerchSums.eta (τ : ℂ))⁻¹) := by
  refine ⟨?_, 216, by norm_num, by norm_num, fun A hA τ ↦ ?_, fun σ ↦ ?_⟩
  · refine (LerchSums.eta_differentiableOn.inv fun z hz ↦ LerchSums.eta_ne_zero z hz).congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    simp [hz']
  · have h := ThirdSeventhVectors.Theta.etaQuotient_principal (k := 1) (fun _ ↦ 1) (fun _ ↦ one_pos)
      (fun _ ↦ 1) (by simp) (γ := A) (by simpa using hA) τ
    simp only [Finset.univ_unique, Finset.prod_singleton, Nat.cast_one, one_mul, zpow_one] at h
    change (LerchSums.eta ((A • τ : ℍ) : ℂ))⁻¹ = _ * _ * (LerchSums.eta (τ : ℂ))⁻¹
    rw [h, zpow_neg_one, zpow_neg_one, mul_inv, mul_inv]
  · obtain ⟨v, hv, hlaw⟩ := en_law σ
    obtain ⟨p, hp⟩ := en_series
    refine ⟨-(1 / 24), fun n ↦ if 216 ∣ n then v⁻¹ * p (n / 216) else 0, fun w ↦ ?_⟩
    have hs := LerchSums.sqrtBranch_ne_zero (LerchSums.j_ne_zero σ w)
    have e : slashHalfInt (-1) (fun τ : ℍ ↦ (LerchSums.eta (τ : ℂ))⁻¹) σ w =
        v⁻¹ * ee (-(w : ℂ) / 24) * (qPochhammerInf (ee (w : ℂ)) (ee (w : ℂ)))⁻¹ := by
      unfold slashHalfInt
      beta_reduce
      rw [hlaw w, en_eta]
      have : ee (-(w : ℂ) / 24) = (ee ((w : ℂ) / 24))⁻¹ := by
        unfold ee; rw [← Complex.exp_neg]; congr 1; ring
      rw [this, neg_neg, zpow_one, mul_inv, mul_inv, mul_inv]
      field_simp
    rw [e]
    have hinj : Function.Injective (fun m : ℕ ↦ 216 * m) := fun a b h ↦ by
      simpa using h
    rw [← hinj.hasSum_iff (fun n hn ↦ by
      beta_reduce
      rw [ite_eq_right (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩), zero_mul])]
    refine ((hp w w.im_pos).mul_left (v⁻¹ * ee (-(w : ℂ) / 24))).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, ite_true]
    rw [Nat.mul_div_cancel_left m (by norm_num)]
    have : ee (((-(1 / 24) + ((216 * m : ℕ) : ℚ) / ((216 : ℕ) : ℚ) : ℚ) : ℂ) * (w : ℂ)) =
        ee (-(w : ℂ) / 24) * ee ((m : ℂ) * (w : ℂ)) := by
      rw [← en_ee_add]; congr 1; push_cast; ring
    rw [this]; ring

private lemma en_h (γ : ℚ) (δ : ℕ) (hδ : 0 < δ) (c : ℂ) (τ : ℍ) :
    normalisedH (fun q ↦ (qPochhammerInf q q)⁻¹) γ δ c τ =
      ee (((γ + (δ : ℚ) / 24 : ℚ) : ℂ) * (τ : ℂ)) * (LerchSums.eta (scaleUHP δ hδ τ : ℂ))⁻¹ -
        c * ee ((γ : ℂ) * (τ : ℂ)) := by
  have e1 : ((scaleUHP δ hδ τ : ℍ) : ℂ) = (δ : ℂ) * (τ : ℂ) := rfl
  have e2 : ee (((γ + (δ : ℚ) / 24 : ℚ) : ℂ) * (τ : ℂ)) =
      ee ((γ : ℂ) * (τ : ℂ)) * ee ((δ : ℂ) * (τ : ℂ) / 24) := by
    rw [← en_ee_add]; congr 1; push_cast; ring
  have hne : ee ((δ : ℂ) * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [e1, en_eta, e2, normalisedH, mul_inv]
  have hc : ee ((δ : ℂ) * (τ : ℂ) / 24) * (ee ((δ : ℂ) * (τ : ℂ) / 24))⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (-(ee ((γ : ℂ) * (τ : ℂ)) *
    (qPochhammerInf (ee ((δ : ℂ) * (τ : ℂ))) (ee ((δ : ℂ) * (τ : ℂ))))⁻¹)) * hc

private lemma en_radial_bdd (γ r : ℚ) (c : ℂ) {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    ‖c * ee ((γ : ℂ) * (radialTau r ht : ℂ))‖ ≤ ‖c‖ * Real.exp |(γ : ℝ)| := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := en_norm_ee (γ : ℝ) (radialTau r ht : ℂ)
  rw [ofReal_ratCast] at this
  rw [this]
  refine Real.exp_le_exp.mpr ?_
  have him : ((radialTau r ht : ℍ) : ℂ).im = t / (2 * Real.pi) := by
    simp [radialTau, -Complex.ofReal_div]
  rw [him]
  have e : -2 * Real.pi * (γ : ℝ) * (t / (2 * Real.pi)) = -(γ : ℝ) * t := by
    field_simp
  rw [e]
  have : |-(γ : ℝ) * t| ≤ |(γ : ℝ)| := by
    rw [abs_mul, abs_neg, abs_of_pos ht]
    exact mul_le_of_le_one_right (abs_nonneg _) h1.le
  exact (le_abs_self _).trans this

/-- The dilate of `1/η` grows at the cusp `S∞ = 0`. -/
private lemma en_grow (δ : ℕ) (hδ : 0 < δ) : ∃ a : ℝ, 0 < a ∧ ∀ w : ℍ, 1 ≤ w.im →
    a * Real.exp (2 * Real.pi * (1 / (24 * δ)) * w.im) ≤
      ‖slashHalfInt (-1) (fun τ ↦ (LerchSums.eta (scaleUHP δ hδ τ : ℂ))⁻¹) ModularGroup.S w‖ := by
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  obtain ⟨v, hv, hlaw⟩ := en_law ModularGroup.S
  -- `(q;q)_∞` is bounded on the closed disc `‖q‖ ≤ e^{-2π/δ}`
  set ρ : ℝ := Real.exp (-(2 * Real.pi / δ)) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; have := Real.pi_pos; simp; positivity
  have hcont : ContinuousOn (fun q ↦ qPochhammerInf q q) (Metric.closedBall (0 : ℂ) ρ) := by
    refine ((ModularForm.differentiableOn_tprod_one_sub_pow.congr fun q _ ↦
      tprod_congr fun n ↦ by rw [pow_succ']).continuousOn).mono
        (Metric.closedBall_subset_ball hρ1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hcont
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδr
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set B : ℝ := |C| + 1
  have hB : 0 < B := by positivity
  refine ⟨Real.sqrt δ / (‖v‖ * B), by positivity, fun w hw ↦ ?_⟩
  -- the point `w / δ`
  have hw0 : 0 < (w : ℂ).im := w.im_pos
  set u : ℍ := ⟨(w : ℂ) / δ, by
    rw [Complex.div_natCast_im]; exact div_pos hw0 hδr⟩ with hu
  have huC : (u : ℂ) = (w : ℂ) / δ := rfl
  have hpt : scaleUHP δ hδ (ModularGroup.S • w) = ModularGroup.S • u := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
    simp only [scaleUHP, UpperHalfPlane.coe_mk, huC]
    have : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
    field_simp
  have hS : ∀ z : ℂ, ((ModularGroup.S 1 0 : ℤ) : ℂ) * z + ((ModularGroup.S 1 1 : ℤ) : ℂ) = z := by
    intro z; simp [ModularGroup.S]
  have hval : slashHalfInt (-1) (fun τ ↦ (LerchSums.eta (scaleUHP δ hδ τ : ℂ))⁻¹) ModularGroup.S w =
      sqrtBranch (w : ℂ) * (v * sqrtBranch (u : ℂ) * LerchSums.eta (u : ℂ))⁻¹ := by
    unfold slashHalfInt
    beta_reduce
    rw [hpt, hlaw u, hS, hS, neg_neg, zpow_one]
  have hnsq : ∀ z : ℂ, ‖sqrtBranch z‖ = Real.sqrt ‖z‖ := fun z ↦ by
    rw [← LerchSums.sqrtBranch_sq z, norm_pow, Real.sqrt_sq (norm_nonneg _), LerchSums.sqrtBranch_sq]
  have hun : ‖(u : ℂ)‖ = ‖(w : ℂ)‖ / δ := by rw [huC, norm_div]; simp
  have hwn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr (UpperHalfPlane.ne_zero w)
  have huim : (u : ℂ).im = (w : ℂ).im / δ := by rw [huC, Complex.div_natCast_im]
  have hee : ‖ee ((u : ℂ) / 24)‖ = Real.exp (-(2 * Real.pi * (1 / (24 * δ)) * w.im)) := by
    have := en_norm_ee (1 / 24) (u : ℂ)
    rw [show ((1 / 24 : ℝ) : ℂ) * (u : ℂ) = (u : ℂ) / 24 by push_cast; ring] at this
    rw [this, huim]
    congr 1
    change _ = -(2 * Real.pi * (1 / (24 * δ)) * (w : ℂ).im)
    field_simp
  have hq : ‖qPochhammerInf (ee (u : ℂ)) (ee (u : ℂ))‖ ≤ B := by
    refine (hC _ ?_).trans ((le_abs_self C).trans (by simp [B]))
    rw [mem_closedBall_zero_iff]
    have := en_norm_ee 1 (u : ℂ)
    rw [ofReal_one, one_mul] at this
    rw [this, huim, hρ]
    refine Real.exp_le_exp.mpr ?_
    have : 1 / (δ : ℝ) ≤ (w : ℂ).im / δ := by gcongr; exact hw
    have h2 : 2 * Real.pi / δ = 2 * Real.pi * (1 / δ) := by ring
    rw [h2]
    nlinarith [Real.pi_pos]
  have heta : ‖LerchSums.eta (u : ℂ)‖ ≤ Real.exp (-(2 * Real.pi * (1 / (24 * δ)) * w.im)) * B := by
    rw [en_eta, norm_mul, hee]
    exact mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
  have heta0 : 0 < ‖LerchSums.eta (u : ℂ)‖ := norm_pos_iff.mpr (LerchSums.eta_ne_zero _ u.im_pos)
  rw [hval, norm_mul, norm_inv, norm_mul, norm_mul, hnsq, hnsq, hun, Real.sqrt_div (norm_nonneg _)]
  have hsw : 0 < Real.sqrt ‖(w : ℂ)‖ := Real.sqrt_pos.mpr hwn
  have key : Real.sqrt ‖(w : ℂ)‖ * (‖v‖ * (Real.sqrt ‖(w : ℂ)‖ / Real.sqrt δ) * ‖LerchSums.eta (u : ℂ)‖)⁻¹ =
      Real.sqrt δ / (‖v‖ * ‖LerchSums.eta (u : ℂ)‖) := by
    field_simp
  rw [key]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hx : Real.exp (2 * Real.pi * (1 / (24 * δ)) * w.im) * ‖LerchSums.eta (u : ℂ)‖ ≤ B := by
    calc _ ≤ Real.exp (2 * Real.pi * (1 / (24 * δ)) * w.im) *
          (Real.exp (-(2 * Real.pi * (1 / (24 * δ)) * w.im)) * B) :=
          mul_le_mul_of_nonneg_left heta (Real.exp_pos _).le
      _ = B := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ Real.sqrt δ * ‖v‖ by positivity)
  nlinarith [this]

/-- If `β ≠ 0`, no cutter `θ` makes `θ - e(βτ) η(δτ)⁻¹` radially bounded at `0`. -/
private lemma en_no_cut (δ : ℕ) (hδ : 0 < δ) {β : ℝ} (hβ : β ≠ 0) {k2 : ℤ} {θ : ℍ → ℂ}
    (hθ : WeaklyHolomorphicCutter k2 θ) (C t₀ : ℝ) (ht₀ : 0 < t₀)
    (hb : ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ‖θ (radialTau 0 ht) - ee ((β : ℂ) * (radialTau 0 ht : ℂ)) *
      (LerchSums.eta (scaleUHP δ hδ (radialTau 0 ht) : ℂ))⁻¹‖ ≤ C) : False := by
  have hg := (cutterClass_closed eta_inv_cutter hδ 0).1
  set g : ℍ → ℂ := fun τ ↦ (LerchSums.eta (scaleUHP δ hδ τ : ℂ))⁻¹ with hgdef
  obtain ⟨Γ₁, v₁, h1⟩ := weaklyHolomorphicCutter_to_part8 hθ
  obtain ⟨Γ₂, v₂, h2⟩ := weaklyHolomorphicCutter_to_part8 hg
  obtain ⟨-, -, P, -, -, -, hP⟩ := HarmonicMaass.weaklyHolomorphic_cusp_expansion h1 ModularGroup.S
  obtain ⟨-, -, Q, -, -, -, hQ⟩ := HarmonicMaass.weaklyHolomorphic_cusp_expansion h2 ModularGroup.S
  have hS10 : ModularGroup.S 1 0 = 1 := by simp [ModularGroup.S]
  have hS00 : ModularGroup.S 0 0 = 0 := by simp [ModularGroup.S]
  have hr : ((ModularGroup.S 0 0 : ℤ) : ℝ) / ((ModularGroup.S 1 0 : ℤ) : ℝ) = 0 := by
    rw [hS00]; simp
  have hQne : (swPrin Q).c ≠ 0 := by
    intro h0
    obtain ⟨CQ, ε, y₀, hε, hy₀, hbd⟩ := hQ
    obtain ⟨a, ha, hgr⟩ := en_grow δ hδ
    have hQev : ∀ z : ℂ, Q.eval z = Q.c 0 := by
      intro z
      rw [sw_eval_split Q z]
      have : (swPrin Q).eval z = 0 := by
        unfold HarmonicMaass.FinExpSum.eval
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        have := congrFun h0 ν
        unfold HarmonicMaass.FinExpSum.c at this
        rw [ite_eq_left hν] at this
        rw [this]; simp
      rw [this, zero_add]
    have hbound : ∀ y : ℝ, y₀ ≤ y →
        a * Real.exp (2 * Real.pi * (1 / (24 * δ)) * y) ≤ |CQ| + ‖Q.c 0‖ := by
      intro y hy
      have hy0 : 0 < y := by linarith
      set w : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
      have hwim : (w : ℂ).im = y := by simp [w]
      have h3 := hbd (w : ℂ) (by rw [hwim]; exact hy)
      rw [hQev] at h3
      have hjne := LerchSums.j_ne_zero ModularGroup.S w
      have hmob : HarmonicMaass.mob ModularGroup.S (w : ℂ) = ((ModularGroup.S • w : ℍ) : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
      have hsl : HarmonicMaass.slashR (((-1 : ℤ) : ℝ) / 2)
          (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) ModularGroup.S (w : ℂ) =
          slashHalfInt (-1) g ModularGroup.S w := by
        unfold HarmonicMaass.slashR slashHalfInt
        rw [hmob]
        beta_reduce
        have hgv : (if hz : 0 < ((ModularGroup.S • w : ℍ) : ℂ).im then g ⟨_, hz⟩ else 0) =
            g (ModularGroup.S • w) := by
          rw [dite_eq_left (show 0 < ((ModularGroup.S • w : ℍ) : ℂ).im from
            (ModularGroup.S • w).im_pos)]
        rw [hgv]
        congr 1
        exact cpow_neg_half_eq_sqrtBranch_zpow_neg hjne (-1)
      rw [hsl] at h3
      have h4 := hgr w (by change 1 ≤ (w : ℂ).im; rw [hwim]; linarith)
      have h5 : CQ * Real.exp (-ε * (w : ℂ).im) ≤ |CQ| := by
        have : Real.exp (-ε * (w : ℂ).im) ≤ 1 := by
          rw [Real.exp_le_one_iff, hwim]; nlinarith
        calc CQ * Real.exp (-ε * (w : ℂ).im) ≤ |CQ| * Real.exp (-ε * (w : ℂ).im) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
          _ ≤ |CQ| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |CQ| := mul_one _
      have h6 := norm_sub_norm_le (slashHalfInt (-1) g ModularGroup.S w) (Q.c 0)
      have h7 : w.im = y := hwim
      rw [h7] at h4
      linarith
    have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
    have hk : 0 < 2 * Real.pi * (1 / (24 * (δ : ℝ))) := by have := Real.pi_pos; positivity
    have htend : Tendsto (fun y : ℝ ↦ a * Real.exp (2 * Real.pi * (1 / (24 * δ)) * y)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).const_mul_atTop ha
    obtain ⟨y, hy1, hy2⟩ := ((htend.eventually_gt_atTop (|CQ| + ‖Q.c 0‖)).and
      (eventually_ge_atTop y₀)).exists
    linarith [hbound y hy2]
  refine hβ (rc_star (k₁ := (k2 : ℝ) / 2) (c' := β) (β := fun _ ↦ 0) (σ := ModularGroup.S)
    (by rw [hS10]; exact one_ne_zero) hP hQ ⟨0, 1, one_pos, fun _ _ _ ↦ by simp⟩ (Or.inr hQne) ?_).1
  rw [hr]
  intro hsing
  refine rc_sing_not_bdd hsing ⟨C, t₀ / (2 * Real.pi), by have := Real.pi_pos; positivity,
    fun t ht htt ↦ ?_⟩
  have hπ := Real.pi_pos
  have ht' : 0 < 2 * Real.pi * t := by positivity
  have hlt : 2 * Real.pi * t < t₀ := by
    rw [lt_div_iff₀ (by positivity)] at htt; linarith
  have h := hb _ ht' hlt
  have hp : ((radialTau 0 ht' : ℍ) : ℂ) = ((0 : ℝ) : ℂ) + (t : ℂ) * I := by
    simp only [radialTau, UpperHalfPlane.coe_mk]
    rw [mul_div_cancel_left₀ t (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    simp
  have him : 0 < (((0 : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
  have hpt : (⟨((0 : ℝ) : ℂ) + (t : ℂ) * I, him⟩ : ℍ) = radialTau 0 ht' :=
    UpperHalfPlane.ext hp.symm
  beta_reduce
  rw [dite_eq_left him, dite_eq_left him, hpt, add_zero, ← hp]
  exact h

/-- **F-01.** The modular function `1/(q; q)_∞` does not satisfy `RamanujanConditions` in ANY normalisation
`(γ, δ, c)` with `δ > 0`. -/
theorem not_ramanujanConditions_inv_qPochhammerInf (γ : ℚ) {δ : ℕ} (hδ : 0 < δ) (c : ℂ) :
    ¬ RamanujanConditions (fun q ↦ (qPochhammerInf q q)⁻¹) γ δ c := by
  rintro ⟨-, hR2, hR3⟩
  by_cases hβ : γ + (δ : ℚ) / 24 = 0
  · refine hR3 (-1) _ (cutterClass_closed eta_inv_cutter hδ 0).1 fun r _ _ ↦
      ⟨‖c‖ * Real.exp |(γ : ℝ)|, 1, one_pos, fun t ht h1 ↦ ?_⟩
    rw [en_h γ δ hδ, hβ]
    have : ee (((0 : ℚ) : ℂ) * (radialTau r ht : ℂ)) = 1 := by simp [ee]
    rw [this, one_mul, sub_sub_cancel_left, norm_neg]
    exact en_radial_bdd γ r c ht h1
  · obtain ⟨k2, θ, L, hθ, hlim⟩ := hR2 0 le_rfl one_pos
    have hbd := hlim.norm.eventually_le_const (show ‖L‖ < ‖L‖ + 1 by linarith)
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbd
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    have hβ' : ((γ + (δ : ℚ) / 24 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hβ
    refine en_no_cut δ hδ hβ' hθ (‖L‖ + 1 + ‖c‖ * Real.exp |(γ : ℝ)|) (min t₀ 1)
      (lt_min ht₀' one_pos) fun t ht htt ↦ ?_
    have h1 := hsub ⟨ht, htt.trans_le (min_le_left _ _)⟩
    simp only [Set.mem_ofPred_eq] at h1
    rw [dite_eq_left ht, en_h γ δ hδ] at h1
    have h2 := en_radial_bdd γ 0 c ht (htt.trans_le (min_le_right _ _))
    rw [ofReal_ratCast]
    have e : θ (radialTau 0 ht) - ee (((γ + (δ : ℚ) / 24 : ℚ) : ℂ) * (radialTau 0 ht : ℂ)) *
        (LerchSums.eta (scaleUHP δ hδ (radialTau 0 ht) : ℂ))⁻¹ =
        -(ee (((γ + (δ : ℚ) / 24 : ℚ) : ℂ) * (radialTau 0 ht : ℂ)) *
          (LerchSums.eta (scaleUHP δ hδ (radialTau 0 ht) : ℂ))⁻¹ - c * ee ((γ : ℂ) * (radialTau 0 ht : ℂ)) -
          θ (radialTau 0 ht)) - c * ee ((γ : ℂ) * (radialTau 0 ht : ℂ)) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith

/-- **F-01.** `1/(q; q)_∞` is not `IsMockTheta` (no normalisation exists), hence not `IsMockThetaFull`. -/
theorem not_isMockTheta_inv_qPochhammerInf : ¬ IsMockTheta (fun q ↦ (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, γ, δ, c, hδ, h⟩
  exact not_ramanujanConditions_inv_qPochhammerInf γ hδ c h

theorem not_isMockThetaFull_inv_qPochhammerInf :
    ¬ IsMockThetaFull (fun q ↦ (qPochhammerInf q q)⁻¹) :=
  fun h ↦ not_isMockTheta_inv_qPochhammerInf h.2

/-- `1/(q; q)_∞ = q^{1/24} η⁻¹` is not `IsMockThetaUnnormalised` either: (R3) fails for `(η⁻¹, 1/24)`. -/
theorem not_isMockThetaUnnormalised_inv_qPochhammerInf :
    ¬ IsMockThetaUnnormalised (fun q ↦ (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, -, -, -, h⟩
  refine h (-1) _ (1 / 24) eta_inv_cutter fun r _ _ ↦ ⟨0, 1, one_pos, fun t ht _ ↦ ?_⟩
  rw [en_eta, mul_inv]
  have hne : ee ((radialTau r ht : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have e : ee (((1 / 24 : ℝ) : ℂ) * (radialTau r ht : ℂ)) = ee ((radialTau r ht : ℂ) / 24) := by
    congr 1; push_cast; ring
  rw [e, mul_inv_cancel_left₀ hne]; simp

end MockTheta.ThirdOrder
