import MockTheta.HarmonicMaass.R3FiniteSums
import MockTheta.ThirdOrder.EtaNotMock

/-!
# A mock theta function plus `1/(q; q)_∞` is not a mock theta function

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
Concerns Definition 7.2.5 of Chapter 7, §7.2 Ramanujan's letter, and the three conditions
(l. 16147–16187); proved with the tools of §9.5.

`M(q) + 1/(q; q)_∞` does not satisfy `RamanujanConditions` in any normalisation `(γ, δ, c)`, for each
of the seventeen functions `M`, in particular for `f`. So the predicate of Definition 7.2.5 is not
closed under adding a weakly holomorphic form (here `q^{1/24} η⁻¹`, weight `-1/2`): (R2) allows
one form of one weight, and the sum has exponential parts of weights `1/2` and `-1/2` at one cusp.

## Main declarations
* `not_ramanujanConditions_add_inv_qPochhammerInf` — (R2) fails for `M(q) + 1/(q; q)_∞` in every normalisation.
* `not_isMockTheta_f_add_inv_qPochhammerInf` — `f(q) + 1/(q; q)_∞` is not `IsMockTheta`.

## Numbered statements
None; the TeX makes no statement about this sum. No existing declaration is changed.

Comparison with the TeX. The predicate is Definition 7.2.5 (l. 16147–16187), in which (R2)
(l. 16173–16178) asks for a single form of a single weight; the result is a consequence of that
clause. The forms for `IsMockThetaFull` and `IsMockThetaUnnormalised` are in
`HarmonicMaass/EtaPlusMockUnnormalised.lean`.
-/

open Complex Filter Topology Set
open scoped UpperHalfPlane MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.ThirdOrder (eta_inv_cutter)

namespace MockTheta.HarmonicMaass

open private weaklyHolomorphicCutter_to_part8 cpow_neg_half_eq_sqrtBranch_zpow_neg
  from MockTheta.SeventeenFunctions.R2Cutter
open private swPrin sw_prin_c sw_prin_neg sw_eval_split rc_sing_not_bdd rc_rat sw_find rc_transport
  rc_scale_cusp rcX rcX_ne rc_prin_scale swScale g2_rb_ee g2_rb_sub from MockTheta.HarmonicMaass.Core
open private en_norm_ee en_ee_lt en_eta en_law en_ee_add from MockTheta.ThirdOrder.EtaNotMock
open private fs_cusp from MockTheta.HarmonicMaass.R3FiniteSums

/-- `1/η` has a non-constant principal part at every cusp. -/
private lemma ep_pp (σ : SL(2, ℤ)) {Q : FinExpSum}
    (hQ : CuspCondAt (((-1 : ℤ) : ℝ) / 2)
      (fun z : ℂ ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0) σ Q) :
    ∃ ν : ℝ, ν < 0 ∧ Q.c ν ≠ 0 := by
  by_contra h0
  push Not at h0
  obtain ⟨CQ, ε, y₀, hε, hy₀, hbd⟩ := hQ
  obtain ⟨v, hv, hlaw⟩ := en_law σ
  have hQev : ∀ z : ℂ, Q.eval z = Q.c 0 := by
    intro z
    rw [sw_eval_split Q z]
    have : (swPrin Q).eval z = 0 := by
      unfold FinExpSum.eval
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have h1 := h0 ν (sw_prin_neg Q ν hν)
      rw [← sw_prin_c Q (sw_prin_neg Q ν hν)] at h1
      unfold FinExpSum.c at h1
      rw [ite_eq_left hν] at h1
      rw [h1, zero_mul]
    rw [this, zero_add]
  set ρ : ℝ := Real.exp (-(2 * Real.pi)) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
  have hcont : ContinuousOn (fun q ↦ qPochhammerInf q q) (Metric.closedBall (0 : ℂ) ρ) := by
    refine ((ModularForm.differentiableOn_tprod_one_sub_pow.congr fun q _ ↦
      tprod_congr fun n ↦ by rw [pow_succ']).continuousOn).mono
        (Metric.closedBall_subset_ball hρ1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hcont
  set B : ℝ := |C| + 1
  have hB : 0 < B := by positivity
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbound : ∀ y : ℝ, y₀ ≤ y →
      1 / (‖v‖ * B) * Real.exp (2 * Real.pi * (1 / 24) * y) ≤ |CQ| + ‖Q.c 0‖ := by
    intro y hy
    have hy0 : 0 < y := by linarith
    set w : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
    have hwim : (w : ℂ).im = y := by simp [w]
    have h3 := hbd (w : ℂ) (by rw [hwim]; exact hy)
    rw [hQev] at h3
    have hjne := LerchSums.j_ne_zero σ w
    have hmob : mob σ (w : ℂ) = ((σ • w : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
    have hs := LerchSums.sqrtBranch_ne_zero hjne
    have hsl : slashR (((-1 : ℤ) : ℝ) / 2)
        (fun z : ℂ ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0) σ (w : ℂ) =
        (v * LerchSums.eta (w : ℂ))⁻¹ := by
      unfold slashR
      rw [hmob]
      beta_reduce
      rw [dite_eq_left (show 0 < ((σ • w : ℍ) : ℂ).im from (σ • w).im_pos)]
      have h1 : jAut σ (w : ℂ) ^ (-((((-1 : ℤ) : ℝ) / 2 : ℝ) : ℂ)) =
          sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) := by
        have := cpow_neg_half_eq_sqrtBranch_zpow_neg hjne (-1)
        rw [neg_neg, zpow_one] at this
        exact this
      rw [h1]
      change _ * (LerchSums.eta ((σ • w : ℍ) : ℂ))⁻¹ = _
      rw [hlaw w, mul_inv, mul_inv, mul_inv]
      field_simp
    rw [hsl] at h3
    have hee : ‖ee ((w : ℂ) / 24)‖ = Real.exp (-(2 * Real.pi * (1 / 24) * y)) := by
      have := en_norm_ee (1 / 24) (w : ℂ)
      rw [show ((1 / 24 : ℝ) : ℂ) * (w : ℂ) = (w : ℂ) / 24 by push_cast; ring] at this
      rw [this, hwim]; congr 1; ring
    have hq : ‖qPochhammerInf (ee (w : ℂ)) (ee (w : ℂ))‖ ≤ B := by
      refine (hC _ ?_).trans ((le_abs_self C).trans (by simp [B]))
      rw [mem_closedBall_zero_iff]
      have := en_norm_ee 1 (w : ℂ)
      rw [ofReal_one, one_mul] at this
      rw [this, hwim, hρ]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_pos]
    have heta : ‖LerchSums.eta (w : ℂ)‖ ≤ Real.exp (-(2 * Real.pi * (1 / 24) * y)) * B := by
      rw [en_eta, norm_mul, hee]
      exact mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    have heta0 : 0 < ‖LerchSums.eta (w : ℂ)‖ := norm_pos_iff.mpr (LerchSums.eta_ne_zero _ w.im_pos)
    have h4 : 1 / (‖v‖ * B) * Real.exp (2 * Real.pi * (1 / 24) * y) ≤ ‖(v * LerchSums.eta (w : ℂ))⁻¹‖ := by
      rw [norm_inv, norm_mul, ← one_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hx : Real.exp (2 * Real.pi * (1 / 24) * y) * ‖LerchSums.eta (w : ℂ)‖ ≤ B := by
        calc _ ≤ Real.exp (2 * Real.pi * (1 / 24) * y) *
              (Real.exp (-(2 * Real.pi * (1 / 24) * y)) * B) :=
              mul_le_mul_of_nonneg_left heta (Real.exp_pos _).le
          _ = B := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have := mul_le_mul_of_nonneg_left hx hvn.le
      linarith
    have h5 : CQ * Real.exp (-ε * (w : ℂ).im) ≤ |CQ| := by
      have : Real.exp (-ε * (w : ℂ).im) ≤ 1 := by
        rw [Real.exp_le_one_iff, hwim]; nlinarith
      calc CQ * Real.exp (-ε * (w : ℂ).im) ≤ |CQ| * Real.exp (-ε * (w : ℂ).im) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |CQ| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |CQ| := mul_one _
    have h6 := norm_sub_norm_le (v * LerchSums.eta (w : ℂ))⁻¹ (Q.c 0)
    linarith
  have hk : 0 < 2 * Real.pi * (1 / 24) := by have := Real.pi_pos; positivity
  have htend : Tendsto (fun y : ℝ ↦ 1 / (‖v‖ * B) * Real.exp (2 * Real.pi * (1 / 24) * y)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).const_mul_atTop (by positivity)
  obtain ⟨y, hy1, hy2⟩ := ((htend.eventually_gt_atTop (|CQ| + ‖Q.c 0‖)).and
    (eventually_ge_atTop y₀)).exists
  linarith [hbound y hy2]

private lemma ep_rb_mul {f : ℂ → ℂ} (x : ℝ) {r : ℝ} (hf : RadiallyBoundedAt f r) :
    RadiallyBoundedAt (fun τ ↦ ee ((x : ℂ) * τ) * f τ) r := by
  obtain ⟨C, t₀, ht₀, hC⟩ := hf
  obtain ⟨C', t₁, ht₁, hC'⟩ := g2_rb_ee 1 x r
  refine ⟨|C'| * |C|, min t₀ t₁, lt_min ht₀ ht₁, fun t ht htt ↦ ?_⟩
  have h1 := hC t ht (htt.trans_le (min_le_left _ _))
  have h2 := hC' t ht (htt.trans_le (min_le_right _ _))
  simp only [one_mul] at h2
  beta_reduce
  rw [norm_mul]
  exact mul_le_mul (h2.trans (le_abs_self _)) (h1.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

/-- For each of the seventeen functions `M`, `M(q) + 1/(q; q)_∞` does not satisfy `RamanujanConditions` in any
normalisation `(γ, δ, c)`, `δ > 0`: (R2) fails. -/
theorem not_ramanujanConditions_add_inv_qPochhammerInf (M : SeventeenFn) (γ : ℚ) {δ : ℕ} (hδ : 0 < δ)
    (c : ℂ) : ¬ RamanujanConditions (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) γ δ c := by
  rintro ⟨-, hR2, -⟩
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hπ := Real.pi_pos
  obtain ⟨⟨Γ, v, hΓ, hF⟩, hxi, hFh, -⟩ := R3_for_seventeen.1 M
  set F := liftUHP (ThirdSeventhVectors.seventeenCompletion M)
  -- a cusp `σ∞ ∈ (0, 1)` at which `F` has a non-constant principal part
  obtain ⟨A₀, P₀, hP₀, ν, hνm, hν, hcν⟩ := nontrivial_principal_part_of_nontrivial_shadow
    (k2 := 3) (Γ := Γ) (by norm_num) hΓ
    (by rw [show 2 - ((3 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num]; exact hF)
    (by rw [show 2 - ((3 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num]; exact hxi)
  rw [show 2 - ((3 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num] at hP₀
  obtain ⟨g₀, hg₀, hσ0, hσI⟩ := sw_find hΓ A₀ (show (0 : ℝ) < 1 by norm_num)
  set σ := g₀ * A₀
  have hσ : σ 1 0 ≠ 0 := fun h => hσ0 (by rw [h]; simp)
  have hPσ := rc_scale_cusp hP₀ (rc_transport hF.2.1 hg₀ A₀)
  set P := swScale (v g₀ * rcX (1 / 2) g₀ A₀) P₀
  have hPν : P.c ν ≠ 0 := by
    rw [← sw_prin_c _ hν, rc_prin_scale _ _ hν]
    have hv : v g₀ ≠ 0 := fun h => by
      have := (hF.2.1 g₀ hg₀).1; rw [h, norm_zero] at this; exact zero_ne_one this
    refine mul_ne_zero (mul_ne_zero hv (rcX_ne _ _ _)) ?_
    unfold FinExpSum.c; simpa [hνm] using hcν
  set r' : ℚ := (σ 0 0 : ℚ) / (σ 1 0 : ℚ) with hr'
  have hr'R : (r' : ℝ) = (σ 0 0 : ℝ) / (σ 1 0 : ℝ) := rc_rat σ
  rw [← hr'R] at hσI
  -- the cutter at `r = r'/δ`, dilated
  have hr0 : 0 ≤ r' / δ := div_nonneg (by exact_mod_cast hσI.1.le) (by positivity)
  have hr1 : r' / δ < 1 := by
    rw [div_lt_one (by exact_mod_cast hδ)]
    have h1 : (1 : ℚ) ≤ δ := by exact_mod_cast hδ
    have h2 : r' < 1 := by exact_mod_cast hσI.2
    linarith
  obtain ⟨k2, θ, L, hθ, hlim⟩ := hR2 (r' / δ) hr0 hr1
  have hθ' := (cutterClass_closed hθ hδ 0).2.1
  obtain ⟨Γ₁, v₁, hw1⟩ := weaklyHolomorphicCutter_to_part8 hθ'
  obtain ⟨Γ₂, v₂, hw2⟩ := weaklyHolomorphicCutter_to_part8 eta_inv_cutter
  obtain ⟨-, -, R, -, -, -, hR⟩ := weaklyHolomorphic_cusp_expansion hw1 σ
  obtain ⟨-, -, Q, -, -, -, hQ⟩ := weaklyHolomorphic_cusp_expansion hw2 σ
  obtain ⟨ν', hν', hQν⟩ := ep_pp σ hQ
  set θC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then
    (fun τ : ℍ ↦ θ ⟨(τ : ℂ) / (δ : ℂ), by
      have hL' : (0 : ℝ) < δ := Nat.cast_pos.mpr hδ
      rw [← Complex.ofReal_natCast δ, Complex.div_ofReal_im]
      exact div_pos τ.im_pos hL'⟩) ⟨z, hz⟩ else 0 with hθC
  set eC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0 with heC
  set x₁ : ℝ := (γ : ℝ) / δ - M.gammaExp with hx₁
  set x₂ : ℝ := (γ : ℝ) / δ + 1 / 24 with hx₂
  -- boundedness of the difference in the variable `τ' = δτ`
  have hbdd : RadiallyBoundedAt (fun τ ↦ ee (((γ / δ : ℝ) : ℂ) * τ) *
      (M.series (ee τ) + (qPochhammerInf (ee τ) (ee τ))⁻¹ - c) - θC τ) r' := by
    have hbd := hlim.norm.eventually_le_const (show ‖L‖ < ‖L‖ + 1 by linarith)
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbd
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    refine ⟨‖L‖ + 1, δ * t₀ / (2 * Real.pi), by positivity, fun s hs hst ↦ ?_⟩
    have ht : 0 < 2 * Real.pi * s / δ := by positivity
    have htt : 2 * Real.pi * s / δ < t₀ := by
      rw [div_lt_iff₀ hδr]; rw [lt_div_iff₀ (by positivity)] at hst; linarith
    have h1 := hsub ⟨ht, htt⟩
    simp only [Set.mem_ofPred_eq] at h1
    rw [dite_eq_left ht] at h1
    have hz : 0 < (((r' : ℝ) : ℂ) + (s : ℂ) * I).im := by simpa using hs
    have hp : ((radialTau (r' / δ) ht : ℍ) : ℂ) = (((r' : ℝ) : ℂ) + (s : ℂ) * I) / δ := by
      simp only [radialTau, UpperHalfPlane.coe_mk]
      have : 2 * Real.pi * s / δ / (2 * Real.pi) = s / δ := by field_simp
      rw [this]; push_cast; ring
    have hval : θC (((r' : ℝ) : ℂ) + (s : ℂ) * I) = θ (radialTau (r' / δ) ht) := by
      simp only [hθC]
      rw [dite_eq_left hz]
      congr 1
      exact UpperHalfPlane.ext hp.symm
    have hh : normalisedH (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) γ δ c (radialTau (r' / δ) ht) =
        ee (((γ / δ : ℝ) : ℂ) * (((r' : ℝ) : ℂ) + (s : ℂ) * I)) *
          (M.series (ee (((r' : ℝ) : ℂ) + (s : ℂ) * I)) +
            (qPochhammerInf (ee (((r' : ℝ) : ℂ) + (s : ℂ) * I))
              (ee (((r' : ℝ) : ℂ) + (s : ℂ) * I)))⁻¹ - c) := by
      unfold normalisedH
      rw [hp, mul_div_cancel₀ _ hδc]
      congr 2
      push_cast; field_simp
    beta_reduce
    rw [hval, ← hh]
    exact h1
  -- the remainder `β`
  set β : ℂ → ℂ := fun τ ↦ (ee (((γ / δ : ℝ) : ℂ) * τ) *
      (M.series (ee τ) + (qPochhammerInf (ee τ) (ee τ))⁻¹ - c) - θC τ) -
      (ee ((x₁ : ℂ) * τ) * F τ + ee ((x₂ : ℂ) * τ) * eC τ - θC τ) with hβdef
  have hF' : RadiallyBoundedAt (fun τ ↦ ee ((x₁ : ℂ) * τ) *
      (F τ - ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift))) r' := by
    exact ep_rb_mul x₁ (by simpa using hFh r')
  have hβ : RadiallyBoundedAt β ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)) := by
    rw [← hr'R]
    have h1 := g2_rb_sub (g2_rb_ee (M.constShift - c) (γ / δ) r') hF'
    obtain ⟨C, t₀, ht₀, hC⟩ := h1
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    have h2 := hC t ht htt
    have hz : 0 < (((r' : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
    convert h2 using 2
    set τ := ((r' : ℝ) : ℂ) + (t : ℂ) * I
    simp only [hβdef, heC]
    rw [dite_eq_left hz]
    have e1 : ee ((x₁ : ℂ) * τ) * ee ((M.gammaExp : ℂ) * τ) = ee (((γ / δ : ℝ) : ℂ) * τ) := by
      rw [← en_ee_add]; congr 1; rw [hx₁]; push_cast; ring
    have e2 : ee ((x₂ : ℂ) * τ) * (LerchSums.eta τ)⁻¹ =
        ee (((γ / δ : ℝ) : ℂ) * τ) * (qPochhammerInf (ee τ) (ee τ))⁻¹ := by
      have e3 : ee ((x₂ : ℂ) * τ) = ee (((γ / δ : ℝ) : ℂ) * τ) * ee (τ / 24) := by
        rw [← en_ee_add]; congr 1; rw [hx₂]; push_cast; ring
      have hne : ee (τ / 24) ≠ 0 := Complex.exp_ne_zero _
      rw [e3, en_eta, mul_inv, mul_assoc, mul_inv_cancel_left₀ hne]
    rw [e2]
    linear_combination (-(M.series (ee τ) - M.constShift)) * e1
  -- comparison at `σ`
  have hcmp := fun {ν : ℝ} (hν : ν < 0) (L κ : ℝ) ↦ fs_cusp (Finset.univ : Finset (Fin 3)) hσ
    ![1 / 2, ((-1 : ℤ) : ℝ) / 2, (k2 : ℝ) / 2] ![x₁, x₂, 0] ![1, 1, -1] ![F, eC, θC] ![P, Q, R]
    (fun i _ ↦ by
      fin_cases i
      · exact hPσ
      · exact hQ
      · exact hR) hβ (by
      rw [← hr'R]
      intro hs
      refine rc_sing_not_bdd hs ?_
      convert hbdd using 2 with τ
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have : ee (((0 : ℝ) : ℂ) * τ) = 1 := by simp [ee]
      rw [this]
      simp only [hβdef]
      ring) hν L κ
  simp only [Finset.sum_filter, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hcmp
  have hne : ¬ ((1 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2) := by norm_num
  by_cases hcase : (k2 : ℝ) / 2 = 1 / 2 ∧ (0 : ℝ) = x₁
  · have h := hcmp hν' (((-1 : ℤ) : ℝ) / 2) x₂
    have h3 : ¬ ((k2 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2 ∧ (0 : ℝ) = x₂) := fun h' ↦
      hne (hcase.1 ▸ h'.1)
    have h4 : ¬ ((1 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2 ∧ x₁ = x₂) := fun h' ↦ hne h'.1
    simp only [h3, h4, and_self, ite_true, ite_false, one_mul, zero_add, add_zero] at h
    exact hQν h
  · have h := hcmp hν (1 / 2) x₁
    have h4 : ¬ (((-1 : ℤ) : ℝ) / 2 = (1 : ℝ) / 2 ∧ x₂ = x₁) := fun h' ↦ hne h'.1.symm
    simp only [hcase, h4, and_self, ite_true, ite_false, one_mul, add_zero] at h
    exact hPν h

/-- In particular `f(q) + 1/(q; q)_∞`, "a mock theta function plus a theta function", is not `IsMockTheta`. -/
theorem not_isMockTheta_f_add_inv_qPochhammerInf :
    ¬ ThirdOrder.IsMockTheta (fun q ↦ SeventeenFn.f.series q + (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, γ, δ, c, hδ, h⟩
  exact not_ramanujanConditions_add_inv_qPochhammerInf .f γ hδ c h

end MockTheta.HarmonicMaass
