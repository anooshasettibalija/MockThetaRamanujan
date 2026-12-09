import MockTheta.HarmonicMaass.EtaPlusMock

/-!
# `M(q) + 1/(q; q)_∞` under the full and unnormalised predicates

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
Concerns Definition 3.1.1 of Chapter 3 (§3.1 Ramanujan's definition and the seven
functions, l. 5607–5623) and Definition 7.2.5 of Chapter 7 (§7.2, l. 16147–16187).

The status of `M(q) + 1/(q; q)_∞` under the other two predicates: it is not `IsMockThetaFull`,
and it is not `IsMockThetaUnnormalised`, for each of the seventeen functions `M`.

## Main declarations
* `not_isMockTheta_add_inv_qPochhammerInf` — not `IsMockTheta` (no normalisation exists).
* `not_isMockThetaFull_add_inv_qPochhammerInf` — not `IsMockThetaFull`.
* `not_isMockThetaUnnormalised_add_inv_qPochhammerInf` — not `IsMockThetaUnnormalised`: (R2) fails
  at some root of unity for every cutter `q^α θ`.

## Numbered statements
None; the TeX makes no statement about these sums. No existing declaration is changed.

Comparison with the TeX: the predicates are the readings of Definition 3.1.1 and Definition 7.2.5
described in `ThirdOrder/MockUnnormalised.lean` and `ThirdOrder/MockFull.lean`. The result is about
those readings ("theta function" = one form of one weight, times one power of `q`), not about
Ramanujan's words.
-/

open Complex Filter Topology Set
open scoped UpperHalfPlane MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.ThirdOrder (eta_inv_cutter)

namespace MockTheta.HarmonicMaass

open private weaklyHolomorphicCutter_to_part8 from MockTheta.SeventeenFunctions.R2Cutter
open private swPrin sw_prin_c rc_sing_not_bdd rc_rat sw_find rc_transport
  rc_scale_cusp rcX rcX_ne rc_prin_scale swScale g2_rb_ee g2_rb_sub from MockTheta.HarmonicMaass.Core
open private en_eta en_ee_add from MockTheta.ThirdOrder.EtaNotMock
open private fs_cusp from MockTheta.HarmonicMaass.R3FiniteSums
open private ep_pp ep_rb_mul from MockTheta.HarmonicMaass.EtaPlusMock

/-- For each of the seventeen functions `M`, `M(q) + 1/(q; q)_∞` is not `IsMockTheta` (no normalisation exists). -/
theorem not_isMockTheta_add_inv_qPochhammerInf (M : SeventeenFn) :
    ¬ ThirdOrder.IsMockTheta (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, γ, δ, c, hδ, h⟩
  exact not_ramanujanConditions_add_inv_qPochhammerInf M γ hδ c h

/-- For each of the seventeen functions `M`, `M(q) + 1/(q; q)_∞` is not `IsMockThetaFull`. -/
theorem not_isMockThetaFull_add_inv_qPochhammerInf (M : SeventeenFn) :
    ¬ ThirdOrder.IsMockThetaFull (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) :=
  fun h ↦ not_isMockTheta_add_inv_qPochhammerInf M h.2

/-- For each of the seventeen functions `M`, `M(q) + 1/(q; q)_∞` is not `IsMockThetaUnnormalised`: (R2) fails at some
root of unity for every cutter `q^α θ`. -/
theorem not_isMockThetaUnnormalised_add_inv_qPochhammerInf (M : SeventeenFn) :
    ¬ ThirdOrder.IsMockThetaUnnormalised (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, -, -, hR2, -⟩
  have hπ := Real.pi_pos
  obtain ⟨⟨Γ, v, hΓ, hF⟩, hxi, hFh, -⟩ := R3_for_seventeen.1 M
  set F := liftUHP (ThirdSeventhVectors.seventeenCompletion M)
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
  obtain ⟨k2, θ, α, L, hθ, hlim⟩ := hR2 r' (by exact_mod_cast hσI.1.le) (by exact_mod_cast hσI.2)
  obtain ⟨Γ₁, v₁, hw1⟩ := weaklyHolomorphicCutter_to_part8 hθ
  obtain ⟨Γ₂, v₂, hw2⟩ := weaklyHolomorphicCutter_to_part8 eta_inv_cutter
  obtain ⟨-, -, R, -, -, -, hR⟩ := weaklyHolomorphic_cusp_expansion hw1 σ
  obtain ⟨-, -, Q, -, -, -, hQ⟩ := weaklyHolomorphic_cusp_expansion hw2 σ
  obtain ⟨ν', hν', hQν⟩ := ep_pp σ hQ
  set θC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then θ ⟨z, hz⟩ else 0 with hθC
  set eC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0 with heC
  set x₁ : ℝ := -(M.gammaExp : ℝ) with hx₁
  set x₂ : ℝ := 1 / 24 with hx₂
  set x₃ : ℝ := (α : ℝ) with hx₃
  have hbdd : RadiallyBoundedAt (fun τ ↦ M.series (ee τ) + (qPochhammerInf (ee τ) (ee τ))⁻¹ -
      ee ((x₃ : ℂ) * τ) * θC τ) r' := by
    have hbd := hlim.norm.eventually_le_const (show ‖L‖ < ‖L‖ + 1 by linarith)
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbd
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    refine ⟨‖L‖ + 1, t₀ / (2 * Real.pi), by positivity, fun s hs hst ↦ ?_⟩
    have ht : 0 < 2 * Real.pi * s := by positivity
    have htt : 2 * Real.pi * s < t₀ := by
      rw [lt_div_iff₀ (by positivity)] at hst; linarith
    have h1 := hsub ⟨ht, htt⟩
    simp only [Set.mem_ofPred_eq] at h1
    rw [dite_eq_left ht] at h1
    have hz : 0 < (((r' : ℝ) : ℂ) + (s : ℂ) * I).im := by simpa using hs
    have hp : ((radialTau r' ht : ℍ) : ℂ) = ((r' : ℝ) : ℂ) + (s : ℂ) * I := by
      simp only [radialTau, UpperHalfPlane.coe_mk]
      rw [mul_div_cancel_left₀ s (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      push_cast; ring
    have hval : θC (((r' : ℝ) : ℂ) + (s : ℂ) * I) = θ (radialTau r' ht) := by
      simp only [hθC]
      rw [dite_eq_left hz]
      congr 1
      exact UpperHalfPlane.ext hp.symm
    beta_reduce
    rw [hval, ← hp, hx₃, ofReal_ratCast]
    exact h1
  set β : ℂ → ℂ := fun τ ↦ (M.series (ee τ) + (qPochhammerInf (ee τ) (ee τ))⁻¹ -
      ee ((x₃ : ℂ) * τ) * θC τ) -
      (ee ((x₁ : ℂ) * τ) * F τ + ee ((x₂ : ℂ) * τ) * eC τ - ee ((x₃ : ℂ) * τ) * θC τ) with hβdef
  have hF' : RadiallyBoundedAt (fun τ ↦ ee ((x₁ : ℂ) * τ) *
      (F τ - ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift))) r' :=
    ep_rb_mul x₁ (by simpa using hFh r')
  have hβ : RadiallyBoundedAt β ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)) := by
    rw [← hr'R]
    have h1 := g2_rb_sub (g2_rb_ee M.constShift 0 r') hF'
    obtain ⟨C, t₀, ht₀, hC⟩ := h1
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    have h2 := hC t ht htt
    have hz : 0 < (((r' : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
    convert h2 using 2
    set τ := ((r' : ℝ) : ℂ) + (t : ℂ) * I
    simp only [hβdef, heC]
    rw [dite_eq_left hz]
    have e1 : ee ((x₁ : ℂ) * τ) * ee ((M.gammaExp : ℂ) * τ) = 1 := by
      rw [← en_ee_add, hx₁, show ((-(M.gammaExp : ℝ) : ℝ) : ℂ) * τ + (M.gammaExp : ℂ) * τ = 0 by
        push_cast; ring]
      simp [ee]
    have e2 : ee ((x₂ : ℂ) * τ) * (LerchSums.eta τ)⁻¹ = (qPochhammerInf (ee τ) (ee τ))⁻¹ := by
      have e3 : ee ((x₂ : ℂ) * τ) = ee (τ / 24) := by
        congr 1; rw [hx₂]; push_cast; ring
      have hne : ee (τ / 24) ≠ 0 := Complex.exp_ne_zero _
      rw [e3, en_eta, mul_inv, mul_inv_cancel_left₀ hne]
    have e0 : ee (((0 : ℝ) : ℂ) * τ) = 1 := by simp [ee]
    rw [e2, e0]
    linear_combination (-(M.series (ee τ) - M.constShift)) * e1
  have hcmp := fun {ν : ℝ} (hν : ν < 0) (L κ : ℝ) ↦ fs_cusp (Finset.univ : Finset (Fin 3)) hσ
    ![1 / 2, ((-1 : ℤ) : ℝ) / 2, (k2 : ℝ) / 2] ![x₁, x₂, x₃] ![1, 1, -1] ![F, eC, θC] ![P, Q, R]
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
      simp only [hβdef]
      ring) hν L κ
  simp only [Finset.sum_filter, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hcmp
  have hne : ¬ ((1 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2) := by norm_num
  by_cases hcase : (k2 : ℝ) / 2 = 1 / 2 ∧ x₃ = x₁
  · have h := hcmp hν' (((-1 : ℤ) : ℝ) / 2) x₂
    have h3 : ¬ ((k2 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2 ∧ x₃ = x₂) := fun h' ↦
      hne (hcase.1 ▸ h'.1)
    have h4 : ¬ ((1 : ℝ) / 2 = ((-1 : ℤ) : ℝ) / 2 ∧ x₁ = x₂) := fun h' ↦ hne h'.1
    simp only [h3, h4, and_self, ite_true, ite_false, one_mul, zero_add, add_zero] at h
    exact hQν h
  · have h := hcmp hν (1 / 2) x₁
    have h4 : ¬ (((-1 : ℤ) : ℝ) / 2 = (1 : ℝ) / 2 ∧ x₂ = x₁) := fun h' ↦ hne h'.1.symm
    simp only [hcase, h4, and_self, ite_true, ite_false, one_mul, add_zero] at h
    exact hPν h

end MockTheta.HarmonicMaass
