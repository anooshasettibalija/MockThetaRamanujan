import Mathlib
import MockTheta.Kernel.E4
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Theta
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.MockModular
import MockTheta.HarmonicMaass.DilatedCompletionsR3
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Cutters and condition (R2) for the seventeen functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (`p6:lem:E4Delta`, `p6:lem:jfacts`, `p6:lem:jN`,
`p6:lem:thetacusp`, `p6:prop:cutter`, `p6:thm:R2`, `p6:prop:R2unnorm`, `p6:prop:R3unnorm`).

Proves facts about `E₄`, `Δ`, the `j`-invariant and `j(Nτ)` at cusps, and `θ` at a cusp; the
existence of a weakly holomorphic modular cutter with a prescribed principal part at one cusp;
condition (R2) for all seventeen functions; and (R2), (R3) in the unnormalised form.

## Main declarations
* `MockTheta.SeventeenFunctions.R2.E4_Delta`, `j_facts`, `jN_cusps` — `E₄`, `Δ`, `j` and `j_N` at cusps.
* `MockTheta.SeventeenFunctions.R2.theta_cusp_expansion` — `θ` at a cusp.
* `MockTheta.SeventeenFunctions.R2.exists_cutter_with_principal_part` — existence of cutters.
* `MockTheta.SeventeenFunctions.all_seventeen_R2` — (R2) for all seventeen functions.
* `MockTheta.SeventeenFunctions.R2_unnormalised`, `R3_unnormalised` — unnormalised (R2) and (R3).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.9.1`, `7.9.2`, `7.9.3`,
`7.9.4`, `7.9.5`, `7.9.7`, `7.9.10`, `7.9.12`.

Explicit forms of some of these rows are in `MockTheta.SeventeenFunctions.R2Explicit`, and
full-clause counterparts in `MockTheta.SeventeenFunctions.FullClauses`.
-/

open Complex Real Filter Topology Matrix ModularForm
open scoped MatrixGroups UpperHalfPlane Manifold
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta thetaZero scaleUHP)

namespace MockTheta.SeventeenFunctions.R2

/-! ### Rows 7.9.1–7.9.5: `E₄`, `Δ`, `j`, `j(N τ)`, `θ` at cusps, and local cutters -/

/-- The discriminant cusp form `Δ(z) = η(z)²⁴` (Lemma `7.9.1`). -/
noncomputable def Delta (z : ℍ) : ℂ :=
  LerchSums.eta (z : ℂ) ^ 24

/-- Helper: `(∏' m, f m) ^ k = ∏' m, f m ^ k` for multipliable sequences in `ℂ`. -/
private lemma tprod_pow_nat {f : ℕ → ℂ} (hf : Multipliable f) (k : ℕ) :
    (∏' m : ℕ, f m) ^ k = ∏' m : ℕ, f m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hfk : Multipliable (fun m : ℕ ↦ f m ^ k) := by
      clear ih
      induction k with
      | zero => simpa using multipliable_one (α := ℂ) (ι := ℕ)
      | succ j ihj =>
        simpa only [pow_succ] using ihj.mul hf
    rw [← hfk.tprod_mul hf]
    refine tprod_congr fun m ↦ ?_
    rw [pow_succ]

/-- Helper: `ee (z + 1) = ee z`. -/
private lemma ee_add_one (z : ℂ) : ee (z + 1) = ee z := by
  simp only [ee, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Helper: `ee (x + y) = ee x * ee y`. -/
private lemma ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  simp only [ee, mul_add, Complex.exp_add]

/-- Helper: `‖ee z‖ = Real.exp (-2 * π * z.im)`. -/
private lemma norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-2 * π * z.im) := by
  simp only [ee, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Helper: for `0 < z.im`, `‖ee z‖ < 1`. -/
private lemma norm_ee_lt_one {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  rw [norm_ee, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- Helper: for `‖q‖ ≤ 1/2`, `∏' m, (1 - q ^ (m + 1))` has norm at least `1 - 2 ‖q‖`. -/
private lemma norm_tprod_one_sub_ge {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    1 - 2 * ‖q‖ ≤ ‖∏' m : ℕ, (1 - q ^ (m + 1))‖ := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hm : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) :=
    (MockTheta.BaileyChain.multipliable_qPochhammerInf q hq1).congr fun m ↦ by rw [pow_succ']
  have hlim : Tendsto (fun N : ℕ ↦ ‖∏ m ∈ Finset.range N, (1 - q ^ (m + 1))‖)
      atTop (𝓝 ‖∏' m : ℕ, (1 - q ^ (m + 1))‖) :=
    hm.hasProd.tendsto_prod_nat.norm
  refine ge_of_tendsto' hlim fun N ↦ ?_
  have hprod_ge : ∀ N : ℕ,
      1 - ∑ m ∈ Finset.range N, ‖q‖ ^ (m + 1) ≤ ‖∏ m ∈ Finset.range N, (1 - q ^ (m + 1))‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, norm_mul, Finset.sum_range_succ]
      have hfac : 1 - ‖q‖ ^ (n + 1) ≤ ‖1 - q ^ (n + 1)‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
        simp only [norm_one, norm_pow] at h
        exact h
      have hfac_nn : 0 ≤ 1 - ‖q‖ ^ (n + 1) := by
        have : ‖q‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
        linarith
      have hsum_le : ∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1) ≤ 2 * ‖q‖ := by
        have hgeom : ∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1) =
            ‖q‖ * ∑ m ∈ Finset.range n, ‖q‖ ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
        rw [hgeom, geom_sum_eq hq1.ne]
        have h1q : 1 / 2 ≤ 1 - ‖q‖ := by linarith
        have hnum : ‖q‖ ^ n - 1 ≤ 0 := by
          have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
          linarith
        have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
        have hdiv : (‖q‖ ^ n - 1) / (‖q‖ - 1) ≤ 2 := by
          rw [show (‖q‖ ^ n - 1) / (‖q‖ - 1) = (1 - ‖q‖ ^ n) / (1 - ‖q‖) by
            rw [← neg_sub (1 : ℝ) (‖q‖ ^ n), ← neg_sub (1 : ℝ) ‖q‖, neg_div_neg_eq]]
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ ‖q‖ ^ n := pow_nonneg hqnn n
          linarith
        nlinarith
      have h1_nn : 0 ≤ 1 - ∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1) := by linarith
      calc 1 - ((∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1)) + ‖q‖ ^ (n + 1))
          ≤ (1 - ∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1)) * (1 - ‖q‖ ^ (n + 1)) := by
            have h1 : 0 ≤ (∑ m ∈ Finset.range n, ‖q‖ ^ (m + 1)) * ‖q‖ ^ (n + 1) :=
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg q) _)
                (pow_nonneg (norm_nonneg q) _)
            linarith
        _ ≤ ‖∏ m ∈ Finset.range n, (1 - q ^ (m + 1))‖ * ‖1 - q ^ (n + 1)‖ :=
            mul_le_mul ih hfac hfac_nn (norm_nonneg _)
  have hsum_le : ∑ m ∈ Finset.range N, ‖q‖ ^ (m + 1) ≤ 2 * ‖q‖ := by
    have hgeom : ∑ m ∈ Finset.range N, ‖q‖ ^ (m + 1) = ‖q‖ * ∑ m ∈ Finset.range N, ‖q‖ ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
    rw [hgeom, geom_sum_eq hq1.ne]
    have hdiv : (‖q‖ ^ N - 1) / (‖q‖ - 1) ≤ 2 := by
      rw [show (‖q‖ ^ N - 1) / (‖q‖ - 1) = (1 - ‖q‖ ^ N) / (1 - ‖q‖) by
        rw [← neg_sub (1 : ℝ) (‖q‖ ^ N), ← neg_sub (1 : ℝ) ‖q‖, neg_div_neg_eq]]
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖q‖ ^ N := pow_nonneg (norm_nonneg q) N
      linarith
    nlinarith [norm_nonneg q]
  linarith [hprod_ge N]

/-- **Lemma 7.9.1** (`p6:lem:E4Delta`). Properties of `Δ = η²⁴` and Mathlib's `ModularForm.E₄`:
(a) `Δ` is holomorphic, non-vanishing, equals `q ∏ (1 - q^m)²⁴`, and has weight `12` on `SL(2, ℤ)`;
(b) `E₄` is holomorphic, has weight `4` on `SL(2, ℤ)` (see `MockTheta.Kernel.E4_SL2Z_smul`),
satisfies `|E₄(z) - 1| ≤ C₄ (Im z)^{-3}` for `Im z ≥ 1`, and factors through a holomorphic `ε₄` on
the open unit disc with `ε₄(0) = 1`. -/
theorem E4_Delta :
    (DifferentiableOn ℂ (fun z : ℂ ↦ LerchSums.eta z ^ 24) {z : ℂ | 0 < z.im} ∧
      (∀ z : ℍ, Delta z = ee (z : ℂ) * ∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1)) ^ 24) ∧
      (∀ z : ℍ, Delta z ≠ 0) ∧
      (∀ (γ : SL(2, ℤ)) (z : ℍ),
        Delta (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 12 * Delta z)) ∧
    (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then E₄ ⟨z, hz⟩ else 0)
        {z : ℂ | 0 < z.im} ∧
      (∀ (γ : SL(2, ℤ)) (z : ℍ),
        E₄ (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 4 * E₄ z) ∧
      (∃ C4 : ℝ, 0 < C4 ∧ ∀ z : ℍ, 1 ≤ (z : ℂ).im →
        ‖E₄ z - 1‖ ≤ C4 * ((z : ℂ).im) ^ (-3 : ℤ)) ∧
      (∃ ε4 : ℂ → ℂ, DifferentiableOn ℂ ε4 {q : ℂ | ‖q‖ < 1} ∧ ε4 0 = 1 ∧
        ∀ z : ℍ, E₄ z = ε4 (ee (z : ℂ)))) := by
  -- Part (a): Δ = η²⁴
  have hΔ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ LerchSums.eta z ^ 24) {z : ℂ | 0 < z.im} :=
    LerchSums.eta_differentiableOn.pow 24
  have hΔ_prod : ∀ z : ℍ, Delta z = ee (z : ℂ) * ∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1)) ^ 24 := by
    intro z
    unfold Delta LerchSums.eta
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (24 : ℕ) * (2 * π * I * (z : ℂ) / 24) = 2 * π * I * (z : ℂ) by push_cast; ring]
    rw [tprod_pow_nat (LerchSums.eta_multipliable (z : ℂ) z.im_pos) 24]
    rfl
  have hΔ_ne : ∀ z : ℍ, Delta z ≠ 0 :=
    fun z ↦ pow_ne_zero 24 (LerchSums.eta_ne_zero (z : ℂ) z.im_pos)
  have hΔ_sl2z : ∀ (γ : SL(2, ℤ)) (z : ℍ),
      Delta (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 12 * Delta z := by
    let P : SL(2, ℤ) → Prop := fun γ ↦
      ∀ z : ℍ, Delta (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 12 * Delta z
    have hP1 : P 1 := by
      intro z; simp [Delta]
    have hPT : P ModularGroup.T := by
      intro z
      have hact : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [ModularGroup.T]
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [Delta, hact, (LerchSums.eta_T_and_S (z : ℂ) z.im_pos).1, mul_pow, ← Complex.exp_nat_mul]
      have hexp : cexp ((24 : ℕ) * (π * I / 12)) = 1 := by
        rw [show ((24 : ℕ) : ℂ) * (π * I / 12) = 2 * π * I by push_cast; ring,
          Complex.exp_two_pi_mul_I]
      rw [hexp, one_mul, h10, h11]; simp [Delta]
    have hPS : P ModularGroup.S := by
      intro z
      have hact : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [ModularGroup.S]
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [Delta, hact, (LerchSums.eta_T_and_S (z : ℂ) z.im_pos).2, mul_pow]
      have hsq : sqrtBranch (-I * (z : ℂ)) ^ 24 = (z : ℂ) ^ 12 := by
        rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, MockTheta.LerchSums.sqrtBranch_sq, mul_pow]
        have hI12 : (-I : ℂ) ^ 12 = 1 := by
          rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, neg_sq, I_sq]; norm_num
        rw [hI12, one_mul]
      rw [hsq, h10, h11]; simp [Delta]
    have hPmul : ∀ γ₁ γ₂ : SL(2, ℤ), P γ₁ → P γ₂ → P (γ₁ * γ₂) := by
      intro γ₁ γ₂ h₁ h₂ z
      rw [mul_smul, h₁ (γ₂ • z), h₂ z, ← mul_assoc, ← mul_pow]
      congr 2
      have hden_ne : (γ₂ 1 0 : ℂ) * (z : ℂ) + (γ₂ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ₂ z
      have hact : ((γ₂ • z : ℍ) : ℂ) =
          ((γ₂ 0 0 : ℂ) * (z : ℂ) + (γ₂ 0 1 : ℂ)) / ((γ₂ 1 0 : ℂ) * (z : ℂ) + (γ₂ 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      rw [hact, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne]
      have h10 : ((γ₁ * γ₂) 1 0 : ℂ) =
          (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
        have : (γ₁ * γ₂) 1 0 = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact_mod_cast this
      have h11 : ((γ₁ * γ₂) 1 1 : ℂ) =
          (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
        have : (γ₁ * γ₂) 1 1 = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact_mod_cast this
      rw [h10, h11]; ring
    intro γ
    obtain ⟨w, hne, hw, rfl⟩ := MockTheta.FifthOrderVector.Theta.SL2Z_positive_word γ
    clear hne
    induction w with
    | nil => exact hP1
    | cons g ws ih =>
      rw [List.prod_cons]
      refine hPmul g ws.prod ?_ (ih fun x hx ↦ hw x (List.mem_cons_of_mem g hx))
      rcases hw g (List.mem_cons_self ..) with rfl | rfl
      · exact hPS
      · exact hPT
  -- Part (b): E₄
  have hE4_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then E₄ ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im} := by
    have hmd : DifferentiableOn ℂ (E₄ ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'
    refine hmd.congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    simp only [Function.comp_apply, dif_pos hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']
  have hE4_sl2z : ∀ (γ : SL(2, ℤ)) (z : ℍ),
      E₄ (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 4 * E₄ z :=
    MockTheta.Kernel.E4_SL2Z_smul
  let ε4 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 E₄
  have hε4_diff : DifferentiableOn ℂ ε4 {q : ℂ | ‖q‖ < 1} := fun q hq ↦
    (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL hq).differentiableWithinAt
  have hε4_zero : ε4 0 = 1 := by
    have h0 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
    change (UpperHalfPlane.qExpansion 1 E₄).coeff 0 = 1 at h0
    simpa [ε4, UpperHalfPlane.qExpansion_coeff] using h0
  have hε4_eq : ∀ z : ℍ, E₄ z = ε4 (ee (z : ℂ)) := by
    intro z
    have h := (SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero).symm
    simpa [ε4, Function.Periodic.qParam, ee] using h
  have hE4_bound : ∃ C4 : ℝ, 0 < C4 ∧ ∀ z : ℍ, 1 ≤ (z : ℂ).im →
      ‖E₄ z - 1‖ ≤ C4 * ((z : ℂ).im) ^ (-3 : ℤ) := by
    let r0 : ℝ := Real.exp (-2 * π)
    have hr0_pos : 0 < r0 := Real.exp_pos _
    have hr0_lt : r0 < 1 := by
      simp only [r0, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hsub : Metric.closedBall (0 : ℂ) r0 ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr0_lt
    have hball_eq : Metric.ball (0 : ℂ) 1 = {q : ℂ | ‖q‖ < 1} := by
      ext q; simp [Metric.mem_ball]
    have hderiv_diff : DifferentiableOn ℂ (deriv ε4) (Metric.ball (0 : ℂ) 1) :=
      (hball_eq ▸ hε4_diff).deriv Metric.isOpen_ball
    have hderiv_cont : ContinuousOn (fun q : ℂ ↦ ‖deriv ε4 q‖) (Metric.closedBall (0 : ℂ) r0) :=
      (hderiv_diff.continuousOn.mono hsub).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r0).exists_bound_of_continuousOn
      (hderiv_diff.continuousOn.mono hsub)
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    have hlip : ∀ q ∈ Metric.closedBall (0 : ℂ) r0, ‖ε4 q - ε4 0‖ ≤ M' * ‖q‖ := by
      intro q hq
      have hdiff_on : DifferentiableOn ℂ ε4 (Metric.closedBall (0 : ℂ) r0) :=
        (hball_eq ▸ hε4_diff).mono hsub
      have hderiv_le : ∀ x ∈ Metric.closedBall (0 : ℂ) r0, ‖deriv ε4 x‖ ≤ M' := fun x hx ↦
        (hM x hx).trans (le_max_left M 0)
      have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r0 :=
        Metric.mem_closedBall_self hr0_pos.le
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx ↦
        ((hball_eq ▸ hε4_diff).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hx))))
        hderiv_le (convex_closedBall (0 : ℂ) r0) h0mem hq
      simpa using h
    refine ⟨(M' + 1) * (6 / (2 * π) ^ 3), by positivity, fun z hz ↦ ?_⟩
    set y : ℝ := (z : ℂ).im
    have hy_pos : 0 < y := by linarith
    have hq_mem : ee (z : ℂ) ∈ Metric.closedBall (0 : ℂ) r0 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ee]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [hε4_eq z, ← hε4_zero]
    have h1 : ‖ε4 (ee (z : ℂ)) - ε4 0‖ ≤ M' * Real.exp (-2 * π * y) := by
      have h := hlip (ee (z : ℂ)) hq_mem
      rwa [norm_ee] at h
    have hu_nn : 0 ≤ 2 * π * y := by positivity
    have hexp_ge : (2 * π * y) ^ 3 / 6 ≤ Real.exp (2 * π * y) := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn 4
      have hterm : (2 * π * y) ^ 3 / (3 : ℕ).factorial ≤
          ∑ i ∈ Finset.range 4, (2 * π * y) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (2 * π * y) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (by simp)
      have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      linarith
    have hexp_le : Real.exp (-2 * π * y) ≤ (6 / (2 * π) ^ 3) * y ^ (-3 : ℤ) := by
      have hu_pos : 0 < (2 * π * y) ^ 3 := by positivity
      have hinv : Real.exp (-2 * π * y) = (Real.exp (2 * π * y))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hinv]
      have hle : (Real.exp (2 * π * y))⁻¹ ≤ ((2 * π * y) ^ 3 / 6)⁻¹ :=
        inv_anti₀ (by positivity) hexp_ge
      refine hle.trans_eq ?_
      rw [_root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
      field_simp [Real.pi_ne_zero, hy_pos.ne']
    calc ‖ε4 (ee (z : ℂ)) - ε4 0‖
        ≤ M' * Real.exp (-2 * π * y) := h1
      _ ≤ (M' + 1) * Real.exp (-2 * π * y) := by
          have : 0 ≤ Real.exp (-2 * π * y) := (Real.exp_pos _).le
          nlinarith
      _ ≤ (M' + 1) * ((6 / (2 * π) ^ 3) * y ^ (-3 : ℤ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = (M' + 1) * (6 / (2 * π) ^ 3) * y ^ (-3 : ℤ) := by ring
  exact ⟨⟨hΔ_diff, hΔ_prod, hΔ_ne, hΔ_sl2z⟩, ⟨hE4_diff, hE4_sl2z, hE4_bound, ⟨ε4, hε4_diff, hε4_zero, hε4_eq⟩⟩⟩

/-- The modular `j`-invariant `j(z) = E₄(z)³ / Δ(z)` (Lemma `7.9.2`). -/
noncomputable def jInv (z : ℍ) : ℂ :=
  E₄ z ^ 3 / Delta z

/-- **Lemma 7.9.2** (`p6:lem:jfacts`). The three facts about `j = E₄³ / Δ`:
(J1) holomorphic on `ℍ`; (J2) `SL(2, ℤ)`-invariant; (J3) `j(z) = e(-z) Ψ(e(z))` for a holomorphic
`Ψ` on the open unit disc with `Ψ(0) = 1`. -/
theorem j_facts :
    DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then jInv ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im} ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), jInv (γ • z) = jInv z) ∧
    (∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} ∧ Ψ 0 = 1 ∧
      ∀ z : ℍ, jInv z = ee (-(z : ℂ)) * Ψ (ee (z : ℂ))) := by
  obtain ⟨⟨hΔ_diff, hΔ_prod, hΔ_ne, hΔ_sl2z⟩, ⟨hE4_diff, hE4_sl2z, hE4_bound, ⟨ε4, _, _, _⟩⟩⟩ :=
    E4_Delta
  have hJ1 : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then jInv ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im} := by
    have hdiv := (hE4_diff.pow 3).fun_div hΔ_diff (fun z hz ↦ hΔ_ne ⟨z, hz⟩)
    refine hdiv.congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    simp only [Pi.pow_apply, dif_pos hz', jInv, Delta]
  have hJ2 : ∀ (γ : SL(2, ℤ)) (z : ℍ), jInv (γ • z) = jInv z := by
    intro γ z
    unfold jInv
    rw [hE4_sl2z, hΔ_sl2z, mul_pow, ← pow_mul]
    have hj_ne : ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 12 ≠ 0 :=
      pow_ne_zero 12 (MockTheta.LerchSums.j_ne_zero γ z)
    rw [show 4 * 3 = 12 by norm_num, mul_div_mul_left _ _ hj_ne]
  -- (J3) via `UpperHalfPlane.cuspFunction 1 (fun z ↦ ee z * jInv z)`
  let F : ℍ → ℂ := fun z ↦ ee (z : ℂ) * jInv z
  have hF_per : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz1, F]
      rw [ee_add_one]
      have hT : (⟨z + 1, hz1⟩ : ℍ) = ModularGroup.T • (⟨z, hz⟩ : ℍ) := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [ModularGroup.T]
      rw [hT, hJ2]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hF_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hee_diff : DifferentiableOn ℂ ee {z : ℂ | 0 < z.im} :=
      ((differentiable_id.const_mul _).cexp).differentiableOn
    refine (hee_diff.fun_mul hJ1).congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz', dif_pos hz', F]
  have hF_expr : ∀ z : ℍ, F z = E₄ z ^ 3 / (∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1))) ^ 24 := by
    intro z
    simp only [F, jInv, hΔ_prod z]
    have hm : Multipliable (fun m : ℕ ↦ 1 - ee (z : ℂ) ^ (m + 1)) :=
      LerchSums.eta_multipliable (z : ℂ) z.im_pos
    rw [← tprod_pow_nat hm 24]
    have hee_ne : ee (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_div_assoc', mul_div_mul_left _ _ hee_ne]
  have hF_bdd : UpperHalfPlane.IsBoundedAtImInfty F := by
    obtain ⟨C4, hC4_pos, hC4⟩ := hE4_bound
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨(1 + C4) ^ 3 * 2 ^ 24, 1, fun z hz ↦ ?_⟩
    have hz' : 1 ≤ (z : ℂ).im := hz
    rw [hF_expr z, norm_div, norm_pow, norm_pow]
    have hE4_le : ‖E₄ z‖ ≤ 1 + C4 := by
      have h1 := hC4 z hz'
      have hy1 : ((z : ℂ).im) ^ (-3 : ℤ) ≤ 1 := by
        rw [_root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hz')
      have h2 : ‖E₄ z - 1‖ ≤ C4 := h1.trans (by nlinarith)
      have h3 := norm_sub_norm_le (E₄ z) 1
      simp only [norm_one] at h3
      linarith
    have hq_le : ‖ee (z : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_ee]
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hle : Real.exp (-2 * π * (z : ℂ).im) ≤ Real.exp (-6) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h6 : Real.exp (-6 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
        have := Real.add_one_le_exp (6 : ℝ)
        linarith
      exact hle.trans h6
    have hprod_ge : (1 / 2 : ℝ) ≤ ‖∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1))‖ := by
      have h := norm_tprod_one_sub_ge (by linarith : ‖ee (z : ℂ)‖ ≤ 1 / 2)
      linarith
    have hpow_ge : (1 / 2 : ℝ) ^ 24 ≤ ‖∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1))‖ ^ 24 :=
      pow_le_pow_left₀ (by norm_num) hprod_ge 24
    calc ‖E₄ z‖ ^ 3 / ‖∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1))‖ ^ 24
        ≤ (1 + C4) ^ 3 / (1 / 2 : ℝ) ^ 24 := by
          gcongr
      _ = (1 + C4) ^ 3 * 2 ^ 24 := by ring
  let Ψ : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 F
  have hΨ_diff : DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} := fun q hq ↦
    (UpperHalfPlane.differentiableAt_cuspFunction one_pos hF_per hF_holo hF_bdd hq).differentiableWithinAt
  have hΨ_eq : ∀ z : ℍ, Ψ (ee (z : ℂ)) = F z := by
    intro z
    simpa [Ψ, Function.Periodic.qParam, ee] using
      UpperHalfPlane.eq_cuspFunction (f := F) z one_ne_zero hF_per
  have hΨ_zero : Ψ 0 = 1 := by
    have hcont : ContinuousAt Ψ 0 :=
      (UpperHalfPlane.differentiableAt_cuspFunction one_pos hF_per hF_holo hF_bdd (by simp)).continuousAt
    let seq : ℕ → ℍ := fun n ↦ ⟨((n + 1 : ℕ) : ℂ) * I, by
      simp only [Complex.mul_im, Complex.natCast_re, Complex.I_im, mul_one, Complex.natCast_im,
        Complex.I_re, mul_zero, add_zero]
      positivity⟩
    have hq_tend : Tendsto (fun n : ℕ ↦ ee (seq n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun n : ℕ ↦ ‖ee (seq n : ℂ)‖) = fun n : ℕ ↦ Real.exp (-2 * π * ((n + 1 : ℕ) : ℝ)) := by
        funext n; rw [norm_ee]; congr 1; simp [seq]
      rw [hnorm]
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      have h2 := Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -2 * π < 0) h1
      simpa using h2
    have hlim1 : Tendsto (fun n : ℕ ↦ Ψ (ee (seq n : ℂ))) atTop (𝓝 (Ψ 0)) :=
      hcont.tendsto.comp hq_tend
    have hlim2 : Tendsto (fun n : ℕ ↦ F (seq n)) atTop (𝓝 1) := by
      have hE4_lim : Tendsto (fun n : ℕ ↦ E₄ (seq n)) atTop (𝓝 1) := by
        obtain ⟨C4, hC4_pos, hC4⟩ := hE4_bound
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := fun n : ℕ ↦ C4 * (((seq n : ℍ) : ℂ).im) ^ (-3 : ℤ))
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · have hy : 1 ≤ ((seq n : ℍ) : ℂ).im := by simp [seq]
          exact hC4 (seq n) hy
        · have hsimp : (fun n : ℕ ↦ C4 * (((seq n : ℍ) : ℂ).im) ^ (-3 : ℤ)) =
              fun n : ℕ ↦ C4 * (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
            funext n; simp [seq, _root_.zpow_neg]
          rw [hsimp]
          have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
              ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
          simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul C4
      have hprod_lim : Tendsto (fun n : ℕ ↦ ∏' m : ℕ, (1 - ee (seq n : ℂ) ^ (m + 1))) atTop (𝓝 1) := by
        have hcomp : Tendsto (fun n : ℕ ↦ ∏' m : ℕ, (1 - ee (seq n : ℂ) ^ (m + 1))) atTop (𝓝 1) := by
          -- Directly squeeze `‖∏' m, (1 - q_n^{m+1}) - 1‖ ≤ exp(2 ‖q_n‖) - 1 → 0`
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hbound : ∀ n : ℕ,
              ‖(∏' m : ℕ, (1 - ee (seq n : ℂ) ^ (m + 1))) - 1‖ ≤
                Real.exp (2 * ‖ee (seq n : ℂ)‖) - 1 := by
            intro n
            set qn : ℂ := ee (seq n : ℂ)
            have hqn_le : ‖qn‖ ≤ 1 / 2 := by
              rw [norm_ee]
              have hpi : (3 : ℝ) < π := Real.pi_gt_three
              have hy : (1 : ℝ) ≤ (seq n : ℂ).im := by simp [seq]
              have h1 : Real.exp (-2 * π * (seq n : ℂ).im) ≤ Real.exp (-6) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have h2 : Real.exp (-6 : ℝ) ≤ 1 / 2 := by
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
                linarith [Real.add_one_le_exp (6 : ℝ)]
              exact h1.trans h2
            have hqn1 : ‖qn‖ < 1 := by linarith
            have hm : Multipliable (fun m : ℕ ↦ 1 - qn ^ (m + 1)) :=
              (MockTheta.BaileyChain.multipliable_qPochhammerInf qn hqn1).congr fun m ↦ by rw [pow_succ']
            have hlimN : Tendsto (fun N : ℕ ↦ ‖(∏ m ∈ Finset.range N, (1 - qn ^ (m + 1))) - 1‖)
                atTop (𝓝 ‖(∏' m : ℕ, (1 - qn ^ (m + 1))) - 1‖) :=
              (hm.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm
            refine le_of_tendsto' hlimN fun N ↦ ?_
            have hind : ∀ N : ℕ,
                ‖(∏ m ∈ Finset.range N, (1 - qn ^ (m + 1))) - 1‖ ≤
                  (∏ m ∈ Finset.range N, (1 + ‖qn‖ ^ (m + 1))) - 1 := by
              intro N
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.prod_range_succ, Finset.prod_range_succ]
                set P := ∏ m ∈ Finset.range N, (1 - qn ^ (m + 1))
                set Q := ∏ m ∈ Finset.range N, (1 + ‖qn‖ ^ (m + 1))
                have hP_le : ‖P‖ ≤ Q := by
                  rw [norm_prod]
                  simp only [Q]
                  gcongr with m _
                  calc ‖1 - qn ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖qn ^ (m + 1)‖ := norm_sub_le _ _
                    _ = 1 + ‖qn‖ ^ (m + 1) := by simp
                have hsplit : P * (1 - qn ^ (N + 1)) - 1 = (P - 1) - P * qn ^ (N + 1) := by ring
                rw [hsplit]
                calc ‖(P - 1) - P * qn ^ (N + 1)‖
                    ≤ ‖P - 1‖ + ‖P * qn ^ (N + 1)‖ := norm_sub_le _ _
                  _ = ‖P - 1‖ + ‖P‖ * ‖qn‖ ^ (N + 1) := by rw [norm_mul, norm_pow]
                  _ ≤ (Q - 1) + Q * ‖qn‖ ^ (N + 1) := by
                      gcongr
                  _ = Q * (1 + ‖qn‖ ^ (N + 1)) - 1 := by ring
            have hQ_le : (∏ m ∈ Finset.range N, (1 + ‖qn‖ ^ (m + 1))) ≤ Real.exp (2 * ‖qn‖) := by
              calc ∏ m ∈ Finset.range N, (1 + ‖qn‖ ^ (m + 1))
                  ≤ ∏ m ∈ Finset.range N, Real.exp (‖qn‖ ^ (m + 1)) := by
                    gcongr with m _
                    linarith [Real.add_one_le_exp (‖qn‖ ^ (m + 1))]
                _ = Real.exp (∑ m ∈ Finset.range N, ‖qn‖ ^ (m + 1)) :=
                    (Real.exp_sum ..).symm
                _ ≤ Real.exp (2 * ‖qn‖) := by
                    apply Real.exp_le_exp.mpr
                    have hgeom : ∑ m ∈ Finset.range N, ‖qn‖ ^ (m + 1) =
                        ‖qn‖ * ∑ m ∈ Finset.range N, ‖qn‖ ^ m := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
                    rw [hgeom, geom_sum_eq hqn1.ne]
                    have hdiv : (‖qn‖ ^ N - 1) / (‖qn‖ - 1) ≤ 2 := by
                      rw [show (‖qn‖ ^ N - 1) / (‖qn‖ - 1) = (1 - ‖qn‖ ^ N) / (1 - ‖qn‖) by
                        rw [← neg_sub (1 : ℝ) (‖qn‖ ^ N), ← neg_sub (1 : ℝ) ‖qn‖, neg_div_neg_eq]]
                      rw [div_le_iff₀ (by linarith)]
                      have : 0 ≤ ‖qn‖ ^ N := pow_nonneg (norm_nonneg qn) N
                      linarith
                    nlinarith [norm_nonneg qn]
            linarith [hind N, hQ_le]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
          have hnorm0 : Tendsto (fun n : ℕ ↦ ‖ee (seq n : ℂ)‖) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp hq_tend
          have h2 : Tendsto (fun n : ℕ ↦ 2 * ‖ee (seq n : ℂ)‖) atTop (𝓝 0) := by
            simpa using hnorm0.const_mul 2
          have := ((Real.continuous_exp.tendsto 0).comp h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
          simpa using this
        exact hcomp
      have hdiv_lim : Tendsto (fun n : ℕ ↦ E₄ (seq n) ^ 3 /
          (∏' m : ℕ, (1 - ee (seq n : ℂ) ^ (m + 1))) ^ 24) atTop (𝓝 (1 ^ 3 / 1 ^ 24)) :=
        (hE4_lim.pow 3).div (hprod_lim.pow 24) (by norm_num)
      simpa [hF_expr] using hdiv_lim
    have hlim1' : Tendsto (fun n : ℕ ↦ F (seq n)) atTop (𝓝 (Ψ 0)) := by
      simpa [hΨ_eq] using hlim1
    exact tendsto_nhds_unique hlim1' hlim2
  refine ⟨hJ1, hJ2, ⟨Ψ, hΨ_diff, hΨ_zero, fun z ↦ ?_⟩⟩
  rw [hΨ_eq z]
  simp only [F, ← mul_assoc, ee, ← Complex.exp_add]
  have h0 : 2 * ↑π * I * -(z : ℂ) + 2 * ↑π * I * (z : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- The dilated modular function `j_N(τ) = j(N τ)` (Lemma `7.9.3`). -/
noncomputable def jN (N : ℕ) (hN : 0 < N) (τ : ℍ) : ℂ :=
  jInv (scaleUHP N hN τ)

/-- Helper for Lemma `7.9.3`(b): cusp expansion of `j_N` at `σ' ∈ SL(2, ℤ)`. -/
private lemma jN_cusp_expansion_b {N : ℕ} (hN : 0 < N) (σ' : SL(2, ℤ)) :
    ∃ (g D' : ℕ) (b'' : ℤ) (c : ℕ → ℂ),
      0 < g ∧ 0 < D' ∧ g * D' = N ∧
      ∀ w : ℍ,
        HasSum (fun n : ℕ ↦ c n *
          ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)))
          (jN N hN (σ' • w)) := by
  obtain ⟨_, hJ2, ⟨Ψ, hΨ_diff, _, hΨ_eq⟩⟩ := j_facts
  set a : ℤ := σ' 0 0
  set b0 : ℤ := σ' 0 1
  set c0 : ℤ := σ' 1 0
  set d : ℤ := σ' 1 1
  have hdet : a * d - b0 * c0 = 1 := by
    have h := σ'.2; rw [Matrix.det_fin_two] at h; exact h
  let g : ℕ := Int.gcd ((N : ℤ) * a) c0
  have hg_dvd_Na : (g : ℤ) ∣ (N : ℤ) * a := Int.gcd_dvd_left _ _
  have hg_dvd_c : (g : ℤ) ∣ c0 := Int.gcd_dvd_right _ _
  have hg_dvd_N : g ∣ N := by
    have h1 : (g : ℤ) ∣ (N : ℤ) := by
      have : (N : ℤ) = ((N : ℤ) * a) * d - ((N : ℤ) * b0) * c0 := by linear_combination -(N : ℤ) * hdet
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hg_dvd_Na d) (dvd_mul_of_dvd_right hg_dvd_c _)
    exact Int.ofNat_dvd.mp h1
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_N hN
  let D' : ℕ := N / g
  have hgD' : g * D' = N := Nat.mul_div_cancel' hg_dvd_N
  have hD'_pos : 0 < D' := by
    by_contra h0
    have hD0 : D' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hD0, mul_zero] at hgD'
    exact hN.ne' hgD'.symm
  obtain ⟨u, hu⟩ := hg_dvd_Na
  obtain ⟨v, hv⟩ := hg_dvd_c
  have huv_gcd : Int.gcd u v = 1 := by
    have hmul : Int.gcd ((g : ℤ) * u) ((g : ℤ) * v) = g := by rw [← hu, ← hv]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hmul
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  let x : ℤ := Int.gcdA u v
  let y : ℤ := Int.gcdB u v
  have hbez : u * x + v * y = 1 := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [huv_gcd] at h
    simp only [Nat.cast_one] at h
    linarith
  let σ'' : SL(2, ℤ) := ⟨!![u, -y; v, x], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  let b'' : ℤ := x * ((N : ℤ) * b0) + y * d
  have hD'_eq : u * d - v * ((N : ℤ) * b0) = (D' : ℤ) := by
    have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    apply mul_left_cancel₀ hg_ne
    have hN_eq : (g : ℤ) * (D' : ℤ) = (N : ℤ) := by exact_mod_cast hgD'
    rw [hN_eq]
    linear_combination d * hu.symm - ((N : ℤ) * b0) * hv.symm + (N : ℤ) * hdet
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n Ψ 0
  refine ⟨g, D', b'', c, hg_pos, hD'_pos, hgD', fun w ↦ ?_⟩
  have hD'_posR : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'_pos
  have hD'_neC : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
  have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  let z : ℍ := ⟨((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ), by
    have hre : (((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ)).im =
        (g : ℝ) * (w : ℂ).im / (D' : ℝ) := by
      rw [← Complex.ofReal_natCast D', Complex.div_ofReal_im]
      simp [Complex.mul_im]
    rw [hre]; exact div_pos (mul_pos hg_posR w.im_pos) hD'_posR⟩
  have hz_val : (z : ℂ) = ((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ) := rfl
  have hact : scaleUHP N hN (σ' • w) = σ'' • z := by
    apply UpperHalfPlane.ext
    change (N : ℂ) * ((σ' • w : ℍ) : ℂ) = ((σ'' • z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden1 : (c0 : ℂ) * (w : ℂ) + (d : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ' w
    have hden2 : (v : ℂ) * (z : ℂ) + (x : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ'' z
    rw [hz_val] at hden2 ⊢
    change (N : ℂ) * (((a : ℂ) * (w : ℂ) + (b0 : ℂ)) / ((c0 : ℂ) * (w : ℂ) + (d : ℂ))) =
      ((u : ℂ) * (((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ)) + ((-y : ℤ) : ℂ)) /
        ((v : ℂ) * (((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ)) + (x : ℂ))
    have huC : (N : ℂ) * (a : ℂ) = (g : ℂ) * (u : ℂ) := by exact_mod_cast hu
    have hvC : (c0 : ℂ) = (g : ℂ) * (v : ℂ) := by exact_mod_cast hv
    have hbezC : (u : ℂ) * (x : ℂ) + (v : ℂ) * (y : ℂ) = 1 := by exact_mod_cast hbez
    have hb''C : (b'' : ℂ) = (x : ℂ) * ((N : ℂ) * (b0 : ℂ)) + (y : ℂ) * (d : ℂ) := by
      exact_mod_cast (rfl : b'' = x * ((N : ℤ) * b0) + y * d)
    have hD'C : (u : ℂ) * (d : ℂ) - (v : ℂ) * ((N : ℂ) * (b0 : ℂ)) = (D' : ℂ) := by
      exact_mod_cast hD'_eq
    have hnum_eq : (u : ℂ) * ((g : ℂ) * (w : ℂ) + (b'' : ℂ)) + ((-y : ℤ) : ℂ) * (D' : ℂ) =
        (N : ℂ) * ((a : ℂ) * (w : ℂ) + (b0 : ℂ)) := by
      push_cast; rw [hb''C, ← hD'C]
      linear_combination (N : ℂ) * (b0 : ℂ) * hbezC - (w : ℂ) * huC
    have hden_eq : (v : ℂ) * ((g : ℂ) * (w : ℂ) + (b'' : ℂ)) + (x : ℂ) * (D' : ℂ) =
        (c0 : ℂ) * (w : ℂ) + (d : ℂ) := by
      rw [hb''C, ← hD'C, hvC]
      linear_combination (d : ℂ) * hbezC
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
    have hmulD : (v : ℂ) * (((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ)) + (x : ℂ) =
        ((c0 : ℂ) * (w : ℂ) + (d : ℂ)) / (D' : ℂ) := by
      rw [← hden_eq]; field_simp [hD'_neC]
    have hnumD : (u : ℂ) * (((g : ℂ) * (w : ℂ) + (b'' : ℂ)) / (D' : ℂ)) + ((-y : ℤ) : ℂ) =
        (N : ℂ) * ((a : ℂ) * (w : ℂ) + (b0 : ℂ)) / (D' : ℂ) := by
      rw [← hnum_eq]; field_simp [hD'_neC]
    rw [hmulD, hnumD]; ring
  have hj_eq : jN N hN (σ' • w) = ee (-(z : ℂ)) * Ψ (ee (z : ℂ)) := by
    unfold jN; rw [hact, hJ2, hΨ_eq]
  rw [hj_eq]
  have hball_eq : Metric.ball (0 : ℂ) 1 = {q : ℂ | ‖q‖ < 1} := by ext q; simp [Metric.mem_ball]
  have hq_mem : ee (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact norm_ee_lt_one z.im_pos
  have htaylor := Complex.hasSum_taylorSeries_on_ball (hball_eq ▸ hΨ_diff) hq_mem
  have hsum := htaylor.mul_left (ee (-(z : ℂ)))
  refine hsum.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul, c]
  have hexp_eq : ee (-(z : ℂ)) * ee (z : ℂ) ^ n =
      ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
        ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)) := by
    simp only [ee, ← Complex.exp_nat_mul, ← Complex.exp_add]
    apply congr_arg Complex.exp
    rw [hz_val]; push_cast; field_simp [hD'_neC]; ring
  have h1 : (n.factorial : ℂ)⁻¹ * iteratedDeriv n Ψ 0 *
        ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
        ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)) =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n Ψ 0 * (ee (-(z : ℂ)) * ee (z : ℂ) ^ n) := by
    rw [hexp_eq]; ring
  rw [h1]; ring

/-- Helper for Lemma `7.9.3`(c): key identity for `N = k² N₀` and `σ 1 0 = k`. -/
private lemma jN_key_identity_c {N : ℕ} (hN : 0 < N)
    (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0) (hN_eq : N = k ^ 2 * N0) (σ : SL(2, ℤ))
    (hσ10 : σ 1 0 = (k : ℤ)) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} ∧ Ψ 0 = 1 ∧
      ∀ w : ℍ,
        let x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
        let ε : ℂ := ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ))
        jN N hN (σ • w) = ε⁻¹ * x⁻¹ * Ψ (ε * x) := by
  obtain ⟨_, hJ2, ⟨Ψ, hΨ_diff, hΨ_zero, hΨ_eq⟩⟩ := j_facts
  refine ⟨Ψ, hΨ_diff, hΨ_zero, fun w ↦ ?_⟩
  dsimp only
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hN0_ne : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hN0_posR : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr hN0
  let z : ℍ := ⟨(w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ), by
    have him : ((w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)).im =
        (w : ℂ).im / (N0 : ℝ) := by
      rw [Complex.add_im, ← Complex.ofReal_natCast N0, Complex.div_ofReal_im,
        ← Complex.ofReal_intCast (σ 1 1), ← Complex.ofReal_natCast (k * N0),
        Complex.div_ofReal_im, Complex.ofReal_im, zero_div, add_zero]
    rw [him]; exact div_pos w.im_pos hN0_posR⟩
  have hz_val : (z : ℂ) = (w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ) := rfl
  let M : ℤ := (k : ℤ) * (N0 : ℤ) * σ 0 0
  let γM : SL(2, ℤ) := ⟨!![M, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩
  have hact : scaleUHP N hN (σ • w) = γM • z := by
    apply UpperHalfPlane.ext
    change (N : ℂ) * ((σ • w : ℍ) : ℂ) = ((γM • z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden_ne : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ w
    have hdet : (σ 0 0 : ℂ) * (σ 1 1 : ℂ) - (σ 0 1 : ℂ) * (k : ℂ) = 1 := by
      have h := σ.2; rw [Matrix.det_fin_two, hσ10] at h; exact_mod_cast h
    have hNC : (N : ℂ) = (k : ℂ) ^ 2 * (N0 : ℂ) := by exact_mod_cast hN_eq
    change (N : ℂ) * (((σ 0 0 : ℂ) * (w : ℂ) + (σ 0 1 : ℂ)) /
        ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) =
      ((M : ℂ) * (z : ℂ) + (-1 : ℂ)) / ((1 : ℂ) * (z : ℂ) + (0 : ℂ))
    rw [one_mul, add_zero]
    have hz_eq : (z : ℂ) = ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) / ((k : ℂ) * (N0 : ℂ)) := by
      rw [hz_val]; push_cast; field_simp [hk_ne, hN0_ne]
    have hden_k : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) = (k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) := by
      rw [hσ10]; push_cast; rfl
    rw [hden_k] at hden_ne ⊢
    have hMC : (M : ℂ) = (k : ℂ) * (N0 : ℂ) * (σ 0 0 : ℂ) := by
      simp only [M]; push_cast; rfl
    have hnum_rhs : (M : ℂ) * (z : ℂ) + (-1 : ℂ) =
        (σ 0 0 : ℂ) * ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) - 1 := by
      rw [hMC, hz_eq]; field_simp [hk_ne, hN0_ne]; ring
    rw [hnum_rhs, hz_eq, hNC]
    field_simp [hk_ne, hN0_ne, hden_ne]
    linear_combination -hdet
  have hj_eq : jN N hN (σ • w) = ee (-(z : ℂ)) * Ψ (ee (z : ℂ)) := by
    unfold jN; rw [hact, hJ2, hΨ_eq]
  rw [hj_eq]
  have hzez : ee (z : ℂ) =
      ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)) * ee ((w : ℂ) / (N0 : ℂ)) := by
    rw [hz_val, ee_add, mul_comm]
  have hneg : ee (-(z : ℂ)) =
      (ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)))⁻¹ * (ee ((w : ℂ) / (N0 : ℂ)))⁻¹ := by
    have h1 : ee (-(z : ℂ)) = (ee (z : ℂ))⁻¹ := by simp [ee, Complex.exp_neg]
    rw [h1, hzez, mul_inv, mul_comm]
  rw [hzez, hneg]

/-- **Lemma 7.9.3** (`p6:lem:jN`). Properties of `j_N(τ) = j(N τ)` at the cusps:
(a) holomorphic on `ℍ` and `Γ₀(N)`-invariant;
(b) cusp expansion at every `σ' ∈ SL(2, ℤ)` with `g D' = N`;
(c) key identity for `N = k² N₀` and `σ = !![h, b; k, d] ∈ SL(2, ℤ)`. -/
theorem jN_cusps {N : ℕ} (hN : 0 < N) :
    (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)
        {z : ℂ | 0 < z.im} ∧
      ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, jN N hN (γ • τ) = jN N hN τ) ∧
    (∀ σ' : SL(2, ℤ), ∃ (g D' : ℕ) (b'' : ℤ) (c : ℕ → ℂ),
      0 < g ∧ 0 < D' ∧ g * D' = N ∧
      ∀ w : ℍ,
        HasSum (fun n : ℕ ↦ c n *
          ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)))
          (jN N hN (σ' • w))) ∧
    (∀ (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0) (hN_eq : N = k ^ 2 * N0) (σ : SL(2, ℤ)),
      σ 1 0 = (k : ℤ) →
      ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} ∧ Ψ 0 = 1 ∧
        ∀ w : ℍ,
          let x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
          let ε : ℂ := ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ))
          jN N hN (σ • w) = ε⁻¹ * x⁻¹ * Ψ (ε * x)) := by
  obtain ⟨hJ1, hJ2, _⟩ := j_facts
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Part (a)
  have ha1 : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im} := by
    have hcomp : DifferentiableOn ℂ
        ((fun w : ℂ ↦ if hw : 0 < w.im then jInv ⟨w, hw⟩ else 0) ∘ (fun z : ℂ ↦ (N : ℂ) * z))
        {z : ℂ | 0 < z.im} := by
      refine hJ1.comp ((differentiable_id.const_mul (N : ℂ)).differentiableOn) fun z hz ↦ ?_
      change 0 < ((N : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos hN_posR hz
    refine hcomp.congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    have hNz : 0 < ((N : ℂ) * z).im := by simpa [Complex.mul_im] using mul_pos hN_posR hz'
    simp only [Function.comp_apply, dif_pos hz', dif_pos hNz, jN, scaleUHP]
  have ha2 : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, jN N hN (γ • τ) = jN N hN τ := by
    intro γ hγ τ
    have hc_dvd : (N : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
    obtain ⟨c', hc'⟩ := hc_dvd
    let γ1 : SL(2, ℤ) := ⟨!![γ 0 0, (N : ℤ) * γ 0 1; c', γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
      rw [hc'] at hdet; linarith⟩
    have hact : scaleUHP N hN (γ • τ) = γ1 • scaleUHP N hN τ := by
      apply UpperHalfPlane.ext
      change (N : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ1 • scaleUHP N hN τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      have hden_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
      have hcC : (γ 1 0 : ℂ) = (N : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
      have hden_eq : (c' : ℂ) * ((N : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) =
          (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by rw [hcC]; ring
      change (N : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
        ((γ 0 0 : ℂ) * ((N : ℂ) * (τ : ℂ)) + (((N : ℤ) * γ 0 1 : ℤ) : ℂ)) /
          ((c' : ℂ) * ((N : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ))
      rw [hden_eq]; field_simp [hden_ne]; push_cast; ring
    unfold jN
    rw [hact, hJ2]
  exact ⟨⟨ha1, ha2⟩, jN_cusp_expansion_b hN, jN_key_identity_c hN⟩

/-- Quadratic Gauss sum `G(h, m; k) = ∑_{r=0}^{k-1} e((h r² + m r) / k)` (Lemma `7.9.4`). -/
noncomputable def quadGaussSum (h m : ℤ) (k : ℕ) : ℂ :=
  ∑ r ∈ Finset.range k, ee (((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k : ℂ))

/-- Cusp Fourier coefficient `β_m` of `θ | σ` (Lemma `7.9.4`). -/
noncomputable def betaCoeff (h d m : ℤ) (k : ℕ) : ℂ :=
  ee (-(1 / 8 : ℂ)) / (Real.sqrt (2 * (k : ℝ)) : ℂ) * quadGaussSum h m k *
    ee (((m ^ 2 * d : ℤ) : ℂ) / (4 * (k : ℂ)))

/-- Helper: `0 < s.arg < π` when `0 < s.im`. -/
private lemma arg_mem_Ioo_of_im_pos {s : ℂ} (hs : 0 < s.im) : 0 < s.arg ∧ s.arg < π := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  have hsin : 0 < Real.sin s.arg := by
    have h := Complex.norm_mul_sin_arg s
    have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    nlinarith
  have hmem := Complex.arg_mem_Ioc s
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hnonpos : Real.sin s.arg ≤ 0 := by
      have : -s.arg ∈ Set.Icc 0 π := ⟨by linarith, by linarith [hmem.1]⟩
      have hsp := Real.sin_nonneg_of_mem_Icc this
      rw [Real.sin_neg] at hsp; linarith
    linarith
  · exact lt_of_le_of_ne hmem.2 fun heq ↦ by rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

/-- Helper: principal root identity `√(-i(kw+d)/(2k)) = e(-1/8)/√(2k) · √(kw+d)` when `k > 0, w ∈ ℍ`. -/
private lemma sqrtBranch_neg_I_div_two_k {k : ℕ} (hk : 0 < k) (d : ℤ) (w : ℍ) :
    sqrtBranch (-I * (((k : ℂ) * (w : ℂ) + (d : ℂ)) / (2 * (k : ℂ)))) =
      ee (-(1 / 8 : ℂ)) / (Real.sqrt (2 * (k : ℝ)) : ℂ) *
        sqrtBranch ((k : ℂ) * (w : ℂ) + (d : ℂ)) := by
  set s : ℂ := (k : ℂ) * (w : ℂ) + (d : ℂ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_im : 0 < s.im := by
    simp only [s, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_im, zero_mul, add_zero]
    exact mul_pos hk_pos w.im_pos
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h] at hs_im; simp at hs_im
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hsq2k_pos : (0 : ℝ) < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr h2k_pos
  have harg_s : 0 < s.arg ∧ s.arg < π := arg_mem_Ioo_of_im_pos hs_im
  have hsr : sqrtBranch s = cexp (Complex.log s / 2) := MockTheta.LerchSums.sqrtBranch_eq_exp hs_ne
  have hee_eq : ee (-(1 / 8 : ℂ)) = cexp (((-(π / 4) : ℝ) : ℂ) * I) := by
    simp only [ee]; congr 1; push_cast; ring
  have hrhs_re : 0 < (ee (-(1 / 8 : ℂ)) / (Real.sqrt (2 * (k : ℝ)) : ℂ) * sqrtBranch s).re := by
    rw [hee_eq, hsr, div_mul_eq_mul_div, ← Complex.exp_add, Complex.div_ofReal_re, Complex.exp_re]
    have him : (((-(π / 4) : ℝ) : ℂ) * I + Complex.log s / 2).im = s.arg / 2 - π / 4 := by
      simp [Complex.log_im]; ring
    rw [him]
    have hcos : 0 < Real.cos (s.arg / 2 - π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [harg_s.1, Real.pi_pos], by linarith [harg_s.2]⟩
    exact div_pos (mul_pos (Real.exp_pos _) hcos) hsq2k_pos
  apply MockTheta.LerchSums.sqrtBranch_eq_of_sq hrhs_re
  rw [mul_pow, div_pow, MockTheta.LerchSums.sqrtBranch_sq]
  have hee_sq : ee (-(1 / 8 : ℂ)) ^ 2 = -I := by
    simp only [ee, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (2 * π * I * -(1 / 8 : ℂ)) = -(π / 2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  have hsq2k : ((Real.sqrt (2 * (k : ℝ)) : ℂ)) ^ 2 = 2 * (k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h2k_pos.le]; push_cast; ring
  rw [hee_sq, hsq2k]
  ring

/-- Helper: `HasSum` for `thetaChar` on `ℍ`. -/
private lemma thetaChar_hasSum (α : ℝ) (β : ℂ) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ ee ((((n : ℝ) + α : ℝ) : ℂ) ^ 2 * (τ : ℂ) / 2 +
        (((n : ℝ) + α : ℝ) : ℂ) * β))
      (MockTheta.FifthOrderVector.Theta.thetaChar α β (τ : ℂ)) := by
  have hnorm : Summable (fun n : ℤ ↦
      ‖ee ((((n : ℝ) + α : ℝ) : ℂ) ^ 2 * (τ : ℂ) / 2 + (((n : ℝ) + α : ℝ) : ℂ) * β)‖) := by
    let c : ℝ := |α| * (τ : ℂ).im + |β.im|
    have h2 := summable_pow_mul_jacobiTheta₂_term_bound c τ.im_pos 0
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (h2.mul_left (Real.exp (π * (2 * |α| * |β.im|))))
    have hre : (2 * π * I * ((((n : ℝ) + α : ℝ) : ℂ) ^ 2 * (τ : ℂ) / 2 +
        (((n : ℝ) + α : ℝ) : ℂ) * β)).re =
        -π * ((n : ℝ) + α) ^ 2 * (τ : ℂ).im - 2 * π * ((n : ℝ) + α) * β.im := by
      simp [Complex.mul_re, Complex.mul_im, sq]; ring
    simp only [ee, Complex.norm_exp, hre, pow_zero, one_mul]
    rw [← Real.exp_add, Real.exp_le_exp]
    have hτ : 0 < (τ : ℂ).im := τ.im_pos
    have h1 : -(2 * ((n : ℝ) + α) * β.im) ≤ 2 * |(n : ℝ)| * |β.im| + 2 * |α| * |β.im| := by
      have hab : -(((n : ℝ) + α) * β.im) ≤ |((n : ℝ) + α) * β.im| := neg_le_abs _
      rw [abs_mul] at hab
      have htri : |(n : ℝ) + α| ≤ |(n : ℝ)| + |α| := abs_add_le _ _
      nlinarith [abs_nonneg β.im]
    have h2' : -((n : ℝ) + α) ^ 2 * (τ : ℂ).im ≤
        -(n : ℝ) ^ 2 * (τ : ℂ).im + 2 * |(n : ℝ)| * (|α| * (τ : ℂ).im) := by
      have hab : -((n : ℝ) * α) ≤ |(n : ℝ) * α| := neg_le_abs _
      rw [abs_mul] at hab
      have hsq : 0 ≤ α ^ 2 * (τ : ℂ).im := mul_nonneg (sq_nonneg α) hτ.le
      nlinarith
    have hpi := Real.pi_pos
    change -π * ((n : ℝ) + α) ^ 2 * (τ : ℂ).im - 2 * π * ((n : ℝ) + α) * β.im ≤
      π * (2 * |α| * |β.im|) + -π * ((τ : ℂ).im * (n : ℝ) ^ 2 - 2 * c * ((|n| : ℤ) : ℝ))
    rw [Int.cast_abs]
    simp only [c]
    nlinarith
  exact hnorm.of_norm.hasSum

/-- Explicit folded coefficient sequence `b_n` for `∑_{m ∈ ℤ} a_m e(m² w / 4) = ∑_{n ≥ 0} b_n e((n/4) w)`. -/
private def foldSqCoeff (a : ℤ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then a 0
  else if (Nat.sqrt n) ^ 2 = n then a (Nat.sqrt n : ℤ) + a (-(Nat.sqrt n : ℤ))
  else 0

/-- Helper: folding `HasSum (fun m : ℤ ↦ a m * ee (m^2 * w / 4)) S` into `ℕ` with `foldSqCoeff a`. -/
private lemma hasSum_foldSqCoeff {a : ℤ → ℂ} {w : ℍ} {S : ℂ}
    (hS : HasSum (fun m : ℤ ↦ a m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4)) S) :
    HasSum (fun n : ℕ ↦ foldSqCoeff a n * ee (((0 + (n : ℚ) / 4 : ℚ) : ℂ) * (w : ℂ))) S := by
  let f : ℤ → ℂ := fun m ↦ a m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4)
  let g : ℕ → ℂ := fun n ↦ foldSqCoeff a n * ee (((0 + (n : ℚ) / 4 : ℚ) : ℂ) * (w : ℂ))
  have hfg : ∀ m : ℕ,
      g (m ^ 2) = if m = 0 then f 0 else f (m : ℤ) + f (-(m : ℤ)) := by
    intro m
    have hsq_rt : Nat.sqrt (m ^ 2) = m := Nat.sqrt_eq' m
    have heq_e : ee (((0 + ((m ^ 2 : ℕ) : ℚ) / 4 : ℚ) : ℂ) * (w : ℂ)) =
        ee ((m : ℂ) ^ 2 * (w : ℂ) / 4) := by
      congr 1; push_cast; ring
    have heq_e_neg : ee ((-(m : ℤ) : ℂ) ^ 2 * (w : ℂ) / 4) =
        ee ((m : ℂ) ^ 2 * (w : ℂ) / 4) := by
      congr 1; push_cast; ring
    rcases m with _ | m
    · simp [g, foldSqCoeff, f]
    · have hne0 : (m + 1) ^ 2 ≠ 0 := by positivity
      simp only [g, foldSqCoeff, hne0, ↓reduceIte, hsq_rt, Nat.succ_ne_zero, f, heq_e, heq_e_neg]
      push_cast; ring
  have hzero_nonsq : ∀ n : ℕ, (∀ m : ℕ, n ≠ m ^ 2) → g n = 0 := by
    intro n hn
    have hn0 : n ≠ 0 := fun h ↦ hn 0 (by simpa using h)
    have hnsq : (Nat.sqrt n) ^ 2 ≠ n := fun h ↦ hn (Nat.sqrt n) h.symm
    simp [g, foldSqCoeff, hn0, hnsq]
  have hfib : ∀ n : ℕ, HasSum (fun m : { m : ℤ // m.natAbs ^ 2 = n } ↦ f m.1) (g n) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      haveI : Fintype { m : ℤ // m.natAbs ^ 2 = 0 } :=
        Fintype.ofList [⟨0, by norm_num⟩] fun ⟨m, hm⟩ ↦ by
          simp only [List.mem_singleton, Subtype.mk.injEq]
          have : m.natAbs = 0 := by nlinarith
          exact Int.natAbs_eq_zero.mp this
      have hfin : (Finset.univ : Finset { m : ℤ // m.natAbs ^ 2 = 0 }) = {⟨0, by norm_num⟩} := by
        ext ⟨m, hm⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        have : m.natAbs = 0 := by nlinarith
        exact Int.natAbs_eq_zero.mp this
      have h1 := hasSum_fintype (fun m : { m : ℤ // m.natAbs ^ 2 = 0 } ↦ f m.1)
      rw [hfin, Finset.sum_singleton] at h1
      simpa [g, foldSqCoeff, f] using h1
    · by_cases hsq : (Nat.sqrt n) ^ 2 = n
      · set m0 : ℕ := Nat.sqrt n
        have hm0_pos : 0 < m0 := by
          by_contra h; push Not at h; have : m0 = 0 := by omega
          rw [this] at hsq; norm_num at hsq; exact hn0 hsq.symm
        let e1 : { m : ℤ // m.natAbs ^ 2 = n } := ⟨(m0 : ℤ), by simpa using hsq⟩
        let e2 : { m : ℤ // m.natAbs ^ 2 = n } := ⟨-(m0 : ℤ), by simpa using hsq⟩
        have hne12 : e1 ≠ e2 := by
          intro heq
          have : (m0 : ℤ) = -(m0 : ℤ) := congrArg Subtype.val heq
          omega
        haveI : Fintype { m : ℤ // m.natAbs ^ 2 = n } :=
          Fintype.ofList [e1, e2] fun ⟨m, hm⟩ ↦ by
            have habs : m.natAbs = m0 := by
              have h1 : m.natAbs ^ 2 = m0 ^ 2 := hm.trans hsq.symm
              exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg m.natAbs) (Nat.cast_nonneg m0)).mp
                (by exact_mod_cast h1 : (m.natAbs : ℝ) ^ 2 = (m0 : ℝ) ^ 2)
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases Int.natAbs_eq m with hpos | hneg
            · left; ext; simp [e1]; omega
            · right; ext; simp [e2]; omega
        have hfin : (Finset.univ : Finset { m : ℤ // m.natAbs ^ 2 = n }) = {e1, e2} := by
          ext ⟨m, hm⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have habs : m.natAbs = m0 := by
            have h1 : m.natAbs ^ 2 = m0 ^ 2 := hm.trans hsq.symm
            exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg m.natAbs) (Nat.cast_nonneg m0)).mp
              (by exact_mod_cast h1 : (m.natAbs : ℝ) ^ 2 = (m0 : ℝ) ^ 2)
          rcases Int.natAbs_eq m with hpos | hneg
          · left; ext; simp [e1]; omega
          · right; ext; simp [e2]; omega
        have h1 := hasSum_fintype (fun m : { m : ℤ // m.natAbs ^ 2 = n } ↦ f m.1)
        rw [hfin, Finset.sum_pair hne12] at h1
        have heq_gn : f e1.1 + f e2.1 = g n := by
          have := hfg m0
          rw [hsq, if_neg hm0_pos.ne'] at this
          exact this.symm
        rwa [heq_gn] at h1
      · have : IsEmpty { m : ℤ // m.natAbs ^ 2 = n } := ⟨fun ⟨m, hm⟩ ↦ by
          have : Nat.sqrt n = m.natAbs := by rw [← hm]; exact Nat.sqrt_eq' m.natAbs
          rw [this] at hsq; exact hsq hm⟩
        have hgn0 : g n = 0 := hzero_nonsq n fun m hm ↦ by
          have : Nat.sqrt n = m := by rw [hm]; exact Nat.sqrt_eq' m
          rw [this] at hsq; exact hsq hm.symm
        rw [hgn0]
        exact hasSum_empty
  have hsigma : HasSum (fun p : Σ n : ℕ, { m : ℤ // m.natAbs ^ 2 = n } ↦ f p.2.1) S := by
    let eSig : (Σ n : ℕ, { m : ℤ // m.natAbs ^ 2 = n }) ≃ ℤ :=
      { toFun := fun p ↦ p.2.1
        invFun := fun m ↦ ⟨m.natAbs ^ 2, ⟨m, rfl⟩⟩
        left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by subst hm; rfl
        right_inv := fun _ ↦ rfl }
    exact (eSig.hasSum_iff).mpr hS
  exact hsigma.sigma hfib

/-- Helper: principal root of `-s` when `Im s > 0`: `√(-s) = -i √s`. -/
private lemma sqrtBranch_neg_of_im_pos {s : ℂ} (hs : 0 < s.im) :
    sqrtBranch (-s) = -I * sqrtBranch s := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  have harg_s : 0 < s.arg ∧ s.arg < π := arg_mem_Ioo_of_im_pos hs
  have hsr : sqrtBranch s = cexp (Complex.log s / 2) := MockTheta.LerchSums.sqrtBranch_eq_exp hs_ne
  have hrhs_re : 0 < (-I * sqrtBranch s).re := by
    rw [hsr]
    have hnegI : (-I : ℂ) = cexp (((-(π / 2) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_neg,
        Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    rw [hnegI, ← Complex.exp_add, Complex.exp_re]
    have him : (((-(π / 2) : ℝ) : ℂ) * I + Complex.log s / 2).im = s.arg / 2 - π / 2 := by
      simp [Complex.log_im]; ring
    rw [him]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg_s.1, Real.pi_pos], by linarith [harg_s.2]⟩)
  apply MockTheta.LerchSums.sqrtBranch_eq_of_sq hrhs_re
  rw [mul_pow, neg_sq, I_sq, MockTheta.LerchSums.sqrtBranch_sq]; ring

set_option maxHeartbeats 600000 in
-- Splits θ(σ'•w) into k' residue classes, applies θ S-law to each, and folds via Gauss sums.
/-- Helper for `theta_cusp_expansion`: coefficient bound and cusp Fourier series for `σ' 1 0 > 0`. -/
private lemma theta_cusp_expansion_pos (σ' : SL(2, ℤ)) (hk' : 0 < σ' 1 0) :
    let k' : ℕ := (σ' 1 0).natAbs
    (∀ m : ℤ, ‖betaCoeff (σ' 0 0) (σ' 1 1) m k'‖ ≤ Real.sqrt ((k' : ℝ) / 2)) ∧
    (∀ w : ℍ,
      HasSum (fun m : ℤ ↦ betaCoeff (σ' 0 0) (σ' 1 1) m k' * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
        (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ' w)) := by
  set k' : ℕ := (σ' 1 0).natAbs
  have hk'_eq : (k' : ℤ) = σ' 1 0 := Int.natAbs_of_nonneg hk'.le
  have hk'_pos : 0 < k' := Int.natAbs_pos.mpr hk'.ne'
  have hk'_posR : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
  have hk'_neC : (k' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
  set h : ℤ := σ' 0 0
  set d : ℤ := σ' 1 1
  -- Bound on `betaCoeff`
  have hbound : ∀ m : ℤ, ‖betaCoeff h d m k'‖ ≤ Real.sqrt ((k' : ℝ) / 2) := by
    intro m
    unfold betaCoeff
    rw [norm_mul, norm_mul, norm_div]
    have h1 : ‖ee (-(1 / 8 : ℂ))‖ = 1 := by
      rw [norm_ee]; simp
    have h2 : ‖ee (((m ^ 2 * d : ℤ) : ℂ) / (4 * (k' : ℂ)))‖ = 1 := by
      rw [norm_ee]
      have him : ((((m ^ 2 * d : ℤ) : ℂ) / (4 * (k' : ℂ)))).im = 0 := by
        rw [← Complex.ofReal_intCast, show (4 * (k' : ℂ)) = ((4 * (k' : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.div_ofReal_im, Complex.ofReal_im, zero_div]
      rw [him]; simp
    have h3 : ‖quadGaussSum h m k'‖ ≤ (k' : ℝ) := by
      unfold quadGaussSum
      calc ‖∑ r ∈ Finset.range k', ee (((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k' : ℂ))‖
          ≤ ∑ r ∈ Finset.range k', ‖ee (((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k' : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _r ∈ Finset.range k', (1 : ℝ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [norm_ee]
            have him : ((((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k' : ℂ))).im = 0 := by
              rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
                Complex.ofReal_im, zero_div]
            rw [him]; simp
        _ = (k' : ℝ) := by simp
    have h4 : ‖(Real.sqrt (2 * (k' : ℝ)) : ℂ)‖ = Real.sqrt (2 * (k' : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, h2, h4, mul_one]
    have hsq_pos : 0 < Real.sqrt (2 * (k' : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc 1 / Real.sqrt (2 * (k' : ℝ)) * ‖quadGaussSum h m k'‖
        ≤ 1 / Real.sqrt (2 * (k' : ℝ)) * (k' : ℝ) := by gcongr
      _ = Real.sqrt ((k' : ℝ) / 2) := by
          rw [one_div_mul_eq_div, div_eq_iff hsq_pos.ne', ← Real.sqrt_mul (by positivity)]
          have : (k' : ℝ) / 2 * (2 * (k' : ℝ)) = (k' : ℝ) ^ 2 := by ring
          rw [this, Real.sqrt_sq hk'_posR.le]
  -- Expansion of `slashHalf thetaZero σ' w`
  have hexp : ∀ w : ℍ,
      HasSum (fun m : ℤ ↦ betaCoeff h d m k' * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
        (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ' w) := by
    intro w
    set s : ℂ := (k' : ℂ) * (w : ℂ) + (d : ℂ)
    have hs_eq : (σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ) = s := by
      rw [← hk'_eq]; push_cast; rfl
    have hs_im : 0 < s.im := by
      simp only [s, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_im, zero_mul, add_zero]
      exact mul_pos hk'_posR w.im_pos
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs_im; simp at hs_im
    have hsq_s_ne : sqrtBranch s ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero hs_ne
    let z_c : ℂ := -1 / ((k' : ℂ) * s)
    have hz_im : 0 < z_c.im := by
      have h1 : z_c = -(1 / (k' : ℂ)) * s⁻¹ := by simp only [z_c]; field_simp [hk'_neC, hs_ne]
      rw [h1, show (-(1 / (k' : ℂ))) = ((-(1 / (k' : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im]
      have hns : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs_ne
      have : -(1 / (k' : ℝ)) * (-s.im / Complex.normSq s) = s.im / ((k' : ℝ) * Complex.normSq s) := by
        field_simp [hk'_posR.ne', hns.ne']
      rw [this]; positivity
    have hact : ((σ' • w : ℍ) : ℂ) = (h : ℂ) / (k' : ℂ) + z_c := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have hdet : (h : ℂ) * (d : ℂ) - (σ' 0 1 : ℂ) * (k' : ℂ) = 1 := by
        have hd := σ'.2; rw [Matrix.det_fin_two, ← hk'_eq] at hd; exact_mod_cast hd
      change ((h : ℂ) * (w : ℂ) + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ)) = _
      rw [hs_eq]
      simp only [z_c]
      field_simp [hk'_neC, hs_ne]
      simp only [s]; linear_combination -hdet
    let τ' : ℍ := ⟨s / (2 * (k' : ℂ)), by
      rw [show (2 * (k' : ℂ)) = ((2 * (k' : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_im]
      positivity⟩
    have h2k2z : 2 * (k' : ℂ) ^ 2 * z_c = -1 / (τ' : ℂ) := by
      change 2 * (k' : ℂ) ^ 2 * (-1 / ((k' : ℂ) * s)) = -1 / (s / (2 * (k' : ℂ)))
      field_simp [hk'_neC, hs_ne]
    have hsplit : thetaZero ((σ' • w : ℍ) : ℂ) =
        ∑ r ∈ Finset.range k',
          ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
            MockTheta.FifthOrderVector.Theta.thetaChar ((r : ℝ) / (k' : ℝ)) 0 (2 * (k' : ℂ) ^ 2 * z_c) := by
      have hθ_sum : HasSum (fun n : ℤ ↦ ee ((n : ℂ) ^ 2 * ((σ' • w : ℍ) : ℂ)))
          (thetaZero ((σ' • w : ℍ) : ℂ)) := by
        have h0 := thetaChar_hasSum 0 0 (scaleUHP 2 (by norm_num) (σ' • w))
        have h2v : ((scaleUHP 2 (by norm_num) (σ' • w) : ℍ) : ℂ) = 2 * ((σ' • w : ℍ) : ℂ) := rfl
        rw [h2v] at h0
        refine h0.congr_fun fun n ↦ ?_
        congr 1; push_cast; ring
      let eZ : Fin k' × ℤ ≃ ℤ :=
        { toFun := fun p ↦ (p.1 : ℤ) + (k' : ℤ) * p.2
          invFun := fun n ↦ (⟨(n % (k' : ℤ)).toNat, by
            have hlt := Int.emod_lt_of_pos n (by positivity : (0 : ℤ) < k')
            have hnn := Int.emod_nonneg n (by positivity : (k' : ℤ) ≠ 0)
            omega⟩, n / (k' : ℤ))
          left_inv := fun ⟨⟨r, hr⟩, l⟩ ↦ by
            ext
            · simp only [Fin.val_mk]
              have hmod : ((r : ℤ) + (k' : ℤ) * l) % (k' : ℤ) = (r : ℤ) := by
                rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
              rw [hmod]; omega
            · simp only
              have hdiv : ((r : ℤ) + (k' : ℤ) * l) / (k' : ℤ) = l := by
                rw [Int.add_mul_ediv_left _ _ (by positivity : (k' : ℤ) ≠ 0),
                  Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
              exact hdiv
          right_inv := fun n ↦ by
            have hnn := Int.emod_nonneg n (by positivity : (k' : ℤ) ≠ 0)
            simp only
            rw [Int.toNat_of_nonneg hnn]
            exact Int.emod_add_mul_ediv n (k' : ℤ) }
      have hprod_sum : HasSum (fun p : Fin k' × ℤ ↦
          ee (((eZ p : ℤ) : ℂ) ^ 2 * ((σ' • w : ℍ) : ℂ)))
          (thetaZero ((σ' • w : ℍ) : ℂ)) :=
        (eZ.hasSum_iff).mpr hθ_sum
      let z2k : ℍ := ⟨2 * (k' : ℂ) ^ 2 * z_c, by
        rw [show (2 * (k' : ℂ) ^ 2) = ((2 * (k' : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        positivity⟩
      have hinner : ∀ r : Fin k',
          HasSum (fun l : ℤ ↦ ee (((eZ (r, l) : ℤ) : ℂ) ^ 2 * ((σ' • w : ℍ) : ℂ)))
            (ee (((h * (r.1 : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
              MockTheta.FifthOrderVector.Theta.thetaChar ((r.1 : ℝ) / (k' : ℝ)) 0 (2 * (k' : ℂ) ^ 2 * z_c)) := by
        intro r
        have hth := (thetaChar_hasSum ((r.1 : ℝ) / (k' : ℝ)) 0 z2k).mul_left
          (ee (((h * (r.1 : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)))
        refine hth.congr_fun fun l ↦ ?_
        rw [hact, ← ee_add]
        have harg : (((h * (r.1 : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) +
            (((((l : ℝ) + (r.1 : ℝ) / (k' : ℝ) : ℝ) : ℂ) ^ 2 * (z2k : ℂ) / 2 +
              (((l : ℝ) + (r.1 : ℝ) / (k' : ℝ) : ℝ) : ℂ) * 0)) =
            ((eZ (r, l) : ℤ) : ℂ) ^ 2 * ((h : ℂ) / (k' : ℂ) + z_c) -
              (((h * (2 * (r.1 : ℤ) * l + (k' : ℤ) * l ^ 2) : ℤ) : ℂ)) := by
          change _ = (((r.1 : ℤ) + (k' : ℤ) * l : ℤ) : ℂ) ^ 2 * ((h : ℂ) / (k' : ℂ) + z_c) - _
          have hz2k_val : (z2k : ℂ) = 2 * (k' : ℂ) ^ 2 * z_c := rfl
          rw [hz2k_val]
          push_cast; field_simp [hk'_neC]; ring
        rw [harg, sub_eq_add_neg, ee_add]
        have hint : ee (-(((h * (2 * (r.1 : ℤ) * l + (k' : ℤ) * l ^ 2) : ℤ) : ℂ))) = 1 := by
          simp only [ee, ← Int.cast_neg]
          rw [mul_comm (2 * π * I)]
          exact Complex.exp_int_mul_two_pi_mul_I _
        rw [hint, mul_one]
      have hsigma_sum : HasSum (fun p : Σ _ : Fin k', ℤ ↦
          ee (((eZ (p.1, p.2) : ℤ) : ℂ) ^ 2 * ((σ' • w : ℍ) : ℂ)))
          (thetaZero ((σ' • w : ℍ) : ℂ)) :=
        (Equiv.sigmaEquivProd (Fin k') ℤ).hasSum_iff.mpr hprod_sum
      have hsum_fin := hsigma_sum.sigma hinner
      rw [hsum_fin.unique (hasSum_fintype _)]
      exact Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
        ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
          MockTheta.FifthOrderVector.Theta.thetaChar ((r : ℝ) / (k' : ℝ)) 0 (2 * (k' : ℂ) ^ 2 * z_c)) k'
    have hterm_sum : ∀ r ∈ Finset.range k',
        HasSum (fun m : ℤ ↦
            sqrtBranch (-I * (τ' : ℂ)) *
              ee (((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k' : ℂ)) *
              ee (((m ^ 2 * d : ℤ) : ℂ) / (4 * (k' : ℂ))) *
              ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
          (ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
            MockTheta.FifthOrderVector.Theta.thetaChar ((r : ℝ) / (k' : ℝ)) 0 (2 * (k' : ℂ) ^ 2 * z_c)) := by
      intro r _
      rw [h2k2z]
      have hS := MockTheta.FifthOrderVector.Theta.Slaw ((r : ℝ) / (k' : ℝ)) 0 τ'
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, show ee (0 : ℂ) = 1 by simp [ee],
        mul_one] at hS
      rw [hS]
      have hbase := (thetaChar_hasSum 0 (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ) τ').mul_left
        (ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) * sqrtBranch (-I * (τ' : ℂ)))
      have hrhs : ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
          (sqrtBranch (-I * (τ' : ℂ)) *
            MockTheta.FifthOrderVector.Theta.thetaChar 0 (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ) (τ' : ℂ)) =
          (ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) * sqrtBranch (-I * (τ' : ℂ))) *
            MockTheta.FifthOrderVector.Theta.thetaChar 0 (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ) (τ' : ℂ) := by ring
      rw [hrhs]
      refine hbase.congr_fun fun m ↦ ?_
      have hexp_m :
          ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
            ee ((((m : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (τ' : ℂ) / 2 +
              (((m : ℝ) + 0 : ℝ) : ℂ) * (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ)) =
          ee (((h * (r : ℤ) ^ 2 + m * (r : ℤ) : ℤ) : ℂ) / (k' : ℂ)) *
            ee (((m ^ 2 * d : ℤ) : ℂ) / (4 * (k' : ℂ))) *
            ee ((m : ℂ) ^ 2 * (w : ℂ) / 4) := by
        rw [← ee_add, ← ee_add, ← ee_add]
        apply congr_arg ee
        have hτ'_val : (τ' : ℂ) = s / (2 * (k' : ℂ)) := rfl
        rw [hτ'_val]
        simp only [s]; push_cast; field_simp [hk'_neC]; ring
      symm
      calc ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) * sqrtBranch (-I * (τ' : ℂ)) *
            ee ((((m : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (τ' : ℂ) / 2 +
              (((m : ℝ) + 0 : ℝ) : ℂ) * (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ))
          = sqrtBranch (-I * (τ' : ℂ)) *
              (ee (((h * (r : ℤ) ^ 2 : ℤ) : ℂ) / (k' : ℂ)) *
                ee ((((m : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (τ' : ℂ) / 2 +
                  (((m : ℝ) + 0 : ℝ) : ℂ) * (((r : ℝ) / (k' : ℝ) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp_m]; ring
    have htotal := hasSum_sum hterm_sum
    rw [← hsplit] at htotal
    have hmul := htotal.mul_left (sqrtBranch s)⁻¹
    have hslash_eq : (sqrtBranch s)⁻¹ * thetaZero ((σ' • w : ℍ) : ℂ) =
        slashHalf (fun z ↦ thetaZero (z : ℂ)) σ' w := by
      unfold slashHalf; rw [hs_eq]
    rw [hslash_eq] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    have hrt : sqrtBranch (-I * (τ' : ℂ)) =
        ee (-(1 / 8 : ℂ)) / (Real.sqrt (2 * (k' : ℝ)) : ℂ) * sqrtBranch s :=
      sqrtBranch_neg_I_div_two_k hk'_pos d w
    simp only [betaCoeff, quadGaussSum, hrt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    field_simp [hsq_s_ne]
  exact ⟨hbound, hexp⟩

set_option maxHeartbeats 400000 in
-- Combines coefficient bound, cusp Fourier series, non-vanishing at σ⁻¹•i, and Γ(4) cutter class.
/-- **Lemma 7.9.4** (`p6:lem:thetacusp`). Expansion of `θ(τ) = ∑_{n ∈ ℤ} e(n² τ)` at a cusp
`σ = !![h, b; k, d] ∈ SL(2, ℤ)` with `k ≥ 1`, coefficient bound `|β_m| ≤ √(k / 2)`, non-vanishing,
and membership of `θ` in the weight-`1/2` cutter class. -/
theorem theta_cusp_expansion {σ : SL(2, ℤ)} (hk : 0 < σ 1 0) :
    let k : ℕ := (σ 1 0).natAbs
    (∀ m : ℤ, ‖betaCoeff (σ 0 0) (σ 1 1) m k‖ ≤ Real.sqrt ((k : ℝ) / 2)) ∧
    (∀ w : ℍ,
      HasSum (fun m : ℤ ↦ betaCoeff (σ 0 0) (σ 1 1) m k * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
        (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w)) ∧
    (∃ w : ℍ, slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w ≠ 0) ∧
    WeaklyHolomorphicCutter 1 (fun z ↦ thetaZero (z : ℂ)) := by
  have hgeneral := theta_cusp_expansion_pos
  -- Extract parts (1) and (2) for `σ`
  have ⟨h1, h2⟩ := hgeneral σ hk
  -- Part (3): non-vanishing at `w = σ⁻¹ • I`
  have h3 : ∃ w : ℍ, slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w ≠ 0 := by
    refine ⟨σ⁻¹ • UpperHalfPlane.I, ?_⟩
    unfold slashHalf
    have hact : σ • (σ⁻¹ • UpperHalfPlane.I) = UpperHalfPlane.I := by
      rw [← mul_smul, mul_inv_cancel, one_smul]
    rw [hact]
    refine mul_ne_zero (inv_ne_zero (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ _))) ?_
    -- Show `(thetaZero I).re > 0`
    intro h0
    have hsum_I : HasSum (fun n : ℤ ↦ ((Real.exp (-2 * π * (n : ℝ) ^ 2) : ℝ) : ℂ))
        (thetaZero (UpperHalfPlane.I : ℂ)) := by
      have hs := thetaChar_hasSum 0 0 (scaleUHP 2 (by norm_num) UpperHalfPlane.I)
      have h2v : ((scaleUHP 2 (by norm_num) UpperHalfPlane.I : ℍ) : ℂ) = 2 * I := rfl
      rw [h2v] at hs
      refine hs.congr_fun fun n ↦ ?_
      simp only [ee, Complex.ofReal_exp]
      congr 1; push_cast; ring_nf; rw [I_sq]; ring
    have hre_sum : HasSum (fun n : ℤ ↦ Real.exp (-2 * π * (n : ℝ) ^ 2))
        (thetaZero (UpperHalfPlane.I : ℂ)).re := by
      have := Complex.reCLM.hasSum hsum_I
      exact this.congr_fun fun n ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]
    dsimp only at h0
    rw [h0, Complex.zero_re] at hre_sum
    have hpos : (0 : ℝ) < (0 : ℝ) := by
      have h0_pos : (0 : ℝ) < Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
      have hle : Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℤ, Real.exp (-2 * π * (n : ℝ) ^ 2) :=
        hre_sum.summable.le_tsum 0 fun n _ ↦ (Real.exp_pos _).le
      rw [hre_sum.tsum_eq] at hle
      linarith
    exact lt_irrefl 0 hpos
  -- Part (4): `WeaklyHolomorphicCutter 1 (fun z ↦ thetaZero z)`
  have h4 : WeaklyHolomorphicCutter 1 (fun z ↦ thetaZero (z : ℂ)) := by
    refine ⟨?_, 4, by norm_num, dvd_refl 4, ?_, ?_⟩
    · -- Holomorphy of `thetaZero` on `{z : ℂ | 0 < z.im}` via `jacobiTheta₂ 0 (2 * z)`
      have hθ_eq : ∀ z : ℂ, thetaZero z = jacobiTheta₂ 0 (2 * z) := by
        intro z
        unfold thetaZero MockTheta.FifthOrderVector.Theta.thetaChar jacobiTheta₂
        refine tsum_congr fun n ↦ ?_
        simp only [ee, jacobiTheta₂_term]
        congr 1; push_cast; ring
      have hdiff_j : DifferentiableOn ℂ (fun z : ℂ ↦ jacobiTheta₂ 0 (2 * z)) {z : ℂ | 0 < z.im} := by
        intro z hz
        have hz' : 0 < z.im := hz
        have h2z : 0 < (2 * z).im := by simp [Complex.mul_im]; linarith
        have hd := (differentiableAt_jacobiTheta₂_snd 0 h2z).comp z (differentiableAt_id.const_mul 2)
        exact hd.differentiableWithinAt
      refine hdiff_j.congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      simp only [hz', ↓reduceDIte, hθ_eq]
    · -- (W1): modularity on `Γ(4) ⊆ Γ₀(4)`
      intro A hA τ
      have hA0 : A ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem]
        exact ((CongruenceSubgroup.Gamma_mem).mp hA).2.2.1
      have hlaw := MockTheta.FifthOrderVector.Theta.theta_gamma0_four hA0 τ
      simpa using hlaw
    · -- (W2): cusp expansion at every `σ' ∈ SL(2, ℤ)` with `N' = 4`, `rσ = 0`
      intro σ'
      rcases lt_trichotomy (σ' 1 0) 0 with hneg | hzero | hpos
      · -- Case `σ' 1 0 < 0`: use `-σ'`
        have hpos' : 0 < (-σ') 1 0 := by
          change 0 < -(σ' 1 0); omega
        obtain ⟨hbnd, hexp'⟩ := hgeneral (-σ') hpos'
        set k' : ℕ := ((-σ') 1 0).natAbs
        have hslash_neg : ∀ w : ℍ,
            slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w =
              I * slashHalf (fun z ↦ thetaZero (z : ℂ)) (-σ') w := by
          intro w
          unfold slashHalfInt slashHalf
          rw [_root_.zpow_neg_one]
          have hact_neg : σ' • w = (-σ') • w := by
            apply UpperHalfPlane.ext
            simp only [UpperHalfPlane.coe_specialLinearGroup_apply,
              Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg]
            set a : ℂ := ((algebraMap ℤ ℝ (σ' 0 0) : ℝ) : ℂ)
            set b : ℂ := ((algebraMap ℤ ℝ (σ' 0 1) : ℝ) : ℂ)
            set c : ℂ := ((algebraMap ℤ ℝ (σ' 1 0) : ℝ) : ℂ)
            set d : ℂ := ((algebraMap ℤ ℝ (σ' 1 1) : ℝ) : ℂ)
            rw [show -a * (w : ℂ) + -b = -(a * (w : ℂ) + b) by ring,
              show -c * (w : ℂ) + -d = -(c * (w : ℂ) + d) by ring, neg_div_neg_eq]
          rw [hact_neg]
          set s' : ℂ := ((-σ') 1 0 : ℂ) * (w : ℂ) + ((-σ') 1 1 : ℂ)
          have hs'_im : 0 < s'.im := by
            have hk'_posR : (0 : ℝ) < (((-σ') 1 0 : ℤ) : ℝ) := Int.cast_pos.mpr hpos'
            simp only [s', Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
              zero_mul, add_zero]
            exact mul_pos hk'_posR w.im_pos
          have hs_eq : (σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ) = -s' := by
            simp only [s', Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]; ring
          rw [hs_eq, sqrtBranch_neg_of_im_pos hs'_im, mul_inv, inv_neg, inv_I, neg_neg]
          ring
        let b0 : ℤ → ℂ := fun m ↦ I * betaCoeff ((-σ') 0 0) ((-σ') 1 1) m k'
        refine ⟨0, foldSqCoeff b0, fun w ↦ ?_⟩
        rw [hslash_neg w]
        exact hasSum_foldSqCoeff (by simpa [b0, mul_assoc] using (hexp' w).mul_left I)
      · -- Case `σ' 1 0 = 0`: `σ' = ± T^n`, so `θ(σ' • w) = θ(w) = ∑_{m ∈ ℤ} e((2m)² w / 4)`
        have hdet : σ' 0 0 * σ' 1 1 = 1 := by
          have h := σ'.2; rw [Matrix.det_fin_two, hzero, mul_zero, sub_zero] at h; exact h
        have hd_unit : σ' 1 1 = 1 ∨ σ' 1 1 = -1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        have hact_shift : ∀ w : ℍ, ∃ m0 : ℤ, ((σ' • w : ℍ) : ℂ) = (w : ℂ) + (m0 : ℂ) := by
          intro w
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]
          rcases hd_unit with hd1 | hdm1
          · have ha1 : σ' 0 0 = 1 := by rw [hd1, mul_one] at hdet; exact hdet
            refine ⟨σ' 0 1, ?_⟩
            change ((σ' 0 0 : ℂ) * (w : ℂ) + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ)) = _
            rw [ha1, hzero, hd1]; simp
          · have ham1 : σ' 0 0 = -1 := by rw [hdm1] at hdet; linarith
            refine ⟨-(σ' 0 1), ?_⟩
            change ((σ' 0 0 : ℂ) * (w : ℂ) + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ)) = _
            rw [ham1, hzero, hdm1]; push_cast; ring
        have hθ_shift : ∀ (m0 : ℤ) (w : ℍ), thetaZero ((w : ℂ) + (m0 : ℂ)) = thetaZero (w : ℂ) := by
          intro m0 w
          have hT := MockTheta.FifthOrderVector.Theta.theta_T_W_V.1
          induction m0 using Int.induction_on with
          | zero => simp
          | succ n ih =>
            let w' : ℍ := ⟨(w : ℂ) + (n : ℂ), by simpa using w.im_pos⟩
            have h1 : (w : ℂ) + (((n : ℤ) + 1 : ℤ) : ℂ) = (w' : ℂ) + 1 := by
              change _ = ((w : ℂ) + (n : ℂ)) + 1; push_cast; ring
            rw [h1, hT w']; exact ih
          | pred n ih =>
            let w' : ℍ := ⟨(w : ℂ) - (n : ℂ) - 1, by simpa using w.im_pos⟩
            have h1 : (w : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) = (w' : ℂ) := by
              change _ = (w : ℂ) - (n : ℂ) - 1; push_cast; ring
            have h2 : (w' : ℂ) + 1 = (w : ℂ) + ((-(n : ℤ) : ℤ) : ℂ) := by
              change (w : ℂ) - (n : ℂ) - 1 + 1 = _; push_cast; ring
            rw [h1, ← hT w', h2]; exact ih
        let c0 : ℂ := (sqrtBranch (σ' 1 1 : ℂ))⁻¹
        let a0 : ℤ → ℂ := fun m ↦ if (2 : ℤ) ∣ m then c0 else 0
        refine ⟨0, foldSqCoeff a0, fun w ↦ ?_⟩
        obtain ⟨m0, hm0⟩ := hact_shift w
        have hslash_eq : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w = c0 * thetaZero (w : ℂ) := by
          unfold slashHalfInt
          dsimp only
          rw [_root_.zpow_neg_one, hzero, Int.cast_zero, zero_mul, zero_add, hm0, hθ_shift m0 w]
        rw [hslash_eq]
        have hbase : HasSum (fun n : ℤ ↦ c0 * ee ((n : ℂ) ^ 2 * (w : ℂ))) (c0 * thetaZero (w : ℂ)) := by
          have h0 := (thetaChar_hasSum 0 0 (scaleUHP 2 (by norm_num) w)).mul_left c0
          have h2v : ((scaleUHP 2 (by norm_num) w : ℍ) : ℂ) = 2 * (w : ℂ) := rfl
          rw [h2v] at h0
          refine h0.congr_fun fun n ↦ ?_
          congr 2; push_cast; ring
        have h2sum : HasSum (fun m : ℤ ↦ a0 m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
            (c0 * thetaZero (w : ℂ)) := by
          have hinj : Function.Injective (fun n : ℤ ↦ 2 * n) := fun a b h ↦ by dsimp only at h; omega
          have hsupp : ∀ m ∉ Set.range (fun n : ℤ ↦ 2 * n),
              a0 m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4) = 0 := by
            intro m hm
            have hndvd : ¬ (2 : ℤ) ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
            simp [a0, hndvd]
          rw [← Function.Injective.hasSum_iff hinj hsupp]
          refine hbase.congr_fun fun n ↦ ?_
          have h2n : (2 : ℤ) ∣ 2 * n := ⟨n, rfl⟩
          have hexp : ((2 * n : ℤ) : ℂ) ^ 2 * (w : ℂ) / 4 = (n : ℂ) ^ 2 * (w : ℂ) := by
            push_cast; ring
          simp only [Function.comp_apply, a0, h2n, ↓reduceIte, hexp]
        exact hasSum_foldSqCoeff h2sum
      · -- Case `σ' 1 0 > 0`
        obtain ⟨_, hexp'⟩ := hgeneral σ' hpos
        set k' : ℕ := (σ' 1 0).natAbs
        refine ⟨0, foldSqCoeff (fun m ↦ betaCoeff (σ' 0 0) (σ' 1 1) m k'), fun w ↦ ?_⟩
        have hslash_eq : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w =
            slashHalf (fun z ↦ thetaZero (z : ℂ)) σ' w := by
          unfold slashHalfInt slashHalf
          rw [_root_.zpow_neg_one]
        rw [hslash_eq]
        exact hasSum_foldSqCoeff (hexp' w)
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: iterated `dslope` Taylor splitting on the open unit disc `{z : ℂ | ‖z‖ < 1}`. -/
private lemma holo_disk_split (K : ℕ) :
    ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G {z : ℂ | ‖z‖ < 1} →
      ∃ (g : ℕ → ℂ) (R : ℂ → ℂ),
        g 0 = G 0 ∧
        DifferentiableOn ℂ R {z : ℂ | ‖z‖ < 1} ∧
        ∀ z : ℂ, ‖z‖ < 1 → G z = (∑ j ∈ Finset.range (K + 1), g j * z ^ j) + z ^ (K + 1) * R z := by
  have hmem0 : ({z : ℂ | ‖z‖ < 1} : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
    have hopen : IsOpen ({z : ℂ | ‖z‖ < 1} : Set ℂ) := by
      have : ({z : ℂ | ‖z‖ < 1} : Set ℂ) = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball]
      rw [this]; exact Metric.isOpen_ball
    exact hopen.mem_nhds (by simp)
  induction K with
  | zero =>
    intro G hG
    refine ⟨fun _ ↦ G 0, dslope G 0, rfl, (Complex.differentiableOn_dslope hmem0).mpr hG, fun z _ ↦ ?_⟩
    have h := sub_smul_dslope G 0 z
    simp only [sub_zero, smul_eq_mul] at h
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    linear_combination -h
  | succ K ih =>
    intro G hG
    have hG' : DifferentiableOn ℂ (dslope G 0) {z : ℂ | ‖z‖ < 1} :=
      (Complex.differentiableOn_dslope hmem0).mpr hG
    obtain ⟨g', R', _, hR', hsplit'⟩ := ih (dslope G 0) hG'
    let g : ℕ → ℂ := fun j ↦ match j with | 0 => G 0 | j + 1 => g' j
    refine ⟨g, R', rfl, hR', fun z hz ↦ ?_⟩
    have h0 := sub_smul_dslope G 0 z
    simp only [sub_zero, smul_eq_mul] at h0
    have h1 : G z = G 0 + z * dslope G 0 z := by linear_combination -h0
    have hsum : (∑ j ∈ Finset.range (K + 1), z * (g' j * z ^ j)) =
        ∑ j ∈ Finset.range (K + 1), g (j + 1) * z ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]; rw [pow_succ]; ring
    have hpow : z * (z ^ (K + 1) * R' z) = z ^ (K + 1 + 1) * R' z := by rw [pow_succ]; ring
    rw [h1, hsplit' z hz, mul_add, Finset.mul_sum, hsum, hpow]
    conv_rhs => rw [Finset.sum_range_succ']
    dsimp only [g]
    simp only [pow_zero, mul_one]
    ring

/-- Helper: any `HasSum (fun n : ℕ ↦ b n * ee ((n / M) * w)) (F w)` on `ℍ` implies `F` is
`M`-periodic and bounded for `Im w ≥ 1`. -/
private lemma periodic_and_bdd_of_hasSum_nat {M : ℕ} (hM : 0 < M) {F : ℍ → ℂ} {b : ℕ → ℂ}
    (hF : ∀ w : ℍ, HasSum (fun n : ℕ ↦ b n * ee (((n : ℂ) / (M : ℂ)) * (w : ℂ))) (F w)) :
    Function.Periodic (F ∘ UpperHalfPlane.ofComplex) ((M : ℝ) : ℂ) ∧
    UpperHalfPlane.IsBoundedAtImInfty F := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_neC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  constructor
  · intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + ((M : ℝ) : ℂ)).im := by simpa using hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw']
      have h1 := hF ⟨w + ((M : ℝ) : ℂ), hw'⟩
      have h2 := hF ⟨w, hw⟩
      have heq : (fun n : ℕ ↦ b n * ee (((n : ℂ) / (M : ℂ)) * (w + ((M : ℝ) : ℂ)))) =
          fun n : ℕ ↦ b n * ee (((n : ℂ) / (M : ℂ)) * w) := by
        funext n
        refine congrArg (b n * ·) ?_
        dsimp only [ee]
        rw [mul_add, mul_add, Complex.exp_add]
        have hM1 : 2 * π * I * (((n : ℂ) / (M : ℂ)) * ((M : ℝ) : ℂ)) = (n : ℂ) * (2 * π * I) := by
          rw [Complex.ofReal_natCast]; field_simp [hM_neC]
        rw [hM1, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      rw [heq] at h1
      exact h1.unique h2
    · have hw' : ¬ 0 < (w + ((M : ℝ) : ℂ)).im := by simpa using hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]
  · -- Bound `F w` for `Im w ≥ 1` using `HasSum` at `w₀ = (1/2) * I`
    let w₀ : ℍ := ⟨((1 / 2 : ℝ) : ℂ) * I, by simp⟩
    have h0 := (hF w₀).summable.tendsto_cofinite_zero
    have hbdd_seq : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ n : ℕ, ‖b n * ee (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖ ≤ B₀ := by
      have hev := h0.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      rw [Filter.eventually_cofinite] at hev
      let S : Finset ℕ := hev.toFinset
      let B₀ : ℝ := 1 + ∑ n ∈ S, ‖b n * ee (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖
      refine ⟨B₀, by positivity, fun n ↦ ?_⟩
      by_cases hn : n ∈ S
      · have hle : ‖b n * ee (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖ ≤
            ∑ m ∈ S, ‖b m * ee (((m : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hn
        linarith
      · have hball : b n * ee (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
          by_contra hnb
          exact hn (Set.Finite.mem_toFinset hev |>.mpr hnb)
        rw [Metric.mem_ball, dist_zero_right] at hball
        have hsum_nn : 0 ≤ ∑ m ∈ S, ‖b m * ee (((m : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
    obtain ⟨B₀, hB₀_pos, hB₀⟩ := hbdd_seq
    let r : ℝ := Real.exp (-π / (M : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hMR)
    have hgeom : Summable (fun n : ℕ ↦ B₀ * r ^ n) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left B₀
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨∑' n : ℕ, B₀ * r ^ n, 1, fun w hw ↦ ?_⟩
    have hw' : 1 ≤ (w : ℂ).im := hw
    have hterm_le : ∀ n : ℕ, ‖b n * ee (((n : ℂ) / (M : ℂ)) * (w : ℂ))‖ ≤ B₀ * r ^ n := by
      intro n
      have hn0 := hB₀ n
      have hnw₀ : ‖ee (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ))‖ = Real.exp (-π * (n : ℝ) / (M : ℝ)) := by
        rw [norm_ee]
        have him : (((n : ℂ) / (M : ℂ)) * (w₀ : ℂ)).im = ((n : ℝ) / (M : ℝ)) * (1 / 2) := by
          change (((n : ℂ) / (M : ℂ)) * (((1 / 2 : ℝ) : ℂ) * I)).im = _
          rw [show (n : ℂ) / (M : ℂ) = (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl]
          simp [Complex.mul_im]
        rw [him]; congr 1; ring
      have hnw : ‖ee (((n : ℂ) / (M : ℂ)) * (w : ℂ))‖ = Real.exp (-2 * π * (n : ℝ) * (w : ℂ).im / (M : ℝ)) := by
        rw [norm_ee]
        have him : (((n : ℂ) / (M : ℂ)) * (w : ℂ)).im = ((n : ℝ) / (M : ℝ)) * (w : ℂ).im := by
          rw [show (n : ℂ) / (M : ℂ) = (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl]
          simp [Complex.mul_im]
        rw [him]; congr 1; ring
      rw [norm_mul, hnw]
      rw [norm_mul, hnw₀] at hn0
      have hrn : r ^ n = Real.exp (-π * (n : ℝ) / (M : ℝ)) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrn]
      have hexp_split : Real.exp (-2 * π * (n : ℝ) * (w : ℂ).im / (M : ℝ)) ≤
          Real.exp (-π * (n : ℝ) / (M : ℝ)) * Real.exp (-π * (n : ℝ) / (M : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0 : 0 ≤ 2 * π * (n : ℝ) := by positivity
        have h1 : -2 * π * (n : ℝ) * (w : ℂ).im ≤ -2 * π * (n : ℝ) := by nlinarith [h0, hw']
        calc -2 * π * (n : ℝ) * (w : ℂ).im / (M : ℝ)
            ≤ (-2 * π * (n : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right h1 hMR.le
          _ = -π * (n : ℝ) / (M : ℝ) + -π * (n : ℝ) / (M : ℝ) := by ring
      calc ‖b n‖ * Real.exp (-2 * π * (n : ℝ) * (w : ℂ).im / (M : ℝ))
          ≤ ‖b n‖ * (Real.exp (-π * (n : ℝ) / (M : ℝ)) * Real.exp (-π * (n : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_split (norm_nonneg _)
        _ = (‖b n‖ * Real.exp (-π * (n : ℝ) / (M : ℝ))) * Real.exp (-π * (n : ℝ) / (M : ℝ)) := by ring
        _ ≤ B₀ * Real.exp (-π * (n : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hn0 (Real.exp_pos _).le
    have hsum_norm : Summable (fun n : ℕ ↦ ‖b n * ee (((n : ℂ) / (M : ℂ)) * (w : ℂ))‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← (hF w).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hgeom)

/-- Helper: `slashHalfInt 1 (fun z ↦ thetaZero z) σ'` is holomorphic on `ℍ` for every `σ' ∈ SL(2, ℤ)`. -/
private lemma slashHalfInt_thetaZero_holo (σ' : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ') := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  -- `thetaZero` is holomorphic on `ℍ`
  have hθ_diff : DifferentiableOn ℂ thetaZero {z : ℂ | 0 < z.im} := by
    have hθ_eq : ∀ z : ℂ, thetaZero z = jacobiTheta₂ 0 (2 * z) := fun z ↦ by
      unfold thetaZero MockTheta.FifthOrderVector.Theta.thetaChar jacobiTheta₂
      refine tsum_congr fun n ↦ ?_
      simp only [ee, jacobiTheta₂_term]; congr 1; push_cast; ring
    have hdiff_j : DifferentiableOn ℂ (fun z : ℂ ↦ jacobiTheta₂ 0 (2 * z)) {z : ℂ | 0 < z.im} := by
      intro z hz
      have h2z : 0 < (2 * z).im := by simp [Complex.mul_im]; linarith [show 0 < z.im from hz]
      exact ((differentiableAt_jacobiTheta₂_snd 0 h2z).comp z (differentiableAt_id.const_mul 2)).differentiableWithinAt
    exact hdiff_j.congr fun z _ ↦ hθ_eq z
  -- Möbius map `z ↦ (a z + b)/(c z + d)` is holomorphic on `{0 < z.im}` and maps it to itself
  let mob : ℂ → ℂ := fun z ↦
    ((σ' 0 0 : ℂ) * z + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ))
  have hmob_diff : DifferentiableOn ℂ mob {z : ℂ | 0 < z.im} :=
    ((differentiable_id.const_mul _).add_const _).differentiableOn.fun_div
      ((differentiable_id.const_mul _).add_const _).differentiableOn
      fun z hz ↦ MockTheta.LerchSums.j_ne_zero σ' ⟨z, hz⟩
  have hmob_maps : Set.MapsTo mob {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
    intro z hz
    have hval : mob z = ((σ' • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob]
    rw [hval]; exact (σ' • (⟨z, hz⟩ : ℍ)).im_pos
  -- `(sqrtBranch (c z + d))⁻¹` is holomorphic on `{0 < z.im}`
  have hsq_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (sqrtBranch ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ)))⁻¹) {z : ℂ | 0 < z.im} := by
    by_cases hzero : σ' 1 0 = 0
    · have hconst : (fun z : ℂ ↦ (sqrtBranch ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ)))⁻¹) =
          fun _ ↦ (sqrtBranch (σ' 1 1 : ℂ))⁻¹ := by
        funext z; simp [hzero]
      rw [hconst]; exact differentiableOn_const _
    · have hbase : DifferentiableOn ℂ (fun z : ℂ ↦ sqrtBranch ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ)))
          {z : ℂ | 0 < z.im} := by
        intro z hz
        have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (σ' 1 0 : ℂ) * w + (σ' 1 1 : ℂ)) z :=
          (differentiableAt_id.const_mul _).add_const _
        have hslit : (σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          right
          have him : ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ)).im = (σ' 1 0 : ℝ) * z.im := by
            simp [Complex.add_im, Complex.mul_im]
          rw [him]
          have hcR : (σ' 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hzero
          exact mul_ne_zero hcR (ne_of_gt hz)
        have hlog : DifferentiableAt ℂ
            (fun w : ℂ ↦ Complex.log ((σ' 1 0 : ℂ) * w + (σ' 1 1 : ℂ))) z :=
          DifferentiableAt.comp z (Complex.differentiableAt_log hslit) hlin
        have hcomp : DifferentiableAt ℂ
            (fun w : ℂ ↦ cexp (Complex.log ((σ' 1 0 : ℂ) * w + (σ' 1 1 : ℂ)) / 2)) z :=
          (hlog.div_const 2).cexp
        have hev : (fun w : ℂ ↦ cexp (Complex.log ((σ' 1 0 : ℂ) * w + (σ' 1 1 : ℂ)) / 2)) =ᶠ[𝓝 z]
            fun w : ℂ ↦ sqrtBranch ((σ' 1 0 : ℂ) * w + (σ' 1 1 : ℂ)) := by
          have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
          filter_upwards [hopen.mem_nhds hz] with w hw
          exact (MockTheta.LerchSums.sqrtBranch_eq_exp (MockTheta.LerchSums.j_ne_zero σ' ⟨w, hw⟩)).symm
        exact (hcomp.congr_of_eventuallyEq hev.symm).differentiableWithinAt
      exact hbase.inv fun z hz ↦ MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ' ⟨z, hz⟩)
  refine (hsq_diff.fun_mul (hθ_diff.comp hmob_diff hmob_maps)).congr fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz', slashHalfInt,
    _root_.zpow_neg_one]
  congr 2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob]

/-- Helper: `slashHalfInt 1 (fun z ↦ thetaZero z) σ'` always has a `q^{1/4}` expansion starting at `0`. -/
private lemma slashHalfInt_thetaZero_exp4 (σ' : SL(2, ℤ)) :
    ∃ b : ℕ → ℂ, ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ b n * ee (((n : ℂ) / 4) * (w : ℂ)))
        (slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w) := by
  have hgen := theta_cusp_expansion_pos
  have hconv : ∀ (b : ℕ → ℂ) (w : ℍ) (S : ℂ),
      HasSum (fun n : ℕ ↦ b n * ee (((0 + (n : ℚ) / 4 : ℚ) : ℂ) * (w : ℂ))) S →
      HasSum (fun n : ℕ ↦ b n * ee (((n : ℂ) / 4) * (w : ℂ))) S := by
    intro b w S h
    refine h.congr_fun fun n ↦ ?_
    congr 2; push_cast; ring
  rcases lt_trichotomy (σ' 1 0) 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-σ') 1 0 := by change 0 < -(σ' 1 0); omega
    obtain ⟨_, hexp'⟩ := hgen (-σ') hpos'
    set k' : ℕ := ((-σ') 1 0).natAbs
    refine ⟨foldSqCoeff (fun m ↦ I * betaCoeff ((-σ') 0 0) ((-σ') 1 1) m k'), fun w ↦ ?_⟩
    apply hconv
    have hslash_neg : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w =
        I * slashHalf (fun z ↦ thetaZero (z : ℂ)) (-σ') w := by
      unfold slashHalfInt slashHalf
      rw [_root_.zpow_neg_one]
      have hact_neg : σ' • w = (-σ') • w := by
        apply UpperHalfPlane.ext
        simp only [UpperHalfPlane.coe_specialLinearGroup_apply,
          Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg]
        set a : ℂ := ((algebraMap ℤ ℝ (σ' 0 0) : ℝ) : ℂ)
        set b : ℂ := ((algebraMap ℤ ℝ (σ' 0 1) : ℝ) : ℂ)
        set c : ℂ := ((algebraMap ℤ ℝ (σ' 1 0) : ℝ) : ℂ)
        set d : ℂ := ((algebraMap ℤ ℝ (σ' 1 1) : ℝ) : ℂ)
        rw [show -a * (w : ℂ) + -b = -(a * (w : ℂ) + b) by ring,
          show -c * (w : ℂ) + -d = -(c * (w : ℂ) + d) by ring, neg_div_neg_eq]
      rw [hact_neg]
      set s' : ℂ := ((-σ') 1 0 : ℂ) * (w : ℂ) + ((-σ') 1 1 : ℂ)
      have hs'_im : 0 < s'.im := by
        have hk'_posR : (0 : ℝ) < (((-σ') 1 0 : ℤ) : ℝ) := Int.cast_pos.mpr hpos'
        simp only [s', Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero]
        exact mul_pos hk'_posR w.im_pos
      have hs_eq : (σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ) = -s' := by
        simp only [s', Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]; ring
      rw [hs_eq, sqrtBranch_neg_of_im_pos hs'_im, mul_inv, inv_neg, inv_I, neg_neg]; ring
    rw [hslash_neg]
    exact hasSum_foldSqCoeff (by simpa [mul_assoc] using (hexp' w).mul_left I)
  · have hdet : σ' 0 0 * σ' 1 1 = 1 := by
      have h := σ'.2; rw [Matrix.det_fin_two, hzero, mul_zero, sub_zero] at h; exact h
    have hd_unit : σ' 1 1 = 1 ∨ σ' 1 1 = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    have hact_shift : ∀ w : ℍ, ∃ m0 : ℤ, ((σ' • w : ℍ) : ℂ) = (w : ℂ) + (m0 : ℂ) := by
      intro w
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      rcases hd_unit with hd1 | hdm1
      · have ha1 : σ' 0 0 = 1 := by rw [hd1, mul_one] at hdet; exact hdet
        refine ⟨σ' 0 1, ?_⟩
        change ((σ' 0 0 : ℂ) * (w : ℂ) + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ)) = _
        rw [ha1, hzero, hd1]; simp
      · have ham1 : σ' 0 0 = -1 := by rw [hdm1] at hdet; linarith
        refine ⟨-(σ' 0 1), ?_⟩
        change ((σ' 0 0 : ℂ) * (w : ℂ) + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * (w : ℂ) + (σ' 1 1 : ℂ)) = _
        rw [ham1, hzero, hdm1]; push_cast; ring
    have hθ_shift : ∀ (m0 : ℤ) (w : ℍ), thetaZero ((w : ℂ) + (m0 : ℂ)) = thetaZero (w : ℂ) := by
      intro m0 w
      have hT := MockTheta.FifthOrderVector.Theta.theta_T_W_V.1
      induction m0 using Int.induction_on with
      | zero => simp
      | succ n ih =>
        let w' : ℍ := ⟨(w : ℂ) + (n : ℂ), by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + (((n : ℤ) + 1 : ℤ) : ℂ) = (w' : ℂ) + 1 := by
          change _ = ((w : ℂ) + (n : ℂ)) + 1; push_cast; ring
        rw [h1, hT w']; exact ih
      | pred n ih =>
        let w' : ℍ := ⟨(w : ℂ) - (n : ℂ) - 1, by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) = (w' : ℂ) := by
          change _ = (w : ℂ) - (n : ℂ) - 1; push_cast; ring
        have h2 : (w' : ℂ) + 1 = (w : ℂ) + ((-(n : ℤ) : ℤ) : ℂ) := by
          change (w : ℂ) - (n : ℂ) - 1 + 1 = _; push_cast; ring
        rw [h1, ← hT w', h2]; exact ih
    let c0 : ℂ := (sqrtBranch (σ' 1 1 : ℂ))⁻¹
    let a0 : ℤ → ℂ := fun m ↦ if (2 : ℤ) ∣ m then c0 else 0
    refine ⟨foldSqCoeff a0, fun w ↦ ?_⟩
    apply hconv
    obtain ⟨m0, hm0⟩ := hact_shift w
    have hslash_eq : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w = c0 * thetaZero (w : ℂ) := by
      unfold slashHalfInt; dsimp only
      rw [_root_.zpow_neg_one, hzero, Int.cast_zero, zero_mul, zero_add, hm0, hθ_shift m0 w]
    rw [hslash_eq]
    have hbase : HasSum (fun n : ℤ ↦ c0 * ee ((n : ℂ) ^ 2 * (w : ℂ))) (c0 * thetaZero (w : ℂ)) := by
      have h0 := (thetaChar_hasSum 0 0 (scaleUHP 2 (by norm_num) w)).mul_left c0
      have h2v : ((scaleUHP 2 (by norm_num) w : ℍ) : ℂ) = 2 * (w : ℂ) := rfl
      rw [h2v] at h0
      refine h0.congr_fun fun n ↦ ?_
      congr 2; push_cast; ring
    have h2sum : HasSum (fun m : ℤ ↦ a0 m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4))
        (c0 * thetaZero (w : ℂ)) := by
      have hinj : Function.Injective (fun n : ℤ ↦ 2 * n) := fun a b h ↦ by dsimp only at h; omega
      have hsupp : ∀ m ∉ Set.range (fun n : ℤ ↦ 2 * n),
          a0 m * ee ((m : ℂ) ^ 2 * (w : ℂ) / 4) = 0 := by
        intro m hm
        have hndvd : ¬ (2 : ℤ) ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
        simp [a0, hndvd]
      rw [← Function.Injective.hasSum_iff hinj hsupp]
      refine hbase.congr_fun fun n ↦ ?_
      have h2n : (2 : ℤ) ∣ 2 * n := ⟨n, rfl⟩
      have hexp : ((2 * n : ℤ) : ℂ) ^ 2 * (w : ℂ) / 4 = (n : ℂ) ^ 2 * (w : ℂ) := by
        push_cast; ring
      simp only [Function.comp_apply, a0, h2n, ↓reduceIte, hexp]
    exact hasSum_foldSqCoeff h2sum
  · obtain ⟨_, hexp'⟩ := hgen σ' hpos
    set k' : ℕ := (σ' 1 0).natAbs
    refine ⟨foldSqCoeff (fun m ↦ betaCoeff (σ' 0 0) (σ' 1 1) m k'), fun w ↦ ?_⟩
    apply hconv
    have hslash_eq : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w =
        slashHalf (fun z ↦ thetaZero (z : ℂ)) σ' w := by
      unfold slashHalfInt slashHalf; rw [_root_.zpow_neg_one]
    rw [hslash_eq]
    exact hasSum_foldSqCoeff (hexp' w)

set_option maxHeartbeats 600000 in
/-- **Proposition 7.9.5** (`p6:prop:cutter`). Existence of a weakly holomorphic modular form
`θ_P(τ) = θ(τ) · p(j(N τ))` of weight `1/2` on `Γ₀(N)` matching a prescribed finite principal part
`P(w) = ∑_{ν ∈ E} C(ν) e(ν w)` (`E ⊂ ℚ_{≤ 0}`) at the cusp `σ(i∞) = h / k`. -/
theorem exists_cutter_with_principal_part (σ : SL(2, ℤ)) (hk : 0 < σ 1 0)
    (E : Finset ℚ) (hE : ∀ ν ∈ E, ν ≤ 0) (C : ℚ → ℂ)
    (N0 : ℕ) (hN0_pos : 0 < N0) (hN0_4 : 4 ∣ N0)
    (hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) :
    let k : ℕ := (σ 1 0).natAbs
    let N : ℕ := k ^ 2 * N0
    have hN : 0 < N := by
      have hkpos : 0 < k := Int.natAbs_pos.mpr (ne_of_gt hk)
      exact mul_pos (pow_pos hkpos 2) hN0_pos
    let P : ℍ → ℂ := fun w ↦ ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))
    ∃ p : Polynomial ℂ,
      let θP : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)
      (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θP ⟨z, hz⟩ else 0)
          {z : ℂ | 0 < z.im} ∧
        ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
          θP (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θP τ) ∧
      WeaklyHolomorphicCutter 1 θP ∧
      (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
        ‖slashHalf θP σ w - P w‖ ≤ K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
      (∀ (u : ℍ → ℂ) (εu : ℝ), 0 < εu →
        (∃ K' : ℝ, 0 < K' ∧ ∀ (y : ℝ) (hy : 1 ≤ y),
          let wy : ℍ := ⟨-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I, by
            have hy0 : (0 : ℝ) < y := by linarith
            simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
            rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
              Complex.ofReal_im, zero_div, neg_zero, zero_add]
            exact hy0⟩
          ‖slashHalf u σ wy - P wy‖ ≤ K' * Real.exp (-εu * y)) →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            u (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht) -
              θP (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht)
          else 0) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  classical
  dsimp only
  set k : ℕ := (σ 1 0).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (ne_of_gt hk)
  have hk_eq : (k : ℤ) = σ 1 0 := Int.natAbs_of_nonneg hk.le
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_neC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  set N : ℕ := k ^ 2 * N0
  have hN : 0 < N := mul_pos (pow_pos hk_pos 2) hN0_pos
  have hN_4 : 4 ∣ N := dvd_mul_of_dvd_right hN0_4 (k ^ 2)
  have hN0_posR : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr hN0_pos
  have hN0_neC : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0_pos.ne'
  obtain ⟨q0, hq0⟩ := hN0_4
  have hq0_pos : 0 < q0 := by omega
  set P : ℍ → ℂ := fun w ↦ ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))
  -- Step 1: Represent `slashHalf θ σ w = x ^ s₀ * Φ x` with `Φ` holomorphic on `{‖z‖ < 1}` and `Φ 0 ≠ 0`.
  obtain ⟨hβ_bnd, hβ_sum, ⟨w₀, hw₀_ne⟩, hθ_cut⟩ := theta_cusp_expansion hk
  let b4 : ℕ → ℂ := foldSqCoeff (fun m ↦ betaCoeff (σ 0 0) (σ 1 1) m k)
  have hb4_sum : ∀ w : ℍ, HasSum (fun n : ℕ ↦ b4 n * ee (((n : ℂ) / 4) * (w : ℂ)))
      (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w) := fun w ↦ by
    refine (hasSum_foldSqCoeff (hβ_sum w)).congr_fun fun n ↦ ?_
    congr 2; push_cast; ring
  have hex_nz : ∃ n : ℕ, b4 n ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := hb4_sum w₀
    simp only [hall, zero_mul] at h0
    exact hw₀_ne (h0.unique hasSum_zero)
  let n₀ : ℕ := Nat.find hex_nz
  have hn₀_ne : b4 n₀ ≠ 0 := Nat.find_spec hex_nz
  have hn₀_lt : ∀ n < n₀, b4 n = 0 := fun n hn ↦ by
    by_contra hne; exact Nat.find_min hex_nz hn hne
  let s₀ : ℕ := n₀ * q0
  let Hθ : ℍ → ℂ := fun w ↦
    ee (-(((n₀ : ℂ) / 4) * (w : ℂ))) * slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w
  have hHθ_sum : ∀ w : ℍ, HasSum (fun j : ℕ ↦ b4 (j + n₀) * ee (((j : ℂ) / 4) * (w : ℂ))) (Hθ w) := by
    intro w
    have hshift : HasSum (fun j : ℕ ↦ b4 (j + n₀) * ee ((((j + n₀ : ℕ) : ℂ) / 4) * (w : ℂ)))
        (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w) := by
      have h1 := (hasSum_nat_add_iff' n₀).mpr (hb4_sum w)
      have hzero : ∑ i ∈ Finset.range n₀, b4 i * ee (((i : ℂ) / 4) * (w : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hn₀_lt i (Finset.mem_range.mp hi), zero_mul]
      rwa [hzero, sub_zero] at h1
    have hmul := hshift.mul_left (ee (-(((n₀ : ℂ) / 4) * (w : ℂ))))
    refine hmul.congr_fun fun j ↦ ?_
    have hexp : ee (-(((n₀ : ℂ) / 4) * (w : ℂ))) * ee ((((j + n₀ : ℕ) : ℂ) / 4) * (w : ℂ)) =
        ee (((j : ℂ) / 4) * (w : ℂ)) := by
      rw [← ee_add]; congr 1; push_cast; ring
    symm
    calc ee (-(((n₀ : ℂ) / 4) * (w : ℂ))) * (b4 (j + n₀) * ee ((((j + n₀ : ℕ) : ℂ) / 4) * (w : ℂ)))
        = b4 (j + n₀) * (ee (-(((n₀ : ℂ) / 4) * (w : ℂ))) * ee ((((j + n₀ : ℕ) : ℂ) / 4) * (w : ℂ))) := by ring
      _ = b4 (j + n₀) * ee (((j : ℂ) / 4) * (w : ℂ)) := by rw [hexp]
  obtain ⟨hHθ_per, hHθ_bdd⟩ := periodic_and_bdd_of_hasSum_nat (by norm_num : 0 < 4) hHθ_sum
  have hHθ_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Hθ := by
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ ee (-(((n₀ : ℂ) / 4) * (w : ℂ)))) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ee (-(((n₀ : ℂ) / 4) * z))) {z : ℂ | 0 < z.im} :=
        (((differentiable_id.const_mul _).neg.const_mul _).cexp).differentiableOn
      refine hd.congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (slashHalf (fun z ↦ thetaZero (z : ℂ)) σ) := by
      have heq : slashHalf (fun z ↦ thetaZero (z : ℂ)) σ =
          slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ := by
        funext w; unfold slashHalf slashHalfInt; rw [_root_.zpow_neg_one]
      rw [heq]; exact slashHalfInt_thetaZero_holo σ
    exact h1.mul h2
  let Φ4 : ℂ → ℂ := UpperHalfPlane.cuspFunction (4 : ℝ) Hθ
  have hΦ4_diff : DifferentiableOn ℂ Φ4 {z : ℂ | ‖z‖ < 1} := fun z hz ↦
    (UpperHalfPlane.differentiableAt_cuspFunction (by norm_num : (0 : ℝ) < 4)
      hHθ_per hHθ_holo hHθ_bdd hz).differentiableWithinAt
  have hΦ4_eq : ∀ w : ℍ, Φ4 (ee ((w : ℂ) / 4)) = Hθ w := fun w ↦ by
    have hqp : Function.Periodic.qParam (4 : ℝ) (w : ℂ) = ee ((w : ℂ) / 4) := by
      simp [Function.Periodic.qParam, ee]; congr 1; ring
    rw [← hqp]
    exact UpperHalfPlane.eq_cuspFunction (f := Hθ) w (by norm_num) hHθ_per
  have hΦ4_zero : Φ4 0 = b4 n₀ := by
    have hcont : ContinuousAt Φ4 0 :=
      (UpperHalfPlane.differentiableAt_cuspFunction (by norm_num : (0 : ℝ) < 4)
        hHθ_per hHθ_holo hHθ_bdd (by simp)).continuousAt
    let seq : ℕ → ℍ := fun m ↦ ⟨((m + 1 : ℕ) : ℂ) * I, by simp; positivity⟩
    have hq_tend : Tendsto (fun m : ℕ ↦ ee ((seq m : ℂ) / 4)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun m : ℕ ↦ ‖ee ((seq m : ℂ) / 4)‖) =
          fun m : ℕ ↦ Real.exp (-(π / 2) * ((m + 1 : ℕ) : ℝ)) := by
        funext m; rw [norm_ee]; congr 1
        simp only [seq, show ((4 : ℂ)) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im,
          Complex.mul_im, Complex.natCast_re, Complex.I_im, mul_one, Complex.natCast_im,
          Complex.I_re, mul_zero, add_zero]
        ring
      rw [hnorm]
      refine Real.tendsto_exp_atBot.comp ?_
      exact Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim1 : Tendsto (fun m : ℕ ↦ Φ4 (ee ((seq m : ℂ) / 4))) atTop (𝓝 (Φ4 0)) :=
      hcont.tendsto.comp hq_tend
    have hlim2 : Tendsto (fun m : ℕ ↦ Hθ (seq m)) atTop (𝓝 (b4 n₀)) := by
      have hrest : ∀ m : ℕ, Hθ (seq m) - b4 n₀ =
          ∑' j : ℕ, b4 (j + 1 + n₀) * ee ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ)) := by
        intro m
        have h1 := (hasSum_nat_add_iff' 1).mpr (hHθ_sum (seq m))
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_div, zero_mul,
          show ee (0 : ℂ) = 1 by simp [ee], mul_one, zero_add] at h1
        exact h1.tsum_eq.symm
      -- Bound tail by `B1 * exp(-(π/2) * (m + 1))`
      have hb4_bdd : ∀ j : ℕ, ‖b4 j‖ ≤ 2 * Real.sqrt ((k : ℝ) / 2) := by
        intro j
        dsimp only [b4, foldSqCoeff]
        split_ifs
        · exact (hβ_bnd 0).trans (by linarith [Real.sqrt_nonneg ((k : ℝ) / 2)])
        · exact (norm_add_le _ _).trans (by linarith [hβ_bnd (Nat.sqrt j : ℤ), hβ_bnd (-(Nat.sqrt j : ℤ))])
        · simp; positivity
      set Mθ : ℝ := 2 * Real.sqrt ((k : ℝ) / 2)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun m : ℕ ↦ Mθ * (Real.exp (-(π / 2) * ((m + 1 : ℕ) : ℝ)) /
          (1 - Real.exp (-(π / 2))))) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · rw [hrest m]
        set r_m : ℝ := Real.exp (-(π / 2) * ((m + 1 : ℕ) : ℝ))
        have hrm_pos : 0 < r_m := Real.exp_pos _
        have hrm_le : r_m ≤ Real.exp (-(π / 2)) := by
          apply Real.exp_le_exp.mpr
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [Real.pi_pos]
        have hrm_lt1 : r_m < 1 := lt_of_le_of_lt hrm_le
          (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
        have hterm : ∀ j : ℕ, ‖b4 (j + 1 + n₀) * ee ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ))‖ ≤
            Mθ * r_m * r_m ^ j := by
          intro j
          rw [norm_mul, norm_ee]
          have him : ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ)).im =
              (((j + 1 : ℕ) : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) := by
            simp only [seq, show ((((j + 1 : ℕ) : ℂ) / 4)) = (((((j + 1 : ℕ) : ℝ) / 4 : ℝ) : ℂ)) by push_cast; rfl,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.natCast_re, Complex.I_im, mul_one, Complex.natCast_im, Complex.I_re]
          rw [him]
          have hexp : Real.exp (-2 * π * ((((j + 1 : ℕ) : ℝ) / 4) * ((m + 1 : ℕ) : ℝ))) =
              r_m * r_m ^ j := by
            rw [← pow_succ', show r_m ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * (-(π / 2) * ((m + 1 : ℕ) : ℝ))) by
              dsimp only [r_m]; rw [← Real.exp_nat_mul]]
            congr 1; ring
          rw [hexp, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hb4_bdd _) hrm_pos.le) (by positivity)
        have hgeom : Summable (fun j : ℕ ↦ Mθ * r_m * r_m ^ j) :=
          (summable_geometric_of_lt_one hrm_pos.le hrm_lt1).mul_left (Mθ * r_m)
        have hsum_n : Summable (fun j : ℕ ↦ ‖b4 (j + 1 + n₀) * ee ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ))‖) :=
          hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
        calc ‖∑' j : ℕ, b4 (j + 1 + n₀) * ee ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ))‖
            ≤ ∑' j : ℕ, ‖b4 (j + 1 + n₀) * ee ((((j + 1 : ℕ) : ℂ) / 4) * (seq m : ℂ))‖ :=
              norm_tsum_le_tsum_norm hsum_n
          _ ≤ ∑' j : ℕ, Mθ * r_m * r_m ^ j := hsum_n.tsum_le_tsum hterm hgeom
          _ = Mθ * r_m * (1 - r_m)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hrm_pos.le hrm_lt1]
          _ = Mθ * (r_m / (1 - r_m)) := by ring
          _ ≤ Mθ * (r_m / (1 - Real.exp (-(π / 2)))) := by
              have hden1 : 0 < 1 - Real.exp (-(π / 2)) := by
                have := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -(π / 2) < 0); linarith
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left hrm_pos.le hden1 (by linarith)
      · have h0 : Tendsto (fun m : ℕ ↦ Real.exp (-(π / 2) * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        simpa using (h0.div_const (1 - Real.exp (-(π / 2)))).const_mul Mθ
    simp_rw [hΦ4_eq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  let Φ : ℂ → ℂ := fun x ↦ Φ4 (x ^ q0)
  have hΦ_diff : DifferentiableOn ℂ Φ {x : ℂ | ‖x‖ < 1} := by
    refine hΦ4_diff.comp (differentiable_pow q0).differentiableOn fun x hx ↦ ?_
    change ‖x ^ q0‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx hq0_pos.ne'
  have hΦ_zero : Φ 0 = b4 n₀ := by
    dsimp only [Φ]; rw [zero_pow hq0_pos.ne', hΦ4_zero]
  have hΦ_ne : Φ 0 ≠ 0 := by rw [hΦ_zero]; exact hn₀_ne
  have hθ_factor : ∀ w : ℍ,
      slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w =
        ee ((w : ℂ) / (N0 : ℂ)) ^ s₀ * Φ (ee ((w : ℂ) / (N0 : ℂ))) := by
    intro w
    have hxq : ee ((w : ℂ) / (N0 : ℂ)) ^ q0 = ee ((w : ℂ) / 4) := by
      dsimp only [ee]; rw [← Complex.exp_nat_mul]; congr 1
      have hN0C : (N0 : ℂ) = 4 * (q0 : ℂ) := by exact_mod_cast hq0
      have hq0C : (q0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0_pos.ne'
      rw [hN0C]; field_simp [hq0C]
    have hxs : ee ((w : ℂ) / (N0 : ℂ)) ^ s₀ = ee (((n₀ : ℂ) / 4) * (w : ℂ)) := by
      dsimp only [s₀]; rw [pow_mul', hxq]; dsimp only [ee]; rw [← Complex.exp_nat_mul]; congr 1; ring
    dsimp only [Φ]
    rw [hxq, hΦ4_eq w, hxs]
    dsimp only [Hθ]
    rw [← mul_assoc, ← ee_add, add_neg_cancel, show ee (0 : ℂ) = 1 by simp [ee], one_mul]
  -- Step 2: Key identity for `jN N hN (σ • w)` from Lemma `7.9.3`(c)
  obtain ⟨⟨hjN_diff, hjN_inv⟩, hjN_cusp, hjN_key⟩ := jN_cusps hN
  obtain ⟨Ψ, hΨ_diff, hΨ_zero, hΨ_eq⟩ := hjN_key k N0 hk_pos hN0_pos rfl σ hk_eq.symm
  let ε : ℂ := ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ))
  have hε_norm : ‖ε‖ = 1 := by
    dsimp only [ε]; rw [norm_ee]
    have him : ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
        Complex.ofReal_im, zero_div]
    rw [him]; simp
  have hε_ne : ε ≠ 0 := fun h ↦ by rw [h, norm_zero] at hε_norm; norm_num at hε_norm
  -- Step 3: Inductive construction of `p : Polynomial ℂ` cancelling any Laurent tail `∑_{m < K} c m * x⁻¹ ^ m`
  have hind : ∀ (K : ℕ) (c : ℕ → ℂ),
      ∃ (p : Polynomial ℂ) (R : ℂ → ℂ),
        DifferentiableOn ℂ R {z : ℂ | ‖z‖ < 1} ∧ R 0 = 0 ∧
        ∀ w : ℍ,
          let x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
          slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * p.eval (jN N hN (σ • w)) -
            ∑ m ∈ Finset.range K, c m * (x⁻¹) ^ m = R x := by
    intro K
    induction K with
    | zero =>
      intro c
      refine ⟨0, fun _ ↦ 0, differentiableOn_const 0, rfl, fun w ↦ by simp⟩
    | succ K ih =>
      intro c
      let α : ℂ := c K * ε ^ (K + s₀) / Φ 0
      let q : Polynomial ℂ := Polynomial.C α * Polynomial.X ^ (K + s₀)
      let G : ℂ → ℂ := fun x ↦ (c K / Φ 0) * ((Ψ (ε * x)) ^ (K + s₀) * Φ x)
      have hG_diff : DifferentiableOn ℂ G {x : ℂ | ‖x‖ < 1} := by
        have hΨε : DifferentiableOn ℂ (fun x : ℂ ↦ Ψ (ε * x)) {x : ℂ | ‖x‖ < 1} := by
          refine hΨ_diff.comp (differentiable_id.const_mul ε).differentiableOn fun x hx ↦ ?_
          change ‖ε * x‖ < 1; rw [norm_mul, hε_norm, one_mul]; exact hx
        exact ((hΨε.pow (K + s₀)).fun_mul hΦ_diff).const_mul (c K / Φ 0)
      have hG_zero : G 0 = c K := by
        dsimp only [G]; rw [mul_zero, hΨ_zero, one_pow, one_mul, div_mul_cancel₀ _ hΦ_ne]
      obtain ⟨g, R₁, hg0, hR₁_diff, hG_split⟩ := holo_disk_split K G hG_diff
      have hg0_eq : g 0 = c K := hg0.trans hG_zero
      let c' : ℕ → ℂ := fun m ↦ c m - g (K - m)
      obtain ⟨p', R', hR'_diff, hR'_zero, hp'_eq⟩ := ih c'
      refine ⟨q + p', fun x ↦ x * R₁ x + R' x,
        (differentiableOn_id.fun_mul hR₁_diff).fun_add hR'_diff,
        by simp [hR'_zero], fun w ↦ ?_⟩
      dsimp only
      set x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
      have hx_ne : x ≠ 0 := Complex.exp_ne_zero _
      have hx_lt1 : ‖x‖ < 1 := by
        dsimp only [x]; apply norm_ee_lt_one
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; exact div_pos w.im_pos hN0_posR
      have hq_eval : slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * q.eval (jN N hN (σ • w)) =
          (x⁻¹) ^ K * G x := by
        rw [hθ_factor w, hΨ_eq w]
        dsimp only [q, α, G]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [mul_pow, mul_pow, inv_pow, inv_pow]
        have hε_canc : ε ^ (K + s₀) * (ε ^ (K + s₀))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero _ hε_ne)
        have hx_canc : x ^ s₀ * (x ^ (K + s₀))⁻¹ = (x⁻¹) ^ K := by
          rw [pow_add, mul_inv, ← mul_assoc, mul_comm (x ^ s₀) _, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hx_ne), mul_one, inv_pow]
        calc x ^ s₀ * Φ x * (c K * ε ^ (K + s₀) / Φ 0 *
                ((ε ^ (K + s₀))⁻¹ * (x ^ (K + s₀))⁻¹ * Ψ (ε * x) ^ (K + s₀)))
            = (x ^ s₀ * (x ^ (K + s₀))⁻¹) * (ε ^ (K + s₀) * (ε ^ (K + s₀))⁻¹) *
                (c K / Φ 0 * (Ψ (ε * x) ^ (K + s₀) * Φ x)) := by ring
          _ = (x⁻¹) ^ K * (c K / Φ 0 * (Ψ (ε * x) ^ (K + s₀) * Φ x)) := by
              rw [hx_canc, hε_canc, mul_one]
      have hG_x : (x⁻¹) ^ K * G x =
          c K * (x⁻¹) ^ K + (∑ m ∈ Finset.range K, g (K - m) * (x⁻¹) ^ m) + x * R₁ x := by
        rw [hG_split x hx_lt1, mul_add, Finset.mul_sum, Finset.sum_range_succ']
        have htail_pow : (x⁻¹) ^ K * (x ^ (K + 1) * R₁ x) = x * R₁ x := by
          rw [pow_succ, inv_pow]
          calc (x ^ K)⁻¹ * (x ^ K * x * R₁ x) = ((x ^ K)⁻¹ * x ^ K) * (x * R₁ x) := by ring
            _ = x * R₁ x := by rw [inv_mul_cancel₀ (pow_ne_zero _ hx_ne), one_mul]
        have h0_term : (x⁻¹) ^ K * (g 0 * x ^ 0) = c K * (x⁻¹) ^ K := by
          rw [hg0_eq, pow_zero, mul_one]; ring
        have hmid : (∑ j ∈ Finset.range K, (x⁻¹) ^ K * (g (j + 1) * x ^ (j + 1))) =
            ∑ m ∈ Finset.range K, g (K - m) * (x⁻¹) ^ m := by
          rw [← Finset.sum_range_reflect (fun m ↦ g (K - m) * (x⁻¹) ^ m) K]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjK : j < K := Finset.mem_range.mp hj
          have hsub : K - (K - 1 - j) = j + 1 := by omega
          rw [hsub]
          have hpow : (x⁻¹) ^ K * x ^ (j + 1) = (x⁻¹) ^ (K - 1 - j) := by
            have hK : K = (K - 1 - j) + (j + 1) := by omega
            have h1 : (x⁻¹) ^ (j + 1) * x ^ (j + 1) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hx_ne, one_pow]
            conv_lhs => rw [hK, pow_add, mul_assoc, h1, mul_one]
          calc (x⁻¹) ^ K * (g (j + 1) * x ^ (j + 1)) = g (j + 1) * ((x⁻¹) ^ K * x ^ (j + 1)) := by ring
            _ = g (j + 1) * (x⁻¹) ^ (K - 1 - j) := by rw [hpow]
        rw [htail_pow, h0_term, hmid]; ring
      rw [Polynomial.eval_add, mul_add, hq_eval, hG_x, Finset.sum_range_succ]
      have hspec := hp'_eq w
      dsimp only [c'] at hspec
      simp only [sub_mul, Finset.sum_sub_distrib] at hspec
      linear_combination hspec
  -- Step 4: Express `P w = ∑ m ∈ Finset.range (M + 1), cP m * x⁻¹ ^ m`
  have hex_nat : ∀ ν ∈ E, ∃ m : ℕ, ν = -((m : ℚ) / (N0 : ℚ)) := by
    intro ν hν
    obtain ⟨mZ, hmZ⟩ := hN0_int ν hν
    have hmZ_le : mZ ≤ 0 := by
      have h1 : (N0 : ℚ) * ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N0) (hE ν hν)
      rw [hmZ] at h1
      exact_mod_cast h1
    refine ⟨(-mZ).toNat, ?_⟩
    have hto : ((-mZ).toNat : ℚ) = -(mZ : ℚ) := by
      have h1 : ((-mZ).toNat : ℤ) = -mZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hto, neg_div, neg_neg, ← hmZ]
    have hN0Q : (N0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN0_pos.ne'
    field_simp [hN0Q]
  let idxE : ℚ → ℕ := fun ν ↦ if h : ν ∈ E then Classical.choose (hex_nat ν h) else 0
  let M : ℕ := E.sup idxE
  let cP : ℕ → ℂ := fun m ↦
    if -((m : ℚ) / (N0 : ℚ)) ∈ E then C (-((m : ℚ) / (N0 : ℚ))) else 0
  have hP_eq : ∀ w : ℍ, P w = ∑ m ∈ Finset.range (M + 1), cP m * ((ee ((w : ℂ) / (N0 : ℂ)))⁻¹) ^ m := by
    intro w
    let f : ℕ → ℚ := fun m ↦ -((m : ℚ) / (N0 : ℚ))
    have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
      dsimp only [f] at h
      have hN0Q : (0 : ℚ) < (N0 : ℚ) := Nat.cast_pos.mpr hN0_pos
      have h1 : (m₁ : ℚ) / (N0 : ℚ) = (m₂ : ℚ) / (N0 : ℚ) := by linarith
      have h2 : (m₁ : ℚ) = (m₂ : ℚ) := (div_left_inj₀ hN0Q.ne').mp h1
      exact_mod_cast h2
    have hE_sub : E ⊆ (Finset.range (M + 1)).image f := by
      intro ν hν
      refine Finset.mem_image.mpr ⟨idxE ν, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := idxE) hν)
      · dsimp only [idxE, f]; rw [dif_pos hν]; exact (Classical.choose_spec (hex_nat ν hν)).symm
    have hsum1 : ∑ m ∈ Finset.range (M + 1), cP m * ((ee ((w : ℂ) / (N0 : ℂ)))⁻¹) ^ m =
        ∑ ν ∈ (Finset.range (M + 1)).image f,
          (if ν ∈ E then C ν else 0) * ee ((ν : ℂ) * (w : ℂ)) := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hf_inj h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [cP, f]
      congr 1
      dsimp only [ee]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum1]
    dsimp only [P]
    symm
    rw [← Finset.sum_subset hE_sub]
    · refine Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
    · intro ν _ hν_notE; simp [hν_notE]
  -- Obtain `p` and holomorphic `R` with `R 0 = 0` from Step 3!
  obtain ⟨p, R, hR_diff, hR_zero, hp_match⟩ := hind (M + 1) cP
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · -- Step 1: holomorphy and `Γ₀(N)`-modularity of `θP`
    have hθ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z else 0)
        {z : ℂ | 0 < z.im} := hθ_cut.1
    have hθP_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z * p.eval (jN N hN ⟨z, hz⟩) else 0)
        {z : ℂ | 0 < z.im} := by
      have hp_jN : DifferentiableOn ℂ
          (fun z : ℂ ↦ p.eval (if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)) {z : ℂ | 0 < z.im} :=
        p.differentiable.differentiableOn.comp hjN_diff (Set.mapsTo_univ _ _)
      refine (hθ_diff.fun_mul hp_jN).congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      simp only [dite_eq_left hz']
    refine ⟨hθP_diff, fun γ hγ τ ↦ ?_⟩
    have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hN_dvd : (N : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hN_4) hN_dvd
    rw [hjN_inv γ hγ τ, MockTheta.FifthOrderVector.Theta.theta_gamma0_four hγ4 τ]
    ring
  · -- Step 2: `WeaklyHolomorphicCutter 1 θP`
    have hθ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z else 0)
        {z : ℂ | 0 < z.im} := hθ_cut.1
    have hθP_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z * p.eval (jN N hN ⟨z, hz⟩) else 0)
        {z : ℂ | 0 < z.im} := by
      have hp_jN : DifferentiableOn ℂ
          (fun z : ℂ ↦ p.eval (if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)) {z : ℂ | 0 < z.im} :=
        p.differentiable.differentiableOn.comp hjN_diff (Set.mapsTo_univ _ _)
      refine (hθ_diff.fun_mul hp_jN).congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      simp only [dite_eq_left hz']
    refine ⟨hθP_diff, N, hN, hN_4, ?_, ?_⟩
    · -- (W1) on `Γ(N) ⊆ Γ₀(N)`
      intro A hA τ
      have hA0 : A ∈ CongruenceSubgroup.Gamma0 N := by
        rw [CongruenceSubgroup.Gamma0_mem]
        exact ((CongruenceSubgroup.Gamma_mem).mp hA).2.2.1
      have hA4 : A ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hN_4)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma0_mem).mp hA0))
      dsimp only
      rw [zpow_one, zpow_one, hjN_inv A hA0 τ, MockTheta.FifthOrderVector.Theta.theta_gamma0_four hA4 τ]
      ring
    · -- (W2) at every cusp `σ' ∈ SL(2, ℤ)` using `UpperHalfPlane.cuspFunction N`
      intro σ'
      obtain ⟨g', D', b'', c_j, hg'_pos, hD'_pos, hmul', hj_sum⟩ := hjN_cusp σ'
      obtain ⟨b_θ, hθ_sum⟩ := slashHalfInt_thetaZero_exp4 σ'
      -- `J(w) := ee ((g'/D') * w) * jN N hN (σ' • w)` is `D'`-periodic (hence `N`-periodic), holo, bdd
      let J : ℍ → ℂ := fun w ↦ ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) * jN N hN (σ' • w)
      have hJ_sum : ∀ w : ℍ, HasSum (fun n : ℕ ↦
          (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ))) *
            ee (((((n * g' : ℕ) : ℂ) / (D' : ℂ))) * (w : ℂ))) (J w) := by
        intro w
        have h1 := (hj_sum w).mul_left (ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)))
        refine h1.congr_fun fun n ↦ ?_
        have hexp : ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
            ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)) =
            ee (((((n * g' : ℕ) : ℂ) / (D' : ℂ))) * (w : ℂ)) := by
          rw [← ee_add]; congr 1
          have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
          push_cast; field_simp [hD'_ne]; ring
        symm
        calc ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
              (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
                ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)))
            = (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ))) *
                (ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
                  ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))) := by ring
          _ = _ := by rw [hexp]
      -- Rewrite `J` as a `HasSum` over `m : ℕ` with period `D'` (supported on multiples of `g'`)
      let c_J : ℕ → ℂ := fun m ↦
        if g' ∣ m then c_j (m / g') * ee ((((((m / g' : ℕ) : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) else 0
      have hJ_sumD : ∀ w : ℍ, HasSum (fun m : ℕ ↦ c_J m * ee (((m : ℂ) / (D' : ℂ)) * (w : ℂ))) (J w) := by
        intro w
        have hinj : Function.Injective (fun n : ℕ ↦ n * g') :=
          fun a b h ↦ Nat.eq_of_mul_eq_mul_right hg'_pos h
        have hsupp : ∀ m ∉ Set.range (fun n : ℕ ↦ n * g'),
            c_J m * ee (((m : ℂ) / (D' : ℂ)) * (w : ℂ)) = 0 := by
          intro m hm
          have hnd : ¬ g' ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, by linarith⟩
          simp [c_J, hnd]
        rw [← Function.Injective.hasSum_iff hinj hsupp]
        refine (hJ_sum w).congr_fun fun n ↦ ?_
        have hdvd : g' ∣ n * g' := dvd_mul_left g' n
        have hdiv : (n * g') / g' = n := Nat.mul_div_cancel n hg'_pos
        simp only [Function.comp_apply, c_J, ite_eq_left hdvd, hdiv]
      obtain ⟨hJ_perD, hJ_bdd⟩ := periodic_and_bdd_of_hasSum_nat hD'_pos hJ_sumD
      obtain ⟨hθ_per4, hθ_bdd⟩ := periodic_and_bdd_of_hasSum_nat (by norm_num : 0 < 4) hθ_sum
      -- Let `d := p.natDegree`, `r₀ := (d * g' : ℚ) / D'`, `H(w) := ee (r₀ * w) * slashHalfInt 1 θP σ' w`
      let d : ℕ := p.natDegree
      let r₀ : ℚ := ((d * g' : ℕ) : ℚ) / (D' : ℚ)
      let H : ℍ → ℂ := fun w ↦
        ee ((r₀ : ℂ) * (w : ℂ)) * slashHalfInt 1 (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ' w
      have hH_expr : ∀ w : ℍ, H w =
          slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w *
            ∑ j ∈ Finset.range (d + 1),
              p.coeff j * ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) * (J w) ^ j := by
        intro w
        dsimp only [H, slashHalfInt]
        rw [Polynomial.eval_eq_sum_range]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [J, r₀]
        rw [mul_pow]
        have hexp : ee (((((d * g' : ℕ) : ℚ) / (D' : ℚ) : ℚ) : ℂ) * (w : ℂ)) =
            ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) *
              ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) ^ j := by
          dsimp only [ee]
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hdj : ((d - j : ℕ) : ℂ) + (j : ℂ) = (d : ℂ) := by exact_mod_cast Nat.sub_add_cancel hjle
          have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
          push_cast
          field_simp [hD'_ne]
          rw [← hdj]; ring
        rw [hexp]; ring
      -- `H` is `N`-periodic
      have hH_per : Function.Periodic (H ∘ UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
        have hper_mul : ∀ {f : ℍ → ℂ} {M : ℕ} (m : ℕ),
            Function.Periodic (f ∘ UpperHalfPlane.ofComplex) ((M : ℝ) : ℂ) →
            Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (((m * M : ℕ) : ℝ) : ℂ) := by
          intro f M m hf
          have h1 := hf.nat_mul m
          simpa [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using h1
        have hθ_perN : Function.Periodic ((slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ') ∘
            UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
          obtain ⟨qN, hqN⟩ := hN_4
          have h1 := hper_mul qN hθ_per4
          rwa [show qN * 4 = N by linarith] at h1
        have hJ_perN : Function.Periodic (J ∘ UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
          have h1 := hper_mul g' hJ_perD
          rwa [hmul'] at h1
        intro w
        by_cases hw : 0 < w.im
        · have hw' : 0 < (w + ((N : ℝ) : ℂ)).im := by simpa using hw
          simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
            UpperHalfPlane.ofComplex_apply_of_im_pos hw']
          rw [hH_expr, hH_expr]
          have hθ_w : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w + ((N : ℝ) : ℂ), hw'⟩ =
              slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w, hw⟩ := by
            have := hθ_perN w
            simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
              UpperHalfPlane.ofComplex_apply_of_im_pos hw'] using this
          have hJ_w : J ⟨w + ((N : ℝ) : ℂ), hw'⟩ = J ⟨w, hw⟩ := by
            have := hJ_perN w
            simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
              UpperHalfPlane.ofComplex_apply_of_im_pos hw'] using this
          rw [hθ_w, hJ_w]
          refine congrArg (slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w, hw⟩ * ·) ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine congrArg (fun u ↦ p.coeff j * u * J ⟨w, hw⟩ ^ j) ?_
          dsimp only [ee]
          rw [mul_add, mul_add, Complex.exp_add]
          have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
          have hNC : ((N : ℝ) : ℂ) = (g' : ℂ) * (D' : ℂ) := by
            rw [Complex.ofReal_natCast]; exact_mod_cast hmul'.symm
          have hmul_int : 2 * π * I * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * ((N : ℝ) : ℂ)) =
              ((((d - j) * g' * g' : ℕ) : ℂ) * (2 * π * I)) := by
            rw [hNC]; push_cast; field_simp [hD'_ne]
          rw [hmul_int, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        · have hw' : ¬ 0 < (w + ((N : ℝ) : ℂ)).im := by simpa using hw
          simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
            UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]
      -- `H` is `MDifferentiable` on `ℍ`
      have hH_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        have hθ_md : DifferentiableOn ℂ
            ((slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ') ∘ UpperHalfPlane.ofComplex)
            {z : ℂ | 0 < z.im} :=
          (UpperHalfPlane.mdifferentiable_iff.mp (slashHalfInt_thetaZero_holo σ'))
        let mob' : ℂ → ℂ := fun z ↦
          ((σ' 0 0 : ℂ) * z + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ))
        have hmob'_diff : DifferentiableOn ℂ mob' {z : ℂ | 0 < z.im} :=
          ((differentiable_id.const_mul _).add_const _).differentiableOn.fun_div
            ((differentiable_id.const_mul _).add_const _).differentiableOn
            fun z hz ↦ MockTheta.LerchSums.j_ne_zero σ' ⟨z, hz⟩
        have hmob'_maps : Set.MapsTo mob' {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
          have hval : mob' z = ((σ' • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := by
            rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob']
          rw [hval]; exact (σ' • (⟨z, hz⟩ : ℍ)).im_pos
        have hjN_comp : DifferentiableOn ℂ
            (fun z : ℂ ↦ p.eval (if h : 0 < (mob' z).im then jN N hN ⟨mob' z, h⟩ else 0))
            {z : ℂ | 0 < z.im} :=
          p.differentiable.differentiableOn.comp (hjN_diff.comp hmob'_diff hmob'_maps)
            (Set.mapsTo_univ _ _)
        have hee_r : DifferentiableOn ℂ (fun z : ℂ ↦ ee ((r₀ : ℂ) * z)) {z : ℂ | 0 < z.im} :=
          (((differentiable_id.const_mul _).const_mul _).cexp).differentiableOn
        refine ((hee_r.fun_mul hθ_md).fun_mul hjN_comp).congr fun z hz ↦ ?_
        have hz' : 0 < z.im := hz
        have hmz : 0 < (mob' z).im := hmob'_maps hz
        have hact_eq : (⟨mob' z, hmz⟩ : ℍ) = σ' • (⟨z, hz'⟩ : ℍ) := by
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob']
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz',
          dite_eq_left hmz, hact_eq, H, slashHalfInt]
        ring
      -- `H` is `IsBoundedAtImInfty`
      have hH_bdd : UpperHalfPlane.IsBoundedAtImInfty H := by
        rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hθ_bdd hJ_bdd ⊢
        obtain ⟨Cθ, yθ, hCθ⟩ := hθ_bdd
        obtain ⟨CJ, yJ, hCJ⟩ := hJ_bdd
        let B_θ : ℝ := max Cθ 0
        let B_J : ℝ := max CJ 0
        refine ⟨B_θ * ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ * B_J ^ j, max yθ yJ, fun w hw ↦ ?_⟩
        rw [hH_expr w, norm_mul]
        have h1 : ‖slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w‖ ≤ B_θ :=
          (hCθ w (le_trans (le_max_left _ _) hw)).trans (le_max_left _ _)
        have h2 : ‖J w‖ ≤ B_J :=
          (hCJ w (le_trans (le_max_right _ _) hw)).trans (le_max_left _ _)
        have h3 : ‖∑ j ∈ Finset.range (d + 1),
            p.coeff j * ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) * (J w) ^ j‖ ≤
            ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ * B_J ^ j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul, norm_mul, norm_pow, norm_ee]
          have hee_le1 : Real.exp (-2 * π * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have him : (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im =
                ((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ)) * (w : ℂ).im := by
              rw [show ((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) =
                (((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ) : ℝ) : ℂ) by push_cast; rfl]
              simp [Complex.mul_im]
            rw [him]
            have hnn : 0 ≤ ((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ)) * (w : ℂ).im :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w.im_pos.le
            nlinarith [Real.pi_pos]
          have hpow_le : ‖J w‖ ^ j ≤ B_J ^ j := pow_le_pow_left₀ (norm_nonneg _) h2 j
          calc ‖p.coeff j‖ * Real.exp (-2 * π * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im) * ‖J w‖ ^ j
              ≤ ‖p.coeff j‖ * 1 * B_J ^ j :=
                mul_le_mul (mul_le_mul_of_nonneg_left hee_le1 (norm_nonneg _)) hpow_le
                  (pow_nonneg (norm_nonneg _) j) (by positivity)
            _ = ‖p.coeff j‖ * B_J ^ j := by ring
        exact mul_le_mul h1 h3 (norm_nonneg _) (le_max_right _ _)
      -- Expand `UpperHalfPlane.cuspFunction N H` in a Taylor series on `{‖q‖ < 1}`!
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      let ΦH : ℂ → ℂ := UpperHalfPlane.cuspFunction (N : ℝ) H
      have hΦH_diff : DifferentiableOn ℂ ΦH (Metric.ball (0 : ℂ) 1) := fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hq
        exact (UpperHalfPlane.differentiableAt_cuspFunction hNR hH_per hH_holo hH_bdd hq).differentiableWithinAt
      have hΦH_eq : ∀ w : ℍ, ΦH (ee ((w : ℂ) / (N : ℂ))) = H w := fun w ↦ by
        have hqp : Function.Periodic.qParam (N : ℝ) (w : ℂ) = ee ((w : ℂ) / (N : ℂ)) := by
          simp [Function.Periodic.qParam, ee]; congr 1; ring
        rw [← hqp]
        exact UpperHalfPlane.eq_cuspFunction (f := H) w hNR.ne' hH_per
      refine ⟨-r₀, fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n ΦH 0, fun w ↦ ?_⟩
      have hq_mem : ee ((w : ℂ) / (N : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        apply norm_ee_lt_one
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; exact div_pos w.im_pos hNR
      have htay := Complex.hasSum_taylorSeries_on_ball hΦH_diff hq_mem
      rw [hΦH_eq w] at htay
      have hmul := htay.mul_left (ee (-(r₀ : ℂ) * (w : ℂ)))
      have hH_canc : ee (-(r₀ : ℂ) * (w : ℂ)) * H w =
          slashHalfInt 1 (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ' w := by
        dsimp only [H]
        rw [← mul_assoc, ← ee_add, show -(r₀ : ℂ) * (w : ℂ) + (r₀ : ℂ) * (w : ℂ) = 0 by ring,
          show ee (0 : ℂ) = 1 by simp [ee], one_mul]
      rw [hH_canc] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      simp only [sub_zero, smul_eq_mul]
      have hexp : ee (-(r₀ : ℂ) * (w : ℂ)) * ee ((w : ℂ) / (N : ℂ)) ^ n =
          ee (((-r₀ + (n : ℚ) / (N : ℚ) : ℚ) : ℂ) * (w : ℂ)) := by
        dsimp only [ee]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
  · -- Step 3: Uniform exponential bound `‖slashHalf θP σ w - P w‖ ≤ K * exp(-2π Im(w) / N0)` for `Im w ≥ 1`
    have hmem0 : ({z : ℂ | ‖z‖ < 1} : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
      have hopen : IsOpen ({z : ℂ | ‖z‖ < 1} : Set ℂ) := by
        have : ({z : ℂ | ‖z‖ < 1} : Set ℂ) = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball]
        rw [this]; exact Metric.isOpen_ball
      exact hopen.mem_nhds (by simp)
    have hR1_diff : DifferentiableOn ℂ (dslope R 0) {z : ℂ | ‖z‖ < 1} :=
      (Complex.differentiableOn_dslope hmem0).mpr hR_diff
    let r₀ : ℝ := Real.exp (-2 * π / (N0 : ℝ))
    have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hN0_posR)
    have hsub : Metric.closedBall (0 : ℂ) r₀ ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact lt_of_le_of_lt hz hr₀_lt1
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      (hR1_diff.continuousOn.mono hsub)
    refine ⟨max B 0 + 1, by linarith [le_max_right B 0], fun w hw ↦ ?_⟩
    have hslash_eq : slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ w =
        slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * p.eval (jN N hN (σ • w)) := by
      unfold slashHalf; ring
    change ‖slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ w - P w‖ ≤ _
    rw [hslash_eq, hP_eq w]
    have hmatch : slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * p.eval (jN N hN (σ • w)) -
        ∑ m ∈ Finset.range (M + 1), cP m * ((ee ((w : ℂ) / (N0 : ℂ)))⁻¹) ^ m =
        R (ee ((w : ℂ) / (N0 : ℂ))) := hp_match w
    rw [hmatch]
    set x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
    have hx_norm : ‖x‖ = Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ)) := by
      dsimp only [x]; rw [norm_ee]; congr 1
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; ring
    have hx_mem : x ∈ Metric.closedBall (0 : ℂ) r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
      dsimp only [r₀]
      apply Real.exp_le_exp.mpr
      have h1 : -2 * π * (w : ℂ).im ≤ -2 * π := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_right h1 hN0_posR.le
    have hRx : R x = x * dslope R 0 x := by
      have h := sub_smul_dslope R 0 x
      simp only [sub_zero, smul_eq_mul, hR_zero, sub_zero] at h
      exact h.symm
    rw [hRx, norm_mul, hx_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB x hx_mem).trans (by linarith [le_max_left B 0]))
      (Real.exp_pos _).le
  · -- Step 4: Radial limit `u(τ_t) - θP(τ_t) → 0` as `t → 0⁺`
    intro u εu hεu ⟨K', hK'_pos, hK'⟩
    -- Reuse Step 3 bound for `θP`
    have hmem0 : ({z : ℂ | ‖z‖ < 1} : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
      have hopen : IsOpen ({z : ℂ | ‖z‖ < 1} : Set ℂ) := by
        have : ({z : ℂ | ‖z‖ < 1} : Set ℂ) = Metric.ball 0 1 := by ext z; simp [Metric.mem_ball]
        rw [this]; exact Metric.isOpen_ball
      exact hopen.mem_nhds (by simp)
    have hR1_diff : DifferentiableOn ℂ (dslope R 0) {z : ℂ | ‖z‖ < 1} :=
      (Complex.differentiableOn_dslope hmem0).mpr hR_diff
    let r₀ : ℝ := Real.exp (-2 * π / (N0 : ℝ))
    have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hN0_posR)
    have hsub : Metric.closedBall (0 : ℂ) r₀ ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact lt_of_le_of_lt hz hr₀_lt1
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      (hR1_diff.continuousOn.mono hsub)
    let K : ℝ := max B 0 + 1
    have hK_pos : 0 < K := by dsimp only [K]; linarith [le_max_right B 0]
    have hθP_bnd : ∀ w : ℍ, 1 ≤ (w : ℂ).im →
        ‖slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ w - P w‖ ≤
          K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ)) := by
      intro w hw
      have hslash_eq : slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ w =
          slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * p.eval (jN N hN (σ • w)) := by
        unfold slashHalf; ring
      rw [hslash_eq, hP_eq w]
      have hmatch : slashHalf (fun z ↦ thetaZero (z : ℂ)) σ w * p.eval (jN N hN (σ • w)) -
          ∑ m ∈ Finset.range (M + 1), cP m * ((ee ((w : ℂ) / (N0 : ℂ)))⁻¹) ^ m =
          R (ee ((w : ℂ) / (N0 : ℂ))) := hp_match w
      rw [hmatch]
      set x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
      have hx_norm : ‖x‖ = Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ)) := by
        dsimp only [x]; rw [norm_ee]; congr 1
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; ring
      have hx_mem : x ∈ Metric.closedBall (0 : ℂ) r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
        dsimp only [r₀]
        apply Real.exp_le_exp.mpr
        have h1 : -2 * π * (w : ℂ).im ≤ -2 * π := by nlinarith [Real.pi_pos]
        exact div_le_div_of_nonneg_right h1 hN0_posR.le
      have hRx : R x = x * dslope R 0 x := by
        have h := sub_smul_dslope R 0 x
        simp only [sub_zero, smul_eq_mul, hR_zero, sub_zero] at h
        exact h.symm
      rw [hRx, norm_mul, hx_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB x hx_mem).trans (by linarith [le_max_left B 0]))
        (Real.exp_pos _).le
    let ε : ℝ := min εu (2 * π / (N0 : ℝ))
    have hε_pos : 0 < ε := lt_min hεu (by have := Real.pi_pos; positivity)
    let C_rad : ℝ := (K' + K) * Real.sqrt (k : ℝ) * (2 / ε ^ 2) * ((k : ℝ) ^ 2 / (2 * π)) ^ (3 / 2 : ℝ)
    -- Bound for `0 < t ≤ 2 * π / k^2` by `((K' + K) * √k * 2 / ε^2) * (k^2 / (2π)) * t`!
    -- Even simpler: `√(k * y) * exp(-ε * y) ≤ √k * y * (2 / (ε^2 * y^2)) = (2 √k / ε^2) / y = (√k * k^2 / (π * ε^2)) * t`!
    let C_lin : ℝ := (K' + K) * (2 * Real.sqrt (k : ℝ) / ε ^ 2) * ((k : ℝ) ^ 2 / (2 * π))
    have hlim_lin : Tendsto (fun t : ℝ ↦ C_lin * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ C_lin * t) (𝓝 (0 : ℝ)) (𝓝 (C_lin * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C_lin * t) ?_ hlim_lin
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * π / (k : ℝ) ^ 2)] with t ht htoo
    have ht_pos : 0 < t := ht
    have ht_lt : t < 2 * π / (k : ℝ) ^ 2 := htoo.2
    simp only [dite_eq_left ht_pos]
    let y : ℝ := 2 * π / ((k : ℝ) ^ 2 * t)
    have hy_ge1 : 1 ≤ y := by
      dsimp only [y]
      rw [one_le_div (by positivity)]
      have := (lt_div_iff₀ (pow_pos hk_posR 2)).mp ht_lt
      nlinarith
    have hy_pos : 0 < y := by linarith
    let wy : ℍ := ⟨-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I, by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
        Complex.ofReal_im, zero_div, neg_zero, zero_add]
      exact hy_pos⟩
    have hact_wy : σ • wy = radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht_pos := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((σ 0 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 0 1 : ℂ)) /
          ((σ 1 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 1 1 : ℂ)) =
        (((σ 0 0 : ℚ) / (k : ℚ) : ℚ) : ℂ) + (((t / (2 * π) : ℝ) : ℂ) * I)
      have hdet : (σ 0 0 : ℂ) * (σ 1 1 : ℂ) - (σ 0 1 : ℂ) * (k : ℂ) = 1 := by
        have h := σ.2; rw [Matrix.det_fin_two, ← hk_eq] at h; exact_mod_cast h
      have hσ10C : (σ 1 0 : ℂ) = (k : ℂ) := by exact_mod_cast hk_eq.symm
      have hyC : (y : ℂ) = (2 * (π : ℂ)) / ((k : ℂ) ^ 2 * (t : ℂ)) := by
        dsimp only [y]; push_cast; rfl
      have hden_eq : (σ 1 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 1 1 : ℂ) =
          (k : ℂ) * (y : ℂ) * I := by
        rw [hσ10C]; field_simp [hk_neC]; ring
      have hden_ne : (k : ℂ) * (y : ℂ) * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero hk_neC (by exact_mod_cast hy_pos.ne')) I_ne_zero
      have ht_neC : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
      have hpi_neC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hy_neC : (y : ℂ) ≠ 0 := by exact_mod_cast hy_pos.ne'
      have hmid_step : ((σ 0 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 0 1 : ℂ)) /
          ((k : ℂ) * (y : ℂ) * I) =
          (σ 0 0 : ℂ) / (k : ℂ) + I / ((k : ℂ) ^ 2 * (y : ℂ)) := by
        have h1 : (σ 0 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 0 1 : ℂ) =
            (σ 0 0 : ℂ) * (y : ℂ) * I - 1 / (k : ℂ) := by
          field_simp [hk_neC]; linear_combination -hdet
        rw [h1, sub_div]
        have h2 : (σ 0 0 : ℂ) * (y : ℂ) * I / ((k : ℂ) * (y : ℂ) * I) = (σ 0 0 : ℂ) / (k : ℂ) := by
          field_simp [hk_neC, hy_neC, I_ne_zero]
        have h3 : -(1 / (k : ℂ) / ((k : ℂ) * (y : ℂ) * I)) = I / ((k : ℂ) ^ 2 * (y : ℂ)) := by
          field_simp [hk_neC, hy_neC, I_ne_zero]
          linear_combination -I_sq
        rw [h2, sub_eq_add_neg, h3]
      rw [hden_eq, hmid_step, hyC]
      push_cast
      field_simp [hk_neC, ht_neC, hpi_neC]
    have hj_wy : (σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ) = (k : ℂ) * (y : ℂ) * I := by
      have hσ10C : (σ 1 0 : ℂ) = (k : ℂ) := by exact_mod_cast hk_eq.symm
      change (σ 1 0 : ℂ) * (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I) + (σ 1 1 : ℂ) = _
      rw [hσ10C]; field_simp [hk_neC]; ring
    have hdiff_eq : u (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht_pos) -
        (thetaZero (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht_pos : ℂ) *
          p.eval (jN N hN (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht_pos))) =
        sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ)) *
          ((slashHalf u σ wy - P wy) -
            (slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ wy - P wy)) := by
      rw [← hact_wy]
      unfold slashHalf
      have hsq_ne : sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ)) ≠ 0 :=
        MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ wy)
      field_simp [hsq_ne]
      ring
    rw [hdiff_eq, norm_mul]
    have hnorm_sq : ‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖ = Real.sqrt ((k : ℝ) * y) := by
      have hsq2 : ‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖ ^ 2 = (k : ℝ) * y := by
        rw [← norm_pow, MockTheta.LerchSums.sqrtBranch_sq, hj_wy, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le]
      rw [← hsq2, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_sq]
    have hb1 : ‖slashHalf u σ wy - P wy‖ ≤ K' * Real.exp (-εu * y) := hK' y hy_ge1
    have hb2 : ‖slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ wy - P wy‖ ≤
        K * Real.exp (-2 * π * y / (N0 : ℝ)) := by
      have him : (wy : ℂ).im = y := by
        change (-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I).im = y
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
      have h := hθP_bnd wy (by rw [him]; exact hy_ge1)
      rwa [him] at h
    have he1 : Real.exp (-εu * y) ≤ Real.exp (-ε * y) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left εu (2 * π / (N0 : ℝ))])
    have he2 : Real.exp (-2 * π * y / (N0 : ℝ)) ≤ Real.exp (-ε * y) := by
      apply Real.exp_le_exp.mpr
      rw [show -2 * π * y / (N0 : ℝ) = -(2 * π / (N0 : ℝ)) * y by ring]
      nlinarith [min_le_right εu (2 * π / (N0 : ℝ))]
    have hcomb : ‖(slashHalf u σ wy - P wy) -
        (slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ wy - P wy)‖ ≤
        (K' + K) * Real.exp (-ε * y) := by
      calc _ ≤ ‖slashHalf u σ wy - P wy‖ +
              ‖slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ wy - P wy‖ :=
            norm_sub_le _ _
        _ ≤ K' * Real.exp (-εu * y) + K * Real.exp (-2 * π * y / (N0 : ℝ)) := add_le_add hb1 hb2
        _ ≤ K' * Real.exp (-ε * y) + K * Real.exp (-ε * y) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 hK'_pos.le) (mul_le_mul_of_nonneg_left he2 hK_pos.le)
        _ = (K' + K) * Real.exp (-ε * y) := by ring
    -- Elementary bound `exp(-ε y) ≤ 2 / (ε^2 * y^2)` and `√y ≤ y` (for `y ≥ 1`)
    have hexp_inv : Real.exp (-ε * y) ≤ 2 / (ε ^ 2 * y ^ 2) := by
      rw [show -ε * y = -(ε * y) by ring, Real.exp_neg]
      have hquad : (ε * y) ^ 2 / 2 ≤ Real.exp (ε * y) := by
        have hsum := Real.sum_le_exp_of_nonneg (mul_pos hε_pos hy_pos).le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith [mul_pos hε_pos hy_pos]
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Real.exp (ε * y))⁻¹ * (ε ^ 2 * y ^ 2) ≤ (Real.exp (ε * y))⁻¹ * (2 * Real.exp (ε * y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.exp_pos _).le)
        have hsq : ε ^ 2 * y ^ 2 = (ε * y) ^ 2 := by ring
        linarith [hquad, hsq]
      have hrhs : (Real.exp (ε * y))⁻¹ * (2 * Real.exp (ε * y)) = 2 := by
        rw [← mul_assoc, mul_comm (Real.exp (ε * y))⁻¹ 2, mul_assoc,
          inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
      exact h1.trans_eq hrhs
    have hsq_le : Real.sqrt ((k : ℝ) * y) ≤ Real.sqrt (k : ℝ) * y := by
      rw [Real.sqrt_mul hk_posR.le]
      have hsy : Real.sqrt y ≤ y := by
        rw [Real.sqrt_le_left hy_pos.le]; nlinarith
      exact mul_le_mul_of_nonneg_left hsy (Real.sqrt_nonneg _)
    calc Real.sqrt ((k : ℝ) * y) * ‖(slashHalf u σ wy - P wy) -
            (slashHalf (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ wy - P wy)‖
        ≤ (Real.sqrt (k : ℝ) * y) * ((K' + K) * Real.exp (-ε * y)) :=
          mul_le_mul hsq_le hcomb (norm_nonneg _) (by positivity)
      _ ≤ (Real.sqrt (k : ℝ) * y) * ((K' + K) * (2 / (ε ^ 2 * y ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv (by positivity))
            (by positivity)
      _ = C_lin * t := by
          dsimp only [C_lin, y]
          have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
          field_simp [hε_pos.ne', hk_posR.ne', ht_pos.ne', hpi_ne]

end MockTheta.SeventeenFunctions.R2

namespace MockTheta.SeventeenFunctions

/-! ### Rows 7.9.7, 7.9.10, 7.9.12: `(R2)` for all seventeen and unnormalised `(R2)` / `(R3)` -/

private lemma exists_sl2_cusp (r : ℚ) :
    ∃ σ : SL(2, ℤ), 0 < σ 1 0 ∧ (σ 0 0 : ℚ) / ((σ 1 0).natAbs : ℚ) = r := by
  let h : ℤ := r.num
  let k : ℕ := r.den
  have hkpos : 0 < k := r.pos
  have hgcd : h.gcd k = 1 := r.reduced
  have hbez : h * h.gcdA (k : ℤ) + (k : ℤ) * h.gcdB (k : ℤ) = 1 := by
    have := Int.gcd_eq_gcd_ab h (k : ℤ)
    have hgcd' : (Int.gcd h (k : ℤ) : ℤ) = 1 := by
      have : Int.gcd h (k : ℤ) = 1 := by simpa using hgcd
      exact_mod_cast this
    linarith
  let σ : SL(2, ℤ) := ⟨!![h, -(h.gcdB (k : ℤ)); (k : ℤ), h.gcdA (k : ℤ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    linarith⟩
  refine ⟨σ, by change (0 : ℤ) < (k : ℤ); exact_mod_cast hkpos, ?_⟩
  have h00 : σ 0 0 = h := rfl
  have h10 : σ 1 0 = (k : ℤ) := rfl
  rw [h00, h10, Int.natAbs_natCast]
  exact r.num_div_den

private lemma completionC_continuousOn (M : TwentyFn) :
    ContinuousOn (completionC M) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hholo : ContinuousOn M.holoPart {z : ℂ | 0 < z.im} := (shadow_explicit M).1.continuousOn
  have hnh : ContinuousOn (nonholPart M) {z : ℂ | 0 < z.im} :=
    (AdmissibleCompletion.nonhol_series.2.1 (nonholPart M) (nonholPart_typeN M)).1.continuousOn
  have heq : completionC M = fun z ↦ M.holoPart z + nonholPart M z := by
    funext z; unfold nonholPart; ring
  rw [heq]
  exact hholo.add hnh

private lemma holoPart_ofSeventeen_dilated (M : SeventeenFn) (L : ℕ) (hL : 0 < L) (τ : ℍ) :
    (TwentyFn.ofSeventeen M).holoPart ((L : ℂ) * (τ : ℂ)) =
      normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift τ := by
  have hM20_g : (TwentyFn.ofSeventeen M).gammaExp = M.gammaExp := by cases M <;> rfl
  have hM20_c : (TwentyFn.ofSeventeen M).constShift = M.constShift := by cases M <;> rfl
  have him : 0 < ((L : ℂ) * (τ : ℂ)).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hL) τ.im_pos
  have hq : ‖ee ((L : ℂ) * (τ : ℂ))‖ < 1 := by
    unfold ee; rw [Complex.norm_exp]
    have : (2 * π * I * ((L : ℂ) * (τ : ℂ))).re = -(2 * π * ((L : ℂ) * (τ : ℂ)).im) := by
      simp [Complex.mul_re]
    rw [this]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, him])
  unfold TwentyFn.holoPart normalisedH
  rw [TwentyFn.series_ofSeventeen M hq, hM20_g, hM20_c]
  congr 1; unfold ee; congr 1; push_cast; ring

private lemma cutter_for_dilated (M : SeventeenFn) (r : ℚ) (L : ℕ) (hL : 0 < L) :
    ∃ (θζ : ℍ → ℂ) (LL : ℂ),
      WeaklyHolomorphicCutter 1 θζ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
          θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 LL) := by
  let M20 : TwentyFn := TwentyFn.ofSeventeen M
  let u : ℍ → ℂ := fun τ ↦ completion M20 (scaleUHP L hL τ)
  obtain ⟨σ, hk, hr_eq⟩ := exists_sl2_cusp r
  set k : ℕ := (σ 1 0).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (ne_of_gt hk)
  have hk_eq : (k : ℤ) = σ 1 0 := Int.natAbs_of_nonneg hk.le
  obtain ⟨E, C, hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩ :=
    (completion_hasFinitePrincipalParts M20 hL).2 σ
  let N0 : ℕ := 4 * ∏ ν ∈ E, ν.den
  have hN0_pos : 0 < N0 := mul_pos (by norm_num) (Finset.prod_pos fun ν _ ↦ ν.pos)
  have hN0_4 : 4 ∣ N0 := dvd_mul_right 4 _
  have hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ) := by
    intro ν hν
    have hdvd : ν.den ∣ N0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hν) 4
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(t : ℤ) * ν.num, ?_⟩
    have hden_ne : (ν.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ν.pos.ne'
    have hnum : (ν.den : ℚ) * ν = (ν.num : ℚ) := by
      calc (ν.den : ℚ) * ν = (ν.den : ℚ) * ((ν.num : ℚ) / (ν.den : ℚ)) := by rw [ν.num_div_den]
        _ = (ν.num : ℚ) := mul_div_cancel₀ _ hden_ne
    rw [ht]; push_cast; linear_combination (t : ℚ) * hnum
  obtain ⟨p, _, hcut, _, hlim⟩ :=
    R2.exists_cutter_with_principal_part σ hk E hE C N0 hN0_pos hN0_4 hN0_int
  set N : ℕ := k ^ 2 * N0
  have hN : 0 < N := mul_pos (pow_pos hk_pos 2) hN0_pos
  let θP : ℍ → ℂ := fun τ ↦ MockTheta.FifthOrderVector.Theta.thetaZero (τ : ℂ) * p.eval (R2.jN N hN τ)
  let P : ℍ → ℂ := fun w ↦ ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))
  -- Extend decay from `y ≥ y₀` to `y ≥ 1` using continuity on `[1, max y₀ 1]`
  have hK' : ∃ K' : ℝ, 0 < K' ∧ ∀ (y : ℝ) (hy : 1 ≤ y),
      let wy : ℍ := ⟨-((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I, by
        have hy0 : (0 : ℝ) < y := by linarith
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
        exact hy0⟩
      ‖slashHalf u σ wy - P wy‖ ≤ K' * Real.exp (-εu * y) := by
    let Y : ℝ := max y₀ 1
    let wyC : ℝ → ℂ := fun y ↦ -((σ 1 1 : ℂ) / (k : ℂ)) + (y : ℂ) * I
    let mobC : ℝ → ℂ := fun y ↦
      ((σ 0 0 : ℂ) * wyC y + (σ 0 1 : ℂ)) / ((σ 1 0 : ℂ) * wyC y + (σ 1 1 : ℂ))
    have hden_eq : ∀ y : ℝ, (σ 1 0 : ℂ) * wyC y + (σ 1 1 : ℂ) = ((k : ℝ) * y : ℂ) * I := by
      intro y
      have hkC : (σ 1 0 : ℂ) = (k : ℂ) := by exact_mod_cast hk_eq.symm
      have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      dsimp only [wyC]; rw [hkC]; push_cast; field_simp [hkne]; ring
    have hmob_im : ∀ y ∈ Set.Icc (1 : ℝ) Y, 0 < ((L : ℂ) * mobC y).im := by
      intro y hy
      have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      have hwy_im : 0 < (wyC y).im := by
        dsimp only [wyC]
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
        exact hy0
      let wy : ℍ := ⟨wyC y, hwy_im⟩
      have hmob_eq : mobC y = ((σ • wy : ℍ) : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
      rw [hmob_eq]
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos (Nat.cast_pos.mpr hL) (σ • wy).im_pos
    have hcont_wyC : Continuous wyC := by
      dsimp only [wyC]; fun_prop
    have hcont_num : Continuous (fun y : ℝ ↦ (σ 0 0 : ℂ) * wyC y + (σ 0 1 : ℂ)) :=
      (continuous_const.mul hcont_wyC).add continuous_const
    have hcont_den : Continuous (fun y : ℝ ↦ (σ 1 0 : ℂ) * wyC y + (σ 1 1 : ℂ)) :=
      (continuous_const.mul hcont_wyC).add continuous_const
    have hcont_mob : ContinuousOn (fun y ↦ (L : ℂ) * mobC y) (Set.Icc (1 : ℝ) Y) := by
      dsimp only [mobC]
      refine continuousOn_const.mul (hcont_num.continuousOn.div hcont_den.continuousOn fun y hy ↦ ?_)
      rw [hden_eq y]
      have hy0 : (0 : ℝ) < y := by linarith [hy.1]
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      exact mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hkR.ne') (Complex.ofReal_ne_zero.mpr hy0.ne'))
        I_ne_zero
    have hcont_u : ContinuousOn (fun y ↦ completionC M20 ((L : ℂ) * mobC y)) (Set.Icc (1 : ℝ) Y) :=
      (completionC_continuousOn M20).comp hcont_mob hmob_im
    have hcont_P0 : ∀ S : Finset ℚ, Continuous (fun y ↦ ∑ ν ∈ S, C ν * ee ((ν : ℂ) * wyC y)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hterm : Continuous (fun y : ℝ ↦ C a * ee ((a : ℂ) * wyC y)) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul hcont_wyC)))
        have hsum : (fun y ↦ ∑ ν ∈ insert a s, C ν * ee ((ν : ℂ) * wyC y)) =
            (fun y ↦ C a * ee ((a : ℂ) * wyC y)) + (fun y ↦ ∑ ν ∈ s, C ν * ee ((ν : ℂ) * wyC y)) :=
          funext fun y ↦ Finset.sum_insert ha
        rw [hsum]
        exact hterm.add ih
    have hcont_P : ContinuousOn (fun y ↦ ∑ ν ∈ E, C ν * ee ((ν : ℂ) * wyC y)) (Set.Icc (1 : ℝ) Y) :=
      (hcont_P0 E).continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_u
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_P
    let K₁ : ℝ := (max B₁ 0 + max B₂ 0) * Real.exp (εu * Y)
    refine ⟨max Cu K₁ + 1, by positivity, fun y hy ↦ ?_⟩
    dsimp only
    set wy : ℍ := ⟨wyC y, by
      have hy0 : (0 : ℝ) < y := by linarith
      simp only [wyC, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
        Complex.ofReal_im, zero_div, neg_zero, zero_add]
      exact hy0⟩
    by_cases hyY : Y ≤ y
    · have hwyim : (wy : ℂ).im = y := by
        change (wyC y).im = y
        simp only [wyC, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
      have hy0' : y₀ ≤ (wy : ℂ).im := by rw [hwyim]; exact le_trans (le_max_left y₀ 1) hyY
      have h1 := hbu wy hy0'
      rw [hwyim] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left Cu K₁]) (Real.exp_pos _).le)
    · push_neg at hyY
      have hy_mem : y ∈ Set.Icc (1 : ℝ) Y := ⟨hy, hyY.le⟩
      have hsb_ge : 1 ≤ ‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖ := by
        have hsq : ‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖ ^ 2 = (k : ℝ) * y := by
          rw [← norm_pow, MockTheta.LerchSums.sqrtBranch_sq, show (wy : ℂ) = wyC y from rfl, hden_eq y,
            norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
            abs_of_nonneg (by linarith)]
        have h1 : (1 : ℝ) ≤ (k : ℝ) * y := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        nlinarith [norm_nonneg (sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ)))]
      have hu_eq : u (σ • wy) = completionC M20 ((L : ℂ) * mobC y) := by
        have hmob_eq : mobC y = ((σ • wy : ℍ) : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
        have hpos : 0 < ((L : ℂ) * mobC y).im := hmob_im y hy_mem
        unfold completionC
        rw [dif_pos hpos]
        dsimp only [u]
        congr 1; apply UpperHalfPlane.ext
        change (L : ℂ) * ((σ • wy : ℍ) : ℂ) = (L : ℂ) * mobC y
        rw [hmob_eq]
      have hnorm_sl : ‖slashHalf u σ wy‖ ≤ max B₁ 0 := by
        unfold slashHalf
        rw [norm_mul, norm_inv, hu_eq]
        have hinv : (‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ hsb_ge
        calc (‖sqrtBranch ((σ 1 0 : ℂ) * (wy : ℂ) + (σ 1 1 : ℂ))‖)⁻¹ *
              ‖completionC M20 ((L : ℂ) * mobC y)‖
            ≤ 1 * max B₁ 0 := mul_le_mul hinv ((hB₁ y hy_mem).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one
          _ = max B₁ 0 := one_mul _
      have hnorm_P : ‖P wy‖ ≤ max B₂ 0 := (hB₂ y hy_mem).trans (le_max_left _ _)
      have hexp1 : 1 ≤ Real.exp (εu * Y) * Real.exp (-εu * y) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hyY])
      calc ‖slashHalf u σ wy - P wy‖
          ≤ ‖slashHalf u σ wy‖ + ‖P wy‖ := norm_sub_le _ _
        _ ≤ max B₁ 0 + max B₂ 0 := add_le_add hnorm_sl hnorm_P
        _ = (max B₁ 0 + max B₂ 0) * 1 := (mul_one _).symm
        _ ≤ (max B₁ 0 + max B₂ 0) * (Real.exp (εu * Y) * Real.exp (-εu * y)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = K₁ * Real.exp (-εu * y) := by dsimp only [K₁]; ring
        _ ≤ (max Cu K₁ + 1) * Real.exp (-εu * y) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right Cu K₁]) (Real.exp_pos _).le
  have hzero := hlim u εu hεu hK'
  rw [hr_eq] at hzero
  -- Radial limit of `nonholPart M20 (L * radialTau r ht)`
  have hLposQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  obtain ⟨Lnh, hLnh⟩ := (nonholPart_radial_limit M20 r hLposQ).1
  have hdiv_tendsto : Tendsto (fun t : ℝ ↦ t / (2 * π)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * π)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have hLnh' : Tendsto (fun t : ℝ ↦ nonholPart M20 ((L : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Lnh) := by
    have := hLnh.comp hdiv_tendsto
    simpa only [Function.comp_def, Rat.cast_natCast] using this
  refine ⟨θP, -Lnh, hcut, ?_⟩
  have hsub := hzero.sub hLnh'
  rw [zero_sub] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [dif_pos ht]
  have hu_split : u (radialTau r ht) =
      normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) +
        nonholPart M20 ((L : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)) := by
    have hval : ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
        (L : ℂ) * (radialTau r ht : ℂ) := rfl
    have hrad : (radialTau r ht : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    have hpos : 0 < ((L : ℂ) * (radialTau r ht : ℂ)).im := (scaleUHP L hL (radialTau r ht)).im_pos
    have hcompC : completionC M20 ((L : ℂ) * (radialTau r ht : ℂ)) =
        completion M20 (scaleUHP L hL (radialTau r ht)) := by
      unfold completionC; rw [dif_pos hpos]; rfl
    have hnh_def : nonholPart M20 ((L : ℂ) * (radialTau r ht : ℂ)) =
        completionC M20 ((L : ℂ) * (radialTau r ht : ℂ)) -
          M20.holoPart ((L : ℂ) * (radialTau r ht : ℂ)) := rfl
    rw [← hrad, hnh_def, hcompC, holoPart_ofSeventeen_dilated M L hL (radialTau r ht)]
    dsimp only [u]; ring
  rw [hu_split]; ring

/-- **Theorem 7.9.7** (`p6:thm:R2`). Condition `(R2)` holds for all seventeen mock theta functions:
for every `M : SeventeenFn` and every rational `r ∈ [0, 1)` (corresponding to the root of unity
`ζ = e(r)` and radial path `τ_t = r + i t / (2π)`), there is a weight-`1/2` weakly holomorphic
modular cutter `θ_ζ` on some `Γ₀(N)` (in `WeaklyHolomorphicCutter 1`) such that:
(a)–(b) `lim_{t → 0⁺} (h_M(τ_t) - θ_ζ(τ_t))` exists in `ℂ`;
(c) `lim_{t → 0⁺} (e(γ τ_t) M(e(τ_t)) - θ_ζ(τ_t))` exists in `ℂ`;
(d) for every `L ≥ 1`, `(R2)` also holds for the dilated normalisation `h_{M, L}(τ) = h_M(L τ)`. -/
theorem all_seventeen_R2 (M : SeventeenFn) (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∃ (θζ : ℍ → ℂ) (L1 L2 : ℂ),
      WeaklyHolomorphicCutter 1 θζ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
          θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 L1) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH M.series M.gammaExp 1 0 (radialTau r ht) -
          θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 L2)) ∧
    ∀ L : ℕ, 0 < L →
      ∃ (θζL : ℍ → ℂ) (LL : ℂ),
        WeaklyHolomorphicCutter 1 θζL ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θζL (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 LL) := by
  refine ⟨?_, fun L hL ↦ cutter_for_dilated M r L hL⟩
  obtain ⟨θζ, L1, hcut, hL1⟩ := cutter_for_dilated M r 1 one_pos
  have hL1' : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
        θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 L1) := by
    simpa only [Nat.cast_one, one_mul] using hL1
  have hee_lim : Tendsto (fun t : ℝ ↦
      M.constShift * ee ((M.gammaExp : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (M.constShift * ee ((M.gammaExp : ℂ) * (r : ℂ)))) := by
    have hc : Continuous (fun t : ℝ ↦
        M.constShift * ee ((M.gammaExp : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
      unfold ee; fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨θζ, L1, L1 + M.constShift * ee ((M.gammaExp : ℂ) * (r : ℂ)), hcut, hL1', ?_⟩
  refine (hL1'.add hee_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [dif_pos ht]
  unfold normalisedH
  change ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * (M.series (ee (1 * (radialTau r ht : ℂ))) - M.constShift) -
      θζ (radialTau r ht) + M.constShift * ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) =
    ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * (M.series (ee (1 * (radialTau r ht : ℂ))) - 0) -
      θζ (radialTau r ht)
  ring

/-- **Proposition 7.9.10** (`p6:prop:R2unnorm`). Unnormalised `(R2)`: for every `M : SeventeenFn`
and `r ∈ [0, 1)`, there is a weight-`1/2` weakly holomorphic cutter `θ_ζ` such that
`M(e(τ_t)) - e(-γ τ_t) θ_ζ(τ_t)` has a finite radial limit as `t → 0⁺`. -/
theorem R2_unnormalised (M : SeventeenFn) (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (θζ : ℍ → ℂ) (L : ℂ),
      WeaklyHolomorphicCutter 1 θζ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        M.series (ee (radialTau r ht : ℂ)) -
          ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨⟨θζ, _, L2, hcut, _, hL2⟩, _⟩ := all_seventeen_R2 M r hr0 hr1
  have hee_lim : Tendsto (fun t : ℝ ↦
      ee (-(M.gammaExp : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(M.gammaExp : ℂ) * (r : ℂ)))) := by
    have hc : Continuous (fun t : ℝ ↦
        ee (-(M.gammaExp : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
      unfold ee; fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨θζ, ee (-(M.gammaExp : ℂ) * (r : ℂ)) * L2, hcut, ?_⟩
  refine (hee_lim.mul hL2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [dif_pos ht]
  have hmul : ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) *
      ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) = 1 := by
    unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
  unfold normalisedH
  change ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) *
      (ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) *
        (M.series (ee ((1 : ℕ) * (radialTau r ht : ℂ))) - 0) - θζ (radialTau r ht)) =
    M.series (ee (radialTau r ht : ℂ)) -
      ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht)
  rw [Nat.cast_one, one_mul, sub_zero, mul_sub, ← mul_assoc, hmul, one_mul]

private lemma cpow_neg_half_mul_sqrtBranch_zpow {z : ℂ} (hz : z ≠ 0) (k2 : ℤ) :
    z ^ (-(((k2 : ℝ) / 2 : ℝ) : ℂ)) * (sqrtBranch z) ^ k2 = 1 := by
  have hsb : sqrtBranch z = cexp (Complex.log z * (1 / 2 : ℂ)) := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, Complex.cpow_def_of_ne_zero hz]
    congr 1; norm_num
  rw [hsb, ← Complex.exp_int_mul, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  convert Complex.exp_zero
  push_cast; ring

private lemma cpow_neg_half_eq_sqrtBranch_zpow_neg {z : ℂ} (hz : z ≠ 0) (k2 : ℤ) :
    z ^ (-(((k2 : ℝ) / 2 : ℝ) : ℂ)) = (sqrtBranch z) ^ (-k2) := by
  have hsb_ne : sqrtBranch z ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero hz
  have h1 := cpow_neg_half_mul_sqrtBranch_zpow hz k2
  rw [_root_.zpow_neg]
  exact eq_inv_of_mul_eq_one_left h1

private lemma norm_nuTheta_eq_one (γ : SL(2, ℤ)) : ‖nuTheta γ‖ = 1 := by
  have hgcd : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have : (γ 1 0).gcd (γ 1 1) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.1 ⟨-(γ 0 1), γ 0 0, by linarith⟩
    simpa [Int.gcd, Int.natAbs_abs] using this
  have hsq : (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 := by
    have : MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) ^ 2 = 1 := by
      unfold MockTheta.FifthOrderVector.Theta.extJacobiSym
      split_ifs <;> simp [jacobiSym.sq_one hgcd]
    exact_mod_cast this
  have hJ : ‖(MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ = 1 := by
    have h1 : ‖(MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)]
  have hE : ‖MockTheta.FifthOrderVector.Theta.epsD (γ 1 1)‖ = 1 := by
    unfold MockTheta.FifthOrderVector.Theta.epsD; split_ifs <;> simp
  unfold nuTheta
  rw [norm_mul, norm_inv, hE, hJ]; norm_num

private lemma integral_ee_int_div_zero {N' : ℕ} (hN' : 0 < N') {d : ℤ} (hd : d ≠ 0) :
    ∫ u in (0 : ℝ)..(N' : ℝ), ee (((d : ℂ) / (N' : ℂ)) * (u : ℂ)) = 0 := by
  set α : ℂ := 2 * π * I * ((d : ℂ) / (N' : ℂ))
  have hα_ne : α ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hN'C : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) I_ne_zero) (div_ne_zero hdC hN'C)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (N' : ℝ),
      HasDerivAt (fun x : ℝ ↦ cexp (α * (x : ℂ)) / α) (ee (((d : ℂ) / (N' : ℂ)) * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ α * (x : ℂ)) α u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul α
    have h2 : HasDerivAt (fun x : ℝ ↦ cexp (α * (x : ℂ))) (cexp (α * (u : ℂ)) * α) u :=
      h1.cexp
    have h3 := h2.div_const α
    rw [mul_div_cancel_right₀ _ hα_ne] at h3
    convert h3 using 1
    unfold ee; congr 1; dsimp only [α]; ring
  have hcont : ContinuousOn (fun u : ℝ ↦ ee (((d : ℂ) / (N' : ℂ)) * (u : ℂ)))
      (Set.uIcc (0 : ℝ) (N' : ℝ)) := by
    unfold ee; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have htop : cexp (α * ((N' : ℝ) : ℂ)) = 1 := by
    have hN'C : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    have harg : α * ((N' : ℝ) : ℂ) = (d : ℂ) * (2 * π * I) := by
      dsimp only [α]; push_cast; field_simp [hN'C]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [htop, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma weaklyHolomorphicCutter_to_part8 {k2 : ℤ} {g : ℍ → ℂ}
    (hg : WeaklyHolomorphicCutter k2 g) :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ),
      MockTheta.HarmonicMaass.WeaklyHolomorphicForm ((k2 : ℝ) / 2) Γ' vg
        (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) := by
  let gC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0
  obtain ⟨hdiff, N', hN'pos, _, htrans, hexp⟩ := hg
  haveI : NeZero N' := ⟨hN'pos.ne'⟩
  have hΓfin : (CongruenceSubgroup.Gamma N').FiniteIndex := inferInstance
  have hslash_eq : ∀ (A : SL(2, ℤ)) (w : ℍ),
      MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A (w : ℂ) = slashHalfInt k2 g A w := by
    intro A w
    have hjne : (A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero A w
    have hmob : MockTheta.HarmonicMaass.mob A (w : ℂ) = ((A • w : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
    unfold MockTheta.HarmonicMaass.slashR slashHalfInt
    rw [hmob]
    have hgC_val : gC ((A • w : ℍ) : ℂ) = g (A • w) := by
      dsimp only [gC]; rw [dif_pos (show 0 < ((A • w : ℍ) : ℂ).im from (A • w).im_pos)]
    rw [hgC_val]
    congr 1
    exact cpow_neg_half_eq_sqrtBranch_zpow_neg hjne k2
  have hwt : MockTheta.HarmonicMaass.HasWeightMultiplier ((k2 : ℝ) / 2)
      (CongruenceSubgroup.Gamma N') (fun A ↦ nuTheta A ^ k2) gC := by
    intro A hA
    refine ⟨by rw [norm_zpow, norm_nuTheta_eq_one, _root_.one_zpow], fun τ hτ ↦ ?_⟩
    set w : ℍ := ⟨τ, hτ⟩
    have hw : (w : ℂ) = τ := rfl
    rw [← hw, hslash_eq A w]
    unfold slashHalfInt
    rw [htrans A hA w]
    have hsb_ne : sqrtBranch ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero A w)
    have hgC_w : gC (w : ℂ) = g w := by
      dsimp only [gC]; rw [dif_pos (show 0 < (w : ℂ).im from hτ)]
    rw [hgC_w, _root_.zpow_neg]
    have hinv : ((sqrtBranch ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ))) ^ k2)⁻¹ *
        (sqrtBranch ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ))) ^ k2 = 1 :=
      inv_mul_cancel₀ (zpow_ne_zero k2 hsb_ne)
    linear_combination (nuTheta A ^ k2 * g w) * hinv
  refine ⟨CongruenceSubgroup.Gamma N', fun A ↦ nuTheta A ^ k2, hΓfin, hdiff, hwt, fun A ↦ ?_⟩
  obtain ⟨rA, b, hsum⟩ := hexp A
  let h : ℝ := (N' : ℝ)
  let θ : ℝ := (N' : ℝ) * (rA : ℝ)
  have hhpos : 0 < h := Nat.cast_pos.mpr hN'pos
  have hN'C : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'pos.ne'
  have hqp : MockTheta.HarmonicMaass.QuasiPeriodic (MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A) h θ := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    set w : ℍ := ⟨τ, hτ'⟩
    have hτh : 0 < (τ + (h : ℂ)).im := by simpa [Complex.add_im] using hτ'
    set wh : ℍ := ⟨τ + (h : ℂ), hτh⟩
    rw [show τ = (w : ℂ) from rfl, show (w : ℂ) + (h : ℂ) = (wh : ℂ) from rfl,
      hslash_eq A wh, hslash_eq A w]
    have h1 := hsum wh
    have h2 := (hsum w).mul_left (ee (θ : ℂ))
    have hterm : ∀ n : ℕ, b n * ee ((rA + (n : ℚ) / (N' : ℚ) : ℚ) * (wh : ℂ)) =
        ee (θ : ℂ) * (b n * ee ((rA + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ))) := by
      intro n
      rw [mul_left_comm]
      congr 1
      unfold ee
      rw [← Complex.exp_add]
      have harg : 2 * π * I * ((rA + (n : ℚ) / (N' : ℚ) : ℚ) * (wh : ℂ)) =
          (2 * π * I * (θ : ℂ) + 2 * π * I * ((rA + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ))) +
          ((n : ℤ) : ℂ) * (2 * π * I) := by
        change 2 * π * I * (((rA + (n : ℚ) / (N' : ℚ) : ℚ) : ℂ) * ((w : ℂ) + ((N' : ℝ) : ℂ))) = _
        dsimp only [θ]; push_cast; field_simp [hN'C]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (n : ℤ), mul_one]
    exact h1.unique (h2.congr_fun hterm)
  refine ⟨h, θ, hhpos, hqp, ?_⟩
  -- Show `qperCoeff = 0` whenever `n < 0`, so the set is contained in `Ico 0 (⌈-θ⌉ + 1)`
  have hvanish : ∀ n : ℤ, n < 0 →
      MockTheta.HarmonicMaass.qperCoeff (MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A)
        h (((n : ℝ) + θ) / h) 1 = 0 := by
    intro n hn
    unfold MockTheta.HarmonicMaass.qperCoeff
    suffices hint : ∫ u in (0 : ℝ)..h,
        MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A ((u : ℂ) + (1 : ℝ) * I) *
          ee (-((((((n : ℝ) + θ) / h : ℝ) : ℂ)) * (u : ℂ))) = 0 by
      rw [hint, mul_zero]
    -- Bound `b m` using `HasSum` at `w = (1/2) * I`
    let whalf : ℍ := ⟨(1 / 2 : ℂ) * I, by simp⟩
    have hhalf_tend : Tendsto (fun m : ℕ ↦
        b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))) atTop (𝓝 0) :=
      (hsum whalf).summable.tendsto_atTop_zero
    obtain ⟨M0, hM0⟩ := (tendsto_atTop_nhds.mp hhalf_tend.norm)
      (Metric.ball 0 1) (by simpa using Metric.mem_ball_self one_pos) Metric.isOpen_ball
    let M : ℝ := max 1 (Finset.sup' (Finset.range (M0 + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun m ↦
        ‖b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))‖)
    have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have hb_bd : ∀ m : ℕ, ‖b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))‖ ≤ M := by
      intro m
      by_cases hm : m < M0 + 1
      · exact le_trans (Finset.le_sup' (f := fun m ↦
            ‖b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))‖)
          (Finset.mem_range.mpr hm)) (le_max_right _ _)
      · have hlt := hM0 m (by omega)
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hlt
        exact le_trans hlt.le (le_max_left _ _)
    let ν : ℝ := ((n : ℝ) + θ) / h
    let F : ℕ → ℝ → ℂ := fun m u ↦
      b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * ((u : ℂ) + I)) * ee (-((ν : ℂ) * (u : ℂ)))
    have hF_sum : ∀ u : ℝ,
        HasSum (fun m : ℕ ↦ F m u)
          (MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A ((u : ℂ) + (1 : ℝ) * I) *
            ee (-((ν : ℂ) * (u : ℂ)))) := by
      intro u
      let wu : ℍ := ⟨(u : ℂ) + I, by simp⟩
      have hwu : (wu : ℂ) = (u : ℂ) + (1 : ℝ) * I := by simp [wu]
      rw [← hwu, hslash_eq A wu]
      exact (hsum wu).mul_right (ee (-((ν : ℂ) * (u : ℂ))))
    let bound : ℕ → ℝ := fun m ↦ M * Real.exp (-π * (rA : ℝ)) * (Real.exp (-π / (N' : ℝ))) ^ m
    have hbound_sum : Summable bound := by
      have hlt : Real.exp (-π / (N' : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hhpos)
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _
    have hF_norm : ∀ m : ℕ, ∀ u : ℝ, ‖F m u‖ ≤ bound m := by
      intro m u
      dsimp only [F, bound]
      have hnorm_half : ‖ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))‖ =
          Real.exp (-π * ((rA : ℝ) + (m : ℝ) / (N' : ℝ))) := by
        unfold ee; rw [Complex.norm_exp]
        congr 1
        change (2 * π * I * (((rA + (m : ℚ) / (N' : ℚ) : ℚ) : ℂ) * ((1 / 2 : ℂ) * I))).re = _
        push_cast; simp [Complex.mul_re]; ring
      have hnorm_uI : ‖ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * ((u : ℂ) + I))‖ =
          Real.exp (-2 * π * ((rA : ℝ) + (m : ℝ) / (N' : ℝ))) := by
        unfold ee; rw [Complex.norm_exp]
        congr 1
        push_cast; simp [Complex.mul_re, Complex.add_re, Complex.add_im]
      have hnorm_nu : ‖ee (-((ν : ℂ) * (u : ℂ)))‖ = 1 := by
        unfold ee; rw [Complex.norm_exp]
        have : (2 * π * I * -((ν : ℂ) * (u : ℂ))).re = 0 := by simp [Complex.mul_re]
        rw [this, Real.exp_zero]
      have hsplit_exp : Real.exp (-2 * π * ((rA : ℝ) + (m : ℝ) / (N' : ℝ))) =
          Real.exp (-π * ((rA : ℝ) + (m : ℝ) / (N' : ℝ))) *
          (Real.exp (-π * (rA : ℝ)) * (Real.exp (-π / (N' : ℝ))) ^ m) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [norm_mul, norm_mul, hnorm_uI, hnorm_nu, mul_one, hsplit_exp, ← mul_assoc, ← hnorm_half,
        ← norm_mul]
      calc ‖b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * (whalf : ℂ))‖ *
            (Real.exp (-π * (rA : ℝ)) * (Real.exp (-π / (N' : ℝ))) ^ m)
          ≤ M * (Real.exp (-π * (rA : ℝ)) * (Real.exp (-π / (N' : ℝ))) ^ m) :=
            mul_le_mul_of_nonneg_right (hb_bd m) (by positivity)
        _ = M * Real.exp (-π * (rA : ℝ)) * (Real.exp (-π / (N' : ℝ))) ^ m := by ring
    have htsum_eq : (fun u : ℝ ↦
        MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) gC A ((u : ℂ) + (1 : ℝ) * I) *
          ee (-((ν : ℂ) * (u : ℂ)))) = fun u : ℝ ↦ ∑' m : ℕ, F m u :=
      funext fun u ↦ (hF_sum u).tsum_eq.symm
    rw [htsum_eq, intervalIntegral.integral_of_le hhpos.le]
    have hF_int : ∀ m : ℕ, MeasureTheory.IntegrableOn (F m) (Set.Ioc 0 h) MeasureTheory.volume :=
      fun m ↦ by
        have hc : Continuous (F m) := by dsimp only [F]; unfold ee; fun_prop
        exact hc.integrableOn_Ioc
    have hbd_int : Summable (fun m : ℕ ↦ ∫ u in Set.Ioc (0 : ℝ) h, ‖F m u‖) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (hbound_sum.mul_left h)
      · exact MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
      · rw [← intervalIntegral.integral_of_le hhpos.le]
        have hc : Continuous (F m) := by dsimp only [F]; unfold ee; fun_prop
        calc ∫ u in (0 : ℝ)..h, ‖F m u‖
            ≤ ∫ _u in (0 : ℝ)..h, bound m :=
              intervalIntegral.integral_mono_on hhpos.le (hc.intervalIntegrable 0 h).norm
                intervalIntegrable_const (fun u _ ↦ hF_norm m u)
          _ = h * bound m := by simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hbd_int]
    suffices hterm0 : ∀ m : ℕ, ∫ u in Set.Ioc (0 : ℝ) h, F m u = 0 by
      simp [hterm0]
    intro m
    rw [← intervalIntegral.integral_of_le hhpos.le]
    have hFm : ∀ u : ℝ, F m u =
        (b m * ee ((rA + (m : ℚ) / (N' : ℚ) : ℚ) * I)) *
          ee (((((m : ℤ) - n : ℤ) : ℂ) / (N' : ℂ)) * (u : ℂ)) := by
      intro u
      dsimp only [F]
      rw [mul_assoc, mul_assoc]
      refine congrArg (b m * ·) ?_
      unfold ee
      rw [← Complex.exp_add, ← Complex.exp_add]
      refine congrArg cexp ?_
      dsimp only [ν, h, θ]
      push_cast; field_simp [hN'C]; ring
    simp_rw [hFm]
    rw [intervalIntegral.integral_const_mul,
      integral_ee_int_div_zero hN'pos (by omega : (m : ℤ) - n ≠ 0), mul_zero]
  refine ((Finset.Ico (0 : ℤ) (⌈-θ⌉ + 1)).finite_toSet).subset fun n hn ↦ ?_
  have hn0 : 0 ≤ n := by
    by_contra hlt
    push_neg at hlt
    exact hn.2 (hvanish n hlt)
  have hlt : (n : ℝ) < -θ := by
    have hdiv : ((n : ℝ) + θ) / h < 0 := hn.1
    have hsum_neg : (n : ℝ) + θ < 0 := by
      rcases div_neg_iff.mp hdiv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    linarith
  have hle : n < ⌈-θ⌉ + 1 := by
    have : (n : ℝ) < ((⌈-θ⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil (-θ)]
    exact_mod_cast this
  exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hn0, hle⟩)

/-- **Proposition 7.9.12** (`p6:prop:R3unnorm`). Unnormalised `(R3)`: for every `M : SeventeenFn`,
`c : ℝ`, `k₂ : ℤ`, and every weakly holomorphic cutter `g` of weight `k₂ / 2`, the difference
`M(e(τ)) - e(c τ) g(τ)` has exponential singularities at infinitely many `r ∈ ℚ ∩ [0, 1)` (in
particular it is not radially bounded at every root of unity). -/
theorem R3_unnormalised (M : SeventeenFn) (c : ℝ) (k2 : ℤ) (g : ℍ → ℂ)
    (hg : WeaklyHolomorphicCutter k2 g) :
    Set.Infinite { r : ℚ | 0 ≤ r ∧ r < 1 ∧
      IsExponentialSingularityUHP
        (fun τ : ℍ ↦ M.series (ee (τ : ℂ)) - ee ((c : ℂ) * (τ : ℂ)) * g τ) r } ∧
    ¬∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖M.series (ee (radialTau r ht : ℂ)) -
          ee ((c : ℂ) * (radialTau r ht : ℂ)) * g (radialTau r ht)‖ ≤ C := by
  let gC : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0
  obtain ⟨Γ', vg, hg8⟩ := weaklyHolomorphicCutter_to_part8 hg
  have hR3 := (MockTheta.HarmonicMaass.R3_for_seventeen.1 M).2.2.2 ((k2 : ℝ) / 2) Γ' vg gC hg8 c
  have hinterval : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ r : ℚ, (r : ℝ) ∈ Set.Ioo a b ∧ 0 ≤ r ∧ r < 1 ∧
        IsExponentialSingularityUHP
          (fun τ : ℍ ↦ M.series (ee (τ : ℂ)) - ee ((c : ℂ) * (τ : ℂ)) * g τ) r := by
    intro a b ha hab hb
    obtain ⟨r, hr_mem, c1, t₀, hc1, ht₀, hbd⟩ := (hR3 a b hab).2
    have hr0 : 0 ≤ r := by exact_mod_cast le_trans ha hr_mem.1.le
    have hr1 : r < 1 := by exact_mod_cast lt_of_lt_of_le hr_mem.2 hb
    refine ⟨r, hr_mem, hr0, hr1, 2 * π * c1, 2 * π * t₀, by positivity, by positivity, ?_⟩
    intro t ht htt₀
    have hu0 : 0 < t / (2 * π) := div_pos ht (by positivity)
    have hut₀ : t / (2 * π) < t₀ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h1 := hbd (t / (2 * π)) hu0 hut₀
    have hexp : 2 * π * c1 / t = c1 / (t / (2 * π)) := by
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [ht.ne', hpi]
    rw [hexp]
    have hg_eq : gC ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) = g (radialTau r ht) := by
      dsimp only [gC]; rw [dif_pos (show 0 < ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I).im from
        (radialTau r ht).im_pos)]; rfl
    have hrad : (radialTau r ht : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    dsimp only
    rw [hrad]
    simpa only [hg_eq, Complex.ofReal_ratCast] using h1
  refine ⟨?_, ?_⟩
  · intro hfin
    let s : Finset ℚ := hfin.toFinset
    let m : ℝ := if hne : s.Nonempty then ((s.max' hne : ℚ) : ℝ) else 0
    have hm0 : 0 ≤ m := by
      dsimp only [m]; split_ifs with hne
      · have hmem := hfin.mem_toFinset.mp (Finset.max'_mem s hne)
        exact_mod_cast hmem.1
      · exact le_rfl
    have hm1 : m < 1 := by
      dsimp only [m]; split_ifs with hne
      · have hmem := hfin.mem_toFinset.mp (Finset.max'_mem s hne)
        exact_mod_cast hmem.2.1
      · exact zero_lt_one
    obtain ⟨r, hr_mem, hr0, hr1, hsing⟩ := hinterval m 1 hm0 hm1 le_rfl
    have hr_in : r ∈ s := hfin.mem_toFinset.mpr ⟨hr0, hr1, hsing⟩
    have hne : s.Nonempty := ⟨r, hr_in⟩
    have hle : r ≤ s.max' hne := Finset.le_max' s r hr_in
    have hleR : (r : ℝ) ≤ m := by
      dsimp only [m]; rw [dif_pos hne]; exact_mod_cast hle
    linarith [hr_mem.1]
  · intro hbd_all
    obtain ⟨r, _, hr0, hr1, c1, t₁, hc1, ht₁, hsing⟩ := hinterval 0 1 le_rfl zero_lt_one le_rfl
    obtain ⟨C, t₀, ht₀, hbd⟩ := hbd_all r hr0 hr1
    let t : ℝ := min (min t₀ t₁ / 2) (c1 / (max C 0 + 1))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hc1 (by positivity))
    have htt₀ : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left t₀ t₁])
    have htt₁ : t < t₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right t₀ t₁])
    have ht_c1 : t ≤ c1 / (max C 0 + 1) := min_le_right _ _
    have hgt : max C 0 + 1 ≤ c1 / t := by
      rw [le_div_iff₀ ht_pos]
      have hmul := mul_le_mul_of_nonneg_right ht_c1 (show (0 : ℝ) ≤ max C 0 + 1 by positivity)
      rw [div_mul_cancel₀ _ (show max C 0 + 1 ≠ 0 by positivity)] at hmul
      linarith
    have hexp_gt : max C 0 + 1 < Real.exp (c1 / t) := by
      have := Real.add_one_le_exp (c1 / t)
      linarith
    have h1 := hsing t ht_pos htt₁
    have h2 := hbd t ht_pos htt₀
    linarith [le_max_left C 0]

end MockTheta.SeventeenFunctions
