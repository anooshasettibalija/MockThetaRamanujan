import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Theta
import MockTheta.LerchSums.Lerch
import MockTheta.LerchSums.CorrectionR

/-!
# The completed function `μ̃`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.6 The completed function `μ̃`.

The completion `μ̃(u, v; τ) = μ(u, v; τ) + (i/2) R(u - v; τ)`, the theta multiplier law of `ϑ` under
`SL(2, ℤ)`, constancy of the eta multiplier, and Zwegers' Theorem 1.11: `μ̃` transforms like a
Jacobi form of weight `1/2` (lattice shifts and the full `SL(2, ℤ)` law), is symmetric and even,
satisfies the shift identity, and has the stated smoothness, growth and residue.

## Main declarations
* `MockTheta.LerchSums.muTilde` — Definition `p1:def:mutilde`.
* `MockTheta.LerchSums.jacobiTheta_modular_multiplier` — Lemma `p1:lem:thetamult`.
* `MockTheta.LerchSums.etaMultiplier_const` — Lemma `p1:lem:vconst` (with `etaMultiplier_pow_24`).
* `MockTheta.LerchSums.muTilde_add_lattice` — Theorem `p1:thm:mutilde`(1).
* `MockTheta.LerchSums.muTilde_SL2Z` — Theorem `p1:thm:mutilde`(2).
* `MockTheta.LerchSums.muTilde_neg_neg`, `MockTheta.LerchSums.muTilde_symm` — Theorem `p1:thm:mutilde`(3).
* `MockTheta.LerchSums.muTilde_add_add_sub` — Theorem `p1:thm:mutilde`(4).
* `MockTheta.LerchSums.muTilde_contDiffOn_u`, `MockTheta.LerchSums.muTilde_norm_tendsto_atTop`,
  `MockTheta.LerchSums.muTilde_residue_zero` — Theorem `p1:thm:mutilde`(5).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.6.1`, `2.6.3`, `2.6.4`,
`2.6.5`, `11.7.2`.

Row 11.7.2 (`p13:lem:varthlaw`) restates Lemma `p1:lem:thetamult` and uses the declaration
`jacobiTheta_modular_multiplier` of this file. Row 2.6.2 (Lemma `p1:lem:sqrt-sign`) is declared in
`MockTheta.Kernel.SqrtUHP` and not repeated. For `γ = !![a, b; c, d] ∈ SL(2, ℤ)`, `γτ` is written
out as `(aτ + b)/(cτ + d)` and `(cτ + d)^{1/2}` is `sqrtBranch (cτ + d)` (Definition 2.1.2), as in
`etaMultiplier`.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set
open scoped MatrixGroups ContDiff

/-! ## Row 2.6.1 (`p1:def:mutilde`) -/

/-- **Definition 2.6.1** (`p1:def:mutilde`). For `u, v ∉ ℤτ + ℤ` and `τ ∈ ℍ`,
`μ̃(u, v; τ) = μ(u, v; τ) + (i/2) R(u - v; τ)`. -/
noncomputable def muTilde (u v τ : ℂ) : ℂ :=
  lerchMu u v τ + I / 2 * correctionR (u - v) τ

/-! ## Row 2.6.3 (`p1:lem:thetamult`) -/

/-- The transformation law `(eq:110)` of `ϑ` under `γ` with constant `χ`. -/
private def ThetaLaw (γ : SL(2, ℤ)) (χ : ℂ) : Prop :=
  ∀ z τ : ℂ, 0 < τ.im →
    jacobiTheta (z / ((γ 1 0 : ℂ) * τ + γ 1 1))
        (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)) =
      χ * sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1) *
        cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / ((γ 1 0 : ℂ) * τ + γ 1 1)) * jacobiTheta z τ

private def ThetaGood (γ : SL(2, ℤ)) : Prop := ∃ χ : ℂ, χ ^ 8 = 1 ∧ ThetaLaw γ χ

private lemma thetaGood_one : ThetaGood 1 := by
  refine ⟨1, one_pow 8, fun z τ _ ↦ ?_⟩
  simp [show sqrtBranch 1 = 1 by simp [sqrtBranch, Complex.sqrt]]

private lemma thetaGood_T : ThetaGood ModularGroup.T := by
  refine ⟨cexp (π * I / 4), ?_, fun z τ hτ ↦ ?_⟩
  · rw [← Complex.exp_nat_mul, show ((8 : ℕ) : ℂ) * (π * I / 4) = 2 * π * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  · simp [ModularGroup.T, show sqrtBranch 1 = 1 by simp [sqrtBranch, Complex.sqrt],
      jacobiTheta_tau_add_one z τ hτ]

private lemma thetaGood_S : ThetaGood ModularGroup.S := by
  refine ⟨-I * cexp (-(π * I / 4)), ?_, fun z τ hτ ↦ ?_⟩
  · rw [mul_pow, ← Complex.exp_nat_mul,
      show ((8 : ℕ) : ℂ) * (-(π * I / 4)) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I]
    rw [show (-I) ^ 8 = (I ^ 2) ^ 4 by ring, I_sq]; norm_num
  · have h := (sqrt_neg_I_mul ⟨τ, hτ⟩).1
    simp only [UpperHalfPlane.coe_mk] at h
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, Int.cast_zero,
      Int.cast_one, Int.cast_neg, zero_mul, zero_add, one_mul, add_zero]
    rw [jacobiTheta_S z τ hτ, h]
    ring_nf

private lemma coe_smul_SL (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    ((γ • τ : UpperHalfPlane) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply γ τ

private lemma det_SL (γ : SL(2, ℤ)) : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.2
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma mul_entries (γ₁ γ₂ : SL(2, ℤ)) :
    ((γ₁ * γ₂) 0 0 : ℂ) = γ₁ 0 0 * γ₂ 0 0 + γ₁ 0 1 * γ₂ 1 0 ∧
    ((γ₁ * γ₂) 0 1 : ℂ) = γ₁ 0 0 * γ₂ 0 1 + γ₁ 0 1 * γ₂ 1 1 ∧
    ((γ₁ * γ₂) 1 0 : ℂ) = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 ∧
    ((γ₁ * γ₂) 1 1 : ℂ) = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; ring

private lemma thetaGood_mul {γ₁ γ₂ : SL(2, ℤ)} (h₁ : ThetaGood γ₁) (h₂ : ThetaGood γ₂) :
    ThetaGood (γ₁ * γ₂) := by
  obtain ⟨χ₁, h8₁, hL₁⟩ := h₁
  obtain ⟨χ₂, h8₂, hL₂⟩ := h₂
  obtain ⟨ε, hε, hεeq⟩ := sqrtUHP_cocycle_sign γ₁ γ₂
  refine ⟨ε * χ₁ * χ₂, ?_, fun z τ hτ ↦ ?_⟩
  · rw [mul_pow, mul_pow, h8₁, h8₂]
    rcases hε with rfl | rfl <;> norm_num
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hsm := coe_smul_SL γ₂ τH
  have hsm3 := coe_smul_SL (γ₁ * γ₂) τH
  rw [mul_smul, coe_smul_SL γ₁ (γ₂ • τH)] at hsm3
  set τ' : ℂ := ((γ₂ • τH : UpperHalfPlane) : ℂ) with hτ'def
  have hτ' : 0 < τ'.im := (γ₂ • τH).im_pos
  have hcoc := j_cocycle γ₁ γ₂ τH
  have hj2 := j_ne_zero γ₂ τH
  have hj1 := j_ne_zero γ₁ (γ₂ • τH)
  have hsq := hεeq τH
  have hτH : ((τH : UpperHalfPlane) : ℂ) = τ := rfl
  rw [hτH] at hsm hsm3 hcoc hj2 hsq
  rw [← hτ'def] at hcoc hj1 hsq
  have L2 := hL₂ z τ hτ
  have L1 := hL₁ (z / ((γ₂ 1 0 : ℂ) * τ + γ₂ 1 1)) τ' hτ'
  rw [← hsm] at L2
  rw [L2] at L1
  -- rewrite the goal in terms of `γ₁` at `τ'`
  set j₁ := (γ₁ 1 0 : ℂ) * τ' + γ₁ 1 1
  set j₂ := (γ₂ 1 0 : ℂ) * τ + γ₂ 1 1
  have hz : z / (((γ₁ * γ₂) 1 0 : ℂ) * τ + (γ₁ * γ₂) 1 1) = z / j₂ / j₁ := by
    rw [← hcoc]; field_simp
  rw [← hsm3, hz, L1]
  -- the exponents
  obtain ⟨-, -, e3, e4⟩ := mul_entries γ₁ γ₂
  have hdet := det_SL γ₂
  have key : (γ₁ 1 0 : ℂ) + γ₂ 1 0 * (j₁ * j₂) = ((γ₁ * γ₂) 1 0 : ℂ) * j₂ := by
    rw [hcoc, e3, e4]; simp only [j₂]; linear_combination (-(γ₁ 1 0 : ℂ)) * hdet
  clear_value j₁ j₂
  have hE : cexp (π * I * (γ₁ 1 0 : ℂ) * (z / j₂) ^ 2 / j₁) *
      cexp (π * I * (γ₂ 1 0 : ℂ) * z ^ 2 / j₂) =
      cexp (π * I * ((γ₁ * γ₂) 1 0 : ℂ) * z ^ 2 / (j₁ * j₂)) := by
    rw [← Complex.exp_add]; congr 1
    calc π * I * (γ₁ 1 0 : ℂ) * (z / j₂) ^ 2 / j₁ + π * I * (γ₂ 1 0 : ℂ) * z ^ 2 / j₂
        = π * I * z ^ 2 * ((γ₁ 1 0 : ℂ) + γ₂ 1 0 * (j₁ * j₂)) / (j₁ * j₂ ^ 2) := by
          field_simp
      _ = π * I * z ^ 2 * (((γ₁ * γ₂) 1 0 : ℂ) * j₂) / (j₁ * j₂ ^ 2) := by rw [key]
      _ = _ := by field_simp
  rw [show χ₁ * sqrtBranch j₁ * cexp (π * I * (γ₁ 1 0 : ℂ) * (z / j₂) ^ 2 / j₁) *
      (χ₂ * sqrtBranch j₂ * cexp (π * I * (γ₂ 1 0 : ℂ) * z ^ 2 / j₂) * jacobiTheta z τ) =
      χ₁ * χ₂ * (sqrtBranch j₁ * sqrtBranch j₂) *
        (cexp (π * I * (γ₁ 1 0 : ℂ) * (z / j₂) ^ 2 / j₁) *
          cexp (π * I * (γ₂ 1 0 : ℂ) * z ^ 2 / j₂)) * jacobiTheta z τ by ring, hsq, hE, hcoc]
  ring

private lemma inv_entry_10 (γ : SL(2, ℤ)) : ((γ⁻¹ : SL(2, ℤ)) 1 0 : ℂ) = -(γ 1 0 : ℂ) := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma thetaGood_inv {γ : SL(2, ℤ)} (h : ThetaGood γ) : ThetaGood γ⁻¹ := by
  obtain ⟨χ, h8, hL⟩ := h
  obtain ⟨ε, hε, hεeq⟩ := sqrtUHP_cocycle_sign γ γ⁻¹
  have hχ0 : χ ≠ 0 := by intro h0; rw [h0] at h8; norm_num at h8
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε * χ⁻¹, ?_, fun z τ hτ ↦ ?_⟩
  · rw [mul_pow, inv_pow, h8, inv_one, mul_one, show ε ^ 8 = (ε ^ 2) ^ 4 by ring, hε2, one_pow]
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hτH : ((τH : UpperHalfPlane) : ℂ) = τ := rfl
  have hsm := coe_smul_SL γ⁻¹ τH
  have hback := coe_smul_SL γ (γ⁻¹ • τH)
  rw [smul_inv_smul, hτH] at hback
  rw [hτH] at hsm
  set τ' : ℂ := ((γ⁻¹ • τH : UpperHalfPlane) : ℂ) with hτ'def
  have hτ' : 0 < τ'.im := (γ⁻¹ • τH).im_pos
  have hcoc := j_cocycle γ γ⁻¹ τH
  have hsq := hεeq τH
  rw [hτH] at hcoc hsq
  rw [← hτ'def] at hcoc hsq
  simp only [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne one_ne_zero,
    Matrix.one_apply_eq, Int.cast_zero, Int.cast_one, zero_mul, zero_add] at hcoc hsq
  rw [show sqrtBranch 1 = 1 by simp [sqrtBranch, Complex.sqrt], mul_one] at hsq
  have L := hL (z / (((γ⁻¹ : SL(2, ℤ)) 1 0 : ℂ) * τ + (γ⁻¹ : SL(2, ℤ)) 1 1)) τ' hτ'
  rw [← hback] at L
  rw [← hsm]
  set jγ := (γ 1 0 : ℂ) * τ' + γ 1 1
  set j' := ((γ⁻¹ : SL(2, ℤ)) 1 0 : ℂ) * τ + (γ⁻¹ : SL(2, ℤ)) 1 1
  have hc' : ((γ⁻¹ : SL(2, ℤ)) 1 0 : ℂ) = -(γ 1 0 : ℂ) := inv_entry_10 γ
  rw [hc']
  clear_value jγ j'
  have hj' : j' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcoc; exact zero_ne_one hcoc
  have hjγ : jγ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcoc; exact zero_ne_one hcoc
  rw [div_div, mul_comm j' jγ, hcoc, div_one] at L
  rw [L]
  have hE : cexp (π * I * -(γ 1 0 : ℂ) * z ^ 2 / j') *
      cexp (π * I * (γ 1 0 : ℂ) * (z / j') ^ 2 / jγ) = 1 := by
    rw [← Complex.exp_add]
    have hinv : 1 / jγ = j' := by field_simp; linear_combination -hcoc
    rw [show π * I * -(γ 1 0 : ℂ) * z ^ 2 / j' + π * I * (γ 1 0 : ℂ) * (z / j') ^ 2 / jγ =
        π * I * (γ 1 0 : ℂ) * z ^ 2 / j' ^ 2 * (1 / jγ - j') by field_simp; ring, hinv, sub_self,
      mul_zero, Complex.exp_zero]
  have hP : χ⁻¹ * χ = 1 := inv_mul_cancel₀ hχ0
  set X := jacobiTheta (z / j') τ'
  set Q := sqrtBranch jγ * sqrtBranch j'
  set R := cexp (π * I * -(γ 1 0 : ℂ) * z ^ 2 / j') * cexp (π * I * (γ 1 0 : ℂ) * (z / j') ^ 2 / jγ)
  have hQ : Q = ε := hsq
  have hR : R = 1 := hE
  rw [show ε * χ⁻¹ * sqrtBranch j' * cexp (π * I * -(γ 1 0 : ℂ) * z ^ 2 / j') *
      (χ * sqrtBranch jγ * cexp (π * I * (γ 1 0 : ℂ) * (z / j') ^ 2 / jγ) * X) =
      ε * (χ⁻¹ * χ) * Q * R * X by simp only [Q, R]; ring, hP, hQ, hR]
  linear_combination (-X) * hε2

private lemma thetaGood_all (γ : SL(2, ℤ)) : ThetaGood γ := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    exacts [thetaGood_S, thetaGood_T]
  | one => exact thetaGood_one
  | mul x y _ _ hx hy => exact thetaGood_mul hx hy
  | inv x _ hx => exact thetaGood_inv hx

/-- **Lemma 2.6.3** (`p1:lem:thetamult`). For every `γ ∈ SL(2, ℤ)` there is a constant `χ(γ)`,
independent of `z` and `τ`, with
`ϑ(z/(cτ + d); γτ) = χ(γ) √(cτ + d) e^{πicz²/(cτ + d)} ϑ(z; τ)` (equation `(eq:110)`),
`χ(γ)⁸ = 1`, and `χ(γ) = v(γ, τ)³` for every `τ ∈ ℍ` (equation `(eq:chiv)`). -/
theorem jacobiTheta_modular_multiplier (γ : SL(2, ℤ)) :
    ∃ χ : ℂ,
      (∀ z τ : ℂ, 0 < τ.im →
        jacobiTheta (z / ((γ 1 0 : ℂ) * τ + γ 1 1))
            (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)) =
          χ * sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1) *
            cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / ((γ 1 0 : ℂ) * τ + γ 1 1)) *
            jacobiTheta z τ) ∧
      χ ^ 8 = 1 ∧
      ∀ τ : ℂ, 0 < τ.im → χ = etaMultiplier γ τ ^ 3 := by
  obtain ⟨χ, h8, hL⟩ := thetaGood_all γ
  refine ⟨χ, hL, h8, fun τ hτ ↦ ?_⟩
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hj := j_ne_zero γ τH
  have hsm := coe_smul_SL γ τH
  have hτH : ((τH : UpperHalfPlane) : ℂ) = τ := rfl
  rw [hτH] at hj hsm
  set j := (γ 1 0 : ℂ) * τ + γ 1 1
  set w := ((γ 0 0 : ℂ) * τ + γ 0 1) / j
  have hw : 0 < w.im := by rw [← hsm]; exact (γ • τH).im_pos
  have hfun : (fun z ↦ jacobiTheta (z / j) w) =
      fun z ↦ χ * sqrtBranch j * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / j) * jacobiTheta z τ :=
    funext fun z ↦ hL z τ hτ
  have hLd : HasDerivAt (fun z ↦ jacobiTheta (z / j) w)
      (deriv (fun z ↦ jacobiTheta z w) 0 * (1 / j)) 0 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ z / j) (1 / j) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const j
    exact (show HasDerivAt (fun z ↦ jacobiTheta z w) (deriv (fun z ↦ jacobiTheta z w) 0)
      ((0 : ℂ) / j) by rw [zero_div]; exact (jacobiTheta_differentiable_z w hw 0).hasDerivAt).comp
      (0 : ℂ) h2
  have hE : HasDerivAt (fun z : ℂ ↦ cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / j)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (π * I * (γ 1 0 : ℂ))).div_const j |>.cexp
    simpa using h
  have hRd : HasDerivAt
      (fun z ↦ χ * sqrtBranch j * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / j) * jacobiTheta z τ)
      (χ * sqrtBranch j * deriv (fun z ↦ jacobiTheta z τ) 0) 0 := by
    have := (hE.const_mul (χ * sqrtBranch j)).mul (jacobiTheta_differentiable_z τ hτ 0).hasDerivAt
    convert this using 1
    simp
  rw [hfun] at hLd
  have heq := hLd.unique hRd
  rw [deriv_jacobiTheta_zero_eq_eta_cube w hw, deriv_jacobiTheta_zero_eq_eta_cube τ hτ] at heq
  have hs0 : sqrtBranch j ≠ 0 := sqrtBranch_ne_zero hj
  have hs2 : sqrtBranch j ^ 2 = j := sqrtBranch_sq j
  have hη : eta τ ≠ 0 := eta_ne_zero τ hτ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  show χ = (eta w / (sqrtBranch j * eta τ)) ^ 3
  clear_value w j
  have hden : (sqrtBranch j * eta τ) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hs0 hη)
  rw [div_pow, eq_div_iff hden, mul_pow,
    show sqrtBranch j ^ 3 = sqrtBranch j ^ 2 * sqrtBranch j by ring, hs2]
  field_simp at heq
  linear_combination heq

/-! ## Row 2.6.4 (`p1:lem:vconst`) -/

private lemma continuousOn_etaMultiplier (γ : SL(2, ℤ)) :
    ContinuousOn (etaMultiplier γ) {τ : ℂ | 0 < τ.im} := by
  have hη : ContinuousOn eta {τ : ℂ | 0 < τ.im} := eta_differentiableOn.continuousOn
  have hden : ∀ τ ∈ {τ : ℂ | 0 < τ.im}, (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := fun τ hτ ↦
    j_ne_zero γ ⟨τ, hτ⟩
  have hmob : ContinuousOn (fun τ : ℂ ↦ ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1))
      {τ : ℂ | 0 < τ.im} :=
    (by fun_prop : Continuous fun τ : ℂ ↦ (γ 0 0 : ℂ) * τ + γ 0 1).continuousOn.div
      (by fun_prop : Continuous fun τ : ℂ ↦ (γ 1 0 : ℂ) * τ + γ 1 1).continuousOn hden
  have hmaps : MapsTo (fun τ : ℂ ↦ ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1))
      {τ : ℂ | 0 < τ.im} {τ : ℂ | 0 < τ.im} := fun τ hτ ↦ by
    have := coe_smul_SL γ ⟨τ, hτ⟩
    show 0 < (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)).im
    rw [show (((⟨τ, hτ⟩ : UpperHalfPlane) : ℂ)) = τ from rfl] at this
    rw [← this]; exact (γ • (⟨τ, hτ⟩ : UpperHalfPlane)).im_pos
  have hsq : ContinuousOn (fun τ : ℂ ↦ sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1))
      {τ : ℂ | 0 < τ.im} := by
    by_cases hc : (γ 1 0 : ℂ) = 0
    · simp only [hc, zero_mul, zero_add]; exact continuousOn_const
    · intro τ hτ
      have hslit : (γ 1 0 : ℂ) * τ + γ 1 1 ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right
        have hc' : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
        simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
        exact mul_ne_zero hc' (ne_of_gt hτ)
      have h := ContinuousAt.comp (g := fun x : ℂ ↦ x ^ (2 : ℂ)⁻¹)
        (f := fun τ : ℂ ↦ (γ 1 0 : ℂ) * τ + γ 1 1) (x := τ)
        (continuousAt_cpow_const (b := (2 : ℂ)⁻¹) hslit)
        (by fun_prop : ContinuousAt (fun τ : ℂ ↦ (γ 1 0 : ℂ) * τ + γ 1 1) τ)
      have e : (fun τ : ℂ ↦ sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1)) =
          (fun x : ℂ ↦ x ^ (2 : ℂ)⁻¹) ∘ (fun τ : ℂ ↦ (γ 1 0 : ℂ) * τ + γ 1 1) := by
        funext x; simp [sqrtBranch, Complex.sqrt]
      rw [e]; exact h.continuousWithinAt
  unfold etaMultiplier
  exact (hη.comp hmob hmaps).div (hsq.mul hη) fun τ hτ ↦
    mul_ne_zero (sqrtBranch_ne_zero (hden τ hτ)) (eta_ne_zero τ hτ)

/-- **Lemma 2.6.4** (`p1:lem:vconst`). For every `γ ∈ SL(2, ℤ)`, `τ ↦ v(γ, τ)` is constant
on `ℍ`. (The relation `v(γ)³ = χ(γ)` is equation `(eq:chiv)` of Lemma 2.6.3.) -/
theorem etaMultiplier_const (γ : SL(2, ℤ)) {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    etaMultiplier γ τ = etaMultiplier γ τ' := by
  obtain ⟨χ, -, -, hχ⟩ := jacobiTheta_modular_multiplier γ
  have hfin : ({x : ℂ | x ^ 3 = χ}).Finite :=
    (Polynomial.nthRoots 3 χ).toFinset.finite_toSet.subset fun x hx ↦ by
      simp [Polynomial.mem_nthRoots]; exact hx
  exact (convex_halfSpace_im_gt 0).isPreconnected.constant_of_mapsTo hfin.isDiscrete
    (continuousOn_etaMultiplier γ) (fun σ hσ ↦ (hχ σ hσ).symm) hτ hτ'

/-- Lemma 2.6.4: `v(γ)²⁴ = 1`. -/
theorem etaMultiplier_pow_24 (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    etaMultiplier γ τ ^ 24 = 1 := by
  obtain ⟨χ, -, h8, hχ⟩ := jacobiTheta_modular_multiplier γ
  rw [show etaMultiplier γ τ ^ 24 = (etaMultiplier γ τ ^ 3) ^ 8 by ring, ← hχ τ hτ, h8]

/-! ## Row 2.6.5: auxiliary lemmas -/

private lemma not_mem_lattice_add {u τ : ℂ} (hu : u ∉ lattice τ) (k l : ℤ) :
    u + k * τ + l ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨n - k, m - l, by push_cast; linear_combination h⟩

private lemma not_mem_lattice_neg {u τ : ℂ} (hu : u ∉ lattice τ) : -u ∉ lattice τ := by
  rintro ⟨n, m, h⟩; exact hu ⟨-n, -m, by push_cast; linear_combination -h⟩

private lemma isClosed_lattice {τ : ℂ} (hτ : 0 < τ.im) : IsClosed (lattice τ) := by
  have hy : τ.im ≠ 0 := hτ.ne'
  have heq : lattice τ = (fun z : ℂ ↦ (z.im / τ.im, z.re - z.im / τ.im * τ.re)) ⁻¹'
      (range (Int.cast : ℤ → ℝ) ×ˢ range (Int.cast : ℤ → ℝ)) := by
    ext z
    simp only [lattice, mem_ofPred_eq, mem_preimage, mem_prod, mem_range]
    constructor
    · rintro ⟨n, m, rfl⟩
      refine ⟨⟨n, ?_⟩, ⟨m, ?_⟩⟩
      · simp [add_im]; field_simp
      · simp [add_re, add_im]; field_simp; ring
    · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
      refine ⟨n, m, Complex.ext ?_ ?_⟩
      · simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
        rw [hn, hm]; ring
      · simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
        rw [hn]; field_simp
  rw [heq]
  refine IsClosed.preimage (by fun_prop) ?_
  exact Int.isClosedEmbedding_coe_real.isClosed_range.prod
    Int.isClosedEmbedding_coe_real.isClosed_range

private lemma countable_lattice (τ : ℂ) : (lattice τ).Countable := by
  have : lattice τ = range (fun p : ℤ × ℤ ↦ (p.1 : ℂ) * τ + p.2) := by
    ext z; simp [lattice, eq_comm]
  rw [this]; exact countable_range _

/-- `u ↦ R(u; τ)` is `C^∞` on `ℂ` (Lemma 2.5.7). -/
private lemma contDiff_correctionR_fst {τ : ℂ} (hτ : 0 < τ.im) :
    ContDiff ℝ ∞ (fun w ↦ correctionR w τ) := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  have h := correctionR_contDiffOn.contDiffAt
    (hU.mem_nhds (show (w, τ) ∈ {p : ℂ × ℂ | 0 < p.2.im} from hτ))
  exact h.comp w (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z, τ)) w)

private lemma continuous_correctionR_fst {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (fun w ↦ correctionR w τ) :=
  (contDiff_correctionR_fst hτ).continuous

private lemma not_mem_lattice_add_int {u τ : ℂ} (hu : u ∉ lattice τ) (l : ℤ) :
    u + l ∉ lattice τ := by simpa using not_mem_lattice_add hu 0 l

private lemma not_mem_lattice_add_mul_tau {u τ : ℂ} (hu : u ∉ lattice τ) (k : ℤ) :
    u + k * τ ∉ lattice τ := by simpa using not_mem_lattice_add hu k 0

/-- Step 1 of the proof of Theorem 2.6.5(1): the four elementary relations. -/
private lemma muTilde_add_one_left {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde (u + 1) v τ = -muTilde u v τ := by
  unfold muTilde
  rw [lerchMu_add_one_left hτ hu hv, show u + 1 - v = (u - v) + 1 by ring,
    correctionR_add_one _ _ hτ]; ring

private lemma muTilde_add_one_right {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde u (v + 1) τ = -muTilde u v τ := by
  unfold muTilde
  have h := correctionR_add_one (u - (v + 1)) τ hτ
  rw [show u - (v + 1) + 1 = u - v by ring] at h
  rw [lerchMu_add_one_right hτ hu hv, h]; ring

private lemma muTilde_add_tau_left {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    muTilde (u + τ) v τ = -cexp (2 * π * I * (u - v) + π * I * τ) * muTilde u v τ := by
  have hμ := lerchMu_add_tau_left hτ hu hv
  have hR := correctionR_add_tau (u - v) τ hτ
  rw [show u - v + τ = u + τ - v by ring] at hR
  have he : cexp (2 * π * I * (u - v) + π * I * τ) * cexp (-2 * π * I * (u - v) - π * I * τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  unfold muTilde
  linear_combination (cexp (2 * π * I * (u - v) + π * I * τ)) * hμ +
    (cexp (2 * π * I * (u - v) + π * I * τ) * (I / 2)) * hR -
    (lerchMu (u + τ) v τ + I / 2 * correctionR (u + τ - v) τ) * he

private lemma muTilde_symm' {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde v u τ = muTilde u v τ := by
  unfold muTilde
  rw [lerchMu_symm hτ hu hv, show v - u = -(u - v) by ring, correctionR_neg _ _ hτ]

private lemma muTilde_add_tau_right {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    muTilde u (v + τ) τ = -cexp (2 * π * I * (v - u) + π * I * τ) * muTilde u v τ := by
  have hvτ : v + τ ∉ lattice τ := by simpa using not_mem_lattice_add_mul_tau hv 1
  rw [muTilde_symm' hτ hvτ hu, muTilde_add_tau_left hτ hv hu, muTilde_symm' hτ hu hv]

/-- Iterating the integer shifts. -/
private lemma muTilde_add_int_left {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) (l : ℤ) :
    ∀ u, u ∉ lattice τ → muTilde (u + l) v τ = (-1 : ℂ) ^ l * muTilde u v τ := by
  induction l using Int.induction_on with
  | zero => intro u hu; simp
  | succ i ih =>
    intro u hu
    rw [show u + ((i : ℤ) + 1 : ℤ) = (u + (i : ℤ)) + 1 by push_cast; ring,
      muTilde_add_one_left hτ (not_mem_lattice_add_int hu i) hv, ih u hu, zpow_add_one₀ (by norm_num)]
    ring
  | pred i ih =>
    intro u hu
    have h := muTilde_add_one_left hτ (not_mem_lattice_add_int hu (-(i : ℤ) - 1)) hv
    rw [show u + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = u + ((-(i : ℤ) : ℤ) : ℂ) by push_cast; ring,
      ih u hu] at h
    rw [zpow_sub_one₀ (by norm_num)]
    linear_combination h

private lemma muTilde_add_int_right {u τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) (n : ℤ) :
    ∀ v, v ∉ lattice τ → muTilde u (v + n) τ = (-1 : ℂ) ^ n * muTilde u v τ := by
  intro v hv
  rw [muTilde_symm' hτ (not_mem_lattice_add_int hv n) hu, muTilde_add_int_left hτ hu n v hv,
    muTilde_symm' hτ hu hv]

/-- Step 2 of the proof of Theorem 2.6.5(1). -/
private lemma muTilde_add_mul_tau_left {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) (k : ℤ) :
    ∀ u, u ∉ lattice τ → muTilde (u + k * τ) v τ =
      (-1 : ℂ) ^ k * cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * k * (u - v)) * muTilde u v τ := by
  induction k using Int.induction_on with
  | zero => intro u hu; simp
  | succ i ih =>
    intro u hu
    rw [show u + (((i : ℤ) + 1 : ℤ) : ℂ) * τ = (u + (i : ℤ) * τ) + τ by push_cast; ring,
      muTilde_add_tau_left hτ (not_mem_lattice_add_mul_tau hu i) hv, ih u hu,
      zpow_add_one₀ (by norm_num)]
    have he : cexp (2 * π * I * (u + (i : ℤ) * τ - v) + π * I * τ) *
        cexp (π * I * ((i : ℤ) : ℂ) ^ 2 * τ + 2 * π * I * (i : ℤ) * (u - v)) =
        cexp (π * I * (((i : ℤ) + 1 : ℤ) : ℂ) ^ 2 * τ + 2 * π * I * ((i : ℤ) + 1 : ℤ) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (-(-1 : ℂ) ^ (i : ℤ) * muTilde u v τ) * he
  | pred i ih =>
    intro u hu
    have h := muTilde_add_tau_left hτ (not_mem_lattice_add_mul_tau hu (-(i : ℤ) - 1)) hv
    rw [show u + ((-(i : ℤ) - 1 : ℤ) : ℂ) * τ + τ = u + ((-(i : ℤ) : ℤ) : ℂ) * τ by push_cast; ring,
      ih u hu] at h
    have he : cexp (2 * π * I * (u + ((-(i : ℤ) - 1 : ℤ) : ℂ) * τ - v) + π * I * τ) *
        cexp (π * I * ((-(i : ℤ) - 1 : ℤ) : ℂ) ^ 2 * τ +
          2 * π * I * ((-(i : ℤ) - 1 : ℤ) : ℂ) * (u - v)) =
        cexp (π * I * ((-(i : ℤ) : ℤ) : ℂ) ^ 2 * τ + 2 * π * I * ((-(i : ℤ) : ℤ) : ℂ) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [zpow_sub_one₀ (by norm_num)]
    apply mul_left_cancel₀ (Complex.exp_ne_zero
      (2 * π * I * (u + ((-(i : ℤ) - 1 : ℤ) : ℂ) * τ - v) + π * I * τ))
    linear_combination h + ((-1 : ℂ) ^ (-(i : ℤ)) * muTilde u v τ) * he

private lemma muTilde_add_mul_tau_right {u τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) (m : ℤ) :
    ∀ v, v ∉ lattice τ → muTilde u (v + m * τ) τ =
      (-1 : ℂ) ^ m * cexp (π * I * (m : ℂ) ^ 2 * τ + 2 * π * I * m * (v - u)) * muTilde u v τ := by
  intro v hv
  rw [muTilde_symm' hτ (not_mem_lattice_add_mul_tau hv m) hu, muTilde_add_mul_tau_left hτ hu m v hv,
    muTilde_symm' hτ hu hv]

/-! ### Theorem 2.6.5(2) -/

/-- `(eq:mtT)`: `μ̃(u, v; τ + 1) = e^{-πi/4} μ̃(u, v; τ)`. -/
private lemma muTilde_tau_add_one {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde u v (τ + 1) = cexp (-π * I / 4) * muTilde u v τ := by
  unfold muTilde
  rw [lerchMu_tau_add_one hτ hu hv, correctionR_tau_add_one _ _ hτ]; ring

/-- `(eq:mtS)`: `μ̃(u/τ, v/τ; -1/τ) = -√(-iτ) e^{-πi(u - v)²/τ} μ̃(u, v; τ)`. -/
private lemma muTilde_S {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    muTilde (u / τ) (v / τ) (-1 / τ) =
      -sqrtBranch (-I * τ) * cexp (-π * I * (u - v) ^ 2 / τ) * muTilde u v τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hs0 : sqrtBranch (-I * τ) ≠ 0 := sqrtBranch_ne_zero (by simpa using hτ0)
  have hμ := lerchMu_S hτ hu hv
  have hR := correctionR_S (u - v) τ hτ
  have hE : cexp (π * I * (u - v) ^ 2 / τ) * cexp (-π * I * (u - v) ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h0 : 1 / (2 * I) + I / 2 * 1 = 0 := by
    field_simp; rw [I_sq]; ring
  unfold muTilde
  rw [← sub_div]
  set s := sqrtBranch (-I * τ)
  set E := cexp (π * I * (u - v) ^ 2 / τ)
  set E' := cexp (-π * I * (u - v) ^ 2 / τ)
  set A := lerchMu (u / τ) (v / τ) (-1 / τ) + I / 2 * correctionR ((u - v) / τ) (-1 / τ)
  set B := lerchMu u v τ + I / 2 * correctionR (u - v) τ
  have key : 1 / s * E * A + B = 0 := by
    have := congrArg (· * mordellH (u - v) τ) h0
    simp only [zero_mul] at this
    linear_combination hμ + (I / 2) * hR + this
  have : A = -s * E' * B := by
    have h1 : E * A = -s * B := by field_simp at key; linear_combination key
    calc A = E' * (E * A) := by linear_combination (-A) * hE
      _ = _ := by rw [h1]; ring
  exact this

/-- The auxiliary function `m(u, v; τ) = ϑ(u - v; τ) μ̃(u, v; τ)` of Step 2. -/
private noncomputable def mFun (u v τ : ℂ) : ℂ := jacobiTheta (u - v) τ * muTilde u v τ

/-- `j(γ, τ) = cτ + d`. -/
private abbrev jSL (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℂ) * τ + γ 1 1

/-- The domain `𝒟` is preserved: `u ∉ Λ_τ ⇒ u/j(γ, τ) ∉ Λ_{γτ}`. -/
private lemma div_not_mem_lattice_smul (γ : SL(2, ℤ)) (τ : UpperHalfPlane) {u : ℂ}
    (hu : u ∉ lattice τ) : u / jSL γ τ ∉ lattice ((γ • τ : UpperHalfPlane) : ℂ) := by
  rintro ⟨n, m, h⟩
  have hj := j_ne_zero γ τ
  rw [coe_smul_SL] at h
  apply hu
  refine ⟨n * γ 0 0 + m * γ 1 0, n * γ 0 1 + m * γ 1 1, ?_⟩
  field_simp at h
  push_cast
  linear_combination h

/-- `γ` fixes `m` in the sense of `(eq:mgamma)`. -/
private def MGood (γ : SL(2, ℤ)) : Prop :=
  ∀ (τ : UpperHalfPlane) (u v : ℂ), u ∉ lattice τ → v ∉ lattice τ →
    mFun (u / jSL γ τ) (v / jSL γ τ) ((γ • τ : UpperHalfPlane) : ℂ) = jSL γ τ * mFun u v τ

private lemma mGood_one : MGood 1 := fun τ u v _ _ ↦ by simp [jSL]

private lemma mGood_T : MGood ModularGroup.T := by
  intro τ u v hu hv
  have hj : jSL ModularGroup.T τ = 1 := by simp [jSL, ModularGroup.T]
  have hT : ((ModularGroup.T • τ : UpperHalfPlane) : ℂ) = τ + 1 := by
    rw [coe_smul_SL]; simp [ModularGroup.T]
  rw [hj, hT, div_one, div_one, one_mul, mFun, mFun, jacobiTheta_tau_add_one _ _ τ.im_pos,
    muTilde_tau_add_one τ.im_pos hu hv]
  have : cexp (π * I / 4) * cexp (-π * I / 4) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (jacobiTheta (u - v) τ * muTilde u v τ) * this

private lemma mGood_S : MGood ModularGroup.S := by
  intro τ u v hu hv
  have hτ := τ.im_pos
  have hj : jSL ModularGroup.S τ = τ := by simp [jSL, ModularGroup.S]
  have hS : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / τ := by
    rw [coe_smul_SL]; simp [ModularGroup.S]
  rw [hj, hS, mFun, mFun, ← sub_div, jacobiTheta_S _ _ hτ, muTilde_S hτ hu hv]
  have hs2 : sqrtBranch (-I * τ) ^ 2 = -I * τ := sqrtBranch_sq _
  have hE : cexp (π * I * (u - v) ^ 2 / τ) * cexp (-π * I * (u - v) ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (I * jacobiTheta (u - v) τ * muTilde u v τ) * hs2 +
    (I * sqrtBranch (-I * τ) ^ 2 * jacobiTheta (u - v) τ * muTilde u v τ) * hE +
    (-(jacobiTheta (u - v) τ * muTilde u v τ * τ)) * I_sq

private lemma mGood_mul {γ₁ γ₂ : SL(2, ℤ)} (h₁ : MGood γ₁) (h₂ : MGood γ₂) : MGood (γ₁ * γ₂) := by
  intro τ u v hu hv
  have hcoc := j_cocycle γ₁ γ₂ τ
  have hj2 := j_ne_zero γ₂ τ
  have hj1 := j_ne_zero γ₁ (γ₂ • τ)
  have e1 : u / jSL (γ₁ * γ₂) τ = u / jSL γ₂ τ / jSL γ₁ ((γ₂ • τ : UpperHalfPlane) : ℂ) := by
    simp only [jSL]; rw [← hcoc]; field_simp
  have e2 : v / jSL (γ₁ * γ₂) τ = v / jSL γ₂ τ / jSL γ₁ ((γ₂ • τ : UpperHalfPlane) : ℂ) := by
    simp only [jSL]; rw [← hcoc]; field_simp
  rw [e1, e2, mul_smul, h₁ (γ₂ • τ) _ _ (div_not_mem_lattice_smul γ₂ τ hu)
    (div_not_mem_lattice_smul γ₂ τ hv), h₂ τ u v hu hv]
  simp only [jSL]; rw [← hcoc]; ring

private lemma mGood_inv {γ : SL(2, ℤ)} (h : MGood γ) : MGood γ⁻¹ := by
  intro τ u v hu hv
  set τ' : UpperHalfPlane := γ⁻¹ • τ
  have hcoc := j_cocycle γ γ⁻¹ τ
  simp only [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne one_ne_zero,
    Matrix.one_apply_eq, Int.cast_zero, Int.cast_one, zero_mul, zero_add] at hcoc
  have hj' : jSL γ⁻¹ τ ≠ 0 := j_ne_zero γ⁻¹ τ
  have hjγ : jSL γ τ' ≠ 0 := j_ne_zero γ τ'
  have hu' := div_not_mem_lattice_smul γ⁻¹ τ hu
  have hv' := div_not_mem_lattice_smul γ⁻¹ τ hv
  have H := h τ' _ _ hu' hv'
  have hback : γ • τ' = τ := smul_inv_smul γ τ
  have e : ∀ w : ℂ, w / jSL γ⁻¹ τ / jSL γ τ' = w := fun w ↦ by
    rw [div_div, mul_comm]; simp only [jSL] at hcoc ⊢; rw [hcoc, div_one]
  rw [e, e, hback] at H
  -- `m(u, v; τ) = j(γ, τ') m(u', v'; τ')` and `j(γ, τ') j(γ⁻¹, τ) = 1`
  have hinv : jSL γ⁻¹ τ = (jSL γ τ')⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hcoc
  rw [H, ← mul_assoc, hinv, inv_mul_cancel₀ hjγ, one_mul]

private lemma mGood_all (γ : SL(2, ℤ)) : MGood γ := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    exacts [mGood_S, mGood_T]
  | one => exact mGood_one
  | mul x y _ _ hx hy => exact mGood_mul hx hy
  | inv x _ hx => exact mGood_inv hx

/-- Step 5 of the proof of Theorem 2.6.5(2), on the set where `ϑ(u - v; τ) ≠ 0`. -/
private lemma muTilde_SL2Z_of_not_mem (γ : SL(2, ℤ)) {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) (huv : u - v ∉ lattice τ) :
    muTilde (u / ((γ 1 0 : ℂ) * τ + γ 1 1)) (v / ((γ 1 0 : ℂ) * τ + γ 1 1))
        (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)) =
      (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1) *
        cexp (-π * I * (γ 1 0 : ℂ) * (u - v) ^ 2 / ((γ 1 0 : ℂ) * τ + γ 1 1)) *
        muTilde u v τ := by
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hτH : ((τH : UpperHalfPlane) : ℂ) = τ := rfl
  have H := mGood_all γ τH u v hu hv
  rw [coe_smul_SL] at H
  simp only [jSL, hτH] at H
  have hj0 := j_ne_zero γ τH
  rw [hτH] at hj0
  obtain ⟨χ, hlaw, h8, hχ⟩ := jacobiTheta_modular_multiplier γ
  have hL := hlaw (u - v) τ hτ
  rw [mFun, mFun, ← sub_div, hL] at H
  rw [← hχ τ hτ]
  have hθ : jacobiTheta (u - v) τ ≠ 0 := fun h ↦ huv ((jacobiTheta_eq_zero_iff _ _ hτ).1 h)
  have hχ0 : χ ≠ 0 := by intro h0; rw [h0] at h8; norm_num at h8
  set j := (γ 1 0 : ℂ) * τ + γ 1 1
  have hs0 : sqrtBranch j ≠ 0 := sqrtBranch_ne_zero hj0
  have hs2 : sqrtBranch j ^ 2 = j := sqrtBranch_sq _
  set E := cexp (π * I * (γ 1 0 : ℂ) * (u - v) ^ 2 / j)
  set E' := cexp (-π * I * (γ 1 0 : ℂ) * (u - v) ^ 2 / j)
  have hE : E * E' = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  set M := muTilde (u / j) (v / j) (((γ 0 0 : ℂ) * τ + γ 0 1) / j)
  have h1 : χ * sqrtBranch j * E * M = j * muTilde u v τ := by
    apply mul_left_cancel₀ hθ; linear_combination H
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hχ0 hs0) hE0)
  rw [h1]
  calc j * muTilde u v τ = (χ * χ⁻¹) * sqrtBranch j ^ 2 * (E * E') * muTilde u v τ := by
        rw [mul_inv_cancel₀ hχ0, hs2, hE]; ring
    _ = _ := by ring

/-! ## Row 2.6.5 (`p1:thm:mutilde`) -/

/-- **Theorem 2.6.5(1)** (`p1:thm:mutilde`, Zwegers 1.11). For `k, l, m, n ∈ ℤ`,
`μ̃(u + kτ + l, v + mτ + n) = (-1)^{k+l+m+n} e^{πi(k-m)²τ + 2πi(k-m)(u-v)} μ̃(u, v)`. -/
theorem muTilde_add_lattice {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) (k l m n : ℤ) :
    muTilde (u + k * τ + l) (v + m * τ + n) τ =
      (-1 : ℂ) ^ (k + l + m + n) *
        cexp (π * I * ((k : ℂ) - m) ^ 2 * τ + 2 * π * I * ((k : ℂ) - m) * (u - v)) *
        muTilde u v τ := by
  have hu1 : u + k * τ ∉ lattice τ := not_mem_lattice_add_mul_tau hu k
  have hv1 : v + m * τ ∉ lattice τ := not_mem_lattice_add_mul_tau hv m
  rw [muTilde_add_int_left hτ (not_mem_lattice_add_int hv1 n) l _ hu1,
    muTilde_add_int_right hτ hu1 n _ hv1, muTilde_add_mul_tau_left hτ hv1 k u hu,
    muTilde_add_mul_tau_right hτ hu m v hv]
  have he : cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * k * (u - (v + m * τ))) *
      cexp (π * I * (m : ℂ) ^ 2 * τ + 2 * π * I * m * (v - u)) =
      cexp (π * I * ((k : ℂ) - m) ^ 2 * τ + 2 * π * I * ((k : ℂ) - m) * (u - v)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← he]
  ring

/-- **Theorem 2.6.5(2)**. For `γ ∈ SL(2, ℤ)`,
`μ̃(u/(cτ + d), v/(cτ + d); γτ) = v(γ)⁻³ (cτ + d)^{1/2} e^{-πic(u - v)²/(cτ + d)} μ̃(u, v; τ)`. -/
theorem muTilde_SL2Z (γ : SL(2, ℤ)) {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) :
    muTilde (u / ((γ 1 0 : ℂ) * τ + γ 1 1)) (v / ((γ 1 0 : ℂ) * τ + γ 1 1))
        (((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1)) =
      (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch ((γ 1 0 : ℂ) * τ + γ 1 1) *
        cexp (-π * I * (γ 1 0 : ℂ) * (u - v) ^ 2 / ((γ 1 0 : ℂ) * τ + γ 1 1)) *
        muTilde u v τ := by
  -- the case `u - v ∉ Λ` is `muTilde_SL2Z_of_not_mem`; the rest follows by continuity in `v`
  set j := (γ 1 0 : ℂ) * τ + γ 1 1 with hjdef
  set τ' := ((γ 0 0 : ℂ) * τ + γ 0 1) / j with hτ'def
  set τH : UpperHalfPlane := ⟨τ, hτ⟩
  have hτH : ((τH : UpperHalfPlane) : ℂ) = τ := rfl
  have hsm : ((γ • τH : UpperHalfPlane) : ℂ) = τ' := by rw [coe_smul_SL, hτH]
  have hτ' : 0 < τ'.im := by rw [← hsm]; exact (γ • τH).im_pos
  have hdom : ∀ w, w ∉ lattice τ → w / j ∉ lattice τ' := fun w hw ↦ by
    have := div_not_mem_lattice_smul γ τH (u := w) hw
    simpa only [jSL, hτH, hsm] using this
  have hcontμ : ∀ {σ a : ℂ}, 0 < σ.im → a ∉ lattice σ →
      ContinuousOn (fun w ↦ muTilde a w σ) (lattice σ)ᶜ := by
    intro σ a hσ ha
    have hmap : MapsTo (fun w : ℂ ↦ (a, w)) (lattice σ)ᶜ ((lattice σ)ᶜ ×ˢ (lattice σ)ᶜ) :=
      fun w hw ↦ ⟨ha, hw⟩
    have hc : ContinuousOn (fun w : ℂ ↦ (a, w)) (lattice σ)ᶜ :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h1 : ContinuousOn (fun w ↦ lerchMu a w σ) (lattice σ)ᶜ :=
      ContinuousOn.comp (g := fun p : ℂ × ℂ ↦ lerchMu p.1 p.2 σ) (f := fun w : ℂ ↦ (a, w))
        (lerchMu_continuousOn hσ) hc hmap
    have h2 : Continuous (fun w ↦ I / 2 * correctionR (a - w) σ) :=
      continuous_const.mul ((continuous_correctionR_fst hσ).comp
        (continuous_const.sub continuous_id))
    exact h1.add h2.continuousOn
  set U := (lattice τ)ᶜ
  have hUo : IsOpen U := (isClosed_lattice hτ).isOpen_compl
  set D := {w : ℂ | u - w ∈ lattice τ}
  have hDc : D.Countable := by
    have : D = (fun z ↦ u - z) '' lattice τ := by
      ext w
      simp only [D, mem_ofPred_eq, mem_image]
      constructor
      · intro h; exact ⟨u - w, h, by ring⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [this]; exact (countable_lattice τ).image _
  have hdense : Dense Dᶜ := hDc.dense_compl ℝ
  have heq : EqOn (fun w ↦ muTilde (u / j) (w / j) τ')
      (fun w ↦ (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch j *
        cexp (-π * I * (γ 1 0 : ℂ) * (u - w) ^ 2 / j) * muTilde u w τ) (U ∩ Dᶜ) :=
    fun w hw ↦ muTilde_SL2Z_of_not_mem γ hτ hu hw.1 hw.2
  have hFc : ContinuousOn (fun w ↦ muTilde (u / j) (w / j) τ') U :=
    (hcontμ hτ' (hdom u hu)).comp (continuous_id.div_const j).continuousOn
      fun w hw ↦ hdom w hw
  have hGc : ContinuousOn (fun w ↦ (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch j *
      cexp (-π * I * (γ 1 0 : ℂ) * (u - w) ^ 2 / j) * muTilde u w τ) U :=
    have hc : Continuous (fun w : ℂ ↦ (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch j *
        cexp (-π * I * (γ 1 0 : ℂ) * (u - w) ^ 2 / j)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const j))
    ContinuousOn.mul (f := fun w : ℂ ↦ (etaMultiplier γ τ ^ 3)⁻¹ * sqrtBranch j *
        cexp (-π * I * (γ 1 0 : ℂ) * (u - w) ^ 2 / j)) (g := fun w ↦ muTilde u w τ)
      hc.continuousOn (hcontμ hτ hu)
  exact heq.of_subset_closure hFc hGc inter_subset_left
    (hdense.open_subset_closure_inter hUo) hv

/-- **Theorem 2.6.5(3)**, first part. `μ̃(-u, -v) = μ̃(u, v)`. -/
theorem muTilde_neg_neg {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde (-u) (-v) τ = muTilde u v τ := by
  unfold muTilde
  rw [lerchMu_neg_neg hτ hu hv, show -u - -v = -(u - v) by ring, correctionR_neg _ _ hτ]

/-- **Theorem 2.6.5(3)**, second part. `μ̃(v, u) = μ̃(u, v)`. -/
theorem muTilde_symm {u v τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) : muTilde v u τ = muTilde u v τ := by
  unfold muTilde
  rw [lerchMu_symm hτ hu hv, show v - u = -(u - v) by ring, correctionR_neg _ _ hτ]

/-- **Theorem 2.6.5(4)**. For `u, v, u + z, v + z ∉ Λ`,
`μ̃(u + z, v + z) - μ̃(u, v) = (1/(2πi)) ϑ'(0) ϑ(u + v + z) ϑ(z) /
(ϑ(u) ϑ(v) ϑ(u + z) ϑ(v + z))`. -/
theorem muTilde_add_add_sub {u v z τ : ℂ} (hτ : 0 < τ.im) (hu : u ∉ lattice τ)
    (hv : v ∉ lattice τ) (huz : u + z ∉ lattice τ) (hvz : v + z ∉ lattice τ) :
    muTilde (u + z) (v + z) τ - muTilde u v τ =
      1 / (2 * π * I) *
        (deriv (fun w ↦ jacobiTheta w τ) 0 * jacobiTheta (u + v + z) τ * jacobiTheta z τ /
          (jacobiTheta u τ * jacobiTheta v τ * jacobiTheta (u + z) τ *
            jacobiTheta (v + z) τ)) := by
  unfold muTilde
  rw [show u + z - (v + z) = u - v by ring, ← lerchMu_add_add_sub hτ hu hv huz hvz]
  ring

/-- **Theorem 2.6.5(5)**, no singularity off `Λ`: for `v ∉ Λ`, `u ↦ μ̃(u, v)` is `C^∞` (in the
real sense) on `ℂ \ Λ`. -/
theorem muTilde_contDiffOn_u {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    ContDiffOn ℝ ∞ (fun u ↦ muTilde u v τ) (lattice τ)ᶜ := by
  have hμ : ContDiffOn ℝ ∞ (fun u ↦ lerchMu u v τ) (lattice τ)ᶜ :=
    ((lerchMu_differentiableOn_u hτ hv).contDiffOn (isClosed_lattice hτ).isOpen_compl).restrict_scalars ℝ
  have hR : ContDiff ℝ ∞ (fun u ↦ I / 2 * correctionR (u - v) τ) :=
    contDiff_const.mul ((contDiff_correctionR_fst hτ).comp (contDiff_id.sub contDiff_const))
  exact hμ.add hR.contDiffOn

/-- Theorem 2.6.5(5), a singularity at every `u₀ = nτ + m`: `|μ̃(u, v)| → ∞` as `u → u₀`. -/
theorem muTilde_norm_tendsto_atTop {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) (n m : ℤ) :
    Tendsto (fun u ↦ ‖muTilde u v τ‖) (𝓝[≠] (n * τ + m)) atTop := by
  set u₀ : ℂ := n * τ + m
  obtain ⟨c, hc, hlim⟩ := lerchMu_simple_pole hτ hv n m
  -- `‖μ‖ → ∞`
  have h1 : Tendsto (fun u ↦ ‖(u - u₀) * lerchMu u v τ‖) (𝓝[≠] u₀) (𝓝 ‖c‖) := hlim.norm
  have h2 : Tendsto (fun u ↦ ‖u - u₀‖⁻¹) (𝓝[≠] u₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE u₀)
  have hμ : Tendsto (fun u ↦ ‖lerchMu u v τ‖) (𝓝[≠] u₀) atTop := by
    refine (h1.pos_mul_atTop (norm_pos_iff.2 hc) h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : ‖u - u₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hu)
    rw [norm_mul]; field_simp
  -- the correction term is bounded near `u₀`
  have hRc : Tendsto (fun u ↦ ‖I / 2 * correctionR (u - v) τ‖) (𝓝[≠] u₀)
      (𝓝 ‖I / 2 * correctionR (u₀ - v) τ‖) :=
    ((((continuous_const.mul ((continuous_correctionR_fst hτ).comp
      (continuous_id.sub continuous_const))).norm).tendsto u₀).mono_left nhdsWithin_le_nhds)
  set B := ‖I / 2 * correctionR (u₀ - v) τ‖ + 1
  have hB : ∀ᶠ u in 𝓝[≠] u₀, ‖I / 2 * correctionR (u - v) τ‖ ≤ B :=
    hRc.eventually (ge_mem_nhds (by simp [B]))
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-B) hμ)
  filter_upwards [hB] with u hu
  have := norm_sub_norm_le (lerchMu u v τ) (-(I / 2 * correctionR (u - v) τ))
  rw [norm_neg, sub_neg_eq_add] at this
  simp only [muTilde]; linarith

/-- Theorem 2.6.5(5): `lim_{u → 0} u μ̃(u, v) = (-1/(2πi)) / ϑ(v)`. -/
theorem muTilde_residue_zero {v τ : ℂ} (hτ : 0 < τ.im) (hv : v ∉ lattice τ) :
    Tendsto (fun u ↦ u * muTilde u v τ) (𝓝[≠] 0) (𝓝 (-1 / (2 * π * I) / jacobiTheta v τ)) := by
  have hR : Tendsto (fun u ↦ u * (I / 2 * correctionR (u - v) τ)) (𝓝[≠] 0) (𝓝 (0 * (I / 2 *
      correctionR (0 - v) τ))) :=
    (((continuous_id.mul (continuous_const.mul ((continuous_correctionR_fst hτ).comp
      (continuous_id.sub continuous_const)))).tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at hR
  have := (lerchMu_residue_zero hτ hv).add hR
  rw [add_zero] at this
  refine this.congr fun u ↦ ?_
  simp only [muTilde]; ring

end MockTheta.LerchSums
