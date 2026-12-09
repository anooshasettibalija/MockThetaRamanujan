import MockTheta.MockThetaConjectures.BFunction

/-!
# Hickerson's Theorem 3.2: the expansion of `B`

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.5 The function `B(z)` and a Hecke-type identity for `f₀, f₁`
(`p9:thm:B-three-two`).

Proves Hickerson's Theorem 3.2: the expansion of `B(z, q)` in terms of `f₀(q)`, `f₁(q)`, and the
two Lambert series `BL`, `BM`.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.BL`, `BM` — the two Lambert series.
* `MockTheta.MockThetaConjectures.Hickerson.summable_BL_BM` — their convergence.
* `MockTheta.MockThetaConjectures.Hickerson.B_expansion` — Hickerson's Theorem 3.2.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.5.5`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Row 10.5.5: Hickerson's Theorem 3.2 (`p9:thm:B-three-two`) -/

/-- First bilateral Lambert series `ℒ(z, q)` of Hickerson Thm. 3.2 (`p9:thm:B-three-two`). -/
noncomputable def BL (z q : ℂ) : ℂ :=
  2 * ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) /
    (1 - q ^ (6 * r + 2) * z)

/-- Second bilateral Lambert series `ℳ(z, q)` of Hickerson Thm. 3.2 (`p9:thm:B-three-two`). -/
noncomputable def BM (z q : ℂ) : ℂ :=
  2 * ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) /
    (1 - q ^ (6 * r + 2) * z⁻¹)

/-- Summability of the terms of `BL` and `BM` away from their poles (also reused in `10.1.2`). -/
lemma summable_BL_BM {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hznot : ∀ k : ℤ, z ≠ (q ^ 2) ^ k) :
    Summable (fun r : ℤ ↦ (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) /
      (1 - q ^ (6 * r + 2) * z)) ∧
    Summable (fun r : ℤ ↦ (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) /
      (1 - q ^ (6 * r + 2) * z⁻¹)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  let cB : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3)
  have hcB : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖cB r‖ * R ^ r.natAbs) := by
    intro R hR
    have hg := (summable_gaussian_int hq0 hq1 (α := 30) (by omega) (β := 30) hR).mul_left (‖q‖ ^ 3)
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    have hexp : 15 * r ^ 2 + 15 * r + 3 = ((30 : ℤ) * (r * (r - 1) / 2) + 30 * r) + 3 := by
      have hdvd : (2 : ℤ) ∣ r * (r - 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have h1 := Int.mul_ediv_cancel' hdvd
      linarith
    dsimp only [cB]
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, hexp,
      zpow_add₀ hq0.ne', zpow_ofNat]
    exact le_of_eq (by ring)
  have hL := (gaussian_lambert_diff hq0 hq1 (m := 6) (by omega) 2 5 5 hcB).1 z hz0 fun r h0 ↦ by
    have h1 : q ^ (6 * r + 2) * z = 1 := (sub_eq_zero.mp h0).symm
    have h2 : z = (q ^ 2) ^ (-(3 * r + 1)) := by
      rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
        show (2 : ℤ) * -(3 * r + 1) = -(6 * r + 2) by ring, zpow_neg]
      exact eq_inv_of_mul_eq_one_right h1
    exact hznot (-(3 * r + 1)) h2
  have hM := (gaussian_lambert_diff hq0 hq1 (m := 6) (by omega) 2 5 0 hcB).1 z⁻¹ (inv_ne_zero hz0)
    fun r h0 ↦ by
      have h1 : q ^ (6 * r + 2) * z⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have h2 : z = (q ^ 2) ^ (3 * r + 1) := by
        rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
          show (2 : ℤ) * (3 * r + 1) = 6 * r + 2 by ring]
        exact (eq_of_mul_inv_eq_one h1).symm
      exact hznot (3 * r + 1) h2
  refine ⟨hL.1.congr fun r ↦ by dsimp only [cB]; rw [Nat.cast_ofNat], hM.1.congr fun r ↦ ?_⟩
  dsimp only [cB]
  rw [Nat.cast_ofNat, add_zero, inv_zpow, ← zpow_neg, show -(5 * r) = -5 * r by ring]

/-- **Theorem 10.5.5** (`p9:thm:B-three-two`, Hickerson Thm. 3.2).
For `0 < ‖q‖ < 1` and `z ∈ ℂˣ \ q^(2ℤ)`,
`B(z, q) = q f₀(q) [z j(q⁶ z⁵, q³⁰) + z⁴ j(q²⁴ z⁵, q³⁰)]`
`        + f₁(q) [z² j(q¹² z⁵, q³⁰) + z³ j(q¹⁸ z⁵, q³⁰)] + BL(z, q) + BM(z, q)`. -/
theorem B_expansion {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) (hznot : ∀ k : ℤ, z ≠ (q ^ 2) ^ k) :
    B z q =
      q * f0 q * (z * j (q ^ 6 * z ^ 5) (q ^ 30) + z ^ 4 * j (q ^ 24 * z ^ 5) (q ^ 30)) +
      f1 q * (z ^ 2 * j (q ^ 12 * z ^ 5) (q ^ 30) + z ^ 3 * j (q ^ 18 * z ^ 5) (q ^ 30)) +
      BL z q + BM z q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq60 : 0 < ‖q ^ 6‖ := by rw [norm_pow]; exact pow_pos hq0 6
  have hq61 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq2ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
  have hq6ne : q ^ 6 ≠ 0 := pow_ne_zero 6 hqne
  let cB : ℤ → ℂ := fun r ↦ 2 * (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3)
  let L : ℂ → ℂ := fun w ↦ ∑' r : ℤ, cB r * w ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * w)
  let SM : ℂ → ℂ := fun w ↦ ∑' r : ℤ, cB r * w ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w)
  let M : ℂ → ℂ := fun w ↦ SM w⁻¹
  let F_raw : ℂ → ℂ := fun w ↦ B w q - L w - M w
  have hL_eq_BL : ∀ w : ℂ, L w = BL w q := fun w ↦ by
    simp only [L, BL, cB, ← tsum_mul_left]
    exact tsum_congr fun r ↦ by ring
  have hM_eq_BM : ∀ w : ℂ, M w = BM w q := fun w ↦ by
    simp only [M, SM, BM, cB, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [add_zero, inv_zpow, ← zpow_neg, show -(5 * r) = -5 * r by ring]; ring
  -- Gaussian decay of `cB`
  have hcB : ∀ R : ℝ, 0 < R → Summable (fun r : ℤ ↦ ‖cB r‖ * R ^ r.natAbs) := by
    intro R hR
    have hg := (summable_gaussian_int hq0 hq1 (α := 30) (by omega) (β := 30) hR).mul_left
      (2 * ‖q‖ ^ 3)
    refine hg.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    have hexp : 15 * r ^ 2 + 15 * r + 3 = ((30 : ℤ) * (r * (r - 1) / 2) + 30 * r) + 3 := by
      have hdvd : (2 : ℤ) ∣ r * (r - 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have h1 := Int.mul_ediv_cancel' hdvd
      linarith
    dsimp only [cB]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
      norm_zpow, hexp, zpow_add₀ hq0.ne', zpow_ofNat]
    exact le_of_eq (by ring)
  obtain ⟨hL_diff, hL_drop, hL_coeff⟩ :=
    gaussian_lambert_props hq0 hq1 (m := 6) (by omega) 2 5 5 hcB
  obtain ⟨hSM_diff, hSM_drop, hSM_coeff⟩ :=
    gaussian_lambert_props hq0 hq1 (m := 6) (by omega) 2 5 0 hcB
  -- Pole set `P = q^(2ℤ)`
  let P : Set ℂ := {w : ℂ | ∃ k : ℤ, w ^ 1 = (q ^ 2) ^ k}
  have hP_iff : ∀ w : ℂ, w ∈ P ↔ ∃ k : ℤ, w = (q ^ 2) ^ k := fun w ↦ by
    simp only [P, Set.mem_ofPred_eq, pow_one]
  obtain ⟨hP_disc, hP_closed⟩ := pow_mem_qpow_discrete hq0 hq1 (b := 1) (m := 2) le_rfl (by omega)
  -- Functional equations for `L`, `M`, `F_raw`
  have hL_shift : ∀ w : ℂ, w ≠ 0 → L (q ^ 6 * w) = -w ^ (-5 : ℤ) * L w := by
    intro w hw
    let eShift : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    simp only [L]
    rw [← tsum_mul_left]
    conv_rhs => rw [← eShift.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change cB r * (q ^ 6 * w) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (q ^ 6 * w)) =
      -w ^ (-5 : ℤ) * (cB (r + 1) * w ^ (5 * (r + 1) + 5) / (1 - q ^ (6 * (r + 1) + 2) * w))
    dsimp only [cB]
    have hpow_q : q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ 6) ^ (5 * r + 5) =
        q ^ (15 * (r + 1) ^ 2 + 15 * (r + 1) + 3) := by
      rw [← zpow_natCast q 6, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 1; ring
    have hden_eq : q ^ (6 * r + 2) * (q ^ 6 * w) = q ^ (6 * (r + 1) + 2) * w := by
      rw [← mul_assoc, ← zpow_natCast q 6, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 2; ring
    have hw_eq : w ^ (5 * r + 5) = w ^ (-5 : ℤ) * w ^ (5 * (r + 1) + 5) := by
      rw [← zpow_add₀ hw]; congr 1; ring
    have hs_eq : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r + 1)) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    rw [mul_zpow, hden_eq]
    calc 2 * (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * ((q ^ 6) ^ (5 * r + 5) * w ^ (5 * r + 5)) /
            (1 - q ^ (6 * (r + 1) + 2) * w)
        = 2 * (-1 : ℂ) ^ r * (q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ 6) ^ (5 * r + 5)) *
            w ^ (5 * r + 5) / (1 - q ^ (6 * (r + 1) + 2) * w) := by ring
      _ = 2 * -((-1 : ℂ) ^ (r + 1)) * q ^ (15 * (r + 1) ^ 2 + 15 * (r + 1) + 3) *
            (w ^ (-5 : ℤ) * w ^ (5 * (r + 1) + 5)) / (1 - q ^ (6 * (r + 1) + 2) * w) := by
          rw [hpow_q, hw_eq, hs_eq]
      _ = -w ^ (-5 : ℤ) * (2 * (-1 : ℂ) ^ (r + 1) * q ^ (15 * (r + 1) ^ 2 + 15 * (r + 1) + 3) *
            w ^ (5 * (r + 1) + 5) / (1 - q ^ (6 * (r + 1) + 2) * w)) := by ring
  have hM_shift : ∀ w : ℂ, w ≠ 0 → M (q ^ 6 * w) = -w ^ (-5 : ℤ) * M w := by
    intro w hw
    let eShift : ℤ ≃ ℤ := Equiv.addRight (-1 : ℤ)
    simp only [M, SM]
    rw [← tsum_mul_left]
    conv_rhs => rw [← eShift.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change cB r * ((q ^ 6 * w)⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * (q ^ 6 * w)⁻¹) =
      -w ^ (-5 : ℤ) * (cB (r + -1) * (w⁻¹) ^ (5 * (r + -1) + 0) / (1 - q ^ (6 * (r + -1) + 2) * w⁻¹))
    dsimp only [cB]
    have hpow_q : q ^ (15 * r ^ 2 + 15 * r + 3) * ((q ^ 6)⁻¹) ^ (5 * r + 0) =
        q ^ (15 * (r + -1) ^ 2 + 15 * (r + -1) + 3) := by
      rw [inv_zpow, ← zpow_neg, ← zpow_natCast q 6, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 1; ring
    have hden_eq : q ^ (6 * r + 2) * (q ^ 6 * w)⁻¹ = q ^ (6 * (r + -1) + 2) * w⁻¹ := by
      rw [mul_inv, ← mul_assoc, ← zpow_natCast q 6, ← zpow_neg, ← zpow_add₀ hqne, Nat.cast_ofNat]
      congr 2; ring
    have hw_eq : (w⁻¹) ^ (5 * r + 0) = w ^ (-5 : ℤ) * (w⁻¹) ^ (5 * (r + -1) + 0) := by
      rw [inv_zpow, ← zpow_neg, inv_zpow, ← zpow_neg, ← zpow_add₀ hw]; congr 1; ring
    have hs_eq : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r + -1)) := by
      rw [show r + -1 = r - 1 by ring, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [hden_eq, mul_inv, mul_zpow]
    calc 2 * (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (((q ^ 6)⁻¹) ^ (5 * r + 0) * (w⁻¹) ^ (5 * r + 0)) / (1 - q ^ (6 * (r + -1) + 2) * w⁻¹)
        = 2 * (-1 : ℂ) ^ r * (q ^ (15 * r ^ 2 + 15 * r + 3) * ((q ^ 6)⁻¹) ^ (5 * r + 0)) *
            (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * (r + -1) + 2) * w⁻¹) := by ring
      _ = 2 * -((-1 : ℂ) ^ (r + -1)) * q ^ (15 * (r + -1) ^ 2 + 15 * (r + -1) + 3) *
            (w ^ (-5 : ℤ) * (w⁻¹) ^ (5 * (r + -1) + 0)) / (1 - q ^ (6 * (r + -1) + 2) * w⁻¹) := by
          rw [hpow_q, hw_eq, hs_eq]
      _ = -w ^ (-5 : ℤ) * (2 * (-1 : ℂ) ^ (r + -1) * q ^ (15 * (r + -1) ^ 2 + 15 * (r + -1) + 3) *
            (w⁻¹) ^ (5 * (r + -1) + 0) / (1 - q ^ (6 * (r + -1) + 2) * w⁻¹)) := by ring
  have hL_inv : ∀ w : ℂ, w ≠ 0 → L w⁻¹ = w ^ (-5 : ℤ) * M w := fun w hw ↦ by
    simp only [L, M, SM, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hpow : (w⁻¹) ^ (5 * r + 5) = w ^ (-5 : ℤ) * (w⁻¹) ^ (5 * r + 0) := by
      rw [inv_zpow, ← zpow_neg, inv_zpow, ← zpow_neg, ← zpow_add₀ hw]; congr 1; ring
    rw [hpow]; ring
  have hM_inv : ∀ w : ℂ, w ≠ 0 → M w⁻¹ = w ^ (-5 : ℤ) * L w := fun w hw ↦ by
    simp only [M, SM, L, inv_inv, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hpow : w ^ (5 * r + 0) = w ^ (-5 : ℤ) * w ^ (5 * r + 5) := by
      rw [← zpow_add₀ hw]; congr 1; ring
    rw [hpow]; ring
  have hB_fe := B_functional_equations hq0 hq1
  have hF_shift_raw : ∀ w : ℂ, w ≠ 0 → F_raw (q ^ 6 * w) = -w ^ (-5 : ℤ) * F_raw w := fun w hw ↦ by
    simp only [F_raw, (hB_fe.1 w hw).1, hL_shift w hw, hM_shift w hw]; ring
  have hF_inv_raw : ∀ w : ℂ, w ≠ 0 → F_raw w⁻¹ = w ^ (-5 : ℤ) * F_raw w := fun w hw ↦ by
    simp only [F_raw, (hB_fe.1 w hw).2, hL_inv w hw, hM_inv w hw]; ring
  -- Holomorphy of `F_raw` on `ℂˣ \ P`
  have hF_diff_raw : DifferentiableOn ℂ F_raw ({(0 : ℂ)}ᶜ \ P) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.1
    have hwP : ∀ k : ℤ, w ≠ (q ^ 2) ^ k := fun k hk ↦ hw.2 ((hP_iff w).mpr ⟨k, hk⟩)
    have hB_d : DifferentiableAt ℂ (fun u ↦ B u q) w := by
      have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ 2 * Jprod 2 q) w :=
        (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ j (-u) q) w := by
        have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
          (isOpen_compl_singleton.mem_nhds hw0)
        simpa only [pow_one, neg_one_mul] using h
      have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ j u (q ^ 3)) w :=
        (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      have h4 : DifferentiableAt ℂ (fun u : ℂ ↦ j u (q ^ 2)) w :=
        (j_zeros hq20 hq21).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      have hj_ne : j w (q ^ 2) ≠ 0 := fun h0 ↦ by
        obtain ⟨k, hk⟩ := ((j_zeros hq20 hq21).2.1 hw0).mp h0
        exact hwP k hk
      unfold B
      exact ((h1.fun_mul h2).fun_mul h3).fun_div h4 hj_ne
    have hL_d : DifferentiableAt ℂ L w := (hL_diff w hw0 fun r h0 ↦ by
      have h1 : q ^ (6 * r + 2) * w = 1 := (sub_eq_zero.mp h0).symm
      exact hwP (-(3 * r + 1)) (by
        rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
          show (2 : ℤ) * -(3 * r + 1) = -(6 * r + 2) by ring, zpow_neg]
        exact eq_inv_of_mul_eq_one_right h1)).2
    have hM_d : DifferentiableAt ℂ M w := by
      have hSM_d : DifferentiableAt ℂ SM w⁻¹ := (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ by
        have h1 : q ^ (6 * r + 2) * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        exact hwP (3 * r + 1) (by
          rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
            show (2 : ℤ) * (3 * r + 1) = 6 * r + 2 by ring]
          exact (eq_of_mul_inv_eq_one h1).symm)).2
      exact hSM_d.comp w (differentiableAt_id.inv hw0)
    exact ((hB_d.sub hL_d).sub hM_d).differentiableWithinAt
  -- Residue cancellation at `w₀ ∈ {1, q^2, q^(-2)}`
  have hres_one : Tendsto (fun w : ℂ ↦ (w - 1) * F_raw w) (𝓝[≠] 1) (nhds 0) := by
    have hB_lim : Tendsto (fun w : ℂ ↦ (w - 1) * B w q) (𝓝[≠] 1) (nhds 0) := by
      have hres_j := (residue_inv_j hq0 hq1 0 (b := 1) (m := 2) le_rfl (by omega)).2
        (z₀ := 1) (k := 0) one_ne_zero (by simp)
      have hnum_c : ContinuousAt (fun w : ℂ ↦ w ^ 2 * Jprod 2 q * j (-w) q * j w (q ^ 3)) 1 := by
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) 1 :=
          (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (-w) q) 1 := by
          have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds one_ne_zero)
          simpa only [pow_one, neg_one_mul] using h
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) 1 :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds one_ne_zero)
        exact ((h1.fun_mul h2).fun_mul h3).continuousAt
      have hj13 : j 1 (q ^ 3) = 0 := ((j_zeros hq30 hq31).2.1 one_ne_zero).mpr ⟨0, by simp⟩
      have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j
      simp only [hj13, mul_zero, zero_mul] at hprod
      refine hprod.congr fun w ↦ by simp only [B, zpow_zero, one_mul, pow_one]; ring
    have hL_c : ContinuousAt L 1 := (hL_diff 1 one_ne_zero fun r h0 ↦ by
      rw [mul_one] at h0
      have h1 : q ^ (6 * r + 2) = q ^ (0 : ℤ) := by rw [zpow_zero]; exact (sub_eq_zero.mp h0).symm
      have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
    have hM_c : ContinuousAt M 1 := by
      have hSM_c : ContinuousAt SM (1 : ℂ)⁻¹ := by
        rw [inv_one]
        exact (hSM_diff 1 one_ne_zero fun r h0 ↦ by
          rw [mul_one] at h0
          have h1 : q ^ (6 * r + 2) = q ^ (0 : ℤ) := by rw [zpow_zero]; exact (sub_eq_zero.mp h0).symm
          have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
      exact hSM_c.comp (continuousAt_inv₀ one_ne_zero)
    have h0 : Tendsto (fun w : ℂ ↦ w - 1) (𝓝[≠] 1) (nhds 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - 1) (𝓝 1) (nhds ((1 : ℂ) - 1)) :=
        tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))
      rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hLM : Tendsto (fun w : ℂ ↦ (w - 1) * (L w + M w)) (𝓝[≠] 1) (nhds 0) := by
      have ht := h0.mul ((hL_c.tendsto.add hM_c.tendsto).mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at ht; exact ht
    have htot := hB_lim.sub hLM
    rw [sub_zero] at htot
    refine htot.congr fun w ↦ by simp only [F_raw]; ring
  have hres_q2 : Tendsto (fun w : ℂ ↦ (w - q ^ 2) * F_raw w) (𝓝[≠] (q ^ 2)) (nhds 0) := by
    have hB_lim := hB_fe.2.1
    have hL_c : ContinuousAt L (q ^ 2) := (hL_diff (q ^ 2) hq2ne fun r h0 ↦ by
      have h1 : q ^ (6 * r + 4) = q ^ (0 : ℤ) := by
        rw [show 6 * r + 4 = (6 * r + 2) + 2 by ring, zpow_add₀ hqne, zpow_ofNat, zpow_zero]
        exact (sub_eq_zero.mp h0).symm
      have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).2.continuousAt
    have hM_drop_c : ContinuousAt (fun w ↦ ∑' r : ℤ, if r = 0 then 0 else
        cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹)) (q ^ 2) := by
      have h1 := (hSM_drop 0 (q ^ 2)⁻¹ (inv_ne_zero hq2ne) fun r hr h0 ↦ by
        have h1 : q ^ (6 * r) = q ^ (0 : ℤ) := by
          rw [show (6 : ℤ) * r = (6 * r + 2) + -(2 : ℤ) by ring, zpow_add₀ hqne,
            zpow_neg, zpow_ofNat, zpow_zero]
          exact (sub_eq_zero.mp h0).symm
        have := zpow_injective_of_norm_lt_one hq0 hq1 h1; omega).continuousAt
      exact h1.comp (continuousAt_inv₀ hq2ne)
    have h0 : Tendsto (fun w : ℂ ↦ w - q ^ 2) (𝓝[≠] (q ^ 2)) (nhds 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - q ^ 2) (𝓝 (q ^ 2)) (nhds (q ^ 2 - q ^ 2)) :=
        tendsto_id.sub (tendsto_const_nhds (x := q ^ 2))
      rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hL_lim : Tendsto (fun w : ℂ ↦ (w - q ^ 2) * L w) (𝓝[≠] (q ^ 2)) (nhds 0) := by
      have ht := h0.mul (hL_c.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at ht; exact ht
    have hM_lim : Tendsto (fun w : ℂ ↦ (w - q ^ 2) * M w) (𝓝[≠] (q ^ 2)) (nhds (2 * q ^ 5)) := by
      have hM0 : Tendsto (fun w : ℂ ↦ (w - q ^ 2) * (cB 0 * (w⁻¹) ^ (5 * (0 : ℤ) + 0) /
          (1 - q ^ (6 * (0 : ℤ) + 2) * w⁻¹))) (𝓝[≠] (q ^ 2)) (nhds (2 * q ^ 5)) := by
        have hlin : Tendsto (fun w : ℂ ↦ 2 * q ^ 3 * w) (𝓝[≠] (q ^ 2)) (nhds (2 * q ^ 3 * q ^ 2)) :=
          ((tendsto_const_nhds (x := 2 * q ^ 3)).mul tendsto_id).mono_left nhdsWithin_le_nhds
        rw [show 2 * q ^ 3 * q ^ 2 = 2 * q ^ 5 by ring] at hlin
        refine hlin.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hq2ne),
          self_mem_nhdsWithin] with w hw0 hwq2
        have hw0' : w ≠ 0 := hw0
        have h1qw : 1 - q ^ 2 * w⁻¹ ≠ 0 := fun h0 ↦ hwq2 (by
          have h1 : q ^ 2 * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact (eq_of_mul_inv_eq_one h1).symm)
        have hwq2' : w - q ^ 2 ≠ 0 := sub_ne_zero.mpr hwq2
        simp only [cB, mul_zero, zero_add, zero_pow two_ne_zero, zpow_ofNat]
        field_simp [hw0', h1qw, hwq2']
      have hMrest : Tendsto (fun w : ℂ ↦ (w - q ^ 2) * ∑' r : ℤ, if r = 0 then 0 else
          cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹)) (𝓝[≠] (q ^ 2)) (nhds 0) := by
        have ht := h0.mul (hM_drop_c.tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at ht; exact ht
      have hsum := hM0.add hMrest
      rw [show (2 * q ^ 5 : ℂ) + 0 = 2 * q ^ 5 by ring] at hsum
      obtain ⟨ε, hε, hb⟩ := hP_disc (q ^ 2) hq2ne
      refine hsum.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (q ^ 2) hε),
        self_mem_nhdsWithin] with w hwb hwq2
      have hw0 : w ≠ 0 := (hb w hwb).1
      have hwP : ∀ k : ℤ, w ≠ (q ^ 2) ^ k := fun k hk ↦
        hwq2 ((hb w hwb).2 ((hP_iff w).mpr ⟨k, hk⟩))
      have hsM : Summable (fun r : ℤ ↦ cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹)) :=
        (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ by
          have h1 : q ^ (6 * r + 2) * w⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact hwP (3 * r + 1) (by
            rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
              show (2 : ℤ) * (3 * r + 1) = 6 * r + 2 by ring]
            exact (eq_of_mul_inv_eq_one h1).symm)).1
      have hsplit : M w = cB 0 * (w⁻¹) ^ (5 * (0 : ℤ) + 0) / (1 - q ^ (6 * (0 : ℤ) + 2) * w⁻¹) +
          ∑' r : ℤ, if r = 0 then 0 else
            cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹) := by
        simp only [M, SM]
        have hs0 : Summable (fun r : ℤ ↦ if r = 0 then
            cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹) else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun r hr ↦ by
            simp only [Finset.mem_singleton] at hr; simp only [hr, ↓reduceIte]
        have hs_rest : Summable (fun r : ℤ ↦ if r = 0 then 0 else
            cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹)) := by
          have hsub := hsM.sub hs0
          refine hsub.congr fun r ↦ by split_ifs <;> ring
        have hadd := hs0.tsum_add hs_rest
        have h0_val : (∑' r : ℤ, if r = 0 then
            cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹) else 0) =
            cB 0 * (w⁻¹) ^ (5 * (0 : ℤ) + 0) / (1 - q ^ (6 * (0 : ℤ) + 2) * w⁻¹) :=
          tsum_ite_eq (0 : ℤ) (fun r ↦ cB r * (w⁻¹) ^ (5 * r + 0) / (1 - q ^ (6 * r + 2) * w⁻¹))
        rw [h0_val] at hadd
        rw [← hadd]
        refine tsum_congr fun r ↦ by split_ifs <;> ring
      rw [hsplit]; ring
    have htot := (hB_lim.sub hL_lim).sub hM_lim
    rw [sub_zero, sub_self] at htot
    refine htot.congr fun w ↦ by simp only [F_raw]; ring
  have hres_q2i : Tendsto (fun w : ℂ ↦ (w - (q ^ 2)⁻¹) * F_raw w) (𝓝[≠] (q ^ 2)⁻¹) (nhds 0) := by
    have hmap : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] (q ^ 2)⁻¹) (𝓝[≠] (q ^ 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝 (q ^ 2)⁻¹) (nhds ((q ^ 2)⁻¹)⁻¹) :=
          (continuousAt_inv₀ (inv_ne_zero hq2ne)).tendsto
        rw [inv_inv] at hc; exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw heq
        exact hw (by simp only [Set.mem_singleton_iff] at heq ⊢; rw [← inv_inv w, heq])
    have h1 : Tendsto (fun w : ℂ ↦ (w⁻¹ - q ^ 2) * F_raw w⁻¹) (𝓝[≠] (q ^ 2)⁻¹) (nhds 0) :=
      hres_q2.comp hmap
    have h2 : Tendsto (fun w : ℂ ↦ -(q ^ 2)⁻¹ * w ^ (6 : ℤ)) (𝓝[≠] (q ^ 2)⁻¹)
        (nhds (-(q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ (6 : ℤ))) :=
      ((continuousAt_const.mul (ContinuousAt.zpow₀ continuousAt_id 6
        (Or.inl (inv_ne_zero hq2ne)))).tendsto).mono_left nhdsWithin_le_nhds
    have hprod := h2.mul h1
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (inv_ne_zero hq2ne))]
      with w hw0
    have hw0' : w ≠ 0 := hw0
    rw [hF_inv_raw w hw0']
    have halg : -(q ^ 2)⁻¹ * w ^ (6 : ℤ) * ((w⁻¹ - q ^ 2) * (w ^ (-5 : ℤ) * F_raw w)) =
        (w - (q ^ 2)⁻¹) * F_raw w := by
      have hw65 : w ^ (6 : ℤ) * w ^ (-5 : ℤ) = w := by
        rw [← zpow_add₀ hw0', show (6 : ℤ) + -5 = 1 by norm_num, zpow_one]
      calc -(q ^ 2)⁻¹ * w ^ (6 : ℤ) * ((w⁻¹ - q ^ 2) * (w ^ (-5 : ℤ) * F_raw w))
          = -(q ^ 2)⁻¹ * (w ^ (6 : ℤ) * w ^ (-5 : ℤ)) * (w⁻¹ - q ^ 2) * F_raw w := by ring
        _ = -(q ^ 2)⁻¹ * w * (w⁻¹ - q ^ 2) * F_raw w := by rw [hw65]
        _ = (w - (q ^ 2)⁻¹) * F_raw w := by field_simp [hq2ne, hw0']; ring
    exact halg
  -- Propagate residue zero to all `w₀ ∈ P = q^(2ℤ)` via `q^6`-shifts
  have hres_all : ∀ w₀ ∈ P, w₀ ≠ 0 → Tendsto (fun w : ℂ ↦ (w - w₀) * F_raw w) (𝓝[≠] w₀) (nhds 0) := by
    intro w₀ hw₀ _
    obtain ⟨k, rfl⟩ := (hP_iff w₀).mp hw₀
    have hshift := fun {z₀ : ℂ} (hz₀ : z₀ ≠ 0) h0 m ↦
      tendsto_mul_zero_of_fe_shift (P := P) (F_raw := F_raw) (p := q ^ 6) (C := -1) (n := 5)
        hq6ne (neg_ne_zero.mpr one_ne_zero) hP_disc
        (fun w hw _ _ ↦ by simpa only [neg_one_mul] using hF_shift_raw w hw) hz₀ h0 m
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hk : (q ^ 2) ^ k = (q ^ 6) ^ (k / 3) * 1 := by
        rw [mul_one, ← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul,
          Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift one_ne_zero hres_one (k / 3)
    · have hk : (q ^ 2) ^ k = (q ^ 6) ^ (k / 3) * q ^ 2 := by
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hqne,
          Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift hq2ne hres_q2 (k / 3)
    · have hk : (q ^ 2) ^ k = (q ^ 6) ^ (k / 3 + 1) * (q ^ 2)⁻¹ := by
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_neg,
          ← zpow_add₀ hqne, Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      rw [hk]; exact hshift (inv_ne_zero hq2ne) hres_q2i (k / 3 + 1)
  -- Holomorphic extension `F` on `ℂˣ` with both functional equations
  obtain ⟨F, hF_diff, hF_eq⟩ := removable_extension_of_poles
    (fun z₀ _ hz₀ ↦ hP_disc z₀ hz₀) hP_closed hF_diff_raw hres_all
  have hF_shift : ∀ w : ℂ, w ≠ 0 → F (q ^ 6 * w) = (-1 : ℂ) * w ^ (-(5 : ℕ) : ℤ) * F w := by
    have h := fe_shift_of_dense (P := P) (F := F) (F_raw := F_raw) (p := q ^ 6) (C := -1) (n := 5)
      hq6ne hP_disc hF_diff hF_eq (fun w hw _ _ ↦ by
        simpa only [neg_one_mul] using hF_shift_raw w hw)
    simpa only [Nat.cast_ofNat] using h
  have hF_inv : ∀ w : ℂ, w ≠ 0 → F w⁻¹ = -(-1 : ℂ) * w ^ (-(5 : ℕ) : ℤ) * F w := by
    have h := fe_inv_of_dense (P := P) (F := F) (F_raw := F_raw) (C := 1) (n := 5)
      hP_disc hF_diff hF_eq (fun w hw _ _ ↦ by simpa only [one_mul] using hF_inv_raw w hw)
    simpa only [neg_neg, Nat.cast_ofNat] using h
  -- Apply `coef_functional_equation` part (b) with `q ↦ q^6`, `n = 5`, `C = -1`
  have hcoef := ((coef_functional_equation hq60 hq61 (neg_ne_zero.mpr one_ne_zero)
    (n := 5) (by omega) hF_diff hF_shift).2.2 (by decide) (Or.inr rfl) hF_inv).2.2 z hz0
  have hIcc12 : Finset.Icc (1 : ℕ) ((5 - 1) / 2) = {1, 2} := by decide
  rw [hIcc12, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at hcoef
  simp only [inv_neg, inv_one, neg_neg, one_mul, neg_mul, sub_neg_eq_add, Nat.cast_one,
    Nat.cast_ofNat, zpow_ofNat, pow_one, show (5 - 1 : ℕ) = 4 by rfl,
    show (5 - 2 : ℕ) = 3 by rfl, show (q ^ 6) ^ 5 = q ^ 30 by ring,
    show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 6) ^ 3 = q ^ 18 by ring,
    show (q ^ 6) ^ 4 = q ^ 24 by ring] at hcoef
  -- Compute `laurentCoeff F 1 1 = q * f₀(q)` and `laurentCoeff F 2 1 = f₁(q)` on `‖w‖ = ρ`
  set ρ : ℝ := (‖q‖ ^ 2 + 1) / 2
  have hρq : ‖q‖ ^ 2 < ρ := by dsimp only [ρ]; nlinarith [pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; nlinarith [pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]
  have hρ0 : 0 < ρ := lt_trans (pow_pos hq0 2) hρq
  have hB_cont : ContinuousOn (fun w ↦ B w q) (Metric.sphere (0 : ℂ) ρ) :=
    ((B_laurent_coefficients hq0 hq1).1.continuousOn).mono fun w hw ↦ by
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      exact ⟨hw.symm ▸ hρq, hw.symm ▸ hρ1⟩
  have hL_cont : ContinuousOn L (Metric.sphere (0 : ℂ) ρ) := by
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
    refine (hL_diff w hw0 fun r h0 ↦ ?_).2.continuousAt.continuousWithinAt
    have h1 : ‖q‖ ^ (6 * r + 2) * ρ = 1 := by
      have := congrArg norm (sub_eq_zero.mp h0).symm
      simpa only [norm_mul, norm_zpow, hw, norm_one, Nat.cast_ofNat] using this
    rcases le_or_gt 0 r with hr | hr
    · have hle : ‖q‖ ^ (6 * r + 2) ≤ ‖q‖ ^ 2 := by
        simpa only [zpow_ofNat] using
          (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : (2 : ℤ) ≤ 6 * r + 2)
      nlinarith
    · have hge : ‖q‖ ^ (-4 : ℤ) ≤ ‖q‖ ^ (6 * r + 2) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : 6 * r + 2 ≤ -4)
      have hq4 : 1 < ‖q‖ ^ (-4 : ℤ) * ρ := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_inv_mul, one_lt_div (pow_pos hq0 4)]
        have hq42 : ‖q‖ ^ 4 < ‖q‖ ^ 2 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]
        linarith
      nlinarith
  have hM_cont : ContinuousOn M (Metric.sphere (0 : ℂ) ρ) := by
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
    have hSM_c : ContinuousAt SM w⁻¹ := (hSM_diff w⁻¹ (inv_ne_zero hw0) fun r h0 ↦ ?_).2.continuousAt
    · exact (hSM_c.comp (continuousAt_inv₀ hw0)).continuousWithinAt
    · have h1 : ‖q‖ ^ (6 * r + 2) / ρ = 1 := by
        have := congrArg norm (sub_eq_zero.mp h0).symm
        simpa only [norm_mul, norm_zpow, norm_inv, hw, norm_one, div_eq_mul_inv,
          Nat.cast_ofNat] using this
      rcases le_or_gt 0 r with hr | hr
      · have hle : ‖q‖ ^ (6 * r + 2) ≤ ‖q‖ ^ 2 := by
          simpa only [zpow_ofNat] using
            (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : (2 : ℤ) ≤ 6 * r + 2)
        have : ‖q‖ ^ (6 * r + 2) / ρ < 1 := (div_lt_one hρ0).mpr (lt_of_le_of_lt hle hρq)
        linarith
      · have hge : ‖q‖ ^ (-4 : ℤ) ≤ ‖q‖ ^ (6 * r + 2) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : 6 * r + 2 ≤ -4)
        have hq4 : 1 < ‖q‖ ^ (-4 : ℤ) / ρ := by
          rw [zpow_neg, zpow_ofNat, one_lt_div hρ0, inv_eq_one_div, lt_div_iff₀ (pow_pos hq0 4)]
          have : ‖q‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
          nlinarith
        have : 1 < ‖q‖ ^ (6 * r + 2) / ρ :=
          lt_of_lt_of_le hq4 (div_le_div_of_nonneg_right hge hρ0.le)
        linarith
  have hF_coeff_k : ∀ k : ℤ, (k = 1 ∨ k = 2) →
      laurentCoeff F k 1 = laurentCoeff (fun w ↦ B w q) k ρ := by
    intro k hk
    rw [laurentCoeff_indep_punctured hF_diff k one_pos hρ0]
    have hF_sphere : laurentCoeff F k ρ = laurentCoeff F_raw k ρ := by
      refine laurentCoeff_congr_sphere k hρ0 fun w hw ↦ ?_
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hρ0)
      have hwP : w ∉ P := by
        intro hmem
        obtain ⟨m, rfl⟩ := (hP_iff w).mp hmem
        have hkn : ‖q ^ 2‖ < ‖q ^ 2‖ ^ m ∧ ‖q ^ 2‖ ^ m < 1 := by
          rw [← norm_zpow, hw, norm_pow]; exact ⟨hρq, hρ1⟩
        rcases le_or_gt m 0 with hm | hm
        · have : (1 : ℝ) ≤ ‖q ^ 2‖ ^ m := by
            simpa only [zpow_zero] using (zpow_le_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr hm
          linarith
        · have : ‖q ^ 2‖ ^ m ≤ ‖q ^ 2‖ := by
            simpa only [zpow_one] using
              (zpow_le_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr (by omega : (1 : ℤ) ≤ m)
          linarith
      exact hF_eq w hw0 hwP
    have hcLk : laurentCoeff L k ρ = 0 := by
      refine hL_coeff hρ0 ?_ ?_ k fun r s hsg ↦ ?_
      · rw [zpow_ofNat]; nlinarith
      · rw [show ((6 : ℕ) : ℤ) - 2 = 4 by norm_num, zpow_ofNat, div_lt_one hρ0]
        have : ‖q‖ ^ 4 < ‖q‖ ^ 2 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]
        linarith
      · rw [sg_eq_iff] at hsg
        rcases hsg with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hk with rfl | rfl <;> omega
    have hcMk : laurentCoeff M k ρ = 0 := by
      rw [laurentCoeff_comp_inv_radius SM k hρ0]
      refine hSM_coeff (inv_pos.mpr hρ0) ?_ ?_ (-k) fun r s hsg ↦ ?_
      · rw [zpow_ofNat, ← div_eq_mul_inv, div_lt_one hρ0]; exact hρq
      · rw [show ((6 : ℕ) : ℤ) - 2 = 4 by norm_num, zpow_ofNat, div_inv_eq_mul]
        have : ‖q‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
        nlinarith
      · rw [sg_eq_iff] at hsg
        rcases hsg with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hk with rfl | rfl <;> omega
    rw [hF_sphere]
    have hBL_cont : ContinuousOn (fun w ↦ B w q - L w) (Metric.sphere (0 : ℂ) ρ) :=
      hB_cont.sub hL_cont
    change laurentCoeff (fun w ↦ (B w q - L w) - M w) k ρ = laurentCoeff (fun w ↦ B w q) k ρ
    rw [laurentCoeff_sub hρ0 hBL_cont hM_cont k, laurentCoeff_sub hρ0 hB_cont hL_cont k,
      hcLk, hcMk, sub_zero, sub_zero]
  have hB_coeffs := (B_laurent_coefficients hq0 hq1).2 hρq hρ1
  have hF1 : laurentCoeff F 1 1 = q * f0 q := by
    rw [hF_coeff_k 1 (Or.inl rfl), hB_coeffs.1]
  have hF2 : laurentCoeff F 2 1 = f1 q := by
    rw [hF_coeff_k 2 (Or.inr rfl), hB_coeffs.2]
  have hzP : z ∉ P := fun h ↦ by obtain ⟨k, hk⟩ := (hP_iff z).mp h; exact hznot k hk
  rw [hF_eq z hz0 hzP, hF1, hF2] at hcoef
  simp only [F_raw, hL_eq_BL, hM_eq_BM] at hcoef
  linear_combination hcoef

end MockTheta.MockThetaConjectures.Hickerson
