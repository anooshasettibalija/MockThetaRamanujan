import MockTheta.MockThetaConjectures.NineTheta

/-!
# Nine-theta terms away from their poles

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.6 The nine-theta decomposition of `B` (rows 10.6.1 and 10.6.3).

Counterparts of rows 10.6.1 and 10.6.3. The original theorems `nine_theta_terms` and
`nine_theta_functional_equations` also hold at poles, through Lean's `x / 0 = 0`. Here the
hypotheses exclude the poles, and the conclusions state that every denominator which occurs is
non-zero. The original statements are unchanged.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_terms_guarded` — row 10.6.1 with non-zero denominators.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_functional_equations_guarded` — row 10.6.3 with non-zero denominators.

## Numbered statements
None; this file contains counterparts of rows declared in
`MockTheta.MockThetaConjectures.NineTheta`.
-/

open Complex
open MockTheta.BaileyChain

namespace MockTheta.MockThetaConjectures.Hickerson

private lemma gd_pow {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    0 < ‖q ^ n‖ ∧ ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact ⟨pow_pos hq0 n, pow_lt_one₀ (norm_nonneg q) hq1 hn⟩

private lemma gd_j {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0)
    (h : ∀ k : ℤ, x ≠ q ^ k) : j x q ≠ 0 := fun h0 ↦ by
  obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hx).1 h0
  exact h k hk

private lemma gd_J {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {r : ℕ} (h1 : 1 ≤ r) (h4 : r ≤ 4) :
    J (2 * (r : ℤ)) 10 q ≠ 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨a, b⟩ := gd_pow hq0 hq1 10 (by norm_num)
  refine gd_j a b (zpow_ne_zero _ hqne) fun k hk ↦ ?_
  have hk' : q ^ (2 * (r : ℤ)) = q ^ (10 * k) := by
    rw [hk, zpow_mul]; norm_cast
  have hn : ‖q‖ ^ (2 * (r : ℤ)) = ‖q‖ ^ (10 * k) := by
    rw [← norm_zpow, hk', norm_zpow]
  have := zpow_right_injective₀ hq0 hq1.ne hn
  omega

private lemma gd_j2 {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (h : ∀ k : ℤ, w ^ 5 ≠ (q ^ 10) ^ k) : j w (q ^ 2) ≠ 0 := by
  obtain ⟨a, b⟩ := gd_pow hq0 hq1 2 (by norm_num)
  refine gd_j a b hw fun k hk ↦ h k ?_
  rw [hk, ← zpow_natCast ((q ^ 2) ^ k), ← zpow_mul, ← zpow_natCast q 2, ← zpow_natCast q 10,
    ← zpow_mul, ← zpow_mul]
  congr 1; push_cast; ring

/-- **Row 10.6.1, guarded.** For `0 < ‖q‖ < 1`, `z ≠ 0` and `z⁵ ∉ (q¹⁰)^ℤ`: the formulas of
`nine_theta_terms` (with `1 ≤ r ≤ 4`), and all their denominators are non-zero. -/
theorem nine_theta_terms_guarded {z q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) :
    (Jprod 1 q ≠ 0 ∧ j (z ^ 5) (q ^ 10) ≠ 0 ∧ j z (q ^ 2) ≠ 0 ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 → J (2 * (r : ℤ)) 10 q ≠ 0) ∧
    (G_nine z q = c1 q * (T_nine 1 z q + T_nine 4 z q) + c2 q * (T_nine 2 z q + T_nine 3 z q)) ∧
    (H_nine 0 z q = 2 * q ^ 3 * Jprod 10 q ^ 2 * j (z ^ 10) (q ^ 30) / j (z ^ 5) (q ^ 10)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      H_nine r z q =
        -2 * q ^ 3 * z ^ r *
          (Jprod 10 q ^ 2 * j (q ^ (2 * r) * z ^ 5) (q ^ 10) * j (z ^ 5) (q ^ 30) /
            (J (2 * (r : ℤ)) 10 q * j (z ^ 5) (q ^ 10)))) ∧
    (V_nine z q = B z q - G_nine z q - ∑ r ∈ Finset.range 5, H_nine r z q) := by
  obtain ⟨a, b⟩ := gd_pow hq0 hq1 10 (by norm_num)
  obtain ⟨h1, h2, h3, h4⟩ := nine_theta_terms z q
  exact ⟨⟨(j_zeros hq0 hq1).2.2.2 1 le_rfl, gd_j a b (pow_ne_zero 5 hz0) hz,
    gd_j2 hq0 hq1 hz0 hz, fun r hr1 hr4 ↦ gd_J hq0 hq1 hr1 hr4⟩, h1, h2,
    fun r hr _ ↦ h3 r hr, h4⟩

/-- **Row 10.6.3, guarded.** For `0 < ‖q‖ < 1`, `z ≠ 0` and `z⁵ ∉ (q¹⁰)^ℤ`: the functional
equations of `nine_theta_functional_equations`. Moreover none of the points `w = z, q⁶z, z⁻¹, q⁶/z`
at which `H_r` and `V` are evaluated is a pole: `j(w⁵, q¹⁰) ≠ 0` (denominator of `H_r`),
`j(w, q²) ≠ 0` (denominator of `B` in `V`), and `J_{2r,10} ≠ 0` for `1 ≤ r ≤ 4`. The condition
`z⁵ ∉ (q¹⁰)^ℤ` covers the poles `z ∈ q^{2ℤ}` of `B`. -/
theorem nine_theta_functional_equations_guarded {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) (hz : ∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) :
    (∀ w ∈ ({z, q ^ 6 * z, z⁻¹, q ^ 6 / z} : Set ℂ),
      j (w ^ 5) (q ^ 10) ≠ 0 ∧ j w (q ^ 2) ≠ 0) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → J (2 * (r : ℤ)) 10 q ≠ 0) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      T_nine r (q ^ 6 * z) q = -z ^ (-5 : ℤ) * T_nine r z q ∧
      T_nine r z⁻¹ q = z ^ (-5 : ℤ) * T_nine (5 - r) z q) ∧
    (∀ r : ℕ, r ≤ 4 →
      H_nine r (q ^ 6 * z) q = -z ^ (-5 : ℤ) * H_nine r z q) ∧
    (H_nine 0 z⁻¹ q = z ^ (-5 : ℤ) * H_nine 0 z q ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
        H_nine r z⁻¹ q = z ^ (-5 : ℤ) * H_nine (5 - r) z q) ∧
    (V_nine (q ^ 6 * z) q = -z ^ (-5 : ℤ) * V_nine z q ∧
      V_nine z⁻¹ q = z ^ (-5 : ℤ) * V_nine z q ∧
      V_nine (q ^ 6 / z) q = -V_nine z q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨a, b⟩ := gd_pow hq0 hq1 10 (by norm_num)
  have hQ : q ^ 10 ≠ 0 := pow_ne_zero 10 hqne
  have h6 : (q ^ 6) ^ 5 = (q ^ 10) ^ (3 : ℤ) := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, ← pow_mul]
  have key : ∀ w : ℂ, w ≠ 0 → (∀ k : ℤ, w ^ 5 ≠ (q ^ 10) ^ k) →
      j (w ^ 5) (q ^ 10) ≠ 0 ∧ j w (q ^ 2) ≠ 0 := fun w hw h ↦
    ⟨gd_j a b (pow_ne_zero 5 hw) h, gd_j2 hq0 hq1 hw h⟩
  have hinv : ∀ k : ℤ, (z⁻¹) ^ 5 ≠ (q ^ 10) ^ k := fun k hk ↦ hz (-k) (by
    rw [zpow_neg, ← hk, inv_pow, inv_inv])
  have hshift : ∀ w : ℂ, (∀ k : ℤ, w ^ 5 ≠ (q ^ 10) ^ k) →
      ∀ k : ℤ, (q ^ 6 * w) ^ 5 ≠ (q ^ 10) ^ k := fun w hw k hk ↦ hw (k - 3) (by
    rw [mul_pow, h6] at hk
    rw [zpow_sub₀ hQ, ← hk, mul_div_cancel_left₀ _ (zpow_ne_zero _ hQ)])
  refine ⟨?_, fun r h1 h4 ↦ gd_J hq0 hq1 h1 h4, nine_theta_functional_equations hq0 hq1 hz0⟩
  rintro w (rfl | rfl | rfl | rfl)
  · exact key _ hz0 hz
  · exact key _ (mul_ne_zero (pow_ne_zero 6 hqne) hz0) (hshift z hz)
  · exact key _ (inv_ne_zero hz0) hinv
  · rw [div_eq_mul_inv]
    exact key _ (mul_ne_zero (pow_ne_zero 6 hqne) (inv_ne_zero hz0)) (hshift z⁻¹ hinv)

end MockTheta.MockThetaConjectures.Hickerson
