import MockTheta.MockThetaConjectures.ThetaIds

/-!
# Riemann's theta relation and the level 12 identities

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.3 A functional equation lemma and four theta identities (end).

Proves Hickerson's Theorem 1.6 (same-parity double sum, `p9:thm:parity`), Corollary 3.6
(`x = -w, y = w`, `p9:cor:parity-z`), Riemann's theta relation (`p9:thm:riemann`), and the four
level 12 theta identities `(Θ1)`–`(Θ4)` (`p9:cor:level12`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.double_sum_parity`, `double_sum_parity_z` — same-parity double sums.
* `MockTheta.MockThetaConjectures.Hickerson.riemann_relation` — Riemann's theta relation.
* `MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12` — `(Θ1)`–`(Θ4)`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.3.11`, `10.3.12`,
`10.3.13`, `10.3.14`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Theorem 10.3.11 — Same-parity double sum (Hickerson Thm. 1.6) -/

private lemma sg_two_mul (a : ℤ) : sg (2 * a) = sg a := by
  by_cases ha : 0 ≤ a
  · rw [sg_of_nonneg (by omega), sg_of_nonneg ha]
  · rw [sg_of_neg (by omega), sg_of_neg (not_le.mp ha)]

private lemma sg_two_mul_add_one (a : ℤ) : sg (2 * a + 1) = sg a := by
  by_cases ha : 0 ≤ a
  · rw [sg_of_nonneg (by omega), sg_of_nonneg ha]
  · rw [sg_of_neg (by omega), sg_of_neg (not_le.mp ha)]

lemma j_ne_zero_of_norm_between {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hwq : ‖q‖ < ‖w‖) (hw1 : ‖w‖ < 1) : j w q ≠ 0 := fun h0 ↦ by
  have hwne : w ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hwq)
  obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hwne).mp h0
  rw [hk, norm_zpow] at hwq hw1
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (1 : ℝ) ≤ ‖q‖ ^ k := by
      simpa only [zpow_zero] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hk0
    linarith
  · have : ‖q‖ ^ k ≤ ‖q‖ := by
      simpa only [zpow_one] using
        (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (show (1 : ℤ) ≤ k by omega)
    linarith

private lemma double_sum_parity_br {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxne : x ≠ 0) (hyne : y ≠ 0) :
    j (q * x * y) (q ^ 2) * j (-q * x / y) (q ^ 2) =
      j (q ^ 2 * x ^ 2) (q ^ 4) * j (q ^ 2 * y ^ 2) (q ^ 4) -
        (q / (x * y)) * j (x ^ 2) (q ^ 4) * j (y ^ 2) (q ^ 4) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; positivity
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq40 : 0 < ‖q ^ 4‖ := by rw [norm_pow]; positivity
  have hq41 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hX : q * x * y ≠ 0 := mul_ne_zero (mul_ne_zero hqne hxne) hyne
  have hY : -q * x / y ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hqne) hxne) hyne
  have hps := product_to_sum hq20 hq21 hX hY
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hps
  have he1 : -(q * x * y) * (-q * x / y) = q ^ 2 * x ^ 2 := by field_simp [hyne]
  have he2 : -(q ^ 2) * (q * x * y)⁻¹ * (-q * x / y) = q ^ 2 / y ^ 2 := by
    field_simp [hqne, hxne, hyne]
  have he3 : -(q ^ 2) * (q * x * y) * (-q * x / y) = q ^ 4 * x ^ 2 := by
    field_simp [hyne]
  have he4 : -(q * x * y)⁻¹ * (-q * x / y) = (y ^ 2)⁻¹ := by
    field_simp [hqne, hxne, hyne]
  rw [he1, he2, he3, he4] at hps
  have hs1 : j (q ^ 2 / y ^ 2) (q ^ 4) = j (q ^ 2 * y ^ 2) (q ^ 4) := by
    have := j_symm hq40 (mul_ne_zero (pow_ne_zero 2 hqne) (pow_ne_zero 2 hyne))
    rw [show q ^ 4 / (q ^ 2 * y ^ 2) = q ^ 2 / y ^ 2 by field_simp [hqne, hyne]] at this
    exact this
  have hs2 : j (q ^ 4 * x ^ 2) (q ^ 4) = -(x ^ 2)⁻¹ * j (x ^ 2) (q ^ 4) :=
    j_mul_q hq40 hq41 (pow_ne_zero 2 hxne)
  have hs3 : j (y ^ 2)⁻¹ (q ^ 4) = -(y ^ 2)⁻¹ * j (y ^ 2) (q ^ 4) := by
    have h1 := j_symm hq40 (inv_ne_zero (pow_ne_zero 2 hyne))
    rw [div_inv_eq_mul] at h1
    rw [← h1, j_mul_q hq40 hq41 (pow_ne_zero 2 hyne)]
  rw [hps, hs1, hs2, hs3]
  have halg : ∀ (A B C D : ℂ),
      A * B - q * x * y * (-(x ^ 2)⁻¹ * C) * (-(y ^ 2)⁻¹ * D) =
        A * B - q / (x * y) * C * D := fun A B C D ↦ by
    field_simp [hxne, hyne]
  exact halg _ _ _ _

private lemma double_sum_parity_alg {q x y J2 J4 jxy jx4 jy4 jqx4 jqy4 jx2 jy2 br1 br2 : ℂ}
    (hxne : x ≠ 0) (hyne : y ≠ 0)
    (hJ2 : J2 ≠ 0) (hJ4 : J4 ≠ 0) (h1 : jx4 ≠ 0) (h2 : jy4 ≠ 0) (h3 : jqx4 ≠ 0) (h4 : jqy4 ≠ 0)
    (hX : J4 ^ 2 * jx2 = J2 * jx4 * jqx4) (hY : J4 ^ 2 * jy2 = J2 * jy4 * jqy4)
    (hB : br1 * br2 = jqx4 * jqy4 - q / (x * y) * jx4 * jy4) :
    J4 ^ 3 * jxy / (jx4 * jy4) +
        q * x * y * (J4 ^ 3 * (-(x ^ 2 * y ^ 2)⁻¹ * jxy) / (jqx4 * jqy4)) =
      J2 ^ 2 / J4 * br1 * br2 * jxy / (jx2 * jy2) := by
  have hX' : jx2 = J2 * jx4 * jqx4 / J4 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hJ4)]; linear_combination hX
  have hY' : jy2 = J2 * jy4 * jqy4 / J4 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hJ4)]; linear_combination hY
  rw [mul_assoc (J2 ^ 2 / J4) br1 br2, hB, hX', hY']
  field_simp [hxne, hyne, hJ2, hJ4, h1, h2, h3, h4]
  ring

private lemma double_sum_parity_even {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxq : ‖q‖ < ‖x‖) (hx1 : ‖x‖ < 1) (hyq : ‖q‖ < ‖y‖) (hy1 : ‖y‖ < 1) :
    (∑' p : ℤ × ℤ, if p.1 % 2 = 0 then
        (if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) else 0) =
      Jprod 4 q ^ 3 * j (x ^ 2 * y ^ 2) (q ^ 4) / (j (x ^ 2) (q ^ 4) * j (y ^ 2) (q ^ 4)) := by
  have hq40 : 0 < ‖q ^ 4‖ := by rw [norm_pow]; positivity
  have hq41 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hx2q2 : ‖q ^ 2‖ < ‖x ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hxq (norm_nonneg q) two_ne_zero
  have hy2q2 : ‖q ^ 2‖ < ‖y ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hyq (norm_nonneg q) two_ne_zero
  have hx2q4 : ‖q ^ 4‖ < ‖x ^ 2‖ := lt_trans (by
    rw [norm_pow, norm_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]) hx2q2
  have hx21 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx1 two_ne_zero
  have hy2q4 : ‖q ^ 4‖ < ‖y ^ 2‖ := lt_trans (by
    rw [norm_pow, norm_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]) hy2q2
  have hy21 : ‖y ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy1 two_ne_zero
  let φ₀ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1, 2 * p.2)
  have hφ₀ : Function.Injective φ₀ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    simp only [φ₀, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hzero : ∀ p : ℤ × ℤ, p ∉ Set.range φ₀ →
      (if p.1 % 2 = 0 then (if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) else 0) = 0 := fun ⟨r, s⟩ hr ↦ by
    split_ifs with h1 h2
    · exfalso; refine hr ⟨(r / 2, s / 2), ?_⟩
      simp only [φ₀, Prod.mk.injEq]; omega
    · rfl
    · rfl
  rw [← hφ₀.tsum_eq (fun p hp ↦ by_contra fun hnot ↦ hp (hzero p hnot))]
  have hrew : (fun p : ℤ × ℤ ↦
      if (φ₀ p).1 % 2 = 0 then (if sg (φ₀ p).1 = sg (φ₀ p).2 ∧ (φ₀ p).1 % 2 = (φ₀ p).2 % 2 then
        sg (φ₀ p).1 * q ^ ((φ₀ p).1 * (φ₀ p).2) * x ^ (φ₀ p).1 * y ^ (φ₀ p).2 else 0) else 0) =
      fun p : ℤ × ℤ ↦ if sg p.1 = sg p.2 then
        sg p.1 * (q ^ 4) ^ (p.1 * p.2) * (x ^ 2) ^ p.1 * (y ^ 2) ^ p.2 else 0 := by
    funext ⟨a, b⟩
    dsimp only [φ₀]
    have hm1 : (2 * a) % 2 = 0 := by omega
    have hm2 : (2 * b) % 2 = 0 := by omega
    simp only [hm1, hm2, sg_two_mul, ↓reduceIte]
    by_cases hab : sg a = sg b
    · simp only [hab, and_self, ↓reduceIte]
      rw [← zpow_natCast q 4, ← zpow_mul, ← zpow_natCast x 2, ← zpow_mul,
        ← zpow_natCast y 2, ← zpow_mul,
        show ((4 : ℕ) : ℤ) * (a * b) = 2 * a * (2 * b) by push_cast; ring,
        show ((2 : ℕ) : ℤ) * a = 2 * a by push_cast; ring,
        show ((2 : ℕ) : ℤ) * b = 2 * b by push_cast; ring]
    · simp only [hab, false_and, ↓reduceIte]
  rw [hrew, (double_sum_sg hq40 hq41 hx2q4 hx21 hy2q4 hy21).2]
  simp only [Jprod, pow_one]

private lemma double_sum_parity_odd {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxq : ‖q‖ < ‖x‖) (hx1 : ‖x‖ < 1) (hyq : ‖q‖ < ‖y‖) (hy1 : ‖y‖ < 1) :
    (∑' p : ℤ × ℤ, if p.1 % 2 ≠ 0 then
        (if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) else 0) =
      q * x * y * (Jprod 4 q ^ 3 * j (q ^ 4 * (x ^ 2 * y ^ 2)) (q ^ 4) /
        (j (q ^ 2 * x ^ 2) (q ^ 4) * j (q ^ 2 * y ^ 2) (q ^ 4))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hxq)
  have hyne : y ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hyq)
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq40 : 0 < ‖q ^ 4‖ := by rw [norm_pow]; positivity
  have hq41 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hx2q2 : ‖q ^ 2‖ < ‖x ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hxq (norm_nonneg q) two_ne_zero
  have hy2q2 : ‖q ^ 2‖ < ‖y ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hyq (norm_nonneg q) two_ne_zero
  have hx21 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx1 two_ne_zero
  have hy21 : ‖y ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy1 two_ne_zero
  have hq2x2_q4 : ‖q ^ 4‖ < ‖q ^ 2 * x ^ 2‖ := by
    rw [norm_mul, show q ^ 4 = q ^ 2 * q ^ 2 by ring, norm_mul]
    exact mul_lt_mul_of_pos_left hx2q2 (by rw [norm_pow]; positivity)
  have hq2x2_1 : ‖q ^ 2 * x ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖x ^ 2‖ ≤ ‖q ^ 2‖ * 1 := mul_le_mul_of_nonneg_left hx21.le (norm_nonneg _)
      _ < 1 := by linarith
  have hq2y2_q4 : ‖q ^ 4‖ < ‖q ^ 2 * y ^ 2‖ := by
    rw [norm_mul, show q ^ 4 = q ^ 2 * q ^ 2 by ring, norm_mul]
    exact mul_lt_mul_of_pos_left hy2q2 (by rw [norm_pow]; positivity)
  have hq2y2_1 : ‖q ^ 2 * y ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖y ^ 2‖ ≤ ‖q ^ 2‖ * 1 := mul_le_mul_of_nonneg_left hy21.le (norm_nonneg _)
      _ < 1 := by linarith
  let φ₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1 + 1, 2 * p.2 + 1)
  have hφ₁ : Function.Injective φ₁ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    simp only [φ₁, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hzero : ∀ p : ℤ × ℤ, p ∉ Set.range φ₁ →
      (if p.1 % 2 ≠ 0 then (if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) else 0) = 0 := fun ⟨r, s⟩ hr ↦ by
    split_ifs with h1 h2
    · exfalso; refine hr ⟨((r - 1) / 2, (s - 1) / 2), ?_⟩
      simp only [φ₁, Prod.mk.injEq]; omega
    · rfl
    · rfl
  rw [← hφ₁.tsum_eq (fun p hp ↦ by_contra fun hnot ↦ hp (hzero p hnot))]
  have hrew : (fun p : ℤ × ℤ ↦
      if (φ₁ p).1 % 2 ≠ 0 then (if sg (φ₁ p).1 = sg (φ₁ p).2 ∧ (φ₁ p).1 % 2 = (φ₁ p).2 % 2 then
        sg (φ₁ p).1 * q ^ ((φ₁ p).1 * (φ₁ p).2) * x ^ (φ₁ p).1 * y ^ (φ₁ p).2 else 0) else 0) =
      fun p : ℤ × ℤ ↦ (q * x * y) * (if sg p.1 = sg p.2 then
        sg p.1 * (q ^ 4) ^ (p.1 * p.2) * (q ^ 2 * x ^ 2) ^ p.1 * (q ^ 2 * y ^ 2) ^ p.2 else 0) := by
    funext ⟨a, b⟩
    dsimp only [φ₁]
    have hm1 : (2 * a + 1) % 2 = 1 := by omega
    have hm2 : (2 * b + 1) % 2 = 1 := by omega
    have hm1ne : (2 * a + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left (fun h ↦ (hm1ne h).elim)]
    simp only [hm1, hm2, sg_two_mul_add_one]
    by_cases hab : sg a = sg b
    · simp only [hab, and_self, ↓reduceIte]
      rw [mul_zpow, mul_zpow, ← zpow_natCast q 4, ← zpow_mul, ← zpow_natCast q 2,
        ← zpow_mul, ← zpow_mul, ← zpow_natCast x 2, ← zpow_mul,
        ← zpow_natCast y 2, ← zpow_mul]
      have hqexp : q ^ ((2 * a + 1) * (2 * b + 1)) =
          q * (q ^ (((4 : ℕ) : ℤ) * (a * b)) * q ^ (((2 : ℕ) : ℤ) * a) *
            q ^ (((2 : ℕ) : ℤ) * b)) := by
        rw [← zpow_add₀ hqne, ← zpow_add₀ hqne, ← zpow_one_add₀ hqne]
        congr 1; push_cast; ring
      have hxexp : x ^ (2 * a + 1) = x * x ^ (((2 : ℕ) : ℤ) * a) := by
        rw [zpow_add₀ hxne, zpow_one]; push_cast; ring
      have hyexp : y ^ (2 * b + 1) = y * y ^ (((2 : ℕ) : ℤ) * b) := by
        rw [zpow_add₀ hyne, zpow_one]; push_cast; ring
      rw [hqexp, hxexp, hyexp]; ring
    · simp only [hab, false_and, ↓reduceIte, mul_zero]
  rw [hrew, tsum_mul_left, (double_sum_sg hq40 hq41 hq2x2_q4 hq2x2_1 hq2y2_q4 hq2y2_1).2,
    show (q ^ 2 * x ^ 2) * (q ^ 2 * y ^ 2) = q ^ 4 * (x ^ 2 * y ^ 2) by ring]
  simp only [Jprod, pow_one]

/-- **Theorem 10.3.11** (`p9:thm:parity`, Hickerson Thm. 1.6). Same-parity double sum:
for `0 < ‖q‖ < 1`, `‖q‖ < ‖x‖ < 1`, `‖q‖ < ‖y‖ < 1`,
`∑_{sg(r) = sg(s), r ≡ s (mod 2)} sg(r) q^{rs} x^r y^s
  = J_{2,4} j(qxy, q²) j(-qx/y, q²) j(x²y², q⁴) / (j(x², q²) j(y², q²))`. -/
theorem double_sum_parity {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxq : ‖q‖ < ‖x‖) (hx1 : ‖x‖ < 1) (hyq : ‖q‖ < ‖y‖) (hy1 : ‖y‖ < 1) :
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0‖) ∧
    (∑' p : ℤ × ℤ,
      if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) =
      J 2 4 q * j (q * x * y) (q ^ 2) * j (-q * x / y) (q ^ 2) * j (x ^ 2 * y ^ 2) (q ^ 4) /
        (j (x ^ 2) (q ^ 2) * j (y ^ 2) (q ^ 2)) := by
  have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hxq)
  have hyne : y ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hyq)
  let g : ℤ × ℤ → ℂ := fun p ↦
    if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
      sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0
  have hsumm_norm : Summable (fun p ↦ ‖g p‖) := by
    refine (double_sum_sg hq0 hq1 hxq hx1 hyq hy1).1.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [g]
    by_cases h1 : sg p.1 = sg p.2
    · by_cases h2 : p.1 % 2 = p.2 % 2
      · simp only [h1, h2, and_self, ↓reduceIte, le_rfl]
      · simp only [h1, h2, and_false, ↓reduceIte, norm_zero, norm_nonneg]
    · simp only [h1, false_and, ↓reduceIte, norm_zero, le_rfl]
  refine ⟨hsumm_norm, ?_⟩
  let g₀ : ℤ × ℤ → ℂ := fun p ↦ if p.1 % 2 = 0 then g p else 0
  let g₁ : ℤ × ℤ → ℂ := fun p ↦ if p.1 % 2 ≠ 0 then g p else 0
  have hg_split : g = fun p ↦ g₀ p + g₁ p := funext fun p ↦ by
    dsimp only [g₀, g₁]; by_cases h : p.1 % 2 = 0 <;> simp [h]
  have hg₀_s : Summable g₀ := by
    refine Summable.of_norm (hsumm_norm.of_nonneg_of_le (fun p ↦ norm_nonneg (g₀ p)) fun p ↦ ?_)
    dsimp only [g₀]
    by_cases h : p.1 % 2 = 0
    · simp only [h, ↓reduceIte, le_rfl]
    · simp only [h, ↓reduceIte, norm_zero, norm_nonneg]
  have hg₁_s : Summable g₁ := by
    refine Summable.of_norm (hsumm_norm.of_nonneg_of_le (fun p ↦ norm_nonneg (g₁ p)) fun p ↦ ?_)
    dsimp only [g₁]
    by_cases h : p.1 % 2 = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, norm_zero, norm_nonneg]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, le_rfl]
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq40 : 0 < ‖q ^ 4‖ := by rw [norm_pow]; positivity
  have hq41 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hx2q2 : ‖q ^ 2‖ < ‖x ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hxq (norm_nonneg q) two_ne_zero
  have hy2q2 : ‖q ^ 2‖ < ‖y ^ 2‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hyq (norm_nonneg q) two_ne_zero
  have hx2q4 : ‖q ^ 4‖ < ‖x ^ 2‖ := lt_trans (by
    rw [norm_pow, norm_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]) hx2q2
  have hx21 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx1 two_ne_zero
  have hy2q4 : ‖q ^ 4‖ < ‖y ^ 2‖ := lt_trans (by
    rw [norm_pow, norm_pow, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    nlinarith [pow_pos hq0 2, pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]) hy2q2
  have hy21 : ‖y ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy1 two_ne_zero
  have hq2x2_q4 : ‖q ^ 4‖ < ‖q ^ 2 * x ^ 2‖ := by
    rw [norm_mul, show q ^ 4 = q ^ 2 * q ^ 2 by ring, norm_mul]
    exact mul_lt_mul_of_pos_left hx2q2 (by rw [norm_pow]; positivity)
  have hq2x2_1 : ‖q ^ 2 * x ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖x ^ 2‖ ≤ ‖q ^ 2‖ * 1 := mul_le_mul_of_nonneg_left hx21.le (norm_nonneg _)
      _ < 1 := by linarith
  have hq2y2_q4 : ‖q ^ 4‖ < ‖q ^ 2 * y ^ 2‖ := by
    rw [norm_mul, show q ^ 4 = q ^ 2 * q ^ 2 by ring, norm_mul]
    exact mul_lt_mul_of_pos_left hy2q2 (by rw [norm_pow]; positivity)
  have hq2y2_1 : ‖q ^ 2 * y ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖y ^ 2‖ ≤ ‖q ^ 2‖ * 1 := mul_le_mul_of_nonneg_left hy21.le (norm_nonneg _)
      _ < 1 := by linarith
  have hshift_xy : j (q ^ 4 * (x ^ 2 * y ^ 2)) (q ^ 4) =
      -(x ^ 2 * y ^ 2)⁻¹ * j (x ^ 2 * y ^ 2) (q ^ 4) :=
    j_mul_q hq40 hq41 (mul_ne_zero (pow_ne_zero 2 hxne) (pow_ne_zero 2 hyne))
  have hadd : (∑' p : ℤ × ℤ, g p) = (∑' p : ℤ × ℤ, g₀ p) + (∑' p : ℤ × ℤ, g₁ p) := by
    rw [hg_split]; exact hg₀_s.tsum_add hg₁_s
  have h0 : (∑' p : ℤ × ℤ, g₀ p) =
      Jprod 4 q ^ 3 * j (x ^ 2 * y ^ 2) (q ^ 4) / (j (x ^ 2) (q ^ 4) * j (y ^ 2) (q ^ 4)) :=
    double_sum_parity_even hq0 hq1 hxq hx1 hyq hy1
  have h1 : (∑' p : ℤ × ℤ, g₁ p) =
      q * x * y * (Jprod 4 q ^ 3 * j (q ^ 4 * (x ^ 2 * y ^ 2)) (q ^ 4) /
        (j (q ^ 2 * x ^ 2) (q ^ 4) * j (q ^ 2 * y ^ 2) (q ^ 4))) :=
    double_sum_parity_odd hq0 hq1 hxq hx1 hyq hy1
  change (∑' p : ℤ × ℤ, g p) = _
  rw [hadd, h0, h1, hshift_xy, (j_base_neg_q hq0 hq1).2.2.1]
  exact double_sum_parity_alg (q := q) (x := x) (y := y)
    (J2 := Jprod 2 q) (J4 := Jprod 4 q) (jxy := j (x ^ 2 * y ^ 2) (q ^ 4))
    (jx4 := j (x ^ 2) (q ^ 4)) (jy4 := j (y ^ 2) (q ^ 4))
    (jqx4 := j (q ^ 2 * x ^ 2) (q ^ 4)) (jqy4 := j (q ^ 2 * y ^ 2) (q ^ 4))
    (jx2 := j (x ^ 2) (q ^ 2)) (jy2 := j (y ^ 2) (q ^ 2))
    (br1 := j (q * x * y) (q ^ 2)) (br2 := j (-q * x / y) (q ^ 2))
    hxne hyne
    ((j_zeros hq0 hq1).2.2.2 2 (by omega))
    ((j_zeros hq0 hq1).2.2.2 4 (by omega))
    (j_ne_zero_of_norm_between hq40 hq41 hx2q4 hx21)
    (j_ne_zero_of_norm_between hq40 hq41 hy2q4 hy21)
    (j_ne_zero_of_norm_between hq40 hq41 hq2x2_q4 hq2x2_1)
    (j_ne_zero_of_norm_between hq40 hq41 hq2y2_q4 hq2y2_1)
    (j_double_q2 hq0 hq1 (pow_ne_zero 2 hxne))
    (j_double_q2 hq0 hq1 (pow_ne_zero 2 hyne))
    (double_sum_parity_br hq0 hq1 hxne hyne)

/-! ### Corollary 10.3.12 — The case `x = -w, y = w` (`p9:cor:parity-z`, Hickerson (3.6)) -/

private lemma double_sum_parity_z_alg {J1 J2 J4 jz jmz jmqz jz2 jmz1 : ℂ}
    (hJ1 : J1 ≠ 0) (hJ2 : J2 ≠ 0) (hJ4 : J4 ≠ 0) (hjz : jz ≠ 0)
    (hneg : jmz = (J2 ^ 2 / J4) * (jz2 / jz))
    (hdn : jmz * jmqz = (J2 ^ 2 / J1) * jmz1) :
    (J2 ^ 2 / J4) * jmqz * (J1 ^ 2 / J2) * jz2 / (jz * jz) = J1 * J2 * jmz1 / jz := by
  have hjz2 : jz2 = (J4 / J2 ^ 2) * jz * jmz := by
    rw [hneg]; field_simp [hJ2, hJ4, hjz]
  have h1 : (J2 ^ 2 / J4) * jmqz * (J1 ^ 2 / J2) * jz2 / (jz * jz) =
      (J1 ^ 2 / J2) * (jmz * jmqz) / jz := by
    rw [hjz2]; field_simp [hJ2, hJ4, hjz]
  rw [h1, hdn]
  field_simp [hJ1, hJ2, hjz]

/-- **Corollary 10.3.12** (`p9:cor:parity-z`, Hickerson (3.6)). For `0 < ‖q‖ < 1` and
`‖q‖ ^ 2 < ‖z‖ < 1`,
`∑_{sg(r) = sg(s), r ≡ s (mod 2)} sg(r) (-1)^r q^{rs} z^{(r+s)/2} = J₁ J₂ j(-z, q) / j(z, q²)`. -/
theorem double_sum_parity_z {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hzq : ‖q‖ ^ 2 < ‖z‖) (hz1 : ‖z‖ < 1) :
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * (-1 : ℂ) ^ p.1 * q ^ (p.1 * p.2) * z ^ ((p.1 + p.2) / 2) else 0‖) ∧
    (∑' p : ℤ × ℤ,
      if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * (-1 : ℂ) ^ p.1 * q ^ (p.1 * p.2) * z ^ ((p.1 + p.2) / 2) else 0) =
      Jprod 1 q * Jprod 2 q * j (-z) q / j z (q ^ 2) := by
  have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans (pow_pos hq0 2) hzq)
  set w : ℂ := Complex.exp (Complex.log z / 2)
  have hwne : w ≠ 0 := Complex.exp_ne_zero _
  have hw2 : w ^ 2 = z := by
    dsimp only [w]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hzne]
  have hw_sq_norm : ‖w‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hw2]
  have hwq : ‖q‖ < ‖w‖ := by nlinarith [norm_nonneg q, norm_nonneg w]
  have hw1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  have hpar := double_sum_parity hq0 hq1 (x := -w) (y := w)
    (by rwa [norm_neg]) (by rwa [norm_neg]) hwq hw1
  have hfun : (fun p : ℤ × ℤ ↦
      if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        sg p.1 * (-1 : ℂ) ^ p.1 * q ^ (p.1 * p.2) * z ^ ((p.1 + p.2) / 2) else 0) =
      fun p : ℤ × ℤ ↦
        if sg p.1 = sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          sg p.1 * q ^ (p.1 * p.2) * (-w) ^ p.1 * w ^ p.2 else 0 := by
    funext ⟨r, s⟩
    by_cases h : sg r = sg s ∧ r % 2 = s % 2
    · simp only [h, and_self, ↓reduceIte]
      have hdiv : r + s = ((2 : ℕ) : ℤ) * ((r + s) / 2) := by
        have := h.2; push_cast; omega
      have hpow : (-w) ^ r * w ^ s = (-1 : ℂ) ^ r * z ^ ((r + s) / 2) := by
        rw [neg_eq_neg_one_mul w, mul_zpow, mul_assoc, ← zpow_add₀ hwne,
          ← hw2, ← zpow_natCast w 2, ← zpow_mul, ← hdiv]
      linear_combination -(sg s * q ^ (r * s)) * hpow
    · simp only [h, ↓reduceIte]
  refine ⟨hpar.1.congr fun p ↦ congrArg norm (congrFun hfun.symm p), ?_⟩
  rw [hfun, hpar.2]
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; positivity
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hzq2 : ‖q ^ 2‖ < ‖z‖ := by rwa [norm_pow]
  have hnotz : ¬ ∃ k : ℤ, z = (q ^ 2) ^ k := by
    rintro ⟨k, hk⟩
    have hj0 : j z (q ^ 2) = 0 := ((j_zeros hq20 hq21).2.1 hzne).mpr ⟨k, hk⟩
    exact j_ne_zero_of_norm_between hq20 hq21 hzq2 hz1 hj0
  have hneg : j (-z) (q ^ 2) =
      (Jprod 2 q ^ 2 / Jprod 4 q) * (j (z ^ 2) (q ^ 4) / j z (q ^ 2)) := by
    have h := j_neg_eq hq20 hq21 hzne hnotz
    have hJ1q2 : Jprod 1 (q ^ 2) = Jprod 2 q := by simp only [Jprod, pow_one]
    have hJ2q2 : Jprod 2 (q ^ 2) = Jprod 4 q := by
      simp only [Jprod]; rw [show (q ^ 2) ^ 2 = q ^ 4 by ring]
    rw [hJ1q2, hJ2q2, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    exact h
  have ha1 : q * -w * w = -q * z := by linear_combination -q * hw2
  have ha2 : -q * -w / w = q := by field_simp [hwne]
  have ha3 : (-w) ^ 2 * w ^ 2 = z ^ 2 := by rw [neg_sq, hw2, sq]
  have ha4 : (-w) ^ 2 = z := by rw [neg_sq, hw2]
  rw [ha1, ha2, ha3, ha4, hw2, (j_base_neg_q hq0 hq1).2.2.1, (j_base_neg_q hq0 hq1).2.2.2]
  exact double_sum_parity_z_alg
    ((j_zeros hq0 hq1).2.2.2 1 le_rfl)
    ((j_zeros hq0 hq1).2.2.2 2 (by omega))
    ((j_zeros hq0 hq1).2.2.2 4 (by omega))
    (j_ne_zero_of_norm_between hq20 hq21 hzq2 hz1)
    hneg
    (j_double_neg hq0 hq1 hzne)

/-! ### Theorem 10.3.13 — Riemann's theta relation (`p9:thm:riemann`) -/

/-- Inversion rule `j(w⁻¹, Q) = -w⁻¹ j(w, Q)` (`j_basic` (b)+(c)). -/
lemma j_inv {Q w : ℂ} (hQ0 : 0 < ‖Q‖) (hQ1 : ‖Q‖ < 1) (hw : w ≠ 0) :
    j w⁻¹ Q = -w⁻¹ * j w Q := by
  have h1 := j_symm hQ0 (inv_ne_zero hw)
  rw [div_inv_eq_mul] at h1
  rw [← h1, j_mul_q hQ0 hQ1 hw]

private lemma countable_setOf_sq_eq (c : ℂ) : ({w : ℂ | w ^ 2 = c}).Countable := by
  by_cases hne : ({w : ℂ | w ^ 2 = c}).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hsub : {w : ℂ | w ^ 2 = c} ⊆ ({w₀, -w₀} : Set ℂ) := fun w hw ↦ by
      have hsq : w ^ 2 = w₀ ^ 2 := hw.trans hw₀.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
    exact ((Set.finite_singleton (-w₀)).insert w₀).countable.mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.countable_empty

private lemma eq_of_continuousOn_compl_countable {f g : ℂ → ℂ} {E : Set ℂ}
    (hE : E.Countable) (hf : ContinuousOn f {(0 : ℂ)}ᶜ) (hg : ContinuousOn g {(0 : ℂ)}ᶜ)
    (heq : ∀ w : ℂ, w ≠ 0 → w ∉ E → f w = g w) {z : ℂ} (hz : z ≠ 0) : f z = g z := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hex : ∀ n : ℕ, ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (min (‖z‖ / 2) (1 / ((n : ℝ) + 1))) ∧
      z + (t : ℂ) ∉ E := by
    intro n
    set ε : ℝ := min (‖z‖ / 2) (1 / ((n : ℝ) + 1))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    by_contra hall
    push Not at hall
    let φ : ℝ → ℂ := fun t ↦ z + (t : ℂ)
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
      have : (t₁ : ℂ) = (t₂ : ℂ) := add_left_cancel h
      exact Complex.ofReal_injective this
    have hsub : Set.Ioo (0 : ℝ) ε ⊆ φ ⁻¹' E := fun t ht ↦ hall t ht
    have hcnt : (Set.Ioo (0 : ℝ) ε).Countable := (hE.preimage hφ_inj).mono hsub
    have hle := hcnt.le_aleph0
    rw [Cardinal.mk_Ioo_real hε] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  choose t ht_mem ht_notE using hex
  let w : ℕ → ℂ := fun n ↦ z + (t n : ℂ)
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n ↦ by
    have h1 : t n < ‖z‖ / 2 := lt_of_lt_of_le (ht_mem n).2 (min_le_left _ _)
    have h2 : 0 < t n := (ht_mem n).1
    have hnorm : ‖z‖ - ‖(t n : ℂ)‖ ≤ ‖w n‖ := by
      have := norm_sub_norm_le z (-(t n : ℂ))
      simpa only [sub_neg_eq_add, norm_neg] using this
    rw [Complex.norm_real, Real.norm_of_nonneg h2.le] at hnorm
    exact norm_pos_iff.mp (by linarith)
  have ht_lim : Tendsto t atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero (fun n ↦ (ht_mem n).1.le)
      (fun n ↦ le_trans (ht_mem n).2.le (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_lim : Tendsto w atTop (nhds z) := by
    have h := (tendsto_const_nhds (x := z)).add
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim)
    simpa only [w, Function.comp_def, Complex.ofReal_zero, add_zero] using h
  have hf_lim : Tendsto (fun n ↦ f (w n)) atTop (nhds (f z)) :=
    (hf.continuousAt (isOpen_compl_singleton.mem_nhds hz)).tendsto.comp hw_lim
  have hg_lim : Tendsto (fun n ↦ g (w n)) atTop (nhds (g z)) :=
    (hg.continuousAt (isOpen_compl_singleton.mem_nhds hz)).tendsto.comp hw_lim
  have hfg : (fun n ↦ f (w n)) = (fun n ↦ g (w n)) := funext fun n ↦ heq (w n) (hw_ne n) (ht_notE n)
  rw [hfg] at hf_lim
  exact tendsto_nhds_unique hf_lim hg_lim

private lemma riemann_relation_generic {Q a b x y : ℂ} (hQ0 : 0 < ‖Q‖) (hQ1 : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha2 : ∀ k : ℤ, a ^ 2 ≠ Q ^ k) (hy2 : ∀ k : ℤ, y ^ 2 ≠ Q ^ k)
    (hya : ∀ k : ℤ, y * a ≠ Q ^ k) (hydiva : ∀ k : ℤ, y / a ≠ Q ^ k) :
    j (a * x) Q * j (a / x) Q * j (b * y) Q * j (b / y) Q -
      j (a * y) Q * j (a / y) Q * j (b * x) Q * j (b / x) Q =
      (b / x) * j (a * b) Q * j (a / b) Q * j (x * y) Q * j (x / y) Q := by
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQ0
  let F : ℂ → ℂ := fun z ↦
    j (a * z) Q * j (a / z) Q * j (b * y) Q * j (b / y) Q -
      j (a * y) Q * j (a / y) Q * j (b * z) Q * j (b / z) Q -
      (b / z) * j (a * b) Q * j (a / b) Q * j (z * y) Q * j (z / y) Q
  suffices hF0 : ∀ z : ℂ, z ≠ 0 → F z = 0 from sub_eq_zero.mp (hF0 x hx)
  have hdiff_jmul : ∀ c : ℂ, c ≠ 0 → DifferentiableOn ℂ (fun z : ℂ ↦ j (c * z) Q) {(0 : ℂ)}ᶜ :=
    fun c hc ↦ by simpa only [pow_one] using differentiableOn_j_mul_pow hQ0 hQ1 hc 1
  have hdiff_jdiv : ∀ c : ℂ, c ≠ 0 → DifferentiableOn ℂ (fun z : ℂ ↦ j (c / z) Q) {(0 : ℂ)}ᶜ :=
    fun c hc ↦ by simpa only [div_eq_mul_inv] using differentiableOn_j_mul_inv hQ0 hQ1 hc
  have hF_diff : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ j (a * z) Q * j (a / z) Q *
        j (b * y) Q * j (b / y) Q) {(0 : ℂ)}ᶜ :=
      (((hdiff_jmul a ha).mul (hdiff_jdiv a ha)).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ j (a * y) Q * j (a / y) Q *
        j (b * z) Q * j (b / z) Q) {(0 : ℂ)}ᶜ :=
      (((differentiableOn_const _).mul (differentiableOn_const _)).mul
        (hdiff_jmul b hb)).mul (hdiff_jdiv b hb)
    have h3 : DifferentiableOn ℂ (fun z : ℂ ↦ (b / z) * j (a * b) Q * j (a / b) Q *
        j (z * y) Q * j (z / y) Q) {(0 : ℂ)}ᶜ := by
      have hdiv : DifferentiableOn ℂ (fun z : ℂ ↦ b / z) {(0 : ℂ)}ᶜ := fun z hz ↦
        ((differentiableAt_const b).div differentiableAt_id
          (Set.mem_compl_singleton_iff.mp hz)).differentiableWithinAt
      have hzy : DifferentiableOn ℂ (fun z : ℂ ↦ j (z * y) Q) {(0 : ℂ)}ᶜ := by
        simpa only [mul_comm y] using hdiff_jmul y hy
      have hzdy : DifferentiableOn ℂ (fun z : ℂ ↦ j (z / y) Q) {(0 : ℂ)}ᶜ := by
        simpa only [div_eq_mul_inv, mul_comm y⁻¹] using hdiff_jmul y⁻¹ (inv_ne_zero hy)
      exact (((hdiv.mul (differentiableOn_const _)).mul (differentiableOn_const _)).mul hzy).mul hzdy
    exact (h1.sub h2).sub h3
  have hpair_fe : ∀ {c z : ℂ}, c ≠ 0 → z ≠ 0 →
      j (c * (Q * z)) Q * j (c / (Q * z)) Q = Q⁻¹ * z ^ (-(2 : ℤ)) * (j (c * z) Q * j (c / z) Q) := by
    intro c z hc hz
    have h1 : j (c * (Q * z)) Q = -(c * z)⁻¹ * j (c * z) Q := by
      rw [show c * (Q * z) = Q * (c * z) by ring]; exact j_mul_q hQ0 hQ1 (mul_ne_zero hc hz)
    have h2 : j (c / (Q * z)) Q = -(c / z / Q) * j (c / z) Q := by
      rw [show c / (Q * z) = (c / z) / Q by field_simp [hQne, hz]]
      exact j_div_q hQ0 hQ1 (div_ne_zero hc hz)
    rw [h1, h2, zpow_neg, zpow_ofNat]
    have halg : ∀ (A B : ℂ), -(c * z)⁻¹ * A * (-(c / z / Q) * B) = Q⁻¹ * (z ^ 2)⁻¹ * (A * B) :=
      fun A B ↦ by field_simp [hc, hz, hQne]
    exact halg _ _
  have hF_fe : ∀ z : ℂ, z ≠ 0 → F (Q * z) = Q⁻¹ * z ^ (-(2 : ℕ) : ℤ) * F z := by
    intro z hz
    dsimp only [F]
    have h1 := hpair_fe ha hz
    have h2 := hpair_fe hb hz
    have h3 : j (Q * z * y) Q = -(z * y)⁻¹ * j (z * y) Q := by
      rw [mul_assoc]; exact j_mul_q hQ0 hQ1 (mul_ne_zero hz hy)
    have h4 : j (Q * z / y) Q = -(z / y)⁻¹ * j (z / y) Q := by
      rw [mul_div_assoc]; exact j_mul_q hQ0 hQ1 (div_ne_zero hz hy)
    rw [mul_assoc (j (a * y) Q * j (a / y) Q) (j (b * (Q * z)) Q),
      mul_assoc (j (a * y) Q * j (a / y) Q) (j (b * z) Q),
      h1, h2, h3, h4]
    have hzm2 : z ^ (-(2 : ℕ) : ℤ) = (z ^ 2)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hzm2' : z ^ (-(2 : ℤ)) = (z ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [hzm2, hzm2']
    have halg : ∀ (A1 A2 B1 B2 C1 C2 C3 C4 D1 D2 : ℂ),
        Q⁻¹ * (z ^ 2)⁻¹ * (A1 * A2) * B1 * B2 - C1 * C2 * (Q⁻¹ * (z ^ 2)⁻¹ * (C3 * C4)) -
          b / (Q * z) * D1 * D2 * (-(z * y)⁻¹ * j (z * y) Q) * (-(z / y)⁻¹ * j (z / y) Q) =
          Q⁻¹ * (z ^ 2)⁻¹ * (A1 * A2 * B1 * B2 - C1 * C2 * (C3 * C4) -
            b / z * D1 * D2 * j (z * y) Q * j (z / y) Q) := by
      intro A1 A2 B1 B2 C1 C2 C3 C4 D1 D2
      field_simp [hQne, hz, hy]
    exact halg _ _ _ _ _ _ _ _ _ _
  have hF_inv : ∀ z : ℂ, z ≠ 0 → F z⁻¹ = F z := by
    intro z hz
    dsimp only [F]
    have h1 : a * z⁻¹ = a / z := by rw [div_eq_mul_inv]
    have h2 : a / z⁻¹ = a * z := by rw [div_inv_eq_mul]
    have h3 : b * z⁻¹ = b / z := by rw [div_eq_mul_inv]
    have h4 : b / z⁻¹ = b * z := by rw [div_inv_eq_mul]
    have h5 : j (z⁻¹ * y) Q = -(z / y)⁻¹ * j (z / y) Q := by
      rw [show z⁻¹ * y = (z / y)⁻¹ by field_simp [hz, hy]]
      exact j_inv hQ0 hQ1 (div_ne_zero hz hy)
    have h6 : j (z⁻¹ / y) Q = -(z * y)⁻¹ * j (z * y) Q := by
      rw [show z⁻¹ / y = (z * y)⁻¹ by field_simp [hz, hy]]
      exact j_inv hQ0 hQ1 (mul_ne_zero hz hy)
    rw [h1, h2, h3, h4, h5, h6]
    have halg : ∀ (A B C D E F1 G H K1 K2 L M : ℂ),
        A * B * C * D - E * F1 * G * H - b * z * K1 * K2 * (-(z / y)⁻¹ * L) * (-(z * y)⁻¹ * M) =
          B * A * C * D - E * F1 * H * G - b / z * K1 * K2 * M * L := by
      intro A B C D E F1 G H K1 K2 L M
      field_simp [hz, hy]
    exact halg _ _ _ _ _ _ _ _ _ _ _ _
  have hj1 : j 1 Q = 0 := ((j_zeros hQ0 hQ1).2.1 one_ne_zero).mpr ⟨0, by simp⟩
  have hFy : F y = 0 := by
    dsimp only [F]; rw [div_self hy, hj1]; ring
  have hFa : F a = 0 := by
    dsimp only [F]
    have hba : j (b / a) Q = -(b / a) * j (a / b) Q := by
      have h := j_inv hQ0 hQ1 (div_ne_zero ha hb)
      rw [inv_div] at h
      exact h
    rw [div_self ha, hj1, hba, mul_comm b a]
    have halg : ∀ (A B C D E F1 G : ℂ),
        A * 0 * B * C - D * E * F1 * (-(b / a) * G) - b / a * F1 * G * D * E = 0 := by
      intro A B C D E F1 G; ring
    exact halg _ _ _ _ _ _ _
  have hFyinv : F y⁻¹ = 0 := by rw [hF_inv y hy, hFy]
  have hFainv : F a⁻¹ = 0 := by rw [hF_inv a ha, hFa]
  have hF_orbit : ∀ {u : ℂ}, u ≠ 0 → F u = 0 → ∀ k : ℤ, F (Q ^ k * u) = 0 := by
    intro u hu hFu k
    induction k using Int.induction_on with
    | zero => simpa using hFu
    | succ m ih =>
      rw [zpow_add₀ hQne, zpow_one, mul_comm (Q ^ (m : ℤ)) Q, mul_assoc,
        hF_fe _ (mul_ne_zero (zpow_ne_zero _ hQne) hu), ih, mul_zero]
    | pred m ih =>
      have hne_prev : Q ^ (-(m : ℤ) - 1) * u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQne) hu
      have h1 := hF_fe (Q ^ (-(m : ℤ) - 1) * u) hne_prev
      have hQmul : Q * (Q ^ (-(m : ℤ) - 1) * u) = Q ^ (-(m : ℤ)) * u := by
        rw [← mul_assoc, ← zpow_one_add₀ hQne]; congr 2; ring
      rw [hQmul, ih] at h1
      have hfac : Q⁻¹ * (Q ^ (-(m : ℤ) - 1) * u) ^ (-(2 : ℕ) : ℤ) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hQne) (zpow_ne_zero _ hne_prev)
      exact (mul_eq_zero.mp h1.symm).resolve_left hfac
  obtain ⟨⟨k₁, w₁⟩, ⟨hw₁A, hwy⟩, _⟩ := existsUnique_fundAnnulus_decomp hQ0 hQ1 one_pos hy
  obtain ⟨⟨k₂, w₂⟩, ⟨hw₂A, hwyi⟩, _⟩ :=
    existsUnique_fundAnnulus_decomp hQ0 hQ1 one_pos (inv_ne_zero hy)
  obtain ⟨⟨k₃, w₃⟩, ⟨hw₃A, hwa⟩, _⟩ := existsUnique_fundAnnulus_decomp hQ0 hQ1 one_pos ha
  obtain ⟨⟨k₄, w₄⟩, ⟨hw₄A, hwai⟩, _⟩ :=
    existsUnique_fundAnnulus_decomp hQ0 hQ1 one_pos (inv_ne_zero ha)
  dsimp only at hw₁A hwy hw₂A hwyi hw₃A hwa hw₄A hwai
  have hw_eq : ∀ {u w : ℂ} {k : ℤ}, u = Q ^ k * w → w = Q ^ (-k) * u := fun h ↦ by
    rw [h, ← mul_assoc, ← zpow_add₀ hQne, neg_add_cancel, zpow_zero, one_mul]
  have hFw₁ : F w₁ = 0 := by rw [hw_eq hwy]; exact hF_orbit hy hFy (-k₁)
  have hFw₂ : F w₂ = 0 := by rw [hw_eq hwyi]; exact hF_orbit (inv_ne_zero hy) hFyinv (-k₂)
  have hFw₃ : F w₃ = 0 := by rw [hw_eq hwa]; exact hF_orbit ha hFa (-k₃)
  have hFw₄ : F w₄ = 0 := by rw [hw_eq hwai]; exact hF_orbit (inv_ne_zero ha) hFainv (-k₄)
  have hratio : ∀ {u v w₁' w₂' : ℂ} {m₁ m₂ : ℤ}, v ≠ 0 → u = Q ^ m₁ * w₁' → v = Q ^ m₂ * w₂' →
      w₁' = w₂' → u / v = Q ^ (m₁ - m₂) := by
    intro u v w₁' w₂' m₁ m₂ hv h1 h2 heq
    subst heq
    have hwne : w₁' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2; exact hv h2
    rw [h1, h2, zpow_sub₀ hQne]
    field_simp [hwne, zpow_ne_zero m₂ hQne]
  have h12 : w₁ ≠ w₂ := fun h ↦ hy2 (k₁ - k₂) (by
    have := hratio (inv_ne_zero hy) hwy hwyi h
    rwa [div_inv_eq_mul, ← sq] at this)
  have h13 : w₁ ≠ w₃ := fun h ↦ hydiva (k₁ - k₃) (hratio ha hwy hwa h)
  have h14 : w₁ ≠ w₄ := fun h ↦ hya (k₁ - k₄) (by
    have := hratio (inv_ne_zero ha) hwy hwai h
    rwa [div_inv_eq_mul] at this)
  have h23 : w₂ ≠ w₃ := fun h ↦ hya (k₃ - k₂) (by
    have := hratio (inv_ne_zero hy) hwa hwyi h.symm
    rw [div_inv_eq_mul, mul_comm] at this
    exact this)
  have h24 : w₂ ≠ w₄ := fun h ↦ hydiva (k₄ - k₂) (by
    have := hratio (inv_ne_zero hy) hwai hwyi h.symm
    rw [div_inv_eq_mul, mul_comm, ← div_eq_mul_inv] at this
    exact this)
  have h34 : w₃ ≠ w₄ := fun h ↦ ha2 (k₃ - k₄) (by
    have := hratio (inv_ne_zero ha) hwa hwai h
    rwa [div_inv_eq_mul, ← sq] at this)
  classical
  let S : Finset ℂ := {w₁, w₂, w₃, w₄}
  have hcard : 2 < S.card := by
    have h4 : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
    omega
  have hS : ∀ w ∈ S, w ∈ fundAnnulus Q 1 ∧ F w = 0 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hw₁A, hFw₁⟩
    · exact ⟨hw₂A, hFw₂⟩
    · exact ⟨hw₃A, hFw₃⟩
    · exact ⟨hw₄A, hFw₄⟩
  exact eq_zero_of_card_zeros_gt hQ0 hQ1 (inv_ne_zero hQne) hF_diff hF_fe one_pos hcard hS

/-- **Theorem 10.3.13** (`p9:thm:riemann`). Riemann's theta relation:
for `0 < ‖Q‖ < 1` and `a, b, x, y ∈ ℂˣ`,
`j(ax, Q) j(a/x, Q) j(by, Q) j(b/y, Q) - j(ay, Q) j(a/y, Q) j(bx, Q) j(b/x, Q)
  = (b / x) j(ab, Q) j(a/b, Q) j(xy, Q) j(x/y, Q)`. -/
theorem riemann_relation {Q a b x y : ℂ} (hQ0 : 0 < ‖Q‖) (hQ1 : ‖Q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    j (a * x) Q * j (a / x) Q * j (b * y) Q * j (b / y) Q -
      j (a * y) Q * j (a / y) Q * j (b * x) Q * j (b / x) Q =
      (b / x) * j (a * b) Q * j (a / b) Q * j (x * y) Q * j (x / y) Q := by
  have hcont_jmul : ∀ c : ℂ, c ≠ 0 → ContinuousOn (fun z : ℂ ↦ j (c * z) Q) {(0 : ℂ)}ᶜ := fun c hc ↦ by
    have h : DifferentiableOn ℂ (fun z : ℂ ↦ j (c * z) Q) {(0 : ℂ)}ᶜ := by
      simpa only [pow_one] using differentiableOn_j_mul_pow hQ0 hQ1 hc 1
    exact h.continuousOn
  have hcont_jdiv : ∀ c : ℂ, c ≠ 0 → ContinuousOn (fun z : ℂ ↦ j (c / z) Q) {(0 : ℂ)}ᶜ := fun c hc ↦ by
    have h : DifferentiableOn ℂ (fun z : ℂ ↦ j (c / z) Q) {(0 : ℂ)}ᶜ := by
      simpa only [div_eq_mul_inv] using differentiableOn_j_mul_inv hQ0 hQ1 hc
    exact h.continuousOn
  have hcont_jmul_r : ∀ c : ℂ, c ≠ 0 → ContinuousOn (fun z : ℂ ↦ j (z * c) Q) {(0 : ℂ)}ᶜ :=
    fun c hc ↦ by simpa only [mul_comm c] using hcont_jmul c hc
  have hcont_jdiv_r : ∀ c : ℂ, c ≠ 0 → ContinuousOn (fun z : ℂ ↦ j (z / c) Q) {(0 : ℂ)}ᶜ :=
    fun c hc ↦ by simpa only [div_eq_mul_inv] using hcont_jmul_r c⁻¹ (inv_ne_zero hc)
  -- Step 1: extend to all `y ≠ 0` for generic `a` (`∀ k : ℤ, a ^ 2 ≠ Q ^ k`)
  have hstep1 : ∀ {a' : ℂ}, a' ≠ 0 → (∀ k : ℤ, a' ^ 2 ≠ Q ^ k) →
      j (a' * x) Q * j (a' / x) Q * j (b * y) Q * j (b / y) Q -
        j (a' * y) Q * j (a' / y) Q * j (b * x) Q * j (b / x) Q =
        (b / x) * j (a' * b) Q * j (a' / b) Q * j (x * y) Q * j (x / y) Q := by
    intro a' ha' ha'2
    let Ey : Set ℂ :=
      (⋃ k : ℤ, {w : ℂ | w ^ 2 = Q ^ k}) ∪
      (⋃ k : ℤ, {w : ℂ | w * a' = Q ^ k}) ∪
      (⋃ k : ℤ, {w : ℂ | w / a' = Q ^ k})
    have hEy : Ey.Countable := by
      refine ((Set.countable_iUnion fun k ↦ countable_setOf_sq_eq (Q ^ k)).union
        (Set.countable_iUnion fun k ↦ ?_)).union (Set.countable_iUnion fun k ↦ ?_)
      · refine (Set.finite_singleton (Q ^ k / a')).countable.mono fun w hw ↦ ?_
        simp only [Set.mem_ofPred_eq] at hw
        simp only [Set.mem_singleton_iff]
        exact eq_div_of_mul_eq ha' hw
      · refine (Set.finite_singleton (Q ^ k * a')).countable.mono fun w hw ↦ ?_
        simp only [Set.mem_ofPred_eq] at hw
        simp only [Set.mem_singleton_iff]
        exact (div_eq_iff ha').mp hw
    have hf : ContinuousOn (fun w : ℂ ↦
        j (a' * x) Q * j (a' / x) Q * j (b * w) Q * j (b / w) Q -
          j (a' * w) Q * j (a' / w) Q * j (b * x) Q * j (b / x) Q) {(0 : ℂ)}ᶜ :=
      (((continuousOn_const.mul (hcont_jmul b hb)).mul (hcont_jdiv b hb)).sub
        (((hcont_jmul a' ha').mul (hcont_jdiv a' ha')).mul continuousOn_const |>.mul
          continuousOn_const))
    have hg : ContinuousOn (fun w : ℂ ↦
        (b / x) * j (a' * b) Q * j (a' / b) Q * j (x * w) Q * j (x / w) Q) {(0 : ℂ)}ᶜ :=
      (continuousOn_const.mul (hcont_jmul x hx)).mul (hcont_jdiv x hx)
    refine eq_of_continuousOn_compl_countable hEy hf hg (fun w hw hwE ↦ ?_) hy
    have hnot1 : ∀ k : ℤ, w ^ 2 ≠ Q ^ k := fun k hk ↦
      hwE (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hk⟩)))
    have hnot2 : ∀ k : ℤ, w * a' ≠ Q ^ k := fun k hk ↦
      hwE (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)))
    have hnot3 : ∀ k : ℤ, w / a' ≠ Q ^ k := fun k hk ↦
      hwE (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
    exact riemann_relation_generic hQ0 hQ1 ha' hb hx hw ha'2 hnot1 hnot2 hnot3
  -- Step 2: extend to all `a ≠ 0`
  let Ea : Set ℂ := ⋃ k : ℤ, {w : ℂ | w ^ 2 = Q ^ k}
  have hEa : Ea.Countable := Set.countable_iUnion fun k ↦ countable_setOf_sq_eq (Q ^ k)
  have hf : ContinuousOn (fun w : ℂ ↦
      j (w * x) Q * j (w / x) Q * j (b * y) Q * j (b / y) Q -
        j (w * y) Q * j (w / y) Q * j (b * x) Q * j (b / x) Q) {(0 : ℂ)}ᶜ :=
    ((((hcont_jmul_r x hx).mul (hcont_jdiv_r x hx)).mul continuousOn_const).mul
      continuousOn_const).sub
      ((((hcont_jmul_r y hy).mul (hcont_jdiv_r y hy)).mul continuousOn_const).mul
        continuousOn_const)
  have hg : ContinuousOn (fun w : ℂ ↦
      (b / x) * j (w * b) Q * j (w / b) Q * j (x * y) Q * j (x / y) Q) {(0 : ℂ)}ᶜ :=
    (((continuousOn_const.mul (hcont_jmul_r b hb)).mul (hcont_jdiv_r b hb)).mul
      continuousOn_const).mul continuousOn_const
  refine eq_of_continuousOn_compl_countable hEa hf hg (fun w hw hwE ↦ ?_) ha
  exact hstep1 hw fun k hk ↦ hwE (Set.mem_iUnion.mpr ⟨k, hk⟩)

/-! ### Corollary 10.3.14 — Four theta identities of level 12 (`p9:cor:level12`) -/

/-- For `0 < ‖q‖ < 1`, `J₁(-q) = J₂(q)³ / (J₁(q) J₄(q))`. -/
lemma Jprod_one_neg {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 (-q) = Jprod 2 q ^ 3 / (Jprod 1 q * Jprod 4 q) := by
  have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hq1_neg : ‖-q‖ < 1 := by rwa [norm_neg]
  have heo := qPochhammerInf_even_odd (a := -q) (p := -q) hq1_neg
  rw [neg_sq, neg_mul_neg, ← sq] at heo
  have hq12_ne : qPochhammerInf q (q ^ 2) ≠ 0 := by
    have h := (exponent_function_principle hq0 hq1).1 (L := [(1, 2, 1)]) (by decide)
    simpa only [qPochProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      pow_one, zpow_one, mul_one] using h.1
  have hneg : qPochhammerInf (-q) (q ^ 2) = qPochhammerInf (q ^ 2) (q ^ 4) / qPochhammerInf q (q ^ 2) := by
    have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
    have hmul := qPochhammerInf_mul_neg (a := q) (p := q ^ 2) hq21
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hmul
    exact eq_div_of_mul_eq hq12_ne (by rw [mul_comm]; exact hmul)
  have hJ1_eq : Jprod 1 (-q) = qPochhammerInf (q ^ 2) (q ^ 4) / qPochhammerInf q (q ^ 2) * Jprod 2 q := by
    simp only [Jprod, pow_one]
    rw [heo, hneg]
  have hprod : qPochhammerInf (q ^ 2) (q ^ 4) * Jprod 1 q * Jprod 4 q =
      qPochhammerInf q (q ^ 2) * Jprod 2 q ^ 2 := by
    have h1 : qPochhammerInf q (q ^ 2) = qPochProd [(1, 2, 1)] q := by
      simpa only [pow_one] using qPochhammerInf_eq_qPochProd 1 2 q
    rw [show Jprod 2 q ^ 2 = Jprod 2 q * Jprod 2 q by ring,
      qPochhammerInf_eq_qPochProd 2 4 q, Jprod_eq_qPochProd 1 q, Jprod_eq_qPochProd 4 q,
      h1, Jprod_eq_qPochProd 2 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 4) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hJ1_eq, eq_div_iff (mul_ne_zero hJ1 hJ4)]
  have halg : ∀ (A B J1 J2 J4 : ℂ), B ≠ 0 → A * J1 * J4 = B * J2 ^ 2 →
      A / B * J2 * (J1 * J4) = J2 ^ 3 := fun A B J1 J2 J4 hB h ↦ by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hB]
    linear_combination J2 * h
  exact halg _ _ _ _ _ hq12_ne hprod

private lemma level12_j_values {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    j q (q ^ 3) = Jprod 1 q ∧
    j (-q) (q ^ 3) = Jprod 3 q ^ 2 * Jprod 2 q / (Jprod 6 q * Jprod 1 q) ∧
    j (-1) (q ^ 3) = 2 * Jprod 6 q ^ 2 / Jprod 3 q ∧
    j I (q ^ 3) ^ 2 = -2 * I * Jprod 3 q ^ 2 * Jprod 12 q ^ 2 / Jprod 6 q ^ 2 ∧
    j (I * q) (q ^ 3) * j (-I * q) (q ^ 3) = Jprod 3 q ^ 2 * j (-q ^ 2) (q ^ 6) / Jprod 6 q ∧
    j (-q ^ 2) (q ^ 6) = Jprod 4 q * Jprod 6 q ^ 2 / (Jprod 2 q * Jprod 12 q) ∧
    j (-q) (q ^ 6) = Jprod 2 q ^ 2 * Jprod 3 q * Jprod 12 q / (Jprod 1 q * Jprod 4 q * Jprod 6 q) ∧
    j (q ^ 2) (q ^ 6) = Jprod 2 q ∧
    j (q ^ 3) (q ^ 6) = Jprod 3 q ^ 2 / Jprod 6 q ∧
    j q (q ^ 6) = Jprod 1 q * Jprod 6 q ^ 2 / (Jprod 2 q * Jprod 3 q) ∧
    j (-q ^ 3) (q ^ 6) = Jprod 6 q ^ 5 / (Jprod 3 q ^ 2 * Jprod 12 q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; positivity
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq60 : 0 < ‖q ^ 6‖ := by rw [norm_pow]; positivity
  have hq61 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ2 : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hJ3 : Jprod 3 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 3 (by omega)
  have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hJ6 : Jprod 6 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 6 (by omega)
  have hJ12 : Jprod 12 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 12 (by omega)
  have h1 : j q (q ^ 3) = Jprod 1 q := by
    have h := (J_rules hq0 hq1 1 le_rfl).1
    simpa only [J, mul_one, Nat.cast_one, zpow_one] using h.symm
  have h2 : j (-q) (q ^ 3) = Jprod 3 q ^ 2 * Jprod 2 q / (Jprod 6 q * Jprod 1 q) := by
    rw [eq_div_iff (mul_ne_zero hJ6 hJ1)]
    have hjb : j (-q) (q ^ 3) = Jbar 1 3 q := by simp only [Jbar, zpow_one]
    rw [hjb, Jbar_eq_qPochProd hq0 hq1 1 3, sq, Jprod_eq_qPochProd 6 q, Jprod_eq_qPochProd 1 q,
      Jprod_eq_qPochProd 3 q, Jprod_eq_qPochProd 2 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 6) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : j (-1) (q ^ 3) = 2 * Jprod 6 q ^ 2 / Jprod 3 q := by
    have h := j_neg_one hq30 hq31
    have hJ13 : Jprod 1 (q ^ 3) = Jprod 3 q := by simp only [Jprod, pow_one]
    have hJ23 : Jprod 2 (q ^ 3) = Jprod 6 q := by simp only [Jprod]; rw [show (q ^ 3) ^ 2 = q ^ 6 by ring]
    rwa [hJ13, hJ23] at h
  have h4 : j I (q ^ 3) ^ 2 = -2 * I * Jprod 3 q ^ 2 * Jprod 12 q ^ 2 / Jprod 6 q ^ 2 := by
    have hInot : ¬ ∃ k : ℤ, I = (q ^ 3) ^ k := by
      rintro ⟨k, hk⟩
      have hnorm : (1 : ℝ) = ‖q ^ 3‖ ^ k := by
        simpa only [Complex.norm_I, norm_zpow] using congrArg norm hk
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (1 : ℝ) < ‖q ^ 3‖ ^ k := by
            simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_lt_one₀ hq30 hq31).mpr hlt
          linarith
        · have : ‖q ^ 3‖ ^ k < (1 : ℝ) := by
            simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_lt_one₀ hq30 hq31).mpr hgt
          linarith
      subst hk0; rw [zpow_zero] at hk
      have him : (1 : ℝ) = 0 := by simpa using congrArg Complex.im hk
      norm_num at him
    have hmI : j (-I) (q ^ 3) = I * j I (q ^ 3) := by
      have h := j_inv hq30 hq31 Complex.I_ne_zero
      rwa [Complex.inv_I, neg_neg] at h
    have hneI : j I (q ^ 3) ≠ 0 := fun h0 ↦ hInot (((j_zeros hq30 hq31).2.1 Complex.I_ne_zero).mp h0)
    have hneg := j_neg_eq hq30 hq31 Complex.I_ne_zero hInot
    have hJ13 : Jprod 1 (q ^ 3) = Jprod 3 q := by simp only [Jprod, pow_one]
    have hJ23 : Jprod 2 (q ^ 3) = Jprod 6 q := by simp only [Jprod]; rw [show (q ^ 3) ^ 2 = q ^ 6 by ring]
    have hq3sq : (q ^ 3) ^ 2 = q ^ 6 := by ring
    have hneg6 : j (-1) (q ^ 6) = 2 * Jprod 12 q ^ 2 / Jprod 6 q := by
      have h := j_neg_one hq60 hq61
      have hJ16 : Jprod 1 (q ^ 6) = Jprod 6 q := by simp only [Jprod, pow_one]
      have hJ26 : Jprod 2 (q ^ 6) = Jprod 12 q := by
        simp only [Jprod]; rw [show (q ^ 6) ^ 2 = q ^ 12 by ring]
      rwa [hJ16, hJ26] at h
    rw [hmI, hJ13, hJ23, hq3sq, Complex.I_sq, hneg6] at hneg
    have hmul : I * j I (q ^ 3) ^ 2 = Jprod 3 q ^ 2 / Jprod 6 q * (2 * Jprod 12 q ^ 2 / Jprod 6 q) := by
      have := congrArg (fun t ↦ t * j I (q ^ 3)) hneg
      rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hneI] at this
      linear_combination this
    have halg : ∀ (A J3 J6 J12 : ℂ), J6 ≠ 0 →
        I * A = J3 ^ 2 / J6 * (2 * J12 ^ 2 / J6) → A = -2 * I * J3 ^ 2 * J12 ^ 2 / J6 ^ 2 := by
      intro A J3 J6 J12 h6 h
      have h' := congrArg (fun t ↦ (-I) * t) h
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h'
      rw [h']; field_simp [h6]
    exact halg _ _ _ _ hJ6 hmul
  have h5 : j (I * q) (q ^ 3) * j (-I * q) (q ^ 3) = Jprod 3 q ^ 2 * j (-q ^ 2) (q ^ 6) / Jprod 6 q := by
    have hIq_ne : I * q ≠ 0 := mul_ne_zero Complex.I_ne_zero hqne
    have hIq_norm : ‖I * q‖ = ‖q‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hIq_not : ¬ ∃ k : ℤ, I * q = (q ^ 3) ^ k := by
      rintro ⟨k, hk⟩
      have hj0 : j (I * q) (q ^ 3) = 0 := ((j_zeros hq30 hq31).2.1 hIq_ne).mpr ⟨k, hk⟩
      have hlt1 : ‖q ^ 3‖ < ‖I * q‖ := by
        rw [hIq_norm, norm_pow, show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
        nlinarith [pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero]
      exact j_ne_zero_of_norm_between hq30 hq31 hlt1 (by rwa [hIq_norm]) hj0
    have hjIq_ne : j (I * q) (q ^ 3) ≠ 0 := fun h0 ↦ hIq_not (((j_zeros hq30 hq31).2.1 hIq_ne).mp h0)
    have hneg := j_neg_eq hq30 hq31 hIq_ne hIq_not
    have hJ13 : Jprod 1 (q ^ 3) = Jprod 3 q := by simp only [Jprod, pow_one]
    have hJ23 : Jprod 2 (q ^ 3) = Jprod 6 q := by simp only [Jprod]; rw [show (q ^ 3) ^ 2 = q ^ 6 by ring]
    have hq3sq : (q ^ 3) ^ 2 = q ^ 6 := by ring
    have hIqsq : (I * q) ^ 2 = -q ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    rw [show -(I * q) = -I * q by ring, hJ13, hJ23, hq3sq, hIqsq] at hneg
    rw [hneg]
    have halg : ∀ (A B J3 J6 : ℂ), A ≠ 0 → A * (J3 ^ 2 / J6 * (B / A)) = J3 ^ 2 * B / J6 :=
      fun A B J3 J6 hA ↦ by field_simp [hA]
    exact halg _ _ _ _ hjIq_ne
  have h6 : j (-q ^ 2) (q ^ 6) = Jprod 4 q * Jprod 6 q ^ 2 / (Jprod 2 q * Jprod 12 q) := by
    rw [eq_div_iff (mul_ne_zero hJ2 hJ12)]
    have hjb : j (-q ^ 2) (q ^ 6) = Jbar 2 6 q := by simp only [Jbar, zpow_ofNat]
    rw [hjb, Jbar_eq_qPochProd hq0 hq1 2 6, sq, Jprod_eq_qPochProd 2 q, Jprod_eq_qPochProd 12 q,
      Jprod_eq_qPochProd 4 q, Jprod_eq_qPochProd 6 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 12) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : j (-q) (q ^ 6) =
      Jprod 2 q ^ 2 * Jprod 3 q * Jprod 12 q / (Jprod 1 q * Jprod 4 q * Jprod 6 q) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hJ1 hJ4) hJ6)]
    have hjb : j (-q) (q ^ 6) = Jbar 1 6 q := by simp only [Jbar, zpow_one]
    rw [hjb, Jbar_eq_qPochProd hq0 hq1 1 6, sq, Jprod_eq_qPochProd 1 q, Jprod_eq_qPochProd 4 q,
      Jprod_eq_qPochProd 6 q, Jprod_eq_qPochProd 2 q, Jprod_eq_qPochProd 3 q,
      Jprod_eq_qPochProd 12 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 12) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : j (q ^ 2) (q ^ 6) = Jprod 2 q := by
    have h := (J_rules hq0 hq1 2 (by omega)).1
    simpa only [J, show 3 * 2 = 6 by rfl, Nat.cast_ofNat, zpow_ofNat] using h.symm
  have h9 : j (q ^ 3) (q ^ 6) = Jprod 3 q ^ 2 / Jprod 6 q := by
    rw [eq_div_iff hJ6]
    have hjj : j (q ^ 3) (q ^ 6) = J 3 6 q := by simp only [J, zpow_ofNat]
    rw [hjj, J_eq_qPochProd hq0 hq1 3 6, sq, Jprod_eq_qPochProd 6 q, Jprod_eq_qPochProd 3 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 6) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : j q (q ^ 6) = Jprod 1 q * Jprod 6 q ^ 2 / (Jprod 2 q * Jprod 3 q) := by
    rw [eq_div_iff (mul_ne_zero hJ2 hJ3)]
    have hjj : j q (q ^ 6) = J 1 6 q := by simp only [J, zpow_one]
    rw [hjj, J_eq_qPochProd hq0 hq1 1 6, sq, Jprod_eq_qPochProd 2 q, Jprod_eq_qPochProd 3 q,
      Jprod_eq_qPochProd 1 q, Jprod_eq_qPochProd 6 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 6) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : j (-q ^ 3) (q ^ 6) = Jprod 6 q ^ 5 / (Jprod 3 q ^ 2 * Jprod 12 q ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hJ3) (pow_ne_zero 2 hJ12))]
    have hjb : j (-q ^ 3) (q ^ 6) = Jbar 3 6 q := by simp only [Jbar, zpow_ofNat]
    rw [hjb, Jbar_eq_qPochProd hq0 hq1 3 6, sq, sq,
      show Jprod 6 q ^ 5 = Jprod 6 q * Jprod 6 q * Jprod 6 q * Jprod 6 q * Jprod 6 q by ring,
      Jprod_eq_qPochProd 3 q, Jprod_eq_qPochProd 12 q, Jprod_eq_qPochProd 6 q]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 12) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private lemma level12_theta1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2) - Jprod 1 q ^ 3 / Jprod 2 q ^ 2 =
      4 * q * Jprod 3 q * Jprod 12 q ^ 3 / (Jprod 4 q * Jprod 6 q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; positivity
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, -, -, -, -, -⟩ := level12_j_values hq0 hq1
  have hr := riemann_relation hq30 hq31 Complex.I_ne_zero one_ne_zero hqne (neg_ne_zero.mpr hqne)
  have he1 : I / q = (-I * q)⁻¹ := by field_simp [hqne]; exact Complex.I_sq
  have he2 : -(I * q) = -I * q := by ring
  have he3 : I / -q = (I * q)⁻¹ := by field_simp [hqne]; rw [Complex.I_sq]; ring
  have he4 : 1 * -q = -q := by ring
  have he5 : 1 / -q = (-q)⁻¹ := by rw [one_div]
  have he6 : 1 * q = q := one_mul q
  have he7 : 1 / q = q⁻¹ := one_div q
  have he8 : I * 1 = I := mul_one I
  have he9 : I / 1 = I := div_one I
  have he10 : q * -q = -q ^ 2 := by ring
  have he11 : q / -q = -1 := by field_simp [hqne]
  rw [he1, he3, he4, he5, he6, he7, he8, he9, he10, he11, show I * -q = -I * q by ring] at hr
  have hi1 := j_inv hq30 hq31 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hqne)
  have hi2 := j_inv hq30 hq31 (mul_ne_zero Complex.I_ne_zero hqne)
  have hi3 := j_inv hq30 hq31 (neg_ne_zero.mpr hqne)
  have hi4 := j_inv hq30 hq31 hqne
  have hsym_mq2 : j (-q ^ 2) (q ^ 3) = j (-q) (q ^ 3) := by
    have h := j_symm hq30 (neg_ne_zero.mpr hqne)
    rw [show q ^ 3 / -q = -q ^ 2 by field_simp [hqne]] at h
    exact h
  rw [hi1, hi2, hi3, hi4, hsym_mq2] at hr
  have hstep1 :
      -I / q ^ 2 * (j (I * q) (q ^ 3) * j (-I * q) (q ^ 3)) *
          (j (-q) (q ^ 3) ^ 2 - j q (q ^ 3) ^ 2) =
        1 / q * j I (q ^ 3) ^ 2 * j (-q) (q ^ 3) * j (-1) (q ^ 3) := by
    have halg : ∀ (A B C D E F : ℂ),
        A * (-(-I * q)⁻¹ * B) * C * (-(-q)⁻¹ * C) - B * (-(I * q)⁻¹ * A) * D * (-q⁻¹ * D) =
          q⁻¹ * E * E * C * F →
        -I / q ^ 2 * (A * B) * (C ^ 2 - D ^ 2) = 1 / q * E ^ 2 * C * F := by
      intro A B C D E F h
      have hl : -I / q ^ 2 * (A * B) * (C ^ 2 - D ^ 2) =
          A * (-(-I * q)⁻¹ * B) * C * (-(-q)⁻¹ * C) - B * (-(I * q)⁻¹ * A) * D * (-q⁻¹ * D) := by
        field_simp [hqne]; ring_nf; rw [Complex.I_sq]; ring
      rw [hl, h]; field_simp [hqne]
    exact halg _ _ _ _ _ _ hr
  rw [hv5, hv6, hv2, hv1, hv4, hv3] at hstep1
  have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ2 : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hJ3 : Jprod 3 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 3 (by omega)
  have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hJ6 : Jprod 6 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 6 (by omega)
  have hJ12 : Jprod 12 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 12 (by omega)
  have halg2 : ∀ (J1 J2 J3 J4 J6 J12 : ℂ),
      J1 ≠ 0 → J2 ≠ 0 → J3 ≠ 0 → J4 ≠ 0 → J6 ≠ 0 → J12 ≠ 0 →
      -I / q ^ 2 * (J3 ^ 2 * (J4 * J6 ^ 2 / (J2 * J12)) / J6) *
          ((J3 ^ 2 * J2 / (J6 * J1)) ^ 2 - J1 ^ 2) =
        1 / q * (-2 * I * J3 ^ 2 * J12 ^ 2 / J6 ^ 2) * (J3 ^ 2 * J2 / (J6 * J1)) *
          (2 * J6 ^ 2 / J3) →
      J3 ^ 4 / (J1 * J6 ^ 2) - J1 ^ 3 / J2 ^ 2 = 4 * q * J3 * J12 ^ 3 / (J4 * J6 ^ 2) := by
    intro J1 J2 J3 J4 J6 J12 h1 h2 h3 h4 h6 h12 h
    have hmul := congrArg (fun t ↦ t * (I * q ^ 2 * J1 * J12 / (J2 * J3 ^ 2 * J4 * J6))) h
    have hl : -I / q ^ 2 * (J3 ^ 2 * (J4 * J6 ^ 2 / (J2 * J12)) / J6) *
          ((J3 ^ 2 * J2 / (J6 * J1)) ^ 2 - J1 ^ 2) *
          (I * q ^ 2 * J1 * J12 / (J2 * J3 ^ 2 * J4 * J6)) =
        J3 ^ 4 / (J1 * J6 ^ 2) - J1 ^ 3 / J2 ^ 2 := by
      field_simp [hqne, h1, h2, h3, h4, h6, h12]; ring_nf; rw [Complex.I_sq]; ring
    have hr' : 1 / q * (-2 * I * J3 ^ 2 * J12 ^ 2 / J6 ^ 2) * (J3 ^ 2 * J2 / (J6 * J1)) *
          (2 * J6 ^ 2 / J3) * (I * q ^ 2 * J1 * J12 / (J2 * J3 ^ 2 * J4 * J6)) =
        4 * q * J3 * J12 ^ 3 / (J4 * J6 ^ 2) := by
      field_simp [hqne, h1, h2, h3, h4, h6, h12]; rw [Complex.I_sq]; ring
    rw [hl, hr'] at hmul
    exact hmul
  exact halg2 _ _ _ _ _ _ hJ1 hJ2 hJ3 hJ4 hJ6 hJ12 hstep1

private lemma level12_theta2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 3 q ^ 4 / Jprod 6 q ^ 2 + Jprod 1 q ^ 4 / Jprod 2 q ^ 2 =
      2 * Jprod 1 q ^ 2 * Jprod 4 q * Jprod 6 q ^ 7 /
        (Jprod 2 q ^ 3 * Jprod 3 q ^ 2 * Jprod 12 q ^ 3) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; positivity
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, -, -, -, -, -⟩ := level12_j_values hq0 hq1
  have hr := riemann_relation hq30 hq31 Complex.I_ne_zero hqne one_ne_zero
    (neg_ne_zero.mpr one_ne_zero)
  simp only [mul_one, div_one, mul_neg_one, div_neg] at hr
  rw [show I / q = (-I * q)⁻¹ by field_simp [hqne]; exact Complex.I_sq] at hr
  have hmI : j (-I) (q ^ 3) = I * j I (q ^ 3) := by
    have h := j_inv hq30 hq31 Complex.I_ne_zero
    rwa [Complex.inv_I, neg_neg] at h
  have hi1 := j_inv hq30 hq31 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hqne)
  rw [hmI, hi1] at hr
  have hstep1 :
      j I (q ^ 3) ^ 2 * (j (-q) (q ^ 3) ^ 2 + j q (q ^ 3) ^ 2) =
        -I * (j (I * q) (q ^ 3) * j (-I * q) (q ^ 3)) * j (-1) (q ^ 3) ^ 2 := by
    have halg : ∀ (A B C D E F : ℂ),
        A * A * B * B - (I * A) * (I * A) * C * C = q * D * (-(-I * q)⁻¹ * E) * F * F →
        A ^ 2 * (B ^ 2 + C ^ 2) = -I * (D * E) * F ^ 2 := by
      intro A B C D E F h
      have h1 : A ^ 2 * (B ^ 2 + C ^ 2) = A * A * B * B - (I * A) * (I * A) * C * C := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [h1, h]
      field_simp [hqne]; rw [Complex.I_sq]; ring
    exact halg _ _ _ _ _ _ hr
  rw [hv4, hv2, hv1, hv5, hv6, hv3] at hstep1
  have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ2 : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hJ3 : Jprod 3 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 3 (by omega)
  have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hJ6 : Jprod 6 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 6 (by omega)
  have hJ12 : Jprod 12 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 12 (by omega)
  have halg2 : ∀ (J1 J2 J3 J4 J6 J12 : ℂ),
      J1 ≠ 0 → J2 ≠ 0 → J3 ≠ 0 → J4 ≠ 0 → J6 ≠ 0 → J12 ≠ 0 →
      (-2 * I * J3 ^ 2 * J12 ^ 2 / J6 ^ 2) * ((J3 ^ 2 * J2 / (J6 * J1)) ^ 2 + J1 ^ 2) =
        -I * (J3 ^ 2 * (J4 * J6 ^ 2 / (J2 * J12)) / J6) * (2 * J6 ^ 2 / J3) ^ 2 →
      J3 ^ 4 / J6 ^ 2 + J1 ^ 4 / J2 ^ 2 =
        2 * J1 ^ 2 * J4 * J6 ^ 7 / (J2 ^ 3 * J3 ^ 2 * J12 ^ 3) := by
    intro J1 J2 J3 J4 J6 J12 h1 h2 h3 h4 h6 h12 h
    have hmul := congrArg (fun t ↦ t * (I * J1 ^ 2 * J6 ^ 2 / (2 * J2 ^ 2 * J3 ^ 2 * J12 ^ 2))) h
    have hl : (-2 * I * J3 ^ 2 * J12 ^ 2 / J6 ^ 2) * ((J3 ^ 2 * J2 / (J6 * J1)) ^ 2 + J1 ^ 2) *
          (I * J1 ^ 2 * J6 ^ 2 / (2 * J2 ^ 2 * J3 ^ 2 * J12 ^ 2)) =
        J3 ^ 4 / J6 ^ 2 + J1 ^ 4 / J2 ^ 2 := by
      field_simp [h1, h2, h3, h4, h6, h12]; ring_nf; rw [Complex.I_sq]; ring
    have hr' : -I * (J3 ^ 2 * (J4 * J6 ^ 2 / (J2 * J12)) / J6) * (2 * J6 ^ 2 / J3) ^ 2 *
          (I * J1 ^ 2 * J6 ^ 2 / (2 * J2 ^ 2 * J3 ^ 2 * J12 ^ 2)) =
        2 * J1 ^ 2 * J4 * J6 ^ 7 / (J2 ^ 3 * J3 ^ 2 * J12 ^ 3) := by
      field_simp [h1, h2, h3, h4, h6, h12]; ring_nf; rw [Complex.I_sq]; ring
    rw [hl, hr'] at hmul
    exact hmul
  exact halg2 _ _ _ _ _ _ hJ1 hJ2 hJ3 hJ4 hJ6 hJ12 hstep1

private lemma level12_theta4 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 3 q * Jprod 4 q ^ 3 * Jprod 6 q ^ 2 / Jprod 12 q =
      Jprod 1 q * Jprod 4 q * Jprod 6 q ^ 9 / (Jprod 2 q * Jprod 3 q ^ 2 * Jprod 12 q ^ 3) +
        q * Jprod 2 q ^ 2 * Jprod 3 q * Jprod 12 q ^ 3 / Jprod 4 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq60 : 0 < ‖q ^ 6‖ := by rw [norm_pow]; positivity
  have hq61 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨-, -, -, -, -, hv6, hv7, hv8, hv9, hv10, hv11⟩ := level12_j_values hq0 hq1
  have hr := riemann_relation hq60 hq61 one_ne_zero hqne (pow_ne_zero 2 hqne)
    (neg_ne_zero.mpr (pow_ne_zero 3 hqne))
  rw [one_mul, one_div, one_mul, one_div, one_mul, one_div,
    show q * -q ^ 3 = -q ^ 4 by ring,
    show q / -q ^ 3 = (-q ^ 2)⁻¹ by field_simp [hqne],
    show q * q ^ 2 = q ^ 3 by ring,
    show q / q ^ 2 = q⁻¹ by field_simp [hqne],
    show q ^ 2 * -q ^ 3 = -q ^ 5 by ring,
    show q ^ 2 / -q ^ 3 = (-q)⁻¹ by field_simp [hqne]] at hr
  have hi_q2 := j_inv hq60 hq61 (pow_ne_zero 2 hqne)
  have hi_mq2 := j_inv hq60 hq61 (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
  have hi_mq3 := j_inv hq60 hq61 (neg_ne_zero.mpr (pow_ne_zero 3 hqne))
  have hi_q := j_inv hq60 hq61 hqne
  have hi_mq := j_inv hq60 hq61 (neg_ne_zero.mpr hqne)
  have hsym_mq4 : j (-q ^ 4) (q ^ 6) = j (-q ^ 2) (q ^ 6) := by
    have h := j_symm hq60 (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
    rw [show q ^ 6 / -q ^ 2 = -q ^ 4 by field_simp [hqne]] at h
    exact h
  have hsym_mq5 : j (-q ^ 5) (q ^ 6) = j (-q) (q ^ 6) := by
    have h := j_symm hq60 (neg_ne_zero.mpr hqne)
    rw [show q ^ 6 / -q = -q ^ 5 by field_simp [hqne]] at h
    exact h
  rw [hi_q2, hi_mq2, hi_mq3, hi_q, hi_mq, hsym_mq4, hsym_mq5,
    hv6, hv7, hv8, hv9, hv10, hv11] at hr
  have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ2 : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hJ3 : Jprod 3 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 3 (by omega)
  have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hJ6 : Jprod 6 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 6 (by omega)
  have hJ12 : Jprod 12 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 12 (by omega)
  have halg : ∀ (J1 J2 J3 J4 J6 J12 : ℂ),
      J1 ≠ 0 → J2 ≠ 0 → J3 ≠ 0 → J4 ≠ 0 → J6 ≠ 0 → J12 ≠ 0 →
      J2 * (-(q ^ 2)⁻¹ * J2) * (J4 * J6 ^ 2 / (J2 * J12)) *
        (-(-q ^ 2)⁻¹ * (J4 * J6 ^ 2 / (J2 * J12))) -
        (J6 ^ 5 / (J3 ^ 2 * J12 ^ 2)) * (-(-q ^ 3)⁻¹ * (J6 ^ 5 / (J3 ^ 2 * J12 ^ 2))) *
          (J3 ^ 2 / J6) * (-q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3))) =
        q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3)) * (-q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3))) *
          (J2 ^ 2 * J3 * J12 / (J1 * J4 * J6)) * (-(-q)⁻¹ * (J2 ^ 2 * J3 * J12 / (J1 * J4 * J6))) →
      J3 * J4 ^ 3 * J6 ^ 2 / J12 =
        J1 * J4 * J6 ^ 9 / (J2 * J3 ^ 2 * J12 ^ 3) + q * J2 ^ 2 * J3 * J12 ^ 3 / J4 := by
    intro J1 J2 J3 J4 J6 J12 h1 h2 h3 h4 h6 h12 h
    have hmul := congrArg (fun t ↦ t * (-q ^ 4 * J3 * J4 * J12 / J6 ^ 2)) h
    have hl : (J2 * (-(q ^ 2)⁻¹ * J2) * (J4 * J6 ^ 2 / (J2 * J12)) *
          (-(-q ^ 2)⁻¹ * (J4 * J6 ^ 2 / (J2 * J12))) -
        (J6 ^ 5 / (J3 ^ 2 * J12 ^ 2)) * (-(-q ^ 3)⁻¹ * (J6 ^ 5 / (J3 ^ 2 * J12 ^ 2))) *
          (J3 ^ 2 / J6) * (-q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3)))) *
        (-q ^ 4 * J3 * J4 * J12 / J6 ^ 2) =
        J3 * J4 ^ 3 * J6 ^ 2 / J12 - J1 * J4 * J6 ^ 9 / (J2 * J3 ^ 2 * J12 ^ 3) := by
      field_simp [hqne, h1, h2, h3, h4, h6, h12]; ring
    have hr' : q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3)) * (-q⁻¹ * (J1 * J6 ^ 2 / (J2 * J3))) *
          (J2 ^ 2 * J3 * J12 / (J1 * J4 * J6)) * (-(-q)⁻¹ * (J2 ^ 2 * J3 * J12 / (J1 * J4 * J6))) *
        (-q ^ 4 * J3 * J4 * J12 / J6 ^ 2) =
        q * J2 ^ 2 * J3 * J12 ^ 3 / J4 := by
      field_simp [hqne, h1, h2, h3, h4, h6, h12]
    rw [hl, hr'] at hmul
    linear_combination hmul
  exact halg _ _ _ _ _ _ hJ1 hJ2 hJ3 hJ4 hJ6 hJ12 hr

/-- **Corollary 10.3.14** (`p9:cor:level12`). The four theta identities `(Θ1)`–`(Θ4)` of level 12
for `‖q‖ < 1`. -/
theorem theta_identities_level12 {q : ℂ} (hq : ‖q‖ < 1) :
    (Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2) - Jprod 1 q ^ 3 / Jprod 2 q ^ 2 =
      4 * q * Jprod 3 q * Jprod 12 q ^ 3 / (Jprod 4 q * Jprod 6 q ^ 2)) ∧
    (Jprod 3 q ^ 4 / Jprod 6 q ^ 2 + Jprod 1 q ^ 4 / Jprod 2 q ^ 2 =
      2 * Jprod 1 q ^ 2 * Jprod 4 q * Jprod 6 q ^ 7 /
        (Jprod 2 q ^ 3 * Jprod 3 q ^ 2 * Jprod 12 q ^ 3)) ∧
    (Jprod 3 q ^ 2 * Jprod 6 q / Jprod 12 q +
        2 * q * Jprod 1 q * Jprod 6 q * Jprod 12 q ^ 2 / (Jprod 3 q * Jprod 4 q) =
      Jprod 2 q ^ 7 / (Jprod 1 q ^ 2 * Jprod 4 q ^ 3)) ∧
    (Jprod 3 q * Jprod 4 q ^ 3 * Jprod 6 q ^ 2 / Jprod 12 q =
      Jprod 1 q * Jprod 4 q * Jprod 6 q ^ 9 / (Jprod 2 q * Jprod 3 q ^ 2 * Jprod 12 q ^ 3) +
        q * Jprod 2 q ^ 2 * Jprod 3 q * Jprod 12 q ^ 3 / Jprod 4 q) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hJm0 : ∀ m : ℕ, 1 ≤ m → Jprod m 0 = 1 := fun m hm ↦ by
      simp only [Jprod, zero_pow (by omega : m ≠ 0), qPochhammerInf, zero_mul, sub_zero, tprod_one]
    rw [hJm0 1 le_rfl, hJm0 2 (by omega), hJm0 3 (by omega), hJm0 4 (by omega),
      hJm0 6 (by omega), hJm0 12 (by omega)]
    norm_num
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hT1 := level12_theta1 hqpos hq
    have hT2 := level12_theta2 hqpos hq
    have hT4 := level12_theta4 hqpos hq
    refine ⟨hT1, hT2, ?_, hT4⟩
    -- (Θ3) from (Θ1), (Θ2), and (Θ1) at `-q`
    have hT1neg := level12_theta1 (q := -q) (by rwa [norm_neg]) (by rwa [norm_neg])
    have hJ1_neg := Jprod_one_neg hqpos hq
    have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; positivity
    have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hJ3_neg : Jprod 3 (-q) = Jprod 6 q ^ 3 / (Jprod 3 q * Jprod 12 q) := by
      have h := Jprod_one_neg hq30 hq31
      have h1 : Jprod 1 (-q ^ 3) = Jprod 3 (-q) := by
        simp only [Jprod, pow_one]; rw [show (-q) ^ 3 = -q ^ 3 by ring]
      have h2 : Jprod 2 (q ^ 3) = Jprod 6 q := by
        simp only [Jprod]; rw [show (q ^ 3) ^ 2 = q ^ 6 by ring]
      have h3 : Jprod 1 (q ^ 3) = Jprod 3 q := by simp only [Jprod, pow_one]
      have h4 : Jprod 4 (q ^ 3) = Jprod 12 q := by
        simp only [Jprod]; rw [show (q ^ 3) ^ 4 = q ^ 12 by ring]
      rwa [h1, h2, h3, h4] at h
    have hJeven : ∀ k : ℕ, Jprod (2 * k) (-q) = Jprod (2 * k) q := fun k ↦ by
      simp only [Jprod, pow_mul, neg_sq]
    rw [hJ1_neg, hJ3_neg, hJeven 1, hJeven 2, hJeven 3, hJeven 6] at hT1neg
    have hJ1 : Jprod 1 q ≠ 0 := (j_zeros hqpos hq).2.2.2 1 le_rfl
    have hJ2 : Jprod 2 q ≠ 0 := (j_zeros hqpos hq).2.2.2 2 (by omega)
    have hJ3 : Jprod 3 q ≠ 0 := (j_zeros hqpos hq).2.2.2 3 (by omega)
    have hJ4 : Jprod 4 q ≠ 0 := (j_zeros hqpos hq).2.2.2 4 (by omega)
    have hJ6 : Jprod 6 q ≠ 0 := (j_zeros hqpos hq).2.2.2 6 (by omega)
    have hJ12 : Jprod 12 q ≠ 0 := (j_zeros hqpos hq).2.2.2 12 (by omega)
    have halg3 : ∀ (J1 J2 J3 J4 J6 J12 : ℂ),
        J1 ≠ 0 → J2 ≠ 0 → J3 ≠ 0 → J4 ≠ 0 → J6 ≠ 0 → J12 ≠ 0 →
        J3 ^ 4 / (J1 * J6 ^ 2) - J1 ^ 3 / J2 ^ 2 = 4 * q * J3 * J12 ^ 3 / (J4 * J6 ^ 2) →
        J3 ^ 4 / J6 ^ 2 + J1 ^ 4 / J2 ^ 2 =
          2 * J1 ^ 2 * J4 * J6 ^ 7 / (J2 ^ 3 * J3 ^ 2 * J12 ^ 3) →
        (J6 ^ 3 / (J3 * J12)) ^ 4 / (J2 ^ 3 / (J1 * J4) * J6 ^ 2) -
            (J2 ^ 3 / (J1 * J4)) ^ 3 / J2 ^ 2 =
          4 * -q * (J6 ^ 3 / (J3 * J12)) * J12 ^ 3 / (J4 * J6 ^ 2) →
        J3 ^ 2 * J6 / J12 + 2 * q * J1 * J6 * J12 ^ 2 / (J3 * J4) =
          J2 ^ 7 / (J1 ^ 2 * J4 ^ 3) := by
      intro J1 J2 J3 J4 J6 J12 h1 h2 h3 h4 h6 h12 ht1 ht2 ht1n
      have havg : J3 ^ 2 * J6 / J12 =
          J1 ^ 2 * J4 * J6 ^ 10 / (J2 ^ 3 * J3 ^ 4 * J12 ^ 4) +
            2 * q * J1 * J6 * J12 ^ 2 / (J3 * J4) := by
        have hcomb := congrArg (fun t ↦ t * (J6 ^ 3 / (2 * J3 ^ 2 * J12)))
          (show (J3 ^ 4 / J6 ^ 2 + J1 ^ 4 / J2 ^ 2) +
              J1 * (J3 ^ 4 / (J1 * J6 ^ 2) - J1 ^ 3 / J2 ^ 2) =
              2 * J1 ^ 2 * J4 * J6 ^ 7 / (J2 ^ 3 * J3 ^ 2 * J12 ^ 3) +
                J1 * (4 * q * J3 * J12 ^ 3 / (J4 * J6 ^ 2)) by rw [ht1, ht2])
        have hl : ((J3 ^ 4 / J6 ^ 2 + J1 ^ 4 / J2 ^ 2) +
            J1 * (J3 ^ 4 / (J1 * J6 ^ 2) - J1 ^ 3 / J2 ^ 2)) *
            (J6 ^ 3 / (2 * J3 ^ 2 * J12)) = J3 ^ 2 * J6 / J12 := by
          field_simp [h1, h2, h3, h4, h6, h12]; ring
        have hr' : (2 * J1 ^ 2 * J4 * J6 ^ 7 / (J2 ^ 3 * J3 ^ 2 * J12 ^ 3) +
            J1 * (4 * q * J3 * J12 ^ 3 / (J4 * J6 ^ 2))) *
            (J6 ^ 3 / (2 * J3 ^ 2 * J12)) =
            J1 ^ 2 * J4 * J6 ^ 10 / (J2 ^ 3 * J3 ^ 4 * J12 ^ 4) +
              2 * q * J1 * J6 * J12 ^ 2 / (J3 * J4) := by
          field_simp [h1, h2, h3, h4, h6, h12]; ring
        rwa [hl, hr'] at hcomb
      have hneg_rew :
          J1 ^ 2 * J4 * J6 ^ 10 / (J2 ^ 3 * J3 ^ 4 * J12 ^ 4) +
            4 * q * J1 * J6 * J12 ^ 2 / (J3 * J4) = J2 ^ 7 / (J1 ^ 2 * J4 ^ 3) := by
        have hmul := congrArg (fun t ↦ J1 * t) ht1n
        have hl : J1 * ((J6 ^ 3 / (J3 * J12)) ^ 4 / (J2 ^ 3 / (J1 * J4) * J6 ^ 2) -
            (J2 ^ 3 / (J1 * J4)) ^ 3 / J2 ^ 2) =
          J1 ^ 2 * J4 * J6 ^ 10 / (J2 ^ 3 * J3 ^ 4 * J12 ^ 4) -
            J2 ^ 7 / (J1 ^ 2 * J4 ^ 3) := by
          field_simp [h1, h2, h3, h4, h6, h12]
        have hr' : J1 * (4 * -q * (J6 ^ 3 / (J3 * J12)) * J12 ^ 3 / (J4 * J6 ^ 2)) =
          -(4 * q * J1 * J6 * J12 ^ 2 / (J3 * J4)) := by
          field_simp [h1, h2, h3, h4, h6, h12]
        rw [hl, hr'] at hmul
        linear_combination hmul
      linear_combination havg + hneg_rew
    exact halg3 _ _ _ _ _ _ hJ1 hJ2 hJ3 hJ4 hJ6 hJ12 hT1 hT2 hT1neg

end MockTheta.MockThetaConjectures.Hickerson
