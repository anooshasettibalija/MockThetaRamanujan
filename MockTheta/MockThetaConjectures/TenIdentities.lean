import MockTheta.MockThetaConjectures.TenWatson

/-!
# The ten fifth order identities

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.8 The other eight identities (`p9:lem:kron-dict`, `p9:cor:Krel`,
`p9:lem:prodid`, `p9:lem:R7`, `p9:thm:ten`).

Proves the Kronecker dictionary (`K1`–`K9`), termwise Lambert relations, five product identities
(`R7a`, `R7b`, `Ec`, `Ed`, `Ee`), the `ψ(q²) ± q ψ(q¹⁰)` lemma, and the ten fifth order mock theta
identities.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.kronecker_dictionary` — the Kronecker dictionary.
* `MockTheta.MockThetaConjectures.Hickerson.kronecker_relations` — termwise Lambert relations.
* `MockTheta.MockThetaConjectures.Hickerson.fifth_order_product_identities` — the product identities.
* `MockTheta.MockThetaConjectures.Hickerson.psi_sum_diff` — the `ψ(q²) ± q ψ(q¹⁰)` lemma.
* `MockTheta.MockThetaConjectures.Hickerson.fifth_order_ten_identities` — the ten identities (`p9:thm:ten`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.8.2`, `10.8.9`,
`10.8.10`, `10.8.11`, `10.8.12`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1 chi0 chi1)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Exponent-function product algebra and building blocks -/

/-- Negate all exponents in a `qPochProd` list (for reciprocals and quotients). -/
def qPochNeg (L : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  L.map (fun t ↦ (t.1, t.2.1, -t.2.2))

lemma qPochProd_inv (L : List (ℕ × ℕ × ℤ)) (q : ℂ) :
    (qPochProd L q)⁻¹ = qPochProd (qPochNeg L) q := by
  induction L with
  | nil => simp [qPochProd, qPochNeg]
  | cons t rest ih =>
    simp only [qPochProd, qPochNeg, List.map_cons, List.prod_cons, mul_inv, zpow_neg]
    exact congrArg (_ * ·) ih

lemma qPochProd_div (L₁ L₂ : List (ℕ × ℕ × ℤ)) (q : ℂ) :
    qPochProd L₁ q / qPochProd L₂ q = qPochProd (L₁ ++ qPochNeg L₂) q := by
  rw [div_eq_mul_inv, qPochProd_inv, qPochProd_append]

lemma qPochProd_sq (L : List (ℕ × ℕ × ℤ)) (q : ℂ) :
    qPochProd L q ^ 2 = qPochProd (L ++ L) q := by
  rw [sq, qPochProd_append]

lemma qPochProd_cube (L : List (ℕ × ℕ × ℤ)) (q : ℂ) :
    qPochProd L q ^ 3 = qPochProd (L ++ L ++ L) q := by
  rw [pow_succ, sq, qPochProd_append, qPochProd_append]

/-- `G(q^k)` as a `qPochProd` for `k ≥ 1`. -/
lemma rrG_pow_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    rrG (q ^ k) = qPochProd [(k, 5 * k, -1), (4 * k, 5 * k, -1)] q := by
  have hqk1 : ‖q ^ k‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  rw [rrG_prod hqk1]
  have h4 : (q ^ k) ^ 4 = q ^ (4 * k) := by rw [← pow_mul]; ring_nf
  have h5 : (q ^ k) ^ 5 = q ^ (5 * k) := by rw [← pow_mul]; ring_nf
  rw [h4, h5]
  simp [qPochProd]; ring

/-- `H(q^k)` as a `qPochProd` for `k ≥ 1`. -/
lemma rrH_pow_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    rrH (q ^ k) = qPochProd [(2 * k, 5 * k, -1), (3 * k, 5 * k, -1)] q := by
  have hqk1 : ‖q ^ k‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  rw [rrH_prod hqk1]
  have h2 : (q ^ k) ^ 2 = q ^ (2 * k) := by rw [← pow_mul]; ring_nf
  have h3 : (q ^ k) ^ 3 = q ^ (3 * k) := by rw [← pow_mul]; ring_nf
  have h5 : (q ^ k) ^ 5 = q ^ (5 * k) := by rw [← pow_mul]; ring_nf
  rw [h2, h3, h5]
  simp [qPochProd]; ring

/-- Product formulas for `G(-q)` and `H(-q)` (`p9:eq:GHneg`). -/
lemma rrG_H_neg_prod {q : ℂ} (hq1 : ‖q‖ < 1) :
    rrG (-q) =
      1 / (qPochhammerInf (-q) (q ^ 10) * qPochhammerInf (-(q ^ 9)) (q ^ 10) *
        qPochhammerInf (q ^ 4) (q ^ 10) * qPochhammerInf (q ^ 6) (q ^ 10)) ∧
    rrH (-q) =
      1 / (qPochhammerInf (q ^ 2) (q ^ 10) * qPochhammerInf (q ^ 8) (q ^ 10) *
        qPochhammerInf (-(q ^ 3)) (q ^ 10) * qPochhammerInf (-(q ^ 7)) (q ^ 10)) := by
  have hnq1 : ‖-q‖ < 1 := by rwa [norm_neg]
  have hnq51 : ‖(-q) ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg (-q)) hnq1 (by norm_num)
  have h10 : ((-q) ^ 5) ^ 2 = q ^ 10 := by ring
  constructor
  · rw [rrG_prod hnq1, show (-q) ^ 4 = q ^ 4 by ring]
    have h1 := qPochhammerInf_even_odd (a := -q) hnq51
    have h2 := qPochhammerInf_even_odd (a := q ^ 4) hnq51
    rw [h10, show (-q) ^ 5 * (-q) = q ^ 6 by ring] at h1
    rw [h10, show (-q) ^ 5 * q ^ 4 = -(q ^ 9) by ring] at h2
    rw [h1, h2]; ring
  · rw [rrH_prod hnq1, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -(q ^ 3) by ring]
    have h1 := qPochhammerInf_even_odd (a := q ^ 2) hnq51
    have h2 := qPochhammerInf_even_odd (a := -(q ^ 3)) hnq51
    rw [h10, show (-q) ^ 5 * q ^ 2 = -(q ^ 7) by ring] at h1
    rw [h10, show (-q) ^ 5 * -(q ^ 3) = q ^ 8 by ring] at h2
    rw [h1, h2]; ring

/-- `G(-q)` as a `qPochProd`. -/
lemma rrG_neg_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    rrG (-q) =
      qPochProd [(2, 20, -1), (1, 10, 1), (18, 20, -1), (9, 10, 1), (4, 10, -1), (6, 10, -1)] q := by
  have hexp3 : ∀ {a m : ℕ}, 1 ≤ a → a ≤ m →
      qPochhammerInf (-q ^ a) (q ^ m) =
        qPochhammerInf (q ^ (2 * a)) (q ^ (2 * m)) / qPochhammerInf (q ^ a) (q ^ m) :=
    fun ha ham ↦ (exponent_function_principle hq0 hq1).2.2.1 ha ham
  have h1 : qPochhammerInf (-q) (q ^ 10) =
      qPochhammerInf (q ^ 2) (q ^ 20) / qPochhammerInf q (q ^ 10) := by
    simpa only [pow_one] using hexp3 (a := 1) (m := 10) le_rfl (by omega)
  have h9 : qPochhammerInf (-(q ^ 9)) (q ^ 10) =
      qPochhammerInf (q ^ 18) (q ^ 20) / qPochhammerInf (q ^ 9) (q ^ 10) :=
    hexp3 (a := 9) (m := 10) (by omega) (by omega)
  rw [(rrG_H_neg_prod hq1).1, h1, h9]
  simp only [qPochProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    zpow_one, zpow_neg_one, pow_one, mul_one, one_div, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- `H(-q)` as a `qPochProd`. -/
lemma rrH_neg_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    rrH (-q) =
      qPochProd [(2, 10, -1), (8, 10, -1), (6, 20, -1), (3, 10, 1), (14, 20, -1), (7, 10, 1)] q := by
  have hexp3 : ∀ {a m : ℕ}, 1 ≤ a → a ≤ m →
      qPochhammerInf (-q ^ a) (q ^ m) =
        qPochhammerInf (q ^ (2 * a)) (q ^ (2 * m)) / qPochhammerInf (q ^ a) (q ^ m) :=
    fun ha ham ↦ (exponent_function_principle hq0 hq1).2.2.1 ha ham
  have h3 : qPochhammerInf (-(q ^ 3)) (q ^ 10) =
      qPochhammerInf (q ^ 6) (q ^ 20) / qPochhammerInf (q ^ 3) (q ^ 10) :=
    hexp3 (a := 3) (m := 10) (by omega) (by omega)
  have h7 : qPochhammerInf (-(q ^ 7)) (q ^ 10) =
      qPochhammerInf (q ^ 14) (q ^ 20) / qPochhammerInf (q ^ 7) (q ^ 10) :=
    hexp3 (a := 7) (m := 10) (by omega) (by omega)
  rw [(rrG_H_neg_prod hq1).2, h3, h7]
  simp only [qPochProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    zpow_one, zpow_neg_one, mul_one, one_div, div_eq_mul_inv, mul_inv, inv_inv]
  ring

lemma theta4_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 q = qPochProd [(1, 1, 2), (2, 2, -1)] q := by
  rw [theta4_eq_J hq0 hq1]
  simp [Jprod, qPochProd, div_eq_mul_inv]

lemma theta4_q5_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 (q ^ 5) = qPochProd [(5, 10, 2), (10, 10, 1)] q := by
  rw [theta4_q5 hq0 hq1]
  simp [Jprod, qPochProd]

lemma psiTheta_q2_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psiTheta (q ^ 2) = qPochProd [(4, 4, 2), (2, 2, -1)] q := by
  rw [(psiTheta_q2 hq0 hq1).1]
  simp [Jprod, qPochProd, div_eq_mul_inv]

lemma psiTheta_q10_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psiTheta (q ^ 10) = qPochProd [(20, 20, 2), (10, 10, -1)] q := by
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  rw [psiTheta_eq_J hq100 hq101]
  simp [Jprod, qPochProd, div_eq_mul_inv, show (q ^ 10) ^ 2 = q ^ 20 by ring]

lemma rrA_q2_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) :
    rrA (q ^ 2) =
      qPochProd ([(10, 10, 1), (2, 10, -1), (8, 10, -1), (2, 10, -1), (8, 10, -1)] ++
        qPochNeg [(4, 10, -1), (6, 10, -1)]) q := by
  unfold rrA
  rw [show Jprod 5 (q ^ 2) = Jprod 10 q by simp [Jprod, show (q ^ 2) ^ 5 = q ^ 10 by ring],
    Jprod_eq_qPochProd, rrG_pow_eq_qPochProd hq1 2 (by omega),
    rrH_pow_eq_qPochProd hq1 2 (by omega), qPochProd_sq, qPochProd_append, qPochProd_div]
  rfl

lemma rrD_q2_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) :
    rrD (q ^ 2) =
      qPochProd ([(10, 10, 1), (4, 10, -1), (6, 10, -1), (4, 10, -1), (6, 10, -1)] ++
        qPochNeg [(2, 10, -1), (8, 10, -1)]) q := by
  unfold rrD
  rw [show Jprod 5 (q ^ 2) = Jprod 10 q by simp [Jprod, show (q ^ 2) ^ 5 = q ^ 10 by ring],
    Jprod_eq_qPochProd, rrH_pow_eq_qPochProd hq1 2 (by omega),
    rrG_pow_eq_qPochProd hq1 2 (by omega), qPochProd_sq, qPochProd_append, qPochProd_div]
  rfl

lemma rrX_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) :
    rrX q =
      qPochProd ([(10, 10, 1), (4, 20, -1), (16, 20, -1), (4, 10, -1), (6, 10, -1)] ++
        qPochNeg [(8, 20, -1), (12, 20, -1)]) q := by
  unfold rrX
  rw [Jprod_eq_qPochProd, rrG_pow_eq_qPochProd hq1 4 (by omega),
    rrH_pow_eq_qPochProd hq1 2 (by omega), rrH_pow_eq_qPochProd hq1 4 (by omega),
    qPochProd_append, qPochProd_append, qPochProd_div]
  rfl

lemma rrY_eq_qPochProd {q : ℂ} (hq1 : ‖q‖ < 1) :
    rrY q =
      qPochProd ([(10, 10, 1), (2, 10, -1), (8, 10, -1), (8, 20, -1), (12, 20, -1)] ++
        qPochNeg [(4, 20, -1), (16, 20, -1)]) q := by
  unfold rrY
  rw [Jprod_eq_qPochProd, rrG_pow_eq_qPochProd hq1 2 (by omega),
    rrH_pow_eq_qPochProd hq1 4 (by omega), rrG_pow_eq_qPochProd hq1 4 (by omega),
    qPochProd_append, qPochProd_append, qPochProd_div]
  rfl

/-! ### Row 10.8.9: Nine Lambert series — the Kronecker dictionary (`p9:lem:kron-dict`) -/

/-- Specialisation of `kronecker_bilateral` to `Q = q^m`, `x = sx * q^a`, `y = sy * q^b`
with `sx, sy ∈ {1, -1}` and `0 < a < m`, `0 < b < m`. -/
lemma kronecker_pow_sign {q sx sy : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hsx : ‖sx‖ = 1) (hsy : ‖sy‖ = 1) {m a b : ℕ}
    (ha0 : 1 ≤ a) (ham : a < m) (hb0 : 1 ≤ b) (hbm : b < m) :
    Summable (fun n : ℤ ↦ ‖(sx * q ^ a) ^ n / (1 - (q ^ m) ^ n * (sy * q ^ b))‖) ∧
    (∑' n : ℤ, (sx * q ^ a) ^ n / (1 - (q ^ m) ^ n * (sy * q ^ b))) =
      Jprod m q ^ 3 * j (sx * sy * q ^ (a + b)) (q ^ m) /
        (j (sx * q ^ a) (q ^ m) * j (sy * q ^ b) (q ^ m)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hxq : ‖q ^ m‖ < ‖sx * q ^ a‖ := by
    rw [norm_mul, hsx, one_mul, norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 ham
  have hx1 : ‖sx * q ^ a‖ < 1 := by
    rw [norm_mul, hsx, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hy0 : sy * q ^ b ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero b hqne)
    intro h0; rw [h0, norm_zero] at hsy; norm_num at hsy
  have hyq : ∀ k : ℤ, sy * q ^ b ≠ (q ^ m) ^ k := fun k hk ↦ by
    have hn : ‖sy * q ^ b‖ = ‖(q ^ m) ^ k‖ := congrArg norm hk
    rw [norm_mul, hsy, one_mul, norm_pow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ b,
      ← zpow_natCast ‖q‖ m, ← zpow_mul] at hn
    have heq : (b : ℤ) = (m : ℤ) * k := (zpow_right_strictAnti₀ hq0 hq1).injective hn
    have hpos : 0 < (m : ℤ) * k := by omega
    have hk1 : 1 ≤ k := by nlinarith
    have hge : (m : ℤ) ≤ (m : ℤ) * k := by nlinarith
    omega
  have hk := kronecker_bilateral hqm0 hqm1 hxq hx1 hy0 hyq
  have hJ1 : Jprod 1 (q ^ m) = Jprod m q := by simp [Jprod]
  have hxy : (sx * q ^ a) * (sy * q ^ b) = sx * sy * q ^ (a + b) := by rw [pow_add]; ring
  rw [hJ1, hxy] at hk
  exact hk

/-- **Lemma 10.8.9 (Nine Lambert series — the Kronecker dictionary)** (`p9:lem:kron-dict`).
For `0 < ‖q‖ < 1`, each of the nine bilateral Lambert series `K₁`–`K₉` is absolutely summable
and equals `J₁₀` times the corresponding modular/Rogers–Ramanujan product. -/
theorem kronecker_dictionary {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (Jprod 10 q * (theta4 q * rrG q) = ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))) ∧
    (Jprod 10 q * (theta4 (q ^ 5) * rrG q) = ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) ∧
    (Jprod 10 q * rrX q = ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))) ∧
    (Jprod 10 q * (rrH (-q) * Jbar 1 10 q) = ∑' n : ℤ, (-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2))) ∧
    (Jprod 10 q * rrA (q ^ 2) = ∑' n : ℤ, (q ^ 2) ^ n / (1 - q ^ (10 * n + 2))) ∧
    (Jprod 10 q * (psiTheta (q ^ 10) * rrH (q ^ 4)) =
      ∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (20 * n + 12))) ∧
    (Jprod 10 q * rrD (q ^ 2) = ∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (10 * n + 4))) ∧
    (Jprod 10 q * rrY q = ∑' n : ℤ, (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))) ∧
    (Jprod 10 q * (psiTheta (q ^ 10) * rrG (q ^ 4)) =
      ∑' n : ℤ, (q ^ 8) ^ n / (1 - q ^ (20 * n + 4))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have hzpow : ∀ (m b : ℕ) (n : ℤ), (q ^ m) ^ n * q ^ b = q ^ ((m : ℤ) * n + (b : ℤ)) :=
    fun m b n ↦ by rw [← zpow_natCast q m, ← zpow_mul, ← zpow_natCast q b, ← zpow_add₀ hqne]
  have hzpow_neg : ∀ (m b : ℕ) (n : ℤ),
      1 - (q ^ m) ^ n * (-1 * q ^ b) = 1 + q ^ ((m : ℤ) * n + (b : ℤ)) := fun m b n ↦ by
    rw [neg_one_mul, mul_neg, sub_neg_eq_add, hzpow]
  have hJp : ∀ (c m : ℕ), 1 ≤ c → c < m →
      j (q ^ c) (q ^ m) = qPochProd [(c, m, 1), (m - c, m, 1), (m, m, 1)] q := fun c m hc hcm ↦ by
    have h := J_eq_qPochProd hq0 hq1 (c : ℤ) m (by omega) (by omega)
    simpa only [J, zpow_natCast, Int.toNat_natCast] using h
  have hJbp : ∀ (c m : ℕ), 1 ≤ c → c < m →
      j (-(q ^ c)) (q ^ m) =
        qPochProd [(2 * c, 2 * m, 1), (c, m, -1), (2 * (m - c), 2 * m, 1),
          (m - c, m, -1), (m, m, 1)] q := fun c m hc hcm ↦ by
    have h := Jbar_eq_qPochProd hq0 hq1 (c : ℤ) m (by omega) (by omega)
    simpa only [Jbar, zpow_natCast, Int.toNat_natCast] using h
  have hG1 : rrG q = qPochProd [(1, 5, -1), (4, 5, -1)] q := by
    have h := rrG_pow_eq_qPochProd hq1 1 le_rfl; rwa [pow_one] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- K1: m = 5, x = -q^2, y = -q
    have hk := (kronecker_pow_sign hq0 hq1 hm1 hm1 (m := 5) (a := 2) (b := 1)
      (by omega) (by omega) le_rfl (by omega)).2
    have hsum : (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))) =
        ∑' n : ℤ, (-1 * q ^ 2) ^ n / (1 - (q ^ 5) ^ n * (-1 * q ^ 1)) :=
      tsum_congr fun n ↦ by rw [hzpow_neg 5 1 n, neg_one_mul]; norm_num
    rw [hsum, hk, show (-1 : ℂ) * -1 * q ^ (2 + 1) = q ^ 3 by ring]
    simp only [neg_one_mul]
    rw [Jprod_eq_qPochProd, theta4_eq_qPochProd hq0 hq1, hG1, Jprod_eq_qPochProd,
      hJp 3 5 (by omega) (by omega), hJbp 2 5 (by omega) (by omega), hJbp 1 5 le_rfl (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append,
      qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K2: m = 5, x = -q^2, y = q
    have hk := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 5) (a := 2) (b := 1)
      (by omega) (by omega) le_rfl (by omega)).2
    have hsum : (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) =
        ∑' n : ℤ, (-1 * q ^ 2) ^ n / (1 - (q ^ 5) ^ n * (1 * q ^ 1)) :=
      tsum_congr fun n ↦ by
        simp only [neg_one_mul, one_mul, hzpow 5 1 n, Nat.cast_ofNat, Nat.cast_one]
    rw [hsum, hk, show (-1 : ℂ) * 1 * q ^ (2 + 1) = -(q ^ 3) by ring]
    simp only [neg_one_mul, one_mul]
    rw [Jprod_eq_qPochProd, theta4_q5_eq_qPochProd hq0 hq1, hG1, Jprod_eq_qPochProd,
      hJbp 3 5 (by omega) (by omega), hJbp 2 5 (by omega) (by omega), hJp 1 5 le_rfl (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append,
      qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K3: m = 10, x = -q^2, y = q^2
    have hk := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 10) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))) =
        ∑' n : ℤ, (-1 * q ^ 2) ^ n / (1 - (q ^ 10) ^ n * (1 * q ^ 2)) :=
      tsum_congr fun n ↦ by simp only [neg_one_mul, one_mul, hzpow 10 2 n, Nat.cast_ofNat]
    rw [hsum, hk, show (-1 : ℂ) * 1 * q ^ (2 + 2) = -(q ^ 4) by ring]
    simp only [neg_one_mul, one_mul]
    rw [Jprod_eq_qPochProd, rrX_eq_qPochProd hq1,
      hJbp 4 10 (by omega) (by omega), hJbp 2 10 (by omega) (by omega),
      hJp 2 10 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K4: m = 10, x = -q^7, y = q^2
    have hk := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 10) (a := 7) (b := 2)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2))) =
        ∑' n : ℤ, (-1 * q ^ 7) ^ n / (1 - (q ^ 10) ^ n * (1 * q ^ 2)) :=
      tsum_congr fun n ↦ by simp only [neg_one_mul, one_mul, hzpow 10 2 n, Nat.cast_ofNat]
    rw [hsum, hk, show (-1 : ℂ) * 1 * q ^ (7 + 2) = -(q ^ 9) by ring]
    simp only [neg_one_mul, one_mul]
    rw [Jprod_eq_qPochProd, rrH_neg_eq_qPochProd hq0 hq1, Jbar_eq_qPochProd hq0 hq1 1 10,
      hJbp 9 10 (by omega) (by omega), hJbp 7 10 (by omega) (by omega),
      hJp 2 10 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append,
      qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K5: m = 10, x = q^2, y = q^2
    have hk := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 10) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (q ^ 2) ^ n / (1 - q ^ (10 * n + 2))) =
        ∑' n : ℤ, (1 * q ^ 2) ^ n / (1 - (q ^ 10) ^ n * (1 * q ^ 2)) :=
      tsum_congr fun n ↦ by simp only [one_mul, hzpow 10 2 n, Nat.cast_ofNat]
    rw [hsum, hk, show (1 : ℂ) * 1 * q ^ (2 + 2) = q ^ 4 by ring]
    simp only [one_mul]
    rw [Jprod_eq_qPochProd, rrA_q2_eq_qPochProd hq1,
      hJp 4 10 (by omega) (by omega), hJp 2 10 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K6: m = 20, x = q^4, y = q^12
    have hk := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 20) (a := 4) (b := 12)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (20 * n + 12))) =
        ∑' n : ℤ, (1 * q ^ 4) ^ n / (1 - (q ^ 20) ^ n * (1 * q ^ 12)) :=
      tsum_congr fun n ↦ by simp only [one_mul, hzpow 20 12 n, Nat.cast_ofNat]
    rw [hsum, hk, show (1 : ℂ) * 1 * q ^ (4 + 12) = q ^ 16 by ring]
    simp only [one_mul]
    rw [Jprod_eq_qPochProd, psiTheta_q10_eq_qPochProd hq0 hq1,
      rrH_pow_eq_qPochProd hq1 4 (by omega), Jprod_eq_qPochProd,
      hJp 16 20 (by omega) (by omega), hJp 4 20 (by omega) (by omega),
      hJp 12 20 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append,
      qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K7: m = 10, x = q^4, y = q^4
    have hk := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 10) (a := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (10 * n + 4))) =
        ∑' n : ℤ, (1 * q ^ 4) ^ n / (1 - (q ^ 10) ^ n * (1 * q ^ 4)) :=
      tsum_congr fun n ↦ by simp only [one_mul, hzpow 10 4 n, Nat.cast_ofNat]
    rw [hsum, hk, show (1 : ℂ) * 1 * q ^ (4 + 4) = q ^ 8 by ring]
    simp only [one_mul]
    rw [Jprod_eq_qPochProd, rrD_q2_eq_qPochProd hq1,
      hJp 8 10 (by omega) (by omega), hJp 4 10 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K8: m = 10, x = -q^4, y = q^4
    have hk := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 10) (a := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))) =
        ∑' n : ℤ, (-1 * q ^ 4) ^ n / (1 - (q ^ 10) ^ n * (1 * q ^ 4)) :=
      tsum_congr fun n ↦ by simp only [neg_one_mul, one_mul, hzpow 10 4 n, Nat.cast_ofNat]
    rw [hsum, hk, show (-1 : ℂ) * 1 * q ^ (4 + 4) = -(q ^ 8) by ring]
    simp only [neg_one_mul, one_mul]
    rw [Jprod_eq_qPochProd, rrY_eq_qPochProd hq1,
      hJbp 8 10 (by omega) (by omega), hJbp 4 10 (by omega) (by omega),
      hJp 4 10 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- K9: m = 20, x = q^8, y = q^4
    have hk := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 20) (a := 8) (b := 4)
      (by omega) (by omega) (by omega) (by omega)).2
    have hsum : (∑' n : ℤ, (q ^ 8) ^ n / (1 - q ^ (20 * n + 4))) =
        ∑' n : ℤ, (1 * q ^ 8) ^ n / (1 - (q ^ 20) ^ n * (1 * q ^ 4)) :=
      tsum_congr fun n ↦ by simp only [one_mul, hzpow 20 4 n, Nat.cast_ofNat]
    rw [hsum, hk, show (1 : ℂ) * 1 * q ^ (8 + 4) = q ^ 12 by ring]
    simp only [one_mul]
    rw [Jprod_eq_qPochProd, psiTheta_q10_eq_qPochProd hq0 hq1,
      rrG_pow_eq_qPochProd hq1 4 (by omega), Jprod_eq_qPochProd,
      hJp 12 20 (by omega) (by omega), hJp 8 20 (by omega) (by omega),
      hJp 4 20 (by omega) (by omega),
      qPochProd_cube, qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append,
      qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Row 10.8.10: Termwise Lambert relations (`p9:cor:Krel`) -/

/-- Splitting a `ℤ`-indexed `tsum` into even and odd indices. -/
lemma tsum_int_even_odd {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' k : ℤ, f (2 * k)) + ∑' k : ℤ, f (2 * k + 1) := by
  let e : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s ↦ by
        rcases s with k | k
        · simp [Int.mul_emod_right, Int.mul_ediv_cancel_left k (by norm_num : (2 : ℤ) ≠ 0)]
        · have hmod : (2 * k + 1) % 2 = 1 := by omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [hmod, hdiv]
      right_inv := fun n ↦ by
        by_cases h : n % 2 = 0
        · simp only [h, ↓reduceIte, Sum.elim_inl]; omega
        · simp only [h, ↓reduceIte, Sum.elim_inr]; omega }
  rw [← e.tsum_eq]
  have hs : Summable (fun s : ℤ ⊕ ℤ ↦ f (e s)) := hf.comp_injective e.injective
  rw [(hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)]
  rfl

/-- Helper: `(-x) ^ (2 * k) = x ^ (2 * k)` and `(-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1))` for `k : ℤ`. -/
lemma neg_zpow_even (x : ℂ) (k : ℤ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, neg_sq]

lemma neg_zpow_odd {x : ℂ} (hx : x ≠ 0) (k : ℤ) :
    (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [zpow_add₀ (neg_ne_zero.mpr hx), zpow_add₀ hx, zpow_one, zpow_one, neg_zpow_even]; ring

/-- **Corollary 10.8.10 (Termwise Lambert relations)** (`p9:cor:Krel`). -/
theorem kronecker_relations {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (theta4 q * rrG q + theta4 (q ^ 5) * rrG q = 2 * rrX q) ∧
    (theta4 q * rrG q - theta4 (q ^ 5) * rrG q = -2 * q * rrH (-q) * Jbar 1 10 q) ∧
    (theta4 q * rrG q - rrX q = -q * rrH (-q) * Jbar 1 10 q) ∧
    (rrA (q ^ 2) - rrX q = 2 * q ^ 2 * psiTheta (q ^ 10) * rrH (q ^ 4)) ∧
    (rrD (q ^ 2) + rrY q = 2 * psiTheta (q ^ 10) * rrG (q ^ 4)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hJ10_ne : Jprod 10 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 10 (by omega)
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have hzpow : ∀ (m b : ℕ) (n : ℤ), (q ^ m) ^ n * q ^ b = q ^ ((m : ℤ) * n + (b : ℤ)) :=
    fun m b n ↦ by rw [← zpow_natCast q m, ← zpow_mul, ← zpow_natCast q b, ← zpow_add₀ hqne]
  have hzpow_neg : ∀ (m b : ℕ) (n : ℤ),
      1 - (q ^ m) ^ n * (-1 * q ^ b) = 1 + q ^ ((m : ℤ) * n + (b : ℤ)) := fun m b n ↦ by
    rw [neg_one_mul, mul_neg, sub_neg_eq_add, hzpow]
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9⟩ := kronecker_dictionary hq0 hq1
  have hsum1 : Summable (fun n : ℤ ↦ (-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))) := by
    have h := (kronecker_pow_sign hq0 hq1 hm1 hm1 (m := 5) (a := 2) (b := 1)
      (by omega) (by omega) le_rfl (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    rw [hzpow_neg 5 1 n, neg_one_mul]; norm_num
  have hsum2 : Summable (fun n : ℤ ↦ (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) := by
    have h := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 5) (a := 2) (b := 1)
      (by omega) (by omega) le_rfl (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    simp only [neg_one_mul, one_mul, hzpow 5 1 n, Nat.cast_ofNat, Nat.cast_one]
  have hsum3 : Summable (fun n : ℤ ↦ (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))) := by
    have h := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 10) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    simp only [neg_one_mul, one_mul, hzpow 10 2 n, Nat.cast_ofNat]
  have hsum5 : Summable (fun n : ℤ ↦ (q ^ 2) ^ n / (1 - q ^ (10 * n + 2))) := by
    have h := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 10) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    simp only [one_mul, hzpow 10 2 n, Nat.cast_ofNat]
  have hsum7 : Summable (fun n : ℤ ↦ (q ^ 4) ^ n / (1 - q ^ (10 * n + 4))) := by
    have h := (kronecker_pow_sign hq0 hq1 h1 h1 (m := 10) (a := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    simp only [one_mul, hzpow 10 4 n, Nat.cast_ofNat]
  have hsum8 : Summable (fun n : ℤ ↦ (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))) := by
    have h := (kronecker_pow_sign hq0 hq1 hm1 h1 (m := 10) (a := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)).1.of_norm
    refine h.congr fun n ↦ ?_
    simp only [neg_one_mul, one_mul, hzpow 10 4 n, Nat.cast_ofNat]
  have hden_ne : ∀ n : ℤ, 1 + q ^ (5 * n + 1) ≠ 0 ∧ 1 - q ^ (5 * n + 1) ≠ 0 := by
    intro n
    have hnorm : ‖q ^ (5 * n + 1)‖ ≠ 1 := by
      rw [norm_zpow]
      intro h
      have h0 : (5 * n + 1 : ℤ) = 0 :=
        (zpow_right_strictAnti₀ hq0 hq1).injective (by simpa only [zpow_zero] using h)
      omega
    constructor
    · intro h0; apply hnorm
      have : q ^ (5 * n + 1) = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one]
    · intro h0; apply hnorm
      have : q ^ (5 * n + 1) = 1 := by linear_combination -h0
      rw [this, norm_one]
  have hsq5 : ∀ n : ℤ, (q ^ (5 * n + 1)) ^ 2 = q ^ (10 * n + 2) := fun n ↦ by
    rw [← zpow_natCast (q ^ (5 * n + 1)) 2, ← zpow_mul, Nat.cast_ofNat]; congr 1; ring
  have hrel1 : theta4 q * rrG q + theta4 (q ^ 5) * rrG q = 2 * rrX q := by
    apply mul_left_cancel₀ hJ10_ne
    calc Jprod 10 q * (theta4 q * rrG q + theta4 (q ^ 5) * rrG q)
        = Jprod 10 q * (theta4 q * rrG q) + Jprod 10 q * (theta4 (q ^ 5) * rrG q) := by ring
      _ = ∑' n : ℤ, ((-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1)) +
            (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) := by rw [hK1, hK2, ← hsum1.tsum_add hsum2]
      _ = 2 * ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          have ⟨hd1, hd2⟩ := hden_ne n
          rw [← hsq5 n]
          have halg : ∀ a b : ℂ, 1 + b ≠ 0 → 1 - b ≠ 0 →
              a / (1 + b) + a / (1 - b) = 2 * (a / (1 - b ^ 2)) :=
            fun a b h1 h2 ↦ by
              have h3 : 1 - b ^ 2 = (1 + b) * (1 - b) := by ring
              rw [h3]; field_simp [h1, h2]; ring
          exact halg _ _ hd1 hd2
      _ = Jprod 10 q * (2 * rrX q) := by rw [← hK3]; ring
  have hrel2 : theta4 q * rrG q - theta4 (q ^ 5) * rrG q = -2 * q * rrH (-q) * Jbar 1 10 q := by
    apply mul_left_cancel₀ hJ10_ne
    calc Jprod 10 q * (theta4 q * rrG q - theta4 (q ^ 5) * rrG q)
        = Jprod 10 q * (theta4 q * rrG q) - Jprod 10 q * (theta4 (q ^ 5) * rrG q) := by ring
      _ = ∑' n : ℤ, ((-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1)) -
            (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) := by rw [hK1, hK2, ← hsum1.tsum_sub hsum2]
      _ = -2 * q * ∑' n : ℤ, (-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          have ⟨hd1, hd2⟩ := hden_ne n
          have hnum : (-(q ^ 2)) ^ n * q ^ (5 * n + 1) = q * (-(q ^ 7)) ^ n := by
            have hq5 : q ^ (5 * n + 1) = q * (q ^ 5) ^ n := by
              rw [← zpow_natCast q 5, ← zpow_mul, Nat.cast_ofNat, zpow_add₀ hqne, zpow_one]; ring
            rw [hq5, show (-(q ^ 2)) ^ n * (q * (q ^ 5) ^ n) =
              q * ((-(q ^ 2)) ^ n * (q ^ 5) ^ n) by ring, ← mul_zpow,
              show -(q ^ 2) * q ^ 5 = -(q ^ 7) by ring]
          rw [← hsq5 n]
          have halg : ∀ a b : ℂ, 1 + b ≠ 0 → 1 - b ≠ 0 →
              a / (1 + b) - a / (1 - b) = -2 * (a * b) / (1 - b ^ 2) :=
            fun a b h1 h2 ↦ by
              have h3 : 1 - b ^ 2 = (1 + b) * (1 - b) := by ring
              rw [h3]; field_simp [h1, h2]; ring
          rw [halg _ _ hd1 hd2, hnum]; ring
      _ = Jprod 10 q * (-2 * q * rrH (-q) * Jbar 1 10 q) := by rw [← hK4]; ring
  have hrel3 : theta4 q * rrG q - rrX q = -q * rrH (-q) * Jbar 1 10 q := by
    linear_combination (1 / 2 : ℂ) * (hrel1 + hrel2)
  have hrel4 : rrA (q ^ 2) - rrX q = 2 * q ^ 2 * psiTheta (q ^ 10) * rrH (q ^ 4) := by
    apply mul_left_cancel₀ hJ10_ne
    calc Jprod 10 q * (rrA (q ^ 2) - rrX q)
        = Jprod 10 q * rrA (q ^ 2) - Jprod 10 q * rrX q := by ring
      _ = ∑' n : ℤ, ((q ^ 2) ^ n / (1 - q ^ (10 * n + 2)) -
            (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))) := by rw [hK5, hK3, ← hsum5.tsum_sub hsum3]
      _ = (∑' k : ℤ, ((q ^ 2) ^ (2 * k) / (1 - q ^ (10 * (2 * k) + 2)) -
            (-(q ^ 2)) ^ (2 * k) / (1 - q ^ (10 * (2 * k) + 2)))) +
          (∑' k : ℤ, ((q ^ 2) ^ (2 * k + 1) / (1 - q ^ (10 * (2 * k + 1) + 2)) -
            (-(q ^ 2)) ^ (2 * k + 1) / (1 - q ^ (10 * (2 * k + 1) + 2)))) :=
          tsum_int_even_odd (hsum5.sub hsum3)
      _ = 0 + 2 * q ^ 2 * ∑' k : ℤ, (q ^ 4) ^ k / (1 - q ^ (20 * k + 12)) := by
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [tsum_congr (g := fun _ ↦ 0) fun k ↦ by rw [neg_zpow_even, sub_self], tsum_zero]
          · rw [← tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            rw [neg_zpow_odd (pow_ne_zero 2 hqne) k,
              show 10 * (2 * k + 1) + 2 = 20 * k + 12 by ring,
              zpow_add₀ (pow_ne_zero 2 hqne), zpow_one, zpow_mul, zpow_ofNat,
              show (q ^ 2) ^ 2 = q ^ 4 by ring]
            ring
      _ = Jprod 10 q * (2 * q ^ 2 * psiTheta (q ^ 10) * rrH (q ^ 4)) := by
          rw [zero_add, ← hK6]; ring
  have hrel5 : rrD (q ^ 2) + rrY q = 2 * psiTheta (q ^ 10) * rrG (q ^ 4) := by
    apply mul_left_cancel₀ hJ10_ne
    calc Jprod 10 q * (rrD (q ^ 2) + rrY q)
        = Jprod 10 q * rrD (q ^ 2) + Jprod 10 q * rrY q := by ring
      _ = ∑' n : ℤ, ((q ^ 4) ^ n / (1 - q ^ (10 * n + 4)) +
            (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))) := by rw [hK7, hK8, ← hsum7.tsum_add hsum8]
      _ = (∑' k : ℤ, ((q ^ 4) ^ (2 * k) / (1 - q ^ (10 * (2 * k) + 4)) +
            (-(q ^ 4)) ^ (2 * k) / (1 - q ^ (10 * (2 * k) + 4)))) +
          (∑' k : ℤ, ((q ^ 4) ^ (2 * k + 1) / (1 - q ^ (10 * (2 * k + 1) + 4)) +
            (-(q ^ 4)) ^ (2 * k + 1) / (1 - q ^ (10 * (2 * k + 1) + 4)))) :=
          tsum_int_even_odd (hsum7.add hsum8)
      _ = 2 * (∑' k : ℤ, (q ^ 8) ^ k / (1 - q ^ (20 * k + 4))) + 0 := by
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [← tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            rw [neg_zpow_even, show 10 * (2 * k) + 4 = 20 * k + 4 by ring, zpow_mul, zpow_ofNat,
              show (q ^ 4) ^ 2 = q ^ 8 by ring]
            ring
          · rw [tsum_congr (g := fun _ ↦ 0) fun k ↦ by
              rw [neg_zpow_odd (pow_ne_zero 4 hqne) k]; ring, tsum_zero]
      _ = Jprod 10 q * (2 * psiTheta (q ^ 10) * rrG (q ^ 4)) := by
          rw [add_zero, ← hK9]; ring
  exact ⟨hrel1, hrel2, hrel3, hrel4, hrel5⟩

/-! ### Row 10.8.11: Five product identities (`p9:lem:prodid`) -/

/-- **Lemma 10.8.11 (Five product identities `(R7a)`, `(R7b)`, `(Ec)`, `(Ed)`, `(Ee)`)**
(`p9:lem:prodid`). -/
theorem fifth_order_product_identities {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (psiTheta (q ^ 2) * J 2 20 q * J 6 20 q = psiTheta (q ^ 10) * J 4 20 q * J 8 20 q) ∧
    (psiTheta (q ^ 2) * J 3 10 q = rrH (-q) * J 4 20 q * J 8 20 q / rrH (q ^ 4)) ∧
    (rrH q * rrH (-q) * Jbar 1 10 q = rrG q * rrY q) ∧
    (Jprod 10 q * rrH (q ^ 2) = J 1 10 q * rrG q) ∧
    (rrG (q ^ 4) * J 1 10 q * rrH q / rrH (q ^ 4) = rrG (-q) * Jbar 3 10 q) := by
  have hG1 : rrG q = qPochProd [(1, 5, -1), (4, 5, -1)] q := by
    have h := rrG_pow_eq_qPochProd hq1 1 le_rfl; rwa [pow_one] at h
  have hH1 : rrH q = qPochProd [(2, 5, -1), (3, 5, -1)] q := by
    have h := rrH_pow_eq_qPochProd hq1 1 le_rfl; rwa [pow_one] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (R7a)
    rw [psiTheta_q2_eq_qPochProd hq0 hq1, J_eq_qPochProd hq0 hq1 2 20,
      J_eq_qPochProd hq0 hq1 6 20, psiTheta_q10_eq_qPochProd hq0 hq1,
      J_eq_qPochProd hq0 hq1 4 20, J_eq_qPochProd hq0 hq1 8 20,
      qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (R7b)
    rw [psiTheta_q2_eq_qPochProd hq0 hq1, J_eq_qPochProd hq0 hq1 3 10,
      rrH_neg_eq_qPochProd hq0 hq1, J_eq_qPochProd hq0 hq1 4 20,
      J_eq_qPochProd hq0 hq1 8 20, rrH_pow_eq_qPochProd hq1 4 (by omega),
      qPochProd_append, qPochProd_append, qPochProd_append, qPochProd_div]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (Ec)
    rw [hH1, rrH_neg_eq_qPochProd hq0 hq1, Jbar_eq_qPochProd hq0 hq1 1 10,
      hG1, rrY_eq_qPochProd hq1,
      qPochProd_append, qPochProd_append, qPochProd_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (Ed)
    rw [Jprod_eq_qPochProd, rrH_pow_eq_qPochProd hq1 2 (by omega),
      J_eq_qPochProd hq0 hq1 1 10, hG1,
      qPochProd_append, qPochProd_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- (Ee)
    rw [rrG_pow_eq_qPochProd hq1 4 (by omega), J_eq_qPochProd hq0 hq1 1 10, hH1,
      rrH_pow_eq_qPochProd hq1 4 (by omega), rrG_neg_eq_qPochProd hq0 hq1,
      Jbar_eq_qPochProd hq0 hq1 3 10,
      qPochProd_append, qPochProd_append, qPochProd_div, qPochProd_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Row 10.8.12: `ψ(q²) ± q ψ(q¹⁰)` lemma (`p9:lem:R7`) -/

/-- **Lemma 10.8.12 (`ψ(q²) ± q ψ(q¹⁰)`)** (`p9:lem:R7`). -/
theorem psi_sum_diff {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psiTheta (q ^ 2) + q * psiTheta (q ^ 10) = Jbar 1 10 q * rrH (-q) / rrH (q ^ 4) ∧
    psiTheta (q ^ 2) - q * psiTheta (q ^ 10) = J 1 10 q * rrH q / rrH (q ^ 4) := by
  have hplus : ∀ {w : ℂ}, 0 < ‖w‖ → ‖w‖ < 1 →
      psiTheta (w ^ 2) + w * psiTheta (w ^ 10) = Jbar 1 10 w * rrH (-w) / rrH (w ^ 4) := by
    intro w hw0 hw1
    have hwne : w ≠ 0 := norm_pos_iff.mp hw0
    have hw100 : 0 < ‖w ^ 10‖ := by rw [norm_pow]; exact pow_pos hw0 10
    have hw101 : ‖w ^ 10‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 (by norm_num)
    have hw200 : 0 < ‖w ^ 20‖ := by rw [norm_pow]; exact pow_pos hw0 20
    have hw201 : ‖w ^ 20‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 (by norm_num)
    have hpts := product_to_sum hw100 hw101 (pow_ne_zero 3 hwne) (neg_ne_zero.mpr hwne)
    rw [show (w ^ 10) ^ 2 = w ^ 20 by ring] at hpts
    have hL1 : j (w ^ 3) (w ^ 10) = J 3 10 w := by simp [J, zpow_ofNat]
    have hL2 : j (-w) (w ^ 10) = Jbar 1 10 w := by simp [Jbar, zpow_one]
    have hR1 : j (-(w ^ 3) * -w) (w ^ 20) = J 4 20 w := by
      rw [show -(w ^ 3) * -w = w ^ 4 by ring]; simp [J, zpow_ofNat]
    have hR2 : j (-(w ^ 10) * (w ^ 3)⁻¹ * -w) (w ^ 20) = J 8 20 w := by
      have ha : -(w ^ 10) * (w ^ 3)⁻¹ * -w = w ^ 8 := by field_simp [hwne]
      rw [ha]; simp [J, zpow_ofNat]
    have hR3 : j (-(w ^ 10) * w ^ 3 * -w) (w ^ 20) = J 6 20 w := by
      have ha : -(w ^ 10) * w ^ 3 * -w = w ^ 20 / w ^ 6 := by field_simp [hwne]
      rw [ha, j_symm hw200 (pow_ne_zero 6 hwne)]; simp [J, zpow_ofNat]
    have hR4 : j (-((w ^ 3)⁻¹) * -w) (w ^ 20) = -((w ^ 2)⁻¹) * J 2 20 w := by
      have ha : -((w ^ 3)⁻¹) * -w = w ^ 20 / (w ^ 20 * w ^ 2) := by field_simp [hwne]
      rw [ha, j_symm hw200 (mul_ne_zero (pow_ne_zero 20 hwne) (pow_ne_zero 2 hwne)),
        j_mul_q hw200 hw201 (pow_ne_zero 2 hwne)]
      simp [J, zpow_ofNat]
    rw [hL1, hL2, hR1, hR2, hR3, hR4] at hpts
    have hprod : J 3 10 w * Jbar 1 10 w = J 4 20 w * J 8 20 w + w * J 2 20 w * J 6 20 w := by
      have halg : w ^ 3 * J 6 20 w * (-((w ^ 2)⁻¹) * J 2 20 w) = -(w * J 2 20 w * J 6 20 w) := by
        field_simp [hwne]
      rw [halg] at hpts; linear_combination hpts
    obtain ⟨hR7a, hR7b, _, _, _⟩ := fifth_order_product_identities hw0 hw1
    have hJ4_ne : J 4 20 w ≠ 0 := by
      rw [J_eq_qPochProd hw0 hw1 4 20]
      exact ((exponent_function_principle hw0 hw1).1 (by decide)).1
    have hJ8_ne : J 8 20 w ≠ 0 := by
      rw [J_eq_qPochProd hw0 hw1 8 20]
      exact ((exponent_function_principle hw0 hw1).1 (by decide)).1
    have hmul : (J 4 20 w * J 8 20 w) * (psiTheta (w ^ 2) + w * psiTheta (w ^ 10)) =
        (J 4 20 w * J 8 20 w) * (Jbar 1 10 w * rrH (-w) / rrH (w ^ 4)) := by
      calc (J 4 20 w * J 8 20 w) * (psiTheta (w ^ 2) + w * psiTheta (w ^ 10))
          = psiTheta (w ^ 2) * (J 4 20 w * J 8 20 w) +
              w * (psiTheta (w ^ 10) * J 4 20 w * J 8 20 w) := by ring
        _ = psiTheta (w ^ 2) * (J 4 20 w * J 8 20 w) +
              w * (psiTheta (w ^ 2) * J 2 20 w * J 6 20 w) := by rw [← hR7a]
        _ = psiTheta (w ^ 2) * (J 4 20 w * J 8 20 w + w * J 2 20 w * J 6 20 w) := by ring
        _ = (psiTheta (w ^ 2) * J 3 10 w) * Jbar 1 10 w := by rw [← hprod]; ring
        _ = (rrH (-w) * J 4 20 w * J 8 20 w / rrH (w ^ 4)) * Jbar 1 10 w := by rw [hR7b]
        _ = (J 4 20 w * J 8 20 w) * (Jbar 1 10 w * rrH (-w) / rrH (w ^ 4)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hJ4_ne hJ8_ne) hmul
  refine ⟨hplus hq0 hq1, ?_⟩
  have hneg := hplus (by rwa [norm_neg] : 0 < ‖-q‖) (by rwa [norm_neg] : ‖-q‖ < 1)
  have hJb : Jbar 1 10 (-q) = J 1 10 q := by
    simp only [Jbar, J, zpow_one, show (-q) ^ 10 = q ^ 10 by ring, neg_neg]
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 10 = q ^ 10 by ring, neg_neg, hJb] at hneg
  linear_combination hneg

/-! ### Row 10.8.2: The ten fifth-order mock theta identities (`p9:thm:ten`) -/

private lemma neg_one_zpow_even (k : ℤ) (hk : Even k) : (-1 : ℂ) ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show m + m = 2 * m by ring, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]

private lemma sum_neg_5n2_4n {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (-w) ^ (5 * n ^ 2 + 4 * n)) = Jbar 1 10 w := by
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hw100 : 0 < ‖w ^ 10‖ := by rw [norm_pow]; exact pow_pos hw0 10
  have hw101 : ‖w ^ 10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 (by norm_num)
  have h1 : (∑' n : ℤ, (-1 : ℂ) ^ n * (-w) ^ (5 * n ^ 2 + 4 * n)) =
      ∑' n : ℤ, w ^ (5 * n ^ 2 + 4 * n) := by
    refine tsum_congr fun n ↦ ?_
    have hev : Even (n + (5 * n ^ 2 + 4 * n)) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨10 * k ^ 2 + 5 * k, by ring⟩
      · exact ⟨10 * k ^ 2 + 15 * k + 5, by ring⟩
    rw [show -w = -1 * w by ring, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_even _ hev, one_mul]
  rw [h1, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Jbar, zpow_one, j_jtp hw100 hw101 (neg_ne_zero.mpr hwne)]
  refine tsum_congr fun n ↦ ?_
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h2 := Int.mul_ediv_cancel' hdvd
  have hsign : (-1 : ℂ) ^ n * (-w) ^ n = w ^ n := by
    rw [← mul_zpow]; ring_nf
  calc w ^ (5 * (-n) ^ 2 + 4 * -n)
      = w ^ (10 * (n * (n - 1) / 2) + n) := by congr 1; linarith
    _ = (w ^ 10) ^ (n * (n - 1) / 2) * w ^ n := by
        rw [zpow_add₀ hwne, ← zpow_natCast w 10, ← zpow_mul, Nat.cast_ofNat]
    _ = (-1 : ℂ) ^ n * (w ^ 10) ^ (n * (n - 1) / 2) * (-w) ^ n := by
        rw [← hsign]; ring

private lemma sum_neg_5n2_2n {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (-w) ^ (5 * n ^ 2 + 2 * n)) = Jbar 3 10 w := by
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hw100 : 0 < ‖w ^ 10‖ := by rw [norm_pow]; exact pow_pos hw0 10
  have hw101 : ‖w ^ 10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 (by norm_num)
  have h1 : (∑' n : ℤ, (-1 : ℂ) ^ n * (-w) ^ (5 * n ^ 2 + 2 * n)) =
      ∑' n : ℤ, w ^ (5 * n ^ 2 + 2 * n) := by
    refine tsum_congr fun n ↦ ?_
    have hev : Even (n + (5 * n ^ 2 + 2 * n)) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨10 * k ^ 2 + 3 * k, by ring⟩
      · exact ⟨10 * k ^ 2 + 13 * k + 4, by ring⟩
    rw [show -w = -1 * w by ring, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_even _ hev, one_mul]
  rw [h1, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Jbar, zpow_ofNat, j_jtp hw100 hw101 (neg_ne_zero.mpr (pow_ne_zero 3 hwne))]
  refine tsum_congr fun n ↦ ?_
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h2 := Int.mul_ediv_cancel' hdvd
  have hsign : (-1 : ℂ) ^ n * (-(w ^ 3)) ^ n = w ^ (3 * n) := by
    rw [← mul_zpow, show (-1 : ℂ) * -(w ^ 3) = w ^ 3 by ring, ← zpow_natCast w 3, ← zpow_mul,
      Nat.cast_ofNat]
  calc w ^ (5 * (-n) ^ 2 + 2 * -n)
      = w ^ (10 * (n * (n - 1) / 2) + 3 * n) := by congr 1; linarith
    _ = (w ^ 10) ^ (n * (n - 1) / 2) * w ^ (3 * n) := by
        rw [zpow_add₀ hwne, ← zpow_natCast w 10, ← zpow_mul, Nat.cast_ofNat]
    _ = (-1 : ℂ) ^ n * (w ^ 10) ^ (n * (n - 1) / 2) * (-(w ^ 3)) ^ n := by
        rw [← hsign]; ring

private lemma M5_M10_eq_zero {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    M5 w = 0 ∧ M10 w = 0 := by
  constructor
  · unfold M5
    rw [mock_theta_conjecture_f0 hw0 hw1, theta4_q5 hw0 hw1, rrG_prod hw1]
    simp only [Jprod]; ring
  · unfold M10
    rw [mock_theta_conjecture_f1 hw0 hw1, theta4_q5 hw0 hw1, rrH_prod hw1]
    simp only [Jprod]; ring

/-- The eight reductions `(Ra)`–`(Rh)` of Section 10.8 (`p9:ssec:tenproof`). -/
private lemma eight_reductions {w : ℂ} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) :
    M3 (w ^ 2) = 0 ∧ M2 (w ^ 2) = 0 ∧ M4 (-w) = 0 ∧ M1 (w ^ 2) = 0 ∧
    M8 (w ^ 2) = 0 ∧ M7 (w ^ 2) = 0 ∧ M9 (-w) = 0 ∧ M6 (w ^ 2) = 0 := by
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hw20 : 0 < ‖w ^ 2‖ := by rw [norm_pow]; exact pow_pos hw0 2
  have hw21 : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 two_ne_zero
  obtain ⟨hM5, hM10⟩ := M5_M10_eq_zero hw0 hw1
  obtain ⟨_, _, hW2, hW5, hW3, hW6⟩ := watson_six hw0 hw1
  obtain ⟨hC1, hC2⟩ := watson_corollaries hw0 hw1
  obtain ⟨hKrel1a, hKrel1b, hKrel2a, hKrel2b, hKrel3⟩ := kronecker_relations hw0 hw1
  obtain ⟨_, _, hEc, hEd, hEe⟩ := fifth_order_product_identities hw0 hw1
  obtain ⟨hR7plus, hR7minus⟩ := psi_sum_diff hw0 hw1
  have hG_ne : rrG w ≠ 0 := by
    rw [rrG_prod hw1]
    have h1 : qPochhammerInf w (w ^ 5) ≠ 0 := by
      have h := qPochhammerInf_pow_ne_zero hw1 (a := 1) (m := 5) le_rfl (by omega)
      rwa [pow_one] at h
    have h4 : qPochhammerInf (w ^ 4) (w ^ 5) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hw1 (a := 4) (m := 5) (by omega) (by omega)
    exact div_ne_zero one_ne_zero (mul_ne_zero h1 h4)
  have hH4_ne : rrH (w ^ 4) ≠ 0 := by
    rw [rrH_pow_eq_qPochProd hw1 4 (by omega)]
    exact ((exponent_function_principle hw0 hw1).1 (by decide)).1
  have hR7p_mul : rrH (w ^ 4) * (psiTheta (w ^ 2) + w * psiTheta (w ^ 10)) =
      Jbar 1 10 w * rrH (-w) := by
    rw [hR7plus, mul_div_cancel₀ _ hH4_ne]
  have hR7m_mul : rrH (w ^ 4) * (psiTheta (w ^ 2) - w * psiTheta (w ^ 10)) =
      J 1 10 w * rrH w := by
    rw [hR7minus, mul_div_cancel₀ _ hH4_ne]
  -- (Ra): M5(w) - 2 M3(w²) = 0
  have hRa : M5 w - 2 * M3 (w ^ 2) = 0 := by
    rw [M5, M3_sq]
    linear_combination hW2 - hKrel1a
  have hM3 : M3 (w ^ 2) = 0 := by linear_combination (1 / 2 : ℂ) * (hM5 - hRa)
  -- (Rb): M5(w) + 2 M2(w²) = 0
  have hRb : M5 w + 2 * M2 (w ^ 2) = 0 := by
    rw [M5, M2, show (w ^ 2) ^ 5 = w ^ 10 by ring, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    linear_combination hW3 + hKrel1b + 2 * w * hR7p_mul
  have hM2 : M2 (w ^ 2) = 0 := by linear_combination (1 / 2 : ℂ) * (hRb - hM5)
  -- (Rc): M4(-w) + M3(w²) = 0
  have hRc : M4 (-w) + M3 (w ^ 2) = 0 := by
    rw [M4, M3_sq, show (-w) ^ 2 = w ^ 2 by ring, sum_neg_5n2_4n hw0 hw1]
    linear_combination hC1 + hKrel2a
  have hM4 : M4 (-w) = 0 := by linear_combination hRc - hM3
  -- (Rd): M1(w²) + 3 M3(w²) = 0
  have hRd : M1 (w ^ 2) + 3 * M3 (w ^ 2) = 0 := by
    have hchi0 : chi0 (w ^ 2) = 2 * F0 (w ^ 2) - phi0 (-(w ^ 2)) :=
      MockTheta.FifthOrder.Fifth.chi0_rel hw21
    rw [M1, M3_sq, hchi0]
    linear_combination hW3 - hW2 + 2 * hKrel2a + hKrel2b + 2 * w * hR7p_mul
  have hM1 : M1 (w ^ 2) = 0 := by linear_combination hRd - 3 * hM3
  -- Consequences (Hminus), (Hplus), (Hthe) for the second family
  have hHminus : rrH w * (theta4 w - theta4 (w ^ 5)) = -2 * w * rrY w := by
    apply mul_left_cancel₀ hG_ne
    calc rrG w * (rrH w * (theta4 w - theta4 (w ^ 5)))
        = rrH w * (theta4 w * rrG w - theta4 (w ^ 5) * rrG w) := by ring
      _ = rrH w * (-2 * w * rrH (-w) * Jbar 1 10 w) := by rw [hKrel1b]
      _ = -2 * w * (rrH w * rrH (-w) * Jbar 1 10 w) := by ring
      _ = -2 * w * (rrG w * rrY w) := by rw [hEc]
      _ = rrG w * (-2 * w * rrY w) := by ring
  have hHplus : rrH w * (theta4 w + theta4 (w ^ 5)) =
      2 * rrG (w ^ 4) * (psiTheta (w ^ 2) - w * psiTheta (w ^ 10)) := by
    apply mul_left_cancel₀ (mul_ne_zero hG_ne hH4_ne)
    have hX_mul : rrH (w ^ 4) * rrX w = Jprod 10 w * rrG (w ^ 4) * rrH (w ^ 2) := by
      unfold rrX; rw [mul_div_cancel₀ _ hH4_ne]
    calc (rrG w * rrH (w ^ 4)) * (rrH w * (theta4 w + theta4 (w ^ 5)))
        = rrH w * rrH (w ^ 4) * (theta4 w * rrG w + theta4 (w ^ 5) * rrG w) := by ring
      _ = rrH w * rrH (w ^ 4) * (2 * rrX w) := by rw [hKrel1a]
      _ = 2 * rrH w * (rrH (w ^ 4) * rrX w) := by ring
      _ = 2 * rrH w * (Jprod 10 w * rrG (w ^ 4) * rrH (w ^ 2)) := by rw [hX_mul]
      _ = 2 * rrG (w ^ 4) * rrH w * (Jprod 10 w * rrH (w ^ 2)) := by ring
      _ = 2 * rrG (w ^ 4) * rrH w * (J 1 10 w * rrG w) := by rw [hEd]
      _ = 2 * rrG w * rrG (w ^ 4) * (J 1 10 w * rrH w) := by ring
      _ = 2 * rrG w * rrG (w ^ 4) * (rrH (w ^ 4) * (psiTheta (w ^ 2) - w * psiTheta (w ^ 10))) := by
          rw [← hR7m_mul]
      _ = (rrG w * rrH (w ^ 4)) *
            (2 * rrG (w ^ 4) * (psiTheta (w ^ 2) - w * psiTheta (w ^ 10))) := by ring
  have hHthe1 : theta4 w * rrH w =
      rrG (w ^ 4) * (psiTheta (w ^ 2) - w * psiTheta (w ^ 10)) - w * rrY w := by
    linear_combination (1 / 2 : ℂ) * (hHminus + hHplus)
  have hHthe2 : theta4 w * rrH w = rrG (-w) * Jbar 3 10 w - w * rrY w := by
    rw [hHthe1, hR7minus]
    have hmul : rrG (w ^ 4) * (J 1 10 w * rrH w / rrH (w ^ 4)) =
        rrG (w ^ 4) * J 1 10 w * rrH w / rrH (w ^ 4) := by ring
    rw [hmul, hEe]
  -- (Re): M10(w) + 2 w⁻¹ M8(w²) = 0
  have hRe : M10 w + 2 * w⁻¹ * M8 (w ^ 2) = 0 := by
    rw [M10, M8_sq]
    have hwsq : 2 * w⁻¹ * (w ^ 2 * rrY w) = 2 * w * rrY w := by field_simp [hwne]
    linear_combination hW5 + hHminus + hwsq
  have hM8 : M8 (w ^ 2) = 0 := by
    have h1 : 2 * w⁻¹ * M8 (w ^ 2) = 0 := by linear_combination hRe - hM10
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero hwne))
  -- (Rf): M10(w) + 2 w⁻¹ M7(w²) = 0
  have hRf : M10 w + 2 * w⁻¹ * M7 (w ^ 2) = 0 := by
    rw [M10, M7, show (w ^ 2) ^ 5 = w ^ 10 by ring, show (w ^ 2) ^ 2 = w ^ 4 by ring]
    have hwsq1 : 2 * w⁻¹ * (w ^ 2 * F1 (w ^ 2)) = 2 * w * F1 (w ^ 2) := by field_simp [hwne]
    have hwsq2 : 2 * w⁻¹ * (w ^ 2 * psiTheta (w ^ 10) * rrG (w ^ 4)) =
        2 * w * psiTheta (w ^ 10) * rrG (w ^ 4) := by field_simp [hwne]
    linear_combination hW6 - hHplus + hwsq1 - hwsq2
  have hM7 : M7 (w ^ 2) = 0 := by
    have h1 : 2 * w⁻¹ * M7 (w ^ 2) = 0 := by linear_combination hRf - hM10
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero hwne))
  -- (Rg): M9(-w) + w⁻¹ M8(w²) = 0
  have hRg : M9 (-w) + w⁻¹ * M8 (w ^ 2) = 0 := by
    rw [M9, M8_sq, show (-w) ^ 2 = w ^ 2 by ring, inv_neg, sum_neg_5n2_2n hw0 hw1]
    have hwsq : w⁻¹ * (w ^ 2 * rrY w) = w * rrY w := by field_simp [hwne]
    linear_combination hC2 + hHthe2 + hwsq
  have hM9 : M9 (-w) = 0 := by linear_combination hRg - w⁻¹ * hM8
  -- (Rh): M6(w²) - 3 M8(w²) = 0
  have hRh : M6 (w ^ 2) - 3 * M8 (w ^ 2) = 0 := by
    have hchi1 : chi1 (w ^ 2) = 2 * F1 (w ^ 2) + (w ^ 2)⁻¹ * phi1 (-(w ^ 2)) :=
      MockTheta.FifthOrder.Fifth.chi1_rel hw20 hw21
    rw [M6, M8_sq, hchi1]
    have h1 : w ^ 2 * (2 * F1 (w ^ 2) + (w ^ 2)⁻¹ * phi1 (-(w ^ 2))) =
        2 * w ^ 2 * F1 (w ^ 2) + phi1 (-(w ^ 2)) := by field_simp [hwne]
    have hW5_mul : w * (f1 w - theta4 w * rrH w) = -2 * phi1 (-(w ^ 2)) := by
      rw [hW5]; field_simp [hwne]
    rw [h1]
    linear_combination w * hW6 - hW5_mul - 2 * w * hHthe1 - w ^ 2 * hKrel3
  have hM6 : M6 (w ^ 2) = 0 := by linear_combination hRh + 3 * hM8
  exact ⟨hM3, hM2, hM4, hM1, hM8, hM7, hM9, hM6⟩

/-- **Theorem 10.8.2 (The ten fifth-order mock theta identities)** (`p9:thm:ten`,
Andrews–Garvan 1989 / Hickerson 1988). For every `q : ℂ` with `0 < ‖q‖ < 1`, all ten
expressions `M₁(q), …, M₁₀(q)` vanish identically. -/
theorem fifth_order_ten_identities {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    M1 q = 0 ∧ M2 q = 0 ∧ M3 q = 0 ∧ M4 q = 0 ∧ M5 q = 0 ∧
    M6 q = 0 ∧ M7 q = 0 ∧ M8 q = 0 ∧ M9 q = 0 ∧ M10 q = 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  let s : ℂ := Complex.exp (Complex.log q / 2)
  have hs_sq : s ^ 2 = q := by
    simp only [s, sq, ← Complex.exp_add, add_halves, Complex.exp_log hqne]
  have hs_norm_sq : ‖s‖ ^ 2 = ‖q‖ := by rw [← norm_pow, hs_sq]
  have hs0 : 0 < ‖s‖ := by
    by_contra h
    have h0 : ‖s‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg s)
    rw [h0, zero_pow two_ne_zero] at hs_norm_sq
    linarith
  have hs1 : ‖s‖ < 1 := by
    by_contra h
    have hge : 1 ≤ ‖s‖ := not_lt.mp h
    have hsq : 1 ≤ ‖s‖ ^ 2 := by nlinarith
    linarith
  obtain ⟨hM5, hM10⟩ := M5_M10_eq_zero hq0 hq1
  obtain ⟨hM3, hM2, _, hM1, hM8, hM7, _, hM6⟩ := eight_reductions hs0 hs1
  rw [hs_sq] at hM1 hM2 hM3 hM6 hM7 hM8
  have hnq0 : 0 < ‖-q‖ := by rwa [norm_neg]
  have hnq1 : ‖-q‖ < 1 := by rwa [norm_neg]
  obtain ⟨_, _, hM4, _, _, _, hM9, _⟩ := eight_reductions hnq0 hnq1
  rw [neg_neg] at hM4 hM9
  exact ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10⟩

end MockTheta.MockThetaConjectures.Hickerson
