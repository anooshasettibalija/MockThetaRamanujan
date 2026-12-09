import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.SeventhData
import MockTheta.SeventhOrder.Defs
import MockTheta.SeventhOrder.Bailey

/-!
# From Eulerian series to Hecke-type double sums

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.3 From Eulerian series to Hecke-type double sums.

Single-sum closed forms for `(q)_∞ ℱ_j(q)`, the quadratic exponent `ℰ(r, s)` and the cone sums
`D_λ(q) = (∑_{r, s ≥ 0} - ∑_{r, s < 0}) (-1)^{r+s} q^{ℰ(r, s) + λ(r + s)}`, the cone reindexing via
`T_n`, `T'_n`, and the Andrews–Hickerson Hecke-type double sums for `ℱ₀`, `ℱ₁`, `ℱ₂`.

## Main declarations
* `MockTheta.SeventhOrder.qinf_F_single` — Theorem `p4:thm:single` (eqs. `p4:eq:s0`–`p4:eq:s2`).
* `MockTheta.SeventhOrder.heckeExp`, `MockTheta.SeventhOrder.heckeSum` — Definition `p4:def:conesum`.
* `MockTheta.SeventhOrder.cone_reindex` — Lemma `p4:lem:cone`.
* `MockTheta.SeventhOrder.hecke_F0`, `MockTheta.SeventhOrder.hecke_F1`, `MockTheta.SeventhOrder.hecke_F2` — Theorem
  `p4:thm:hecke`: `(q)_∞ ℱ₀ = D₀`, `(q)_∞ ℱ₁ = q D₂`, `(q)_∞ ℱ₂ = D₁`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.3.1`, `5.3.2`, `5.3.3`,
`5.3.4`.
-/

namespace MockTheta.SeventhOrder

open MockTheta.BaileyChain (qPochhammerInf)

/-! ### Row 5.3.1: Single-sum closed forms (`p4:thm:single`) -/

private theorem nat_succ_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

private theorem norm_Tpoly_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖Tpoly q n‖ ≤ (2 : ℝ) ^ n := by
  unfold Tpoly
  calc
    ‖∑ m ∈ Finset.range (n + 1), q ^ (m * (n - m))‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖q ^ (m * (n - m))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
    _ = (n + 1 : ℝ) := by simp
    _ ≤ (2 : ℝ) ^ n := nat_succ_le_two_pow n

private theorem norm_Tpoly'_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖Tpoly' q n‖ ≤ (2 : ℝ) ^ n := by
  unfold Tpoly'
  calc
    ‖∑ m ∈ Finset.Ioo 0 n, q ^ (m * (n - m))‖
      ≤ ∑ m ∈ Finset.Ioo 0 n, ‖q ^ (m * (n - m))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Ioo 0 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
    _ ≤ ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ zero_le_one)
        rw [Finset.mem_Ioo] at hm
        exact Finset.mem_range.mpr (by omega)
    _ = (n + 1 : ℝ) := by simp
    _ ≤ (2 : ℝ) ^ n := nat_succ_le_two_pow n

private theorem one_sub_pow_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 - q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q‖ ^ k = 1 := by rw [← norm_pow, (sub_eq_zero.mp h).symm, norm_one]
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq hk.ne'
  linarith

/-- **Theorem 5.3.1** (`p4:thm:single`, eqs. `p4:eq:s0`–`p4:eq:s2`). Single-sum closed forms
for `(q)_∞ ℱ₀(q)`, `(q)_∞ ℱ₁(q)`, and `(q)_∞ ℱ₂(q)` on `‖q‖ < 1`. -/
theorem qinf_F_single {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * F0 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (q ^ (n ^ 2 + (n + 1).choose 2) * Tpoly q n -
          q ^ (n ^ 2 + n.choose 2) * Tpoly' q n) ∧
    qPochhammerInf q q * F1 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) * (1 - q ^ (2 * n + 2)) * Tpoly q n ∧
    qPochhammerInf q q * F2 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        q ^ (n ^ 2 + n + (n + 1).choose 2) *
          (Tpoly q n + if n = 0 then 0 else q ^ n * Tpoly q (n - 1)) := by
  obtain ⟨_, _, _, hF0, hF1, hF2, _, _, _⟩ := F_eulerian.1 hq
  have h1q : 1 - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero_of_norm_lt_one hq (k := 1) (by omega)
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (k := 2) (by omega)
  have hqinf_ne : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq
  have hq2inf_ne : qPochhammerInf (q ^ 1 * q) q ≠ 0 := by
    apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖q ^ 1 * q * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
    have hlt : ‖q‖ ^ (1 + 1 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hq3inf_ne : qPochhammerInf (q ^ 2 * q) q ≠ 0 := by
    apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖q ^ 2 * q * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
    have hlt : ‖q‖ ^ (3 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Step 1: (q)_∞ F0(q)
    have hbp0 : MockTheta.BaileyChain.BaileyPair (q ^ 0) q (alpha0 q) (betaFlat q) := by
      rw [pow_zero]; exact (baileyPair_F0 hq).2
    have hgr0 : ∃ C R : ℝ, ∀ n : ℕ, ‖alpha0 q n‖ ≤ C * R ^ n := by
      refine ⟨2, 2, fun n ↦ ?_⟩
      unfold alpha0
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc
        ‖q ^ ((n + 1).choose 2) * Tpoly q n - q ^ (n.choose 2) * Tpoly' q n‖
          ≤ ‖q ^ ((n + 1).choose 2) * Tpoly q n‖ + ‖q ^ (n.choose 2) * Tpoly' q n‖ :=
              norm_sub_le _ _
        _ = ‖q‖ ^ ((n + 1).choose 2) * ‖Tpoly q n‖ + ‖q‖ ^ (n.choose 2) * ‖Tpoly' q n‖ := by
              rw [norm_mul, norm_mul, norm_pow, norm_pow]
        _ ≤ 1 * (2 : ℝ) ^ n + 1 * (2 : ℝ) ^ n :=
              add_le_add
                (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) (norm_Tpoly_le hq n)
                  (norm_nonneg _) zero_le_one)
                (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) (norm_Tpoly'_le hq n)
                  (norm_nonneg _) zero_le_one)
        _ = 2 * (2 : ℝ) ^ n := by ring
    have hbl := bailey_limit hq (j := 0) (by omega) hbp0 hgr0
    simp only [pow_zero, one_pow, one_mul] at hbl
    rw [hF0, hbl, ← mul_assoc, mul_one_div_cancel hqinf_ne, one_mul]
    refine tsum_congr fun n ↦ ?_
    unfold alpha0
    rw [pow_add, pow_add]; ring
  · -- Step 2: (q)_∞ F1(q)
    have hbp1 : MockTheta.BaileyChain.BaileyPair (q ^ 2) q
        (fun n ↦ alpha1 q n / ((1 - q) * (1 - q ^ 2))) (betaSharp q) :=
      (baileyPair_F1 hq).2
    have hgr1 : ∃ C R : ℝ, ∀ n : ℕ, ‖alpha1 q n / ((1 - q) * (1 - q ^ 2))‖ ≤ C * R ^ n := by
      refine ⟨2 / ‖(1 - q) * (1 - q ^ 2)‖, 2, fun n ↦ ?_⟩
      rw [norm_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      unfold alpha1
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have h12 : ‖1 - q ^ (2 * n + 2)‖ ≤ 2 := by
        have hle : ‖q‖ ^ (2 * n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        calc
          ‖(1 : ℂ) - q ^ (2 * n + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * n + 2)‖ := norm_sub_le _ _
          _ = 1 + ‖q‖ ^ (2 * n + 2) := by rw [norm_one, norm_pow]
          _ ≤ 2 := by linarith
      calc
        ‖q‖ ^ ((n + 1).choose 2) * ‖1 - q ^ (2 * n + 2)‖ * ‖Tpoly q n‖
          ≤ 1 * 2 * (2 : ℝ) ^ n :=
              mul_le_mul
                (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) h12 (norm_nonneg _) zero_le_one)
                (norm_Tpoly_le hq n) (norm_nonneg _) (by norm_num)
        _ = 2 * (2 : ℝ) ^ n := by ring
    have hbl := bailey_limit hq (j := 2) (by omega) hbp1 hgr1
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split q hq 2
    have hpoch2 : MockTheta.BaileyChain.qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      simp [MockTheta.BaileyChain.qPochhammer, Finset.prod_range_succ, pow_two]
    have harg : q * q ^ 2 = q ^ 2 * q := mul_comm _ _
    rw [hpoch2, harg] at hsp
    rw [hF1, hbl]
    have hcancel : qPochhammerInf q q * q * (1 / qPochhammerInf (q ^ 2 * q) q) =
        q * ((1 - q) * (1 - q ^ 2)) := by
      rw [hsp, mul_right_comm ((1 - q) * (1 - q ^ 2)), mul_assoc,
        mul_one_div_cancel hq3inf_ne, mul_one, mul_comm]
    rw [← mul_assoc, ← mul_assoc, hcancel, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    unfold alpha1
    have hden : (1 - q) * (1 - q ^ 2) ≠ 0 := mul_ne_zero h1q h1q2
    have hpow : q * (q ^ 2) ^ n * q ^ (n ^ 2) * q ^ ((n + 1).choose 2) =
        q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) := by
      rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
      congr 1; ring
    field_simp [hden]
    linear_combination (-1 : ℂ) ^ n * (1 - q ^ (2 * n + 2)) * Tpoly q n * hpow
  · -- Step 3: (q)_∞ F2(q)
    have hbp2 :
        MockTheta.BaileyChain.BaileyPair (q ^ 1) q (fun n ↦ alpha2 q n / (1 - q)) (betaSharp q) := by
      rw [pow_one]; exact (baileyPair_F2 hq).2
    have hgr2 : ∃ C R : ℝ, ∀ n : ℕ, ‖alpha2 q n / (1 - q)‖ ≤ C * R ^ n := by
      refine ⟨2 / ‖1 - q‖, 2, fun n ↦ ?_⟩
      rw [norm_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      cases n with
      | zero =>
        simp [alpha2, Tpoly]
      | succ r =>
        simp only [alpha2]
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        have hsum : ‖Tpoly q (r + 1) + q ^ (r + 1) * Tpoly q r‖ ≤ 2 * (2 : ℝ) ^ (r + 1) := by
          calc
            ‖Tpoly q (r + 1) + q ^ (r + 1) * Tpoly q r‖
              ≤ ‖Tpoly q (r + 1)‖ + ‖q ^ (r + 1) * Tpoly q r‖ := norm_add_le _ _
            _ = ‖Tpoly q (r + 1)‖ + ‖q‖ ^ (r + 1) * ‖Tpoly q r‖ := by rw [norm_mul, norm_pow]
            _ ≤ (2 : ℝ) ^ (r + 1) + 1 * (2 : ℝ) ^ r :=
                  add_le_add (norm_Tpoly_le hq (r + 1))
                    (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) (norm_Tpoly_le hq r)
                      (norm_nonneg _) zero_le_one)
            _ ≤ 2 * (2 : ℝ) ^ (r + 1) := by
                  rw [pow_succ]
                  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
                  linarith
        calc
          ‖q‖ ^ ((r + 2).choose 2) * ‖Tpoly q (r + 1) + q ^ (r + 1) * Tpoly q r‖
            ≤ 1 * (2 * (2 : ℝ) ^ (r + 1)) :=
                mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) hsum (norm_nonneg _) zero_le_one
          _ = 2 * (2 : ℝ) ^ (r + 1) := one_mul _
    have hbl := bailey_limit hq (j := 1) (by omega) hbp2 hgr2
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split q hq 1
    have hpoch1 : MockTheta.BaileyChain.qPochhammer q q 1 = 1 - q := by
      simp [MockTheta.BaileyChain.qPochhammer]
    rw [hpoch1, show q * q ^ 1 = q ^ 1 * q by ring] at hsp
    simp only [pow_one] at hbl hsp ⊢
    rw [hF2, hbl, ← mul_assoc]
    have hcancel : qPochhammerInf q q * (1 / qPochhammerInf (q * q) q) = 1 - q := by
      rw [hsp, mul_assoc, mul_one_div_cancel (by simpa only [pow_one] using hq2inf_ne), mul_one]
    rw [hcancel, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    cases n with
    | zero =>
      simp only [alpha2, pow_zero, one_mul, zero_add, ite_true, add_zero]
      have h0 : 0 ^ 2 + Nat.choose 1 2 = 0 := by decide
      rw [h0, pow_zero, one_mul, show (0 : ℕ) ^ 2 = 0 by norm_num, pow_zero, one_mul,
        mul_div_cancel₀ _ h1q]
    | succ r =>
      simp only [alpha2, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hpow : q ^ (r + 1) * q ^ ((r + 1) ^ 2) * q ^ ((r + 2).choose 2) =
          q ^ ((r + 1) ^ 2 + (r + 1) + (r + 1 + 1).choose 2) := by
        rw [← pow_add, ← pow_add]
        congr 1; ring
      field_simp [h1q]
      linear_combination
        (-1 : ℂ) ^ (r + 1) * (Tpoly q (r + 1) + q ^ (r + 1) * Tpoly q r) * hpow

/-! ### Row 5.3.2: The quadratic form and the cone sums (`p4:def:conesum`) -/

/-- Pentagonal number `P(k) = k(3k + 1)/2` (`p4:def:conesum`). -/
def pentagonalP (k : ℤ) : ℤ :=
  k * (3 * k + 1) / 2

/-- Hecke quadratic exponent `ℰ(r, s) = P(r) + P(s) + 4 r s` (`p4:def:conesum`). -/
def heckeExp (r s : ℤ) : ℤ :=
  pentagonalP r + pentagonalP s + 4 * r * s

/-- **Definition 5.3.2** (`p4:def:conesum`). Cone sum
`D_λ(q) = (∑_{r, s ≥ 0} - ∑_{r, s < 0}) (-1)^{r+s} q^{ℰ(r, s) + λ(r + s)}` for `λ : ℤ`. -/
noncomputable def heckeSum (q : ℂ) (lam : ℤ) : ℂ :=
  (∑' p : ℕ × ℕ,
    (-1 : ℂ) ^ (p.1 + p.2) *
      q ^ (heckeExp (p.1 : ℤ) (p.2 : ℤ) + lam * ((p.1 : ℤ) + (p.2 : ℤ)))) -
  (∑' p : ℕ × ℕ,
    (-1 : ℂ) ^ (p.1 + p.2) *
      q ^ (heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
        lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ))))

/-! ### Row 5.3.3: Cone coordinates (`p4:lem:cone`) -/

private theorem two_dvd_mul_three_add_one (k : ℤ) : 2 ∣ k * (3 * k + 1) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (3 * (m + m) + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩

private theorem heckeExp_eq (r s : ℤ) :
    heckeExp r s = (3 * (r + s) ^ 2 + (r + s)) / 2 + r * s := by
  unfold heckeExp pentagonalP
  obtain ⟨a, ha⟩ := two_dvd_mul_three_add_one r
  obtain ⟨b, hb⟩ := two_dvd_mul_three_add_one s
  have hc_dvd : 2 ∣ 3 * (r + s) ^ 2 + (r + s) := by
    have heq : 3 * (r + s) ^ 2 + (r + s) = (r + s) * (3 * (r + s) + 1) := by ring
    rw [heq]
    exact two_dvd_mul_three_add_one (r + s)
  obtain ⟨c, hc⟩ := hc_dvd
  rw [ha, hb, hc]
  have h1 : 2 * a / 2 = a := Int.mul_ediv_cancel_left a (by norm_num)
  have h2 : 2 * b / 2 = b := Int.mul_ediv_cancel_left b (by norm_num)
  have h3 : 2 * c / 2 = c := Int.mul_ediv_cancel_left c (by norm_num)
  rw [h1, h2, h3]
  have hsum : 2 * (a + b + 4 * r * s) = 2 * (c + r * s) := by
    have hha : 2 * a = r * (3 * r + 1) := ha.symm
    have hhb : 2 * b = s * (3 * s + 1) := hb.symm
    have hhc : 2 * c = 3 * (r + s) ^ 2 + (r + s) := hc.symm
    linarith [show r * (3 * r + 1) + s * (3 * s + 1) + 8 * r * s =
      3 * (r + s) ^ 2 + (r + s) + 2 * (r * s) by ring]
  omega

private theorem summable_sigma_fin_of_zpow_bound {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (C D : ℕ) {g : (Σ n : ℕ, Fin (n + 1)) → ℂ} {E : (Σ n : ℕ, Fin (n + 1)) → ℤ}
    (hnorm : ∀ s, ‖g s‖ = ‖q‖ ^ E s)
    (hE : ∀ s, (s.1 : ℤ) ^ 2 - (C : ℤ) * (s.1 : ℤ) - (D : ℤ) ≤ E s) :
    Summable g := by
  have ht : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht) (1 / 4) (by norm_num)
  have hqM : ‖q‖ ^ M ≤ 1 / 4 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) M)] at h1
    exact h1.le
  let K : ℕ := C + D + M + 1
  have houter : Summable (fun n : ℕ ↦ ∑' m : Fin (n + 1), ‖g ⟨n, m⟩‖) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective K))
    rw [tsum_fintype]
    have hterm : ∀ m : Fin (n + K + 1), ‖g ⟨n + K, m⟩‖ ≤ (1 / 4 : ℝ) ^ (n + K) := by
      intro m
      rw [hnorm ⟨n + K, m⟩]
      have hle : ((M * (n + K) : ℕ) : ℤ) ≤ E ⟨n + K, m⟩ := by
        have h1 := hE ⟨n + K, m⟩
        dsimp only at h1
        have h2 : (M : ℤ) * ((n + K : ℕ) : ℤ) ≤
            ((n + K : ℕ) : ℤ) ^ 2 - (C : ℤ) * ((n + K : ℕ) : ℤ) - (D : ℤ) := by
          have hK : (C : ℤ) + (D : ℤ) + (M : ℤ) + 1 ≤ ((n + K : ℕ) : ℤ) := by
            simp only [K]; push_cast; omega
          nlinarith
        rw [Nat.cast_mul]
        exact h2.trans h1
      calc
        ‖q‖ ^ E ⟨n + K, m⟩ ≤ ‖q‖ ^ ((M * (n + K) : ℕ) : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hle
        _ = (‖q‖ ^ M) ^ (n + K) := by rw [zpow_natCast, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ (n + K) := pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) M) hqM _
    calc
      ∑ m : Fin (n + K + 1), ‖g ⟨n + K, m⟩‖
        ≤ ∑ _m : Fin (n + K + 1), (1 / 4 : ℝ) ^ (n + K) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ((n + K + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + K) := by simp
      _ ≤ (2 : ℝ) ^ (n + K) * (1 / 4 : ℝ) ^ (n + K) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa only [Nat.cast_add, Nat.cast_one] using nat_succ_le_two_pow (n + K)
      _ = (1 / 2 : ℝ) ^ (n + K) := by rw [← mul_pow]; norm_num
  refine Summable.of_norm ?_
  exact (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, houter⟩

/-- **Lemma 5.3.3** (`p4:lem:cone`). Writing `u = r + s`, `ℰ(r, s) = (3 u^2 + u)/2 + r s`,
and for `0 < ‖q‖ < 1` and `λ : ℤ`, `D_λ` reindexes via `T_n` and `T'_n`. -/
theorem cone_reindex :
    (∀ r s : ℤ, heckeExp r s = (3 * (r + s) ^ 2 + (r + s)) / 2 + r * s) ∧
    (∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ lam : ℤ,
      heckeSum q lam =
        (∑' n : ℕ,
          (-1 : ℂ) ^ n * q ^ ((3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + lam * (n : ℤ)) *
            Tpoly q n) -
        (∑' n : ℕ,
          (-1 : ℂ) ^ (n + 2) *
            q ^ ((3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 -
              lam * ((n + 2 : ℕ) : ℤ)) *
            Tpoly' q (n + 2))) := by
  refine ⟨heckeExp_eq, fun {q} hq0 hq1 lam ↦ ?_⟩
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by
        dsimp only
        have h1 : m + (n - m) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨r, s⟩ ↦ by simp }
  unfold heckeSum
  refine congrArg₂ (· - ·) ?_ ?_
  · -- Positive cone
    let f1 : ℕ × ℕ → ℂ := fun p ↦
      (-1 : ℂ) ^ (p.1 + p.2) *
        q ^ (heckeExp (p.1 : ℤ) (p.2 : ℤ) + lam * ((p.1 : ℤ) + (p.2 : ℤ)))
    have hsum1 : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f1 (e s)) := by
      refine summable_sigma_fin_of_zpow_bound hq0 hq1 lam.natAbs 0
        (E := fun s ↦ heckeExp ((e s).1 : ℤ) ((e s).2 : ℤ) +
          lam * (((e s).1 : ℤ) + ((e s).2 : ℤ)))
        (fun s ↦ ?_) (fun s ↦ ?_)
      · simp only [f1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
      · rcases s with ⟨n, ⟨m, hm⟩⟩
        have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
        have hadd : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by
          have : m + (n - m) = n := Nat.add_sub_cancel' hmn
          exact_mod_cast this
        simp only [e, Equiv.coe_fn_mk, Nat.cast_zero, sub_zero]
        rw [heckeExp_eq, hadd]
        have h3 : (n : ℤ) ^ 2 ≤ (3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 := by
          have : 2 * (n : ℤ) ^ 2 ≤ 3 * (n : ℤ) ^ 2 + (n : ℤ) := by nlinarith
          omega
        have hprod : (0 : ℤ) ≤ (m : ℤ) * ((n - m : ℕ) : ℤ) := by positivity
        have hlam : -(lam.natAbs : ℤ) * (n : ℤ) ≤ lam * (n : ℤ) := by
          have h1 : -(lam.natAbs : ℤ) ≤ lam := by
            have := neg_abs_le lam
            rwa [← Int.natCast_natAbs] at this
          nlinarith
        linarith
    rw [← e.tsum_eq f1, hsum1.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f1 (m, n - m)), Tpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have haddN : m + (n - m) = n := Nat.add_sub_cancel' hmn
    have haddZ : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast haddN
    simp only [f1]
    rw [haddN, heckeExp_eq, haddZ]
    have hexp :
        (3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + (m : ℤ) * ((n - m : ℕ) : ℤ) + lam * (n : ℤ) =
          ((3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + lam * (n : ℤ)) + ((m * (n - m) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_add₀ hq_ne, zpow_natCast]; ring
  · -- Negative cone
    let f2 : ℕ × ℕ → ℂ := fun p ↦
      (-1 : ℂ) ^ (p.1 + p.2) *
        q ^ (heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
          lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ)))
    have hsum2 : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f2 (e s)) := by
      refine summable_sigma_fin_of_zpow_bound hq0 hq1 lam.natAbs (2 * lam.natAbs)
        (E := fun s ↦ heckeExp (-(((e s).1 + 1 : ℕ) : ℤ)) (-(((e s).2 + 1 : ℕ) : ℤ)) +
          lam * (-(((e s).1 + 1 : ℕ) : ℤ) + -(((e s).2 + 1 : ℕ) : ℤ)))
        (fun s ↦ ?_) (fun s ↦ ?_)
      · simp only [f2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
      · rcases s with ⟨n, ⟨m, hm⟩⟩
        have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
        have hadd : -((m + 1 : ℕ) : ℤ) + -((n - m + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by
          have : m + (n - m) = n := Nat.add_sub_cancel' hmn
          omega
        simp only [e, Equiv.coe_fn_mk]
        rw [heckeExp_eq, hadd]
        have hsq : 3 * (-((n + 2 : ℕ) : ℤ)) ^ 2 + -((n + 2 : ℕ) : ℤ) =
            3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) := by ring
        rw [hsq]
        have h3 : ((n + 2 : ℕ) : ℤ) ^ 2 ≤
            (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 := by
          have : 2 * ((n + 2 : ℕ) : ℤ) ^ 2 ≤
              3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) := by
            push_cast; nlinarith
          omega
        have hprod : (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) * -((n - m + 1 : ℕ) : ℤ) := by
          rw [neg_mul_neg]; positivity
        have hlam : -(lam.natAbs : ℤ) * ((n + 2 : ℕ) : ℤ) ≤ lam * -((n + 2 : ℕ) : ℤ) := by
          have h1 : lam ≤ (lam.natAbs : ℤ) := by
            have := le_abs_self lam
            rwa [← Int.natCast_natAbs] at this
          nlinarith
        have hquad :
            (n : ℤ) ^ 2 - (lam.natAbs : ℤ) * (n : ℤ) - ((2 * lam.natAbs : ℕ) : ℤ) ≤
              ((n + 2 : ℕ) : ℤ) ^ 2 - (lam.natAbs : ℤ) * ((n + 2 : ℕ) : ℤ) := by
          push_cast; nlinarith
        linarith
    rw [← e.tsum_eq f2, hsum2.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f2 (m, n - m)), Tpoly', Finset.mul_sum]
    have hbij :
        ∑ m ∈ Finset.range (n + 1), f2 (m, n - m) =
          ∑ k ∈ Finset.Ioo 0 (n + 2),
            (-1 : ℂ) ^ (n + 2) *
              q ^ ((3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 -
                lam * ((n + 2 : ℕ) : ℤ)) *
              q ^ (k * (n + 2 - k)) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Ioo]; omega
      · intro a _ b _ hab; omega
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have haddN : m + (n - m) = n := Nat.add_sub_cancel' hmn
        have haddZ : -((m + 1 : ℕ) : ℤ) + -((n - m + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by
          omega
        simp only [f2]
        rw [haddN, heckeExp_eq, haddZ]
        have hsign : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n + 2) := by
          rw [pow_add]; norm_num
        have hsub : n + 2 - (m + 1) = n - m + 1 := by omega
        have hexp :
            (3 * (-((n + 2 : ℕ) : ℤ)) ^ 2 + -((n + 2 : ℕ) : ℤ)) / 2 +
                -((m + 1 : ℕ) : ℤ) * -((n - m + 1 : ℕ) : ℤ) + lam * -((n + 2 : ℕ) : ℤ) =
              ((3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 -
                lam * ((n + 2 : ℕ) : ℤ)) + (((m + 1) * (n + 2 - (m + 1)) : ℕ) : ℤ) := by
          rw [hsub]; push_cast; ring
        rw [hsign, hexp, zpow_add₀ hq_ne, zpow_natCast]; ring
    exact hbij

/-! ### Row 5.3.4: Hecke-type double sums (`p4:thm:hecke`) -/

private theorem Tpoly'_add_two (q : ℂ) (n : ℕ) :
    Tpoly' q (n + 2) = q ^ (n + 1) * Tpoly q n := by
  unfold Tpoly' Tpoly
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ioo]; omega
  · intro a _ b _ hab; omega
  · intro k hk
    rw [Finset.mem_Ioo] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← pow_add]
    congr 1
    have hsub : n + 2 - (m + 1) = n - m + 1 := by omega
    rw [hsub]
    have hmn_eq : m + (n - m) = n := Nat.add_sub_cancel' hmn
    nlinarith

private theorem choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by rw [← two_mul, mul_assoc]⟩
    · have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]
      exact ⟨(2 * k + 1) * k, by ring⟩
  exact Nat.mul_div_cancel' hdvd

private theorem choose_succ_two_mul_two (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  simpa [Nat.add_sub_cancel, mul_comm] using choose_two_mul_two (n + 1)

private theorem heckeSum_zero {lam : ℤ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    heckeSum 0 lam = 1 := by
  unfold heckeSum
  have hpos :
      (∑' p : ℕ × ℕ,
        (-1 : ℂ) ^ (p.1 + p.2) *
          (0 : ℂ) ^ (heckeExp (p.1 : ℤ) (p.2 : ℤ) + lam * ((p.1 : ℤ) + (p.2 : ℤ)))) = 1 := by
    rw [tsum_eq_single (0, 0)]
    · simp [heckeExp, pentagonalP]
    · intro p hp
      have hne : p.1 + p.2 ≠ 0 := by
        intro h
        apply hp
        exact Prod.ext (by omega) (by omega)
      have hexp_pos :
          0 < heckeExp (p.1 : ℤ) (p.2 : ℤ) + lam * ((p.1 : ℤ) + (p.2 : ℤ)) := by
        rw [heckeExp_eq]
        have hu : 1 ≤ (p.1 : ℤ) + (p.2 : ℤ) := by omega
        have h1 : 1 ≤ (3 * ((p.1 : ℤ) + (p.2 : ℤ)) ^ 2 + ((p.1 : ℤ) + (p.2 : ℤ))) / 2 := by
          have : 2 ≤ 3 * ((p.1 : ℤ) + (p.2 : ℤ)) ^ 2 + ((p.1 : ℤ) + (p.2 : ℤ)) := by nlinarith
          omega
        have h2' : 0 ≤ (p.1 : ℤ) * (p.2 : ℤ) := by positivity
        have h3 : 0 ≤ lam * ((p.1 : ℤ) + (p.2 : ℤ)) := by nlinarith
        linarith
      rw [zero_zpow _ hexp_pos.ne', mul_zero]
  have hneg :
      (∑' p : ℕ × ℕ,
        (-1 : ℂ) ^ (p.1 + p.2) *
          (0 : ℂ) ^ (heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
            lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ)))) = 0 := by
    rw [tsum_congr fun p ↦ ?_, tsum_zero]
    have hexp_pos :
        0 < heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
          lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ)) := by
      rw [heckeExp_eq]
      set u : ℤ := ((p.1 + 1 : ℕ) : ℤ) + ((p.2 + 1 : ℕ) : ℤ)
      have hu2 : 2 ≤ u := by simp only [u]; omega
      have hadd : -((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ) = -u := by ring
      rw [hadd]
      have hprod : 1 ≤ -((p.1 + 1 : ℕ) : ℤ) * -((p.2 + 1 : ℕ) : ℤ) := by
        rw [neg_mul_neg]; push_cast; nlinarith
      have hdiv : 2 * u ≤ (3 * (-u) ^ 2 + -u) / 2 := by
        have : 4 * u ≤ 3 * (-u) ^ 2 + -u := by nlinarith
        omega
      have hlam : -(2 * u) ≤ lam * (-u) := by nlinarith
      linarith
    rw [zero_zpow _ hexp_pos.ne', mul_zero]
  rw [hpos, hneg, sub_zero]

private theorem summable_nat_pow_two_mul_qpow {q : ℂ} (hq : ‖q‖ < 1) {g : ℕ → ℂ} {E : ℕ → ℕ}
    (hnorm : ∀ n, ‖g n‖ ≤ ‖q‖ ^ E n * (2 : ℝ) ^ n) (hE : ∀ n, n ^ 2 ≤ E n) :
    Summable g := by
  have ht : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht) (1 / 4) (by norm_num)
  have hqM : ‖q‖ ^ M ≤ 1 / 4 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) M)] at h1
    exact h1.le
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective M))
  have hle : M * (n + M) ≤ E (n + M) := by
    have h1 := hE (n + M)
    nlinarith
  calc
    ‖g (n + M)‖ ≤ ‖q‖ ^ E (n + M) * (2 : ℝ) ^ (n + M) := hnorm (n + M)
    _ ≤ ‖q‖ ^ (M * (n + M)) * (2 : ℝ) ^ (n + M) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) (by positivity)
    _ = (‖q‖ ^ M) ^ (n + M) * (2 : ℝ) ^ (n + M) := by rw [pow_mul]
    _ ≤ (1 / 4 : ℝ) ^ (n + M) * (2 : ℝ) ^ (n + M) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) M) hqM _) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + M) := by rw [← mul_pow]; norm_num

/-- **Theorem 5.3.4 (first identity)** (`p4:thm:hecke`). `(q)_∞ ℱ₀(q) = D₀(q)`. -/
theorem hecke_F0 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * F0 q = heckeSum q 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hinf : qPochhammerInf 0 0 = 1 := by simp [qPochhammerInf]
    have hF0 : F0 0 = 1 := by
      unfold F0
      rw [tsum_eq_single 0]
      · simp [MockTheta.BaileyChain.qPochhammer]
      · intro n hn
        rw [zero_pow (pow_ne_zero 2 hn), zero_div]
    rw [hinf, hF0, mul_one, heckeSum_zero le_rfl (by norm_num)]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [(qinf_F_single hq).1, cone_reindex.2 hq_pos hq 0]
    let f1 : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2 + (n + 1).choose 2) * Tpoly q n
    let f2 : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2 + n.choose 2) * Tpoly' q n
    have hsum1 : Summable f1 := by
      refine summable_nat_pow_two_mul_qpow hq (E := fun n ↦ n ^ 2 + (n + 1).choose 2)
        (fun n ↦ ?_) (fun n ↦ Nat.le_add_right _ _)
      simp only [f1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_Tpoly_le hq n) (pow_nonneg (norm_nonneg q) _)
    have hsum2 : Summable f2 := by
      refine summable_nat_pow_two_mul_qpow hq (E := fun n ↦ n ^ 2 + n.choose 2)
        (fun n ↦ ?_) (fun n ↦ Nat.le_add_right _ _)
      simp only [f2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_Tpoly'_le hq n) (pow_nonneg (norm_nonneg q) _)
    have hrew :
        (∑' n : ℕ, (-1 : ℂ) ^ n *
          (q ^ (n ^ 2 + (n + 1).choose 2) * Tpoly q n -
            q ^ (n ^ 2 + n.choose 2) * Tpoly' q n)) =
          (∑' n : ℕ, f1 n) - (∑' n : ℕ, f2 n) := by
      rw [← hsum1.tsum_sub hsum2]
      refine tsum_congr fun n ↦ ?_
      simp only [f1, f2]; ring
    rw [hrew]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine tsum_congr fun n ↦ ?_
      simp only [f1]
      have hexp : ((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ) =
          (3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + 0 * (n : ℤ) := by
        have hch := choose_succ_two_mul_two n
        have h2 : 2 * ((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ) = 3 * (n : ℤ) ^ 2 + (n : ℤ) := by
          have : 2 * (n ^ 2 + (n + 1).choose 2) = 3 * n ^ 2 + n := by nlinarith
          exact_mod_cast this
        omega
      rw [← hexp, zpow_natCast]
    · have hf2_0 : f2 0 = 0 := by simp [f2, Tpoly']
      have hf2_1 : f2 1 = 0 := by simp [f2, Tpoly', show Finset.Ioo 0 1 = ∅ by decide]
      rw [hsum2.tsum_eq_zero_add, hf2_0, zero_add]
      have hsum2' : Summable (fun n ↦ f2 (n + 1)) := (summable_nat_add_iff 1).mpr hsum2
      rw [hsum2'.tsum_eq_zero_add, hf2_1, zero_add]
      refine tsum_congr fun n ↦ ?_
      simp only [f2]
      have hexp : (((n + 2) ^ 2 + (n + 2).choose 2 : ℕ) : ℤ) =
          (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 - 0 * ((n + 2 : ℕ) : ℤ) := by
        have hch := choose_two_mul_two (n + 2)
        have h2 : 2 * (((n + 2) ^ 2 + (n + 2).choose 2 : ℕ) : ℤ) =
            3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) := by
          have hsub : n + 2 - 1 = n + 1 := by omega
          rw [hsub] at hch
          have hnat : 2 * ((n + 2) ^ 2 + (n + 2).choose 2) + (n + 2) = 3 * (n + 2) ^ 2 := by
            nlinarith
          have hint : 2 * (((n + 2) ^ 2 + (n + 2).choose 2 : ℕ) : ℤ) + ((n + 2 : ℕ) : ℤ) =
              3 * ((n + 2 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hnat
          linarith
        omega
      rw [← hexp, zpow_natCast]

/-- **Theorem 5.3.4 (second identity)** (`p4:thm:hecke`). `(q)_∞ ℱ₁(q) = q D₂(q)`. -/
theorem hecke_F1 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * F1 q = q * heckeSum q 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hF1 : F1 0 = 0 := by
      unfold F1
      rw [tsum_congr fun n ↦ ?_, tsum_zero]
      rw [zero_pow (by positivity), zero_div]
    rw [hF1, mul_zero, zero_mul]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [(qinf_F_single hq).2.1, cone_reindex.2 hq_pos hq 2, mul_sub, ← tsum_mul_left,
      ← tsum_mul_left]
    let f1 : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) * Tpoly q n
    let f2 : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + 4 * n + 3 + (n + 1).choose 2) * Tpoly q n
    have hsum1 : Summable f1 := by
      refine summable_nat_pow_two_mul_qpow hq
        (E := fun n ↦ n ^ 2 + 2 * n + 1 + (n + 1).choose 2)
        (fun n ↦ ?_) (fun n ↦ by omega)
      simp only [f1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_Tpoly_le hq n) (pow_nonneg (norm_nonneg q) _)
    have hsum2 : Summable f2 := by
      refine summable_nat_pow_two_mul_qpow hq
        (E := fun n ↦ n ^ 2 + 4 * n + 3 + (n + 1).choose 2)
        (fun n ↦ ?_) (fun n ↦ by omega)
      simp only [f2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_Tpoly_le hq n) (pow_nonneg (norm_nonneg q) _)
    have hrew :
        (∑' n : ℕ, (-1 : ℂ) ^ n *
          q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) * (1 - q ^ (2 * n + 2)) * Tpoly q n) =
          (∑' n : ℕ, f1 n) - (∑' n : ℕ, f2 n) := by
      rw [← hsum1.tsum_sub hsum2]
      refine tsum_congr fun n ↦ ?_
      simp only [f1, f2]
      have hpow : q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) * q ^ (2 * n + 2) =
          q ^ (n ^ 2 + 4 * n + 3 + (n + 1).choose 2) := by
        rw [← pow_add]; congr 1; ring
      linear_combination -((-1 : ℂ) ^ n * Tpoly q n) * hpow
    rw [hrew]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine tsum_congr fun n ↦ ?_
      simp only [f1]
      have hexp : ((n ^ 2 + 2 * n + 1 + (n + 1).choose 2 : ℕ) : ℤ) =
          1 + ((3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + 2 * (n : ℤ)) := by
        have hch := choose_succ_two_mul_two n
        have h2 : 2 * ((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ) = 3 * (n : ℤ) ^ 2 + (n : ℤ) := by
          have : 2 * (n ^ 2 + (n + 1).choose 2) = 3 * n ^ 2 + n := by nlinarith
          exact_mod_cast this
        push_cast at h2 ⊢
        omega
      have hpow : q ^ (n ^ 2 + 2 * n + 1 + (n + 1).choose 2) =
          q * q ^ ((3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + 2 * (n : ℤ)) := by
        rw [← zpow_natCast, hexp, zpow_add₀ hq0, zpow_one]
      rw [hpow]; ring
    · refine tsum_congr fun n ↦ ?_
      simp only [f2]
      rw [Tpoly'_add_two]
      have hsign : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by rw [pow_add]; norm_num
      have hexp : ((n ^ 2 + 4 * n + 3 + (n + 1).choose 2 : ℕ) : ℤ) =
          1 + ((3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 -
            2 * ((n + 2 : ℕ) : ℤ)) + ((n + 1 : ℕ) : ℤ) := by
        have hch := choose_succ_two_mul_two n
        have hdiv_even : 2 ∣ 3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) := by
          have heq : 3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) =
              (-((n + 2 : ℕ) : ℤ)) * (3 * (-((n + 2 : ℕ) : ℤ)) + 1) := by ring
          rw [heq]; exact two_dvd_mul_three_add_one _
        obtain ⟨c, hc⟩ := hdiv_even
        rw [hc, Int.mul_ediv_cancel_left c (by norm_num)]
        have h2ch : 2 * ((n + 1).choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hch
        have hc_eq : 2 * c = 3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) := hc.symm
        push_cast at hc_eq ⊢
        linarith
      have hpow : q ^ (n ^ 2 + 4 * n + 3 + (n + 1).choose 2) =
          q * q ^ ((3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ)) / 2 -
            2 * ((n + 2 : ℕ) : ℤ)) * q ^ (n + 1) := by
        rw [← zpow_natCast, hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_one, zpow_natCast]
      rw [hsign, hpow]; ring

/-- **Theorem 5.3.4 (third identity)** (`p4:thm:hecke`). `(q)_∞ ℱ₂(q) = D₁(q)`. -/
theorem hecke_F2 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * F2 q = heckeSum q 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hinf : qPochhammerInf 0 0 = 1 := by simp [qPochhammerInf]
    have hF2 : F2 0 = 1 := by
      unfold F2
      rw [tsum_eq_single 0]
      · simp [MockTheta.BaileyChain.qPochhammer]
      · intro n hn
        have hexp : n ^ 2 + n ≠ 0 := by omega
        rw [zero_pow hexp, zero_div]
    rw [hinf, hF2, mul_one, heckeSum_zero (by norm_num) (by norm_num)]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rw [(qinf_F_single hq).2.2, cone_reindex.2 hq_pos hq 1]
    let f1 : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + n + (n + 1).choose 2) * Tpoly q n
    let f2 : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + n + (n + 1).choose 2) *
        if n = 0 then 0 else q ^ n * Tpoly q (n - 1)
    have hsum1 : Summable f1 := by
      refine summable_nat_pow_two_mul_qpow hq
        (E := fun n ↦ n ^ 2 + n + (n + 1).choose 2)
        (fun n ↦ ?_) (fun n ↦ by omega)
      simp only [f1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_Tpoly_le hq n) (pow_nonneg (norm_nonneg q) _)
    have hsum2 : Summable f2 := by
      refine summable_nat_pow_two_mul_qpow hq
        (E := fun n ↦ n ^ 2 + n + (n + 1).choose 2)
        (fun n ↦ ?_) (fun n ↦ by omega)
      simp only [f2]
      split_ifs with hn
      · rw [mul_zero, norm_zero]; positivity
      · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
          norm_pow, norm_pow]
        have hqle : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have hTle : ‖Tpoly q (n - 1)‖ ≤ (2 : ℝ) ^ n := by
          calc
            ‖Tpoly q (n - 1)‖ ≤ (2 : ℝ) ^ (n - 1) := norm_Tpoly_le hq (n - 1)
            _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
        calc
          ‖q‖ ^ (n ^ 2 + n + (n + 1).choose 2) * (‖q‖ ^ n * ‖Tpoly q (n - 1)‖)
            ≤ ‖q‖ ^ (n ^ 2 + n + (n + 1).choose 2) * (1 * (2 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hqle hTle (norm_nonneg _) zero_le_one)
                  (pow_nonneg (norm_nonneg q) _)
          _ = ‖q‖ ^ (n ^ 2 + n + (n + 1).choose 2) * (2 : ℝ) ^ n := by rw [one_mul]
    have hrew :
        (∑' n : ℕ, (-1 : ℂ) ^ n *
          q ^ (n ^ 2 + n + (n + 1).choose 2) *
            (Tpoly q n + if n = 0 then 0 else q ^ n * Tpoly q (n - 1))) =
          (∑' n : ℕ, f1 n) + (∑' n : ℕ, f2 n) := by
      rw [← hsum1.tsum_add hsum2]
      refine tsum_congr fun n ↦ ?_
      simp only [f1, f2]; ring
    rw [hrew, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine tsum_congr fun n ↦ ?_
      simp only [f1]
      have hexp : ((n ^ 2 + n + (n + 1).choose 2 : ℕ) : ℤ) =
          (3 * (n : ℤ) ^ 2 + (n : ℤ)) / 2 + 1 * (n : ℤ) := by
        have hch := choose_succ_two_mul_two n
        have h2 : 2 * ((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ) = 3 * (n : ℤ) ^ 2 + (n : ℤ) := by
          have : 2 * (n ^ 2 + (n + 1).choose 2) = 3 * n ^ 2 + n := by nlinarith
          exact_mod_cast this
        push_cast at h2 ⊢
        omega
      rw [← hexp, zpow_natCast]
    · have hf2_0 : f2 0 = 0 := by simp [f2]
      rw [hsum2.tsum_eq_zero_add, hf2_0, zero_add, ← tsum_neg]
      refine tsum_congr fun m ↦ ?_
      simp only [f2, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Tpoly'_add_two]
      have hsign : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ (m + 2)) := by
        rw [pow_succ, pow_succ]; ring
      have hexp : (((m + 1) ^ 2 + (m + 1) + (m + 2).choose 2 + (m + 1) : ℕ) : ℤ) =
          ((3 * ((m + 2 : ℕ) : ℤ) ^ 2 - ((m + 2 : ℕ) : ℤ)) / 2 -
            1 * ((m + 2 : ℕ) : ℤ)) + ((m + 1 : ℕ) : ℤ) := by
        have hch := choose_succ_two_mul_two (m + 1)
        have hdiv_even : 2 ∣ 3 * ((m + 2 : ℕ) : ℤ) ^ 2 - ((m + 2 : ℕ) : ℤ) := by
          have heq : 3 * ((m + 2 : ℕ) : ℤ) ^ 2 - ((m + 2 : ℕ) : ℤ) =
              (-((m + 2 : ℕ) : ℤ)) * (3 * (-((m + 2 : ℕ) : ℤ)) + 1) := by ring
          rw [heq]; exact two_dvd_mul_three_add_one _
        obtain ⟨c, hc⟩ := hdiv_even
        rw [hc, Int.mul_ediv_cancel_left c (by norm_num)]
        have h2ch : 2 * ((m + 2).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ) := by
          exact_mod_cast hch
        have hc_eq : 2 * c = 3 * ((m + 2 : ℕ) : ℤ) ^ 2 - ((m + 2 : ℕ) : ℤ) := hc.symm
        push_cast at h2ch hc_eq ⊢
        linarith
      have hpow : q ^ ((m + 1) ^ 2 + (m + 1) + (m + 2).choose 2) * q ^ (m + 1) =
          q ^ ((3 * ((m + 2 : ℕ) : ℤ) ^ 2 - ((m + 2 : ℕ) : ℤ)) / 2 -
            1 * ((m + 2 : ℕ) : ℤ)) * q ^ (m + 1) := by
        rw [← pow_add, ← zpow_natCast, hexp, zpow_add₀ hq0, zpow_natCast]
      rw [hsign]
      linear_combination (-((-1 : ℂ) ^ (m + 2)) * Tpoly q m) * hpow

end MockTheta.SeventhOrder
