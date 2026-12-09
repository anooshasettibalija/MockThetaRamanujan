import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.BaileyChain.Hypergeom
import MockTheta.BaileyChain.Bailey
import MockTheta.BaileyChain.FifthPairs

/-!
# Bailey pairs in base `q^s` for the fifth order functions

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.2 Bailey pairs: the machinery, and the four inputs.

Bailey pairs in base `q^s` (`s ∈ {1, 2}`), Cauchy's Durfee-dissection identity, the limiting Bailey lemma
for pairs of holomorphic functions on `‖q‖ < 1`, and the finite Gaussian-binomial form of the pair
relation.

## Main declarations
* `MockTheta.FifthOrder.Bailey.IsPair` — Definition `p5:def:bailey-pair` (a Bailey pair in base `q^s`).
* `MockTheta.FifthOrder.Bailey.cauchy_durfee` — Lemma `p5:lem:cauchy`.
* `MockTheta.FifthOrder.Bailey.limiting_lemma` — Theorem `p5:thm:limiting-bailey`.
* `MockTheta.FifthOrder.Bailey.finite_form` — Lemma `p5:lem:bailey-finite`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.2.4`, `6.2.5`, `6.2.6`.

Declarations of this section that live elsewhere and are imported, not redeclared:
* Row 6.2.3 (`p5:lem:euler`): `MockTheta.BaileyChain.euler_one` and `MockTheta.BaileyChain.euler_two`
  (`MockTheta.BaileyChain.Hypergeom`, row 8.3.2).
* The base-`Q` Bailey pair definition `MockTheta.BaileyChain.BaileyPairBase` (`MockTheta.BaileyChain.Bailey`).
* The four fifth-order Bailey pairs (`p5:def:cn-en`, `p5:prop:four-pairs`):
  `MockTheta.BaileyChain.Fifth.cPoly`, `ePoly`, `alpha_f0`, `alpha_f1`, `alpha_F0`, `alpha_F1`, `four_pairs`
  (`MockTheta.BaileyChain.FifthPairs`, rows 8.10.1–8.10.2).
-/

namespace MockTheta.FifthOrder.Bailey

open MockTheta.BaileyChain (qPochhammer qPochhammerInf gaussBinom BaileyPairBase)

/-- **Definition `p5:def:bailey-pair`**. Two sequences `(α, β)` form a Bailey pair relative to
`a` in base `q^s` (`MockTheta.BaileyChain.BaileyPairBase a (q ^ s) α β`). -/
abbrev IsPair (s : ℕ) (a q : ℂ) (α β : ℕ → ℂ) : Prop :=
  BaileyPairBase a (q ^ s) α β

/-! ### Helper lemmas for Section 6.2 -/

private theorem finite_qBinomial {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (z : ℂ) :
    qPochhammer z q N =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [MockTheta.BaileyChain.qPochhammer_succ_right, ih, mul_sub, mul_one, Finset.sum_mul]
    have hqN : qPochhammer q q N ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq N
    have hqN1 : qPochhammer q q (N + 1) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (N + 1)
    have h0 : (-1 : ℂ) ^ 0 * q ^ ((0 : ℕ).choose 2) * gaussBinom (N + 1) 0 q * z ^ 0 =
        (-1 : ℂ) ^ 0 * q ^ ((0 : ℕ).choose 2) * gaussBinom N 0 q * z ^ 0 := by
      rw [MockTheta.BaileyChain.gaussBinom_zero (N + 1) hqN1, MockTheta.BaileyChain.gaussBinom_zero N hqN]
    have htop :
        (-1 : ℂ) ^ (N + 1) * q ^ ((N + 1).choose 2) * gaussBinom (N + 1) (N + 1) q *
            z ^ (N + 1) =
          -((-1 : ℂ) ^ N * q ^ (N.choose 2) * gaussBinom N N q * z ^ N * (z * q ^ N)) := by
      rw [MockTheta.BaileyChain.gaussBinom_self (N + 1) hqN1, MockTheta.BaileyChain.gaussBinom_self N hqN]
      have hch : (N + 1).choose 2 = N.choose 2 + N := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hch, pow_add, pow_succ (-1 : ℂ), pow_succ z]; ring
    have hmid :
        ∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom (N + 1) (k + 1) q *
              z ^ (k + 1) =
          (∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom N (k + 1) q *
              z ^ (k + 1)) -
          (∑ k ∈ Finset.range N,
            (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k * (z * q ^ N)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      rw [MockTheta.BaileyChain.gaussBinom_succ_right N k hqN1]
      have hch : (k + 1).choose 2 + (N - k) = k.choose 2 + N := by
        have : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        omega
      have hpow : q ^ ((k + 1).choose 2) * q ^ (N - k) = q ^ (k.choose 2) * q ^ N := by
        rw [← pow_add, ← pow_add, hch]
      rw [pow_succ (-1 : ℂ), pow_succ z]
      linear_combination
        -((-1 : ℂ) ^ k * gaussBinom N k q * z ^ k * z) * hpow
    have hL1 := Finset.sum_range_succ'
      (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k) N
    have hL2 := Finset.sum_range_succ
      (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q * z ^ k * (z * q ^ N)) N
    have hR1 := Finset.sum_range_succ'
      (fun k ↦ (-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom (N + 1) k q * z ^ k) (N + 1)
    have hR2 := Finset.sum_range_succ
      (fun k ↦ (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * gaussBinom (N + 1) (k + 1) q *
        z ^ (k + 1)) N
    rw [hL1, hL2, hR1, hR2]
    linear_combination -(h0 + htop + hmid)

private theorem summable_norm_pow_sq_mul {q : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun m : ℕ ↦ ‖q‖ ^ (m ^ 2) * R ^ m) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht : Filter.Tendsto (fun m : ℕ ↦ ‖q‖ ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hlt_pos : (0 : ℝ) < 1 / (2 * R) := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht) (1 / (2 * R)) hlt_pos
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective K))
  have hqK : ‖q‖ ^ (m + K) ≤ 1 / (2 * R) := by
    have h1 := hK (m + K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) _)] at h1
    exact h1.le
  have hmul : ‖q‖ ^ (m + K) * R ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hqK hR0.le
    have h2 : 1 / (2 * R) * R = 1 / 2 := by field_simp [hR0.ne']
    linarith
  have hsq : ‖q‖ ^ ((m + K) ^ 2) * R ^ (m + K) = (‖q‖ ^ (m + K) * R) ^ (m + K) := by
    rw [mul_pow, ← pow_mul, sq]
  rw [hsq]
  exact pow_le_pow_left₀ (by positivity) hmul (m + K)

/-! ### Row 6.2.4: Cauchy's identity / Durfee dissection (`p5:lem:cauchy`) -/

/-- **Lemma 6.2.4** (`p5:lem:cauchy`). For `‖q‖ < 1` and `‖z * q‖ < 1` (equivalently
`‖z‖ < ‖q‖⁻¹` when `q ≠ 0`, and any `z` when `q = 0`),
`∑_{m ≥ 0} z^m q^{m^2} / ((q; q)_m (z q; q)_m) = 1 / (z q; q)_∞`. -/
theorem cauchy_durfee {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    ∑' m : ℕ, z ^ m * q ^ (m ^ 2) / (qPochhammer q q m * qPochhammer (z * q) q m) =
      1 / qPochhammerInf (z * q) q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hinf : qPochhammerInf (z * 0) 0 = 1 := by simp [qPochhammerInf]
    rw [hinf, div_one]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have hsq : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      rw [zero_pow hsq, mul_zero, zero_div]
  · have hzq_ne : ∀ k : ℕ, z * q * q ^ k ≠ 1 := by
      intro k hk
      have h1 : ‖z * q * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_pow] at h1
      have hle : ‖z * q‖ * ‖q‖ ^ k ≤ ‖z * q‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
      linarith
    have hzq_inf_ne : qPochhammerInf (z * q) q ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_ne_zero hq hzq_ne
    obtain ⟨M, hMpos, hM⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hq
    let f : ℕ → ℕ → ℂ := fun m k ↦
      (-1 : ℂ) ^ k * z ^ (m + k) * q ^ (m ^ 2 + k * (m + 1) + k.choose 2) /
        (qPochhammer q q m * qPochhammer q q k)
    have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
      let R : ℝ := max ‖z‖ 1
      have hsum_m : Summable (fun m : ℕ ↦ ‖q‖ ^ (m ^ 2) * R ^ m) :=
        summable_norm_pow_sq_mul hq (le_max_right _ _)
      have hsum_k : Summable (fun k : ℕ ↦ ‖z * q‖ ^ k) :=
        summable_geometric_of_lt_one (norm_nonneg _) hzq
      have hprod : Summable (fun p : ℕ × ℕ ↦
          (M * M) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖z * q‖ ^ p.2)) :=
        (hsum_m.mul_of_nonneg hsum_k (fun _ ↦ by positivity)
          (fun _ ↦ pow_nonneg (norm_nonneg _) _)).mul_left (M * M)
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
      simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      have hsplit_q : ‖q‖ ^ (p.1 ^ 2 + p.2 * (p.1 + 1) + p.2.choose 2) =
          ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 * ‖q‖ ^ (p.2 * p.1 + p.2.choose 2) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hzq_pow : ‖z‖ ^ p.2 * ‖q‖ ^ p.2 = ‖z * q‖ ^ p.2 := by
        rw [← mul_pow, norm_mul]
      have hz_le : ‖z‖ ^ p.1 ≤ R ^ p.1 :=
        pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) p.1
      have hq_tail : ‖q‖ ^ (p.2 * p.1 + p.2.choose 2) ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hnum : ‖z‖ ^ (p.1 + p.2) * ‖q‖ ^ (p.1 ^ 2 + p.2 * (p.1 + 1) + p.2.choose 2) ≤
          (‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖z * q‖ ^ p.2 := by
        rw [pow_add, hsplit_q]
        calc
          ‖z‖ ^ p.1 * ‖z‖ ^ p.2 *
              (‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 * ‖q‖ ^ (p.2 * p.1 + p.2.choose 2))
            = (‖q‖ ^ (p.1 ^ 2) * ‖z‖ ^ p.1) * (‖z‖ ^ p.2 * ‖q‖ ^ p.2) *
                ‖q‖ ^ (p.2 * p.1 + p.2.choose 2) := by ring
          _ = (‖q‖ ^ (p.1 ^ 2) * ‖z‖ ^ p.1) * ‖z * q‖ ^ p.2 *
                ‖q‖ ^ (p.2 * p.1 + p.2.choose 2) := by rw [hzq_pow]
          _ ≤ (‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖z * q‖ ^ p.2 * 1 := by
              have h1 : ‖q‖ ^ (p.1 ^ 2) * ‖z‖ ^ p.1 ≤ ‖q‖ ^ (p.1 ^ 2) * R ^ p.1 :=
                mul_le_mul_of_nonneg_left hz_le (pow_nonneg (norm_nonneg q) _)
              exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _))
                hq_tail (pow_nonneg (norm_nonneg q) _) (by positivity)
          _ = (‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖z * q‖ ^ p.2 := mul_one _
      have hb : ‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖ ≤ M * M :=
        mul_le_mul (hM p.1) (hM p.2) (norm_nonneg _) hMpos.le
      calc
        ‖z‖ ^ (p.1 + p.2) * ‖q‖ ^ (p.1 ^ 2 + p.2 * (p.1 + 1) + p.2.choose 2) *
            (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖)
          ≤ ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖z * q‖ ^ p.2) * (M * M) :=
              mul_le_mul hnum hb (by positivity) (by positivity)
        _ = (M * M) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * (‖z‖ * ‖q‖) ^ p.2) := by rw [norm_mul]; ring
    have hmul_eq :
        qPochhammerInf (z * q) q *
            ∑' m : ℕ, z ^ m * q ^ (m ^ 2) /
              (qPochhammer q q m * qPochhammer (z * q) q m) =
          ∑' p : ℕ × ℕ, f p.1 p.2 := by
      rw [← tsum_mul_left, hsum_f.tsum_prod]
      refine tsum_congr fun m ↦ ?_
      have hsp := MockTheta.BaileyChain.qPochhammerInf_split (z * q) hq m
      have hne_m : qPochhammer (z * q) q m ≠ 0 := by
        intro h0; apply hzq_inf_ne; rw [hsp, h0, zero_mul]
      have hne_qm := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq m
      have hred : qPochhammerInf (z * q) q *
            (z ^ m * q ^ (m ^ 2) / (qPochhammer q q m * qPochhammer (z * q) q m)) =
          (z ^ m * q ^ (m ^ 2) / qPochhammer q q m) *
            qPochhammerInf (z * q * q ^ m) q := by
        rw [hsp]; field_simp [hne_m, hne_qm]
      have he2 : qPochhammerInf (z * q * q ^ m) q =
          ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k.choose 2) * (z * q * q ^ m) ^ k /
            qPochhammer q q k := by
        have h := (MockTheta.BaileyChain.euler_two hq (-(z * q * q ^ m))).symm
        rw [neg_neg] at h
        rw [h]
        refine tsum_congr fun k ↦ ?_
        rw [neg_pow (z * q * q ^ m) k]; ring
      rw [hred, he2, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [f]
      have hpow : z ^ m * q ^ (m ^ 2) * (q ^ (k.choose 2) * (z * q * q ^ m) ^ k) =
          z ^ (m + k) * q ^ (m ^ 2 + k * (m + 1) + k.choose 2) := by
        have h1 : z * q * q ^ m = z * q ^ (m + 1) := by
          rw [mul_assoc, ← pow_succ']
        rw [h1, mul_pow, ← pow_mul]
        calc
          z ^ m * q ^ (m ^ 2) * (q ^ (k.choose 2) * (z ^ k * q ^ ((m + 1) * k)))
            = (z ^ m * z ^ k) * (q ^ (m ^ 2) * q ^ ((m + 1) * k) * q ^ (k.choose 2)) := by ring
          _ = z ^ (m + k) * q ^ (m ^ 2 + k * (m + 1) + k.choose 2) := by
              rw [← pow_add, ← pow_add, ← pow_add, mul_comm (m + 1) k]
      calc
        z ^ m * q ^ (m ^ 2) / qPochhammer q q m *
            ((-1 : ℂ) ^ k * q ^ (k.choose 2) * (z * q * q ^ m) ^ k / qPochhammer q q k)
          = (-1 : ℂ) ^ k * (z ^ m * q ^ (m ^ 2) *
              (q ^ (k.choose 2) * (z * q * q ^ m) ^ k)) /
              (qPochhammer q q m * qPochhammer q q k) := by ring
        _ = (-1 : ℂ) ^ k * z ^ (m + k) * q ^ (m ^ 2 + k * (m + 1) + k.choose 2) /
              (qPochhammer q q m * qPochhammer q q k) := by rw [hpow]; ring
    let e : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ :=
      { toFun := fun s ↦ (s.1 - s.2.1, s.2.1)
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
        left_inv := fun ⟨N, ⟨k, hk⟩⟩ ↦ by
          dsimp only
          have h1 : N - k + k = N := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
          exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
        right_inv := fun ⟨m, k⟩ ↦ by simp }
    have hsum_sig : Summable (fun s : Σ N : ℕ, Fin (N + 1) ↦ f (s.1 - s.2.1) s.2.1) :=
      (e.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
    have hreidx : ∑' p : ℕ × ℕ, f p.1 p.2 =
        ∑' N : ℕ, ∑ k ∈ Finset.range (N + 1), f (N - k) k := by
      rw [← e.tsum_eq]
      change ∑' s : Σ N : ℕ, Fin (N + 1), f (s.1 - s.2.1) s.2.1 = _
      rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      refine tsum_congr fun N ↦ ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ f (N - k) k)]
    have hinner : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), f (N - k) k = if N = 0 then 1 else 0 := by
      intro N
      cases N with
      | zero => simp [f]
      | succ N' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        set N := N' + 1
        have hqN : qPochhammer q q N ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq N
        have hterm : ∀ k ∈ Finset.range (N + 1),
            f (N - k) k =
              (z ^ N * q ^ (N ^ 2) / qPochhammer q q N) *
                ((-1 : ℂ) ^ k * q ^ (k.choose 2) * gaussBinom N k q *
                  (q ^ (1 - (N : ℤ))) ^ k) := by
          intro k hk
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [f]
          rw [Nat.sub_add_cancel hkN, MockTheta.BaileyChain.gaussBinom_of_le hkN]
          have hpow : q ^ ((N - k) ^ 2 + k * (N - k + 1) + k.choose 2) =
              q ^ (N ^ 2) * q ^ (k.choose 2) * (q ^ (1 - (N : ℤ))) ^ k := by
            rw [← zpow_natCast q, ← zpow_natCast q (N ^ 2),
              ← zpow_natCast q (k.choose 2), ← zpow_natCast (q ^ (1 - (N : ℤ))) k, ← zpow_mul,
              ← zpow_add₀ hq0, ← zpow_add₀ hq0]
            refine congrArg (q ^ ·) ?_
            have hsub : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Nat.cast_sub hkN
            push_cast [hsub]
            ring
          rw [hpow]
          have hne_k := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq k
          have hne_Nk := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (N - k)
          field_simp [hqN, hne_k, hne_Nk]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← finite_qBinomial hq N]
        have hzero : qPochhammer (q ^ (1 - (N : ℤ))) q N = 0 := by
          rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
          refine ⟨N', by omega, ?_⟩
          rw [← zpow_natCast q N', ← zpow_add₀ hq0]
          have hexp : 1 - (N : ℤ) + (N' : ℤ) = 0 := by push_cast [N]; ring
          rw [hexp, zpow_zero]
        rw [hzero, mul_zero]
    have hprod_one :
        qPochhammerInf (z * q) q *
            ∑' m : ℕ, z ^ m * q ^ (m ^ 2) /
              (qPochhammer q q m * qPochhammer (z * q) q m) = 1 := by
      rw [hmul_eq, hreidx, tsum_congr hinner, tsum_ite_eq]
    exact eq_one_div_of_mul_eq_one_right hprod_one

/-! ### Row 6.2.5: Limiting Bailey lemma (`p5:thm:limiting-bailey`) -/

/-- **Theorem 6.2.5** (`p5:thm:limiting-bailey`). Let `s ∈ {1, 2}`, `e : ℕ`, and let
`α_n, β_n` be holomorphic on `{q : ℂ | ‖q‖ < 1}` forming a Bailey pair relative to `a = q^e`
in base `q^s` on the open unit disc, with polynomial growth `‖α_n(q)‖ ≤ K (1 + n)^k` on every
closed subdisc `‖q‖ ≤ ρ` (`ρ < 1`). Then for every `‖q‖ < 1`, both sides converge absolutely
and `∑_{n ≥ 0} (q^e)^n q^{s n^2} β_n(q) =`
`(1 / (q^{e + s}; q^s)_∞) ∑_{n ≥ 0} (q^e)^n q^{s n^2} α_n(q)`. -/
theorem limiting_lemma {s : ℕ} (hs : s = 1 ∨ s = 2) (e : ℕ)
    {α β : ℕ → ℂ → ℂ}
    (hα : ∀ n : ℕ, DifferentiableOn ℂ (α n) {q : ℂ | ‖q‖ < 1})
    (hβ : ∀ n : ℕ, DifferentiableOn ℂ (β n) {q : ℂ | ‖q‖ < 1})
    (hbp : ∀ q : ℂ, ‖q‖ < 1 → IsPair s (q ^ e) q (fun n ↦ α n q) (fun n ↦ β n q))
    (hgrowth : ∀ ρ : ℝ, ρ < 1 → ∃ (K : ℝ) (k : ℕ),
      ∀ (n : ℕ) (q : ℂ), ‖q‖ ≤ ρ → ‖α n q‖ ≤ K * (1 + (n : ℝ)) ^ k)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * β n q‖) ∧
    Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * α n q‖) ∧
    ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q =
      (1 / qPochhammerInf (q ^ e * q ^ s) (q ^ s)) *
        ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * α n q := by
  have _ := hα; have _ := hβ
  have hs_pos : 0 < s := by rcases hs with rfl | rfl <;> omega
  set Q : ℂ := q ^ s
  have hQ : ‖Q‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hs_pos.ne'
  have hqpow_eq : ∀ n : ℕ, q ^ (s * n ^ 2) = Q ^ (n ^ 2) := fun n ↦ by
    dsimp only [Q]; rw [pow_mul]
  obtain ⟨K, k, hK⟩ := hgrowth ‖q‖ hq
  let C : ℝ := max K 0
  let R : ℝ := (2 : ℝ) ^ k
  have hC0 : 0 ≤ C := le_max_right K 0
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h1n_le_pow : ∀ n : ℕ, 1 + (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ']
      linarith
  have hα_bdd : ∀ n : ℕ, ‖α n q‖ ≤ C * R ^ n := by
    intro n
    have h1 : ‖α n q‖ ≤ K * (1 + (n : ℝ)) ^ k := hK n q le_rfl
    have h2 : K * (1 + (n : ℝ)) ^ k ≤ C * (1 + (n : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)
    have h3 : (1 + (n : ℝ)) ^ k ≤ R ^ n := by
      have hp : (1 + (n : ℝ)) ^ k ≤ ((2 : ℝ) ^ n) ^ k :=
        pow_le_pow_left₀ (by positivity) (h1n_le_pow n) k
      have hpow : ((2 : ℝ) ^ n) ^ k = R ^ n := by
        dsimp only [R]; rw [← pow_mul, ← pow_mul, mul_comm]
      exact hp.trans_eq hpow
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hC0)
  have hsum_gauss : Summable (fun r : ℕ ↦ ‖Q‖ ^ (r ^ 2) * R ^ r) :=
    summable_norm_pow_sq_mul hQ hR1
  have hsum_α : Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * α n q‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum_gauss.mul_left C)
    rw [hqpow_eq n, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hqe : (‖q‖ ^ e) ^ n ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) e) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 : (‖q‖ ^ e) ^ n * ‖Q‖ ^ (n ^ 2) ≤ ‖Q‖ ^ (n ^ 2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqe (pow_nonneg (norm_nonneg Q) _)
    calc
      (‖q‖ ^ e) ^ n * ‖Q‖ ^ (n ^ 2) * ‖α n q‖
        ≤ ‖Q‖ ^ (n ^ 2) * (C * R ^ n) :=
          mul_le_mul h1 (hα_bdd n) (norm_nonneg _) (pow_nonneg (norm_nonneg Q) _)
      _ = C * (‖Q‖ ^ (n ^ 2) * R ^ n) := by ring
  obtain ⟨M1, hM1pos, hM1⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hQ
  have haQ_ne : ∀ j : ℕ, (q ^ e * Q) * Q ^ j ≠ 1 := by
    intro j hj
    have h1 : ‖(q ^ e * Q) * Q ^ j‖ = 1 := by rw [hj, norm_one]
    rw [norm_mul, norm_mul, norm_pow q e, norm_pow Q j] at h1
    have hqe : ‖q‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hQj : ‖Q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
    have hle : ‖q‖ ^ e * ‖Q‖ * ‖Q‖ ^ j ≤ 1 * ‖Q‖ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hqe (norm_nonneg Q)) hQj
        (pow_nonneg (norm_nonneg Q) j) (by positivity)
    linarith
  obtain ⟨M2, _, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hQ haQ_ne
  let f : ℕ → ℕ → ℂ := fun r m ↦
    (q ^ e) ^ (r + m) * Q ^ ((r + m) ^ 2) * α r q /
      (qPochhammer Q Q m * qPochhammer (q ^ e * Q) Q (2 * r + m))
  have hsum_f_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) := by
    have hgeom : Summable (fun m : ℕ ↦ ‖Q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg Q) hQ
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (C * M1 * M2) * ((‖Q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖Q‖ ^ p.2)) :=
      (hsum_gauss.mul_of_nonneg hgeom (fun _ ↦ by positivity)
        (fun _ ↦ pow_nonneg (norm_nonneg Q) _)).mul_left (C * M1 * M2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
    simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hqe_le : (‖q‖ ^ e) ^ (p.1 + p.2) ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) e) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hsq_le : ‖Q‖ ^ ((p.1 + p.2) ^ 2) ≤ ‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2 := by
      rw [← pow_add]
      have hle : p.1 ^ 2 + p.2 ≤ (p.1 + p.2) ^ 2 := by
        have hm : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow (by norm_num) p.2
        have hsq : (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * p.1 * p.2 + p.2 ^ 2 := by ring
        omega
      exact pow_le_pow_of_le_one (norm_nonneg Q) hQ.le hle
    have h1 : (‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2) ≤
        ‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2 := by
      calc
        (‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2)
          ≤ 1 * (‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2) :=
            mul_le_mul hqe_le hsq_le (pow_nonneg (norm_nonneg Q) _) zero_le_one
        _ = ‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2 := one_mul _
    have h2 : ‖α p.1 q‖ ≤ C * R ^ p.1 := hα_bdd p.1
    have h3 : ‖(qPochhammer Q Q p.2)⁻¹‖ * ‖(qPochhammer (q ^ e * Q) Q (2 * p.1 + p.2))⁻¹‖ ≤
        M1 * M2 :=
      mul_le_mul (hM1 p.2) (hM2 (2 * p.1 + p.2)) (norm_nonneg _) hM1pos.le
    have hb12 : ((‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2)) * ‖α p.1 q‖ ≤
        (‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2) * (C * R ^ p.1) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc
      (‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2) * ‖α p.1 q‖ *
          (‖(qPochhammer Q Q p.2)⁻¹‖ * ‖(qPochhammer (q ^ e * Q) Q (2 * p.1 + p.2))⁻¹‖)
        ≤ ((‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2) * (C * R ^ p.1)) * (M1 * M2) :=
            mul_le_mul hb12 h3 (by positivity) (by positivity)
      _ = (C * M1 * M2) * ((‖Q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖Q‖ ^ p.2) := by ring
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hsum_f_norm.of_norm
  let eSig : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
        dsimp only
        have h1 : r + (n - r) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hr)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨r, m⟩ ↦ by simp }
  have hbp_term : ∀ n : ℕ,
      (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q =
        ∑ r ∈ Finset.range (n + 1), f r (n - r) := by
    intro n
    have hbpn : β n q = ∑ r ∈ Finset.range (n + 1),
        α r q / (qPochhammer Q Q (n - r) * qPochhammer (q ^ e * Q) Q (n + r)) := hbp q hq n
    rw [hqpow_eq n, hbpn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [f]
    have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrn
    have h2 : 2 * r + (n - r) = n + r := by omega
    rw [h1, h2]; ring
  have hsum_sig_norm : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ ‖f s.2.1 (s.1 - s.2.1)‖) :=
    (eSig.summable_iff (f := fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)).mpr hsum_f_norm
  have hsum_β : Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * β n q‖) := by
    have hmaj : Summable (fun n : ℕ ↦ ∑ r : Fin (n + 1), ‖f r.1 (n - r.1)‖) :=
      (hsum_sig_norm.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [hbp_term n, Fin.sum_univ_eq_sum_range (fun r ↦ ‖f r (n - r)‖)]
    exact norm_sum_le _ _
  have hsum_sig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f s.2.1 (s.1 - s.2.1)) :=
    (eSig.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
  have hLHS : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q := by
    rw [← eSig.tsum_eq]
    change ∑' s : Σ n : ℕ, Fin (n + 1), f s.2.1 (s.1 - s.2.1) = _
    rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦ f r (n - r)), ← hbp_term n]
  have hRHS : ∑' p : ℕ × ℕ, f p.1 p.2 =
      (1 / qPochhammerInf (q ^ e * Q) Q) *
        ∑' r : ℕ, (q ^ e) ^ r * q ^ (s * r ^ 2) * α r q := by
    rw [hsum_f.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hterm : ∀ m : ℕ,
        f r m = ((q ^ e) ^ r * Q ^ (r ^ 2) * α r q / qPochhammer (q ^ e * Q) Q (2 * r)) *
          ((q ^ e * Q ^ (2 * r)) ^ m * Q ^ (m ^ 2) /
            (qPochhammer Q Q m * qPochhammer ((q ^ e * Q ^ (2 * r)) * Q) Q m)) := by
      intro m
      simp only [f]
      have hsp := MockTheta.BaileyChain.qPochhammer_add (q ^ e * Q) Q (2 * r) m
      have harg : q ^ e * Q * Q ^ (2 * r) = q ^ e * Q ^ (2 * r) * Q := by ring
      rw [harg] at hsp
      have hpow : (q ^ e) ^ (r + m) * Q ^ ((r + m) ^ 2) =
          ((q ^ e) ^ r * Q ^ (r ^ 2)) * ((q ^ e * Q ^ (2 * r)) ^ m * Q ^ (m ^ 2)) := by
        rw [pow_add, mul_pow, ← pow_mul]
        have hQexp : Q ^ ((r + m) ^ 2) = Q ^ (r ^ 2) * Q ^ (2 * r * m) * Q ^ (m ^ 2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hQexp]; ring
      rw [hsp, hpow]; ring
    simp_rw [hterm]
    have hzq : ‖(q ^ e * Q ^ (2 * r)) * Q‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : ‖q‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have h2 : ‖Q‖ ^ (2 * r) ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
      have h3 : ‖q‖ ^ e * ‖Q‖ ^ (2 * r) * ‖Q‖ ≤ 1 * 1 * ‖Q‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg Q) _) zero_le_one) (norm_nonneg Q)
      linarith
    rw [tsum_mul_left, cauchy_durfee hQ hzq, hqpow_eq r]
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ e * Q) hQ (2 * r)
    have harg : q ^ e * Q * Q ^ (2 * r) = q ^ e * Q ^ (2 * r) * Q := by ring
    rw [harg] at hsp
    rw [hsp, div_mul_div_comm, mul_one, one_div, inv_mul_eq_div]
  exact ⟨hsum_β, hsum_α, by rw [← hLHS, hRHS]⟩

/-! ### Row 6.2.6: Finite form of the pair relation (`p5:lem:bailey-finite`) -/

/-- **Lemma 6.2.6** (`p5:lem:bailey-finite`). For `s ∈ {1, 2}` and `‖q‖ < 1`:
1. `(α, β)` is a Bailey pair relative to `a = 1` in base `q^s` iff
   `∑_{r = 0}^n α_r [2n choose n - r]_{q^s} = (q^s; q^s)_{2n} β_n` for all `n`.
2. `(α, β)` is a Bailey pair relative to `a = q^s` in base `q^s` iff
   `∑_{r = 0}^n α_r [2n + 1 choose n - r]_{q^s} = ((q^s; q^s)_{2n + 1} / (1 - q^s)) β_n`
   for all `n`. -/
theorem finite_form {s : ℕ} (hs : s = 1 ∨ s = 2) {q : ℂ} (hq : ‖q‖ < 1) (α β : ℕ → ℂ) :
    (IsPair s 1 q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n) (n - r) (q ^ s) =
          qPochhammer (q ^ s) (q ^ s) (2 * n) * β n) ∧
    (IsPair s (q ^ s) q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n + 1) (n - r) (q ^ s) =
          (qPochhammer (q ^ s) (q ^ s) (2 * n + 1) / (1 - q ^ s)) * β n) := by
  have hs_pos : 0 < s := by rcases hs with rfl | rfl <;> omega
  have hQ : ‖q ^ s‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hs_pos.ne'
  have h := MockTheta.BaileyChain.BaileyPair_finite hQ α β
  exact ⟨h.1, h.2.1⟩

end MockTheta.FifthOrder.Bailey
