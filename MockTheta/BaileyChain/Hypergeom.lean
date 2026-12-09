import Mathlib
import MockTheta.Kernel.ComplexSqrt
import MockTheta.Kernel.QPoch

/-!
# Basic hypergeometric series and classical summations

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.2 Basic hypergeometric series; §8.3 The `q`-binomial theorem and its
consequences; §8.4 Jackson's terminating very-well-poised `₆φ₅` summation.

Defines basic hypergeometric series `ᵣφₛ` (`p7:def:phi`) and well-poised and very-well-poised
series (`p7:def:vwp`), and proves Cauchy's `q`-binomial theorem (including the terminating case
`a = q^{-m}`), Euler's expansions, `q`-Vandermonde, Heine's transformation, `q`-Gauss
summation, Euler's transformation, `q`-Pfaff–Saalschütz, and Jackson's terminating
very-well-poised `₆φ₅` summation (via a `q`-Zeilberger certificate).

## Main declarations
* `MockTheta.BaileyChain.basicHypergeom` — basic hypergeometric series.
* `MockTheta.BaileyChain.veryWellPoised` — very-well-poised series.
* `MockTheta.BaileyChain.qBinomialTheorem`, `qBinomialTheorem_terminating` — the `q`-binomial theorem.
* `MockTheta.BaileyChain.euler_one`, `euler_two` — Euler's expansions.
* `MockTheta.BaileyChain.qVandermonde`, `heine`, `qGauss` — `q`-Vandermonde, Heine, `q`-Gauss.
* `MockTheta.BaileyChain.eulerTransformation`, `qPfaffSaalschutz` — Euler's transformation and
  `q`-Pfaff–Saalschütz.
* `MockTheta.BaileyChain.jackson6phi5` — Jackson's `₆φ₅` summation (`p7:thm:j65`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.2.3`, `8.2.5`, `8.2.6`,
`8.3.1`, `8.3.2`, `8.3.3`, `8.3.4`, `8.3.5`, `8.3.6`, `8.3.7`, `8.4.1`, `10.8.3`.
-/

namespace MockTheta.BaileyChain

open Filter Topology

/-! ### Row 8.2.5: Basic hypergeometric series (`p7:def:phi`) -/

/-- **Definition 8.2.5** (`p7:def:phi`). Basic hypergeometric series
`ᵣφₛ[a₁,…,aᵣ; b₁,…,bₛ; q, z]`. -/
noncomputable def basicHypergeom (a b : List ℂ) (q z : ℂ) : ℂ :=
  ∑' k : ℕ,
    (qPochhammerList a q k / (qPochhammer q q k * qPochhammerList b q k)) *
      (((-1 : ℂ) ^ k * q ^ (k.choose 2)) ^ ((1 + b.length : ℤ) - a.length)) * z ^ k

/-! ### Row 8.2.6: Well-poised and very-well-poised series (`p7:def:vwp`) -/

/-- Well-poised condition for `_{r+1}φ_r`: `q * a = aᵢ * bᵢ₋₁` for each matched pair. -/
def IsWellPoised (a : ℂ) (numTail denom : List ℂ) (q : ℂ) : Prop :=
  numTail.length = denom.length ∧
    ∀ i (h1 : i < numTail.length) (h2 : i < denom.length),
      q * a = numTail[i] * denom[i]

/-- Polynomial weight `w_k(a)` for a very-well-poised series: `w₀(a) = 1` and
`w_k(a) = (1 - a q^{2k}) (aq; q)_{k-1}` for `k ≥ 1`. Equals
`((1 - a q^{2k}) / (1 - a)) (a; q)_k` for `a ≠ 1` and remains regular at `a = 1`. -/
def veryWellPoisedWeight (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (1 - a * q ^ (2 * (k + 1))) * qPochhammer (a * q) q k

/-- **Definition 8.2.6** (`p7:def:vwp`). Very-well-poised basic hypergeometric series
`_{r+1}W_r(a; a₄,…,a_{r+1}; q, z)`, written with `veryWellPoisedWeight` so that it is
also regular at `a = 1`. -/
noncomputable def veryWellPoised (a : ℂ) (params : List ℂ) (q z : ℂ) : ℂ :=
  ∑' k : ℕ,
    (veryWellPoisedWeight a q k * qPochhammerList params q k /
      (qPochhammer q q k * qPochhammerList (params.map (fun x ↦ a * q / x)) q k)) * z ^ k

/-- Displayed ratio in Definition 8.2.6 (`p7:def:vwp`):
`(q √a, -q √a; q)_k / (√a, -√a; q)_k = (1 - a q^{2k}) / (1 - a)`. -/
theorem veryWellPoised_ratio {a q : ℂ} (ha : a ≠ 1) (k : ℕ)
    (hden : qPochhammerList [Complex.sqrt a, -Complex.sqrt a] q k ≠ 0) :
    qPochhammerList [q * Complex.sqrt a, -(q * Complex.sqrt a)] q k /
        qPochhammerList [Complex.sqrt a, -Complex.sqrt a] q k =
      (1 - a * q ^ (2 * k)) / (1 - a) := by
  have hpair : ∀ x : ℂ,
      qPochhammerList [x, -x] q k = ∏ j ∈ Finset.range k, (1 - x ^ 2 * q ^ (2 * j)) := by
    intro x
    simp only [qPochhammerList_cons, qPochhammerList_nil, mul_one, qPochhammer,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_comm 2 j, pow_mul]
    ring
  have hsq : Complex.sqrt a ^ 2 = a := MockTheta.Kernel.sq_sqrt a
  have hnum : qPochhammerList [q * Complex.sqrt a, -(q * Complex.sqrt a)] q k =
      ∏ j ∈ Finset.range k, (1 - a * q ^ (2 * (j + 1))) := by
    rw [hpair]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_pow, hsq, show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
    ring
  have hden_eq : qPochhammerList [Complex.sqrt a, -Complex.sqrt a] q k =
      ∏ j ∈ Finset.range k, (1 - a * q ^ (2 * j)) := by
    rw [hpair]
    simp only [hsq]
  have htel : ∀ m : ℕ,
      (∏ j ∈ Finset.range m, (1 - a * q ^ (2 * (j + 1)))) * (1 - a) =
        (1 - a * q ^ (2 * m)) * ∏ j ∈ Finset.range m, (1 - a * q ^ (2 * j)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      linear_combination (1 - a * q ^ (2 * (m + 1))) * ih
  rw [div_eq_div_iff hden (sub_ne_zero.mpr ha.symm), hnum, hden_eq]
  exact htel k

/-! ### Row 8.3.1: Cauchy's `q`-binomial theorem (`p7:thm:qbinthm`) -/

/-- For `‖q‖ < 1`, the sequence `‖(x; q)_k‖` is uniformly bounded in `k`. -/
theorem qPochhammer_norm_bdd (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖qPochhammer x q k‖ ≤ M := by
  have ht : Tendsto (fun k ↦ ‖qPochhammer x q k‖) atTop (𝓝 ‖qPochhammerInf x q‖) :=
    (tendsto_qPochhammer_qPochhammerInf x hq).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
  let S : Finset ℝ :=
    (Finset.range N).image (fun k ↦ ‖qPochhammer x q k‖) ∪ {‖qPochhammerInf x q‖ + 1}
  have hSne : S.Nonempty := ⟨‖qPochhammerInf x q‖ + 1, by simp [S]⟩
  refine ⟨S.max' hSne + 1, ?_, fun k ↦ ?_⟩
  · have h1 : ‖qPochhammerInf x q‖ + 1 ≤ S.max' hSne := Finset.le_max' S _ (by simp [S])
    have h0 : 0 ≤ ‖qPochhammerInf x q‖ := norm_nonneg _
    linarith
  · by_cases hk : k < N
    · have hle : ‖qPochhammer x q k‖ ≤ S.max' hSne :=
        Finset.le_max' S _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
      linarith
    · have hdist := hN k (not_lt.mp hk)
      rw [Real.dist_eq, abs_lt] at hdist
      have hle : ‖qPochhammerInf x q‖ + 1 ≤ S.max' hSne := Finset.le_max' S _ (by simp [S])
      linarith

/-- For `‖q‖ < 1` and `x ∉ q^{-ℕ}`, `‖(x; q)_k⁻¹‖` is uniformly bounded in `k`. -/
theorem qPochhammer_inv_norm_bdd {x q : ℂ} (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, x * q ^ k ≠ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖(qPochhammer x q k)⁻¹‖ ≤ M := by
  have ht : Tendsto (fun k ↦ ‖(qPochhammer x q k)⁻¹‖) atTop (𝓝 ‖(qPochhammerInf x q)⁻¹‖) :=
    ((tendsto_qPochhammer_qPochhammerInf x hq).inv₀ (qPochhammerInf_ne_zero hq hx)).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
  let S : Finset ℝ :=
    (Finset.range N).image (fun k ↦ ‖(qPochhammer x q k)⁻¹‖) ∪ {‖(qPochhammerInf x q)⁻¹‖ + 1}
  have hSne : S.Nonempty := ⟨‖(qPochhammerInf x q)⁻¹‖ + 1, by simp [S]⟩
  refine ⟨S.max' hSne + 1, ?_, fun k ↦ ?_⟩
  · have h1 : ‖(qPochhammerInf x q)⁻¹‖ + 1 ≤ S.max' hSne := Finset.le_max' S _ (by simp [S])
    have h0 : 0 ≤ ‖(qPochhammerInf x q)⁻¹‖ := norm_nonneg _
    linarith
  · by_cases hk : k < N
    · have hle : ‖(qPochhammer x q k)⁻¹‖ ≤ S.max' hSne :=
        Finset.le_max' S _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
      linarith
    · have hdist := hN k (not_lt.mp hk)
      rw [Real.dist_eq, abs_lt] at hdist
      have hle : ‖(qPochhammerInf x q)⁻¹‖ + 1 ≤ S.max' hSne := Finset.le_max' S _ (by simp [S])
      linarith

/-- For `‖q‖ < 1`, `‖(q; q)_k⁻¹‖` is uniformly bounded in `k`. -/
theorem qPochhammer_self_inv_norm_bdd {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖(qPochhammer q q k)⁻¹‖ ≤ M := by
  refine qPochhammer_inv_norm_bdd hq (fun k h ↦ ?_)
  exact qPochhammerInf_self_ne_zero hq ((qPochhammerInf_eq_zero_iff q hq).mpr ⟨k, h⟩)

/-- Explicit series form of `₁φ₀[a; -; q, z]`. -/
theorem basicHypergeom_one_zero (a q z : ℂ) :
    basicHypergeom [a] [] q z = ∑' k : ℕ, (qPochhammer a q k / qPochhammer q q k) * z ^ k := by
  simp [basicHypergeom]

/-- Absolute summability of `₁φ₀[a; -; q, z]` for `‖q‖ < 1` and `‖z‖ < 1`. -/
theorem qBinomial_summable_norm (a : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(qPochhammer a q k / qPochhammer q q k) * z ^ k‖) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := qPochhammer_norm_bdd a hq
  obtain ⟨M₂, hM₂, hb₂⟩ := qPochhammer_self_inv_norm_bdd hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (M₁ * M₂))
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
  have h1 := hb₁ k
  have h2 := hb₂ k
  have h3 : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
  have h12 : ‖qPochhammer a q k‖ * ‖(qPochhammer q q k)⁻¹‖ ≤ M₁ * M₂ :=
    mul_le_mul h1 h2 (norm_nonneg _) hM₁.le
  calc
    ‖qPochhammer a q k‖ * ‖(qPochhammer q q k)⁻¹‖ * ‖z‖ ^ k
      ≤ (M₁ * M₂) * ‖z‖ ^ k := mul_le_mul_of_nonneg_right h12 h3
    _ = M₁ * M₂ * ‖z‖ ^ k := by ring

/-- Termwise recurrence for Cauchy's `q`-binomial theorem. -/
private theorem qBinomial_term_rec (a q z : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (qPochhammer a q (k + 1) / qPochhammer q q (k + 1)) * z ^ (k + 1) -
      z * ((qPochhammer a q k / qPochhammer q q k) * z ^ k) =
    (qPochhammer a q (k + 1) / qPochhammer q q (k + 1)) * (q * z) ^ (k + 1) -
      a * z * ((qPochhammer a q k / qPochhammer q q k) * (q * z) ^ k) := by
  have hqk : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq k
  have hqk1 : qPochhammer q q (k + 1) ≠ 0 := qPochhammer_self_ne_zero hq (k + 1)
  have hqstep : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
    rw [qPochhammer_succ_right, pow_succ']
  have hastep : qPochhammer a q (k + 1) = qPochhammer a q k * (1 - a * q ^ k) :=
    qPochhammer_succ_right a q k
  rw [mul_pow, mul_pow, pow_succ']
  field_simp [hqk, hqk1]
  rw [hqstep, hastep]
  ring

/-- Algebraic shift identity `(1 - w) * ∑' k, f k = 1 + ∑' k, (f (k + 1) - w * f k)` for
a summable sequence `f : ℕ → ℂ` with `f 0 = 1`. -/
private theorem one_sub_mul_tsum {f : ℕ → ℂ} (hf : Summable f) (hf0 : f 0 = 1) (w : ℂ) :
    (1 - w) * ∑' k : ℕ, f k = 1 + ∑' k : ℕ, (f (k + 1) - w * f k) := by
  have hf1 : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  calc
    (1 - w) * ∑' k : ℕ, f k
      = (∑' k : ℕ, f k) - w * (∑' k : ℕ, f k) := by rw [sub_mul, one_mul]
    _ = (1 + ∑' k : ℕ, f (k + 1)) - ∑' k : ℕ, w * f k := by
        rw [← tsum_mul_left, hf.tsum_eq_zero_add, hf0]
    _ = 1 + ∑' k : ℕ, (f (k + 1) - w * f k) := by
        rw [add_sub_assoc, ← hf1.tsum_sub (hf.mul_left w)]

/-- Functional equation `(1 - z) ₁φ₀[a; -; q, z] = (1 - az) ₁φ₀[a; -; q, qz]`. -/
private theorem qBinomial_func_eq (a : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * basicHypergeom [a] [] q z = (1 - a * z) * basicHypergeom [a] [] q (q * z) := by
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    calc ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hs1 : Summable (fun k ↦ (qPochhammer a q k / qPochhammer q q k) * z ^ k) :=
    (qBinomial_summable_norm a hq hz).of_norm
  have hs2 : Summable (fun k ↦ (qPochhammer a q k / qPochhammer q q k) * (q * z) ^ k) :=
    (qBinomial_summable_norm a hq hqz).of_norm
  rw [basicHypergeom_one_zero, basicHypergeom_one_zero,
    one_sub_mul_tsum hs1 (by simp) z, one_sub_mul_tsum hs2 (by simp) (a * z)]
  congr 1
  exact tsum_congr (qBinomial_term_rec a q z hq)

/-- **Theorem 8.3.1** (`p7:thm:qbinthm`). Cauchy's `q`-binomial theorem:
for `‖q‖ < 1` and `‖z‖ < 1`, `₁φ₀[a; -; q, z] = (az; q)_∞ / (z; q)_∞`. -/
theorem qBinomialTheorem {a q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    basicHypergeom [a] [] q z = qPochhammerInf (a * z) q / qPochhammerInf z q := by
  have hiter : ∀ N : ℕ, basicHypergeom [a] [] q z =
      (qPochhammer (a * z) q N / qPochhammer z q N) * basicHypergeom [a] [] q (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hqNz : ‖q ^ N * z‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖q‖ ^ N * ‖z‖ ≤ 1 * ‖z‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
          _ = ‖z‖ := one_mul _
          _ < 1 := hz
      have h1sub : 1 - q ^ N * z ≠ 0 := by
        intro h
        have : ‖q ^ N * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
        linarith
      have hfe := qBinomial_func_eq a hq hqNz
      have hstep : basicHypergeom [a] [] q (q ^ N * z) =
          ((1 - a * (q ^ N * z)) / (1 - q ^ N * z)) *
            basicHypergeom [a] [] q (q ^ (N + 1) * z) := by
        rw [show q ^ (N + 1) * z = q * (q ^ N * z) by rw [pow_succ']; ring]
        rw [div_mul_eq_mul_div, eq_div_iff h1sub]
        linear_combination hfe
      rw [ih, hstep, qPochhammer_succ_right, qPochhammer_succ_right]
      have hzq : z * q ^ N = q ^ N * z := mul_comm _ _
      have hazq : a * z * q ^ N = a * (q ^ N * z) := by ring
      rw [hzq, hazq, ← mul_assoc, div_mul_div_comm]
  -- Show `basicHypergeom [a] [] q (q ^ N * z) → 1` as `N → ∞`
  obtain ⟨M₁, hM₁, hb₁⟩ := qPochhammer_norm_bdd a hq
  obtain ⟨M₂, hM₂, hb₂⟩ := qPochhammer_self_inv_norm_bdd hq
  have hbound : ∀ w : ℂ, ‖w‖ < 1 →
      ‖basicHypergeom [a] [] q w - 1‖ ≤ M₁ * M₂ * ‖w‖ * (1 - ‖w‖)⁻¹ := by
    intro w hw
    set c : ℕ → ℂ := fun k ↦ qPochhammer a q k / qPochhammer q q k
    have hs : Summable (fun k ↦ ‖c k * w ^ k‖) := qBinomial_summable_norm a hq hw
    have hs_succ : Summable (fun k ↦ ‖c (k + 1) * w ^ (k + 1)‖) :=
      (summable_nat_add_iff 1).mpr hs
    have hdiff : basicHypergeom [a] [] q w - 1 = ∑' k : ℕ, c (k + 1) * w ^ (k + 1) := by
      rw [basicHypergeom_one_zero, hs.of_norm.tsum_eq_zero_add]
      simp [c]
    rw [hdiff]
    have hgeom : Summable (fun k : ℕ ↦ (M₁ * M₂ * ‖w‖) * ‖w‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left _
    calc
      ‖∑' k : ℕ, c (k + 1) * w ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖c (k + 1) * w ^ (k + 1)‖ := norm_tsum_le_tsum_norm hs_succ
      _ ≤ ∑' k : ℕ, (M₁ * M₂ * ‖w‖) * ‖w‖ ^ k := by
          apply hs_succ.tsum_le_tsum _ hgeom
          intro k
          simp only [c]
          rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, pow_succ']
          have h12 : ‖qPochhammer a q (k + 1)‖ * ‖(qPochhammer q q (k + 1))⁻¹‖ ≤ M₁ * M₂ :=
            mul_le_mul (hb₁ (k + 1)) (hb₂ (k + 1)) (norm_nonneg _) hM₁.le
          have hwk : 0 ≤ ‖w‖ * ‖w‖ ^ k := mul_nonneg (norm_nonneg w) (pow_nonneg (norm_nonneg w) k)
          calc
            ‖qPochhammer a q (k + 1)‖ * ‖(qPochhammer q q (k + 1))⁻¹‖ * (‖w‖ * ‖w‖ ^ k)
              ≤ (M₁ * M₂) * (‖w‖ * ‖w‖ ^ k) := mul_le_mul_of_nonneg_right h12 hwk
            _ = (M₁ * M₂ * ‖w‖) * ‖w‖ ^ k := by ring
      _ = M₁ * M₂ * ‖w‖ * (1 - ‖w‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw]
  have hnorm0 : Tendsto (fun N : ℕ ↦ ‖q ^ N * z‖) atTop (𝓝 0) := by
    have hqN : Tendsto (fun N : ℕ ↦ ‖q‖ ^ N * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
    simpa [norm_mul, norm_pow] using hqN
  have hbound0 : Tendsto (fun N : ℕ ↦ M₁ * M₂ * ‖q ^ N * z‖ * (1 - ‖q ^ N * z‖)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 - ‖q ^ N * z‖)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub hnorm0).inv₀ (by norm_num)
    simpa using ((hnorm0.const_mul (M₁ * M₂)).mul h1)
  have hf1 : Tendsto (fun N : ℕ ↦ basicHypergeom [a] [] q (q ^ N * z)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N : ℕ ↦ basicHypergeom [a] [] q (q ^ N * z) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ hbound (q ^ N * z) ?_) hbound0
      rw [norm_mul, norm_pow]
      calc ‖q‖ ^ N * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
    simpa using hsub.add_const (1 : ℂ)
  have hz_ne : qPochhammerInf z q ≠ 0 := by
    apply qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖z * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_pow] at h1
    have hlt : ‖z‖ * ‖q‖ ^ k < 1 := by
      calc ‖z‖ * ‖q‖ ^ k ≤ ‖z‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    linarith
  have hlim : Tendsto
      (fun N : ℕ ↦ (qPochhammer (a * z) q N / qPochhammer z q N) *
        basicHypergeom [a] [] q (q ^ N * z))
      atTop (𝓝 ((qPochhammerInf (a * z) q / qPochhammerInf z q) * 1)) :=
    ((tendsto_qPochhammer_qPochhammerInf (a * z) hq).div
      (tendsto_qPochhammer_qPochhammerInf z hq) hz_ne).mul hf1
  rw [mul_one] at hlim
  have hconst : Tendsto
      (fun N : ℕ ↦ (qPochhammer (a * z) q N / qPochhammer z q N) *
        basicHypergeom [a] [] q (q ^ N * z))
      atTop (𝓝 (basicHypergeom [a] [] q z)) := by
    simpa only [← hiter] using tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

/-- **Theorem 8.3.1 (terminating case)** (`p7:thm:qbinthm`, `a = q^{-m}`).
For `q ≠ 0`, `‖q‖ < 1`, `m : ℕ`, and any `z : ℂ`:
`∑_{k=0}^m ((q^{-m}; q)_k / (q)_k) z^k = (z q^{-m}; q)_m`. -/
theorem qBinomialTheorem_terminating {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (m : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (m + 1),
      (qPochhammer (q ^ (-(m : ℤ))) q k / qPochhammer q q k) * z ^ k =
        qPochhammer (z * q ^ (-(m : ℤ))) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hqshift : q ^ (-((m + 1 : ℕ) : ℤ)) * q = q ^ (-(m : ℤ)) := by
      calc
        q ^ (-((m + 1 : ℕ) : ℤ)) * q = q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (1 : ℤ) := by rw [zpow_one]
        _ = q ^ (-(m : ℤ)) := by
          rw [← zpow_add₀ hq0]
          congr 1
          push_cast
          ring
    have hRHS : qPochhammer (z * q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1) =
        (1 - z * q ^ (-((m + 1 : ℕ) : ℤ))) * qPochhammer (z * q ^ (-(m : ℤ))) q m := by
      rw [qPochhammer_succ_left, mul_assoc, hqshift]
    rw [hRHS, ← ih, sub_mul, one_mul, Finset.mul_sum]
    let c : ℕ → ℕ → ℂ := fun n k ↦ qPochhammer (q ^ (-(n : ℤ))) q k / qPochhammer q q k
    have hc0 : ∀ n, c n 0 = 1 := fun n ↦ by simp [c]
    have hL : ∑ k ∈ Finset.range (m + 2), c (m + 1) k * z ^ k =
        1 + (∑ k ∈ Finset.range m, c (m + 1) (k + 1) * z ^ (k + 1)) +
          c (m + 1) (m + 1) * z ^ (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hc0, pow_zero, mul_one, add_comm _ 1]
    have hR1 : ∑ k ∈ Finset.range (m + 1), c m k * z ^ k =
        1 + ∑ k ∈ Finset.range m, c m (k + 1) * z ^ (k + 1) := by
      rw [Finset.sum_range_succ', hc0, pow_zero, mul_one, add_comm]
    have hR2 : ∑ k ∈ Finset.range (m + 1), z * q ^ (-((m + 1 : ℕ) : ℤ)) * (c m k * z ^ k) =
        (∑ k ∈ Finset.range m, q ^ (-((m + 1 : ℕ) : ℤ)) * c m k * z ^ (k + 1)) +
          q ^ (-((m + 1 : ℕ) : ℤ)) * c m m * z ^ (m + 1) := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
      · rw [pow_succ']; ring
      · rw [pow_succ']; ring
    have hmid : ∑ k ∈ Finset.range m, c (m + 1) (k + 1) * z ^ (k + 1) =
        (∑ k ∈ Finset.range m, c m (k + 1) * z ^ (k + 1)) -
          ∑ k ∈ Finset.range m, q ^ (-((m + 1 : ℕ) : ℤ)) * c m k * z ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hqk : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq1 k
      have hqk1 : qPochhammer q q (k + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 (k + 1)
      have hcoeff : c (m + 1) (k + 1) = c m (k + 1) - q ^ (-((m + 1 : ℕ) : ℤ)) * c m k := by
        simp only [c]
        have h1 : qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (k + 1) =
            (1 - q ^ (-((m + 1 : ℕ) : ℤ))) * qPochhammer (q ^ (-(m : ℤ))) q k := by
          rw [qPochhammer_succ_left, hqshift]
        have h2 : qPochhammer (q ^ (-(m : ℤ))) q (k + 1) =
            qPochhammer (q ^ (-(m : ℤ))) q k * (1 - q ^ (-(m : ℤ)) * q ^ k) :=
          qPochhammer_succ_right _ _ _
        have h3 : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
          rw [qPochhammer_succ_right, pow_succ']
        have hpow : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (k + 1) = q ^ (-(m : ℤ)) * q ^ k := by
          rw [pow_succ', ← mul_assoc, hqshift]
        field_simp [hqk, hqk1]
        rw [h1, h2, h3]
        linear_combination -qPochhammer (q ^ (-(m : ℤ))) q k * qPochhammer q q k * hpow
      rw [hcoeff, sub_mul]
    have htop : c (m + 1) (m + 1) = -(q ^ (-((m + 1 : ℕ) : ℤ)) * c m m) := by
      simp only [c]
      have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
      have hqm1 : qPochhammer q q (m + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 (m + 1)
      have h1 : qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1) =
          (1 - q ^ (-((m + 1 : ℕ) : ℤ))) * qPochhammer (q ^ (-(m : ℤ))) q m := by
        rw [qPochhammer_succ_left, hqshift]
      have h3 : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
        rw [qPochhammer_succ_right, pow_succ']
      have hinv : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (m + 1) = 1 := by
        rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      field_simp [hqm, hqm1]
      rw [h1, h3]
      linear_combination -qPochhammer (q ^ (-(m : ℤ))) q m * qPochhammer q q m * hinv
    calc
      ∑ k ∈ Finset.range (m + 2), c (m + 1) k * z ^ k
        = 1 + (∑ k ∈ Finset.range m, c (m + 1) (k + 1) * z ^ (k + 1)) +
            c (m + 1) (m + 1) * z ^ (m + 1) := hL
      _ = (1 + ∑ k ∈ Finset.range m, c m (k + 1) * z ^ (k + 1)) -
            ((∑ k ∈ Finset.range m, q ^ (-((m + 1 : ℕ) : ℤ)) * c m k * z ^ (k + 1)) +
              q ^ (-((m + 1 : ℕ) : ℤ)) * c m m * z ^ (m + 1)) := by
          rw [hmid, htop]
          generalize (∑ k ∈ Finset.range m, c m (k + 1) * z ^ (k + 1)) = S1,
            (∑ k ∈ Finset.range m, q ^ (-((m + 1 : ℕ) : ℤ)) * c m k * z ^ (k + 1)) = S2,
            q ^ (-((m + 1 : ℕ) : ℤ)) * c m m = T
          ring
      _ = (∑ k ∈ Finset.range (m + 1), c m k * z ^ k) -
            ∑ k ∈ Finset.range (m + 1), z * q ^ (-((m + 1 : ℕ) : ℤ)) * (c m k * z ^ k) := by
          rw [← hR1, ← hR2]

/-! ### Row 8.3.2: Euler's two expansions (`p7:cor:euler`) -/

@[simp]
theorem qPochhammer_zero_left (q : ℂ) (n : ℕ) : qPochhammer 0 q n = 1 := by
  simp [qPochhammer]

@[simp]
theorem qPochhammerInf_zero_left (q : ℂ) : qPochhammerInf 0 q = 1 := by
  simp [qPochhammerInf]

/-- **Corollary 8.3.2 (first identity)** (`p7:cor:euler`).
For `‖q‖ < 1` and `‖z‖ < 1`, `∑_{k ≥ 0} z^k / (q)_k = 1 / (z; q)_∞`. -/
theorem euler_one {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    ∑' k : ℕ, z ^ k / qPochhammer q q k = 1 / qPochhammerInf z q := by
  have h := qBinomialTheorem (a := 0) hq hz
  rw [basicHypergeom_one_zero, zero_mul, qPochhammerInf_zero_left] at h
  simpa only [qPochhammer_zero_left, one_div, inv_mul_eq_div] using h

/-- Helper: `∑_{k ≥ 0} ‖q‖^{C(k,2)} ‖z‖^k` is summable for `‖q‖ < 1` and any `z : ℂ`. -/
private theorem summable_norm_pow_choose_two {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := by
  have ht : Tendsto (fun N : ℕ ↦ ‖q‖ ^ N * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
  rw [zero_mul] at ht
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
  have hleN : ‖q‖ ^ N * ‖z‖ ≤ 1 / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) N)
      (norm_nonneg z))] at h
    exact h.le
  rw [← summable_nat_add_iff N]
  have hbound : ∀ m : ℕ, ‖q‖ ^ ((m + N).choose 2) * ‖z‖ ^ (m + N) ≤
      (‖q‖ ^ (N.choose 2) * ‖z‖ ^ N) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hch : (m + 1 + N).choose 2 = (m + N).choose 2 + (m + N) := by
        rw [show m + 1 + N = (m + N) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
          add_comm]
      have hqstep : ‖q‖ ^ (m + N) * ‖z‖ ≤ 1 / 2 := by
        calc
          ‖q‖ ^ (m + N) * ‖z‖ = ‖q‖ ^ m * (‖q‖ ^ N * ‖z‖) := by rw [pow_add]; ring
          _ ≤ 1 * (1 / 2) := mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) hleN
              (mul_nonneg (pow_nonneg (norm_nonneg q) N) (norm_nonneg z)) zero_le_one
          _ = 1 / 2 := one_mul _
      rw [hch, pow_add, show m + 1 + N = (m + N) + 1 by omega, pow_succ, pow_succ]
      calc
        ‖q‖ ^ (m + N).choose 2 * ‖q‖ ^ (m + N) * (‖z‖ ^ (m + N) * ‖z‖)
          = (‖q‖ ^ (m + N).choose 2 * ‖z‖ ^ (m + N)) * (‖q‖ ^ (m + N) * ‖z‖) := by ring
        _ ≤ ((‖q‖ ^ N.choose 2 * ‖z‖ ^ N) * (1 / 2 : ℝ) ^ m) * (1 / 2) :=
            mul_le_mul ih hqstep (mul_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg z))
              (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg z) _))
                (pow_nonneg (by norm_num) _))
        _ = (‖q‖ ^ N.choose 2 * ‖z‖ ^ N) * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by ring
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- Absolute summability of Euler's second series for `‖q‖ < 1` and all `z : ℂ`. -/
theorem euler_two_summable_norm {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖(q ^ (k.choose 2) / qPochhammer q q k) * z ^ k‖) := by
  obtain ⟨M, hM, hb⟩ := qPochhammer_self_inv_norm_bdd hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_pow_choose_two hq z).mul_left M)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, norm_pow]
  have h1 := hb k
  have h2 : 0 ≤ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by positivity
  calc
    ‖q‖ ^ k.choose 2 * ‖(qPochhammer q q k)⁻¹‖ * ‖z‖ ^ k
      = ‖(qPochhammer q q k)⁻¹‖ * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k) := by ring
    _ ≤ M * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right h1 h2

/-- Termwise identity for Euler's second functional equation `g(z) = (1 + z) g(qz)`. -/
private theorem euler_two_term_rec {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (k : ℕ) :
    (q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * z ^ (k + 1) =
    (q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * (q * z) ^ (k + 1) -
      (-z) * ((q ^ (k.choose 2) / qPochhammer q q k) * (q * z) ^ k) := by
  have hqk : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq k
  have hqk1 : qPochhammer q q (k + 1) ≠ 0 := qPochhammer_self_ne_zero hq (k + 1)
  have hqstep : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
    rw [qPochhammer_succ_right, pow_succ']
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add, mul_pow, mul_pow, pow_succ']
  field_simp [hqk, hqk1]
  rw [hqstep]
  ring

/-- Helper definition for Euler's second series. -/
private noncomputable def eulerTwoSum (q z : ℂ) : ℂ :=
  ∑' k : ℕ, (q ^ (k.choose 2) / qPochhammer q q k) * z ^ k

/-- **Corollary 8.3.2 (second identity)** (`p7:cor:euler`).
For `‖q‖ < 1` and every `z : ℂ`, `∑_{k ≥ 0} q^{C(k,2)} z^k / (q)_k = (-z; q)_∞`. -/
theorem euler_two {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    ∑' k : ℕ, (q ^ (k.choose 2) / qPochhammer q q k) * z ^ k =
      qPochhammerInf (-z) q := by
  change eulerTwoSum q z = qPochhammerInf (-z) q
  have hfe : ∀ w : ℂ, eulerTwoSum q w = (1 + w) * eulerTwoSum q (q * w) := by
    intro w
    have hs1 : Summable (fun k ↦ (q ^ (k.choose 2) / qPochhammer q q k) * w ^ k) :=
      (euler_two_summable_norm hq w).of_norm
    have hs2 : Summable (fun k ↦ (q ^ (k.choose 2) / qPochhammer q q k) * (q * w) ^ k) :=
      (euler_two_summable_norm hq (q * w)).of_norm
    simp only [eulerTwoSum]
    rw [show (1 + w : ℂ) = 1 - (-w) by ring,
      one_sub_mul_tsum hs2 (by simp) (-w), hs1.tsum_eq_zero_add]
    simp only [pow_zero, qPochhammer_zero, div_one, mul_one]
    congr 1
    exact tsum_congr (euler_two_term_rec hq w)
  have hiter : ∀ N : ℕ, eulerTwoSum q z = qPochhammer (-z) q N * eulerTwoSum q (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hfe (q ^ N * z), qPochhammer_succ_right]
      have hqNz : q * (q ^ N * z) = q ^ (N + 1) * z := by rw [pow_succ']; ring
      rw [hqNz]
      ring
  obtain ⟨M, hM, hb⟩ := qPochhammer_self_inv_norm_bdd hq
  have hsq1 : Summable (fun k : ℕ ↦ ‖q‖ ^ ((k + 1).choose 2)) := by
    have h := summable_norm_pow_choose_two hq 1
    simp only [norm_one, one_pow, mul_one] at h
    exact h.comp_injective (add_left_injective 1)
  let C : ℝ := M * ∑' k : ℕ, ‖q‖ ^ ((k + 1).choose 2)
  have hgbound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖eulerTwoSum q w - 1‖ ≤ C * ‖w‖ := by
    intro w hw
    have hs : Summable (fun k : ℕ ↦ ‖(q ^ (k.choose 2) / qPochhammer q q k) * w ^ k‖) :=
      euler_two_summable_norm hq w
    have hs_succ :
        Summable (fun k : ℕ ↦ ‖(q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * w ^ (k + 1)‖) :=
      hs.comp_injective (add_left_injective 1)
    have hdiff : eulerTwoSum q w - 1 =
        ∑' k : ℕ, (q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * w ^ (k + 1) := by
      rw [eulerTwoSum, hs.of_norm.tsum_eq_zero_add]
      simp
    rw [hdiff]
    calc
      ‖∑' k : ℕ, (q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * w ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) * w ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hs_succ
      _ ≤ ∑' k : ℕ, (M * ‖w‖) * ‖q‖ ^ ((k + 1).choose 2) := by
          apply hs_succ.tsum_le_tsum _ (hsq1.mul_left _)
          intro k
          rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, norm_pow, pow_succ']
          have hwk : ‖w‖ * ‖w‖ ^ k ≤ ‖w‖ := by
            calc ‖w‖ * ‖w‖ ^ k ≤ ‖w‖ * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (norm_nonneg w)
              _ = ‖w‖ := mul_one _
          have hinv : ‖(qPochhammer q q (k + 1))⁻¹‖ ≤ M := hb (k + 1)
          have h12 : ‖(qPochhammer q q (k + 1))⁻¹‖ * (‖w‖ * ‖w‖ ^ k) ≤ M * ‖w‖ :=
            mul_le_mul hinv hwk (by positivity) hM.le
          calc
            ‖q‖ ^ (k + 1).choose 2 * ‖(qPochhammer q q (k + 1))⁻¹‖ * (‖w‖ * ‖w‖ ^ k)
              = (‖(qPochhammer q q (k + 1))⁻¹‖ * (‖w‖ * ‖w‖ ^ k)) * ‖q‖ ^ (k + 1).choose 2 := by
                ring
            _ ≤ (M * ‖w‖) * ‖q‖ ^ (k + 1).choose 2 :=
                mul_le_mul_of_nonneg_right h12 (pow_nonneg (norm_nonneg q) _)
      _ = C * ‖w‖ := by rw [tsum_mul_left]; simp only [C]; ring
  have hnorm0 : Tendsto (fun N : ℕ ↦ ‖q ^ N * z‖) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
    simpa [norm_mul, norm_pow] using h
  have hg1 : Tendsto (fun N : ℕ ↦ eulerTwoSum q (q ^ N * z)) atTop (𝓝 1) := by
    have hev : ∀ᶠ N : ℕ in atTop, ‖eulerTwoSum q (q ^ N * z) - 1‖ ≤ C * ‖q ^ N * z‖ := by
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hnorm0 1 zero_lt_one)] with N hN
      apply hgbound
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN
      exact hN.le
    have h0 : Tendsto (fun N : ℕ ↦ eulerTwoSum q (q ^ N * z) - 1) atTop (𝓝 0) :=
      squeeze_zero_norm' hev (by simpa using hnorm0.const_mul C)
    simpa using h0.add_const (1 : ℂ)
  have hlim : Tendsto (fun N : ℕ ↦ qPochhammer (-z) q N * eulerTwoSum q (q ^ N * z)) atTop
      (𝓝 (qPochhammerInf (-z) q * 1)) :=
    (tendsto_qPochhammer_qPochhammerInf (-z) hq).mul hg1
  rw [mul_one] at hlim
  have hconst : Tendsto (fun N : ℕ ↦ qPochhammer (-z) q N * eulerTwoSum q (q ^ N * z)) atTop
      (𝓝 (eulerTwoSum q z)) := by
    simpa only [← hiter] using tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

/-! ### Row 8.3.3: `q`-Vandermonde (`p7:thm:qvdm`) -/

/-- Uniqueness of Taylor coefficients: if two power series `∑ u_k z^k` and `∑ v_k z^k` converge
absolutely and agree on `{z : ℂ | ‖z‖ < r}` (`r > 0`), then `u_n = v_n` for all `n : ℕ`. -/
theorem tsum_pow_coeff_eq {u v : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ z : ℂ, ‖z‖ < r → Summable (fun k : ℕ ↦ ‖u k * z ^ k‖))
    (hv : ∀ z : ℂ, ‖z‖ < r → Summable (fun k : ℕ ↦ ‖v k * z ^ k‖))
    (heq : ∀ z : ℂ, ‖z‖ < r → ∑' k : ℕ, u k * z ^ k = ∑' k : ℕ, v k * z ^ k) :
    ∀ n : ℕ, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let d : ℕ → ℂ := fun k ↦ u k - v k
    have hd_lt : ∀ k < n, d k = 0 := fun k hk ↦ sub_eq_zero.mpr (ih k hk)
    have hds : ∀ z : ℂ, ‖z‖ < r → Summable (fun k : ℕ ↦ ‖d k * z ^ k‖) := by
      intro z hz
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((hu z hz).add (hv z hz))
      simpa only [d, sub_mul] using norm_sub_le (u k * z ^ k) (v k * z ^ k)
    have hdz : ∀ z : ℂ, ‖z‖ < r → ∑' k : ℕ, d k * z ^ k = 0 := by
      intro z hz
      have h1 : Summable (fun k : ℕ ↦ u k * z ^ k) := (hu z hz).of_norm
      have h2 : Summable (fun k : ℕ ↦ v k * z ^ k) := (hv z hz).of_norm
      have hsub : (∑' k : ℕ, d k * z ^ k) = (∑' k : ℕ, u k * z ^ k) - ∑' k : ℕ, v k * z ^ k := by
        simp only [d, sub_mul]
        exact h1.tsum_sub h2
      rw [hsub, heq z hz, sub_self]
    have hshift : ∀ z : ℂ, ‖z‖ < r → ∑' k : ℕ, d (k + n) * z ^ (k + n) = 0 := by
      intro z hz
      have hs := (hds z hz).of_norm
      have hsplit := hs.sum_add_tsum_nat_add n
      have hfin : ∑ k ∈ Finset.range n, d k * z ^ k = 0 :=
        Finset.sum_eq_zero (fun k hk ↦ by rw [hd_lt k (Finset.mem_range.mp hk), zero_mul])
      rw [hfin, zero_add, hdz z hz] at hsplit
      exact hsplit
    have hdiv : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ∑' k : ℕ, d (k + n) * z ^ k = 0 := by
      intro z hz0 hzr
      have h0 := hshift z hzr
      have hfac : ∑' k : ℕ, d (k + n) * z ^ (k + n) = z ^ n * ∑' k : ℕ, d (k + n) * z ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        rw [pow_add]
        ring
      rw [hfac] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hz0)
    -- Bound `‖d n‖ ≤ t * S` for all `0 < t < r / 2`
    let r₀ : ℝ := r / 2
    have hr₀ : 0 < r₀ := half_pos hr
    have hr₀_lt : ‖(r₀ : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      change r / 2 < r
      linarith
    have hsr₀_shift : Summable (fun k : ℕ ↦ ‖d (k + 1 + n) * (r₀ : ℂ) ^ (k + 1 + n)‖) := by
      have h := (hds (r₀ : ℂ) hr₀_lt).comp_injective (add_left_injective (1 + n))
      simpa only [Function.comp_def, add_assoc] using h
    have hsr₀_tail : Summable (fun k : ℕ ↦ ‖d (k + 1 + n)‖ * r₀ ^ k) := by
      have hconst : r₀ ^ (1 + n) ≠ 0 := pow_ne_zero _ hr₀.ne'
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsr₀_shift.mul_left (r₀ ^ (1 + n))⁻¹)
      apply le_of_eq
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
        show k + 1 + n = k + (1 + n) by omega, pow_add r₀ k (1 + n)]
      field_simp [hconst]
    let S : ℝ := ∑' k : ℕ, ‖d (k + 1 + n)‖ * r₀ ^ k
    have hbound : ∀ t : ℝ, 0 < t → t ≤ r₀ → ‖d n‖ ≤ t * S := by
      intro t ht0 htr₀
      have htz_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have htz_lt : ‖(t : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have hr₀_lt' : r₀ < r := by change r / 2 < r; linarith
        linarith
      have hsum_t : Summable (fun k : ℕ ↦ ‖d (k + n) * (t : ℂ) ^ k‖) := by
        have hshift_t := (hds (t : ℂ) htz_lt).comp_injective (add_left_injective n)
        have htn : t ^ n ≠ 0 := pow_ne_zero n ht0.ne'
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (hshift_t.mul_left (t ^ n)⁻¹)
        apply le_of_eq
        simp only [Function.comp_def, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0.le, pow_add]
        field_simp [htn]
      have hsum_t1 : Summable (fun k : ℕ ↦ ‖d (k + 1 + n) * (t : ℂ) ^ (k + 1)‖) := by
        have h := hsum_t.comp_injective (add_left_injective 1)
        simpa only [Function.comp_def, add_assoc, add_comm 1 n] using h
      have hdn : d n = -(∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1)) := by
        have h0 := hdiv (t : ℂ) htz_ne htz_lt
        rw [hsum_t.of_norm.tsum_eq_zero_add] at h0
        simp only [zero_add, pow_zero, mul_one] at h0
        have hreidx : ∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1) =
            ∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1) := rfl
        have h0' : d n + ∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1) = 0 := by
          simpa only [add_right_comm] using h0
        exact eq_neg_of_add_eq_zero_left h0'
      rw [hdn, norm_neg]
      calc
        ‖∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1)‖
          ≤ ∑' k : ℕ, ‖d (k + 1 + n) * (t : ℂ) ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_t1
        _ ≤ ∑' k : ℕ, t * (‖d (k + 1 + n)‖ * r₀ ^ k) := by
            apply hsum_t1.tsum_le_tsum _ (hsr₀_tail.mul_left t)
            intro k
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ']
            have hpow : t ^ k ≤ r₀ ^ k := pow_le_pow_left₀ ht0.le htr₀ k
            calc
              ‖d (k + 1 + n)‖ * (t * t ^ k) = t * (‖d (k + 1 + n)‖ * t ^ k) := by ring
              _ ≤ t * (‖d (k + 1 + n)‖ * r₀ ^ k) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) ht0.le
        _ = t * S := by rw [tsum_mul_left]
    have hdn0 : ‖d n‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hS0 : 0 ≤ S := tsum_nonneg (fun _ ↦ by positivity)
      let t : ℝ := min r₀ (‖d n‖ / (2 * (S + 1)))
      have ht0 : 0 < t := lt_min hr₀ (div_pos hpos (by linarith))
      have htr₀ : t ≤ r₀ := min_le_left _ _
      have htS : t * S < ‖d n‖ := by
        have htle : t ≤ ‖d n‖ / (2 * (S + 1)) := min_le_right _ _
        calc
          t * S ≤ (‖d n‖ / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right htle hS0
          _ < (‖d n‖ / (2 * (S + 1))) * (2 * (S + 1)) := by
              apply mul_lt_mul_of_pos_left (by linarith) (div_pos hpos (by linarith))
          _ = ‖d n‖ := div_mul_cancel₀ _ (by linarith)
      linarith [hbound t ht0 htr₀]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdn0)

/-- Product reversal for finite `q`-Pochhammer symbols (`p7:thm:qvdm`, `p7:thm:qps`,
`p7:thm:baileylemma`): for `x ≠ 0`, `q ≠ 0`, `i ≤ n`,
`(x q^{n-i}; q)_i = (-x)^i q^{i(n-1) - C(i,2)} (q^{1-n}/x; q)_i`. -/
theorem qPochhammer_reverse {x q : ℂ} (hx : x ≠ 0) (hq : q ≠ 0) {i n : ℕ} (hi : i ≤ n) :
    qPochhammer (x * q ^ (n - i)) q i =
      (-x) ^ i * q ^ ((i : ℤ) * ((n : ℤ) - 1) - (i.choose 2 : ℤ)) *
        qPochhammer (q ^ ((1 : ℤ) - n) / x) q i := by
  have hrefl : qPochhammer (x * q ^ (n - i)) q i =
      ∏ m ∈ Finset.range i, (1 - x * q ^ (n - 1 - m)) := by
    rw [qPochhammer, ← Finset.prod_range_reflect (fun m ↦ 1 - x * q ^ (n - 1 - m)) i]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    have hexp : n - 1 - (i - 1 - j) = (n - i) + j := by omega
    rw [hexp, pow_add, mul_assoc]
  rw [hrefl]
  have hterm : ∀ m ∈ Finset.range i,
      1 - x * q ^ (n - 1 - m) =
        ((-x) * q ^ (((n : ℤ) - 1) - (m : ℤ))) * (1 - (q ^ ((1 : ℤ) - n) / x) * q ^ m) := by
    intro m hm
    have hm' : m < i := Finset.mem_range.mp hm
    have hmn : m + 1 ≤ n := by omega
    have hqpow : q ^ (n - 1 - m) = q ^ (((n : ℤ) - 1) - (m : ℤ)) := by
      rw [← zpow_natCast]
      congr 1
      omega
    have hinv : q ^ (((n : ℤ) - 1) - (m : ℤ)) * (q ^ ((1 : ℤ) - n) * q ^ m) = 1 := by
      rw [← zpow_natCast q m, ← zpow_add₀ hq, ← zpow_add₀ hq]
      have hexp : ((n : ℤ) - 1) - (m : ℤ) + (((1 : ℤ) - n) + (m : ℤ)) = 0 := by ring
      rw [hexp, zpow_zero]
    rw [hqpow]
    field_simp [hx]
    linear_combination -hinv
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  congr 1
  congr 1
  have hprod_zpow : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
      ∏ m ∈ s, q ^ f m = q ^ (∑ m ∈ s, f m) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]
  rw [hprod_zpow]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : ∑ m ∈ Finset.range i, (m : ℤ) = (i.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
  rw [hsum]

/-- Quotient reversal (`p7:thm:qvdm`, `p7:thm:qps`, `p7:thm:baileylemma`):
for `x ≠ 0`, `q ≠ 0`, `i ≤ n`, `(q)_n ≠ 0`, `(q^{1-n}/x)_i ≠ 0`,
`(x)_{n-i} / (q)_{n-i} = ((x)_n / (q)_n) * ((q^{-n})_i * q^i * x^{-i} / (q^{1-n}/x)_i)`. -/
theorem qPochhammer_sub_div {x q : ℂ} (hx : x ≠ 0) (hq : q ≠ 0) {i n : ℕ} (hi : i ≤ n)
    (hqn : qPochhammer q q n ≠ 0) (hrev : qPochhammer (q ^ ((1 : ℤ) - n) / x) q i ≠ 0) :
    qPochhammer x q (n - i) / qPochhammer q q (n - i) =
      (qPochhammer x q n / qPochhammer q q n) *
        (qPochhammer (q ^ (-(n : ℤ))) q i * q ^ i * x ^ (-(i : ℤ)) /
          qPochhammer (q ^ ((1 : ℤ) - n) / x) q i) := by
  have hsplit : qPochhammer x q n =
      qPochhammer x q (n - i) * qPochhammer (x * q ^ (n - i)) q i := by
    have h := qPochhammer_split x q (Nat.sub_le n i)
    rwa [Nat.sub_sub_self hi] at h
  have hrev_eq := qPochhammer_reverse hx hq hi
  have hrev_ne : qPochhammer (x * q ^ (n - i)) q i ≠ 0 := by
    rw [hrev_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero i (neg_ne_zero.mpr hx)) (zpow_ne_zero _ hq)) hrev
  have h1 := one_div_qPochhammer_sub hq hi hqn
  have hqni_ne : qPochhammer q q (n - i) ≠ 0 := qPochhammer_ne_zero_of_le (Nat.sub_le n i) hqn
  have hxni : qPochhammer x q (n - i) = qPochhammer x q n / qPochhammer (x * q ^ (n - i)) q i :=
    eq_div_of_mul_eq hrev_ne hsplit.symm
  rw [div_eq_mul_one_div, hxni, h1, hrev_eq]
  have hneg : (-x) ^ i = (-1 : ℂ) ^ i * x ^ i := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ i) = 1 := by
    rw [← mul_pow]; norm_num
  have hpow : q ^ ((n * i : ℤ) - (i.choose 2 : ℤ)) =
      q ^ ((i : ℤ) * ((n : ℤ) - 1) - (i.choose 2 : ℤ)) * q ^ i := by
    rw [← zpow_natCast q i, ← zpow_add₀ hq]
    congr 1
    ring
  rw [hneg, hpow, zpow_neg x (i : ℤ), zpow_natCast]
  have hxi_ne : x ^ i ≠ 0 := pow_ne_zero i hx
  have hqpow_ne : q ^ ((i : ℤ) * ((n : ℤ) - 1) - (i.choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ hq
  have hm1_ne : (-1 : ℂ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  field_simp [hqn, hrev, hxi_ne, hqpow_ne, hm1_ne]

/-- Cauchy product coefficient identity from `q`-binomial theorem (`p7:thm:qvdm`). -/
private theorem qBinomial_cauchy_coeff {a c q : ℂ} (hq : ‖q‖ < 1) (hc0 : c ≠ 0) (n : ℕ) :
    qPochhammer a q n / qPochhammer q q n =
      ∑ i ∈ Finset.range (n + 1),
        (qPochhammer (a / c) q i * c ^ i / qPochhammer q q i) *
          (qPochhammer c q (n - i) / qPochhammer q q (n - i)) := by
  let r : ℝ := min 1 ‖c‖⁻¹
  have hr : 0 < r := lt_min zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr hc0))
  have hzr1 : ∀ z : ℂ, ‖z‖ < r → ‖z‖ < 1 := fun z hz ↦ lt_of_lt_of_le hz (min_le_left _ _)
  have hcz : ∀ z : ℂ, ‖z‖ < r → ‖c * z‖ < 1 := by
    intro z hz
    rw [norm_mul]
    have hle : ‖z‖ < ‖c‖⁻¹ := lt_of_lt_of_le hz (min_le_right _ _)
    calc
      ‖c‖ * ‖z‖ < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left hle (norm_pos_iff.mpr hc0)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc0)
  have hu : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦ ‖(qPochhammer a q k / qPochhammer q q k) * z ^ k‖) :=
    fun z hz ↦ qBinomial_summable_norm a hq (hzr1 z hz)
  have hf1 : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦ ‖(qPochhammer (a / c) q k * c ^ k / qPochhammer q q k) * z ^ k‖) := by
    intro z hz
    have h := qBinomial_summable_norm (a / c) hq (hcz z hz)
    refine h.congr (fun k ↦ ?_)
    rw [mul_pow]
    congr 1
    ring
  have hf2 : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦ ‖(qPochhammer c q k / qPochhammer q q k) * z ^ k‖) :=
    fun z hz ↦ qBinomial_summable_norm c hq (hzr1 z hz)
  have hv : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦
        ‖(∑ i ∈ Finset.range (k + 1),
          (qPochhammer (a / c) q i * c ^ i / qPochhammer q q i) *
            (qPochhammer c q (k - i) / qPochhammer q q (k - i))) * z ^ k‖) := by
    intro z hz
    have hcp := summable_norm_sum_mul_range_of_summable_norm (hf1 z hz) (hf2 z hz)
    refine hcp.congr (fun k ↦ ?_)
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : z ^ i * z ^ (k - i) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
    linear_combination
      (qPochhammer (a / c) q i * c ^ i / qPochhammer q q i) *
        (qPochhammer c q (k - i) / qPochhammer q q (k - i)) * hpow
  refine tsum_pow_coeff_eq hr hu hv (fun z hz ↦ ?_) n
  have h1 := qBinomialTheorem (a := a) hq (hzr1 z hz)
  have h2 := qBinomialTheorem (a := a / c) hq (hcz z hz)
  have h3 := qBinomialTheorem (a := c) hq (hzr1 z hz)
  rw [basicHypergeom_one_zero] at h1 h2 h3
  have hcz_ne : qPochhammerInf (c * z) q ≠ 0 := by
    apply qPochhammerInf_ne_zero hq
    intro k hk
    have hnorm : ‖c * z * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_pow] at hnorm
    have hlt : ‖c * z‖ * ‖q‖ ^ k < 1 := by
      calc ‖c * z‖ * ‖q‖ ^ k ≤ ‖c * z‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
        _ = ‖c * z‖ := mul_one _
        _ < 1 := hcz z hz
    linarith
  have hprod : qPochhammerInf (a * z) q / qPochhammerInf z q =
      (qPochhammerInf ((a / c) * (c * z)) q / qPochhammerInf (c * z) q) *
        (qPochhammerInf (c * z) q / qPochhammerInf z q) := by
    rw [show (a / c) * (c * z) = a * z by field_simp [hc0]]
    rw [div_mul_div_cancel₀ hcz_ne]
  have h2' : ∑' k : ℕ, (qPochhammer (a / c) q k * c ^ k / qPochhammer q q k) * z ^ k =
      qPochhammerInf ((a / c) * (c * z)) q / qPochhammerInf (c * z) q := by
    rw [← h2]
    apply tsum_congr
    intro k
    rw [mul_pow]
    ring
  rw [h1, hprod, ← h2', ← h3,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hf1 z hz) (hf2 z hz)]
  apply tsum_congr
  intro k
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : z ^ i * z ^ (k - i) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
  linear_combination
    (qPochhammer (a / c) q i * c ^ i / qPochhammer q q i) *
      (qPochhammer c q (k - i) / qPochhammer q q (k - i)) * hpow

/-- Helper: `q`-Vandermonde in finite-sum form for `c ≠ 0`. -/
private theorem qVandermonde_sum_ne_zero {a c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ)
    (ha : a ≠ 0) (hc0 : c ≠ 0) (hc : qPochhammer c q n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
        (qPochhammer q q k * qPochhammer c q k)) * q ^ k =
      (qPochhammer (c / a) q n / qPochhammer c q n) * a ^ n := by
  let y : ℂ := q ^ ((1 : ℤ) - n) / c
  have hy0 : y ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) hc0
  have hqn : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
  have hqy : q ^ ((1 : ℤ) - n) / y = c := by
    simp only [y]
    field_simp [hc0, zpow_ne_zero ((1 : ℤ) - n) hq0]
  have hyrev : qPochhammer y q n =
      (-y) ^ n * q ^ ((n : ℤ) * ((n : ℤ) - 1) - (n.choose 2 : ℤ)) * qPochhammer c q n := by
    have h := qPochhammer_reverse hy0 hq0 (le_refl n)
    simpa only [Nat.sub_self, pow_zero, mul_one, hqy] using h
  have hyn_ne : qPochhammer y q n ≠ 0 := by
    rw [hyrev]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr hy0)) (zpow_ne_zero _ hq0)) hc
  have hcauchy := qBinomial_cauchy_coeff (a := a * y) (c := y) hq1 hy0 n
  have hay_div : a * y / y = a := mul_div_cancel_right₀ a hy0
  rw [hay_div] at hcauchy
  have hsum_eq :
      ∑ i ∈ Finset.range (n + 1),
        (qPochhammer a q i * y ^ i / qPochhammer q q i) *
          (qPochhammer y q (n - i) / qPochhammer q q (n - i)) =
      (qPochhammer y q n / qPochhammer q q n) *
        ∑ i ∈ Finset.range (n + 1),
          (qPochhammer a q i * qPochhammer (q ^ (-(n : ℤ))) q i /
            (qPochhammer q q i * qPochhammer c q i)) * q ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hci_ne : qPochhammer c q i ≠ 0 := qPochhammer_ne_zero_of_le hin hc
    have hsub := qPochhammer_sub_div hy0 hq0 hin hqn (by rwa [hqy])
    rw [hqy] at hsub
    rw [hsub, zpow_neg y (i : ℤ), zpow_natCast]
    have hyi_ne : y ^ i ≠ 0 := pow_ne_zero i hy0
    have hqi_ne : qPochhammer q q i ≠ 0 := qPochhammer_self_ne_zero hq1 i
    field_simp [hqn, hqi_ne, hci_ne, hyi_ne]
  rw [hsum_eq] at hcauchy
  have hLHS : qPochhammer (a * y) q n / qPochhammer y q n =
      (qPochhammer (c / a) q n / qPochhammer c q n) * a ^ n := by
    have hay0 : a * y ≠ 0 := mul_ne_zero ha hy0
    have hqay : q ^ ((1 : ℤ) - n) / (a * y) = c / a := by
      simp only [y]
      field_simp [ha, hc0, zpow_ne_zero ((1 : ℤ) - n) hq0]
    have hayrev : qPochhammer (a * y) q n =
        (-(a * y)) ^ n * q ^ ((n : ℤ) * ((n : ℤ) - 1) - (n.choose 2 : ℤ)) *
          qPochhammer (c / a) q n := by
      have h := qPochhammer_reverse hay0 hq0 (le_refl n)
      simpa only [Nat.sub_self, pow_zero, mul_one, hqay] using h
    rw [hayrev, hyrev]
    have hneg_ay : (-(a * y)) ^ n = (-y) ^ n * a ^ n := by
      rw [show -(a * y) = (-y) * a by ring, mul_pow]
    rw [hneg_ay]
    have hny_ne : (-y) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hy0)
    have hqpow_ne : q ^ ((n : ℤ) * ((n : ℤ) - 1) - (n.choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
    field_simp [hc, hny_ne, hqpow_ne]
  have hfac_ne : qPochhammer y q n / qPochhammer q q n ≠ 0 := div_ne_zero hyn_ne hqn
  calc
    ∑ k ∈ Finset.range (n + 1),
        (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
          (qPochhammer q q k * qPochhammer c q k)) * q ^ k
      = (qPochhammer (a * y) q n / qPochhammer q q n) /
          (qPochhammer y q n / qPochhammer q q n) := by
          rw [hcauchy, mul_div_cancel_left₀ _ hfac_ne]
    _ = qPochhammer (a * y) q n / qPochhammer y q n := by field_simp [hqn, hyn_ne]
    _ = (qPochhammer (c / a) q n / qPochhammer c q n) * a ^ n := hLHS

/-- **Theorem 8.3.3** (`p7:thm:qvdm`). `q`-Vandermonde summation:
for `q ≠ 0`, `‖q‖ < 1`, `a ≠ 0`, and `(c; q)_n ≠ 0`,
`₂φ₁[a, q^{-n}; c; q, q] = ((c/a; q)_n / (c; q)_n) a^n`. -/
theorem qVandermonde {a c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ)
    (ha : a ≠ 0) (hc : qPochhammer c q n ≠ 0) :
    basicHypergeom [a, q ^ (-(n : ℤ))] [c] q q =
      (qPochhammer (c / a) q n / qPochhammer c q n) * a ^ n := by
  have htsum : basicHypergeom [a, q ^ (-(n : ℤ))] [c] q q =
      ∑ k ∈ Finset.range (n + 1),
        (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
          (qPochhammer q q k * qPochhammer c q k)) * q ^ k := by
    simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      List.length_cons, List.length_nil]
    have hexp : (1 + (0 + 1 : ℕ) : ℤ) - ((0 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
    simp only [hexp, zpow_zero, mul_one]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    have hlt : n < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [qPochhammer_neg_of_gt hq0 hlt]
    simp
  rw [htsum]
  by_cases hc0 : c = 0
  · subst hc0
    let seq : ℕ → ℂ := fun m ↦ ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hseq0 : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [seq, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hcont_poch : ∀ k : ℕ, Continuous (fun x : ℂ ↦ qPochhammer x q k) := fun k ↦ by
      unfold qPochhammer
      fun_prop
    have hL : Tendsto (fun m : ℕ ↦
        ∑ k ∈ Finset.range (n + 1),
          (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer (seq m) q k)) * q ^ k)
        atTop (𝓝 (∑ k ∈ Finset.range (n + 1),
          (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer 0 q k)) * q ^ k)) := by
      have hterm : ∀ k : ℕ, Tendsto (fun m : ℕ ↦
          (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer (seq m) q k)) * q ^ k)
          atTop (𝓝 ((qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer 0 q k)) * q ^ k)) := by
        intro k
        have hden : qPochhammer q q k * qPochhammer 0 q k ≠ 0 := by
          rw [qPochhammer_zero_left, mul_one]
          exact qPochhammer_self_ne_zero hq1 k
        exact (tendsto_const_nhds.div
          (tendsto_const_nhds.mul
            ((hcont_poch k).continuousAt.tendsto.comp hseq0)) hden).mul_const _
      have hsum : ∀ s : Finset ℕ, Tendsto (fun m : ℕ ↦
          ∑ k ∈ s, (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer (seq m) q k)) * q ^ k)
          atTop (𝓝 (∑ k ∈ s, (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer 0 q k)) * q ^ k)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          simpa only [Finset.sum_insert hk] using (hterm k).add ih
      exact hsum (Finset.range (n + 1))
    have hR : Tendsto (fun m : ℕ ↦
        (qPochhammer (seq m / a) q n / qPochhammer (seq m) q n) * a ^ n)
        atTop (𝓝 ((qPochhammer (0 / a) q n / qPochhammer 0 q n) * a ^ n)) := by
      have hnum : Tendsto (fun m : ℕ ↦ qPochhammer (seq m / a) q n) atTop
          (𝓝 (qPochhammer (0 / a) q n)) :=
        (hcont_poch n).continuousAt.tendsto.comp (hseq0.div_const a)
      have hden : Tendsto (fun m : ℕ ↦ qPochhammer (seq m) q n) atTop (𝓝 (qPochhammer 0 q n)) :=
        (hcont_poch n).continuousAt.tendsto.comp hseq0
      exact (hnum.div hden (by simp)).mul_const _
    have heq_m : ∀ m : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          (qPochhammer a q k * qPochhammer (q ^ (-(n : ℤ))) q k /
            (qPochhammer q q k * qPochhammer (seq m) q k)) * q ^ k =
        (qPochhammer (seq m / a) q n / qPochhammer (seq m) q n) * a ^ n := by
      intro m
      have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
      have hsm_ne : seq m ≠ 0 := by
        simp only [seq, ne_eq, Complex.ofReal_eq_zero]
        exact hpos.ne'
      have hsm_lt : ‖seq m‖ < 1 := by
        simp only [seq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        rw [inv_lt_one_iff₀]
        right
        linarith
      have hsm_poch : qPochhammer (seq m) q n ≠ 0 := by
        apply qPochhammer_ne_zero
        intro k _ hk
        have h1 : ‖seq m * q ^ k‖ = 1 := by rw [hk, norm_one]
        rw [norm_mul, norm_pow] at h1
        have hlt : ‖seq m‖ * ‖q‖ ^ k < 1 := by
          calc ‖seq m‖ * ‖q‖ ^ k ≤ ‖seq m‖ * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq1.le) (norm_nonneg _)
            _ = ‖seq m‖ := mul_one _
            _ < 1 := hsm_lt
        linarith
      exact qVandermonde_sum_ne_zero hq0 hq1 n ha hsm_ne hsm_poch
    exact tendsto_nhds_unique hL (by simpa only [← heq_m] using hR)
  · exact qVandermonde_sum_ne_zero hq0 hq1 n ha hc0 hc

/-! ### Row 8.3.4: Heine's transformation (`p7:thm:heine`) -/

/-- Explicit series form of `₂φ₁[a, b; c; q, z]`. -/
theorem basicHypergeom_two_one (a b c q z : ℂ) :
    basicHypergeom [a, b] [c] q z =
      ∑' k : ℕ, (qPochhammer a q k * qPochhammer b q k /
        (qPochhammer q q k * qPochhammer c q k)) * z ^ k := by
  simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
    List.length_cons, List.length_nil]
  have hexp : (1 + (0 + 1 : ℕ) : ℤ) - ((0 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
  simp only [hexp, zpow_zero, mul_one]

/-- Helper: if `‖x‖ < 1` and `‖q‖ < 1`, then `(x; q)_∞ ≠ 0`. -/
theorem qPochhammerInf_ne_zero_of_norm_lt_one {x q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    qPochhammerInf x q ≠ 0 := by
  apply qPochhammerInf_ne_zero hq
  intro m hm
  have h1 : ‖x * q ^ m‖ = 1 := by rw [hm, norm_one]
  rw [norm_mul, norm_pow] at h1
  have hlt : ‖x‖ * ‖q‖ ^ m < 1 := by
    calc ‖x‖ * ‖q‖ ^ m ≤ ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ < 1 := hx
  linarith

/-- Helper double-series term for Heine's transformation (`p7:thm:heine`). -/
private noncomputable def heineTerm (a b c q z : ℂ) (k m : ℕ) : ℂ :=
  (qPochhammer a q k / qPochhammer q q k) * (qPochhammer (c / b) q m / qPochhammer q q m) *
    z ^ k * b ^ m * q ^ (k * m)

private theorem heineTerm_summable {a b c q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb1 : ‖b‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ heineTerm a b c q z p.1 p.2) := by
  have h1 := qBinomial_summable_norm a hq hz
  have h2 := qBinomial_summable_norm (c / b) hq hb1
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖heineTerm a b c q z p.1 p.2‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (h1.mul_norm h2)
    simp only [heineTerm, norm_mul, norm_pow]
    have hqle : ‖q‖ ^ (p.1 * p.2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hrest : 0 ≤ ‖qPochhammer a q p.1 / qPochhammer q q p.1‖ *
        ‖qPochhammer (c / b) q p.2 / qPochhammer q q p.2‖ * ‖z‖ ^ p.1 * ‖b‖ ^ p.2 := by
      positivity
    calc
      ‖qPochhammer a q p.1 / qPochhammer q q p.1‖ *
          ‖qPochhammer (c / b) q p.2 / qPochhammer q q p.2‖ *
          ‖z‖ ^ p.1 * ‖b‖ ^ p.2 * ‖q‖ ^ (p.1 * p.2)
        ≤ ‖qPochhammer a q p.1 / qPochhammer q q p.1‖ *
          ‖qPochhammer (c / b) q p.2 / qPochhammer q q p.2‖ *
          ‖z‖ ^ p.1 * ‖b‖ ^ p.2 * 1 := mul_le_mul_of_nonneg_left hqle hrest
      _ = ‖qPochhammer a q p.1 / qPochhammer q q p.1‖ * ‖z‖ ^ p.1 *
          (‖qPochhammer (c / b) q p.2 / qPochhammer q q p.2‖ * ‖b‖ ^ p.2) := by ring
  exact hnorm.of_norm

private theorem heine_inner_m {a b c q z : ℂ} (hq : ‖q‖ < 1) (hb0 : 0 < ‖b‖) (hb1 : ‖b‖ < 1)
    (k : ℕ) :
    ∑' m : ℕ, heineTerm a b c q z k m =
      (qPochhammer a q k / qPochhammer q q k) * z ^ k *
        (qPochhammerInf (c * q ^ k) q / qPochhammerInf (b * q ^ k) q) := by
  have hb_ne : b ≠ 0 := norm_pos_iff.mp hb0
  have hbk_lt : ‖b * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖b‖ * ‖q‖ ^ k ≤ ‖b‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg b)
      _ = ‖b‖ := mul_one _
      _ < 1 := hb1
  have hqb := qBinomialTheorem (a := c / b) hq hbk_lt
  rw [basicHypergeom_one_zero] at hqb
  have hcb : (c / b) * (b * q ^ k) = c * q ^ k := by field_simp [hb_ne]
  rw [hcb] at hqb
  rw [← hqb, ← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [heineTerm]
  rw [mul_pow, ← pow_mul]
  ring

private theorem heine_inner_k {a b c q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (m : ℕ) :
    ∑' k : ℕ, heineTerm a b c q z k m =
      (qPochhammer (c / b) q m / qPochhammer q q m) * b ^ m *
        (qPochhammerInf (a * z * q ^ m) q / qPochhammerInf (z * q ^ m) q) := by
  have hzm_lt : ‖z * q ^ m‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ * ‖q‖ ^ m ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ < 1 := hz
  have hqb := qBinomialTheorem (a := a) hq hzm_lt
  rw [basicHypergeom_one_zero] at hqb
  rw [← mul_assoc] at hqb
  rw [← hqb, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [heineTerm]
  rw [mul_pow, ← pow_mul, mul_comm m k]
  ring

theorem tsum_comm_of_summable_prod {f : ℕ → ℕ → ℂ}
    (h : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    ∑' k : ℕ, ∑' m : ℕ, f k m = ∑' m : ℕ, ∑' k : ℕ, f k m := by
  have h1 : ∀ k : ℕ, Summable (fun m : ℕ ↦ f k m) := fun k ↦
    h.comp_injective (i := fun m : ℕ ↦ (k, m)) (fun _ _ hm ↦ (Prod.mk.inj hm).2)
  have h2 : ∀ m : ℕ, Summable (fun k : ℕ ↦ f k m) := fun m ↦
    h.comp_injective (i := fun k : ℕ ↦ (k, m)) (fun _ _ hk ↦ (Prod.mk.inj hk).1)
  exact (h.tsum_comm' h1 h2).symm

private theorem heineTerm_tsum_comm {a b c q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb1 : ‖b‖ < 1) :
    ∑' k : ℕ, ∑' m : ℕ, heineTerm a b c q z k m =
      ∑' m : ℕ, ∑' k : ℕ, heineTerm a b c q z k m :=
  tsum_comm_of_summable_prod (heineTerm_summable (a := a) (b := b) (c := c) hq hz hb1)

private theorem heine_lhs_alg {A bk ck qk zk B C Bk Ck : ℂ}
    (hqk : qk ≠ 0) (hck : ck ≠ 0) (hBk : Bk ≠ 0) (hC : C ≠ 0)
    (hsb : B = bk * Bk) (hsc : C = ck * Ck) :
    A * bk / (qk * ck) * zk = B / C * (A / qk * zk * (Ck / Bk)) := by
  rw [hsb, hsc]
  have hCk : Ck ≠ 0 := right_ne_zero_of_mul (hsc ▸ hC)
  field_simp [hqk, hck, hBk, hCk]

private theorem heine_rhs_alg {A zm azm qm bm AZ Z AZm Zm : ℂ}
    (hqm : qm ≠ 0) (hazm : azm ≠ 0) (hZm : Zm ≠ 0) (hZ : Z ≠ 0)
    (hsaz : AZ = azm * AZm) (hsz : Z = zm * Zm) :
    A / qm * bm * (AZm / Zm) = AZ / Z * (A * zm / (qm * azm) * bm) := by
  rw [hsaz, hsz]
  have hzm : zm ≠ 0 := left_ne_zero_of_mul (hsz ▸ hZ)
  field_simp [hqm, hazm, hZm, hzm]

/-- **Theorem 8.3.4** (`p7:thm:heine`). Heine's transformation:
for `‖q‖ < 1`, `‖z‖ < 1`, `0 < ‖b‖ < 1`, and `c, az ∉ {q^{-m} : m ≥ 0}`,
`₂φ₁[a, b; c; q, z] = ((b, az; q)_∞ / (c, z; q)_∞) ₂φ₁[c/b, z; az; q, b]`. -/
theorem heine {a b c q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb0 : 0 < ‖b‖) (hb1 : ‖b‖ < 1)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (haz : ∀ m : ℕ, a * z * q ^ m ≠ 1) :
    basicHypergeom [a, b] [c] q z =
      (qPochhammerInfList [b, a * z] q / qPochhammerInfList [c, z] q) *
        basicHypergeom [c / b, z] [a * z] q b := by
  have hc_inf : qPochhammerInf c q ≠ 0 := qPochhammerInf_ne_zero hq hc
  have hz_inf : qPochhammerInf z q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hcomm := heineTerm_tsum_comm (a := a) (b := b) (c := c) hq hz hb1
  have hLHS : basicHypergeom [a, b] [c] q z =
      (qPochhammerInf b q / qPochhammerInf c q) *
        ∑' k : ℕ, ∑' m : ℕ, heineTerm a b c q z k m := by
    rw [basicHypergeom_two_one, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [heine_inner_m hq hb0 hb1 k]
    have hbk_lt : ‖b * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖b‖ * ‖q‖ ^ k ≤ ‖b‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg b)
        _ = ‖b‖ := mul_one _
        _ < 1 := hb1
    exact heine_lhs_alg (qPochhammer_self_ne_zero hq k)
      (qPochhammer_ne_zero (fun j _ ↦ hc j))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hbk_lt) hc_inf
      (qPochhammerInf_split b hq k) (qPochhammerInf_split c hq k)
  have hRHS : ∑' m : ℕ, ∑' k : ℕ, heineTerm a b c q z k m =
      (qPochhammerInf (a * z) q / qPochhammerInf z q) *
        basicHypergeom [c / b, z] [a * z] q b := by
    rw [basicHypergeom_two_one, ← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [heine_inner_k hq hz m]
    have hzm_lt : ‖z * q ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ * ‖q‖ ^ m ≤ ‖z‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    exact heine_rhs_alg (qPochhammer_self_ne_zero hq m)
      (qPochhammer_ne_zero (fun j _ ↦ haz j))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hzm_lt) hz_inf
      (qPochhammerInf_split (a * z) hq m) (qPochhammerInf_split z hq m)
  rw [hLHS, hcomm, hRHS]
  simp only [qPochhammerInfList_cons, qPochhammerInfList_nil, mul_one]
  ring

/-! ### Row 8.3.5: `q`-Gauss summation (`p7:thm:qgauss`) -/

/-- `x ↦ (x; q)_∞` is entire on `ℂ` for `‖q‖ < 1`. -/
theorem differentiable_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun x : ℂ ↦ qPochhammerInf x q) := by
  have heq : (fun x : ℂ ↦ qPochhammerInf x q) =
      fun x : ℂ ↦ ∑' k : ℕ, (q ^ (k.choose 2) / qPochhammer q q k) * (-x) ^ k := by
    funext x
    have h := euler_two hq (-x)
    simpa only [neg_neg] using h.symm
  rw [heq]
  intro x₀
  let R : ℝ := ‖x₀‖ + 1
  have hR : 0 < R := by positivity
  have hx₀ : x₀ ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, R]
    linarith
  have hdiff : DifferentiableOn ℂ
      (fun x : ℂ ↦ ∑' k : ℕ, (q ^ (k.choose 2) / qPochhammer q q k) * (-x) ^ k)
      (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (euler_two_summable_norm hq (R : ℂ))
      (fun k ↦ by fun_prop) Metric.isOpen_ball (fun k w hw ↦ ?_)
    simp only [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (norm_nonneg _)
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hx₀)

/-- Helper polynomial `∏_{j < k} (w - q^j)` for the analytic continuation of `q`-Gauss. -/
private def qGaussPoly (q : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, (w - q ^ j)

private theorem qGaussPoly_inv {q w : ℂ} (hw : w ≠ 0) (k : ℕ) :
    qPochhammer w⁻¹ q k * w ^ k = qGaussPoly q k w := by
  rw [qPochhammer, qGaussPoly]
  have hwk : w ^ k = ∏ _j ∈ Finset.range k, w := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hwk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  field_simp [hw]

private theorem qGaussPoly_norm_le {q w : ℂ} (hq : ‖q‖ < 1) {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ < r) (k : ℕ) :
    ‖qGaussPoly q k w‖ ≤ Real.exp ((1 - ‖q‖)⁻¹ / r) * r ^ k := by
  rw [qGaussPoly, norm_prod]
  have hfac : ∀ j ∈ Finset.range k, ‖w - q ^ j‖ ≤ r * Real.exp (‖q‖ ^ j / r) := by
    intro j _
    calc
      ‖w - q ^ j‖ ≤ ‖w‖ + ‖q ^ j‖ := norm_sub_le _ _
      _ = ‖w‖ + ‖q‖ ^ j := by rw [norm_pow]
      _ ≤ r + ‖q‖ ^ j := by linarith
      _ = r * (1 + ‖q‖ ^ j / r) := by field_simp [hr.ne']
      _ ≤ r * Real.exp (‖q‖ ^ j / r) := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          linarith [Real.add_one_le_exp (‖q‖ ^ j / r)]
  have hprod_le : ∏ j ∈ Finset.range k, ‖w - q ^ j‖ ≤
      ∏ j ∈ Finset.range k, (r * Real.exp (‖q‖ ^ j / r)) := by
    gcongr with j hj
    exact hfac j hj
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum] at hprod_le
  have hsum_le : ∑ j ∈ Finset.range k, ‖q‖ ^ j / r ≤ (1 - ‖q‖)⁻¹ / r := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hr.le
    calc
      ∑ j ∈ Finset.range k, ‖q‖ ^ j ≤ ∑' j : ℕ, ‖q‖ ^ j :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = (1 - ‖q‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg q) hq
  calc
    ∏ j ∈ Finset.range k, ‖w - q ^ j‖
      ≤ r ^ k * Real.exp (∑ j ∈ Finset.range k, ‖q‖ ^ j / r) := hprod_le
    _ ≤ r ^ k * Real.exp ((1 - ‖q‖)⁻¹ / r) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (pow_nonneg hr.le k)
    _ = Real.exp ((1 - ‖q‖)⁻¹ / r) * r ^ k := mul_comm _ _

/-- Holomorphic `w = b⁻¹` version of the `q`-Gauss series on `Metric.ball 0 (‖x‖ / ‖c‖)`. -/
private noncomputable def qGaussSeries (x c q w : ℂ) : ℂ :=
  ∑' k : ℕ,
    (qPochhammer x q k * qGaussPoly q k w / (qPochhammer q q k * qPochhammer c q k)) *
      (c / x) ^ k

private theorem qGaussSeries_eq_basicHypergeom {x c q w : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) :
    qGaussSeries x c q w = basicHypergeom [x, w⁻¹] [c] q (c / (x * w⁻¹)) := by
  rw [qGaussSeries, basicHypergeom_two_one]
  apply tsum_congr
  intro k
  have harg : c / (x * w⁻¹) = (c / x) * w := by field_simp [hx, hw]
  rw [harg, mul_pow, ← qGaussPoly_inv hw k]
  ring

private theorem qGaussSeries_eq_basicHypergeom_comm {x c q w : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) :
    qGaussSeries x c q w = basicHypergeom [w⁻¹, x] [c] q (c / (w⁻¹ * x)) := by
  rw [qGaussSeries_eq_basicHypergeom hx hw, basicHypergeom_two_one, basicHypergeom_two_one]
  apply tsum_congr
  intro k
  rw [mul_comm (qPochhammer x q k), mul_comm x w⁻¹]

private theorem qGaussSeries_differentiableOn {x c q : ℂ} (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hc0 : c ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1) :
    DifferentiableOn ℂ (qGaussSeries x c q) (Metric.ball 0 (‖x‖ / ‖c‖)) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := qPochhammer_norm_bdd x hq
  obtain ⟨M₂, hM₂, hb₂⟩ := qPochhammer_self_inv_norm_bdd hq
  obtain ⟨M₃, hM₃, hb₃⟩ := qPochhammer_inv_norm_bdd hq hc
  intro w₀ hw₀
  simp only [Metric.mem_ball, dist_zero_right] at hw₀
  have hRpos : 0 < ‖x‖ / ‖c‖ := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hc0)
  let r : ℝ := (‖w₀‖ + ‖x‖ / ‖c‖) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ ‖w₀‖ := norm_nonneg w₀
    dsimp only [r]; linarith
  have hw₀_r : w₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right, r]; linarith
  have hr_lt : r < ‖x‖ / ‖c‖ := by dsimp only [r]; linarith
  have hratio_lt : r * ‖c / x‖ < 1 := by
    rw [norm_div]
    have hcx : 0 < ‖c‖ / ‖x‖ := div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hx)
    calc
      r * (‖c‖ / ‖x‖) < (‖x‖ / ‖c‖) * (‖c‖ / ‖x‖) := mul_lt_mul_of_pos_right hr_lt hcx
      _ = 1 := by field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hc0]
  let C : ℝ := M₁ * M₂ * M₃ * Real.exp ((1 - ‖q‖)⁻¹ / r)
  have hsumm : Summable (fun k : ℕ ↦ C * (r * ‖c / x‖) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left C
  have hdiff_r : DifferentiableOn ℂ (qGaussSeries x c q) (Metric.ball 0 r) := by
    unfold qGaussSeries
    refine Complex.differentiableOn_tsum_of_summable_norm hsumm (fun k ↦ ?_) Metric.isOpen_ball
      (fun k w hw ↦ ?_)
    · unfold qGaussPoly
      fun_prop
    · simp only [Metric.mem_ball, dist_zero_right] at hw
      have hpoly := qGaussPoly_norm_le hq hr_pos hw k
      rw [norm_mul, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, mul_pow]
      have h1 : ‖qPochhammer x q k‖ ≤ M₁ := hb₁ k
      have h2 : ‖(qPochhammer q q k)⁻¹‖ ≤ M₂ := hb₂ k
      have h3 : ‖(qPochhammer c q k)⁻¹‖ ≤ M₃ := hb₃ k
      have h12 : ‖qPochhammer x q k‖ * ‖qGaussPoly q k w‖ ≤
          M₁ * (Real.exp ((1 - ‖q‖)⁻¹ / r) * r ^ k) :=
        mul_le_mul h1 hpoly (norm_nonneg _) hM₁.le
      have h23 : ‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖ ≤ M₂ * M₃ :=
        mul_le_mul h2 h3 (norm_nonneg _) hM₂.le
      have h123 : (‖qPochhammer x q k‖ * ‖qGaussPoly q k w‖) *
            (‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖) ≤
          (M₁ * (Real.exp ((1 - ‖q‖)⁻¹ / r) * r ^ k)) * (M₂ * M₃) :=
        mul_le_mul h12 h23 (by positivity) (by positivity)
      calc
        ‖qPochhammer x q k‖ * ‖qGaussPoly q k w‖ *
            (‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖) * ‖c / x‖ ^ k
          ≤ (M₁ * (Real.exp ((1 - ‖q‖)⁻¹ / r) * r ^ k)) * (M₂ * M₃) * ‖c / x‖ ^ k :=
            mul_le_mul_of_nonneg_right h123 (pow_nonneg (norm_nonneg _) k)
        _ = C * (r ^ k * ‖c / x‖ ^ k) := by dsimp only [C]; ring
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀_r)).differentiableWithinAt

/-- Right-hand side of the analytic `w = b⁻¹` form of `q`-Gauss. -/
private noncomputable def qGaussRHS (x c q w : ℂ) : ℂ :=
  qPochhammerInf (c / x) q * qPochhammerInf (c * w) q /
    (qPochhammerInf c q * qPochhammerInf (c * w / x) q)

private theorem qGaussRHS_differentiableOn {x c q : ℂ} (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hc0 : c ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1) :
    DifferentiableOn ℂ (qGaussRHS x c q) (Metric.ball 0 (‖x‖ / ‖c‖)) := by
  have hd := differentiable_qPochhammerInf hq
  have hc_inf : qPochhammerInf c q ≠ 0 := qPochhammerInf_ne_zero hq hc
  intro w hw
  simp only [Metric.mem_ball, dist_zero_right] at hw
  have harg : ‖c * w / x‖ < 1 := by
    rw [norm_div, norm_mul]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    rw [div_lt_one hxpos]
    calc
      ‖c‖ * ‖w‖ < ‖c‖ * (‖x‖ / ‖c‖) := mul_lt_mul_of_pos_left hw hcpos
      _ = ‖x‖ := mul_div_cancel₀ _ hcpos.ne'
  have hden : qPochhammerInf c q * qPochhammerInf (c * w / x) q ≠ 0 :=
    mul_ne_zero hc_inf (qPochhammerInf_ne_zero_of_norm_lt_one hq harg)
  have hnum_at : DifferentiableAt ℂ
      (fun u : ℂ ↦ qPochhammerInf (c / x) q * qPochhammerInf (c * u) q) w :=
    (differentiableAt_const _).mul ((hd (c * w)).comp w (differentiableAt_id.const_mul c))
  have hden_comp : DifferentiableAt ℂ (fun u : ℂ ↦ qPochhammerInf (c * u / x) q) w :=
    DifferentiableAt.comp (g := fun y : ℂ ↦ qPochhammerInf y q) (f := fun u : ℂ ↦ c * u / x) w
      (hd _) (by fun_prop)
  have hden_at : DifferentiableAt ℂ
      (fun u : ℂ ↦ qPochhammerInf c q * qPochhammerInf (c * u / x) q) w :=
    (differentiableAt_const _).mul hden_comp
  exact (hnum_at.div hden_at hden).differentiableWithinAt

/-- Step 1 of `q`-Gauss: identity on `Metric.ball 0 (‖a‖ / ‖c‖)` when `‖c‖ < ‖a‖`. -/
private theorem qGauss_step1 {a c q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hc0 : c ≠ 0)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (hca : ‖c‖ < ‖a‖) :
    Set.EqOn (qGaussSeries a c q) (qGaussRHS a c q) (Metric.ball 0 (‖a‖ / ‖c‖)) := by
  have hL_an : AnalyticOnNhd ℂ (qGaussSeries a c q) (Metric.ball 0 (‖a‖ / ‖c‖)) :=
    (qGaussSeries_differentiableOn hq ha hc0 hc).analyticOnNhd Metric.isOpen_ball
  have hR_an : AnalyticOnNhd ℂ (qGaussRHS a c q) (Metric.ball 0 (‖a‖ / ‖c‖)) :=
    (qGaussRHS_differentiableOn hq ha hc0 hc).analyticOnNhd Metric.isOpen_ball
  -- Pick `N` so `‖q‖^m * ‖a‖ < 1` for all `m ≥ N`
  have hqt : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m * ‖a‖) atTop (𝓝 (0 * ‖a‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖a‖
  rw [zero_mul] at hqt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hqt) 1 zero_lt_one
  have hgeN : ∀ m ≥ N, ‖q‖ ^ m * ‖a‖ < 1 := by
    intro m hm
    have h := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  -- Find `t₀ ∈ (1, ‖a‖ / ‖c‖)` avoiding the finitely many poles `c * (t : ℂ) * q^m = 1` (`m < N`)
  have hgt1 : (1 : ℝ) < ‖a‖ / ‖c‖ := (one_lt_div (norm_pos_iff.mpr hc0)).mpr hca
  let bad : Finset ℝ := (Finset.range N).image (fun m ↦ ((c * q ^ m)⁻¹).re)
  have hinf : (Set.Ioo (1 : ℝ) (‖a‖ / ‖c‖)).Infinite := Set.Ioo_infinite hgt1
  obtain ⟨t₀, ht₀_mem, ht₀_nbad⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  let w₀ : ℂ := (t₀ : ℂ)
  have hw₀_gt1 : 1 < ‖w₀‖ := by
    dsimp only [w₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht₀_mem.1])]
    exact ht₀_mem.1
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) (‖a‖ / ‖c‖) := by
    simp only [Metric.mem_ball, dist_zero_right, w₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht₀_mem.1])]
    exact ht₀_mem.2
  have hw₀_good : ∀ m < N, c * w₀ * q ^ m ≠ 1 := by
    intro m hm heq
    apply ht₀_nbad
    simp only [Finset.mem_coe, bad, Finset.mem_image, Finset.mem_range]
    refine ⟨m, hm, ?_⟩
    have hcq : c * q ^ m ≠ 0 := by
      intro h0
      have : c * w₀ * q ^ m = 0 := by
        calc c * w₀ * q ^ m = w₀ * (c * q ^ m) := by ring
          _ = 0 := by rw [h0, mul_zero]
      rw [this] at heq
      exact zero_ne_one heq
    have hw_inv : w₀ = (c * q ^ m)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      linear_combination heq
    rw [← hw_inv]
    simp [w₀]
  -- Open neighborhood of `w₀` where `1 < ‖w‖ < ‖a‖ / ‖c‖` and `∀ m < N, c * w * q^m ≠ 1`
  let U : Set ℂ :=
    {w : ℂ | 1 < ‖w‖} ∩ Metric.ball 0 (‖a‖ / ‖c‖) ∩
      ⋂ m ∈ Finset.range N, {w : ℂ | c * w * q ^ m ≠ 1}
  have hU_open : IsOpen U := by
    refine ((isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball).inter ?_
    refine isOpen_biInter_finset (fun m _ ↦ ?_)
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hw₀_U : w₀ ∈ U := by
    refine ⟨⟨hw₀_gt1, hw₀_ball⟩, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    exact hw₀_good
  have hev : qGaussSeries a c q =ᶠ[𝓝 w₀] qGaussRHS a c q := by
    filter_upwards [hU_open.mem_nhds hw₀_U] with w hw
    have hw1 : 1 < ‖w‖ := hw.1.1
    have hw_lt : ‖w‖ < ‖a‖ / ‖c‖ := by simpa [Metric.mem_ball] using hw.1.2
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hwinv0 : 0 < ‖w⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr (by linarith)
    have hwinv1 : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1
    have hz_lt : ‖c * w / a‖ < 1 := by
      rw [norm_div, norm_mul, div_lt_one (norm_pos_iff.mpr ha)]
      calc
        ‖c‖ * ‖w‖ < ‖c‖ * (‖a‖ / ‖c‖) := mul_lt_mul_of_pos_left hw_lt (norm_pos_iff.mpr hc0)
        _ = ‖a‖ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc0)
    have hcw_ne : ∀ m : ℕ, c * w * q ^ m ≠ 1 := by
      intro m
      by_cases hm : m < N
      · have hmem := hw.2
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hmem
        exact hmem m hm
      · push Not at hm
        intro heq
        have hnorm1 : ‖c * w * q ^ m‖ = 1 := by rw [heq, norm_one]
        rw [norm_mul, norm_mul, norm_pow] at hnorm1
        have hlt : ‖c‖ * ‖w‖ * ‖q‖ ^ m < 1 := by
          have hcw_lt : ‖c‖ * ‖w‖ < ‖a‖ := by
            calc ‖c‖ * ‖w‖ < ‖c‖ * (‖a‖ / ‖c‖) :=
                  mul_lt_mul_of_pos_left hw_lt (norm_pos_iff.mpr hc0)
              _ = ‖a‖ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc0)
          calc
            ‖c‖ * ‖w‖ * ‖q‖ ^ m ≤ ‖a‖ * ‖q‖ ^ m :=
              mul_le_mul_of_nonneg_right hcw_lt.le (pow_nonneg (norm_nonneg q) m)
            _ = ‖q‖ ^ m * ‖a‖ := mul_comm _ _
            _ < 1 := hgeN m hm
        linarith
    have haz : ∀ m : ℕ, a * (c * w / a) * q ^ m ≠ 1 := by
      intro m
      rw [show a * (c * w / a) = c * w by field_simp [ha]]
      exact hcw_ne m
    have hheine := heine (a := a) (b := w⁻¹) (c := c) (z := c * w / a) hq hz_lt hwinv0 hwinv1 hc haz
    have harg_eq : c / (a * w⁻¹) = c * w / a := by field_simp [ha, hw0]
    rw [qGaussSeries_eq_basicHypergeom ha hw0, harg_eq, hheine]
    have hcb : c / w⁻¹ = c * w := by rw [div_inv_eq_mul]
    have haz_eq : a * (c * w / a) = c * w := by field_simp [ha]
    rw [hcb, haz_eq]
    have hphi : basicHypergeom [c * w, c * w / a] [c * w] q w⁻¹ =
        qPochhammerInf (c / a) q / qPochhammerInf w⁻¹ q := by
      have h10 := qBinomialTheorem (a := c * w / a) hq hwinv1
      rw [basicHypergeom_one_zero] at h10
      have hprod_arg : (c * w / a) * w⁻¹ = c / a := by field_simp [ha, hw0]
      rw [hprod_arg] at h10
      rw [← h10, basicHypergeom_two_one]
      apply tsum_congr
      intro k
      have hcw_k : qPochhammer (c * w) q k ≠ 0 := qPochhammer_ne_zero (fun j _ ↦ hcw_ne j)
      have hqk : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq k
      field_simp [hcw_k, hqk]
    rw [hphi]
    simp only [qPochhammerInfList_cons, qPochhammerInfList_nil, mul_one, qGaussRHS]
    have hwinv_inf : qPochhammerInf w⁻¹ q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hwinv1
    have hc_inf : qPochhammerInf c q ≠ 0 := qPochhammerInf_ne_zero hq hc
    have hz_inf : qPochhammerInf (c * w / a) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq hz_lt
    field_simp [hwinv_inf, hc_inf, hz_inf]
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (convex_ball 0 (‖a‖ / ‖c‖)).isPreconnected hw₀_ball hev

/-- **Theorem 8.3.5** (`p7:thm:qgauss`). `q`-Gauss summation:
for `‖q‖ < 1`, `a, b ≠ 0`, `c ∉ {q^{-m} : m ≥ 0}`, and `‖c / (a b)‖ < 1`,
`₂φ₁[a, b; c; q, c/(ab)] = (c/a, c/b; q)_∞ / (c, c/(ab); q)_∞`. -/
theorem qGauss {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (harg : ‖c / (a * b)‖ < 1) :
    basicHypergeom [a, b] [c] q (c / (a * b)) =
      qPochhammerInfList [c / a, c / b] q /
        qPochhammerInfList [c, c / (a * b)] q := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [basicHypergeom_two_one, zero_div]
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
    simp [qPochhammerInfList_cons, qPochhammerInfList_nil]
  · -- Step 2: analytic continuation in `v = a⁻¹` on `Metric.ball 0 (‖b‖ / ‖c‖)`
    have hL_an : AnalyticOnNhd ℂ (qGaussSeries b c q) (Metric.ball 0 (‖b‖ / ‖c‖)) :=
      (qGaussSeries_differentiableOn hq hb hc0 hc).analyticOnNhd Metric.isOpen_ball
    have hR_an : AnalyticOnNhd ℂ (qGaussRHS b c q) (Metric.ball 0 (‖b‖ / ‖c‖)) :=
      (qGaussRHS_differentiableOn hq hb hc0 hc).analyticOnNhd Metric.isOpen_ball
    let r₁ : ℝ := min ‖c‖⁻¹ (‖b‖ / ‖c‖)
    have hr₁ : 0 < r₁ := lt_min (inv_pos.mpr (norm_pos_iff.mpr hc0))
      (div_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hc0))
    let v₀ : ℂ := ((r₁ / 2 : ℝ) : ℂ)
    have hv₀_ball : v₀ ∈ Metric.ball (0 : ℂ) (‖b‖ / ‖c‖) := by
      simp only [Metric.mem_ball, dist_zero_right, v₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hle : r₁ ≤ ‖b‖ / ‖c‖ := min_le_right _ _
      linarith
    have hev : qGaussSeries b c q =ᶠ[𝓝 v₀] qGaussRHS b c q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0 < r₁ / 4))]
        with v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv₀_norm : ‖v₀‖ = r₁ / 2 := by
        dsimp only [v₀]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hv_pos : r₁ / 4 < ‖v‖ := by
        have htri := norm_sub_norm_le v₀ v
        rw [norm_sub_rev] at htri
        linarith
      have hv_lt_r₁ : ‖v‖ < r₁ := by
        have htri := norm_add_le (v - v₀) v₀
        simp only [sub_add_cancel] at htri
        linarith
      have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
      have hvinv_ne : v⁻¹ ≠ 0 := inv_ne_zero hv_ne
      have hcv : ‖c‖ < ‖v⁻¹‖ := by
        rw [norm_inv]
        have hv_lt_cinv : ‖v‖ < ‖c‖⁻¹ := lt_of_lt_of_le hv_lt_r₁ (min_le_left _ _)
        exact (lt_inv_comm₀ (by linarith) (norm_pos_iff.mpr hc0)).mp hv_lt_cinv
      have hbinv_ball : b⁻¹ ∈ Metric.ball (0 : ℂ) (‖v⁻¹‖ / ‖c‖) := by
        simp only [Metric.mem_ball, dist_zero_right, norm_inv]
        have hv_lt_bc : ‖v‖ < ‖b‖ / ‖c‖ := lt_of_lt_of_le hv_lt_r₁ (min_le_right _ _)
        have hbv : ‖v‖ * ‖c‖ < ‖b‖ := (lt_div_iff₀ (norm_pos_iff.mpr hc0)).mp hv_lt_bc
        have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        have hvpos : 0 < ‖v‖ := by linarith
        rw [div_eq_mul_inv, ← mul_inv, inv_lt_inv₀ hbpos (mul_pos hvpos hcpos)]
        linarith
      have hstep := qGauss_step1 hq hvinv_ne hc0 hc hcv hbinv_ball
      have hL_eq : qGaussSeries b c q v = qGaussSeries v⁻¹ c q b⁻¹ := by
        rw [qGaussSeries_eq_basicHypergeom_comm hb hv_ne,
          qGaussSeries_eq_basicHypergeom hvinv_ne (inv_ne_zero hb), inv_inv]
      have hR_eq : qGaussRHS b c q v = qGaussRHS v⁻¹ c q b⁻¹ := by
        simp only [qGaussRHS, div_inv_eq_mul]
        rw [show c * b⁻¹ = c / b by rw [div_eq_mul_inv],
          show c / b * v = c * v / b by ring]
        ring
      rw [hL_eq, hstep, ← hR_eq]
    have hall := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
      (convex_ball 0 (‖b‖ / ‖c‖)).isPreconnected hv₀_ball hev
    have hainv_ball : a⁻¹ ∈ Metric.ball (0 : ℂ) (‖b‖ / ‖c‖) := by
      simp only [Metric.mem_ball, dist_zero_right, norm_inv]
      rw [norm_div, norm_mul] at harg
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hcab : ‖c‖ < ‖a‖ * ‖b‖ := (div_lt_one (mul_pos hapos hbpos)).mp harg
      rw [lt_div_iff₀ hcpos, inv_mul_lt_iff₀ hapos]
      linarith
    have hmain := hall hainv_ball
    rw [qGaussSeries_eq_basicHypergeom_comm hb (inv_ne_zero ha), inv_inv] at hmain
    rw [hmain]
    simp only [qGaussRHS, qPochhammerInfList_cons, qPochhammerInfList_nil, mul_one]
    rw [show c * a⁻¹ = c / a by rw [div_eq_mul_inv], show c / a / b = c / (a * b) by rw [div_div]]
    ring

/-! ### Row 8.3.6: Euler's transformation (`p7:lem:eulertrans`) -/

/-- Absolute summability of `₂φ₁[a, b; c; q, z]` for `‖q‖ < 1`, `‖z‖ < 1`, `c ∉ q^{-ℕ}`. -/
theorem basicHypergeom_two_one_summable_norm (a b : ℂ) {c q z : ℂ}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hc : ∀ m : ℕ, c * q ^ m ≠ 1) :
    Summable (fun k : ℕ ↦
      ‖(qPochhammer a q k * qPochhammer b q k /
        (qPochhammer q q k * qPochhammer c q k)) * z ^ k‖) := by
  obtain ⟨Ma, hMa, hba⟩ := qPochhammer_norm_bdd a hq
  obtain ⟨Mb, hMb, hbb⟩ := qPochhammer_norm_bdd b hq
  obtain ⟨Mq, hMq, hbq⟩ := qPochhammer_self_inv_norm_bdd hq
  obtain ⟨Mc, hMc, hbc⟩ := qPochhammer_inv_norm_bdd hq hc
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (Ma * Mb * Mq * Mc))
  rw [norm_mul, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 : ‖qPochhammer a q k‖ * ‖qPochhammer b q k‖ ≤ Ma * Mb :=
    mul_le_mul (hba k) (hbb k) (norm_nonneg _) hMa.le
  have h2 : ‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖ ≤ Mq * Mc :=
    mul_le_mul (hbq k) (hbc k) (norm_nonneg _) hMq.le
  have h12 : (‖qPochhammer a q k‖ * ‖qPochhammer b q k‖) *
      (‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖) ≤ (Ma * Mb) * (Mq * Mc) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    ‖qPochhammer a q k‖ * ‖qPochhammer b q k‖ *
        (‖(qPochhammer q q k)⁻¹‖ * ‖(qPochhammer c q k)⁻¹‖) * ‖z‖ ^ k
      ≤ (Ma * Mb) * (Mq * Mc) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right h12 (pow_nonneg (norm_nonneg z) k)
    _ = Ma * Mb * Mq * Mc * ‖z‖ ^ k := by ring

/-- Symmetry of the two upper parameters in `₂φ₁[a, b; c; q, z]`. -/
private theorem basicHypergeom_two_one_comm (a b c q z : ℂ) :
    basicHypergeom [a, b] [c] q z = basicHypergeom [b, a] [c] q z := by
  rw [basicHypergeom_two_one, basicHypergeom_two_one]
  apply tsum_congr
  intro k
  rw [mul_comm (qPochhammer a q k)]

/-- Helper: `c ∉ q^{-ℕ}` whenever `‖c‖ < 1` and `‖q‖ < 1`. -/
private theorem ne_one_mul_pow_of_norm_lt_one {x q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    ∀ m : ℕ, x * q ^ m ≠ 1 := by
  intro m hm
  have h1 : ‖x * q ^ m‖ = 1 := by rw [hm, norm_one]
  rw [norm_mul, norm_pow] at h1
  have hlt : ‖x‖ * ‖q‖ ^ m < 1 := by
    calc ‖x‖ * ‖q‖ ^ m ≤ ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ < 1 := hx
  linarith

/-- Three-fold Heine iteration on the open region `0 < ‖c‖ < ‖b‖ < 1`, `a ≠ 0`, small `z`. -/
private theorem eulerTransformation_triple_heine {a b c q z : ℂ}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hc0 : 0 < ‖c‖) (hcb : ‖c‖ < ‖b‖) (hb1 : ‖b‖ < 1)
    (hz1 : ‖z‖ < 1) (haz1 : ‖a * z‖ < 1) (hxz1 : ‖a * b / c * z‖ < 1) :
    basicHypergeom [a, b] [c] q z =
      (qPochhammerInf (a * b / c * z) q / qPochhammerInf z q) *
        basicHypergeom [c / a, c / b] [c] q (a * b / c * z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [mul_zero, qPochhammerInf_zero_left, div_one, one_mul]
    rw [basicHypergeom_two_one, basicHypergeom_two_one]
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]),
      tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
    simp
  · have hb0 : 0 < ‖b‖ := lt_trans hc0 hcb
    have hb_ne : b ≠ 0 := norm_pos_iff.mp hb0
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
    have hc1 : ‖c‖ < 1 := lt_trans hcb hb1
    have hcb0 : 0 < ‖c / b‖ := by rw [norm_div]; exact div_pos hc0 hb0
    have hcb1 : ‖c / b‖ < 1 := by rw [norm_div, div_lt_one hb0]; exact hcb
    have hbz1 : ‖b * z‖ < 1 := by
      rw [norm_mul]
      calc ‖b‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hb1.le (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := hz1
    have hxz0 : 0 < ‖a * b / c * z‖ := by
      have : a * b / c * z ≠ 0 :=
        mul_ne_zero (div_ne_zero (mul_ne_zero ha hb_ne) hc_ne) hz0
      exact norm_pos_iff.mpr this
    have hc_ok : ∀ m : ℕ, c * q ^ m ≠ 1 := ne_one_mul_pow_of_norm_lt_one hq hc1
    have haz_ok : ∀ m : ℕ, a * z * q ^ m ≠ 1 := ne_one_mul_pow_of_norm_lt_one hq haz1
    have hbz_ok : ∀ m : ℕ, z * b * q ^ m ≠ 1 := by
      rw [mul_comm z b]; exact ne_one_mul_pow_of_norm_lt_one hq hbz1
    have hbc_ok : ∀ m : ℕ, b * (c / b) * q ^ m ≠ 1 := by
      rw [mul_div_cancel₀ c hb_ne]; exact hc_ok
    have h1 := heine (a := a) (b := b) (c := c) (z := z) hq hz1 hb0 hb1 hc_ok haz_ok
    have h2 := heine (a := z) (b := c / b) (c := a * z) (z := b) hq hb1 hcb0 hcb1 haz_ok hbz_ok
    have h3 := heine (a := b) (b := a * b / c * z) (c := b * z) (z := c / b)
      hq hcb1 hxz0 hxz1 (ne_one_mul_pow_of_norm_lt_one hq hbz1) hbc_ok
    have h2_arg : a * z / (c / b) = a * b / c * z := by field_simp [hb_ne, hc_ne]
    have h3_arg : b * z / (a * b / c * z) = c / a := by field_simp [ha, hb_ne, hc_ne, hz0]
    have h3_c : b * (c / b) = c := mul_div_cancel₀ c hb_ne
    have hzb : z * b = b * z := mul_comm z b
    rw [h2_arg, hzb] at h2
    rw [h3_arg, h3_c] at h3
    rw [h1, basicHypergeom_two_one_comm (c / b) z, h2,
      basicHypergeom_two_one_comm (a * b / c * z) b, h3]
    simp only [qPochhammerInfList_cons, qPochhammerInfList_nil, mul_one]
    have hb_inf : qPochhammerInf b q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hb1
    have haz_inf : qPochhammerInf (a * z) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq haz1
    have hcb_inf : qPochhammerInf (c / b) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hcb1
    have hbz_inf : qPochhammerInf (b * z) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hbz1
    have hc_inf : qPochhammerInf c q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hc1
    have hz_inf : qPochhammerInf z q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hz1
    have hzb_inf : qPochhammerInf (z * b) q ≠ 0 := by rw [hzb]; exact hbz_inf
    field_simp [hb_inf, haz_inf, hcb_inf, hbz_inf, hzb_inf, hc_inf, hz_inf]

/-- Coefficient identity on the open region `a ≠ 0`, `0 < ‖c‖ < ‖b‖ < 1`. -/
private theorem eulerTransformation_coeff_open {a b c q : ℂ}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hc0 : 0 < ‖c‖) (hcb : ‖c‖ < ‖b‖) (hb1 : ‖b‖ < 1) (n : ℕ) :
    qPochhammer a q n * qPochhammer b q n / (qPochhammer q q n * qPochhammer c q n) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (a * b / c) q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
            (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) := by
  have hb0 : 0 < ‖b‖ := lt_trans hc0 hcb
  have hc1 : ‖c‖ < 1 := lt_trans hcb hb1
  have hc_ok : ∀ m : ℕ, c * q ^ m ≠ 1 := ne_one_mul_pow_of_norm_lt_one hq hc1
  have hab_ne : a * b / c ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (norm_pos_iff.mp hb0)) (norm_pos_iff.mp hc0)
  let r : ℝ := min 1 (min ‖a‖⁻¹ ‖a * b / c‖⁻¹)
  have hr : 0 < r := lt_min zero_lt_one
    (lt_min (inv_pos.mpr (norm_pos_iff.mpr ha)) (inv_pos.mpr (norm_pos_iff.mpr hab_ne)))
  have hz1 : ∀ z : ℂ, ‖z‖ < r → ‖z‖ < 1 := fun z hz ↦ lt_of_lt_of_le hz (min_le_left _ _)
  have haz1 : ∀ z : ℂ, ‖z‖ < r → ‖a * z‖ < 1 := fun z hz ↦ by
    rw [norm_mul]
    have hle : ‖z‖ < ‖a‖⁻¹ := lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _))
    calc ‖a‖ * ‖z‖ < ‖a‖ * ‖a‖⁻¹ := mul_lt_mul_of_pos_left hle (norm_pos_iff.mpr ha)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)
  have hxz1 : ∀ z : ℂ, ‖z‖ < r → ‖a * b / c * z‖ < 1 := fun z hz ↦ by
    rw [norm_mul]
    have hle : ‖z‖ < ‖a * b / c‖⁻¹ :=
      lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _))
    calc ‖a * b / c‖ * ‖z‖ < ‖a * b / c‖ * ‖a * b / c‖⁻¹ :=
          mul_lt_mul_of_pos_left hle (norm_pos_iff.mpr hab_ne)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hab_ne)
  have hu : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦
        ‖(qPochhammer a q k * qPochhammer b q k /
          (qPochhammer q q k * qPochhammer c q k)) * z ^ k‖) :=
    fun z hz ↦ basicHypergeom_two_one_summable_norm a b hq (hz1 z hz) hc_ok
  have hg : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun m : ℕ ↦
        ‖(qPochhammer (c / a) q m * qPochhammer (c / b) q m /
          (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * z ^ m‖) := by
    intro z hz
    have h := basicHypergeom_two_one_summable_norm (c / a) (c / b) hq (hxz1 z hz) hc_ok
    refine h.congr (fun m ↦ ?_)
    rw [mul_pow]; congr 1; ring
  have hf : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun m : ℕ ↦ ‖(qPochhammer (a * b / c) q m / qPochhammer q q m) * z ^ m‖) :=
    fun z hz ↦ qBinomial_summable_norm (a * b / c) hq (hz1 z hz)
  have hv : ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k : ℕ ↦
        ‖(∑ m ∈ Finset.range (k + 1),
          (qPochhammer (a * b / c) q (k - m) / qPochhammer q q (k - m)) *
            (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
              (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m)) * z ^ k‖) := by
    intro z hz
    have hcp := summable_norm_sum_mul_range_of_summable_norm (hg z hz) (hf z hz)
    refine hcp.congr (fun k ↦ ?_)
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : z ^ m * z ^ (k - m) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
    linear_combination
      (qPochhammer (a * b / c) q (k - m) / qPochhammer q q (k - m)) *
        (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
          (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * hpow
  refine tsum_pow_coeff_eq hr hu hv (fun z hz ↦ ?_) n
  have hth := eulerTransformation_triple_heine hq ha hc0 hcb hb1 (hz1 z hz) (haz1 z hz) (hxz1 z hz)
  rw [basicHypergeom_two_one, basicHypergeom_two_one] at hth
  have hqb := qBinomialTheorem (a := a * b / c) hq (hz1 z hz)
  rw [basicHypergeom_one_zero] at hqb
  rw [hth, ← hqb, mul_comm]
  have hrew : ∑' m : ℕ,
      qPochhammer (c / a) q m * qPochhammer (c / b) q m /
        (qPochhammer q q m * qPochhammer c q m) * (a * b / c * z) ^ m =
      ∑' m : ℕ,
        (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
          (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * z ^ m := by
    apply tsum_congr; intro m; rw [mul_pow]; ring
  rw [hrew, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hg z hz) (hf z hz)]
  apply tsum_congr
  intro k
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : z ^ m * z ^ (k - m) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
  linear_combination
    (qPochhammer (a * b / c) q (k - m) / qPochhammer q q (k - m)) *
      (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
        (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * hpow

/-- Helper polynomial `∏_{j < m} (x - y q^j) = x^m (y/x; q)_m` for clearing denominators. -/
private theorem pow_mul_qPochhammer_div {x y q : ℂ} (hx : x ≠ 0) (m : ℕ) :
    x ^ m * qPochhammer (y / x) q m = ∏ j ∈ Finset.range m, (x - y * q ^ j) := by
  rw [qPochhammer]
  have hxm : x ^ m = ∏ _j ∈ Finset.range m, x := by rw [Finset.prod_const, Finset.card_range]
  rw [hxm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  field_simp [hx]

/-- Extend `eulerTransformation_coeff` to all `b ≠ 0` (keeping `0 < ‖c‖ < 1`). -/
private theorem eulerTransformation_coeff_small_c {a b c q : ℂ}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) (n : ℕ) :
    qPochhammer a q n * qPochhammer b q n / (qPochhammer q q n * qPochhammer c q n) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (a * b / c) q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
            (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) := by
  let L : ℂ → ℂ := fun u ↦
    u ^ n * (qPochhammer a q n * qPochhammer u q n / (qPochhammer q q n * qPochhammer c q n))
  let R : ℂ → ℂ := fun u ↦
    ∑ m ∈ Finset.range (n + 1),
      (qPochhammer (a * u / c) q (n - m) / qPochhammer q q (n - m)) *
        (qPochhammer (c / a) q m *
          (u ^ (n - m) * ∏ j ∈ Finset.range m, (u - c * q ^ j)) /
          (qPochhammer q q m * qPochhammer c q m) * (a * u / c) ^ m)
  have hL_an : AnalyticOnNhd ℂ L Set.univ := by
    have hd : Differentiable ℂ L := by
      dsimp only [L]; unfold qPochhammer; fun_prop
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  have hR_an : AnalyticOnNhd ℂ R Set.univ := by
    have hd : Differentiable ℂ R := by
      dsimp only [R]; unfold qPochhammer; fun_prop
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  let b₀ : ℂ := (((‖c‖ + 1) / 2 : ℝ) : ℂ)
  have hb₀_pos : (0 : ℝ) < (‖c‖ + 1) / 2 := by linarith
  have hb₀_gt : ‖c‖ < ‖b₀‖ := by
    dsimp only [b₀]; rw [Complex.norm_real, Real.norm_of_nonneg hb₀_pos.le]; linarith
  have hb₀_lt : ‖b₀‖ < 1 := by
    dsimp only [b₀]; rw [Complex.norm_real, Real.norm_of_nonneg hb₀_pos.le]; linarith
  let U : Set ℂ := {u : ℂ | ‖c‖ < ‖u‖} ∩ Metric.ball 0 1
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball
  have hb₀_U : b₀ ∈ U := ⟨hb₀_gt, by simpa [Metric.mem_ball] using hb₀_lt⟩
  have hR_eq : ∀ u : ℂ, u ≠ 0 →
      R u = u ^ n * ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (a * u / c) q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer (c / a) q m * qPochhammer (c / u) q m /
            (qPochhammer q q m * qPochhammer c q m) * (a * u / c) ^ m) := by
    intro u hu
    dsimp only [R]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← pow_mul_qPochhammer_div hu m]
    have hpow : u ^ (n - m) * u ^ m = u ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
    linear_combination
      (qPochhammer (a * u / c) q (n - m) / qPochhammer q q (n - m)) *
        (qPochhammer (c / a) q m * qPochhammer (c / u) q m /
          (qPochhammer q q m * qPochhammer c q m) * (a * u / c) ^ m) * hpow
  have hev : L =ᶠ[𝓝 b₀] R := by
    filter_upwards [hU_open.mem_nhds hb₀_U] with u hu
    have hcu : ‖c‖ < ‖u‖ := hu.1
    have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu.2
    have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_trans hc0 hcu)
    rw [hR_eq u hu0]
    dsimp only [L]
    rw [eulerTransformation_coeff_open hq ha hc0 hcu hu1 n]
  have hall := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ
    (Set.mem_univ b₀) hev (Set.mem_univ b)
  rw [hR_eq b hb] at hall
  exact mul_left_cancel₀ (pow_ne_zero n hb) hall

/-- **Lemma 8.3.6 (coefficient identity)** (`p7:lem:eulertrans`, eq. `p7:eq:eulertrans`).
With `x = ab/c`, the `z^n` coefficient of `₂φ₁[a, b; c; q, z]` equals the Cauchy
product coefficient of `₁φ₀[x; -; q, z] * ₂φ₁[c/a, c/b; c; q, xz]`. -/
theorem eulerTransformation_coeff {a b c q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (n : ℕ) (hc : qPochhammer c q n ≠ 0) :
    qPochhammer a q n * qPochhammer b q n / (qPochhammer q q n * qPochhammer c q n) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (a * b / c) q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
            (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) := by
  let L : ℂ → ℂ := fun w ↦
    w ^ n * (qPochhammer a q n * qPochhammer b q n / qPochhammer q q n)
  let R : ℂ → ℂ := fun w ↦
    ∑ m ∈ Finset.range (n + 1),
      ((∏ j ∈ Finset.range (n - m), (w - a * b * q ^ j)) / qPochhammer q q (n - m)) *
        (qPochhammer (w / a) q m * qPochhammer (w / b) q m *
          qPochhammer (w * q ^ m) q (n - m) / qPochhammer q q m * (a * b) ^ m)
  have hL_an : AnalyticOnNhd ℂ L Set.univ := by
    have hd : Differentiable ℂ L := by
      dsimp only [L]; unfold qPochhammer; fun_prop
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  have hR_an : AnalyticOnNhd ℂ R Set.univ := by
    have hd : Differentiable ℂ R := by
      dsimp only [R]; unfold qPochhammer; fun_prop
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  have hL_eq : ∀ w : ℂ, qPochhammer w q n ≠ 0 →
      L w = w ^ n * qPochhammer w q n *
        (qPochhammer a q n * qPochhammer b q n / (qPochhammer q q n * qPochhammer w q n)) := by
    intro w hw
    dsimp only [L]
    have hqn : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
    field_simp [hqn, hw]
  have hR_eq : ∀ w : ℂ, w ≠ 0 → qPochhammer w q n ≠ 0 →
      R w = w ^ n * qPochhammer w q n *
        ∑ m ∈ Finset.range (n + 1),
          (qPochhammer (a * b / w) q (n - m) / qPochhammer q q (n - m)) *
            (qPochhammer (w / a) q m * qPochhammer (w / b) q m /
              (qPochhammer q q m * qPochhammer w q m) * (a * b / w) ^ m) := by
    intro w hw0 hwn
    dsimp only [R]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hwm : qPochhammer w q m ≠ 0 := qPochhammer_ne_zero_of_le hmn hwn
    have hsplit : qPochhammer w q n = qPochhammer w q m * qPochhammer (w * q ^ m) q (n - m) :=
      qPochhammer_split w q hmn
    have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
    have hqnm : qPochhammer q q (n - m) ≠ 0 := qPochhammer_self_ne_zero hq1 (n - m)
    rw [← pow_mul_qPochhammer_div hw0 (n - m), hsplit, div_pow]
    have hpow : w ^ (n - m) * w ^ m = w ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
    have hwm_pow : w ^ m ≠ 0 := pow_ne_zero m hw0
    field_simp [hqm, hqnm, hwm, hwm_pow]
    rw [← hpow]
    ring
  let c₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  let U : Set ℂ := {w : ℂ | 0 < ‖w‖} ∩ Metric.ball 0 1
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball
  have hc₀_U : c₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < ‖c₀‖
      dsimp only [c₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
    · simp only [Metric.mem_ball, dist_zero_right, c₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hev : L =ᶠ[𝓝 c₀] R := by
    filter_upwards [hU_open.mem_nhds hc₀_U] with w hw
    have hw_pos : 0 < ‖w‖ := hw.1
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw.2
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hwn : qPochhammer w q n ≠ 0 :=
      qPochhammer_ne_zero (fun j _ ↦ ne_one_mul_pow_of_norm_lt_one hq1 hw1 j)
    rw [hL_eq w hwn, hR_eq w hw0 hwn, eulerTransformation_coeff_small_c hq1 ha hb hw_pos hw1 n]
  have hall := hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ
    (Set.mem_univ c₀) hev (Set.mem_univ c)
  rw [hL_eq c hc, hR_eq c hc0 hc] at hall
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hc0) hc) hall

/-- **Lemma 8.3.6 (analytic statement)** (`p7:lem:eulertrans`).
For `0 < ‖q‖ < 1`, `a, b, c ≠ 0`, `c ∉ {q^{-m} : m ≥ 0}`, `‖z‖ < 1`, and `‖(ab/c) z‖ < 1`,
`₂φ₁[a, b; c; q, z] = ((abz/c; q)_∞ / (z; q)_∞) ₂φ₁[c/a, c/b; c; q, abz/c]`. -/
theorem eulerTransformation {a b c q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1)
    (hz : ‖z‖ < 1) (hxz : ‖a * b / c * z‖ < 1) :
    basicHypergeom [a, b] [c] q z =
      (qPochhammerInf (a * b / c * z) q / qPochhammerInf z q) *
        basicHypergeom [c / a, c / b] [c] q (a * b / c * z) := by
  have hqb := qBinomialTheorem (a := a * b / c) hq1 hz
  rw [basicHypergeom_one_zero] at hqb
  rw [basicHypergeom_two_one, basicHypergeom_two_one, ← hqb, mul_comm]
  have hg : Summable (fun m : ℕ ↦
      ‖(qPochhammer (c / a) q m * qPochhammer (c / b) q m /
        (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * z ^ m‖) := by
    have h := basicHypergeom_two_one_summable_norm (c / a) (c / b) hq1 hxz hc
    refine h.congr (fun m ↦ ?_)
    rw [mul_pow]; congr 1; ring
  have hf : Summable (fun m : ℕ ↦ ‖(qPochhammer (a * b / c) q m / qPochhammer q q m) * z ^ m‖) :=
    qBinomial_summable_norm (a * b / c) hq1 hz
  have hrew : ∑' m : ℕ,
      qPochhammer (c / a) q m * qPochhammer (c / b) q m /
        (qPochhammer q q m * qPochhammer c q m) * (a * b / c * z) ^ m =
      ∑' m : ℕ,
        (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
          (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) * z ^ m := by
    apply tsum_congr; intro m; rw [mul_pow]; ring
  rw [hrew, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg hf]
  apply tsum_congr
  intro n
  have hcn : qPochhammer c q n ≠ 0 := qPochhammer_ne_zero (fun j _ ↦ hc j)
  rw [eulerTransformation_coeff hq0 hq1 ha hb hc0 n hcn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : z ^ m * z ^ (n - m) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [← hpow]
  ring

/-! ### Row 8.3.7: `q`-Pfaff–Saalschütz (`p7:thm:qps`) -/

/-- **Theorem 8.3.7** (`p7:thm:qps`). `q`-Pfaff–Saalschütz summation:
for `q ≠ 0`, `‖q‖ < 1`, `a, b ≠ 0`, balanced `a b q^{1-n} = c d`, and `(c; q)_n (d; q)_n ≠ 0`,
`₃φ₂[a, b, q^{-n}; c, d; q, q] = (c/a, c/b; q)_n / (c, c/(ab); q)_n`. -/
theorem qPfaffSaalschutz {a b c d q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hbal : a * b * q ^ ((1 : ℤ) - n) = c * d)
    (hc : qPochhammer c q n ≠ 0) (hd : qPochhammer d q n ≠ 0) :
    basicHypergeom [a, b, q ^ (-(n : ℤ))] [c, d] q q =
      qPochhammerList [c / a, c / b] q n /
        qPochhammerList [c, c / (a * b)] q n := by
  have hcd_ne : c * d ≠ 0 := by
    rw [← hbal]
    exact mul_ne_zero (mul_ne_zero ha hb) (zpow_ne_zero _ hq0)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcd_ne
  have hqn : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
  let x : ℂ := c / (a * b)
  have hx0 : x ≠ 0 := div_ne_zero hc0 (mul_ne_zero ha hb)
  have hqx : q ^ ((1 : ℤ) - n) / x = d := by
    dsimp only [x]
    have h1 : q ^ ((1 : ℤ) - n) / (c / (a * b)) = a * b * q ^ ((1 : ℤ) - n) / c := by
      field_simp [ha, hb, hc0]
    rw [h1, hbal, mul_div_cancel_left₀ d hc0]
  have hxrev : qPochhammer x q n =
      (-x) ^ n * q ^ ((n : ℤ) * ((n : ℤ) - 1) - (n.choose 2 : ℤ)) * qPochhammer d q n := by
    have h := qPochhammer_reverse hx0 hq0 (le_refl n)
    simpa only [Nat.sub_self, pow_zero, mul_one, hqx] using h
  have hxn : qPochhammer x q n ≠ 0 := by
    rw [hxrev]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr hx0)) (zpow_ne_zero _ hq0)) hd
  have htsum : basicHypergeom [a, b, q ^ (-(n : ℤ))] [c, d] q q =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer a q m * qPochhammer b q m * qPochhammer (q ^ (-(n : ℤ))) q m /
          (qPochhammer q q m * qPochhammer c q m * qPochhammer d q m)) * q ^ m := by
    simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      List.length_cons, List.length_nil]
    have hexp : (1 + (0 + 1 + 1 : ℕ) : ℤ) - ((0 + 1 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
    simp only [hexp, zpow_zero, mul_one]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro m _
      ring
    · intro m hm
      have hlt : n < m := by
        simp only [Finset.mem_range, not_lt] at hm
        omega
      rw [qPochhammer_neg_of_gt hq0 hlt]
      simp
  have heul := eulerTransformation_coeff (a := c / a) (b := c / b) (c := c) (q := q)
    (norm_pos_iff.mpr hq0) hq1 (div_ne_zero hc0 ha) (div_ne_zero hc0 hb) hc0 n hc
  have h_ab : (c / a) * (c / b) / c = x := by dsimp only [x]; field_simp [ha, hb, hc0]
  have h_ca : c / (c / a) = a := by field_simp [ha, hc0]
  have h_cb : c / (c / b) = b := by field_simp [hb, hc0]
  rw [h_ab, h_ca, h_cb] at heul
  have hsum_eq :
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer x q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer a q m * qPochhammer b q m /
            (qPochhammer q q m * qPochhammer c q m) * x ^ m) =
      (qPochhammer x q n / qPochhammer q q n) *
        ∑ m ∈ Finset.range (n + 1),
          (qPochhammer a q m * qPochhammer b q m * qPochhammer (q ^ (-(n : ℤ))) q m /
            (qPochhammer q q m * qPochhammer c q m * qPochhammer d q m)) * q ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hdm : qPochhammer d q m ≠ 0 := qPochhammer_ne_zero_of_le hmn hd
    have hcm : qPochhammer c q m ≠ 0 := qPochhammer_ne_zero_of_le hmn hc
    have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
    have hsub := qPochhammer_sub_div hx0 hq0 hmn hqn (by rwa [hqx])
    rw [hqx] at hsub
    rw [hsub, zpow_neg x (m : ℤ), zpow_natCast]
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx0
    field_simp [hqn, hqm, hcm, hdm, hxm]
  rw [hsum_eq] at heul
  rw [htsum]
  simp only [qPochhammerList_cons, qPochhammerList_nil, mul_one]
  have hfac_ne : qPochhammer x q n / qPochhammer q q n ≠ 0 := div_ne_zero hxn hqn
  calc
    ∑ m ∈ Finset.range (n + 1),
        qPochhammer a q m * qPochhammer b q m * qPochhammer (q ^ (-(n : ℤ))) q m /
          (qPochhammer q q m * qPochhammer c q m * qPochhammer d q m) * q ^ m
      = (qPochhammer (c / a) q n * qPochhammer (c / b) q n /
          (qPochhammer q q n * qPochhammer c q n)) /
          (qPochhammer x q n / qPochhammer q q n) := by
          rw [heul, mul_div_cancel_left₀ _ hfac_ne]
    _ = qPochhammer (c / a) q n * qPochhammer (c / b) q n /
          (qPochhammer c q n * qPochhammer (c / (a * b)) q n) := by
          dsimp only [x]
          field_simp [hqn, hc, hxn]

/-! ### Row 8.4.1: Jackson's terminating very-well-poised `₆φ₅` summation (`p7:thm:j65`) -/

/-- Core 5-variable polynomial identity behind the `q`-Zeilberger certificate (`p7:eq:zeilcert`). -/
private theorem jackson_zeilberger_poly (a b c x Q : ℂ) :
    x * (Q - 1) * (a * Q - b) * (a * Q - c) * (1 - a * x ^ 2) -
        (b * c - a * Q) * (Q - x) * (1 - a * x ^ 2) * (1 - a * Q * x) =
      a * Q * (1 - a * x) * (1 - b * x) * (1 - c * x) * (Q - x) +
        Q * (x - 1) * (a * x - b) * (a * x - c) * (1 - a * Q * x) := by
  ring

/-- `k`-th summand `F(n, k)` of Jackson's terminating `₆W₅` summation (`p7:thm:j65`). -/
private noncomputable def jacksonTerm (a b c q : ℂ) (n k : ℕ) : ℂ :=
  (veryWellPoisedWeight a q k * qPochhammer b q k * qPochhammer c q k *
    qPochhammer (q ^ (-(n : ℤ))) q k /
    (qPochhammer q q k * qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k *
      qPochhammer (a * q ^ (n + 1)) q k)) *
    (a * q ^ (n + 1) / (b * c)) ^ k

/-- Right-hand side `R_n` of Jackson's terminating `₆W₅` summation. -/
private noncomputable def jacksonRHS (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (a * q) q n * qPochhammer (a * q / (b * c)) q n /
    (qPochhammer (a * q / b) q n * qPochhammer (a * q / c) q n)

/-- Step ratio `ρ_n = R_{n+1} / R_n`. -/
private noncomputable def jacksonRho (a b c q : ℂ) (n : ℕ) : ℂ :=
  (1 - a * q ^ (n + 1)) * (1 - a * q ^ (n + 1) / (b * c)) /
    ((1 - a * q ^ (n + 1) / b) * (1 - a * q ^ (n + 1) / c))

/-- Regularised `q`-Zeilberger certificate `G(n, k)` (pole-free for all `k : ℕ`, including
`k = n + 1`, with `G(n, 0) = 0` and `G(n, n + 2) = 0`). -/
private noncomputable def jacksonG (a b c q : ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | k + 1 =>
    -((a * q ^ (n + 1) - 1) * a * q ^ (n + 1)) /
        ((a * q ^ (n + 1) - b) * (a * q ^ (n + 1) - c)) *
      (qPochhammer (a * q) q k * qPochhammer b q (k + 1) * qPochhammer c q (k + 1) *
        qPochhammer (q ^ (-(n : ℤ))) q k /
        (qPochhammer q q k * qPochhammer (a * q / b) q k * qPochhammer (a * q / c) q k *
          qPochhammer (a * q ^ (n + 1)) q (k + 1))) *
      (a * q ^ (n + 1) / (b * c)) ^ k

private theorem veryWellPoised_jackson_eq_sum {a b c q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    veryWellPoised a [b, c, q ^ (-(n : ℤ))] q (a * q ^ (n + 1) / (b * c)) =
      ∑ k ∈ Finset.range (n + 1), jacksonTerm a b c q n k := by
  have hqa : a * q / q ^ (-(n : ℤ)) = a * q ^ (n + 1) := by
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_assoc, ← pow_succ']
  unfold veryWellPoised
  simp only [List.map_cons, List.map_nil, qPochhammerList_cons, qPochhammerList_nil, mul_one, hqa]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [jacksonTerm]
    ring
  · intro k hk
    have hlt : n < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [qPochhammer_neg_of_gt hq0 hlt]
    simp

private theorem jacksonRHS_succ {a b c q : ℂ} (n : ℕ) :
    jacksonRHS a b c q (n + 1) = jacksonRho a b c q n * jacksonRHS a b c q n := by
  simp only [jacksonRHS, jacksonRho, qPochhammer_succ_right]
  have h1 : a * q * q ^ n = a * q ^ (n + 1) := by rw [pow_succ']; ring
  have h2 : a * q / (b * c) * q ^ n = a * q ^ (n + 1) / (b * c) := by rw [pow_succ']; ring
  have h3 : a * q / b * q ^ n = a * q ^ (n + 1) / b := by rw [pow_succ']; ring
  have h4 : a * q / c * q ^ n = a * q ^ (n + 1) / c := by rw [pow_succ']; ring
  rw [h1, h2, h3, h4, ← mul_div_mul_comm]
  generalize qPochhammer (a * q) q n = P1, qPochhammer (a * q / (b * c)) q n = P2,
    qPochhammer (a * q / b) q n = P3, qPochhammer (a * q / c) q n = P4
  congr 1 <;> ring

/-- Algebraic simplification of `jacksonRho` avoiding denominator expansion. -/
private theorem jacksonRho_eq {a b c Q : ℂ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hQb : a * Q - b ≠ 0) (hQc : a * Q - c ≠ 0) :
    (1 - a * Q) * (1 - a * Q / (b * c)) / ((1 - a * Q / b) * (1 - a * Q / c)) =
      (1 - a * Q) * (b * c - a * Q) / ((a * Q - b) * (a * Q - c)) := by
  have h1 : 1 - a * Q / (b * c) = (b * c - a * Q) / (b * c) := by field_simp [hb, hc]
  have h2 : 1 - a * Q / b = -(a * Q - b) / b := by field_simp [hb]; ring
  have h3 : 1 - a * Q / c = -(a * Q - c) / c := by field_simp [hc]; ring
  rw [h1, h2, h3]
  field_simp [hb, hc, hQb, hQc]

/-- Telescoping relation `F(n + 1, k) - ρ_n F(n, k) = G(n, k + 1) - G(n, k)` for `k = 0`. -/
private theorem jackson_telescope_zero {a b c q : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (n : ℕ)
    (hQb : a * q ^ (n + 1) - b ≠ 0) (hQc : a * q ^ (n + 1) - c ≠ 0)
    (hQ1 : 1 - a * q ^ (n + 1) ≠ 0) :
    jacksonTerm a b c q (n + 1) 0 - jacksonRho a b c q n * jacksonTerm a b c q n 0 =
      jacksonG a b c q n 1 - jacksonG a b c q n 0 := by
  simp only [jacksonTerm, jacksonRho, jacksonG, veryWellPoisedWeight, qPochhammer_zero,
    zero_add, qPochhammer_one, pow_zero, mul_one, one_mul, div_one, sub_zero]
  rw [jacksonRho_eq hb hc hQb hQc]
  generalize q ^ (n + 1) = Q at hQb hQc hQ1 ⊢
  field_simp [hQb, hQc, hQ1]
  ring

/-- Common prefix `P(n, m)` factored out of all four terms in `jackson_telescope_succ`. -/
private noncomputable def jacksonP (a b c q : ℂ) (n m : ℕ) : ℂ :=
  (qPochhammer (a * q) q m * qPochhammer b q (m + 1) * qPochhammer c q (m + 1) *
    qPochhammer (q ^ (-(n : ℤ))) q m /
    (qPochhammer q q (m + 1) * qPochhammer (a * q / b) q (m + 1) *
      qPochhammer (a * q / c) q (m + 1) * qPochhammer (a * q ^ (n + 1)) q (m + 1))) *
    (a * q ^ (n + 1) / (b * c)) ^ (m + 1)

private theorem jacksonTerm_eq_P {a b c q : ℂ} (hq0 : q ≠ 0) (n m : ℕ) :
    jacksonTerm a b c q n (m + 1) =
      jacksonP a b c q n m * ((1 - a * (q ^ (m + 1)) ^ 2) * (q ^ (n + 1) - q ^ (m + 1)) /
        q ^ (n + 1)) := by
  simp only [jacksonTerm, veryWellPoisedWeight, jacksonP]
  have hQ0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
  have hx2 : q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hneg_step : qPochhammer (q ^ (-(n : ℤ))) q (m + 1) =
      qPochhammer (q ^ (-(n : ℤ))) q m * ((q ^ (n + 1) - q ^ (m + 1)) / q ^ (n + 1)) := by
    rw [qPochhammer_succ_right]
    congr 1
    have hrat : q ^ (-(n : ℤ)) * q ^ m = q ^ (m + 1) / q ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, pow_succ', pow_succ']
      field_simp [hq0, pow_ne_zero n hq0]
    rw [hrat]
    field_simp [hQ0]
  rw [hx2, hneg_step]
  ring

private theorem jacksonTerm_succ_eq_P {a b c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n m : ℕ)
    (hab : qPochhammer (a * q / b) q (m + 1) ≠ 0)
    (hac : qPochhammer (a * q / c) q (m + 1) ≠ 0)
    (han1 : qPochhammer (a * q ^ (n + 1)) q (m + 2) ≠ 0) :
    jacksonTerm a b c q (n + 1) (m + 1) =
      jacksonP a b c q n m *
        ((1 - a * (q ^ (m + 1)) ^ 2) * q ^ (m + 1) * (q ^ (n + 1) - 1) * (1 - a * q ^ (n + 1)) /
          (q ^ (n + 1) * (1 - a * q ^ (n + 1) * q ^ (m + 1)))) := by
  simp only [jacksonTerm, veryWellPoisedWeight, jacksonP]
  have hQ0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
  have hqm1 : qPochhammer q q (m + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 (m + 1)
  have han_m1 : qPochhammer (a * q ^ (n + 1)) q (m + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_succ (m + 1)) han1
  have h1aQ : 1 - a * q ^ (n + 1) ≠ 0 := by
    have h := qPochhammer_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le (m + 1))) han1
    simpa [qPochhammer_one] using h
  have h1aQx : 1 - a * q ^ (n + 1) * q ^ (m + 1) ≠ 0 := by
    rw [qPochhammer_succ_right] at han1
    exact right_ne_zero_of_mul han1
  have hx2 : q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hneg_left : qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1) =
      ((q ^ (n + 1) - 1) / q ^ (n + 1)) * qPochhammer (q ^ (-(n : ℤ))) q m := by
    rw [qPochhammer_succ_left]
    have hshift : q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
      field_simp [hq0, pow_ne_zero n hq0]
    have h1 : 1 - q ^ (-((n + 1 : ℕ) : ℤ)) = (q ^ (n + 1) - 1) / q ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast]
      field_simp [hQ0]
    rw [hshift, h1]
  have hshift_aQ : qPochhammer (a * q ^ (n + 2)) q (m + 1) =
      qPochhammer (a * q ^ (n + 1)) q (m + 1) * (1 - a * q ^ (n + 1) * q ^ (m + 1)) /
        (1 - a * q ^ (n + 1)) := by
    have h1 : qPochhammer (a * q ^ (n + 1)) q (m + 2) =
        (1 - a * q ^ (n + 1)) * qPochhammer (a * q ^ (n + 2)) q (m + 1) := by
      rw [qPochhammer_succ_left]
      congr 1; rw [pow_succ]; ring
    have h2 : qPochhammer (a * q ^ (n + 1)) q (m + 2) =
        qPochhammer (a * q ^ (n + 1)) q (m + 1) * (1 - a * q ^ (n + 1) * q ^ (m + 1)) :=
      qPochhammer_succ_right _ _ _
    exact eq_div_of_mul_eq h1aQ (by rw [mul_comm, ← h1, h2])
  have hpow_z : (a * q ^ (n + 2) / (b * c)) ^ (m + 1) =
      q ^ (m + 1) * (a * q ^ (n + 1) / (b * c)) ^ (m + 1) := by
    have hbase : a * q ^ (n + 2) / (b * c) = q * (a * q ^ (n + 1) / (b * c)) := by
      rw [pow_succ]; ring
    rw [hbase, mul_pow]
  rw [hx2, hneg_left, hshift_aQ, hpow_z]
  generalize q ^ (n + 1) = Q at hQ0 h1aQ h1aQx han_m1 ⊢
  generalize q ^ (m + 1) = x at h1aQx ⊢
  generalize qPochhammer (a * q) q m = P1, qPochhammer b q (m + 1) = P2,
    qPochhammer c q (m + 1) = P3, qPochhammer (q ^ (-(n : ℤ))) q m = P4,
    qPochhammer q q (m + 1) = D1, qPochhammer (a * q / b) q (m + 1) = D2,
    qPochhammer (a * q / c) q (m + 1) = D3, qPochhammer (a * Q) q (m + 1) = D4
      at hqm1 hab hac han_m1 ⊢
  field_simp [hQ0, h1aQ, h1aQx, han_m1, hqm1, hab, hac]

private theorem jacksonG_eq_P {a b c q : ℂ} (hq1 : ‖q‖ < 1) (hb : b ≠ 0) (hc : c ≠ 0) (n m : ℕ)
    (hab : qPochhammer (a * q / b) q (m + 1) ≠ 0)
    (hac : qPochhammer (a * q / c) q (m + 1) ≠ 0)
    (hQb : a * q ^ (n + 1) - b ≠ 0) (hQc : a * q ^ (n + 1) - c ≠ 0)
    (han_m1 : qPochhammer (a * q ^ (n + 1)) q (m + 1) ≠ 0) :
    jacksonG a b c q n (m + 1) =
      jacksonP a b c q n m *
        ((a * q ^ (n + 1) - 1) * (q ^ (m + 1) - 1) * (a * q ^ (m + 1) - b) *
          (a * q ^ (m + 1) - c) / ((a * q ^ (n + 1) - b) * (a * q ^ (n + 1) - c))) := by
  simp only [jacksonG, jacksonP]
  have hq_step : qPochhammer q q (m + 1) = qPochhammer q q m * (-(q ^ (m + 1) - 1)) := by
    rw [qPochhammer_succ_right, pow_succ']; ring
  have hab_step : qPochhammer (a * q / b) q (m + 1) =
      qPochhammer (a * q / b) q m * (-(a * q ^ (m + 1) - b) / b) := by
    rw [qPochhammer_succ_right]
    congr 1; rw [pow_succ']; field_simp [hb]; ring
  have hac_step : qPochhammer (a * q / c) q (m + 1) =
      qPochhammer (a * q / c) q m * (-(a * q ^ (m + 1) - c) / c) := by
    rw [qPochhammer_succ_right]
    congr 1; rw [pow_succ']; field_simp [hc]; ring
  have hqm1 : qPochhammer q q (m + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 (m + 1)
  have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
  have habm : qPochhammer (a * q / b) q m ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ m) hab
  have hacm : qPochhammer (a * q / c) q m ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ m) hac
  have h1x : q ^ (m + 1) - 1 ≠ 0 := by
    have h := right_ne_zero_of_mul (hq_step ▸ hqm1)
    exact neg_ne_zero.mp h
  have h1axb : a * q ^ (m + 1) - b ≠ 0 := by
    have h := right_ne_zero_of_mul (hab_step ▸ hab)
    exact neg_ne_zero.mp (div_ne_zero_iff.mp h).1
  have h1axc : a * q ^ (m + 1) - c ≠ 0 := by
    have h := right_ne_zero_of_mul (hac_step ▸ hac)
    exact neg_ne_zero.mp (div_ne_zero_iff.mp h).1
  rw [hq_step, hab_step, hac_step, pow_succ (a * q ^ (n + 1) / (b * c)) m]
  generalize q ^ (n + 1) = Q at hQb hQc han_m1 ⊢
  generalize q ^ (m + 1) = x at h1x h1axb h1axc ⊢
  generalize qPochhammer (a * q) q m = P1, qPochhammer b q (m + 1) = P2,
    qPochhammer c q (m + 1) = P3, qPochhammer (q ^ (-(n : ℤ))) q m = P4,
    qPochhammer q q m = D1, qPochhammer (a * q / b) q m = D2,
    qPochhammer (a * q / c) q m = D3, qPochhammer (a * Q) q (m + 1) = D4,
    (a * Q / (b * c)) ^ m = Z at hqm habm hacm han_m1 ⊢
  field_simp [hb, hc, hQb, hQc, hqm, habm, hacm, han_m1, h1x, h1axb, h1axc]

private theorem jacksonG_succ_eq_P {a b c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n m : ℕ)
    (hab : qPochhammer (a * q / b) q (m + 1) ≠ 0)
    (hac : qPochhammer (a * q / c) q (m + 1) ≠ 0)
    (hQb : a * q ^ (n + 1) - b ≠ 0) (hQc : a * q ^ (n + 1) - c ≠ 0)
    (han1 : qPochhammer (a * q ^ (n + 1)) q (m + 2) ≠ 0) :
    jacksonG a b c q n (m + 2) =
      jacksonP a b c q n m *
        (-(a * q ^ (n + 1) - 1) * a * q ^ (n + 1) * (1 - a * q ^ (m + 1)) *
          (1 - b * q ^ (m + 1)) * (1 - c * q ^ (m + 1)) * (q ^ (n + 1) - q ^ (m + 1)) /
          (q ^ (n + 1) * (a * q ^ (n + 1) - b) * (a * q ^ (n + 1) - c) *
            (1 - a * q ^ (n + 1) * q ^ (m + 1)))) := by
  simp only [jacksonG, jacksonP]
  have hQ0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
  have haq_step : qPochhammer (a * q) q (m + 1) =
      qPochhammer (a * q) q m * (1 - a * q ^ (m + 1)) := by
    rw [qPochhammer_succ_right]; congr 1; rw [pow_succ']; ring
  have hb_step : qPochhammer b q (m + 2) = qPochhammer b q (m + 1) * (1 - b * q ^ (m + 1)) :=
    qPochhammer_succ_right _ _ _
  have hc_step : qPochhammer c q (m + 2) = qPochhammer c q (m + 1) * (1 - c * q ^ (m + 1)) :=
    qPochhammer_succ_right _ _ _
  have hneg_step : qPochhammer (q ^ (-(n : ℤ))) q (m + 1) =
      qPochhammer (q ^ (-(n : ℤ))) q m * ((q ^ (n + 1) - q ^ (m + 1)) / q ^ (n + 1)) := by
    rw [qPochhammer_succ_right]
    congr 1
    have hrat : q ^ (-(n : ℤ)) * q ^ m = q ^ (m + 1) / q ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, pow_succ', pow_succ']
      field_simp [hq0, pow_ne_zero n hq0]
    rw [hrat]
    field_simp [hQ0]
  have haQ_step : qPochhammer (a * q ^ (n + 1)) q (m + 2) =
      qPochhammer (a * q ^ (n + 1)) q (m + 1) * (1 - a * q ^ (n + 1) * q ^ (m + 1)) :=
    qPochhammer_succ_right _ _ _
  rw [haq_step, hb_step, hc_step, hneg_step, haQ_step]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem jackson_zeilberger_rat {a b c x Q : ℂ}
    (hQ0 : Q ≠ 0) (hQb : a * Q - b ≠ 0) (hQc : a * Q - c ≠ 0) (h1aQx : 1 - a * Q * x ≠ 0) :
    (1 - a * x ^ 2) * x * (Q - 1) * (1 - a * Q) / (Q * (1 - a * Q * x)) -
        (1 - a * Q) * (b * c - a * Q) / ((a * Q - b) * (a * Q - c)) *
          ((1 - a * x ^ 2) * (Q - x) / Q) =
      -(a * Q - 1) * a * Q * (1 - a * x) * (1 - b * x) * (1 - c * x) * (Q - x) /
          (Q * (a * Q - b) * (a * Q - c) * (1 - a * Q * x)) -
        (a * Q - 1) * (x - 1) * (a * x - b) * (a * x - c) /
          ((a * Q - b) * (a * Q - c)) := by
  have h1axQ : 1 - a * x * Q ≠ 0 := by rwa [mul_right_comm]
  field_simp [hQ0, hQb, hQc, h1aQx, h1axQ]
  linear_combination (1 - a * Q) * jackson_zeilberger_poly a b c x Q

/-- Telescoping relation `F(n + 1, m + 1) - ρ_n F(n, m + 1) = G(n, m + 2) - G(n, m + 1)`. -/
private theorem jackson_telescope_succ {a b c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (n m : ℕ)
    (hab : qPochhammer (a * q / b) q (m + 1) ≠ 0)
    (hac : qPochhammer (a * q / c) q (m + 1) ≠ 0)
    (hQb : a * q ^ (n + 1) - b ≠ 0) (hQc : a * q ^ (n + 1) - c ≠ 0)
    (han1 : qPochhammer (a * q ^ (n + 1)) q (m + 2) ≠ 0) :
    jacksonTerm a b c q (n + 1) (m + 1) - jacksonRho a b c q n * jacksonTerm a b c q n (m + 1) =
      jacksonG a b c q n (m + 2) - jacksonG a b c q n (m + 1) := by
  have hQ0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
  have han_m1 : qPochhammer (a * q ^ (n + 1)) q (m + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_succ (m + 1)) han1
  have h1aQx : 1 - a * q ^ (n + 1) * q ^ (m + 1) ≠ 0 := by
    rw [qPochhammer_succ_right] at han1
    exact right_ne_zero_of_mul han1
  rw [jacksonTerm_eq_P hq0 n m, jacksonTerm_succ_eq_P hq0 hq1 n m hab hac han1,
    jacksonG_eq_P hq1 hb hc n m hab hac hQb hQc han_m1,
    jacksonG_succ_eq_P hq0 hq1 n m hab hac hQb hQc han1]
  have hrho : jacksonRho a b c q n =
      (1 - a * q ^ (n + 1)) * (b * c - a * q ^ (n + 1)) /
        ((a * q ^ (n + 1) - b) * (a * q ^ (n + 1) - c)) :=
    jacksonRho_eq hb hc hQb hQc
  rw [hrho]
  linear_combination
    jacksonP a b c q n m * jackson_zeilberger_rat hQ0 hQb hQc h1aQx

/-- Jackson's `₆φ₅` summation for generic `a` avoiding all intermediate Zeilberger denominators. -/
private theorem jackson6phi5_generic {a b c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (n : ℕ)
    (hab : qPochhammer (a * q / b) q n ≠ 0)
    (hac : qPochhammer (a * q / c) q n ≠ 0)
    (ha_all : ∀ j : ℕ, j < 2 * n + 1 → a * q ^ (j + 1) ≠ 1) :
    ∑ k ∈ Finset.range (n + 1), jacksonTerm a b c q n k = jacksonRHS a b c q n := by
  induction n with
  | zero =>
    simp [jacksonTerm, jacksonRHS, veryWellPoisedWeight]
  | succ n ih =>
    have hab_n : qPochhammer (a * q / b) q n ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ n) hab
    have hac_n : qPochhammer (a * q / c) q n ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ n) hac
    have ha_n : ∀ j : ℕ, j < 2 * n + 1 → a * q ^ (j + 1) ≠ 1 :=
      fun j hj ↦ ha_all j (by omega)
    have hSn := ih hab_n hac_n ha_n
    have hQb : a * q ^ (n + 1) - b ≠ 0 := by
      rw [qPochhammer_succ_right] at hab
      have hfac := right_ne_zero_of_mul hab
      intro h0
      apply hfac
      have heq : a * q / b * q ^ n = a * q ^ (n + 1) / b := by rw [pow_succ']; ring
      rw [heq, sub_eq_zero.mp h0, div_self hb, sub_self]
    have hQc : a * q ^ (n + 1) - c ≠ 0 := by
      rw [qPochhammer_succ_right] at hac
      have hfac := right_ne_zero_of_mul hac
      intro h0
      apply hfac
      have heq : a * q / c * q ^ n = a * q ^ (n + 1) / c := by rw [pow_succ']; ring
      rw [heq, sub_eq_zero.mp h0, div_self hc, sub_self]
    have hQ1 : 1 - a * q ^ (n + 1) ≠ 0 :=
      sub_ne_zero.mpr (ha_all n (by omega)).symm
    have htel : ∀ k ∈ Finset.range (n + 2),
        jacksonTerm a b c q (n + 1) k - jacksonRho a b c q n * jacksonTerm a b c q n k =
          jacksonG a b c q n (k + 1) - jacksonG a b c q n k := by
      intro k hk
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      cases k with
      | zero => exact jackson_telescope_zero hb hc n hQb hQc hQ1
      | succ m =>
        have hab_m : qPochhammer (a * q / b) q (m + 1) ≠ 0 :=
          qPochhammer_ne_zero_of_le hk_le hab
        have hac_m : qPochhammer (a * q / c) q (m + 1) ≠ 0 :=
          qPochhammer_ne_zero_of_le hk_le hac
        have han1 : qPochhammer (a * q ^ (n + 1)) q (m + 2) ≠ 0 := by
          apply qPochhammer_ne_zero
          intro j hj
          have hpow : a * q ^ (n + 1) * q ^ j = a * q ^ ((n + j) + 1) := by
            rw [mul_assoc, ← pow_add]; congr 2; omega
          rw [hpow]
          exact ha_all (n + j) (by omega)
        exact jackson_telescope_succ hq0 hq1 hb hc n m hab_m hac_m hQb hQc han1
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 2),
          (jacksonTerm a b c q (n + 1) k - jacksonRho a b c q n * jacksonTerm a b c q n k) =
        ∑ k ∈ Finset.range (n + 2),
          (jacksonG a b c q n (k + 1) - jacksonG a b c q n k) :=
      Finset.sum_congr rfl htel
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub (jacksonG a b c q n)] at hsum_eq
    have hG0 : jacksonG a b c q n 0 = 0 := rfl
    have hGtop : jacksonG a b c q n (n + 2) = 0 := by
      simp only [jacksonG, qPochhammer_neg_of_gt hq0 (Nat.lt_succ_self n), mul_zero, zero_div,
        zero_mul]
    have hFtop : jacksonTerm a b c q n (n + 1) = 0 := by
      simp only [jacksonTerm, qPochhammer_neg_of_gt hq0 (Nat.lt_succ_self n), mul_zero, zero_div,
        zero_mul]
    have hFsum : ∑ k ∈ Finset.range (n + 2), jacksonTerm a b c q n k =
        ∑ k ∈ Finset.range (n + 1), jacksonTerm a b c q n k := by
      rw [Finset.sum_range_succ, hFtop, add_zero]
    rw [hG0, hGtop, sub_self, hFsum] at hsum_eq
    have hrec : ∑ k ∈ Finset.range (n + 2), jacksonTerm a b c q (n + 1) k =
        jacksonRho a b c q n * ∑ k ∈ Finset.range (n + 1), jacksonTerm a b c q n k :=
      sub_eq_zero.mp hsum_eq
    rw [hrec, hSn, jacksonRHS_succ]

private theorem continuousAt_jacksonTerm {a b c q : ℂ} (hq1 : ‖q‖ < 1) {n k : ℕ} (hkn : k ≤ n)
    (hab : qPochhammer (a * q / b) q n ≠ 0)
    (hac : qPochhammer (a * q / c) q n ≠ 0)
    (han : qPochhammer (a * q ^ (n + 1)) q n ≠ 0) :
    ContinuousAt (fun a' : ℂ ↦ jacksonTerm a' b c q n k) a := by
  have hpoch : ∀ m : ℕ, Continuous (fun x : ℂ ↦ qPochhammer x q m) := fun m ↦ by
    unfold qPochhammer; fun_prop
  have hvwp : Continuous (fun x : ℂ ↦ veryWellPoisedWeight x q k) := by
    cases k with
    | zero => simp only [veryWellPoisedWeight]; exact continuous_const
    | succ m =>
      simp only [veryWellPoisedWeight]
      exact (continuous_const.sub (continuous_id.mul continuous_const)).mul
        ((hpoch m).comp (continuous_id.mul continuous_const))
  have hnum : Continuous (fun a' : ℂ ↦
      veryWellPoisedWeight a' q k * qPochhammer b q k * qPochhammer c q k *
        qPochhammer (q ^ (-(n : ℤ))) q k) :=
    ((hvwp.mul continuous_const).mul continuous_const).mul continuous_const
  have hden1 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q / b) q k) :=
    (hpoch k).comp ((continuous_id.mul continuous_const).div_const b)
  have hden2 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q / c) q k) :=
    (hpoch k).comp ((continuous_id.mul continuous_const).div_const c)
  have hden3 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q ^ (n + 1)) q k) :=
    (hpoch k).comp (continuous_id.mul continuous_const)
  have hden : Continuous (fun a' : ℂ ↦
      qPochhammer q q k * qPochhammer (a' * q / b) q k *
        qPochhammer (a' * q / c) q k * qPochhammer (a' * q ^ (n + 1)) q k) :=
    ((continuous_const.mul hden1).mul hden2).mul hden3
  have hden_ne : qPochhammer q q k * qPochhammer (a * q / b) q k *
      qPochhammer (a * q / c) q k * qPochhammer (a * q ^ (n + 1)) q k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (qPochhammer_self_ne_zero hq1 k)
      (qPochhammer_ne_zero_of_le hkn hab)) (qPochhammer_ne_zero_of_le hkn hac))
      (qPochhammer_ne_zero_of_le hkn han)
  have hpow : Continuous (fun a' : ℂ ↦ (a' * q ^ (n + 1) / (b * c)) ^ k) :=
    ((continuous_id.mul continuous_const).div_const (b * c)).pow k
  unfold jacksonTerm
  exact (hnum.continuousAt.div hden.continuousAt hden_ne).mul hpow.continuousAt

private theorem continuousAt_jacksonRHS {a b c q : ℂ} (n : ℕ)
    (hab : qPochhammer (a * q / b) q n ≠ 0) (hac : qPochhammer (a * q / c) q n ≠ 0) :
    ContinuousAt (fun a' : ℂ ↦ jacksonRHS a' b c q n) a := by
  have hpoch : Continuous (fun x : ℂ ↦ qPochhammer x q n) := by unfold qPochhammer; fun_prop
  have hn1 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q) q n) :=
    hpoch.comp (continuous_id.mul continuous_const)
  have hn2 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q / (b * c)) q n) :=
    hpoch.comp ((continuous_id.mul continuous_const).div_const (b * c))
  have hd1 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q / b) q n) :=
    hpoch.comp ((continuous_id.mul continuous_const).div_const b)
  have hd2 : Continuous (fun a' : ℂ ↦ qPochhammer (a' * q / c) q n) :=
    hpoch.comp ((continuous_id.mul continuous_const).div_const c)
  unfold jacksonRHS
  exact (hn1.mul hn2).continuousAt.div (hd1.mul hd2).continuousAt (mul_ne_zero hab hac)

/-- **Theorem 8.4.1** (`p7:thm:j65`). Jackson's terminating very-well-poised `₆φ₅` summation
(with `veryWellPoisedWeight` so that `a = 1` is included; the 6-variable `q`-Zeilberger
certificate is proved in several steps above):
`₆W₅(a; b, c, q^{-n}; q, a q^{n+1}/(bc)) = (aq, aq/(bc); q)_n / (aq/b, aq/c; q)_n`. -/
theorem jackson6phi5 {a b c q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : qPochhammer (a * q / b) q n ≠ 0)
    (hac : qPochhammer (a * q / c) q n ≠ 0)
    (han : qPochhammer (a * q ^ (n + 1)) q n ≠ 0) :
    veryWellPoised a [b, c, q ^ (-(n : ℤ))] q (a * q ^ (n + 1) / (b * c)) =
      qPochhammerList [a * q, a * q / (b * c)] q n /
        qPochhammerList [a * q / b, a * q / c] q n := by
  rw [veryWellPoised_jackson_eq_sum hq0 n]
  simp only [qPochhammerList_cons, qPochhammerList_nil, mul_one]
  change ∑ k ∈ Finset.range (n + 1), jacksonTerm a b c q n k = jacksonRHS a b c q n
  have hcont_L : ContinuousAt
      (fun a' : ℂ ↦ ∑ k ∈ Finset.range (n + 1), jacksonTerm a' b c q n k) a := by
    have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, ContinuousAt (fun a' : ℂ ↦ jacksonTerm a' b c q n k) a) →
        ContinuousAt (fun a' : ℂ ↦ ∑ k ∈ s, jacksonTerm a' b c q n k) a := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp [continuousAt_const]
      | @insert k s hk ih =>
        intro hs
        have h1 := hs k (Finset.mem_insert_self k s)
        have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        have hadd : ContinuousAt (fun a' : ℂ ↦
            jacksonTerm a' b c q n k + ∑ j ∈ s, jacksonTerm a' b c q n j) a := h1.add h2
        exact hadd.congr (Eventually.of_forall fun a' ↦ (Finset.sum_insert hk).symm)
    exact hsum (Finset.range (n + 1)) (fun k hk ↦
      continuousAt_jacksonTerm hq1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hab hac han)
  have hcont_R : ContinuousAt (fun a' : ℂ ↦ jacksonRHS a' b c q n) a :=
    continuousAt_jacksonRHS n hab hac
  have hpoch : Continuous (fun x : ℂ ↦ qPochhammer x q n) := by unfold qPochhammer; fun_prop
  let bad : Finset ℂ := (Finset.range (2 * n + 1)).image (fun j ↦ (q ^ (j + 1))⁻¹)
  have hU_open : IsOpen ((bad : Set ℂ) \ {a})ᶜ :=
    (bad.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hne_ab : ∀ᶠ a' : ℂ in 𝓝 a, qPochhammer (a' * q / b) q n ≠ 0 :=
    (hpoch.comp ((continuous_id.mul continuous_const).div_const b)).continuousAt.eventually_ne hab
  have hne_ac : ∀ᶠ a' : ℂ in 𝓝 a, qPochhammer (a' * q / c) q n ≠ 0 :=
    (hpoch.comp ((continuous_id.mul continuous_const).div_const c)).continuousAt.eventually_ne hac
  have hev : (fun a' : ℂ ↦ ∑ k ∈ Finset.range (n + 1), jacksonTerm a' b c q n k) =ᶠ[𝓝[≠] a]
      (fun a' : ℂ ↦ jacksonRHS a' b c q n) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds (by simp)), self_mem_nhdsWithin,
      nhdsWithin_le_nhds hne_ab, nhdsWithin_le_nhds hne_ac] with a' hnotbad hne hab' hac'
    refine jackson6phi5_generic hq0 hq1 hb hc n hab' hac' (fun j hj heq ↦ ?_)
    apply hnotbad
    refine ⟨?_, hne⟩
    simp only [Finset.mem_coe, bad, Finset.mem_image, Finset.mem_range]
    refine ⟨j, hj, ?_⟩
    exact (eq_inv_of_mul_eq_one_left heq).symm
  exact tendsto_nhds_unique (hcont_L.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_R.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

end MockTheta.BaileyChain
