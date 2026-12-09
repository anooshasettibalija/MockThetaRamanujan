import Mathlib

/-!
# `q`-Pochhammer symbols and Gaussian binomial coefficients

Shared definitions (used by `ThirdOrder`, `SeventhOrder`, `FifthOrder`, `SeventeenFunctions`, `BaileyChain`, `HarmonicMaass`, `MockThetaConjectures`, `FifthOrderVector` and `ThirdSeventhVectors`).
TeX: Chapter 8 (Bailey Pairs, Bailey's Lemma and the Bailey Chain), §8.2 Basic
hypergeometric series; and Definition `p2:def:poch` (Chapter 3, §3.1 Ramanujan's definition and the
seven functions) for convergence and non-vanishing when `‖q‖ < 1`.

Finite and infinite `q`-Pochhammer symbols over `ℂ`, their multi-parameter versions, the usual
recurrences, splitting and reflection identities, convergence and non-vanishing of the infinite
product for `‖q‖ < 1`, and Gaussian binomial coefficients with their Pascal recurrences and
integrality (they are values of polynomials with integer coefficients).

## Main declarations
* `MockTheta.BaileyChain.qPochhammer x q n` — `(x; q)_n = ∏ k ∈ Finset.range n, (1 - x * q ^ k)`.
* `MockTheta.BaileyChain.qPochhammerInf x q` — `(x; q)_∞ = ∏' k : ℕ, (1 - x * q ^ k)`.
* `MockTheta.BaileyChain.qPochhammerList`, `MockTheta.BaileyChain.qPochhammerInfList` — the multi-parameter
  abbreviations `(x₁, …, xₘ; q)_n` and `(x₁, …, xₘ; q)_∞`.
* `MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf` — `(x; q)_n → (x; q)_∞` for `‖q‖ < 1`.
* `MockTheta.BaileyChain.qPochhammerInf_eq_zero_iff` — `(x; q)_∞ = 0` iff some factor vanishes.
* `MockTheta.BaileyChain.qPochhammer_neg` — the reflection formula for `(x; q)_{n-k}`.
* `MockTheta.BaileyChain.gaussBinom` — the Gaussian binomial coefficient `[N k]_q`.
* `MockTheta.BaileyChain.gaussBinom_succ_left`, `MockTheta.BaileyChain.gaussBinom_succ_right` — the two
  `q`-Pascal recurrences.
* `MockTheta.BaileyChain.gaussBinom_mem_intPoly` — `[N k]_q` is a polynomial in `q` with integer
  coefficients.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.1.3`, `8.2.1`, `8.2.2`,
`8.2.3`, `8.2.4`.
-/

namespace MockTheta.BaileyChain

open Filter Topology

/-! ### Row 8.2.1: `q`-Pochhammer symbols (`p7:def:poch`, `p2:def:poch`) -/

/-- The finite `q`-Pochhammer symbol `(x; q)_n = ∏_{k=0}^{n-1} (1 - x q^k)`. -/
def qPochhammer (x q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - x * q ^ k)

/-- The infinite `q`-Pochhammer symbol `(x; q)_∞ = ∏_{k ≥ 0} (1 - x q^k)`. -/
noncomputable def qPochhammerInf (x q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - x * q ^ k)

/-- Multi-parameter finite `q`-Pochhammer symbol `(x₁, …, xₘ; q)_n = ∏ᵢ (xᵢ; q)_n`. -/
def qPochhammerList (xs : List ℂ) (q : ℂ) (n : ℕ) : ℂ :=
  (xs.map (fun x ↦ qPochhammer x q n)).prod

/-- Multi-parameter infinite `q`-Pochhammer symbol `(x₁, …, xₘ; q)_∞ = ∏ᵢ (xᵢ; q)_∞`. -/
noncomputable def qPochhammerInfList (xs : List ℂ) (q : ℂ) : ℂ :=
  (xs.map (fun x ↦ qPochhammerInf x q)).prod

@[simp]
theorem qPochhammer_zero (x q : ℂ) : qPochhammer x q 0 = 1 := by
  simp [qPochhammer]

@[simp]
theorem qPochhammer_one (x q : ℂ) : qPochhammer x q 1 = 1 - x := by
  simp [qPochhammer]

@[simp]
theorem qPochhammerList_nil (q : ℂ) (n : ℕ) : qPochhammerList [] q n = 1 := rfl

@[simp]
theorem qPochhammerList_cons (x : ℂ) (xs : List ℂ) (q : ℂ) (n : ℕ) :
    qPochhammerList (x :: xs) q n = qPochhammer x q n * qPochhammerList xs q n := rfl

@[simp]
theorem qPochhammerInfList_nil (q : ℂ) : qPochhammerInfList [] q = 1 := rfl

@[simp]
theorem qPochhammerInfList_cons (x : ℂ) (xs : List ℂ) (q : ℂ) :
    qPochhammerInfList (x :: xs) q = qPochhammerInf x q * qPochhammerInfList xs q := rfl

/-- `(x; q)_n = 0` if and only if some factor `1 - x q^k` (`k < n`) vanishes. -/
theorem qPochhammer_eq_zero_iff (x q : ℂ) (n : ℕ) :
    qPochhammer x q n = 0 ↔ ∃ k < n, x * q ^ k = 1 := by
  rw [qPochhammer, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, sub_eq_zero]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩

/-- `(x; q)_n ≠ 0` when no factor `1 - x q^k` (`k < n`) vanishes. -/
theorem qPochhammer_ne_zero {x q : ℂ} {n : ℕ} (h : ∀ k < n, x * q ^ k ≠ 1) :
    qPochhammer x q n ≠ 0 := by
  rw [ne_eq, qPochhammer_eq_zero_iff]
  rintro ⟨k, hk, heq⟩
  exact h k hk heq

/-- For `‖q‖ < 1`, `(q; q)_n ≠ 0` for every `n : ℕ`. -/
theorem qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q q n ≠ 0 := by
  apply qPochhammer_ne_zero
  intro k _ h
  have h1 : ‖q * q ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_pow] at h1
  have hlt : ‖q‖ * ‖q‖ ^ k < 1 := by
    calc
      ‖q‖ * ‖q‖ ^ k ≤ ‖q‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = ‖q‖ := mul_one _
      _ < 1 := hq
  linarith

/-- For `‖q‖ < 1`, the norms `‖x * q ^ k‖` are summable. -/
theorem summable_norm_mul_pow (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ ‖x * q ^ k‖) := by
  have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  simpa [norm_mul, norm_pow] using hgeom.mul_left ‖x‖

/-- For `‖q‖ < 1`, the infinite product `∏' k, (1 - x * q ^ k)` converges unconditionally. -/
theorem multipliable_qPochhammerInf (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ ↦ 1 - x * q ^ k) :=
  multipliable_one_sub_of_summable (summable_norm_mul_pow x hq)

/-- For `‖q‖ < 1`, the finite products `(x; q)_n` converge to `(x; q)_∞` as `n → ∞`. -/
theorem tendsto_qPochhammer_qPochhammerInf (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n ↦ qPochhammer x q n) atTop (𝓝 (qPochhammerInf x q)) :=
  (multipliable_qPochhammerInf x hq).hasProd.tendsto_prod_nat

/-- For `‖q‖ < 1`, `(x; q)_∞ ≠ 0` when no factor `1 - x q^k` vanishes. -/
theorem qPochhammerInf_ne_zero {x q : ℂ} (hq : ‖q‖ < 1) (hx : ∀ k : ℕ, x * q ^ k ≠ 1) :
    qPochhammerInf x q ≠ 0 := by
  have hterm : ∀ k : ℕ, 1 + -(x * q ^ k) ≠ 0 := by
    intro k h
    apply hx k
    linear_combination -h
  have hsum : Summable (fun k : ℕ ↦ ‖-(x * q ^ k)‖) := by
    simpa only [norm_neg] using summable_norm_mul_pow x hq
  have hne := tprod_one_add_ne_zero_of_summable hterm hsum
  simpa only [qPochhammerInf, sub_eq_add_neg] using hne

/-- For `‖q‖ < 1`, `(x; q)_∞ = 0` if and only if `x q^k = 1` for some `k : ℕ`. -/
theorem qPochhammerInf_eq_zero_iff (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf x q = 0 ↔ ∃ k : ℕ, x * q ^ k = 1 := by
  constructor
  · intro h0
    by_contra h
    exact qPochhammerInf_ne_zero hq (not_exists.mp h) h0
  · rintro ⟨k, hk⟩
    exact tprod_of_exists_eq_zero ⟨k, by rw [hk, sub_self]⟩

/-- For `‖q‖ < 1`, `(q; q)_∞ ≠ 0`. -/
theorem qPochhammerInf_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q ≠ 0 := by
  apply qPochhammerInf_ne_zero hq
  intro k h
  have h1 : ‖q * q ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_pow] at h1
  have hlt : ‖q‖ * ‖q‖ ^ k < 1 := by
    calc
      ‖q‖ * ‖q‖ ^ k ≤ ‖q‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = ‖q‖ := mul_one _
      _ < 1 := hq
  linarith

/-- Splitting an infinite `q`-Pochhammer symbol after `n` factors:
`(x; q)_∞ = (x; q)_n * (x q^n; q)_∞`. -/
theorem qPochhammerInf_split (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf x q = qPochhammer x q n * qPochhammerInf (x * q ^ n) q := by
  have hshift : Tendsto (fun m ↦ n + m) atTop atTop := by
    simpa only [add_comm] using tendsto_add_atTop_nat n
  have h1 : Tendsto (fun m ↦ qPochhammer x q (n + m)) atTop (𝓝 (qPochhammerInf x q)) :=
    (tendsto_qPochhammer_qPochhammerInf x hq).comp hshift
  have h2 : Tendsto (fun m ↦ qPochhammer x q n * qPochhammer (x * q ^ n) q m) atTop
      (𝓝 (qPochhammer x q n * qPochhammerInf (x * q ^ n) q)) :=
    (tendsto_qPochhammer_qPochhammerInf (x * q ^ n) hq).const_mul _
  have heq : ∀ m, qPochhammer x q (n + m) = qPochhammer x q n * qPochhammer (x * q ^ n) q m := by
    intro m
    simp only [qPochhammer, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [pow_add, mul_assoc]
  exact tendsto_nhds_unique h1 (by simpa only [← heq] using h2)

/-- Shifting an infinite `q`-Pochhammer symbol by one step:
`(x; q)_∞ = (1 - x) * (x q; q)_∞`. -/
theorem qPochhammerInf_shift (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf x q = (1 - x) * qPochhammerInf (x * q) q := by
  simpa [qPochhammer_one, pow_one] using qPochhammerInf_split x hq 1

/-! ### Row 8.2.2: Elementary `q`-Pochhammer identities (`p7:lem:pochid`) -/

/-- Left step recurrence: `(x; q)_{n+1} = (1 - x) (x q; q)_n`. -/
theorem qPochhammer_succ_left (x q : ℂ) (n : ℕ) :
    qPochhammer x q (n + 1) = (1 - x) * qPochhammer (x * q) q n := by
  simp only [qPochhammer, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [pow_succ', mul_assoc]

/-- Right step recurrence: `(x; q)_{n+1} = (x; q)_n (1 - x q^n)`. -/
theorem qPochhammer_succ_right (x q : ℂ) (n : ℕ) :
    qPochhammer x q (n + 1) = qPochhammer x q n * (1 - x * q ^ n) := by
  simp [qPochhammer, Finset.prod_range_succ]

/-- Lemma `p7:lem:pochid`(1): `(x; q)_{n+1} = (1 - x)(x q; q)_n = (x; q)_n (1 - x q^n)`. -/
theorem qPochhammer_rec (x q : ℂ) (n : ℕ) :
    qPochhammer x q (n + 1) = (1 - x) * qPochhammer (x * q) q n ∧
    qPochhammer x q (n + 1) = qPochhammer x q n * (1 - x * q ^ n) :=
  ⟨qPochhammer_succ_left x q n, qPochhammer_succ_right x q n⟩

/-- Additive splitting: `(x; q)_{k + m} = (x; q)_k (x q^k; q)_m`. -/
theorem qPochhammer_add (x q : ℂ) (k m : ℕ) :
    qPochhammer x q (k + m) = qPochhammer x q k * qPochhammer (x * q ^ k) q m := by
  simp only [qPochhammer, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_add, mul_assoc]

/-- Lemma `p7:lem:pochid`(2): for `k ≤ n`, `(x; q)_n = (x; q)_k (x q^k; q)_{n - k}`. -/
theorem qPochhammer_split (x q : ℂ) {k n : ℕ} (hk : k ≤ n) :
    qPochhammer x q n = qPochhammer x q k * qPochhammer (x * q ^ k) q (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  exact qPochhammer_add x q k (n - k)

/-- Cleared-denominator form of Lemma `p7:lem:pochid`(3): for `q ≠ 0` and `k ≤ n`,
`(q^{-n}; q)_k * (q)_{n-k} = (q)_n * (-1)^k * q^{C(k,2) - n k}`. -/
theorem qPochhammer_neg_mul {q : ℂ} (hq : q ≠ 0) {k n : ℕ} (hk : k ≤ n) :
    qPochhammer (q ^ (-(n : ℤ))) q k * qPochhammer q q (n - k) =
      qPochhammer q q n * (-1) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) := by
  have hfac : qPochhammer (q ^ (-(n : ℤ))) q k =
      ((-1) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ))) *
        ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) := by
    have hterm : ∀ j ∈ Finset.range k,
        1 - q ^ (-(n : ℤ)) * q ^ j = (-q ^ ((j : ℤ) - (n : ℤ))) * (1 - q ^ (n - j)) := by
      intro j hj
      have hjle : j ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hj)) hk
      have hz1 : q ^ (-(n : ℤ)) * q ^ j = q ^ ((j : ℤ) - (n : ℤ)) := by
        rw [← zpow_natCast q j, ← zpow_add₀ hq]
        congr 1
        ring
      have hz2 : q ^ ((j : ℤ) - (n : ℤ)) * q ^ (n - j) = 1 := by
        rw [← zpow_natCast q (n - j), ← zpow_add₀ hq, Nat.cast_sub hjle]
        have hexp : (j : ℤ) - (n : ℤ) + ((n : ℤ) - (j : ℤ)) = 0 := by ring
        rw [hexp, zpow_zero]
      rw [hz1, mul_sub, mul_one, neg_mul, sub_neg_eq_add, hz2]
      ring
    rw [qPochhammer, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    have hneg : ∏ j ∈ Finset.range k, (-q ^ ((j : ℤ) - (n : ℤ))) =
        (-1) ^ k * ∏ j ∈ Finset.range k, q ^ ((j : ℤ) - (n : ℤ)) := by
      have : ∀ j ∈ Finset.range k,
          -q ^ ((j : ℤ) - (n : ℤ)) = (-1 : ℂ) * q ^ ((j : ℤ) - (n : ℤ)) := fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hneg]
    congr 1
    have hprod_zpow : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
        ∏ j ∈ s, q ^ f j = q ^ (∑ j ∈ s, f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]
    rw [hprod_zpow]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum : ∑ j ∈ Finset.range k, (j : ℤ) = (k.choose 2 : ℤ) := by
      rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
    rw [hsum]
    ring
  have hprod : (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) * qPochhammer q q (n - k) =
      qPochhammer q q n := by
    have hrefl : ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) =
        qPochhammer (q * q ^ (n - k)) q k := by
      rw [← Finset.prod_range_reflect (fun j ↦ 1 - q ^ (n - j)) k, qPochhammer]
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      have hexp : n - (k - 1 - i) = (n - k) + 1 + i := by omega
      rw [hexp]
      congr 1
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hrefl, mul_comm]
    have hsplit := qPochhammer_split q q (Nat.sub_le n k)
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    rw [hsub] at hsplit
    exact hsplit.symm
  rw [hfac, mul_assoc, hprod]
  ring

/-- Lemma `p7:lem:pochid`(3), first part: for `q ≠ 0`, `(q)_{n-k} ≠ 0`, and `k ≤ n`,
`(q^{-n}; q)_k = ((q)_n / (q)_{n-k}) * (-1)^k * q^{C(k,2) - n k}`. -/
theorem qPochhammer_neg {q : ℂ} (hq : q ≠ 0) {k n : ℕ} (hk : k ≤ n)
    (hden : qPochhammer q q (n - k) ≠ 0) :
    qPochhammer (q ^ (-(n : ℤ))) q k =
      (qPochhammer q q n / qPochhammer q q (n - k)) * (-1) ^ k *
        q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) := by
  have h := qPochhammer_neg_mul hq hk
  calc
    qPochhammer (q ^ (-(n : ℤ))) q k
      = (qPochhammer (q ^ (-(n : ℤ))) q k * qPochhammer q q (n - k)) /
          qPochhammer q q (n - k) := by rw [mul_div_cancel_right₀ _ hden]
    _ = (qPochhammer q q n * (-1) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ))) /
          qPochhammer q q (n - k) := by rw [h]
    _ = (qPochhammer q q n / qPochhammer q q (n - k)) * (-1) ^ k *
          q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) := by ring

/-- Lemma `p7:lem:pochid`(3), second part: for `q ≠ 0` and `k > n`, `(q^{-n}; q)_k = 0`. -/
theorem qPochhammer_neg_of_gt {q : ℂ} (hq : q ≠ 0) {k n : ℕ} (hk : n < k) :
    qPochhammer (q ^ (-(n : ℤ))) q k = 0 := by
  rw [qPochhammer_eq_zero_iff]
  refine ⟨n, hk, ?_⟩
  rw [← zpow_natCast q n, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]

/-- Lemma `p7:lem:pochid`(4): for `q ≠ 0`, `(q)_n ≠ 0`, and `k ≤ n`,
`1 / (q)_{n-k} = ((q^{-n}; q)_k / (q)_n) * (-1)^k * q^{n k - C(k,2)}`. -/
theorem one_div_qPochhammer_sub {q : ℂ} (hq : q ≠ 0) {k n : ℕ} (hk : k ≤ n)
    (hn : qPochhammer q q n ≠ 0) :
    1 / qPochhammer q q (n - k) =
      (qPochhammer (q ^ (-(n : ℤ))) q k / qPochhammer q q n) * (-1) ^ k *
        q ^ ((n * k : ℤ) - (k.choose 2 : ℤ)) := by
  have hden : qPochhammer q q (n - k) ≠ 0 := by
    intro h0
    apply hn
    rw [qPochhammer_split q q (Nat.sub_le n k), h0, zero_mul]
  have h := qPochhammer_neg_mul hq hk
  have hsign : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow : q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) *
      q ^ ((n * k : ℤ) - (k.choose 2 : ℤ)) = 1 := by
    rw [← zpow_add₀ hq]
    have hexp : (k.choose 2 : ℤ) - (n * k : ℤ) + ((n * k : ℤ) - (k.choose 2 : ℤ)) = 0 := by ring
    rw [hexp, zpow_zero]
  field_simp [hden, hn]
  calc
    qPochhammer q q n
      = qPochhammer q q n * (((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k)) *
          (q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) * q ^ ((n * k : ℤ) - (k.choose 2 : ℤ))) := by
        rw [hsign, hpow, mul_one, mul_one]
    _ = (qPochhammer q q n * (-1) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ))) *
          (-1) ^ k * q ^ ((n * k : ℤ) - (k.choose 2 : ℤ)) := by ring
    _ = (qPochhammer (q ^ (-(n : ℤ))) q k * qPochhammer q q (n - k)) *
          (-1) ^ k * q ^ ((n * k : ℤ) - (k.choose 2 : ℤ)) := by rw [← h]
    _ = qPochhammer q q (n - k) * qPochhammer (q ^ (-(n : ℤ))) q k * (-1) ^ k *
          q ^ ((n * k : ℤ) - (k.choose 2 : ℤ)) := by ring

/-! ### Row 8.2.3: Gaussian binomial coefficients (`p7:def:qbin`) -/

/-- The Gaussian binomial coefficient `[N; k]_q = (q)_N / ((q)_k (q)_{N-k})` for `k ≤ N`,
and `0` for `k > N`. Passing an arbitrary base `Q : ℂ` gives `[N; k]_Q`. -/
noncomputable def gaussBinom (N k : ℕ) (q : ℂ) : ℂ :=
  if k ≤ N then qPochhammer q q N / (qPochhammer q q k * qPochhammer q q (N - k)) else 0

/-- Formula for `gaussBinom N k q` when `k ≤ N`. -/
theorem gaussBinom_of_le {N k : ℕ} (hk : k ≤ N) (q : ℂ) :
    gaussBinom N k q = qPochhammer q q N / (qPochhammer q q k * qPochhammer q q (N - k)) := by
  simp [gaussBinom, hk]

/-- `gaussBinom N k q = 0` when `N < k`. -/
theorem gaussBinom_of_gt {N k : ℕ} (hk : N < k) (q : ℂ) :
    gaussBinom N k q = 0 := by
  simp [gaussBinom, not_le.mpr hk]

@[simp]
theorem gaussBinom_zero_zero (q : ℂ) : gaussBinom 0 0 q = 1 := by
  simp [gaussBinom]

/-- `[N; 0]_q = 1` whenever `(q)_N ≠ 0`. -/
theorem gaussBinom_zero (N : ℕ) {q : ℂ} (hN : qPochhammer q q N ≠ 0) :
    gaussBinom N 0 q = 1 := by
  simp [gaussBinom, div_self hN]

/-- `[N; N]_q = 1` whenever `(q)_N ≠ 0`. -/
theorem gaussBinom_self (N : ℕ) {q : ℂ} (hN : qPochhammer q q N ≠ 0) :
    gaussBinom N N q = 1 := by
  simp [gaussBinom, div_self hN]

/-- Symmetry of Gaussian binomial coefficients: `[N; N - k]_q = [N; k]_q` for `k ≤ N`. -/
theorem gaussBinom_symm {N k : ℕ} (hk : k ≤ N) (q : ℂ) :
    gaussBinom N (N - k) q = gaussBinom N k q := by
  rw [gaussBinom_of_le (Nat.sub_le N k), gaussBinom_of_le hk, Nat.sub_sub_self hk, mul_comm]

/-! ### Row 8.2.4: Pascal recurrences and integrality (`p7:lem:pascal`) -/

/-- If `(x; q)_n ≠ 0` and `m ≤ n`, then `(x; q)_m ≠ 0`. -/
theorem qPochhammer_ne_zero_of_le {x q : ℂ} {m n : ℕ} (hmn : m ≤ n)
    (hn : qPochhammer x q n ≠ 0) : qPochhammer x q m ≠ 0 := by
  intro hm
  apply hn
  rw [qPochhammer_split x q hmn, hm, zero_mul]

/-- Helper step for `(q)_n`: `(q)_{n+1} = (q)_n * (1 - q^{n+1})`. -/
private theorem qPochhammer_self_succ (q : ℂ) (n : ℕ) :
    qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ_right, pow_succ']

/-- Lemma `p7:lem:pascal`, first Pascal recurrence:
`[N + 1; k + 1]_q = [N; k]_q + q^{k+1} [N; k + 1]_q`. -/
theorem gaussBinom_succ_left (N k : ℕ) {q : ℂ} (hq : qPochhammer q q (N + 1) ≠ 0) :
    gaussBinom (N + 1) (k + 1) q =
      gaussBinom N k q + q ^ (k + 1) * gaussBinom N (k + 1) q := by
  have hqN : qPochhammer q q N ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ N) hq
  rcases lt_trichotomy k N with hlt | rfl | hgt
  · have hk1 : k + 1 ≤ N := hlt
    have hk : k ≤ N := le_of_lt hlt
    have hk1' : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
    set m : ℕ := N - (k + 1) with hm_def
    have hNk : N - k = m + 1 := by omega
    have hN1k1 : N + 1 - (k + 1) = m + 1 := by omega
    have hkm : (k + 1) + (m + 1) = N + 1 := by omega
    have hqk1 : qPochhammer q q (k + 1) ≠ 0 := qPochhammer_ne_zero_of_le hk1' hq
    have hqk : qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le (le_trans hk (Nat.le_succ N)) hq
    have hqm1 : qPochhammer q q (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_le (by omega : m + 1 ≤ N + 1) hq
    have hqm : qPochhammer q q m ≠ 0 :=
      qPochhammer_ne_zero_of_le (by omega : m ≤ N + 1) hq
    rw [gaussBinom_of_le hk1', gaussBinom_of_le hk, gaussBinom_of_le hk1, hNk, hN1k1, ← hm_def]
    have hNstep := qPochhammer_self_succ q N
    have hkstep := qPochhammer_self_succ q k
    have hmstep := qPochhammer_self_succ q m
    have hpow : q ^ (N + 1) = q ^ (k + 1) * q ^ (m + 1) := by rw [← hkm, pow_add]
    field_simp [hqk1, hqk, hqm1, hqm]
    rw [hNstep, hkstep, hmstep, hpow]
    ring
  · rw [gaussBinom_self (k + 1) hq, gaussBinom_self k hqN,
      gaussBinom_of_gt (Nat.lt_succ_self k), mul_zero, add_zero]
  · rw [gaussBinom_of_gt (Nat.succ_lt_succ hgt), gaussBinom_of_gt hgt,
      gaussBinom_of_gt (Nat.lt_succ_of_lt hgt), mul_zero, add_zero]

/-- Lemma `p7:lem:pascal`, second Pascal recurrence:
`[N + 1; k + 1]_q = q^{N - k} [N; k]_q + [N; k + 1]_q`. -/
theorem gaussBinom_succ_right (N k : ℕ) {q : ℂ} (hq : qPochhammer q q (N + 1) ≠ 0) :
    gaussBinom (N + 1) (k + 1) q =
      q ^ (N - k) * gaussBinom N k q + gaussBinom N (k + 1) q := by
  have hqN : qPochhammer q q N ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ N) hq
  rcases lt_trichotomy k N with hlt | rfl | hgt
  · have hk1 : k + 1 ≤ N := hlt
    have hk : k ≤ N := le_of_lt hlt
    have hk1' : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
    set m : ℕ := N - (k + 1) with hm_def
    have hNk : N - k = m + 1 := by omega
    have hN1k1 : N + 1 - (k + 1) = m + 1 := by omega
    have hkm : (k + 1) + (m + 1) = N + 1 := by omega
    have hqk1 : qPochhammer q q (k + 1) ≠ 0 := qPochhammer_ne_zero_of_le hk1' hq
    have hqk : qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le (le_trans hk (Nat.le_succ N)) hq
    have hqm1 : qPochhammer q q (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_le (by omega : m + 1 ≤ N + 1) hq
    have hqm : qPochhammer q q m ≠ 0 :=
      qPochhammer_ne_zero_of_le (by omega : m ≤ N + 1) hq
    rw [gaussBinom_of_le hk1', gaussBinom_of_le hk, gaussBinom_of_le hk1, hNk, hN1k1, ← hm_def]
    have hNstep := qPochhammer_self_succ q N
    have hkstep := qPochhammer_self_succ q k
    have hmstep := qPochhammer_self_succ q m
    have hpow : q ^ (N + 1) = q ^ (k + 1) * q ^ (m + 1) := by rw [← hkm, pow_add]
    field_simp [hqk1, hqk, hqm1, hqm]
    rw [hNstep, hkstep, hmstep, hpow]
    ring
  · rw [Nat.sub_self, pow_zero, one_mul, gaussBinom_self (k + 1) hq, gaussBinom_self k hqN,
      gaussBinom_of_gt (Nat.lt_succ_self k), add_zero]
  · rw [gaussBinom_of_gt (Nat.succ_lt_succ hgt), gaussBinom_of_gt hgt,
      gaussBinom_of_gt (Nat.lt_succ_of_lt hgt), mul_zero, add_zero]

/-- Explicit integer polynomial representing `[N; k]_q ∈ ℤ[q]`, defined by the Pascal recurrence. -/
noncomputable def gaussBinomPoly : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, k + 1 =>
      gaussBinomPoly N k + Polynomial.X ^ (k + 1) * gaussBinomPoly N (k + 1)

/-- Evaluation of `gaussBinomPoly N k` at any `q : ℂ` with `(q)_N ≠ 0` gives `gaussBinom N k q`. -/
theorem gaussBinom_eq_aeval_poly (N k : ℕ) {q : ℂ} (hq : qPochhammer q q N ≠ 0) :
    gaussBinom N k q = Polynomial.aeval q (gaussBinomPoly N k) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussBinomPoly]
    | succ k => simp [gaussBinomPoly, gaussBinom_of_gt (Nat.zero_lt_succ k)]
  | succ N ih =>
    cases k with
    | zero => simp [gaussBinomPoly, gaussBinom_zero (N + 1) hq]
    | succ k =>
      have hqN : qPochhammer q q N ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ N) hq
      rw [gaussBinom_succ_left N k hq, ih k hqN, ih (k + 1) hqN]
      simp [gaussBinomPoly]

/-- Lemma `p7:lem:pascal` (integrality): `[N; k]_q ∈ ℤ[q]`. -/
theorem gaussBinom_mem_intPoly (N k : ℕ) :
    ∃ P : Polynomial ℤ, ∀ q : ℂ, qPochhammer q q N ≠ 0 →
      gaussBinom N k q = Polynomial.aeval q P :=
  ⟨gaussBinomPoly N k, fun _ hq ↦ gaussBinom_eq_aeval_poly N k hq⟩

end MockTheta.BaileyChain
