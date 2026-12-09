import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.ThirdOrder.Appell
import MockTheta.BaileyChain.Hypergeom

/-!
# Choi's identity and Bailey's bilateral formulas

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (`p6:def:U`, `p6:prop:choiab1`, `p6:lem:qneg`,
`p6:prop:bailey21`, `p6:thm:bailey2psi2`, `p6:prop:bilateralchoi`, `p6:cor:choiab1proved`).

Defines the finite sum `U₁`, the `ℤ`-indexed `q`-Pochhammer symbol and the bilateral series
`₁ψ₁`, `₂ψ₂`, and proves the identities used for the radial limits of the fifth order functions:
reflection of negative-index `q`-Pochhammer symbols, Bailey's product formula and `₂ψ₂`
transformation, the bilateral form of Choi's identity, and Choi's identity at `αβ = 1`.

## Main declarations
* `MockTheta.SeventeenFunctions.U1` — the finite sum `U₁` (`p6:def:U`).
* `MockTheta.SeventeenFunctions.qPochhammer_neg_shift` — negative-index `q`-Pochhammer shifts and the
  bilateral reversal identities (`p6:lem:qneg`).
* `MockTheta.SeventeenFunctions.bailey_product_formula` — Bailey's product formula (`p6:prop:bailey21`).
* `MockTheta.SeventeenFunctions.bailey_two_psi_two` — Bailey's `₂ψ₂` transformation (`p6:thm:bailey2psi2`).
* `MockTheta.SeventeenFunctions.choi_bilateral` — the bilateral Choi identity (`p6:prop:bilateralchoi`).
* `MockTheta.SeventeenFunctions.choi_alphabeta_one` — reduction of Choi's identity at `αβ = 1`.
* `MockTheta.SeventeenFunctions.choi_alphabeta_one_proved` — Choi's identity at `αβ = 1`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.9.13`, `7.9.15`,
`7.9.17`, `7.9.18`, `7.9.19`, `7.9.20`, `7.9.21`.

Conjuncts 4–5 of `qPochhammer_neg_shift` are stated for all nonzero `ζ, y` without a
convergence-annulus hypothesis; outside the annulus both sides are `0` through `tsum` of a
non-summable series. Versions on the convergence annulus with summability certificates are in
`MockTheta.SeventeenFunctions.ChoiBaileyAnnulus`.
-/

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

namespace MockTheta.SeventeenFunctions

/-! ### Row 7.9.13: The function `U` (`p6:def:U`) -/

/-- **Definition 7.9.13** (`p6:def:U`). The series `U₁(x) = ∑_{n ≥ 0} (-x; x)_n² x^{n+1}`. -/
noncomputable def U1 (x : ℂ) : ℂ :=
  ∑' n : ℕ, qPochhammer (-x) x n ^ 2 * x ^ (n + 1)

/-- The finite truncation `∑_{n=0}^{k-1} (-ζ; ζ)_n² ζ^{n+1}` of `U₁` at a primitive `2k`-th root
of unity (Definition `7.9.13`). -/
noncomputable def U1Finite (k : ℕ) (ζ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range k, qPochhammer (-ζ) ζ n ^ 2 * ζ ^ (n + 1)

/-! ### Integer-indexed `q`-Pochhammer symbols and bilateral hypergeometric series -/

/-- Integer-indexed `q`-Pochhammer symbol `(x; q)_n`: for `n ≥ 0`, `qPochhammer x q n`; for
`n = -k < 0`, `1 / (x q^{-k}; q)_k` (Lemma `7.9.17`, Theorem `7.9.19`). -/
noncomputable def qPochhammerZ (x q : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then qPochhammer x q n.toNat
  else (qPochhammer (x * q ^ n) q (-n).toNat)⁻¹

/-- Unilateral `₁Φ₀(A; q, w) = ∑_{r ≥ 0} (A; q)_r / (q; q)_r · w^r` (Proposition `7.9.18`). -/
noncomputable def onePhiZero (A q w : ℂ) : ℂ :=
  ∑' r : ℕ, qPochhammer A q r / qPochhammer q q r * w ^ r

/-- Bilateral `₁Ψ₁(B; C; q, y) = ∑_{n ∈ ℤ} (B; q)_n / (C; q)_n · y^n` (Proposition `7.9.18`). -/
noncomputable def onePsiOne (B C q y : ℂ) : ℂ :=
  ∑' n : ℤ, qPochhammerZ B q n / qPochhammerZ C q n * y ^ n

/-- Bilateral `₂ψ₂(a, b; c, d; q, z) = ∑_{n ∈ ℤ} (a; q)_n (b; q)_n / ((c; q)_n (d; q)_n) · z^n`
(Theorem `7.9.19`). -/
noncomputable def twoPsiTwo (a b c d q z : ℂ) : ℂ :=
  ∑' n : ℤ,
    qPochhammerZ a q n * qPochhammerZ b q n /
      (qPochhammerZ c q n * qPochhammerZ d q n) * z ^ n

/-! ### Rows 7.9.15, 7.9.17–7.9.21: Choi's identity and Bailey's `₂ψ₂` transformation -/

/-- **Proposition 7.9.15** (`p6:prop:choiab1`). Reduction of Choi's identity `(7.40)` at `αβ = 1`
to `(7.41)` via Watson's master relation. -/
theorem choi_alphabeta_one {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hα0 : α ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) :
    (qPochhammerInf q q *
        ((∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n)) +
          ∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)) ↔
    (qPochhammerInf q q *
        (∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)) -
        (1 / 2 : ℂ) * (1 - α) * (1 - α⁻¹) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
            ((1 - α * q ^ n) * (1 - q ^ n / α))) := by
  have hwm := (MockTheta.ThirdOrder.watson_master hq0 hq1 hα0 hα).2.2
  have hcomm : (∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n)) =
      ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (q * α) q n * qPochhammer (q / α) q n) := by
    refine tsum_congr fun n ↦ ?_; rw [mul_comm α q]
  have hdiv : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
        ((1 - α * q ^ n) * (1 - q ^ n / α))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
        ((1 - α * q ^ n) * (1 - α⁻¹ * q ^ n)) := by
    refine tsum_congr fun n ↦ ?_; rw [div_eq_inv_mul (q ^ n) α]
  rw [mul_add, hcomm, hwm, hdiv]
  constructor <;> intro h <;> linear_combination h

/-! ### Helper lemmas for `qPochhammer_neg_shift` (row 7.9.17) -/

private lemma qPochhammer_neg_shift_nat {q : ℂ} (hq0 : q ≠ 0) {x : ℂ} (hx0 : x ≠ 0) (n : ℕ) :
    qPochhammer (x * q ^ (-(n : ℤ))) q n =
      (-x) ^ n * q ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * qPochhammer (q / x) q n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [MockTheta.BaileyChain.qPochhammer_succ_left]
    have hshift : x * q ^ (-((n + 1 : ℕ) : ℤ)) * q = x * q ^ (-(n : ℤ)) := by
      rw [mul_assoc, ← zpow_add_one₀ hq0]
      congr 2; push_cast; ring
    rw [hshift, ih, MockTheta.BaileyChain.qPochhammer_succ_right]
    have hfac : (1 : ℂ) - x * q ^ (-((n + 1 : ℕ) : ℤ)) =
        (-x) * q ^ (-((n + 1 : ℕ) : ℤ)) * (1 - q / x * q ^ n) := by
      have h1 : (-x) * q ^ (-((n + 1 : ℕ) : ℤ)) * (q / x * q ^ n) = -1 := by
        have hqpow : q / x * q ^ n = q ^ ((n + 1 : ℕ) : ℤ) / x := by
          rw [zpow_natCast, pow_succ']; ring
        rw [hqpow]
        have hrearr : (-x) * q ^ (-((n + 1 : ℕ) : ℤ)) * (q ^ ((n + 1 : ℕ) : ℤ) / x) =
            -(q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ ((n + 1 : ℕ) : ℤ)) := by
          field_simp [hx0]
        rw [hrearr, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      linear_combination h1
    have htri : (-((n + 1 : ℕ) : ℤ)) + (-((n * (n + 1) / 2 : ℕ) : ℤ)) =
        -(((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
      have h1 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have h2 : 2 ∣ (n + 1) * (n + 2) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
      have hnat : n + 1 + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2 := by
        have ha := Nat.div_mul_cancel h1
        have hb := Nat.div_mul_cancel h2
        have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      omega
    rw [hfac]
    calc (-x) * q ^ (-((n + 1 : ℕ) : ℤ)) * (1 - q / x * q ^ n) *
          ((-x) ^ n * q ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * qPochhammer (q / x) q n)
        = ((-x) * (-x) ^ n) *
            (q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) *
            (qPochhammer (q / x) q n * (1 - q / x * q ^ n)) := by ring
      _ = (-x) ^ (n + 1) * q ^ (-(((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) *
            (qPochhammer (q / x) q n * (1 - q / x * q ^ n)) := by
          rw [← pow_succ', ← zpow_add₀ hq0, htri]

private lemma one_sub_mul_zpow_ne_zero {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m)
    (k : ℤ) : 1 - x * q ^ k ≠ 0 := by
  intro h
  have h1 : x * q ^ k = 1 := by linear_combination -h
  have h2 : x = q ^ (-k) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h1)
  exact hx (-k) h2

private lemma qPochhammer_shift_ne_zero {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m)
    (m : ℤ) (r : ℕ) : qPochhammer (x * q ^ m) q r ≠ 0 := by
  apply MockTheta.BaileyChain.qPochhammer_ne_zero
  intro j _ hj
  have h1 : 1 - x * q ^ (m + (j : ℤ)) = 0 := by
    rw [zpow_add₀ hq0, zpow_natCast, ← mul_assoc, hj, sub_self]
  exact one_sub_mul_zpow_ne_zero hq0 hx (m + j) h1

private lemma qPochhammerZ_ne_zero {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m)
    (n : ℤ) : qPochhammerZ x q n ≠ 0 := by
  unfold qPochhammerZ
  split_ifs with h
  · simpa using qPochhammer_shift_ne_zero hq0 hx 0 n.toNat
  · exact inv_ne_zero (qPochhammer_shift_ne_zero hq0 hx n (-n).toNat)

private lemma qPochhammerZ_add_one {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m)
    (n : ℤ) : qPochhammerZ x q (n + 1) = qPochhammerZ x q n * (1 - x * q ^ n) := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    have hnat : (n + 1).toNat = n.toNat + 1 := by omega
    unfold qPochhammerZ
    rw [if_pos hn1, if_pos hn, hnat, MockTheta.BaileyChain.qPochhammer_succ_right]
    rw [← zpow_natCast q n.toNat, Int.toNat_of_nonneg hn]
  · push_neg at hn
    by_cases hn1 : n = -1
    · subst hn1
      unfold qPochhammerZ
      simp only [neg_add_cancel, le_refl, ↓reduceIte, Int.toNat_zero, MockTheta.BaileyChain.qPochhammer_zero,
        show ¬ (0 : ℤ) ≤ -1 by omega, neg_neg, Int.toNat_one, MockTheta.BaileyChain.qPochhammer_one]
      exact (inv_mul_cancel₀ (one_sub_mul_zpow_ne_zero hq0 hx (-1))).symm
    · have hlt : n + 1 < 0 := by omega
      have hnat : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      unfold qPochhammerZ
      rw [if_neg (not_le.mpr hlt), if_neg (not_le.mpr hn), hnat,
        MockTheta.BaileyChain.qPochhammer_succ_left]
      have hmul : x * q ^ n * q = x * q ^ (n + 1) := by rw [mul_assoc, ← zpow_add_one₀ hq0]
      rw [hmul, mul_inv]
      have hne := one_sub_mul_zpow_ne_zero hq0 hx n
      have hpne := qPochhammer_shift_ne_zero hq0 hx (n + 1) (-(n + 1)).toNat
      field_simp [hne, hpne]

private lemma qPochhammerZ_add_nat {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m)
    (n : ℤ) (r : ℕ) :
    qPochhammerZ x q (n + (r : ℤ)) = qPochhammerZ x q n * qPochhammer (x * q ^ n) q r := by
  induction r with
  | zero => simp [qPochhammer]
  | succ r ih =>
    rw [Nat.cast_succ, ← add_assoc, qPochhammerZ_add_one hq0 hx, ih,
      MockTheta.BaileyChain.qPochhammer_succ_right, mul_assoc]
    congr 2
    rw [zpow_add₀ hq0, zpow_natCast, mul_assoc]

private lemma qPochhammerZ_neg_eq {q x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ m : ℤ, x ≠ q ^ m) (n : ℤ) :
    qPochhammerZ x q (-n) =
      (-x) ^ (-n) * q ^ (n * (n + 1) / 2) / qPochhammerZ (q / x) q n := by
  have hqx0 : q / x ≠ 0 := div_ne_zero hq0 hx0
  have hqx : ∀ m : ℤ, q / x ≠ q ^ m := fun m hm ↦ by
    apply hx (1 - m)
    rw [div_eq_iff hx0] at hm
    rw [zpow_sub₀ hq0, zpow_one, eq_div_iff (zpow_ne_zero m hq0)]
    linear_combination -hm
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    by_cases hk : k = 0
    · subst hk; simp [qPochhammerZ]
    · have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      unfold qPochhammerZ
      rw [if_neg hneg, if_pos (Int.natCast_nonneg k)]
      simp only [neg_neg, Int.toNat_natCast]
      rw [qPochhammer_neg_shift_nat hq0 hx0 k]
      have hne1 : (-x) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hx0)
      have hne2 : q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      have hne3 : qPochhammer (q / x) q k ≠ 0 := by
        simpa using qPochhammer_shift_ne_zero hq0 hqx 0 k
      have hdiv : ((k : ℤ) * ((k : ℤ) + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
        norm_cast
      rw [hdiv, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
      field_simp [hne1, hne2, hne3]
  · push_neg at hn
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hn_eq : n = -(k : ℤ) := by omega
    subst hn_eq
    have hpos : 0 ≤ (k : ℤ) := Int.natCast_nonneg k
    have hk0 : k ≠ 0 := by omega
    have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    unfold qPochhammerZ
    rw [neg_neg, if_pos hpos, if_neg hneg]
    simp only [Int.toNat_natCast]
    rw [qPochhammer_neg_shift_nat hq0 hqx0 k]
    have hqq : q / (q / x) = x := by field_simp [hq0, hx0]
    rw [hqq]
    rw [div_inv_eq_mul, zpow_natCast]
    have hprod : (-x) ^ k * (-(q / x)) ^ k = q ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hx0]
    have hqpow : q ^ ((-(k : ℤ)) * (-(k : ℤ) + 1) / 2) *
        q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) = q ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hq0]
      congr 1
      have h1 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have h2 : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) - 1) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨(j : ℤ) * (2 * j - 1), by push_cast; ring⟩
        · exact ⟨(2 * j + 1) * (j : ℤ), by push_cast; ring⟩
      have hneg_eq : (-(k : ℤ)) * (-(k : ℤ) + 1) = (k : ℤ) * ((k : ℤ) - 1) := by ring
      rw [hneg_eq]
      have ha : (2 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2) = (k : ℤ) * ((k : ℤ) - 1) :=
        Int.mul_ediv_cancel' h2
      have hb : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_cancel h1 :
          2 * (k * (k + 1) / 2) = k * (k + 1))
      linarith
    calc qPochhammer x q k
        = (q ^ k * q ^ (-(k : ℤ))) * qPochhammer x q k := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hq0), one_mul]
      _ = ((-x) ^ k * (-(q / x)) ^ k) *
            (q ^ ((-(k : ℤ)) * (-(k : ℤ) + 1) / 2) * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ))) *
            qPochhammer x q k := by rw [hprod, hqpow]
      _ = (-x) ^ k * q ^ (-(k : ℤ) * (-(k : ℤ) + 1) / 2) *
            ((-(q / x)) ^ k * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * qPochhammer x q k) := by ring

/-- **Lemma 7.9.17** (`p6:lem:qneg`). Negative-index shift and reversal identities for
`q`-Pochhammer symbols, `₁Ψ₁`, and `₂ψ₂`. -/
theorem qPochhammer_neg_shift {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ (x : ℂ) (n : ℕ), x ≠ 0 →
      qPochhammer (x * q ^ (-(n : ℤ))) q n =
        (-x) ^ n * q ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * qPochhammer (q / x) q n) ∧
    (∀ (x : ℂ), x ≠ 0 → (∀ m : ℤ, x ≠ q ^ m) →
      (∀ (n : ℤ) (r : ℕ),
        qPochhammerZ x q (n - (r : ℤ)) =
          qPochhammerZ x q n * (-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) /
            qPochhammer (q ^ (1 - n) / x) q r) ∧
      (∀ n : ℤ,
        qPochhammerInf (q ^ (1 - n) / x) q =
          (-q / x) ^ n * q ^ (-(n * (n + 1) / 2)) * qPochhammerZ x q n *
            qPochhammerInf (q / x) q)) ∧
    (∀ (a d : ℂ), a ≠ 0 → d ≠ 0 → (∀ m : ℤ, a ≠ q ^ m) → (∀ m : ℤ, d ≠ q ^ m) →
      ∀ n : ℤ,
        qPochhammerZ a q (-n) / qPochhammerZ d q (-n) =
          qPochhammerZ (q / d) q n / qPochhammerZ (q / a) q n * (d / a) ^ n) ∧
    (∀ (α β γ δ ζ : ℂ),
      α ≠ 0 → β ≠ 0 → γ ≠ 0 → δ ≠ 0 → ζ ≠ 0 →
      (∀ m : ℤ, α ≠ q ^ m) → (∀ m : ℤ, β ≠ q ^ m) →
      (∀ m : ℤ, γ ≠ q ^ m) → (∀ m : ℤ, δ ≠ q ^ m) →
      twoPsiTwo α β γ δ q ζ =
        twoPsiTwo (q / γ) (q / δ) (q / α) (q / β) q (γ * δ / (α * β * ζ))) ∧
    (∀ (B C y : ℂ),
      B ≠ 0 → C ≠ 0 → y ≠ 0 →
      (∀ m : ℤ, B ≠ q ^ m) → (∀ m : ℤ, C ≠ q ^ m) →
      onePsiOne B C q y = onePsiOne (q / C) (q / B) q (C / (B * y))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hrev : ∀ (a d : ℂ), a ≠ 0 → d ≠ 0 → (∀ m : ℤ, a ≠ q ^ m) → (∀ m : ℤ, d ≠ q ^ m) →
      ∀ n : ℤ,
        qPochhammerZ a q (-n) / qPochhammerZ d q (-n) =
          qPochhammerZ (q / d) q n / qPochhammerZ (q / a) q n * (d / a) ^ n := by
    intro a d ha0 hd0 ha hd n
    rw [qPochhammerZ_neg_eq hqne ha0 ha n, qPochhammerZ_neg_eq hqne hd0 hd n]
    have hqa : ∀ m : ℤ, q / a ≠ q ^ m := fun m hm ↦ by
      apply ha (1 - m)
      rw [div_eq_iff ha0] at hm
      rw [zpow_sub₀ hqne, zpow_one, eq_div_iff (zpow_ne_zero m hqne)]
      linear_combination -hm
    have hqd : ∀ m : ℤ, q / d ≠ q ^ m := fun m hm ↦ by
      apply hd (1 - m)
      rw [div_eq_iff hd0] at hm
      rw [zpow_sub₀ hqne, zpow_one, eq_div_iff (zpow_ne_zero m hqne)]
      linear_combination -hm
    have h1 : qPochhammerZ (q / a) q n ≠ 0 := qPochhammerZ_ne_zero hqne hqa n
    have h2 : qPochhammerZ (q / d) q n ≠ 0 := qPochhammerZ_ne_zero hqne hqd n
    have h3 : q ^ (n * (n + 1) / 2) ≠ 0 := zpow_ne_zero _ hqne
    have h4 : (-a) ^ (-n) / (-d) ^ (-n) = (d / a) ^ n := by
      rw [← div_zpow, zpow_neg, ← inv_zpow, inv_div]
      congr 1; field_simp [ha0, hd0]
    calc (-a) ^ (-n) * q ^ (n * (n + 1) / 2) / qPochhammerZ (q / a) q n /
          ((-d) ^ (-n) * q ^ (n * (n + 1) / 2) / qPochhammerZ (q / d) q n)
        = (qPochhammerZ (q / d) q n / qPochhammerZ (q / a) q n) *
            ((-a) ^ (-n) / (-d) ^ (-n)) *
            (q ^ (n * (n + 1) / 2) / q ^ (n * (n + 1) / 2)) := by
          field_simp [h1, h2, h3, zpow_ne_zero (-n) (neg_ne_zero.mpr hd0)]
      _ = qPochhammerZ (q / d) q n / qPochhammerZ (q / a) q n * (d / a) ^ n := by
          rw [h4, div_self h3, mul_one]
  refine ⟨fun x n hx0 ↦ qPochhammer_neg_shift_nat hqne hx0 n, ?_, hrev, ?_, ?_⟩
  · intro x hx0 hx
    constructor
    · intro n r
      have hadd := qPochhammerZ_add_nat hqne hx (n - r) r
      rw [sub_add_cancel] at hadd
      have hshift : x * q ^ (n - (r : ℤ)) = (x * q ^ n) * q ^ (-(r : ℤ)) := by
        rw [mul_assoc, ← zpow_add₀ hqne, sub_eq_add_neg]
      have hneg := qPochhammer_neg_shift_nat hqne (mul_ne_zero hx0 (zpow_ne_zero n hqne)) r
      have hdiv_eq : q / (x * q ^ n) = q ^ (1 - n) / x := by
        rw [zpow_sub₀ hqne, zpow_one]; field_simp [hx0, zpow_ne_zero n hqne]
      rw [hshift, hneg, hdiv_eq] at hadd
      have hne_p : qPochhammer (q ^ (1 - n) / x) q r ≠ 0 := by
        have hqx : ∀ m : ℤ, q ^ (1 - n) / x ≠ q ^ m := fun m hm ↦ by
          apply hx (1 - n - m)
          rw [div_eq_iff hx0] at hm
          rw [zpow_sub₀ hqne, eq_div_iff (zpow_ne_zero m hqne)]
          linear_combination -hm
        simpa using qPochhammer_shift_ne_zero hqne hqx 0 r
      have hne_f : (-(x * q ^ n)) ^ r * q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr (mul_ne_zero hx0 (zpow_ne_zero n hqne))))
          (zpow_ne_zero _ hqne)
      rw [eq_div_iff hne_p]
      have hprod : (-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) *
          ((-(x * q ^ n)) ^ r * q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ))) = 1 := by
        have h1 : (-1 / x) ^ r * (-(x * q ^ n)) ^ r = q ^ (n * (r : ℤ)) := by
          rw [← mul_pow, show (-1 / x) * (-(x * q ^ n)) = q ^ n by field_simp [hx0],
            ← zpow_natCast (q ^ n) r, ← zpow_mul]
        calc (-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) *
              ((-(x * q ^ n)) ^ r * q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ)))
            = ((-1 / x) ^ r * (-(x * q ^ n)) ^ r) *
                (q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) *
                  q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ))) := by ring
          _ = q ^ (n * (r : ℤ)) * q ^ (-(n * (r : ℤ))) := by
              rw [h1, ← zpow_add₀ hqne]; congr 2; ring
          _ = 1 := by rw [← zpow_add₀ hqne, add_neg_cancel, zpow_zero]
      calc qPochhammerZ x q (n - (r : ℤ)) * qPochhammer (q ^ (1 - n) / x) q r
          = qPochhammerZ x q (n - (r : ℤ)) * qPochhammer (q ^ (1 - n) / x) q r * 1 := (mul_one _).symm
        _ = qPochhammerZ x q (n - (r : ℤ)) * qPochhammer (q ^ (1 - n) / x) q r *
              ((-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) *
                ((-(x * q ^ n)) ^ r * q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ)))) := by rw [hprod]
        _ = (qPochhammerZ x q (n - (r : ℤ)) *
              ((-(x * q ^ n)) ^ r * q ^ (-((r * (r + 1) / 2 : ℕ) : ℤ)) *
                qPochhammer (q ^ (1 - n) / x) q r)) *
              (-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) := by ring
        _ = qPochhammerZ x q n * (-1 / x) ^ r *
              q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) := by rw [← hadd]
    · intro n
      by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ (1 - (k : ℤ)) / x) hq1 k
        have hmul : q ^ (1 - (k : ℤ)) / x * q ^ k = q / x := by
          rw [div_mul_eq_mul_div, ← zpow_natCast q k, ← zpow_add₀ hqne,
            show 1 - (k : ℤ) + (k : ℤ) = 1 by ring, zpow_one]
        rw [hmul] at hsp
        have hbase : q ^ (1 - (k : ℤ)) / x = (q / x) * q ^ (-(k : ℤ)) := by
          rw [zpow_sub₀ hqne, zpow_one, zpow_neg]; ring
        rw [hsp, hbase, qPochhammer_neg_shift_nat hqne (div_ne_zero hqne hx0) k]
        have hqq : q / (q / x) = x := by field_simp [hqne, hx0]
        rw [hqq]
        have hpochZ : qPochhammerZ x q k = qPochhammer x q k := by
          unfold qPochhammerZ; simp
        have hdiv : ((k : ℤ) * ((k : ℤ) + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by norm_cast
        rw [hpochZ, hdiv, zpow_natCast, neg_div]
      · push_neg at hn
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
        have hn_eq : n = -(k : ℤ) := by omega
        subst hn_eq
        have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q / x) hq1 k
        have hmul : q / x * q ^ k = q ^ (1 - -(k : ℤ)) / x := by
          rw [sub_neg_eq_add, zpow_add₀ hqne, zpow_one, zpow_natCast]; ring
        rw [hmul] at hsp
        have hneg := qPochhammerZ_neg_eq hqne hx0 hx k
        have hqx : ∀ m : ℤ, q / x ≠ q ^ m := fun m hm ↦ by
          apply hx (1 - m)
          rw [div_eq_iff hx0] at hm
          rw [zpow_sub₀ hqne, zpow_one, eq_div_iff (zpow_ne_zero m hqne)]
          linear_combination -hm
        have hpoch_qx : qPochhammerZ (q / x) q k = qPochhammer (q / x) q k := by
          unfold qPochhammerZ; simp
        rw [hpoch_qx] at hneg
        have hne_p : qPochhammer (q / x) q k ≠ 0 := by
          simpa using qPochhammer_shift_ne_zero hqne hqx 0 k
        have hprod : (-q / x) ^ (-(k : ℤ)) * q ^ (-(-(k : ℤ) * (-(k : ℤ) + 1) / 2)) *
            ((-x) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2)) = 1 := by
          have h1 : (-q / x) ^ (-(k : ℤ)) * (-x) ^ (-(k : ℤ)) = q ^ (-(k : ℤ)) := by
            rw [← mul_zpow]; congr 1; field_simp [hx0]
          have h2 : -(-(k : ℤ) * (-(k : ℤ) + 1) / 2) + (k : ℤ) * ((k : ℤ) + 1) / 2 = (k : ℤ) := by
            have hd1 : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
              exact_mod_cast Nat.even_mul_succ_self k |>.two_dvd
            have hd2 : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) - 1) := by
              rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
              · exact ⟨(j : ℤ) * (2 * j - 1), by push_cast; ring⟩
              · exact ⟨(2 * j + 1) * (j : ℤ), by push_cast; ring⟩
            rw [show -(k : ℤ) * (-(k : ℤ) + 1) = (k : ℤ) * ((k : ℤ) - 1) by ring]
            have ha := Int.mul_ediv_cancel' hd1
            have hb := Int.mul_ediv_cancel' hd2
            linarith
          calc (-q / x) ^ (-(k : ℤ)) * q ^ (-(-(k : ℤ) * (-(k : ℤ) + 1) / 2)) *
                ((-x) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2))
              = ((-q / x) ^ (-(k : ℤ)) * (-x) ^ (-(k : ℤ))) *
                  (q ^ (-(-(k : ℤ) * (-(k : ℤ) + 1) / 2)) *
                    q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2)) := by ring
            _ = q ^ (-(k : ℤ)) * q ^ (k : ℤ) := by rw [h1, ← zpow_add₀ hqne, h2]
            _ = 1 := by rw [← zpow_add₀ hqne, neg_add_cancel, zpow_zero]
        rw [hneg, hsp]
        calc qPochhammerInf (q ^ (1 - -(k : ℤ)) / x) q
            = 1 * qPochhammerInf (q ^ (1 - -(k : ℤ)) / x) q := (one_mul _).symm
          _ = ((-q / x) ^ (-(k : ℤ)) * q ^ (-(-(k : ℤ) * (-(k : ℤ) + 1) / 2)) *
                ((-x) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2))) *
                qPochhammerInf (q ^ (1 - -(k : ℤ)) / x) q := by rw [hprod]
          _ = (-q / x) ^ (-(k : ℤ)) * q ^ (-(-(k : ℤ) * (-(k : ℤ) + 1) / 2)) *
                ((-x) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) /
                  qPochhammer (q / x) q k) *
                (qPochhammer (q / x) q k * qPochhammerInf (q ^ (1 - -(k : ℤ)) / x) q) := by
              field_simp [hne_p]
  · intro α β γ δ ζ hα0 hβ0 hγ0 hδ0 hζ0 hα hβ hγ hδ
    unfold twoPsiTwo
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply]
    have h1 := hrev α γ hα0 hγ0 hα hγ n
    have h2 := hrev β δ hβ0 hδ0 hβ hδ n
    have hsplit : qPochhammerZ α q (-n) * qPochhammerZ β q (-n) /
        (qPochhammerZ γ q (-n) * qPochhammerZ δ q (-n)) =
        (qPochhammerZ α q (-n) / qPochhammerZ γ q (-n)) *
          (qPochhammerZ β q (-n) / qPochhammerZ δ q (-n)) := by ring
    rw [hsplit, h1, h2]
    have hz : (γ / α) ^ n * (δ / β) ^ n * ζ ^ (-n) = (γ * δ / (α * β * ζ)) ^ n := by
      rw [zpow_neg, ← inv_zpow, ← mul_zpow, ← mul_zpow]
      congr 1; field_simp [hα0, hβ0, hζ0]
    calc qPochhammerZ (q / γ) q n / qPochhammerZ (q / α) q n * (γ / α) ^ n *
          (qPochhammerZ (q / δ) q n / qPochhammerZ (q / β) q n * (δ / β) ^ n) * ζ ^ (-n)
        = qPochhammerZ (q / γ) q n * qPochhammerZ (q / δ) q n /
            (qPochhammerZ (q / α) q n * qPochhammerZ (q / β) q n) *
            ((γ / α) ^ n * (δ / β) ^ n * ζ ^ (-n)) := by ring
      _ = qPochhammerZ (q / γ) q n * qPochhammerZ (q / δ) q n /
            (qPochhammerZ (q / α) q n * qPochhammerZ (q / β) q n) *
            (γ * δ / (α * β * ζ)) ^ n := by rw [hz]
  · intro B C y hB0 hC0 hy0 hB hC
    unfold onePsiOne
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply]
    rw [hrev B C hB0 hC0 hB hC n, mul_assoc]
    congr 1
    rw [zpow_neg, ← inv_zpow, ← mul_zpow]
    congr 1; field_simp [hB0, hy0]

/-! ### Helper lemmas for rows 7.9.18–7.9.20 -/

private lemma not_mem_zpow_div_left {q x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ m : ℤ, x ≠ q ^ m) : ∀ m : ℤ, q / x ≠ q ^ m := fun m hm ↦ by
  apply hx (1 - m)
  rw [div_eq_iff hx0] at hm
  rw [zpow_sub₀ hq0, zpow_one, eq_div_iff (zpow_ne_zero m hq0)]
  linear_combination -hm

private lemma not_mem_zpow_inv {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m) :
    ∀ m : ℤ, x⁻¹ ≠ q ^ m := fun m hm ↦ by
  apply hx (-m)
  rw [zpow_neg, ← inv_inv x, hm]

private lemma not_mem_zpow_mul_zpow {q x : ℂ} (hq0 : q ≠ 0) (hx : ∀ m : ℤ, x ≠ q ^ m) (k : ℤ) :
    ∀ m : ℤ, x * q ^ k ≠ q ^ m := fun m hm ↦ by
  apply hx (m - k)
  rw [zpow_sub₀ hq0, eq_div_iff (zpow_ne_zero k hq0)]
  exact hm

private lemma mul_pow_ne_one_of_not_zpow {q x : ℂ} (hq0 : q ≠ 0)
    (hx : ∀ m : ℤ, x ≠ q ^ m) (k : ℕ) : x * q ^ k ≠ 1 := fun h ↦ by
  apply hx (-(k : ℤ))
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left h

private lemma mul_pow_ne_one_of_not_neg_zpow {q x : ℂ} (hq0 : q ≠ 0)
    (hx : ∀ j : ℕ, x ≠ q ^ (-(j : ℤ))) (k : ℕ) : x * q ^ k ≠ 1 := fun h ↦ by
  apply hx k
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left h

private lemma qPochhammerZ_natCast (x q : ℂ) (k : ℕ) :
    qPochhammerZ x q (k : ℤ) = qPochhammer x q k := by
  simp [qPochhammerZ]

private lemma summable_norm_onePsiOne {q B C y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hB0 : B ≠ 0) (hC0 : C ≠ 0) (hy0 : y ≠ 0)
    (hB : ∀ m : ℤ, B ≠ q ^ m) (hC : ∀ m : ℤ, C ≠ q ^ m)
    (hlo : ‖C / B‖ < ‖y‖) (hhi : ‖y‖ < 1) :
    Summable (fun n : ℤ ↦ ‖qPochhammerZ B q n / qPochhammerZ C q n * y ^ n‖) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨M₁, hM₁, hb₁⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd B hq1
    obtain ⟨M₂, hM₂, hb₂⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hC)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg y) hhi).mul_left (M₁ * M₂))
    rw [qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast, norm_mul, div_eq_mul_inv,
      norm_mul, norm_pow]
    calc ‖qPochhammer B q k‖ * ‖(qPochhammer C q k)⁻¹‖ * ‖y‖ ^ k
        ≤ (M₁ * M₂) * ‖y‖ ^ k := by
          gcongr
          · exact hb₁ k
          · exact hb₂ k
      _ = M₁ * M₂ * ‖y‖ ^ k := rfl
  · have hqB : ∀ m : ℤ, q / B ≠ q ^ m := not_mem_zpow_div_left hqne hB0 hB
    have hrev := (qPochhammer_neg_shift hq0 hq1).2.2.1 B C hB0 hC0 hB hC
    obtain ⟨M₁, hM₁, hb₁⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / C) hq1
    obtain ⟨M₂, hM₂, hb₂⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hqB)
    have hrat : ‖C / (B * y)‖ < 1 := by
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [show C / (B * y) = (C / B) / y by ring, norm_div, div_lt_one hy_pos]
      exact hlo
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (C / (B * y))) hrat).mul_left (M₁ * M₂))
    have hterm : qPochhammerZ B q (-(k : ℤ)) / qPochhammerZ C q (-(k : ℤ)) * y ^ (-(k : ℤ)) =
        qPochhammer (q / C) q k / qPochhammer (q / B) q k * (C / (B * y)) ^ k := by
      rw [hrev (k : ℤ), qPochhammerZ_natCast, qPochhammerZ_natCast, mul_assoc]
      congr 1
      rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow]
      congr 1; field_simp [hB0, hy0]
    rw [hterm, norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
    calc ‖qPochhammer (q / C) q k‖ * ‖(qPochhammer (q / B) q k)⁻¹‖ * ‖C / (B * y)‖ ^ k
        ≤ (M₁ * M₂) * ‖C / (B * y)‖ ^ k := by
          gcongr
          · exact hb₁ k
          · exact hb₂ k
      _ = M₁ * M₂ * ‖C / (B * y)‖ ^ k := rfl

private lemma summable_norm_twoPsiTwo {q a b c d z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hz0 : z ≠ 0)
    (ha : ∀ m : ℤ, a ≠ q ^ m) (hb : ∀ m : ℤ, b ≠ q ^ m)
    (hc : ∀ m : ℤ, c ≠ q ^ m) (hd : ∀ m : ℤ, d ≠ q ^ m)
    (hz_lo : ‖c * d / (a * b)‖ < ‖z‖) (hz_hi : ‖z‖ < 1) :
    Summable (fun n : ℤ ↦
      ‖qPochhammerZ a q n * qPochhammerZ b q n /
        (qPochhammerZ c q n * qPochhammerZ d q n) * z ^ n‖) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨Ma, hMa, hba⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd a hq1
    obtain ⟨Mb, hMb, hbb⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd b hq1
    obtain ⟨Mc, hMc, hbc⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hc)
    obtain ⟨Md, hMd, hbd⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hd)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz_hi).mul_left (Ma * Mb * Mc * Md))
    simp only [qPochhammerZ_natCast, zpow_natCast]
    have hsplit : qPochhammer a q k * qPochhammer b q k /
        (qPochhammer c q k * qPochhammer d q k) * z ^ k =
        qPochhammer a q k * qPochhammer b q k * (qPochhammer c q k)⁻¹ * (qPochhammer d q k)⁻¹ *
          z ^ k := by ring
    rw [hsplit, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    gcongr
    · exact hba k
    · exact hbb k
    · exact hbc k
    · exact hbd k
  · have hqa : ∀ m : ℤ, q / a ≠ q ^ m := not_mem_zpow_div_left hqne ha0 ha
    have hqb : ∀ m : ℤ, q / b ≠ q ^ m := not_mem_zpow_div_left hqne hb0 hb
    have hrev1 := (qPochhammer_neg_shift hq0 hq1).2.2.1 a c ha0 hc0 ha hc
    have hrev2 := (qPochhammer_neg_shift hq0 hq1).2.2.1 b d hb0 hd0 hb hd
    obtain ⟨Mc, hMc, hbc⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / c) hq1
    obtain ⟨Md, hMd, hbd⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / d) hq1
    obtain ⟨Ma, hMa, hba⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hqa)
    obtain ⟨Mb, hMb, hbb⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hqb)
    have hrat : ‖c * d / (a * b * z)‖ < 1 := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [show c * d / (a * b * z) = (c * d / (a * b)) / z by ring, norm_div, div_lt_one hz_pos]
      exact hz_lo
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (c * d / (a * b * z))) hrat).mul_left
        (Mc * Md * Ma * Mb))
    have hterm : qPochhammerZ a q (-(k : ℤ)) * qPochhammerZ b q (-(k : ℤ)) /
        (qPochhammerZ c q (-(k : ℤ)) * qPochhammerZ d q (-(k : ℤ))) * z ^ (-(k : ℤ)) =
        qPochhammer (q / c) q k * qPochhammer (q / d) q k *
          (qPochhammer (q / a) q k)⁻¹ * (qPochhammer (q / b) q k)⁻¹ *
          (c * d / (a * b * z)) ^ k := by
      have hsp : qPochhammerZ a q (-(k : ℤ)) * qPochhammerZ b q (-(k : ℤ)) /
          (qPochhammerZ c q (-(k : ℤ)) * qPochhammerZ d q (-(k : ℤ))) =
          (qPochhammerZ a q (-(k : ℤ)) / qPochhammerZ c q (-(k : ℤ))) *
            (qPochhammerZ b q (-(k : ℤ)) / qPochhammerZ d q (-(k : ℤ))) := by ring
      rw [hsp, hrev1 (k : ℤ), hrev2 (k : ℤ), qPochhammerZ_natCast, qPochhammerZ_natCast,
        qPochhammerZ_natCast, qPochhammerZ_natCast]
      have hzpow : (c / a) ^ (k : ℤ) * (d / b) ^ (k : ℤ) * z ^ (-(k : ℤ)) =
          (c * d / (a * b * z)) ^ k := by
        rw [zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1; field_simp [ha0, hb0, hz0]
      calc qPochhammer (q / c) q k / qPochhammer (q / a) q k * (c / a) ^ (k : ℤ) *
            (qPochhammer (q / d) q k / qPochhammer (q / b) q k * (d / b) ^ (k : ℤ)) *
            z ^ (-(k : ℤ))
          = qPochhammer (q / c) q k * qPochhammer (q / d) q k *
              (qPochhammer (q / a) q k)⁻¹ * (qPochhammer (q / b) q k)⁻¹ *
              ((c / a) ^ (k : ℤ) * (d / b) ^ (k : ℤ) * z ^ (-(k : ℤ))) := by ring
        _ = _ := by rw [hzpow]
    rw [hterm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    gcongr
    · exact hbc k
    · exact hbd k
    · exact hba k
    · exact hbb k

/-- **Proposition 7.9.18** (`p6:prop:bailey21`). Bailey's product formula `[B50] (2.1)`:
`₁Φ₀(A; w) · ₁Ψ₁(B; C; Aw) = K(A, B, C) · ₁Ψ₁(AB; C; w)` with absolute convergence. -/
theorem bailey_product_formula {q A B C w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0) (hw0 : w ≠ 0)
    (hB : ∀ m : ℤ, B ≠ q ^ m) (hC : ∀ m : ℤ, C ≠ q ^ m) (hAB : ∀ m : ℤ, A * B ≠ q ^ m)
    (hw1 : ‖w‖ < 1) (hAw_lo : ‖C / B‖ < ‖A * w‖) (hAw_hi : ‖A * w‖ < 1)
    (hw_lo : ‖C / (A * B)‖ < ‖w‖) :
    Summable (fun r : ℕ ↦ ‖qPochhammer A q r / qPochhammer q q r * w ^ r‖) ∧
    Summable (fun n : ℤ ↦ ‖qPochhammerZ B q n / qPochhammerZ C q n * (A * w) ^ n‖) ∧
    Summable (fun n : ℤ ↦ ‖qPochhammerZ (A * B) q n / qPochhammerZ C q n * w ^ n‖) ∧
    onePhiZero A q w * onePsiOne B C q (A * w) =
      (qPochhammerInf (q / (A * B)) q * qPochhammerInf (C / B) q) /
        (qPochhammerInf (q / B) q * qPochhammerInf (C / (A * B)) q) *
        onePsiOne (A * B) C q w := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hAw0 : A * w ≠ 0 := mul_ne_zero hA0 hw0
  have hS1 : Summable (fun r : ℕ ↦ ‖qPochhammer A q r / qPochhammer q q r * w ^ r‖) :=
    MockTheta.BaileyChain.qBinomial_summable_norm A hq1 hw1
  have hS2 : Summable (fun n : ℤ ↦ ‖qPochhammerZ B q n / qPochhammerZ C q n * (A * w) ^ n‖) :=
    summable_norm_onePsiOne hq0 hq1 hB0 hC0 hAw0 hB hC hAw_lo hAw_hi
  have hS3 : Summable (fun n : ℤ ↦ ‖qPochhammerZ (A * B) q n / qPochhammerZ C q n * w ^ n‖) :=
    summable_norm_onePsiOne hq0 hq1 hAB0 hC0 hw0 hAB hC hw_lo hw1
  refine ⟨hS1, hS2, hS3, ?_⟩
  let f : ℕ → ℂ := fun r ↦ qPochhammer A q r / qPochhammer q q r * w ^ r
  let g : ℤ → ℂ := fun m ↦ qPochhammerZ B q m / qPochhammerZ C q m * (A * w) ^ m
  have hprod : onePhiZero A q w * onePsiOne B C q (A * w) = ∑' p : ℕ × ℤ, f p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hS1 hS2
  let e : ℤ × ℕ ≃ ℕ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - (p.2 : ℤ))
      invFun := fun p ↦ (p.2 + (p.1 : ℤ), p.1)
      left_inv := fun ⟨n, r⟩ ↦ by ext <;> simp
      right_inv := fun ⟨r, m⟩ ↦ by ext <;> simp }
  have hSprod : Summable (fun p : ℕ × ℤ ↦ f p.1 * g p.2) := by
    refine Summable.of_norm ?_
    have hmul := hS1.mul_of_nonneg hS2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact hmul.congr fun p ↦ (norm_mul (f p.1) (g p.2)).symm
  have hSreidx : Summable (fun p : ℤ × ℕ ↦ f p.2 * g (p.1 - (p.2 : ℤ))) :=
    (e.summable_iff).mpr hSprod
  rw [hprod, ← e.tsum_eq]
  change (∑' p : ℤ × ℕ, f p.2 * g (p.1 - (p.2 : ℤ))) = _
  rw [hSreidx.tsum_prod]
  have hqneg := (qPochhammer_neg_shift hq0 hq1).2.1
  have hB_shift := (hqneg B hB0 hB).1
  have hC_shift := (hqneg C hC0 hC).1
  have hB_inf := (hqneg B hB0 hB).2
  have hAB_inf := (hqneg (A * B) hAB0 hAB).2
  have hCAB_lt : ‖C / (A * B)‖ < 1 := hw_lo.trans hw1
  have hK_inner : ∀ n : ℤ,
      ∑' r : ℕ, f r * g (n - (r : ℤ)) =
        (qPochhammerInf (q / (A * B)) q * qPochhammerInf (C / B) q) /
          (qPochhammerInf (q / B) q * qPochhammerInf (C / (A * B)) q) *
          (qPochhammerZ (A * B) q n / qPochhammerZ C q n * w ^ n) := by
    intro n
    have hq1nB : ∀ m : ℕ, (q ^ (1 - n) / B) * q ^ m ≠ 1 := by
      intro m hm
      apply hB (1 - n + (m : ℤ))
      rw [div_mul_eq_mul_div, div_eq_iff hB0, one_mul, ← zpow_natCast q m, ← zpow_add₀ hqne] at hm
      exact hm.symm
    have hq1nC : ∀ m : ℕ, (q ^ (1 - n) / C) * q ^ m ≠ 1 := by
      intro m hm
      apply hC (1 - n + (m : ℤ))
      rw [div_mul_eq_mul_div, div_eq_iff hC0, one_mul, ← zpow_natCast q m, ← zpow_add₀ hqne] at hm
      exact hm.symm
    have hterm : ∀ r : ℕ,
        f r * g (n - (r : ℤ)) =
          (A ^ n * w ^ n * (qPochhammerZ B q n / qPochhammerZ C q n)) *
            ((qPochhammer A q r * qPochhammer (q ^ (1 - n) / C) q r /
              (qPochhammer q q r * qPochhammer (q ^ (1 - n) / B) q r)) *
              (C / (A * B)) ^ r) := by
      intro r
      dsimp only [f, g]
      rw [hB_shift n r, hC_shift n r]
      have hne_qB : qPochhammer (q ^ (1 - n) / B) q r ≠ 0 :=
        MockTheta.BaileyChain.qPochhammer_ne_zero (fun j _ ↦ hq1nB j)
      have hne_qC : qPochhammer (q ^ (1 - n) / C) q r ≠ 0 :=
        MockTheta.BaileyChain.qPochhammer_ne_zero (fun j _ ↦ hq1nC j)
      have hne_q : qPochhammer q q r ≠ 0 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 r
      have hne_C : qPochhammerZ C q n ≠ 0 := qPochhammerZ_ne_zero hqne hC n
      have hne_qp : q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) ≠ 0 := zpow_ne_zero _ hqne
      have hAw_sub : (A * w) ^ (n - (r : ℤ)) = A ^ n * w ^ n * (A ^ r)⁻¹ * (w ^ r)⁻¹ := by
        rw [mul_zpow, zpow_sub₀ hA0, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
        ring
      have h1BC : (-1 / B) ^ r / (-1 / C) ^ r * (A ^ r)⁻¹ = (C / (A * B)) ^ r := by
        rw [← div_pow, ← inv_pow, ← mul_pow]
        congr 1; field_simp [hA0, hB0, hC0]
      rw [hAw_sub]
      have hne_Ar : A ^ r ≠ 0 := pow_ne_zero r hA0
      have hne_wr : w ^ r ≠ 0 := pow_ne_zero r hw0
      have hne_1C : (-1 / C) ^ r ≠ 0 := pow_ne_zero r (div_ne_zero (by norm_num) hC0)
      calc qPochhammer A q r / qPochhammer q q r * w ^ r *
            (qPochhammerZ B q n * (-1 / B) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) /
              qPochhammer (q ^ (1 - n) / B) q r /
            (qPochhammerZ C q n * (-1 / C) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) /
              qPochhammer (q ^ (1 - n) / C) q r) *
            (A ^ n * w ^ n * (A ^ r)⁻¹ * (w ^ r)⁻¹))
          = (A ^ n * w ^ n * (qPochhammerZ B q n / qPochhammerZ C q n)) *
              ((qPochhammer A q r * qPochhammer (q ^ (1 - n) / C) q r /
                (qPochhammer q q r * qPochhammer (q ^ (1 - n) / B) q r)) *
              ((-1 / B) ^ r / (-1 / C) ^ r * (A ^ r)⁻¹)) := by
            field_simp [hne_qB, hne_qC, hne_q, hne_C, hne_qp, hne_Ar, hne_wr, hne_1C]
        _ = _ := by rw [h1BC]
    simp_rw [hterm]
    rw [tsum_mul_left]
    have harg_eq : (q ^ (1 - n) / B) / (A * (q ^ (1 - n) / C)) = C / (A * B) := by
      have hq1n : q ^ (1 - n) ≠ 0 := zpow_ne_zero _ hqne
      field_simp [hA0, hB0, hC0, hq1n]
    have hqgauss := MockTheta.BaileyChain.qGauss hq1 hA0
      (div_ne_zero (zpow_ne_zero _ hqne) hC0) hq1nB (by rw [harg_eq]; exact hCAB_lt)
    rw [MockTheta.BaileyChain.basicHypergeom_two_one, harg_eq] at hqgauss
    rw [hqgauss]
    simp only [MockTheta.BaileyChain.qPochhammerInfList_cons, MockTheta.BaileyChain.qPochhammerInfList_nil,
      mul_one]
    have hca : (q ^ (1 - n) / B) / A = q ^ (1 - n) / (A * B) := by field_simp [hA0, hB0]
    have hcb : (q ^ (1 - n) / B) / (q ^ (1 - n) / C) = C / B := by
      have hq1n : q ^ (1 - n) ≠ 0 := zpow_ne_zero _ hqne
      field_simp [hB0, hC0, hq1n]
    rw [hca, hcb, hAB_inf n, hB_inf n]
    have hne_B : qPochhammerZ B q n ≠ 0 := qPochhammerZ_ne_zero hqne hB n
    have hne_C : qPochhammerZ C q n ≠ 0 := qPochhammerZ_ne_zero hqne hC n
    have hne_qB_inf : qPochhammerInf (q / B) q ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1
        (mul_pow_ne_one_of_not_zpow hqne (not_mem_zpow_div_left hqne hB0 hB))
    have hne_CAB_inf : qPochhammerInf (C / (A * B)) q ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hCAB_lt
    have hne_qt : q ^ (-(n * (n + 1) / 2)) ≠ 0 := zpow_ne_zero _ hqne
    have hne_qBn : (-q / B) ^ n ≠ 0 := zpow_ne_zero n (div_ne_zero (neg_ne_zero.mpr hqne) hB0)
    have hAn_cancel : A ^ n * (-q / (A * B)) ^ n = (-q / B) ^ n := by
      rw [← mul_zpow]
      congr 1; field_simp [hA0, hB0]
    calc A ^ n * w ^ n * (qPochhammerZ B q n / qPochhammerZ C q n) *
          (((-q / (A * B)) ^ n * q ^ (-(n * (n + 1) / 2)) * qPochhammerZ (A * B) q n *
              qPochhammerInf (q / (A * B)) q * qPochhammerInf (C / B) q) /
            ((-q / B) ^ n * q ^ (-(n * (n + 1) / 2)) * qPochhammerZ B q n *
              qPochhammerInf (q / B) q * qPochhammerInf (C / (A * B)) q))
        = (A ^ n * (-q / (A * B)) ^ n) / (-q / B) ^ n *
            ((qPochhammerInf (q / (A * B)) q * qPochhammerInf (C / B) q) /
              (qPochhammerInf (q / B) q * qPochhammerInf (C / (A * B)) q) *
              (qPochhammerZ (A * B) q n / qPochhammerZ C q n * w ^ n)) := by
          field_simp [hne_B, hne_C, hne_qB_inf, hne_CAB_inf, hne_qt, hne_qBn]
      _ = _ := by rw [hAn_cancel, div_self hne_qBn, one_mul]
  simp_rw [hK_inner]
  rw [tsum_mul_left]
  rfl

private lemma fourier_ortho_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := h1.cexp
      have h3 := h2.const_mul c⁻¹
      convert h3 using 1
      field_simp [hc]
    have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ))) := by fun_prop
    change ∫ θ in (0 : ℝ)..1, Complex.exp (c * (θ : ℂ)) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have hexp : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

private lemma integral_mul_laurent_pos_neg {α β : ℤ → ℂ} {r : ℝ} (hr : 0 < r)
    (hα : Summable (fun m : ℤ ↦ ‖α m‖ * r ^ m))
    (hβ : Summable (fun n : ℤ ↦ ‖β n‖ * r ^ (-n))) :
    (∫ θ in (0 : ℝ)..1,
      (∑' m : ℤ, α m * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m) *
      (∑' n : ℤ, β n * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n))) =
    ∑' n : ℤ, α n * β n := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnorm_circ : ∀ θ : ℝ,
      ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = r := by
    intro θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
  have hcexp_zpow : ∀ (k : ℤ) (θ : ℝ),
      (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro k θ
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hprod_eq : ∀ θ : ℝ,
      (∑' m : ℤ, α m * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m) *
      (∑' n : ℤ, β n * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n)) =
      ∑' p : ℤ × ℤ,
        (α p.1 * β p.2 * (r : ℂ) ^ (p.1 - p.2)) *
          Complex.exp (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    have h1 : Summable (fun m : ℤ ↦
        ‖α m * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m‖) := by
      simpa only [norm_mul, norm_zpow, hnorm_circ θ] using hα
    have h2 : Summable (fun n : ℤ ↦
        ‖β n * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n)‖) := by
      simpa only [norm_mul, norm_zpow, hnorm_circ θ] using hβ
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p ↦ ?_
    rw [mul_zpow, mul_zpow, hcexp_zpow p.1 θ, hcexp_zpow (-p.2) θ]
    have hrpow : (r : ℂ) ^ p.1 * (r : ℂ) ^ (-p.2) = (r : ℂ) ^ (p.1 - p.2) := by
      rw [← zpow_add₀ hr0, sub_eq_add_neg]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (θ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-p.2 : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc α p.1 * ((r : ℂ) ^ p.1 * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (θ : ℂ))) *
          (β p.2 * ((r : ℂ) ^ (-p.2) *
            Complex.exp (2 * Real.pi * Complex.I * ((-p.2 : ℤ) : ℂ) * (θ : ℂ))))
        = (α p.1 * β p.2 * ((r : ℂ) ^ p.1 * (r : ℂ) ^ (-p.2))) *
            (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (θ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-p.2 : ℤ) : ℂ) * (θ : ℂ))) := by ring
      _ = _ := by rw [hrpow, hexp]
  simp_rw [hprod_eq]
  rw [intervalIntegral.integral_of_le zero_le_one]
  let F : ℤ × ℤ → ℝ → ℂ := fun p θ ↦
    (α p.1 * β p.2 * (r : ℂ) ^ (p.1 - p.2)) *
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ))
  have hmeas : ∀ p : ℤ × ℤ,
      MeasureTheory.AEStronglyMeasurable (F p)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun p ↦ by
    have hcont : Continuous (F p) := by dsimp only [F]; fun_prop
    exact hcont.aestronglyMeasurable
  have hF_norm : ∀ (p : ℤ × ℤ) (θ : ℝ), ‖F p θ‖ = (‖α p.1‖ * r ^ p.1) * (‖β p.2‖ * r ^ (-p.2)) := by
    intro p θ
    dsimp only [F]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) =
        ((2 * Real.pi * ((p.1 - p.2 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, he, mul_one, norm_mul, norm_mul, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hr.le, sub_eq_add_neg, zpow_add₀ hr.ne']
    ring
  have hSbound : Summable (fun p : ℤ × ℤ ↦ (‖α p.1‖ * r ^ p.1) * (‖β p.2‖ * r ^ (-p.2))) :=
    hα.mul_of_nonneg hβ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hne_top : (∑' p : ℤ × ℤ,
      ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F p θ‖ₑ) ≠ ⊤ := by
    have hlint : ∀ p : ℤ × ℤ,
        ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ‖F p θ‖ₑ =
          ENNReal.ofReal ((‖α p.1‖ * r ^ p.1) * (‖β p.2‖ * r ^ (-p.2))) := by
      intro p
      have hconst : ∀ θ : ℝ, ‖F p θ‖ₑ =
          ENNReal.ofReal ((‖α p.1‖ * r ^ p.1) * (‖β p.2‖ * r ^ (-p.2))) := by
        intro θ
        rw [← ofReal_norm_eq_enorm, hF_norm p θ]
      simp_rw [hconst]
      rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioc]
      simp
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hSbound]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hne_top]
  have heval : ∀ p : ℤ × ℤ,
      ∫ θ in Set.Ioc (0 : ℝ) 1, F p θ = if p.1 = p.2 then α p.1 * β p.1 else 0 := by
    intro p
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, fourier_ortho_int (p.1 - p.2)]
    by_cases h : p.1 = p.2
    · rw [if_pos (sub_eq_zero.mpr h), if_pos h, h, sub_self, zpow_zero, mul_one, mul_one]
    · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]
  simp_rw [heval]
  have hSdiag : Summable (fun p : ℤ × ℤ ↦ if p.1 = p.2 then α p.1 * β p.1 else 0) := by
    refine Summable.of_norm_bounded hSbound fun p ↦ ?_
    by_cases h : p.1 = p.2
    · rw [if_pos h, h, norm_mul]
      have h1 : (‖α p.2‖ * r ^ p.2) * (‖β p.2‖ * r ^ (-p.2)) = ‖α p.2‖ * ‖β p.2‖ := by
        calc (‖α p.2‖ * r ^ p.2) * (‖β p.2‖ * r ^ (-p.2))
            = (‖α p.2‖ * ‖β p.2‖) * (r ^ p.2 * r ^ (-p.2)) := by ring
          _ = ‖α p.2‖ * ‖β p.2‖ := by
              rw [← zpow_add₀ hr.ne', add_neg_cancel, zpow_zero, mul_one]
      rw [h1]
    · rw [if_neg h, norm_zero]
      positivity
  rw [hSdiag.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_eq_single m (fun n hn ↦ if_neg (Ne.symm hn)), if_pos rfl]

private lemma bailey_two_psi_two_circle {q a b c d z : ℂ} {r : ℝ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hz0 : z ≠ 0)
    (ha : ∀ m : ℤ, a ≠ q ^ m) (hb : ∀ m : ℤ, b ≠ q ^ m)
    (hc : ∀ m : ℤ, c ≠ q ^ m) (hd : ∀ m : ℤ, d ≠ q ^ m)
    (haz : ∀ m : ℤ, a * z ≠ q ^ m) (habzd : ∀ m : ℤ, a * b * z / d ≠ q ^ m)
    (hcb : ‖c / b‖ < 1)
    (hqb : ∀ j : ℕ, q / b ≠ q ^ (-(j : ℤ)))
    (hcdabz : ∀ j : ℕ, c * d / (a * b * z) ≠ q ^ (-(j : ℤ)))
    (hr_da : ‖d / a‖ < r) (hr_z : ‖z‖ < r) (hr_1 : r < 1) (hr_zbc : r < ‖z * b / c‖)
    {x : ℂ} (hx : ‖x‖ = r) :
    onePsiOne a d q x * onePsiOne b c q (z / x) =
      (((qPochhammerInf (a * z) q * qPochhammerInf (d / a) q) /
          (qPochhammerInf d q * qPochhammerInf z q)) /
        ((qPochhammerInf (q / b) q * qPochhammerInf (c * d / (a * b * z)) q) /
          (qPochhammerInf (d * q / (a * b * z)) q * qPochhammerInf (c / b) q))) *
        (onePsiOne (q / (a * z)) (q / a) q (z / x) *
          onePsiOne (a * b * z / d) c q (d / (a * x))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have haz0 : a * z ≠ 0 := mul_ne_zero ha0 hz0
  have habzd0 : a * b * z / d ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hz0) hd0
  have hda0 : d / a ≠ 0 := div_ne_zero hd0 ha0
  have hr_pos : 0 < r := lt_trans (norm_pos_iff.mpr hz0) hr_z
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  let A' : ℂ := d / (a * z)
  let B' : ℂ := a * b * z / d
  let w : ℂ := z / x
  let K2 : ℂ := (qPochhammerInf (q / b) q * qPochhammerInf (c * d / (a * b * z)) q) /
      (qPochhammerInf (d * q / (a * b * z)) q * qPochhammerInf (c / b) q)
  let K3 : ℂ := (qPochhammerInf (a * z) q * qPochhammerInf (d / a) q) /
      (qPochhammerInf d q * qPochhammerInf z q)
  have hA'0 : A' ≠ 0 := div_ne_zero hd0 haz0
  have hB'0 : B' ≠ 0 := habzd0
  have hw0 : w ≠ 0 := div_ne_zero hz0 hx0
  have hA'B' : A' * B' = b := by dsimp only [A', B']; field_simp [ha0, hd0, hz0]
  have hAw : A' * w = d / (a * x) := by dsimp only [A', w]; field_simp [ha0, hz0, hx0]
  have hK2_ne : K2 ≠ 0 := by
    dsimp only [K2]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    · exact MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hqb)
    · exact MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hcdabz)
    · have h1 : d * q / (a * b * z) = q / B' := by dsimp only [B']; field_simp [ha0, hb0, hd0, hz0]
      rw [h1]
      exact MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1
        (mul_pow_ne_one_of_not_zpow hqne (not_mem_zpow_div_left hqne hB'0 habzd))
    · exact MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hcb
  have hw1 : ‖w‖ < 1 := by
    dsimp only [w]; rw [norm_div, hx, div_lt_one hr_pos]; exact hr_z
  have hAw1 : ‖A' * w‖ < 1 := by
    rw [hAw, show d / (a * x) = (d / a) / x by ring, norm_div, hx, div_lt_one hr_pos]
    exact hr_da
  have hcB'_lo : ‖c / B'‖ < ‖A' * w‖ := by
    rw [hAw]
    have h1 : ‖c / B'‖ = ‖d / a‖ / ‖z * b / c‖ := by
      have heq : c / B' = (d / a) / (z * b / c) := by
        dsimp only [B']; field_simp [ha0, hb0, hc0, hd0, hz0]
      rw [heq, norm_div]
    have h2 : ‖d / (a * x)‖ = ‖d / a‖ / r := by
      rw [show d / (a * x) = (d / a) / x by ring, norm_div, hx]
    rw [h1, h2]
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr hda0) hr_pos hr_zbc
  have hcb_lo : ‖c / (A' * B')‖ < ‖w‖ := by
    rw [hA'B']
    have hwn : ‖w‖ = ‖z‖ / r := by dsimp only [w]; rw [norm_div, hx]
    rw [hwn, lt_div_iff₀ hr_pos]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    rw [norm_div, norm_mul, lt_div_iff₀ hc_pos] at hr_zbc
    rw [norm_div, div_mul_eq_mul_div, div_lt_iff₀ hb_pos]
    nlinarith
  have hb1 := (bailey_product_formula hq0 hq1 hA'0 hB'0 hc0 hw0 habzd hc
    (by rw [hA'B']; exact hb) hw1 hcB'_lo hAw1 hcb_lo).2.2.2
  rw [hA'B'] at hb1
  have hK2_eq : (qPochhammerInf (q / b) q * qPochhammerInf (c / B') q) /
      (qPochhammerInf (q / B') q * qPochhammerInf (c / b) q) = K2 := by
    dsimp only [K2, B']
    have h1 : c / (a * b * z / d) = c * d / (a * b * z) := by field_simp [ha0, hb0, hd0, hz0]
    have h2 : q / (a * b * z / d) = d * q / (a * b * z) := by field_simp [ha0, hb0, hd0, hz0]
    rw [h1, h2]
  rw [hK2_eq] at hb1
  have hqd0 : q / d ≠ 0 := div_ne_zero hqne hd0
  have hqa0 : q / a ≠ 0 := div_ne_zero hqne ha0
  have hqd : ∀ m : ℤ, q / d ≠ q ^ m := not_mem_zpow_div_left hqne hd0 hd
  have hqa : ∀ m : ℤ, q / a ≠ q ^ m := not_mem_zpow_div_left hqne ha0 ha
  have hA'qd : A' * (q / d) = q / (a * z) := by dsimp only [A']; field_simp [ha0, hd0, hz0]
  have hqaz : ∀ m : ℤ, A' * (q / d) ≠ q ^ m := by
    rw [hA'qd]; exact not_mem_zpow_div_left hqne haz0 haz
  have hqa_qd : (q / a) / (q / d) = d / a := by field_simp [hqne, ha0, hd0]
  have hqa_qaz : (q / a) / (A' * (q / d)) = z := by
    rw [hA'qd]; field_simp [hqne, ha0, hz0]
  have hda_Aw : ‖(q / a) / (q / d)‖ < ‖A' * w‖ := by
    have hAw_n : ‖A' * w‖ = ‖d / a‖ / r := by
      rw [hAw, show d / (a * x) = (d / a) / x by ring, norm_div, hx]
    rw [hqa_qd, hAw_n]
    have hda_pos : 0 < ‖d / a‖ := norm_pos_iff.mpr hda0
    exact (lt_div_iff₀ hr_pos).mpr (by nlinarith)
  have hz_w : ‖(q / a) / (A' * (q / d))‖ < ‖w‖ := by
    have hwn : ‖w‖ = ‖z‖ / r := by dsimp only [w]; rw [norm_div, hx]
    rw [hqa_qaz, hwn]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact (lt_div_iff₀ hr_pos).mpr (by nlinarith)
  have hb2 := (bailey_product_formula hq0 hq1 hA'0 hqd0 hqa0 hw0 hqd hqa hqaz
    hw1 hda_Aw hAw1 hz_w).2.2.2
  rw [hqa_qaz, hA'qd, hqa_qd] at hb2
  have hK3_eq : (qPochhammerInf (q / (q / (a * z))) q * qPochhammerInf (d / a) q) /
      (qPochhammerInf (q / (q / d)) q * qPochhammerInf z q) = K3 := by
    have h1 : q / (q / (a * z)) = a * z := by field_simp [hqne, haz0]
    have h2 : q / (q / d) = d := by field_simp [hqne, hd0]
    rw [h1, h2]
  rw [hK3_eq] at hb2
  have hrev_ad : onePsiOne a d q x = onePsiOne (q / d) (q / a) q (A' * w) := by
    rw [hAw]
    exact (qPochhammer_neg_shift hq0 hq1).2.2.2.2 a d x ha0 hd0 hx0 ha hd
  rw [← hrev_ad] at hb2
  have hpsi_b : onePsiOne b c q w = K2⁻¹ * (onePhiZero A' q w * onePsiOne B' c q (A' * w)) := by
    rw [hb1, inv_mul_cancel_left₀ hK2_ne]
  change onePsiOne a d q x * onePsiOne b c q w =
    (K3 / K2) * (onePsiOne (q / (a * z)) (q / a) q w * onePsiOne B' c q (d / (a * x)))
  rw [hpsi_b]
  calc onePsiOne a d q x * (K2⁻¹ * (onePhiZero A' q w * onePsiOne B' c q (A' * w)))
      = K2⁻¹ * ((onePhiZero A' q w * onePsiOne a d q x) * onePsiOne B' c q (A' * w)) := by ring
    _ = K2⁻¹ * ((K3 * onePsiOne (q / (a * z)) (q / a) q w) * onePsiOne B' c q (A' * w)) := by
        rw [hb2]
    _ = (K3 / K2) * (onePsiOne (q / (a * z)) (q / a) q w * onePsiOne B' c q (d / (a * x))) := by
        rw [hAw]; ring

private lemma bailey_two_psi_two_rhs_int {q a b c d z : ℂ} {r : ℝ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hz0 : z ≠ 0)
    (ha : ∀ m : ℤ, a ≠ q ^ m) (hc : ∀ m : ℤ, c ≠ q ^ m)
    (haz : ∀ m : ℤ, a * z ≠ q ^ m) (habzd : ∀ m : ℤ, a * b * z / d ≠ q ^ m)
    (hr_da : ‖d / a‖ < r) (hr_z : ‖z‖ < r) (hr_1 : r < 1) (hr_zbc : r < ‖z * b / c‖) :
    (∫ θ in (0 : ℝ)..1,
      onePsiOne (q / (a * z)) (q / a) q
        (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) *
      onePsiOne (a * b * z / d) c q
        (d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))))) =
    twoPsiTwo (a * b * z / d) a (a * z) c q (d / a) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have haz0 : a * z ≠ 0 := mul_ne_zero ha0 hz0
  have habzd0 : a * b * z / d ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hz0) hd0
  have hda0 : d / a ≠ 0 := div_ne_zero hd0 ha0
  have hr_pos : 0 < r := lt_trans (norm_pos_iff.mpr hz0) hr_z
  let B' : ℂ := a * b * z / d
  have hB'0 : B' ≠ 0 := habzd0
  have hqaz0 : q / (a * z) ≠ 0 := div_ne_zero hqne haz0
  have hqa0 : q / a ≠ 0 := div_ne_zero hqne ha0
  have hqaz : ∀ m : ℤ, q / (a * z) ≠ q ^ m := not_mem_zpow_div_left hqne haz0 haz
  have hqa : ∀ m : ℤ, q / a ≠ q ^ m := not_mem_zpow_div_left hqne ha0 ha
  have hS1 : Summable (fun m : ℤ ↦
      ‖qPochhammerZ (q / (a * z)) q (-m) / qPochhammerZ (q / a) q (-m) * z ^ (-m)‖ * r ^ m) := by
    have hz_zr : ‖(q / a) / (q / (a * z))‖ < ‖z / (r : ℂ)‖ := by
      have h1 : (q / a) / (q / (a * z)) = z := by field_simp [hqne, ha0, hz0]
      rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      exact (lt_div_iff₀ hr_pos).mpr (by nlinarith)
    have hzr_1 : ‖z / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
      exact hr_z
    have h := summable_norm_onePsiOne hq0 hq1 hqaz0 hqa0
      (div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')) hqaz hqa hz_zr hzr_1
    have hneg := ((Equiv.neg ℤ).summable_iff).mpr h
    refine hneg.congr fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply]
    have heq : qPochhammerZ (q / (a * z)) q (-m) / qPochhammerZ (q / a) q (-m) * (z / (r : ℂ)) ^ (-m) =
        (qPochhammerZ (q / (a * z)) q (-m) / qPochhammerZ (q / a) q (-m) * z ^ (-m)) * (r : ℂ) ^ m := by
      rw [div_zpow, zpow_neg (r : ℂ) m, div_inv_eq_mul]; ring
    rw [heq, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hS2 : Summable (fun n : ℤ ↦
      ‖qPochhammerZ B' q n / qPochhammerZ c q n * (d / a) ^ n‖ * r ^ (-n)) := by
    have hcB'_lo : ‖c / B'‖ < ‖(d / a) / (r : ℂ)‖ := by
      have h1 : ‖c / B'‖ = ‖d / a‖ / ‖z * b / c‖ := by
        have heq : c / B' = (d / a) / (z * b / c) := by
          dsimp only [B']; field_simp [ha0, hb0, hc0, hd0, hz0]
        rw [heq, norm_div]
      have h2 : ‖(d / a) / (r : ℂ)‖ = ‖d / a‖ / r := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [h1, h2]
      exact div_lt_div_of_pos_left (norm_pos_iff.mpr hda0) hr_pos hr_zbc
    have hdar_1 : ‖(d / a) / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
      exact hr_da
    have h := summable_norm_onePsiOne hq0 hq1 hB'0 hc0
      (div_ne_zero hda0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')) habzd hc hcB'_lo hdar_1
    refine h.congr fun n ↦ ?_
    have heq : qPochhammerZ B' q n / qPochhammerZ c q n * ((d / a) / (r : ℂ)) ^ n =
        (qPochhammerZ B' q n / qPochhammerZ c q n * (d / a) ^ n) * (r : ℂ) ^ (-n) := by
      rw [div_zpow, zpow_neg]; ring
    rw [heq, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hrew : ∀ θ : ℝ,
      onePsiOne (q / (a * z)) (q / a) q
        (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) *
      onePsiOne B' c q
        (d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))))) =
      (∑' m : ℤ, (qPochhammerZ (q / (a * z)) q (-m) / qPochhammerZ (q / a) q (-m) * z ^ (-m)) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m) *
      (∑' n : ℤ, (qPochhammerZ B' q n / qPochhammerZ c q n * (d / a) ^ n) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n)) := by
    intro θ
    have h1 : onePsiOne (q / (a * z)) (q / a) q
        (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) =
        ∑' m : ℤ, (qPochhammerZ (q / (a * z)) q (-m) / qPochhammerZ (q / a) q (-m) * z ^ (-m)) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m := by
      unfold onePsiOne
      rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun m ↦ ?_
      simp only [Equiv.neg_apply]
      rw [div_zpow, zpow_neg ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) m,
        div_inv_eq_mul]; ring
    have h2 : onePsiOne B' c q
        (d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))))) =
        ∑' n : ℤ, (qPochhammerZ B' q n / qPochhammerZ c q n * (d / a) ^ n) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n) := by
      unfold onePsiOne
      refine tsum_congr fun n ↦ ?_
      rw [show d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) =
        (d / a) / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) by ring,
        div_zpow, zpow_neg]; ring
    rw [h1, h2]
  change (∫ θ in (0 : ℝ)..1,
    onePsiOne (q / (a * z)) (q / a) q
      (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) *
    onePsiOne B' c q
      (d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))))) = _
  simp_rw [hrew]
  rw [integral_mul_laurent_pos_neg hr_pos hS1 hS2]
  have hmid : (∑' n : ℤ,
      (qPochhammerZ (q / (a * z)) q (-n) / qPochhammerZ (q / a) q (-n) * z ^ (-n)) *
      (qPochhammerZ B' q n / qPochhammerZ c q n * (d / a) ^ n)) =
      twoPsiTwo (q / (a * z)) (q / c) (q / a) (q / B') q (c / b) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    unfold twoPsiTwo
    have hrev := (qPochhammer_neg_shift hq0 hq1).2.2.1 B' c hB'0 hc0 habzd hc
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, neg_neg]
    rw [hrev n]
    have hpow : z ^ n * ((c / B') ^ n * (d / a) ^ (-n)) = (c / b) ^ n := by
      rw [zpow_neg, ← inv_zpow, ← mul_zpow, ← mul_zpow]
      congr 1
      dsimp only [B']; field_simp [ha0, hb0, hd0, hz0]
    calc qPochhammerZ (q / (a * z)) q n / qPochhammerZ (q / a) q n * z ^ n *
          (qPochhammerZ (q / c) q n / qPochhammerZ (q / B') q n * (c / B') ^ n * (d / a) ^ (-n))
        = qPochhammerZ (q / (a * z)) q n * qPochhammerZ (q / c) q n /
            (qPochhammerZ (q / a) q n * qPochhammerZ (q / B') q n) *
            (z ^ n * ((c / B') ^ n * (d / a) ^ (-n))) := by ring
      _ = _ := by rw [hpow]
  rw [hmid]
  have h1 := (qPochhammer_neg_shift hq0 hq1).2.2.2.1
    (q / (a * z)) (q / c) (q / a) (q / B') (c / b)
    (div_ne_zero hqne haz0) (div_ne_zero hqne hc0) (div_ne_zero hqne ha0)
    (div_ne_zero hqne hB'0) (div_ne_zero hc0 hb0)
    (not_mem_zpow_div_left hqne haz0 haz) (not_mem_zpow_div_left hqne hc0 hc)
    (not_mem_zpow_div_left hqne ha0 ha) (not_mem_zpow_div_left hqne hB'0 habzd)
  rw [h1]
  have hp1 : q / (q / a) = a := by field_simp [hqne, ha0]
  have hp2 : q / (q / B') = B' := by field_simp [hqne, hB'0]
  have hp3 : q / (q / (a * z)) = a * z := by field_simp [hqne, haz0]
  have hp4 : q / (q / c) = c := by field_simp [hqne, hc0]
  have hp5 : (q / a) * (q / B') / ((q / (a * z)) * (q / c) * (c / b)) = d / a := by
    dsimp only [B']; field_simp [hqne, ha0, hb0, hc0, hd0, hz0]
  rw [hp1, hp2, hp3, hp4, hp5]
  unfold twoPsiTwo
  refine tsum_congr fun n ↦ ?_
  ring

private lemma bailey_two_psi_two_lhs_int {q a b c d z : ℂ} {r : ℝ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hz0 : z ≠ 0)
    (ha : ∀ m : ℤ, a ≠ q ^ m) (hb : ∀ m : ℤ, b ≠ q ^ m)
    (hc : ∀ m : ℤ, c ≠ q ^ m) (hd : ∀ m : ℤ, d ≠ q ^ m)
    (hr_da : ‖d / a‖ < r) (hr_z : ‖z‖ < r) (hr_1 : r < 1) (hr_zbc : r < ‖z * b / c‖) :
    (∫ θ in (0 : ℝ)..1,
      onePsiOne a d q ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
      onePsiOne b c q (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))))) =
    twoPsiTwo a b c d q z := by
  have hr_pos : 0 < r := lt_trans (norm_pos_iff.mpr hz0) hr_z
  have hS_ad : Summable (fun m : ℤ ↦ ‖qPochhammerZ a q m / qPochhammerZ d q m‖ * r ^ m) := by
    have h := summable_norm_onePsiOne hq0 hq1 ha0 hd0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      ha hd (by simpa [Real.norm_of_nonneg hr_pos.le] using hr_da)
      (by simpa [Real.norm_of_nonneg hr_pos.le] using hr_1)
    simpa only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using h
  have hS_bc : Summable (fun n : ℤ ↦
      ‖qPochhammerZ b q n / qPochhammerZ c q n * z ^ n‖ * r ^ (-n)) := by
    have hcb_zr : ‖c / b‖ < ‖z / (r : ℂ)‖ := by
      have hzr : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [hzr, lt_div_iff₀ hr_pos]
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      rw [norm_div, norm_mul, lt_div_iff₀ hc_pos] at hr_zbc
      rw [norm_div, div_mul_eq_mul_div, div_lt_iff₀ hb_pos]
      nlinarith
    have hzr_1 : ‖z / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
      exact hr_z
    have h := summable_norm_onePsiOne hq0 hq1 hb0 hc0
      (div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')) hb hc hcb_zr hzr_1
    refine h.congr fun n ↦ ?_
    have heq : qPochhammerZ b q n / qPochhammerZ c q n * (z / (r : ℂ)) ^ n =
        (qPochhammerZ b q n / qPochhammerZ c q n * z ^ n) * (r : ℂ) ^ (-n) := by
      rw [div_zpow, zpow_neg]; ring
    rw [heq, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hrew : ∀ θ : ℝ,
      onePsiOne a d q ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
      onePsiOne b c q (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) =
      (∑' m : ℤ, (qPochhammerZ a q m / qPochhammerZ d q m) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ m) *
      (∑' n : ℤ, (qPochhammerZ b q n / qPochhammerZ c q n * z ^ n) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) ^ (-n)) := by
    intro θ
    unfold onePsiOne
    refine congrArg (_ * ·) ?_
    refine tsum_congr fun n ↦ ?_
    rw [div_zpow, zpow_neg]; ring
  simp_rw [hrew]
  rw [integral_mul_laurent_pos_neg hr_pos hS_ad hS_bc]
  unfold twoPsiTwo
  refine tsum_congr fun n ↦ ?_
  ring

/-- **Theorem 7.9.19** (`p6:thm:bailey2psi2`). Bailey's `₂ψ₂` transformation with absolute
convergence of both bilateral series. -/
theorem bailey_two_psi_two {q a b c d z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hz0 : z ≠ 0)
    (ha : ∀ m : ℤ, a ≠ q ^ m) (hb : ∀ m : ℤ, b ≠ q ^ m)
    (hc : ∀ m : ℤ, c ≠ q ^ m) (hd : ∀ m : ℤ, d ≠ q ^ m)
    (haz : ∀ m : ℤ, a * z ≠ q ^ m) (habzd : ∀ m : ℤ, a * b * z / d ≠ q ^ m)
    (hz_lo : ‖c * d / (a * b)‖ < ‖z‖) (hz_hi : ‖z‖ < 1)
    (hda : ‖d / a‖ < 1) (hcb : ‖c / b‖ < 1)
    (hqb : ∀ j : ℕ, q / b ≠ q ^ (-(j : ℤ)))
    (hcdabz : ∀ j : ℕ, c * d / (a * b * z) ≠ q ^ (-(j : ℤ)))
    (hd_np : ∀ j : ℕ, d ≠ q ^ (-(j : ℤ))) (hz_np : ∀ j : ℕ, z ≠ q ^ (-(j : ℤ))) :
    Summable (fun n : ℤ ↦
      ‖qPochhammerZ a q n * qPochhammerZ b q n /
        (qPochhammerZ c q n * qPochhammerZ d q n) * z ^ n‖) ∧
    Summable (fun n : ℤ ↦
      ‖qPochhammerZ (a * b * z / d) q n * qPochhammerZ a q n /
        (qPochhammerZ (a * z) q n * qPochhammerZ c q n) * (d / a) ^ n‖) ∧
    twoPsiTwo a b c d q z =
      (qPochhammerInf (d * q / (a * b * z)) q * qPochhammerInf (c / b) q *
          qPochhammerInf (a * z) q * qPochhammerInf (d / a) q) /
        (qPochhammerInf (q / b) q * qPochhammerInf (c * d / (a * b * z)) q *
          qPochhammerInf d q * qPochhammerInf z q) *
        twoPsiTwo (a * b * z / d) a (a * z) c q (d / a) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have haz0 : a * z ≠ 0 := mul_ne_zero ha0 hz0
  have habzd0 : a * b * z / d ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hz0) hd0
  have hda0 : d / a ≠ 0 := div_ne_zero hd0 ha0
  have hS_lhs := summable_norm_twoPsiTwo hq0 hq1 ha0 hb0 hc0 hd0 hz0 ha hb hc hd hz_lo hz_hi
  have hS_rhs : Summable (fun n : ℤ ↦
      ‖qPochhammerZ (a * b * z / d) q n * qPochhammerZ a q n /
        (qPochhammerZ (a * z) q n * qPochhammerZ c q n) * (d / a) ^ n‖) := by
    refine summable_norm_twoPsiTwo hq0 hq1 habzd0 ha0 haz0 hc0 hda0 habzd ha haz hc ?_ hda
    have hsimp : a * z * c / (a * b * z / d * a) = (c / b) * (d / a) := by
      field_simp [ha0, hb0, hd0, hz0]
    rw [hsimp, norm_mul]
    have hda_pos : 0 < ‖d / a‖ := norm_pos_iff.mpr hda0
    nlinarith
  refine ⟨hS_lhs, hS_rhs, ?_⟩
  have hlo_lt_hi : max ‖d / a‖ ‖z‖ < min 1 ‖z * b / c‖ := by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine max_lt (lt_min hda ?_) (lt_min hz_hi ?_)
    · rw [norm_div, norm_div, norm_mul]
      rw [norm_div, norm_mul, norm_mul] at hz_lo
      rw [div_lt_div_iff₀ ha_pos hc_pos]
      rw [div_lt_iff₀ (mul_pos ha_pos hb_pos)] at hz_lo
      linarith
    · rw [norm_div, norm_mul, lt_div_iff₀ hc_pos]
      rw [norm_div, div_lt_one hb_pos] at hcb
      nlinarith
  let r : ℝ := (max ‖d / a‖ ‖z‖ + min 1 ‖z * b / c‖) / 2
  have hr_lo : max ‖d / a‖ ‖z‖ < r := by dsimp only [r]; linarith
  have hr_hi : r < min 1 ‖z * b / c‖ := by dsimp only [r]; linarith
  have hr_da : ‖d / a‖ < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
  have hr_z : ‖z‖ < r := lt_of_le_of_lt (le_max_right _ _) hr_lo
  have hr_1 : r < 1 := lt_of_lt_of_le hr_hi (min_le_left _ _)
  have hr_zbc : r < ‖z * b / c‖ := lt_of_lt_of_le hr_hi (min_le_right _ _)
  have hr_pos : 0 < r := lt_trans (norm_pos_iff.mpr hz0) hr_z
  let K2 : ℂ := (qPochhammerInf (q / b) q * qPochhammerInf (c * d / (a * b * z)) q) /
      (qPochhammerInf (d * q / (a * b * z)) q * qPochhammerInf (c / b) q)
  let K3 : ℂ := (qPochhammerInf (a * z) q * qPochhammerInf (d / a) q) /
      (qPochhammerInf d q * qPochhammerInf z q)
  have hnorm_circ : ∀ θ : ℝ,
      ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = r := by
    intro θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
  have hint_eq :
      (∫ θ in (0 : ℝ)..1,
        onePsiOne a d q ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
        onePsiOne b c q (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))))) =
      (K3 / K2) *
        ∫ θ in (0 : ℝ)..1,
          onePsiOne (q / (a * z)) (q / a) q
            (z / ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))) *
          onePsiOne (a * b * z / d) c q
            (d / (a * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact bailey_two_psi_two_circle hq0 hq1 ha0 hb0 hc0 hd0 hz0 ha hb hc hd haz habzd
      hcb hqb hcdabz hr_da hr_z hr_1 hr_zbc (hnorm_circ θ)
  have hlhs_int := bailey_two_psi_two_lhs_int hq0 hq1 ha0 hb0 hc0 hd0 hz0 ha hb hc hd
    hr_da hr_z hr_1 hr_zbc
  have hrhs_int := bailey_two_psi_two_rhs_int hq0 hq1 ha0 hb0 hc0 hd0 hz0 ha hc haz habzd
    hr_da hr_z hr_1 hr_zbc
  rw [← hlhs_int, hint_eq, hrhs_int]
  refine congrArg (· * twoPsiTwo (a * b * z / d) a (a * z) c q (d / a)) ?_
  dsimp only [K3, K2]
  have hne1 : qPochhammerInf (q / b) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hqb)
  have hne2 : qPochhammerInf (c * d / (a * b * z)) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hcdabz)
  have hne3 : qPochhammerInf (d * q / (a * b * z)) q ≠ 0 := by
    have h1 : d * q / (a * b * z) = q / (a * b * z / d) := by field_simp [ha0, hb0, hd0, hz0]
    rw [h1]
    exact MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1
      (mul_pow_ne_one_of_not_zpow hqne (not_mem_zpow_div_left hqne habzd0 habzd))
  have hne4 : qPochhammerInf (c / b) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hcb
  have hne5 : qPochhammerInf d q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hd_np)
  have hne6 : qPochhammerInf z q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_neg_zpow hqne hz_np)
  rw [div_div_div_eq]
  ring

/-! ### Helper lemmas for `choi_bilateral` (row 7.9.20) -/

private lemma exists_pos_lb_one_sub_zpow {q β : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hβ0 : β ≠ 0) (hβ : ∀ m : ℤ, β ≠ q ^ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, c ≤ ‖1 - β * q ^ j‖ := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ‖β‖ * ‖q‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul ‖β‖
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht1) (1 / 2) (by norm_num)
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ (‖β‖)⁻¹ * ‖q‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul (‖β‖)⁻¹
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (1 / 2) (by norm_num)
  let S : Finset ℤ := Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)
  let vals : Finset ℝ := S.image (fun j ↦ ‖1 - β * q ^ j‖) ∪ {1 / 2}
  have hne : vals.Nonempty := ⟨1 / 2, by simp [vals]⟩
  refine ⟨vals.min' hne, ?_, fun j ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro v hv
    simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
    rcases hv with ⟨k, _, rfl⟩ | rfl
    · exact norm_pos_iff.mpr (one_sub_mul_zpow_ne_zero hqne hβ k)
    · norm_num
  · by_cases hj1 : (N₁ : ℤ) ≤ j
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      have hkN : N₁ ≤ k := by omega
      have hd := hN₁ k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      have hge : 1 / 2 ≤ ‖1 - β * q ^ j‖ := by
        rw [hk]
        have htri := norm_sub_norm_le (1 : ℂ) (β * q ^ (k : ℤ))
        rw [norm_one, norm_mul, norm_zpow, zpow_natCast] at htri
        linarith
      exact le_trans (Finset.min'_le vals (1 / 2) (by simp [vals])) hge
    · by_cases hj2 : j ≤ -(N₂ : ℤ)
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
        have hkN : N₂ ≤ k := by omega
        have hj_eq : j = -(k : ℤ) := by omega
        have hd := hN₂ k hkN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
        have h2le : 2 ≤ ‖β‖ * ‖q‖ ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have hqp : 0 < ‖q‖ ^ k := pow_pos hq0 k
          rw [← div_eq_mul_inv, le_div_iff₀ hqp]
          have hinv : ‖q‖ ^ k < ‖β‖ / 2 := by
            rw [inv_mul_eq_div, div_lt_iff₀ hβ_pos] at hd
            linarith
          linarith
        have hge : 1 / 2 ≤ ‖1 - β * q ^ j‖ := by
          rw [hj_eq]
          have htri := norm_sub_norm_le (β * q ^ (-(k : ℤ))) (1 : ℂ)
          rw [norm_sub_rev, norm_one, norm_mul, norm_zpow] at htri
          linarith
        exact le_trans (Finset.min'_le vals (1 / 2) (by simp [vals])) hge
      · have hjS : j ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.min'_le vals _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hjS))

private lemma qPochhammerZ_div_shift_one {q α : ℂ} (hq0 : q ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) (n : ℤ) :
    qPochhammerZ α q n / qPochhammerZ (α * q) q n = (1 - α) / (1 - α * q ^ n) := by
  have hαq : ∀ m : ℤ, α * q ≠ q ^ m := fun m hm ↦ by
    have h := not_mem_zpow_mul_zpow hq0 hα 1 m
    rw [zpow_one] at h; exact h hm
  have hden : 1 - α * q ^ n ≠ 0 := one_sub_mul_zpow_ne_zero hq0 hα n
  have hdenP : qPochhammerZ (α * q) q n ≠ 0 := qPochhammerZ_ne_zero hq0 hαq n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast]
    have h1 := MockTheta.BaileyChain.qPochhammer_succ_left α q k
    have h2 := MockTheta.BaileyChain.qPochhammer_succ_right α q k
    rw [qPochhammerZ_natCast] at hdenP
    rw [zpow_natCast] at hden
    rw [div_eq_div_iff hdenP hden]
    linear_combination -h2 + h1
  · push_neg at hn
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hn_eq : n = -(k : ℤ) := by omega
    subst hn_eq
    have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    unfold qPochhammerZ
    rw [if_neg hneg, if_neg hneg]
    simp only [neg_neg, Int.toNat_natCast]
    have h1 : qPochhammer (α * q ^ (-(k : ℤ))) q (k + 1) =
        (1 - α * q ^ (-(k : ℤ))) * qPochhammer (α * q * q ^ (-(k : ℤ))) q k := by
      rw [MockTheta.BaileyChain.qPochhammer_succ_left]
      congr 2; ring
    have h2 : qPochhammer (α * q ^ (-(k : ℤ))) q (k + 1) =
        qPochhammer (α * q ^ (-(k : ℤ))) q k * (1 - α) := by
      rw [MockTheta.BaileyChain.qPochhammer_succ_right]
      congr 2
      rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
    have hp1 : qPochhammer (α * q ^ (-(k : ℤ))) q k ≠ 0 :=
      qPochhammer_shift_ne_zero hq0 hα (-(k : ℤ)) k
    have hp2 : qPochhammer (α * q * q ^ (-(k : ℤ))) q k ≠ 0 :=
      qPochhammer_shift_ne_zero hq0 hαq (-(k : ℤ)) k
    rw [inv_div_inv, div_eq_div_iff hp1 hden]
    linear_combination h2 - h1

private lemma tpow_qPochhammer_inv_eq {q : ℂ} {t : ℂ} (ht : t ≠ 0) (k : ℕ) :
    t ^ k * qPochhammer t⁻¹ q k = ∏ i ∈ Finset.range k, (t - q ^ i) := by
  rw [qPochhammer, show t ^ k = ∏ _i ∈ Finset.range k, t by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [ht]

private lemma nat_tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
    have h2 : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd)
    have h3 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    have h4 : m + 1 + 1 = m + 2 := by omega
    rw [Nat.add_sub_cancel, h4]
    omega

private lemma tendsto_finset_range_prod {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} (k : ℕ)
    (hf : ∀ i < k, Filter.Tendsto (fun j ↦ f j i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun j ↦ ∏ i ∈ Finset.range k, f j i) Filter.atTop
      (nhds (∏ i ∈ Finset.range k, g i)) := by
  induction k with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))).mul (hf k (Nat.lt_succ_self k))

private lemma prod_neg_pow_eq (q : ℂ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (-q ^ i) = (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.add_sub_cancel, nat_tri_succ k, pow_add, pow_succ]
    ring

private lemma qPochhammer_tau_q_inv_bdd {q : ℂ} (hq1 : ‖q‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k : ℕ,
      ‖(qPochhammer ((t : ℂ) * q) q k)⁻¹‖ ≤ M := by
  let ρc : ℂ := ((‖q‖ : ℝ) : ℂ)
  have hρ1 : ‖ρc‖ < 1 := by
    dsimp only [ρc]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]; exact hq1
  obtain ⟨M, hM, hMb⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hρ1
  refine ⟨M, hM, fun t ht0 ht1 k ↦ ?_⟩
  have hle : ‖qPochhammer ρc ρc k‖ ≤ ‖qPochhammer ((t : ℂ) * q) q k‖ := by
    simp only [qPochhammer, norm_prod]
    gcongr with i hi
    have hρi : ‖1 - ρc * ρc ^ i‖ = 1 - ‖q‖ ^ (i + 1) := by
      have h1 : 1 - ρc * ρc ^ i = ((1 - ‖q‖ ^ (i + 1) : ℝ) : ℂ) := by
        dsimp only [ρc]; push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_of_nonneg]
      have hle1 : ‖q‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      linarith
    rw [hρi]
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * q * q ^ i)
    rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow] at htri
    have hbound : t * ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ ^ (i + 1) := by
      rw [pow_succ', mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg q) (pow_nonneg (norm_nonneg q) i)) ht1
    linarith
  have hpos : 0 < ‖qPochhammer ρc ρc k‖ :=
    norm_pos_iff.mpr (MockTheta.BaileyChain.qPochhammer_self_ne_zero hρ1 k)
  rw [norm_inv]
  have hinv_le : ‖qPochhammer ((t : ℂ) * q) q k‖⁻¹ ≤ ‖qPochhammer ρc ρc k‖⁻¹ :=
    inv_anti₀ hpos hle
  have hMb' := hMb k
  rw [norm_inv] at hMb'
  exact le_trans hinv_le hMb'

private lemma choi_neg_term {q α : ℂ} (hqne : q ≠ 0) (hα0 : α ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    q ^ ((-(k : ℤ)) ^ 2) /
        (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) =
      q ^ k * qPochhammer α q k * qPochhammer α⁻¹ q k := by
  have hαq0 : α * q ≠ 0 := mul_ne_zero hα0 hqne
  have hqα0 : q / α ≠ 0 := div_ne_zero hqne hα0
  have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
  unfold qPochhammerZ
  simp only [hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]
  rw [← mul_inv, div_inv_eq_mul, qPochhammer_neg_shift_nat hqne hαq0 k,
    qPochhammer_neg_shift_nat hqne hqα0 k]
  have h1 : q / (α * q) = α⁻¹ := by field_simp [hqne, hα0]
  have h2 : q / (q / α) = α := by field_simp [hqne, hα0]
  rw [h1, h2]
  have hprod_a : (-(q / α)) ^ k * (-(α * q)) ^ k = q ^ (2 * k) := by
    rw [← mul_pow, pow_mul]
    congr 1; field_simp [hα0]
  have hqexp : q ^ ((-(k : ℤ)) ^ 2) * q ^ (2 * k) *
      (q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ))) = q ^ k := by
    rw [← zpow_natCast q (2 * k), ← zpow_add₀ hqne, ← zpow_add₀ hqne, ← zpow_add₀ hqne,
      ← zpow_natCast q k]
    congr 1
    have hdiv : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have h2k : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      have : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hdiv
      exact_mod_cast this
    have hsq : (-(k : ℤ)) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
    have h2kn : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
    linarith
  calc q ^ ((-(k : ℤ)) ^ 2) *
        ((-(α * q)) ^ k * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * qPochhammer α⁻¹ q k *
          ((-(q / α)) ^ k * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * qPochhammer α q k))
      = (q ^ ((-(k : ℤ)) ^ 2) * ((-(q / α)) ^ k * (-(α * q)) ^ k) *
          (q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)))) *
          qPochhammer α q k * qPochhammer α⁻¹ q k := by ring
    _ = q ^ k * qPochhammer α q k * qPochhammer α⁻¹ q k := by rw [hprod_a, hqexp]

private lemma choi_tau_pow_bound {q : ℂ} (hq1 : ‖q‖ < 1) {τ₀ : ℝ} (hτ₀_pos : 0 < τ₀)
    (hτ₀_le : τ₀ ≤ 1 / 4) :
    ∃ K₁ : ℕ, ∀ (t : ℝ), 0 < t → t ≤ τ₀ → ∀ k : ℕ,
      ‖((t : ℝ) : ℂ) ^ k * qPochhammer ((t : ℝ) : ℂ)⁻¹ q k‖ ≤
        (1 / τ₀) ^ K₁ * (2 * τ₀) ^ k := by
  obtain ⟨K₁, hK₁⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1))
      τ₀ hτ₀_pos
  refine ⟨K₁, fun t ht_pos ht_le k ↦ ?_⟩
  rw [tpow_qPochhammer_inv_eq (Complex.ofReal_ne_zero.mpr ht_pos.ne') k, norm_prod]
  have hfac : ∀ i ∈ Finset.range k,
      ‖((t : ℝ) : ℂ) - q ^ i‖ ≤ (if i < K₁ then (1 / τ₀) else 1) * (2 * τ₀) := by
    intro i _
    have htri : ‖((t : ℝ) : ℂ) - q ^ i‖ ≤ t + ‖q‖ ^ i := by
      calc ‖((t : ℝ) : ℂ) - q ^ i‖
          ≤ ‖((t : ℝ) : ℂ)‖ + ‖q ^ i‖ := norm_sub_le _ _
        _ = t + ‖q‖ ^ i := by
            rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_pow]
    by_cases hi : i < K₁
    · simp only [hi, ↓reduceIte]
      have h1 : (1 / τ₀) * (2 * τ₀) = 2 := by field_simp [hτ₀_pos.ne']
      rw [h1]
      have hle1 : ‖q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      linarith
    · simp only [hi, ↓reduceIte, one_mul]
      have hd := hK₁ i (not_lt.mp hi)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) i)] at hd
      linarith
  calc ∏ i ∈ Finset.range k, ‖((t : ℝ) : ℂ) - q ^ i‖
      ≤ ∏ i ∈ Finset.range k, ((if i < K₁ then (1 / τ₀) else 1) * (2 * τ₀)) := by
        gcongr with i hi; exact hfac i hi
    _ = (∏ i ∈ Finset.range k, (if i < K₁ then (1 / τ₀) else 1)) * (2 * τ₀) ^ k := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ (1 / τ₀) ^ K₁ * (2 * τ₀) ^ k := by
        gcongr
        have hge1 : 1 ≤ 1 / τ₀ := (one_le_div hτ₀_pos).mpr (by linarith)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hcard : (Finset.filter (· < K₁) (Finset.range k)).card ≤ K₁ := by
          have hsub : Finset.filter (· < K₁) (Finset.range k) ⊆ Finset.range K₁ :=
            fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          simpa [Finset.card_range] using Finset.card_le_card hsub
        exact pow_le_pow_right₀ hge1 hcard

private lemma choi_neg_L_sq {q tc : ℂ} (hqne : q ≠ 0) (htc0 : tc ≠ 0)
    (htc_inv_nz : ∀ m : ℤ, tc⁻¹ ≠ q ^ m) (k : ℕ) :
    (qPochhammerZ tc⁻¹ q (-(k : ℤ))) ^ 2 * (q * tc ^ 2) ^ (-(k : ℤ)) =
      q ^ ((-(k : ℤ)) ^ 2) / (qPochhammer (tc * q) q k) ^ 2 := by
  have hqneg_t := qPochhammerZ_neg_eq hqne (inv_ne_zero htc0) htc_inv_nz (k : ℤ)
  rw [qPochhammerZ_natCast] at hqneg_t
  have hqt_eq : q / tc⁻¹ = tc * q := by field_simp [htc0]
  rw [hqt_eq] at hqneg_t
  rw [hqneg_t, div_pow, mul_pow, mul_zpow]
  have h1 : ((-tc⁻¹) ^ (-(k : ℤ))) ^ 2 * (tc ^ 2) ^ (-(k : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, zpow_neg, zpow_natCast, ← pow_mul]
    have hsign : (-tc⁻¹) ^ (k * 2) = (tc ^ (2 * k))⁻¹ := by
      rw [mul_comm k 2, pow_mul, neg_sq, inv_pow, inv_pow, ← pow_mul]
    rw [hsign, inv_inv, mul_inv_cancel₀ (pow_ne_zero _ htc0)]
  have h2 : (q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2)) ^ 2 * q ^ (-(k : ℤ)) = q ^ ((-(k : ℤ)) ^ 2) := by
    rw [← zpow_natCast (q ^ _) 2, ← zpow_mul, ← zpow_add₀ hqne]
    congr 1
    have hdiv : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have h2k : ((k : ℤ) * ((k : ℤ) + 1) / 2) * 2 = (k : ℤ) * ((k : ℤ) + 1) := by
      have : (k * (k + 1) / 2) * 2 = k * (k + 1) := Nat.div_mul_cancel hdiv
      exact_mod_cast this
    have hsq : (-(k : ℤ)) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
    have hexp : (k : ℤ) * ((k : ℤ) + 1) = (k : ℤ) * (k : ℤ) + (k : ℤ) := by ring
    simp only [Nat.cast_ofNat]
    linarith
  calc ((-tc⁻¹) ^ (-(k : ℤ))) ^ 2 * (q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2)) ^ 2 /
        qPochhammer (tc * q) q k ^ 2 * (q ^ (-(k : ℤ)) * (tc ^ 2) ^ (-(k : ℤ)))
      = (((-tc⁻¹) ^ (-(k : ℤ))) ^ 2 * (tc ^ 2) ^ (-(k : ℤ))) *
          ((q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2)) ^ 2 * q ^ (-(k : ℤ))) /
          qPochhammer (tc * q) q k ^ 2 := by ring
    _ = _ := by rw [h1, h2, one_mul]

private lemma choi_L_tendsto {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hα : ∀ m : ℤ, α ≠ q ^ m) {τ₀ : ℝ} (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ 1 / 4)
    {τ : ℕ → ℝ} (hτ_pos : ∀ j, 0 < τ j) (hτ_le : ∀ j, τ j ≤ τ₀)
    (hτ_tendsto : Filter.Tendsto τ Filter.atTop (nhds 0))
    (hτ_not_zpow : ∀ j (m : ℤ), ((τ j : ℝ) : ℂ) ≠ q ^ m) :
    Summable (fun n : ℤ ↦
      ‖q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)‖) ∧
    Filter.Tendsto
      (fun j ↦ ∑' n : ℤ,
        qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
          (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n) *
          (q * ((τ j : ℝ) : ℂ) ^ 2) ^ n)
      Filter.atTop
      (nhds (∑' n : ℤ, q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hαq : ∀ m : ℤ, α * q ≠ q ^ m := fun m hm ↦ by
    have h := not_mem_zpow_mul_zpow hqne hα 1 m
    rw [zpow_one] at h; exact h hm
  have hqα : ∀ m : ℤ, q / α ≠ q ^ m := not_mem_zpow_div_left hqne hα0 hα
  obtain ⟨K₁, hK₁⟩ := choi_tau_pow_bound hq1 hτ₀_pos hτ₀_le
  obtain ⟨M_τq, hM_τq, hMb_τq⟩ := qPochhammer_tau_q_inv_bdd hq1
  obtain ⟨M_αq, hM_αq, hMb_αq⟩ :=
    MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hαq)
  obtain ⟨M_qα, hM_qα, hMb_qα⟩ :=
    MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow hqne hqα)
  obtain ⟨M_α, hM_α, hMb_α⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd α hq1
  obtain ⟨M_αi, hM_αi, hMb_αi⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd α⁻¹ hq1
  let L : ℕ → ℤ → ℂ := fun j n ↦
    qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
      (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n) * (q * ((τ j : ℝ) : ℂ) ^ 2) ^ n
  let L_lim : ℤ → ℂ := fun n ↦
    q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)
  let bL : ℤ → ℝ := fun n ↦
    if 0 ≤ n then ((1 / τ₀) ^ K₁) ^ 2 * M_αq * M_qα * (4 * τ₀ ^ 2 * ‖q‖) ^ n.toNat
    else M_τq ^ 2 * M_α * M_αi * ‖q‖ ^ (-n).toNat
  have hbL_sum : Summable bL := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have h1 : (fun k : ℕ ↦ bL (k : ℤ)) =
          fun k : ℕ ↦ ((1 / τ₀) ^ K₁) ^ 2 * M_αq * M_qα * (4 * τ₀ ^ 2 * ‖q‖) ^ k := by
        funext k; simp [bL]
      rw [h1]
      refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
      nlinarith
    · refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [bL]; split_ifs <;> positivity)
        (fun k ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left
          (max (((1 / τ₀) ^ K₁) ^ 2 * M_αq * M_qα) (M_τq ^ 2 * M_α * M_αi)))
      cases k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, bL, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero,
          mul_one]
        exact le_max_left _ _
      | succ k =>
        have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
        simp only [bL, if_neg hneg, neg_neg, Int.toNat_natCast]
        gcongr; exact le_max_right _ _
  have hpow_lim : ∀ k : ℕ,
      Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k)
        Filter.atTop (nhds ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2))) := by
    intro k
    have hrew : (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) =
        fun j : ℕ ↦ ∏ i ∈ Finset.range k, (((τ j : ℝ) : ℂ) - q ^ i) :=
      funext fun j ↦ tpow_qPochhammer_inv_eq (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne') k
    rw [hrew, ← prod_neg_pow_eq q k]
    refine tendsto_finset_range_prod k fun i _ ↦ ?_
    have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
    simpa using htc0.sub tendsto_const_nhds
  have hL_lim : ∀ n : ℤ, Filter.Tendsto (fun j ↦ L j n) Filter.atTop (nhds (L_lim n)) := by
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hrew : ∀ j, L j (k : ℤ) =
          (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) ^ 2 *
            (q ^ k / (qPochhammer (α * q) q k * qPochhammer (q / α) q k)) := by
        intro j
        dsimp only [L]
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast,
          mul_pow, ← pow_mul]
        ring
      simp_rw [hrew]
      have hval : ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2)) ^ 2 *
          (q ^ k / (qPochhammer (α * q) q k * qPochhammer (q / α) q k)) = L_lim (k : ℤ) := by
        dsimp only [L_lim]
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, mul_pow, ← pow_mul, ← pow_mul]
        have hsign : (-1 : ℂ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
        have hexp : k * (k - 1) / 2 * 2 + k = k ^ 2 := by
          have hdiv : 2 ∣ k * (k - 1) := by
            cases k with
            | zero => simp
            | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
          have h2 : k * (k - 1) / 2 * 2 = k * (k - 1) := Nat.div_mul_cancel hdiv
          rw [h2]
          cases k with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
        have hqpow : q ^ (k * (k - 1) / 2 * 2) * q ^ k = q ^ ((k : ℤ) ^ 2) := by
          rw [← pow_add, hexp, ← zpow_natCast]; norm_cast
        rw [hsign, one_mul, mul_div_assoc', hqpow]
      rw [← hval]
      exact ((hpow_lim k).pow 2).mul_const _
    · push Not at hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hn_eq : n = -(k : ℤ) := by omega
      subst hn_eq
      have hrew : ∀ j, L j (-(k : ℤ)) =
          L_lim (-(k : ℤ)) / (qPochhammer (((τ j : ℝ) : ℂ) * q) q k) ^ 2 := by
        intro j
        have hsq := choi_neg_L_sq hqne (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne')
          (not_mem_zpow_inv hqne (hτ_not_zpow j)) k
        dsimp only [L, L_lim]
        calc qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) *
              qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) /
              (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) *
              (q * ((τ j : ℝ) : ℂ) ^ 2) ^ (-(k : ℤ))
            = (qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) ^ 2 *
                (q * ((τ j : ℝ) : ℂ) ^ 2) ^ (-(k : ℤ))) /
                (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) := by ring
          _ = q ^ ((-(k : ℤ)) ^ 2) / qPochhammer (((τ j : ℝ) : ℂ) * q) q k ^ 2 /
                (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) := by
              rw [hsq]
          _ = _ := by ring
      simp_rw [hrew]
      have hqt_lim : Filter.Tendsto (fun j : ℕ ↦ qPochhammer (((τ j : ℝ) : ℂ) * q) q k)
          Filter.atTop (nhds 1) := by
        have hcont : Continuous (fun w : ℂ ↦ qPochhammer w q k) := by
          unfold qPochhammer; fun_prop
        have ht0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) * q) Filter.atTop (nhds 0) := by
          have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
          simpa using htc0.mul_const q
        simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammer_zero_left] using
          (hcont.tendsto 0).comp ht0
      have hdiv_lim : Filter.Tendsto
          (fun j ↦ L_lim (-(k : ℤ)) / qPochhammer (((τ j : ℝ) : ℂ) * q) q k ^ 2)
          Filter.atTop (nhds (L_lim (-(k : ℤ)) / (1 ^ 2))) :=
        (tendsto_const_nhds (x := L_lim (-(k : ℤ)))).div (hqt_lim.pow 2) (by norm_num)
      simpa only [one_pow, div_one] using hdiv_lim
  have hL_bound : ∀ (j : ℕ) (n : ℤ), ‖L j n‖ ≤ bL n := by
    intro j n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [bL, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      have hrew : L j (k : ℤ) =
          (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) ^ 2 *
            (q ^ k * (qPochhammer (α * q) q k)⁻¹ * (qPochhammer (q / α) q k)⁻¹) := by
        dsimp only [L]
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast,
          mul_pow, ← pow_mul]
        ring
      have hn2 : ‖q ^ k * (qPochhammer (α * q) q k)⁻¹ * (qPochhammer (q / α) q k)⁻¹‖ =
          ‖q‖ ^ k * ‖(qPochhammer (α * q) q k)⁻¹‖ * ‖(qPochhammer (q / α) q k)⁻¹‖ := by
        rw [norm_mul, norm_mul, norm_pow]
      rw [hrew, norm_mul, norm_pow, hn2]
      have h1 := hK₁ (τ j) (hτ_pos j) (hτ_le j) k
      have h2 := hMb_αq k
      have h3 := hMb_qα k
      have h2sq : ((2 * τ₀) ^ k) ^ 2 = (4 * τ₀ ^ 2) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; congr 1; ring
      calc ‖((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k‖ ^ 2 *
            (‖q‖ ^ k * ‖(qPochhammer (α * q) q k)⁻¹‖ * ‖(qPochhammer (q / α) q k)⁻¹‖)
          ≤ ((1 / τ₀) ^ K₁ * (2 * τ₀) ^ k) ^ 2 * (‖q‖ ^ k * M_αq * M_qα) := by gcongr
        _ = ((1 / τ₀) ^ K₁) ^ 2 * M_αq * M_qα * (4 * τ₀ ^ 2 * ‖q‖) ^ k := by
            rw [mul_pow, h2sq, mul_pow]; ring
    · push Not at hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hn_eq : n = -(k : ℤ) := by omega
      have hk1 : 1 ≤ k := by omega
      subst hn_eq
      have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      simp only [bL, if_neg hneg, neg_neg, Int.toNat_natCast]
      have hsq := choi_neg_L_sq hqne (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne')
        (not_mem_zpow_inv hqne (hτ_not_zpow j)) k
      have hrew : L j (-(k : ℤ)) =
          (q ^ k * qPochhammer α q k * qPochhammer α⁻¹ q k) *
            ((qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹) ^ 2 := by
        dsimp only [L]
        rw [← choi_neg_term hqne hα0 k hk1]
        calc qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) *
              qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) /
              (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) *
              (q * ((τ j : ℝ) : ℂ) ^ 2) ^ (-(k : ℤ))
            = (qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q (-(k : ℤ)) ^ 2 *
                (q * ((τ j : ℝ) : ℂ) ^ 2) ^ (-(k : ℤ))) /
                (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) := by ring
          _ = q ^ ((-(k : ℤ)) ^ 2) / qPochhammer (((τ j : ℝ) : ℂ) * q) q k ^ 2 /
                (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) := by
              rw [hsq]
          _ = _ := by rw [inv_pow]; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 := hMb_α k
      have h2 := hMb_αi k
      have h3 := hMb_τq (τ j) (hτ_pos j).le (le_trans (hτ_le j) (by linarith)) k
      calc ‖q‖ ^ k * ‖qPochhammer α q k‖ * ‖qPochhammer α⁻¹ q k‖ *
            ‖(qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹‖ ^ 2
          ≤ ‖q‖ ^ k * M_α * M_αi * M_τq ^ 2 := by gcongr
        _ = M_τq ^ 2 * M_α * M_αi * ‖q‖ ^ k := by ring
  refine ⟨?_, tendsto_tsum_of_dominated_convergence hbL_sum hL_lim (Filter.Eventually.of_forall hL_bound)⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbL_sum
  exact le_of_tendsto (hL_lim n).norm (Filter.Eventually.of_forall fun j ↦ hL_bound j n)

private lemma choi_R_neg_rew {q α tc : ℂ} (hqne : q ≠ 0) (hα : ∀ m : ℤ, α ≠ q ^ m)
    (htc0 : tc ≠ 0) (htc_inv_nz : ∀ m : ℤ, tc⁻¹ ≠ q ^ m) (k : ℕ) (hk1 : 1 ≤ k) :
    qPochhammerZ α q (-(k : ℤ)) * qPochhammerZ tc⁻¹ q (-(k : ℤ)) /
        (qPochhammerZ (q * tc) q (-(k : ℤ)) * qPochhammerZ (α * q) q (-(k : ℤ))) *
        (q * tc / α) ^ (-(k : ℤ)) =
      (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * α ^ k * ((1 - α) / (1 - α * q ^ (-(k : ℤ)))) *
        (qPochhammer (tc * q) q k)⁻¹ *
        ∏ i ∈ Finset.range k, (1 - tc * q ^ (-(i : ℤ))) := by
  have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
  have hratio := qPochhammerZ_div_shift_one hqne hα (-(k : ℤ))
  have hqneg_t := qPochhammerZ_neg_eq hqne (inv_ne_zero htc0) htc_inv_nz (k : ℤ)
  rw [qPochhammerZ_natCast] at hqneg_t
  have hqt_eq : q / tc⁻¹ = tc * q := by field_simp [htc0]
  rw [hqt_eq] at hqneg_t
  have hinv_qt : (qPochhammerZ (q * tc) q (-(k : ℤ)))⁻¹ =
      ∏ i ∈ Finset.range k, (1 - tc * q ^ (-(i : ℤ))) := by
    unfold qPochhammerZ
    simp only [hneg, ↓reduceIte, inv_inv, neg_neg, Int.toNat_natCast, qPochhammer]
    rw [← Finset.prod_range_reflect (fun i ↦ 1 - tc * q ^ (-(i : ℤ))) k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    congr 1
    rw [show q * tc * q ^ (-(k : ℤ)) * q ^ i = tc * (q ^ (1 : ℤ) * q ^ (-(k : ℤ)) * q ^ (i : ℤ))
      by rw [zpow_one, zpow_natCast]; ring, ← zpow_add₀ hqne, ← zpow_add₀ hqne]
    congr 2; omega
  have hpow_comb : (-tc⁻¹) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) *
      (q * tc / α) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * α ^ k := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow, mul_pow, inv_div,
      show (-tc⁻¹) ^ k = (-1 : ℂ) ^ k * (tc ^ k)⁻¹ by
        rw [show -tc⁻¹ = (-1 : ℂ) * tc⁻¹ by ring, mul_pow, inv_pow],
      mul_inv, inv_inv]
    have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      rw [← inv_pow]; congr 1; norm_num
    have hq_exp : q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) * (q ^ k)⁻¹ = q ^ (k * (k - 1) / 2) := by
      rw [← zpow_natCast q k, ← zpow_neg, ← zpow_add₀ hqne, ← zpow_natCast q (k * (k - 1) / 2)]
      congr 1
      have hdiv1 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have hdiv2 : 2 ∣ k * (k - 1) := by
        cases k with
        | zero => simp
        | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      have h1 : (2 : ℤ) * ((k : ℤ) * ((k : ℤ) + 1) / 2) = (k : ℤ) * ((k : ℤ) + 1) := by
        have : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hdiv1
        exact_mod_cast this
      have h2 : (2 : ℤ) * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
        have : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdiv2
        have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [← hsub]; exact_mod_cast this
      linarith
    rw [hsign]
    calc (-1 : ℂ) ^ k * tc ^ k * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) *
          (α ^ k / (q ^ k * tc ^ k))
        = (-1 : ℂ) ^ k * (q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) * (q ^ k)⁻¹) * α ^ k *
            (tc ^ k * (tc ^ k)⁻¹) := by ring
      _ = _ := by rw [hq_exp, mul_inv_cancel₀ (pow_ne_zero k htc0), mul_one]
  calc qPochhammerZ α q (-(k : ℤ)) * qPochhammerZ tc⁻¹ q (-(k : ℤ)) /
        (qPochhammerZ (q * tc) q (-(k : ℤ)) * qPochhammerZ (α * q) q (-(k : ℤ))) *
        (q * tc / α) ^ (-(k : ℤ))
      = (qPochhammerZ α q (-(k : ℤ)) / qPochhammerZ (α * q) q (-(k : ℤ))) *
          qPochhammerZ tc⁻¹ q (-(k : ℤ)) * (q * tc / α) ^ (-(k : ℤ)) *
          (qPochhammerZ (q * tc) q (-(k : ℤ)))⁻¹ := by ring
    _ = ((1 - α) / (1 - α * q ^ (-(k : ℤ)))) *
          ((-tc⁻¹) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) / qPochhammer (tc * q) q k) *
          (q * tc / α) ^ (-(k : ℤ)) *
          ∏ i ∈ Finset.range k, (1 - tc * q ^ (-(i : ℤ))) := by
        rw [hratio, hqneg_t, hinv_qt]
    _ = ((-tc⁻¹) ^ (-(k : ℤ)) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) * (q * tc / α) ^ (-(k : ℤ))) *
          ((1 - α) / (1 - α * q ^ (-(k : ℤ)))) * (qPochhammer (tc * q) q k)⁻¹ *
          ∏ i ∈ Finset.range k, (1 - tc * q ^ (-(i : ℤ))) := by ring
    _ = _ := by rw [hpow_comb]

private lemma choi_R_tendsto {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hα : ∀ m : ℤ, α ≠ q ^ m) {τ₀ : ℝ} (hτ₀_pos : 0 < τ₀)
    (hτ₀_le_quarter : τ₀ ≤ 1 / 4) (hτ₀_le_a1 : τ₀ ≤ 1 / (4 * (‖α‖ + 1)))
    (hτ₀_le_a2 : τ₀ ≤ ‖α‖ / 4)
    {τ : ℕ → ℝ} (hτ_pos : ∀ j, 0 < τ j) (hτ_le : ∀ j, τ j ≤ τ₀)
    (hτ_tendsto : Filter.Tendsto τ Filter.atTop (nhds 0))
    (hτ_not_zpow : ∀ j (m : ℤ), ((τ j : ℝ) : ℂ) ≠ q ^ m) :
    Summable (fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)‖) ∧
    Filter.Tendsto
      (fun j ↦ ∑' n : ℤ,
        qPochhammerZ α q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
          (qPochhammerZ (q * ((τ j : ℝ) : ℂ)) q n * qPochhammerZ (α * q) q n) *
          (q * ((τ j : ℝ) : ℂ) / α) ^ n)
      Filter.atTop
      (nhds ((1 - α) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  obtain ⟨K₁, hK₁⟩ := choi_tau_pow_bound hq1 hτ₀_pos hτ₀_le_quarter
  obtain ⟨M_τq, hM_τq, hMb_τq⟩ := qPochhammer_tau_q_inv_bdd hq1
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := exists_pos_lb_one_sub_zpow hq0 hq1 hα0 hα
  obtain ⟨K₂, hK₂⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1))
      (‖α‖ / 2) (by positivity)
  let R : ℕ → ℤ → ℂ := fun j n ↦
    qPochhammerZ α q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
      (qPochhammerZ (q * ((τ j : ℝ) : ℂ)) q n * qPochhammerZ (α * q) q n) *
      (q * ((τ j : ℝ) : ℂ) / α) ^ n
  let R_lim : ℤ → ℂ := fun n ↦
    (1 - α) * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n))
  let C3 : ℝ := Real.exp (1 / (τ₀ * (1 - ‖q‖)))
  have hC3_pos : 0 < C3 := Real.exp_pos _
  let bR_neg_const : ℝ :=
    (M_τq * ‖1 - α‖ * C3) * max (2 / ‖α‖) (1 / c₀ * (1 / ‖q‖) ^ K₂)
  let bR : ℤ → ℝ := fun n ↦
    if 0 ≤ n then
      (1 / τ₀) ^ K₁ * M_τq * ‖1 - α‖ / c₀ * (2 * τ₀ * ‖q‖ / ‖α‖) ^ n.toNat
    else
      bR_neg_const * (τ₀ * ‖α‖ * ‖q‖) ^ (-n).toNat
  have hbR_sum : Summable bR := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have h1 : (fun k : ℕ ↦ bR (k : ℤ)) =
          fun k : ℕ ↦ (1 / τ₀) ^ K₁ * M_τq * ‖1 - α‖ / c₀ * (2 * τ₀ * ‖q‖ / ‖α‖) ^ k := by
        funext k; simp [bR]
      rw [h1]
      refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
      rw [div_lt_one hα_pos]; nlinarith
    · have hrat : τ₀ * ‖α‖ * ‖q‖ < 1 := by
        have h1 : τ₀ * ‖α‖ ≤ ‖α‖ / (4 * (‖α‖ + 1)) := by
          have := mul_le_mul_of_nonneg_right hτ₀_le_a1 (norm_nonneg α)
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
        have h2 : ‖α‖ / (4 * (‖α‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
      refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [bR]; split_ifs <;> positivity)
        (fun k ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hrat).mul_left
          (max ((1 / τ₀) ^ K₁ * M_τq * ‖1 - α‖ / c₀) bR_neg_const))
      cases k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, bR, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero,
          mul_one]
        exact le_max_left _ _
      | succ k =>
        have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
        simp only [bR, if_neg hneg, neg_neg, Int.toNat_natCast]
        gcongr; exact le_max_right _ _
  have hpow_lim : ∀ k : ℕ,
      Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k)
        Filter.atTop (nhds ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2))) := by
    intro k
    have hrew : (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) =
        fun j : ℕ ↦ ∏ i ∈ Finset.range k, (((τ j : ℝ) : ℂ) - q ^ i) :=
      funext fun j ↦ tpow_qPochhammer_inv_eq (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne') k
    rw [hrew, ← prod_neg_pow_eq q k]
    refine tendsto_finset_range_prod k fun i _ ↦ ?_
    have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
    simpa using htc0.sub tendsto_const_nhds
  have hR_lim : ∀ n : ℤ, Filter.Tendsto (fun j ↦ R j n) Filter.atTop (nhds (R_lim n)) := by
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hrew : ∀ j, R j (k : ℤ) =
          (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) *
            (qPochhammer (q * ((τ j : ℝ) : ℂ)) q k)⁻¹ *
            ((1 - α) / (1 - α * q ^ k) * (q / α) ^ k) := by
        intro j
        have hrat := qPochhammerZ_div_shift_one hqne hα (k : ℤ)
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, zpow_natCast] at hrat
        dsimp only [R]
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, qPochhammerZ_natCast,
          qPochhammerZ_natCast, zpow_natCast]
        calc qPochhammer α q k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k /
              (qPochhammer (q * ((τ j : ℝ) : ℂ)) q k * qPochhammer (α * q) q k) *
              (q * ((τ j : ℝ) : ℂ) / α) ^ k
            = (qPochhammer α q k / qPochhammer (α * q) q k) *
                (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) *
                (qPochhammer (q * ((τ j : ℝ) : ℂ)) q k)⁻¹ * (q / α) ^ k := by
              rw [show q * ((τ j : ℝ) : ℂ) / α = ((τ j : ℝ) : ℂ) * (q / α) by ring, mul_pow]
              ring
          _ = _ := by rw [hrat]; ring
      simp_rw [hrew]
      have hqt_lim : Filter.Tendsto (fun j : ℕ ↦ (qPochhammer (q * ((τ j : ℝ) : ℂ)) q k)⁻¹)
          Filter.atTop (nhds 1) := by
        have hcont : Continuous (fun w : ℂ ↦ qPochhammer w q k) := by unfold qPochhammer; fun_prop
        have ht0 : Filter.Tendsto (fun j : ℕ ↦ q * ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
          have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
          simpa using htc0.const_mul q
        have h1 : Filter.Tendsto (fun j : ℕ ↦ qPochhammer (q * ((τ j : ℝ) : ℂ)) q k)
            Filter.atTop (nhds 1) := by
          simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammer_zero_left] using
            (hcont.tendsto 0).comp ht0
        simpa using h1.inv₀ one_ne_zero
      have hval : ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2)) * 1 *
          ((1 - α) / (1 - α * q ^ k) * (q / α) ^ k) = R_lim (k : ℤ) := by
        dsimp only [R_lim]
        rw [zpow_natCast, zpow_neg, zpow_natCast, div_pow]
        have hexp : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
          rw [← nat_tri_succ k, mul_comm]
        have hqpow : q ^ (k * (k - 1) / 2) * q ^ k = q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) := by
          rw [← pow_add, hexp, ← zpow_natCast]
          have hcast : ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) / 2 := by norm_cast
          rw [hcast]
        calc (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * 1 * ((1 - α) / (1 - α * q ^ k) * (q ^ k / α ^ k))
            = (1 - α) * ((-1 : ℂ) ^ k * (q ^ (k * (k - 1) / 2) * q ^ k) * (α ^ k)⁻¹ /
                (1 - α * q ^ k)) := by ring
          _ = _ := by rw [hqpow, zpow_natCast]
      rw [← hval]
      exact ((hpow_lim k).mul hqt_lim).mul_const _
    · push Not at hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hn_eq : n = -(k : ℤ) := by omega
      have hk1 : 1 ≤ k := by omega
      subst hn_eq
      dsimp only [R]
      simp_rw [fun j ↦ choi_R_neg_rew hqne hα (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne')
        (not_mem_zpow_inv hqne (hτ_not_zpow j)) k hk1]
      have hqt_lim : Filter.Tendsto (fun j : ℕ ↦ (qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹)
          Filter.atTop (nhds 1) := by
        have hcont : Continuous (fun w : ℂ ↦ qPochhammer w q k) := by unfold qPochhammer; fun_prop
        have ht0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ) * q) Filter.atTop (nhds 0) := by
          have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
            simpa only [Function.comp_def, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
          simpa using htc0.mul_const q
        have h1 : Filter.Tendsto (fun j : ℕ ↦ qPochhammer (((τ j : ℝ) : ℂ) * q) q k)
            Filter.atTop (nhds 1) := by
          simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammer_zero_left] using
            (hcont.tendsto 0).comp ht0
        simpa using h1.inv₀ one_ne_zero
      have hprod_lim : Filter.Tendsto
          (fun j : ℕ ↦ ∏ i ∈ Finset.range k, (1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))))
          Filter.atTop (nhds 1) := by
        have h1 : (1 : ℂ) = ∏ _i ∈ Finset.range k, (1 : ℂ) := by simp
        rw [h1]
        refine tendsto_finset_range_prod k fun i _ ↦ ?_
        have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
        simpa using tendsto_const_nhds.sub (htc0.mul_const (q ^ (-(i : ℤ))))
      have hval : (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * α ^ k *
          ((1 - α) / (1 - α * q ^ (-(k : ℤ)))) * 1 * 1 = R_lim (-(k : ℤ)) := by
        dsimp only [R_lim]
        have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]; congr 1; norm_num
        have hqpow : q ^ (-(k : ℤ) * (-(k : ℤ) + 1) / 2) = q ^ (k * (k - 1) / 2) := by
          rw [← zpow_natCast]
          congr 1
          have h1 : -(k : ℤ) * (-(k : ℤ) + 1) = (k : ℤ) * ((k : ℤ) - 1) := by ring
          have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [h1, ← hsub]; norm_cast
        rw [hsign, hqpow, neg_neg, zpow_natCast]
        ring
      rw [← hval]
      exact (tendsto_const_nhds.mul hqt_lim).mul hprod_lim
  have hR_bound : ∀ (j : ℕ) (n : ℤ), ‖R j n‖ ≤ bR n := by
    intro j n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [bR, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      have hrew : R j (k : ℤ) =
          (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) *
            (qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹ *
            ((1 - α) / (1 - α * q ^ (k : ℤ)) * (q / α) ^ k) := by
        have hrat := qPochhammerZ_div_shift_one hqne hα (k : ℤ)
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast] at hrat
        dsimp only [R]
        rw [qPochhammerZ_natCast, qPochhammerZ_natCast, qPochhammerZ_natCast,
          qPochhammerZ_natCast, zpow_natCast, mul_comm q ((τ j : ℝ) : ℂ)]
        calc qPochhammer α q k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k /
              (qPochhammer (((τ j : ℝ) : ℂ) * q) q k * qPochhammer (α * q) q k) *
              (((τ j : ℝ) : ℂ) * q / α) ^ k
            = (qPochhammer α q k / qPochhammer (α * q) q k) *
                (((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k) *
                (qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹ * (q / α) ^ k := by
              rw [show ((τ j : ℝ) : ℂ) * q / α = ((τ j : ℝ) : ℂ) * (q / α) by ring, mul_pow]
              ring
          _ = _ := by rw [hrat]; ring
      have hn3 : ‖(1 - α) / (1 - α * q ^ (k : ℤ)) * (q / α) ^ k‖ =
          ‖1 - α‖ / ‖1 - α * q ^ (k : ℤ)‖ * (‖q‖ / ‖α‖) ^ k := by
        rw [norm_mul, norm_div, norm_pow, norm_div]
      rw [hrew, norm_mul, norm_mul, hn3]
      have h1 := hK₁ (τ j) (hτ_pos j) (hτ_le j) k
      have h2 := hMb_τq (τ j) (hτ_pos j).le (le_trans (hτ_le j) (by linarith)) k
      have h3 : ‖1 - α‖ / ‖1 - α * q ^ (k : ℤ)‖ ≤ ‖1 - α‖ / c₀ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos (hc₀_lb (k : ℤ))
      calc ‖((τ j : ℝ) : ℂ) ^ k * qPochhammer ((τ j : ℝ) : ℂ)⁻¹ q k‖ *
            ‖(qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹‖ *
            (‖1 - α‖ / ‖1 - α * q ^ (k : ℤ)‖ * (‖q‖ / ‖α‖) ^ k)
          ≤ ((1 / τ₀) ^ K₁ * (2 * τ₀) ^ k) * M_τq * (‖1 - α‖ / c₀ * (‖q‖ / ‖α‖) ^ k) := by gcongr
        _ = (1 / τ₀) ^ K₁ * M_τq * ‖1 - α‖ / c₀ * (2 * τ₀ * ‖q‖ / ‖α‖) ^ k := by
            rw [show 2 * τ₀ * ‖q‖ / ‖α‖ = (2 * τ₀) * (‖q‖ / ‖α‖) by ring, mul_pow]; ring
    · push Not at hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hn_eq : n = -(k : ℤ) := by omega
      have hk1 : 1 ≤ k := by omega
      subst hn_eq
      have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      simp only [bR, if_neg hneg, neg_neg, Int.toNat_natCast]
      dsimp only [R]
      rw [choi_R_neg_rew hqne hα (Complex.ofReal_ne_zero.mpr (hτ_pos j).ne')
        (not_mem_zpow_inv hqne (hτ_not_zpow j)) k hk1]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, norm_pow, norm_div, norm_prod]
      have hprod_bd : ∏ i ∈ Finset.range k, ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖ ≤
          C3 * τ₀ ^ k * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) := by
        have hstep1 : ∀ i ∈ Finset.range k,
            ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖ ≤
              (τ₀ * ‖q‖ ^ (-(i : ℤ))) * (1 + ‖q‖ ^ i / τ₀) := by
          intro i _
          have htri : ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖ ≤ 1 + τ₀ * ‖q‖ ^ (-(i : ℤ)) := by
            calc ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖
                ≤ ‖(1 : ℂ)‖ + ‖((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖ := norm_sub_le _ _
              _ = 1 + τ j * ‖q‖ ^ (-(i : ℤ)) := by
                  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hτ_pos j).le,
                    norm_zpow]
              _ ≤ 1 + τ₀ * ‖q‖ ^ (-(i : ℤ)) := by gcongr; exact hτ_le j
          have heq : (τ₀ * ‖q‖ ^ (-(i : ℤ))) * (1 + ‖q‖ ^ i / τ₀) =
              1 + τ₀ * ‖q‖ ^ (-(i : ℤ)) := by
            rw [mul_add, mul_one, mul_div_assoc', show τ₀ * ‖q‖ ^ (-(i : ℤ)) * ‖q‖ ^ i =
              τ₀ * (‖q‖ ^ (-(i : ℤ)) * ‖q‖ ^ (i : ℤ)) by rw [zpow_natCast]; ring,
              ← zpow_add₀ hq0.ne', neg_add_cancel, zpow_zero, mul_one,
              div_self hτ₀_pos.ne', add_comm]
          rw [heq]; exact htri
        have hprod_q : ∏ i ∈ Finset.range k, ‖q‖ ^ (-(i : ℤ)) =
            ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) := by
          have h1 : ∀ m : ℕ, ∏ i ∈ Finset.range m, ‖q‖ ^ (-(i : ℤ)) =
              ‖q‖ ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq0.ne']
              congr 1
              rw [Nat.add_sub_cancel, nat_tri_succ m]; push_cast; ring
          exact h1 k
        have hexp_bd : ∏ i ∈ Finset.range k, (1 + ‖q‖ ^ i / τ₀) ≤ C3 := by
          calc ∏ i ∈ Finset.range k, (1 + ‖q‖ ^ i / τ₀)
              ≤ ∏ i ∈ Finset.range k, Real.exp (‖q‖ ^ i / τ₀) := by
                gcongr with i hi
                linarith [Real.add_one_le_exp (‖q‖ ^ i / τ₀)]
            _ = Real.exp (∑ i ∈ Finset.range k, ‖q‖ ^ i / τ₀) := by rw [Real.exp_sum]
            _ ≤ Real.exp (1 / (τ₀ * (1 - ‖q‖))) := by
                apply Real.exp_le_exp.mpr
                rw [← Finset.sum_div]
                have hgeom : ∑ i ∈ Finset.range k, ‖q‖ ^ i ≤ (1 - ‖q‖)⁻¹ := by
                  have hs := summable_geometric_of_lt_one (norm_nonneg q) hq1
                  rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq1]
                  exact hs.sum_le_tsum (Finset.range k) (fun _ _ ↦ by positivity)
                rw [div_eq_mul_inv, show 1 / (τ₀ * (1 - ‖q‖)) = (1 - ‖q‖)⁻¹ * τ₀⁻¹ by
                  field_simp [hτ₀_pos.ne', (sub_pos.mpr hq1).ne']]
                gcongr
        calc ∏ i ∈ Finset.range k, ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖
            ≤ ∏ i ∈ Finset.range k, ((τ₀ * ‖q‖ ^ (-(i : ℤ))) * (1 + ‖q‖ ^ i / τ₀)) := by
              gcongr with i hi; exact hstep1 i hi
          _ = (τ₀ ^ k * ∏ i ∈ Finset.range k, ‖q‖ ^ (-(i : ℤ))) *
                ∏ i ∈ Finset.range k, (1 + ‖q‖ ^ i / τ₀) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_range]
          _ = (τ₀ ^ k * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) *
                ∏ i ∈ Finset.range k, (1 + ‖q‖ ^ i / τ₀) := by rw [hprod_q]
          _ ≤ (τ₀ ^ k * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) * C3 := by gcongr
          _ = C3 * τ₀ ^ k * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) := by ring
      have hden_bd : 1 / ‖1 - α * q ^ (-(k : ℤ))‖ ≤
          max (2 / ‖α‖) (1 / c₀ * (1 / ‖q‖) ^ K₂) * ‖q‖ ^ k := by
        by_cases hk2 : K₂ ≤ k
        · have hd := hK₂ k hk2
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) k)] at hd
          have h2le : 2 ≤ ‖α‖ * (‖q‖ ^ k)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 k)]; linarith
          have htri : ‖α‖ / 2 * (‖q‖ ^ k)⁻¹ ≤ ‖1 - α * q ^ (-(k : ℤ))‖ := by
            have h1 := norm_sub_norm_le (α * q ^ (-(k : ℤ))) (1 : ℂ)
            rw [norm_sub_rev, norm_one, norm_mul, norm_zpow, zpow_neg, zpow_natCast] at h1
            linarith
          have hinv : 1 / ‖1 - α * q ^ (-(k : ℤ))‖ ≤ (2 / ‖α‖) * ‖q‖ ^ k := by
            rw [one_div, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (one_sub_mul_zpow_ne_zero hqne hα _))]
            have hmul : 2 / ‖α‖ * ‖q‖ ^ k * (‖α‖ / 2 * (‖q‖ ^ k)⁻¹) = 1 := by
              field_simp [hα_pos.ne', (pow_pos hq0 k).ne']
            nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 / ‖α‖ * ‖q‖ ^ k)]
          exact le_trans hinv (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have hklt : k ≤ K₂ := by omega
          have hqle : ‖q‖ ^ K₂ ≤ ‖q‖ ^ k := pow_le_pow_of_le_one (norm_nonneg q) hq1.le hklt
          have h1 : 1 ≤ (1 / ‖q‖) ^ K₂ * ‖q‖ ^ k := by
            rw [one_div, inv_pow, ← div_eq_inv_mul, one_le_div (pow_pos hq0 K₂)]; exact hqle
          have hc : 1 / ‖1 - α * q ^ (-(k : ℤ))‖ ≤ 1 / c₀ :=
            one_div_le_one_div_of_le hc₀_pos (hc₀_lb (-(k : ℤ)))
          calc 1 / ‖1 - α * q ^ (-(k : ℤ))‖
              ≤ 1 / c₀ * 1 := by linarith
            _ ≤ 1 / c₀ * ((1 / ‖q‖) ^ K₂ * ‖q‖ ^ k) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (1 / c₀ * (1 / ‖q‖) ^ K₂) * ‖q‖ ^ k := by ring
            _ ≤ max (2 / ‖α‖) (1 / c₀ * (1 / ‖q‖) ^ K₂) * ‖q‖ ^ k :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hmt := hMb_τq (τ j) (hτ_pos j).le (le_trans (hτ_le j) (by linarith)) k
      have hq_cancel : ‖q‖ ^ (k * (k - 1) / 2) * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_natCast ‖q‖ (k * (k - 1) / 2), ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero]
      calc ‖q‖ ^ (k * (k - 1) / 2) * ‖α‖ ^ k * (‖1 - α‖ / ‖1 - α * q ^ (-(k : ℤ))‖) *
            ‖(qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹‖ *
            ∏ i ∈ Finset.range k, ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖
          = ‖q‖ ^ (k * (k - 1) / 2) * ‖α‖ ^ k * (‖1 - α‖ * (1 / ‖1 - α * q ^ (-(k : ℤ))‖)) *
              ‖(qPochhammer (((τ j : ℝ) : ℂ) * q) q k)⁻¹‖ *
              ∏ i ∈ Finset.range k, ‖1 - ((τ j : ℝ) : ℂ) * q ^ (-(i : ℤ))‖ := by
            rw [div_eq_mul_one_div]
        _ ≤ ‖q‖ ^ (k * (k - 1) / 2) * ‖α‖ ^ k *
              (‖1 - α‖ * (max (2 / ‖α‖) (1 / c₀ * (1 / ‖q‖) ^ K₂) * ‖q‖ ^ k)) * M_τq *
              (C3 * τ₀ ^ k * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) := by gcongr
        _ = (‖q‖ ^ (k * (k - 1) / 2) * ‖q‖ ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) *
              (bR_neg_const * (τ₀ * ‖α‖ * ‖q‖) ^ k) := by
            dsimp only [bR_neg_const]; rw [mul_pow, mul_pow]; ring
        _ = bR_neg_const * (τ₀ * ‖α‖ * ‖q‖) ^ k := by rw [hq_cancel, one_mul]
  have hS_R_scaled : Summable (fun n : ℤ ↦ ‖R_lim n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbR_sum
    exact le_of_tendsto (hR_lim n).norm (Filter.Eventually.of_forall fun j ↦ hR_bound j n)
  have h1α_ne : 1 - α ≠ 0 := by
    have h := one_sub_mul_zpow_ne_zero hqne hα 0
    simpa using h
  have hS_R : Summable (fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)‖) := by
    have h1 := hS_R_scaled.mul_left ‖1 - α‖⁻¹
    refine h1.congr fun n ↦ ?_
    dsimp only [R_lim]
    rw [norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h1α_ne)]
  have hR_tendsto := tendsto_tsum_of_dominated_convergence hbR_sum hR_lim
    (Filter.Eventually.of_forall hR_bound)
  have hlim_eq : (∑' n : ℤ, R_lim n) =
      (1 - α) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n) := by
    dsimp only [R_lim]; rw [tsum_mul_left]
  rw [hlim_eq] at hR_tendsto
  exact ⟨hS_R, hR_tendsto⟩

private lemma choi_bailey_at_tau {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hα : ∀ m : ℤ, α ≠ q ^ m) {t : ℝ} (ht_pos : 0 < t)
    (ht_le_q : t ≤ 1 / 4) (ht_le_a1 : t ≤ 1 / (4 * (‖α‖ + 1))) (ht_le_a2 : t ≤ ‖α‖ / 4)
    (ht_nz : ∀ m : ℤ, ((t : ℝ) : ℂ) ≠ q ^ m) :
    (∑' n : ℤ,
      qPochhammerZ ((t : ℝ) : ℂ)⁻¹ q n * qPochhammerZ ((t : ℝ) : ℂ)⁻¹ q n /
        (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n) *
        (q * ((t : ℝ) : ℂ) ^ 2) ^ n) =
    ((qPochhammerInf (α * q * ((t : ℝ) : ℂ)) q * qPochhammerInf (q * ((t : ℝ) : ℂ) / α) q) /
        (qPochhammerInf q q * qPochhammerInf (q * ((t : ℝ) : ℂ) ^ 2) q)) *
      ∑' n : ℤ,
        qPochhammerZ α q n * qPochhammerZ ((t : ℝ) : ℂ)⁻¹ q n /
          (qPochhammerZ (q * ((t : ℝ) : ℂ)) q n * qPochhammerZ (α * q) q n) *
          (q * ((t : ℝ) : ℂ) / α) ^ n := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hαq0 : α * q ≠ 0 := mul_ne_zero hα0 hqne
  have hqα0 : q / α ≠ 0 := div_ne_zero hqne hα0
  have hαq : ∀ m : ℤ, α * q ≠ q ^ m := fun m hm ↦ by
    have h := not_mem_zpow_mul_zpow hqne hα 1 m
    rw [zpow_one] at h; exact h hm
  have hqα : ∀ m : ℤ, q / α ≠ q ^ m := not_mem_zpow_div_left hqne hα0 hα
  let tc : ℂ := ((t : ℝ) : ℂ)
  have htc_norm : ‖tc‖ = t := by
    dsimp only [tc]; rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have htc0 : tc ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have htc_inv0 : tc⁻¹ ≠ 0 := inv_ne_zero htc0
  have htc_inv_nz : ∀ m : ℤ, tc⁻¹ ≠ q ^ m := not_mem_zpow_inv hqne ht_nz
  have hqt_nz : ∀ m : ℤ, tc⁻¹ * (q * tc ^ 2) ≠ q ^ m := by
    have h1 : tc⁻¹ * (q * tc ^ 2) = tc * q ^ (1 : ℤ) := by rw [zpow_one]; field_simp [htc0]
    rw [h1]; exact not_mem_zpow_mul_zpow hqne ht_nz 1
  have habzd_eq : tc⁻¹ * tc⁻¹ * (q * tc ^ 2) / (q / α) = α := by field_simp [hqne, hα0, htc0]
  have hz_lo : ‖α * q * (q / α) / (tc⁻¹ * tc⁻¹)‖ < ‖q * tc ^ 2‖ := by
    have h1 : α * q * (q / α) / (tc⁻¹ * tc⁻¹) = q ^ 2 * tc ^ 2 := by field_simp [hα0, htc0]
    rw [h1, norm_mul, norm_pow, norm_mul, norm_pow, htc_norm]
    have h2 : 0 < ‖q‖ * t ^ 2 := mul_pos hq0 (pow_pos ht_pos 2)
    nlinarith
  have hz_hi : ‖q * tc ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, htc_norm]; nlinarith
  have hda : ‖(q / α) / tc⁻¹‖ < 1 := by
    have h1 : (q / α) / tc⁻¹ = q * tc / α := by field_simp [hα0, htc0]
    rw [h1, norm_div, norm_mul, htc_norm, div_lt_one hα_pos]; nlinarith
  have hcb : ‖(α * q) / tc⁻¹‖ < 1 := by
    have h1 : (α * q) / tc⁻¹ = α * q * tc := by field_simp [htc0]
    rw [h1, norm_mul, norm_mul, htc_norm]
    have h2 : ‖α‖ * t ≤ ‖α‖ / (4 * (‖α‖ + 1)) := by
      have := mul_le_mul_of_nonneg_left ht_le_a1 (norm_nonneg α)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    have h3 : ‖α‖ / (4 * (‖α‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hqb_np : ∀ k : ℕ, q / tc⁻¹ ≠ q ^ (-(k : ℤ)) := fun k hm ↦ by
    have h1 : q / tc⁻¹ = q * tc := by field_simp [htc0]
    rw [h1] at hm
    have hnm := congrArg norm hm
    rw [norm_mul, htc_norm, norm_zpow, zpow_neg, zpow_natCast] at hnm
    have hle1 : ‖q‖ * t < 1 := by nlinarith
    have hge1 : 1 ≤ (‖q‖ ^ k)⁻¹ :=
      (one_le_inv₀ (pow_pos hq0 k)).mpr (pow_le_one₀ (norm_nonneg q) hq1.le)
    linarith
  have hcdabz_np : ∀ k : ℕ, α * q * (q / α) / (tc⁻¹ * tc⁻¹ * (q * tc ^ 2)) ≠ q ^ (-(k : ℤ)) := by
    have h1 : α * q * (q / α) / (tc⁻¹ * tc⁻¹ * (q * tc ^ 2)) = q := by
      field_simp [hqne, hα0, htc0]
    rw [h1]
    intro k hm
    have hnm := congrArg norm hm
    rw [norm_zpow, zpow_neg, zpow_natCast] at hnm
    have hge1 : 1 ≤ (‖q‖ ^ k)⁻¹ :=
      (one_le_inv₀ (pow_pos hq0 k)).mpr (pow_le_one₀ (norm_nonneg q) hq1.le)
    linarith
  have hd_np : ∀ k : ℕ, q / α ≠ q ^ (-(k : ℤ)) := fun k ↦ hqα (-(k : ℤ))
  have hz_np : ∀ k : ℕ, q * tc ^ 2 ≠ q ^ (-(k : ℤ)) := fun k hm ↦ by
    have hnm := congrArg norm hm
    rw [norm_zpow, zpow_neg, zpow_natCast] at hnm
    have hge1 : 1 ≤ (‖q‖ ^ k)⁻¹ :=
      (one_le_inv₀ (pow_pos hq0 k)).mpr (pow_le_one₀ (norm_nonneg q) hq1.le)
    linarith
  have hthm := (bailey_two_psi_two hq0 hq1 htc_inv0 htc_inv0 hαq0 hqα0
    (mul_ne_zero hqne (pow_ne_zero 2 htc0)) htc_inv_nz htc_inv_nz hαq hqα hqt_nz
    (by rw [habzd_eq]; exact hα) hz_lo hz_hi hda hcb hqb_np hcdabz_np hd_np hz_np).2.2
  have hsimp1 : (q / α) * q / (tc⁻¹ * tc⁻¹ * (q * tc ^ 2)) = q / α := by
    field_simp [hqne, hα0, htc0]
  have hsimp2 : (α * q) / tc⁻¹ = α * q * tc := by field_simp [htc0]
  have hsimp3 : tc⁻¹ * (q * tc ^ 2) = q * tc := by field_simp [htc0]
  have hsimp4 : (q / α) / tc⁻¹ = q * tc / α := by field_simp [hα0, htc0]
  have hsimp5 : q / tc⁻¹ = q * tc := by field_simp [htc0]
  have hsimp6 : α * q * (q / α) / (tc⁻¹ * tc⁻¹ * (q * tc ^ 2)) = q := by
    field_simp [hqne, hα0, htc0]
  rw [habzd_eq, hsimp1, hsimp2, hsimp3, hsimp4, hsimp5, hsimp6] at hthm
  have hne_qt : qPochhammerInf (q * tc) q ≠ 0 := by
    refine MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq1 ?_
    rw [norm_mul, htc_norm]; nlinarith
  have hne_qα : qPochhammerInf (q / α) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq1 (mul_pow_ne_one_of_not_zpow hqne hqα)
  have hne_qq : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hne_qt2 : qPochhammerInf (q * tc ^ 2) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz_hi
  have hP_eq :
      (qPochhammerInf (q / α) q * qPochhammerInf (α * q * tc) q *
          qPochhammerInf (q * tc) q * qPochhammerInf (q * tc / α) q) /
        (qPochhammerInf (q * tc) q * qPochhammerInf q q *
          qPochhammerInf (q / α) q * qPochhammerInf (q * tc ^ 2) q) =
      (qPochhammerInf (α * q * tc) q * qPochhammerInf (q * tc / α) q) /
        (qPochhammerInf q q * qPochhammerInf (q * tc ^ 2) q) := by
    field_simp [hne_qt, hne_qα, hne_qq, hne_qt2]
  rw [hP_eq] at hthm
  exact hthm

/-- **Proposition 7.9.20** (`p6:prop:bilateralchoi`). Bilateral form of Choi's identity at `αβ = 1`,
absolute convergence, negative-index term rewriting, and derivation of `(7.40)`. -/
theorem choi_bilateral {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hα0 : α ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) :
    Summable (fun n : ℤ ↦
      ‖q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)‖) ∧
    Summable (fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)‖) ∧
    (∑' n : ℤ, q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)) =
      (1 - α) / qPochhammerInf q q *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n) ∧
    (∀ k : ℕ, 1 ≤ k →
      q ^ ((-(k : ℤ)) ^ 2) /
          (qPochhammerZ (α * q) q (-(k : ℤ)) * qPochhammerZ (q / α) q (-(k : ℤ))) =
        q ^ k * qPochhammer α q k * qPochhammer α⁻¹ q k) ∧
    qPochhammerInf q q *
        ((∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n)) +
          ∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  let τ₀ : ℝ := min (1 / 4) (min (1 / (4 * (‖α‖ + 1))) (‖α‖ / 4))
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ₀_le_quarter : τ₀ ≤ 1 / 4 := min_le_left _ _
  have hτ₀_le_a1 : τ₀ ≤ 1 / (4 * (‖α‖ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ₀_le_a2 : τ₀ ≤ ‖α‖ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨J₀, hJ₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1))
      τ₀ hτ₀_pos
  have hqJ₀ : ‖q‖ ^ J₀ < τ₀ := by
    have h := hJ₀ J₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) J₀)] at h
    exact h
  let τ : ℕ → ℝ := fun j ↦ ‖q‖ ^ (j + J₀) * ((1 + ‖q‖) / 2)
  have hτ_pos : ∀ j, 0 < τ j := fun j ↦ mul_pos (pow_pos hq0 _) (by linarith)
  have hτ_le : ∀ j, τ j ≤ τ₀ := fun j ↦ by
    dsimp only [τ]
    have h1 : ‖q‖ ^ (j + J₀) ≤ ‖q‖ ^ J₀ := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) J₀)
        (pow_le_one₀ (norm_nonneg q) hq1.le)
    have h2 : (1 + ‖q‖) / 2 ≤ 1 := by linarith
    nlinarith [pow_nonneg (norm_nonneg q) (j + J₀)]
  have hτ_tendsto : Filter.Tendsto τ Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ ↦ ‖q‖ ^ (j + J₀)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (Filter.tendsto_add_atTop_nat J₀)
    simpa only [zero_mul] using h1.mul_const ((1 + ‖q‖) / 2)
  have hτ_not_zpow : ∀ j (m : ℤ), ((τ j : ℝ) : ℂ) ≠ q ^ m := by
    intro j m hm
    have hnm : τ j = ‖q‖ ^ m := by
      have h := congrArg norm hm
      rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos j).le, norm_zpow] at h
      exact h
    have hlt1 : ‖q‖ ^ ((j + J₀ + 1 : ℕ) : ℤ) < τ j := by
      dsimp only [τ]; rw [zpow_natCast, pow_succ]
      have hqp : 0 < ‖q‖ ^ (j + J₀) := pow_pos hq0 _
      nlinarith
    have hlt2 : τ j < ‖q‖ ^ ((j + J₀ : ℕ) : ℤ) := by
      dsimp only [τ]; rw [zpow_natCast]
      have hqp : 0 < ‖q‖ ^ (j + J₀) := pow_pos hq0 _
      nlinarith
    by_cases hle : m ≤ (j + J₀ : ℤ)
    · have hge : ‖q‖ ^ ((j + J₀ : ℕ) : ℤ) ≤ ‖q‖ ^ m :=
        zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hle
      linarith
    · have hge : (j + J₀ + 1 : ℤ) ≤ m := by omega
      have hle' : ‖q‖ ^ m ≤ ‖q‖ ^ ((j + J₀ + 1 : ℕ) : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by exact_mod_cast hge)
      linarith
  obtain ⟨hS_L, hL_tendsto⟩ :=
    choi_L_tendsto hq0 hq1 hα0 hα hτ₀_pos hτ₀_le_quarter hτ_pos hτ_le hτ_tendsto hτ_not_zpow
  obtain ⟨hS_R, hR_tendsto⟩ :=
    choi_R_tendsto hq0 hq1 hα0 hα hτ₀_pos hτ₀_le_quarter hτ₀_le_a1 hτ₀_le_a2
      hτ_pos hτ_le hτ_tendsto hτ_not_zpow
  have hP_lim : Filter.Tendsto
      (fun j ↦ (qPochhammerInf (α * q * ((τ j : ℝ) : ℂ)) q *
          qPochhammerInf (q * ((τ j : ℝ) : ℂ) / α) q) /
        (qPochhammerInf q q * qPochhammerInf (q * ((τ j : ℝ) : ℂ) ^ 2) q))
      Filter.atTop (nhds ((qPochhammerInf q q)⁻¹)) := by
    have hcont : Continuous (fun x : ℂ ↦ qPochhammerInf x q) :=
      (MockTheta.BaileyChain.differentiable_qPochhammerInf hq1).continuous
    have htc0 : Filter.Tendsto (fun j : ℕ ↦ ((τ j : ℝ) : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hτ_tendsto
    have h1 : Filter.Tendsto (fun j ↦ qPochhammerInf (α * q * ((τ j : ℝ) : ℂ)) q)
        Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun j ↦ α * q * ((τ j : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
        simpa using htc0.const_mul (α * q)
      simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammerInf_zero_left] using
        (hcont.tendsto 0).comp ht
    have h2 : Filter.Tendsto (fun j ↦ qPochhammerInf (q * ((τ j : ℝ) : ℂ) / α) q)
        Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun j ↦ q * ((τ j : ℝ) : ℂ) / α) Filter.atTop (nhds 0) := by
        simpa using (htc0.const_mul q).div_const α
      simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammerInf_zero_left] using
        (hcont.tendsto 0).comp ht
    have h3 : Filter.Tendsto (fun j ↦ qPochhammerInf (q * ((τ j : ℝ) : ℂ) ^ 2) q)
        Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun j ↦ q * ((τ j : ℝ) : ℂ) ^ 2) Filter.atTop (nhds 0) := by
        simpa using (htc0.pow 2).const_mul q
      simpa only [Function.comp_def, MockTheta.BaileyChain.qPochhammerInf_zero_left] using
        (hcont.tendsto 0).comp ht
    have hlim : Filter.Tendsto
        (fun j ↦ (qPochhammerInf (α * q * ((τ j : ℝ) : ℂ)) q *
            qPochhammerInf (q * ((τ j : ℝ) : ℂ) / α) q) /
          (qPochhammerInf q q * qPochhammerInf (q * ((τ j : ℝ) : ℂ) ^ 2) q))
        Filter.atTop (nhds ((1 * 1) / (qPochhammerInf q q * 1))) :=
      (h1.mul h2).div (tendsto_const_nhds.mul h3)
        (mul_ne_zero (MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1) one_ne_zero)
    simpa only [mul_one, one_div] using hlim
  have hbailey : ∀ j : ℕ,
      (∑' n : ℤ,
        qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
          (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n) *
          (q * ((τ j : ℝ) : ℂ) ^ 2) ^ n) =
      ((qPochhammerInf (α * q * ((τ j : ℝ) : ℂ)) q *
          qPochhammerInf (q * ((τ j : ℝ) : ℂ) / α) q) /
        (qPochhammerInf q q * qPochhammerInf (q * ((τ j : ℝ) : ℂ) ^ 2) q)) *
      ∑' n : ℤ,
        qPochhammerZ α q n * qPochhammerZ ((τ j : ℝ) : ℂ)⁻¹ q n /
          (qPochhammerZ (q * ((τ j : ℝ) : ℂ)) q n * qPochhammerZ (α * q) q n) *
          (q * ((τ j : ℝ) : ℂ) / α) ^ n := fun j ↦
    choi_bailey_at_tau hq0 hq1 hα0 hα (hτ_pos j)
      (le_trans (hτ_le j) hτ₀_le_quarter) (le_trans (hτ_le j) hτ₀_le_a1)
      (le_trans (hτ_le j) hτ₀_le_a2) (hτ_not_zpow j)
  have hbilat :
      (∑' n : ℤ, q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)) =
        (1 - α) / qPochhammerInf q q *
          ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n) := by
    have hPR := (hP_lim.mul hR_tendsto).congr fun j ↦ (hbailey j).symm
    rw [tendsto_nhds_unique hL_tendsto hPR]
    ring
  have h740 : qPochhammerInf q q *
      ((∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n)) +
        ∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n) := by
    let gL : ℤ → ℂ := fun n ↦ q ^ (n ^ 2) / (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)
    have hL_sum : Summable gL := hS_L.of_norm
    have hL_pos : Summable (fun n : ℕ ↦ gL (n : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hL_sum).1
    have hL_neg1 : Summable (fun n : ℕ ↦ gL (-((n : ℤ) + 1))) := by
      have hneg := (summable_int_iff_summable_nat_and_neg.mp hL_sum).2
      have hshift := (summable_nat_add_iff 1).mpr hneg
      refine hshift.congr fun n ↦ ?_
      dsimp only [gL]; push_cast; rfl
    have hsplit : (∑' n : ℤ, gL n) = (∑' n : ℕ, gL (n : ℤ)) + ∑' n : ℕ, gL (-((n : ℤ) + 1)) :=
      tsum_of_nat_of_neg_add_one hL_pos hL_neg1
    have hpos_eq : (∑' n : ℕ, gL (n : ℤ)) =
        ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [gL]
      rw [qPochhammerZ_natCast, qPochhammerZ_natCast, ← zpow_natCast]
      have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; ring
      rw [hcast]
    have hneg_eq : (∑' n : ℕ, gL (-((n : ℤ) + 1))) =
        ∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      have hcast : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      dsimp only [gL]
      rw [hcast, choi_neg_term hqne hα0 (n + 1) (by omega)]
      ring
    rw [hpos_eq, hneg_eq] at hsplit
    change qPochhammerInf q q * _ = _
    rw [← hsplit]
    change qPochhammerInf q q * (∑' n : ℤ, q ^ (n ^ 2) /
      (qPochhammerZ (α * q) q n * qPochhammerZ (q / α) q n)) = _
    rw [hbilat]
    have hqq : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
    field_simp [hqq]
  exact ⟨hS_L, hS_R, hbilat, fun k hk ↦ choi_neg_term hqne hα0 k hk, h740⟩

/-- **Corollary 7.9.21** (`p6:cor:choiab1proved`). Choi's identity at `αβ = 1`: both `(7.40)` and
`(7.41)` hold for all `0 < ‖q‖ < 1` and `α ∈ ℂˣ \ q^ℤ`. -/
theorem choi_alphabeta_one_proved {q α : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hα0 : α ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) :
    (qPochhammerInf q q *
        ((∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (α * q) q n * qPochhammer (q / α) q n)) +
          ∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)) ∧
    (qPochhammerInf q q *
        (∑' n : ℕ, q ^ (n + 1) * qPochhammer α⁻¹ q (n + 1) * qPochhammer α q (n + 1)) =
      (1 - α) * (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * α ^ (-n) / (1 - α * q ^ n)) -
        (1 / 2 : ℂ) * (1 - α) * (1 - α⁻¹) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
            ((1 - α * q ^ n) * (1 - q ^ n / α))) := by
  have h740 := (choi_bilateral hq0 hq1 hα0 hα).2.2.2.2
  exact ⟨h740, (choi_alphabeta_one hq0 hq1 hα0 hα).mp h740⟩

end MockTheta.SeventeenFunctions
