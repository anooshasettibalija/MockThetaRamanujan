import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.SeventhData
import MockTheta.BaileyChain.Bailey

/-!
# The three seventh order Bailey pairs

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.9 The three seventh order pairs.

Proves that `SeventhOrder`'s data give three Bailey pairs (`p7:prop:bp7`), reduces the pair property to
a recurrence (`p7:prop:bprec`), and proves it through Andrews' sums `U_n`, `V_n` (`p7:def:uvw`)
and Andrews' Lemmas 10–12 (`p7:lem:a86-10`, `p7:lem:a86-11`, `p7:thm:a86-12`), identifying the
three pairs with Andrews' (`p7:prop:a86-7id`).

## Main declarations
* `MockTheta.SeventhOrder.baileyPair_F0`, `baileyPair_F1`, `baileyPair_F2` — the three seventh order
  Bailey pairs (`p7:prop:bp7`).
* `MockTheta.BaileyChain.Seventh.BP0_iff_recurrence` — recurrence reduction.
* `MockTheta.BaileyChain.Seventh.Upoly`, `Vpoly`, `V_of_U`, `U_closed` — Andrews' sums.
* `MockTheta.BaileyChain.Seventh.three_pairs` — Andrews' three pairs.
* `MockTheta.BaileyChain.Seventh.pairs_of_Andrews` — identification with `SeventhOrder`'s data.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.2.9`, `8.9.2`, `8.9.3`,
`8.9.5`, `8.9.6`, `8.9.7`, `8.9.8`, `8.9.9`.

Row `8.9.1` (`p7:def:p4data`): `MockTheta.SeventhOrder.Tpoly`, `Tpoly'`, `alpha0`, `alpha1`, `alpha2` are
defined once in `MockTheta/Kernel/SeventhData.lean` and imported here.
-/

namespace MockTheta.BaileyChain

/-! ### Private auxiliary copies placed ahead of `SeventhOrder.baileyPair_F0/F1/F2` so row 8.9.2 can
reuse the proofs of rows 8.9.6–8.9.9 without moving any declaration. -/

section SeventhAux

open MockTheta.SeventhOrder (Tpoly Tpoly' alpha0 alpha1 alpha2)

private theorem one_sub_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 - q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q‖ ^ k = 1 := by rw [← norm_pow, (sub_eq_zero.mp h).symm, norm_one]
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hk.ne'
  linarith

private theorem one_add_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 + q ^ k ≠ 0 := by
  intro h
  have hq : q ^ k = -1 := by linear_combination h
  have h1 : ‖q‖ ^ k = 1 := by rw [← norm_pow, hq, norm_neg, norm_one]
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hk.ne'
  linarith

private theorem sum_Icc_telescope (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (f (j + 1) - f j) = f (n + 1) - f 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (1 + (m + 1)) =
        insert (1 + (m + 1)) (Finset.Icc 1 (1 + m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : 1 + (m + 1) ∉ Finset.Icc 1 (1 + m) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
    have hidx : 1 + m + 1 = 1 + (m + 1) := by omega
    rw [hidx]
    ring

private noncomputable def tTermAux (q : ℂ) (n j : ℕ) : ℂ :=
  if 1 ≤ j ∧ j ≤ n then
    gaussBinom (n + j - 1) (n - j) q * qPochhammer q q (j - 1) *
      (-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)
  else 0

private noncomputable def UpolyAux (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ∑ j ∈ Finset.Icc 1 (n + 1), tTermAux q (n + 1) j

private noncomputable def sTermAux (q : ℂ) (n j : ℕ) : ℂ :=
  (1 - q ^ (2 * n)) * gaussBinom (n + j) (n - j) q *
    (qPochhammer q q j / (1 - q ^ (n + j))) *
    (-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)

private noncomputable def VpolyAux (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ∑ j ∈ Finset.range (n + 2), sTermAux q (n + 1) j

/-- Rational-function identity behind Andrews' Lemma 10 (`p7:lem:a86-10`). -/
private theorem certV_alg {q x X : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hX0 : X ≠ 0)
    (h1pX : 1 + X ≠ 0) (h1mX2 : 1 - X ^ 2 ≠ 0)
    (h1mXxq : 1 - X * x / q ≠ 0) (h1mXx : 1 - X * x ≠ 0)
    (h1mqx2 : 1 - q * x ^ 2 ≠ 0) (h1mq2x2 : 1 - q ^ 2 * x ^ 2 ≠ 0) :
    (X * (1 + q * x) * ((q * x) ^ 2 - q) / ((1 + X) * q * (q * x) * (1 - X * x))) *
        (-(1 - X / x) * (1 - X * x) * (1 - q * x) * q * x /
          (X * (1 - q * x ^ 2) * (1 - q ^ 2 * x ^ 2))) -
      X * (1 + x) * (x ^ 2 - q) / ((1 + X) * q * x * (1 - X * x / q)) =
    1 + (1 - X) * (X ^ 2 / q ^ 2) *
      (-(1 - X / x) * (1 + x) * q * x / ((1 - X * x / q) * (1 - X ^ 2) * X)) := by
  have hqxX : q - x * X ≠ 0 := by
    intro h; apply h1mXxq; rw [sub_eq_zero, eq_div_iff hq0, one_mul]; linear_combination h
  rw [show 1 - X * x / q = (q - x * X) / q by field_simp [hq0]]
  field_simp [hq0, hx0, hX0, h1pX, h1mX2, h1mXx, h1mqx2, h1mq2x2, hqxX]
  field_simp [hqxX]
  ring

private theorem sTermAux_ratio {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    sTermAux q n (j + 1) =
      sTermAux q n j *
        (-(1 - q ^ n / q ^ j) * (1 - q ^ n * q ^ j) * (1 - q * q ^ j) * q * q ^ j /
          (q ^ n * (1 - q * (q ^ j) ^ 2) * (1 - q ^ 2 * (q ^ j) ^ 2))) := by
  unfold sTermAux
  have hle1 : n - (j + 1) ≤ n + (j + 1) := by omega
  have hle2 : n - j ≤ n + j := by omega
  rw [gaussBinom_of_le hle1, gaussBinom_of_le hle2]
  have hsub1 : n + (j + 1) - (n - (j + 1)) = 2 * j + 2 := by omega
  have hsub2 : n + j - (n - j) = 2 * j := by omega
  rw [hsub1, hsub2]
  have hp_nj : qPochhammer q q (n + (j + 1)) =
      qPochhammer q q (n + j) * (1 - q ^ (n + j + 1)) := by
    rw [show n + (j + 1) = (n + j) + 1 by omega, qPochhammer_succ_right, ← pow_succ']
  have hp_nmsub : qPochhammer q q (n - j) =
      qPochhammer q q (n - (j + 1)) * (1 - q ^ (n - j)) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show n - (j + 1) + 1 = n - j by omega]
  have hp_2j : qPochhammer q q (2 * j + 2) =
      qPochhammer q q (2 * j) * (1 - q ^ (2 * j + 1)) * (1 - q ^ (2 * j + 2)) := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, qPochhammer_succ_right,
      qPochhammer_succ_right, ← pow_succ', ← pow_succ']
  have hp_j : qPochhammer q q (j + 1) = qPochhammer q q j * (1 - q ^ (j + 1)) := by
    rw [qPochhammer_succ_right, ← pow_succ']
  have hsign : (-1 : ℂ) ^ (n - j) = -((-1 : ℂ) ^ (n - (j + 1))) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
  have hch : (n - j).choose 2 = (n - (j + 1)).choose 2 + (n - (j + 1)) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hqpow_ch : q ^ ((n - j).choose 2) = q ^ ((n - (j + 1)).choose 2) * q ^ (n - (j + 1)) := by
    rw [hch, pow_add]
  have hq_nj : q ^ (n - j) = q ^ n / q ^ j := by
    rw [eq_div_iff (pow_ne_zero j hq0), ← pow_add, show n - j + j = n by omega]
  have hq_nj1 : q ^ (n - (j + 1)) = q ^ n / (q * q ^ j) := by
    rw [eq_div_iff (mul_ne_zero hq0 (pow_ne_zero j hq0)), ← pow_succ', ← pow_add,
      show n - (j + 1) + (j + 1) = n by omega]
  have hq_add1 : q ^ (n + (j + 1)) = q ^ (n + j + 1) := rfl
  have hq_nx : q ^ (n + j) = q ^ n * q ^ j := by rw [pow_add]
  have hq_x1 : q ^ (j + 1) = q * q ^ j := by rw [pow_succ']
  have hq_2j1 : q ^ (2 * j + 1) = q * (q ^ j) ^ 2 := by
    rw [pow_succ', two_mul, pow_add, ← sq]
  have hq_2j2 : q ^ (2 * j + 2) = q ^ 2 * (q ^ j) ^ 2 := by
    rw [show 2 * j + 2 = 2 + (j + j) by omega, pow_add, pow_add, ← sq]
  rw [hp_nj, hp_nmsub, hp_2j, hp_j, hsign, hqpow_ch, hq_nj, hq_nj1, hq_add1, hq_nx, hq_x1,
    hq_2j1, hq_2j2]
  have hne1 : qPochhammer q q (n - (j + 1)) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne2 : qPochhammer q q (2 * j) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne3 : 1 - q ^ (n + j + 1) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
  have hne4 : 1 - q ^ n * q ^ j ≠ 0 := by rw [← pow_add]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne4' : 1 - q ^ j * q ^ n ≠ 0 := by rwa [mul_comm]
  have hne5 : 1 - q ^ n / q ^ j ≠ 0 := by rw [← hq_nj]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne5' : q ^ j - q ^ n ≠ 0 := by
    intro h; apply hne5; rw [sub_eq_zero, eq_div_iff (pow_ne_zero j hq0), one_mul]
    linear_combination h
  have hne6 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by rw [← hq_2j1]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne7 : 1 - q ^ 2 * (q ^ j) ^ 2 ≠ 0 := by
    rw [← hq_2j2]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hqjn : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  field_simp [hq0, hqjn, hqn, hne1, hne2, hne3, hne4, hne4', hne5, hne5', hne6, hne7]

private theorem tTermAux_of_sTermAux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    tTermAux q (n - 1) j =
      sTermAux q n j *
        (-(1 - q ^ n / q ^ j) * (1 + q ^ j) * q * q ^ j /
          ((1 - q ^ n * q ^ j / q) * (1 - (q ^ n) ^ 2) * q ^ n)) := by
  have hcond : 1 ≤ j ∧ j ≤ n - 1 := ⟨hj1, by omega⟩
  unfold tTermAux sTermAux
  simp only [hcond, and_self, ↓reduceIte]
  have hle1 : n - 1 - j ≤ n - 1 + j - 1 := by omega
  have hle2 : n - j ≤ n + j := by omega
  rw [gaussBinom_of_le hle1, gaussBinom_of_le hle2]
  have hsub1 : n - 1 + j - 1 - (n - 1 - j) = 2 * j - 1 := by omega
  have hsub2 : n + j - (n - j) = 2 * j := by omega
  have hidx1 : n - 1 + j - 1 = n + j - 2 := by omega
  rw [hsub1, hsub2, hidx1]
  have hp_nj : qPochhammer q q (n + j) =
      qPochhammer q q (n + j - 2) * (1 - q ^ (n + j - 1)) * (1 - q ^ (n + j)) := by
    rw [show n + j = (n + j - 2 + 1) + 1 by omega, qPochhammer_succ_right,
      qPochhammer_succ_right, ← pow_succ', ← pow_succ',
      show n + j - 2 + 1 = n + j - 1 by omega, show n + j - 1 + 1 = n + j by omega]
  have hp_nmsub : qPochhammer q q (n - j) =
      qPochhammer q q (n - 1 - j) * (1 - q ^ (n - j)) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show n - 1 - j + 1 = n - j by omega]
  have hp_2j : qPochhammer q q (2 * j) =
      qPochhammer q q (2 * j - 1) * (1 - q ^ (2 * j)) := by
    rw [show 2 * j = (2 * j - 1) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show 2 * j - 1 + 1 = 2 * j by omega]
  have hp_j : qPochhammer q q j = qPochhammer q q (j - 1) * (1 - q ^ j) := by
    rw [show j = (j - 1) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show j - 1 + 1 = j by omega]
  have hsign : (-1 : ℂ) ^ (n - j) = -((-1 : ℂ) ^ (n - 1 - j)) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
  have hch : (n - j).choose 2 = (n - 1 - j).choose 2 + (n - 1 - j) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hqpow_ch : q ^ ((n - j).choose 2) = q ^ ((n - 1 - j).choose 2) * q ^ (n - 1 - j) := by
    rw [hch, pow_add]
  have hq_nj : q ^ (n - j) = q ^ n / q ^ j := by
    rw [eq_div_iff (pow_ne_zero j hq0), ← pow_add, show n - j + j = n by omega]
  have hq_nj1 : q ^ (n - 1 - j) = q ^ n / (q * q ^ j) := by
    rw [eq_div_iff (mul_ne_zero hq0 (pow_ne_zero j hq0)), ← pow_succ', ← pow_add,
      show n - 1 - j + (j + 1) = n by omega]
  have hq_njm1 : q ^ (n + j - 1) = q ^ n * q ^ j / q := by
    rw [eq_div_iff hq0, ← pow_succ, ← pow_add, show n + j - 1 + 1 = n + j by omega]
  have hq_2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [two_mul, pow_add, sq]
  have hq_2j : 1 - q ^ (2 * j) = (1 - q ^ j) * (1 + q ^ j) := by
    rw [two_mul, pow_add]; ring
  rw [hp_nj, hp_nmsub, hp_2j, hp_j, hsign, hqpow_ch, hq_nj, hq_nj1, hq_njm1, hq_2n, hq_2j]
  have hne1 : qPochhammer q q (n - 1 - j) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne2 : qPochhammer q q (2 * j - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne3 : 1 - q ^ (n + j) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
  have hne4 : 1 - q ^ n * q ^ j / q ≠ 0 := by
    rw [← hq_njm1]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne4' : q - q ^ n * q ^ j ≠ 0 := by
    intro h; apply hne4; rw [sub_eq_zero, eq_div_iff hq0, one_mul]; linear_combination h
  have hne5 : 1 - q ^ n / q ^ j ≠ 0 := by rw [← hq_nj]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne5' : q ^ j - q ^ n ≠ 0 := by
    intro h; apply hne5; rw [sub_eq_zero, eq_div_iff (pow_ne_zero j hq0), one_mul]
    linear_combination h
  have hne6 : 1 - q ^ j ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
  have hne7 : 1 + q ^ j ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
  have hne8 : 1 - (q ^ n) ^ 2 ≠ 0 := by rw [← hq_2n]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hqjn : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  field_simp [hq0, hqjn, hqn, hne1, hne2, hne3, hne4, hne4', hne5, hne5', hne6, hne7, hne8]

/-- Certificate `G(j) = s_n(j) y(q^j)` for Andrews' Lemma 10 (`p7:lem:a86-10`). -/
private noncomputable def certV (q : ℂ) (n j : ℕ) : ℂ :=
  if 1 ≤ j ∧ j ≤ n then
    sTermAux q n j *
      (q ^ n * (1 + q ^ j) * ((q ^ j) ^ 2 - q) /
        ((1 + q ^ n) * q * q ^ j * (1 - q ^ n * q ^ j / q)))
  else 0

private theorem V_of_U_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    VpolyAux q n =
      (-1 : ℂ) ^ n * 2 * q ^ ((n + 1).choose 2) -
        (1 - q ^ n) * q ^ (2 * n - 2) * UpolyAux q (n - 1) := by
  have hstep : ∀ j ∈ Finset.Icc 1 n,
      sTermAux q n j + (1 - q ^ n) * q ^ (2 * n - 2) * tTermAux q (n - 1) j =
        certV q n (j + 1) - certV q n j := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    by_cases hjeq : j = n
    · subst j
      have ht0 : tTermAux q (n - 1) n = 0 := by
        simp only [tTermAux, show ¬ (1 ≤ n ∧ n ≤ n - 1) by omega, ↓reduceIte]
      have hG1 : certV q n (n + 1) = 0 := by
        simp only [certV, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte]
      have hGn : certV q n n = -sTermAux q n n := by
        simp only [certV, show 1 ≤ n ∧ n ≤ n by omega, and_self, ↓reduceIte]
        have h1pX : 1 + q ^ n ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
        have h1mX2q : 1 - q ^ n * q ^ n / q ≠ 0 := by
          have hpow : q ^ n * q ^ n / q = q ^ (2 * n - 1) := by
            rw [div_eq_iff hq0, ← pow_add, ← pow_succ, show 2 * n - 1 + 1 = n + n by omega]
          rw [hpow]; exact one_sub_pow_ne_zero hq1 (by omega)
        have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
        have hval : q ^ n * (1 + q ^ n) * ((q ^ n) ^ 2 - q) /
            ((1 + q ^ n) * q * q ^ n * (1 - q ^ n * q ^ n / q)) = -1 := by
          rw [show (q ^ n) ^ 2 - q = -q * (1 - q ^ n * q ^ n / q) by field_simp [hq0]; ring]
          generalize 1 - q ^ n * q ^ n / q = d at h1mX2q ⊢
          field_simp [hq0, hqn, h1pX, h1mX2q]
        rw [hval]; ring
      rw [ht0, mul_zero, add_zero, hG1, hGn, zero_sub, neg_neg]
    · have hjlt : j + 1 ≤ n := by omega
      have hG1 : certV q n (j + 1) =
          sTermAux q n (j + 1) *
            (q ^ n * (1 + q * q ^ j) * ((q * q ^ j) ^ 2 - q) /
              ((1 + q ^ n) * q * (q * q ^ j) * (1 - q ^ n * q ^ j))) := by
        simp only [certV, show 1 ≤ j + 1 ∧ j + 1 ≤ n by omega, and_self, ↓reduceIte]
        have hp1 : q ^ (j + 1) = q * q ^ j := pow_succ' q j
        have hp2 : q ^ n * (q * q ^ j) / q = q ^ n * q ^ j := by field_simp [hq0]
        rw [hp1, hp2]
      have hG0 : certV q n j =
          sTermAux q n j *
            (q ^ n * (1 + q ^ j) * ((q ^ j) ^ 2 - q) /
              ((1 + q ^ n) * q * q ^ j * (1 - q ^ n * q ^ j / q))) := by
        simp only [certV, show 1 ≤ j ∧ j ≤ n by omega, and_self, ↓reduceIte]
      have hq2n2 : q ^ (2 * n - 2) = (q ^ n) ^ 2 / q ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hq0), ← pow_add, show 2 * n - 2 + 2 = n + n by omega,
          pow_add, sq]
      rw [hG1, hG0, sTermAux_ratio hq0 hq1 hj1 hjlt, tTermAux_of_sTermAux hq0 hq1 hj1 hjlt, hq2n2]
      have h1pX : 1 + q ^ n ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
      have h1mX2 : 1 - (q ^ n) ^ 2 ≠ 0 := by
        rw [← pow_mul, mul_comm n 2]; exact one_sub_pow_ne_zero hq1 (by omega)
      have h1mXxq : 1 - q ^ n * q ^ j / q ≠ 0 := by
        have hpow : q ^ n * q ^ j / q = q ^ (n + j - 1) := by
          rw [div_eq_iff hq0, ← pow_add, ← pow_succ, show n + j - 1 + 1 = n + j by omega]
        rw [hpow]; exact one_sub_pow_ne_zero hq1 (by omega)
      have h1mXx : 1 - q ^ n * q ^ j ≠ 0 := by
        rw [← pow_add]; exact one_sub_pow_ne_zero hq1 (by omega)
      have h1mqx2 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by
        have hpow : q * (q ^ j) ^ 2 = q ^ (2 * j + 1) := by rw [sq, ← pow_add, ← pow_succ', two_mul]
        rw [hpow]; exact one_sub_pow_ne_zero hq1 (by omega)
      have h1mq2x2 : 1 - q ^ 2 * (q ^ j) ^ 2 ≠ 0 := by
        have hpow : q ^ 2 * (q ^ j) ^ 2 = q ^ (2 * j + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow]; exact one_sub_pow_ne_zero hq1 (by omega)
      have halg := certV_alg hq0 (pow_ne_zero j hq0) (pow_ne_zero n hq0)
        h1pX h1mX2 h1mXxq h1mXx h1mqx2 h1mq2x2
      calc
        sTermAux q n j + (1 - q ^ n) * ((q ^ n) ^ 2 / q ^ 2) *
            (sTermAux q n j * (-(1 - q ^ n / q ^ j) * (1 + q ^ j) * q * q ^ j /
              ((1 - q ^ n * q ^ j / q) * (1 - (q ^ n) ^ 2) * q ^ n)))
          = sTermAux q n j * (1 + (1 - q ^ n) * ((q ^ n) ^ 2 / q ^ 2) *
              (-(1 - q ^ n / q ^ j) * (1 + q ^ j) * q * q ^ j /
                ((1 - q ^ n * q ^ j / q) * (1 - (q ^ n) ^ 2) * q ^ n))) := by ring
        _ = sTermAux q n j *
              ((q ^ n * (1 + q * q ^ j) * ((q * q ^ j) ^ 2 - q) /
                  ((1 + q ^ n) * q * (q * q ^ j) * (1 - q ^ n * q ^ j))) *
                (-(1 - q ^ n / q ^ j) * (1 - q ^ n * q ^ j) * (1 - q * q ^ j) * q * q ^ j /
                  (q ^ n * (1 - q * (q ^ j) ^ 2) * (1 - q ^ 2 * (q ^ j) ^ 2))) -
                q ^ n * (1 + q ^ j) * ((q ^ j) ^ 2 - q) /
                  ((1 + q ^ n) * q * q ^ j * (1 - q ^ n * q ^ j / q))) := by rw [← halg]
        _ = _ := by ring
  have hsum := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_telescope (certV q n) hn] at hsum
  have hGn1 : certV q n (n + 1) = 0 := by
    simp only [certV, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte]
  have hsumV : ∑ j ∈ Finset.Icc 1 n, sTermAux q n j = VpolyAux q n - sTermAux q n 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [VpolyAux]
    have hsplit : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : 0 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hsplit, Finset.sum_insert h0]
    ring
  have hsumU : ∑ j ∈ Finset.Icc 1 n, tTermAux q (n - 1) j = UpolyAux q (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero =>
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, UpolyAux, tTermAux]
        norm_num
      | succ k =>
        simp only [UpolyAux]
        have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
        have ht0 : tTermAux q (k + 1) (k + 2) = 0 := by
          simp only [tTermAux, show ¬ (1 ≤ k + 2 ∧ k + 2 ≤ k + 1) by omega, ↓reduceIte]
        rw [hsplit, Finset.sum_insert hnm, ht0, zero_add]
  have hs0 : sTermAux q n 0 = (1 + q ^ n) * (-1 : ℂ) ^ n * q ^ (n.choose 2) := by
    unfold sTermAux
    simp only [add_zero, Nat.sub_zero, qPochhammer_zero]
    rw [gaussBinom_self n (qPochhammer_self_ne_zero hq1 n), mul_one]
    have h1m : 1 - q ^ n ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
    have h2n : 1 - q ^ (2 * n) = (1 - q ^ n) * (1 + q ^ n) := by rw [two_mul, pow_add]; ring
    rw [h2n]
    field_simp [h1m]
  have hG1_val : certV q n 1 = (-1 : ℂ) ^ n * (1 - q ^ n) * q ^ (n.choose 2) := by
    simp only [certV, show 1 ≤ 1 ∧ 1 ≤ n by omega, and_self, ↓reduceIte, pow_one]
    unfold sTermAux
    rw [gaussBinom_of_le (show n - 1 ≤ n + 1 by omega),
      show n + 1 - (n - 1) = 2 by omega]
    have hp1 : qPochhammer q q (n + 1) =
        qPochhammer q q (n - 1) * (1 - q ^ n) * (1 - q ^ (n + 1)) := by
      rw [show n + 1 = (n - 1 + 1) + 1 by omega, qPochhammer_succ_right, qPochhammer_succ_right,
        ← pow_succ', ← pow_succ', show n - 1 + 1 = n by omega]
    have hp2 : qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ_right, qPochhammer_one, ← pow_succ']
    have hsign : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]; ring
    have hch : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hqpow : q ^ (n.choose 2) = q ^ ((n - 1).choose 2) * q ^ n / q := by
      rw [eq_div_iff hq0, hch, pow_add, mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
    have h2n : 1 - q ^ (2 * n) = (1 - q ^ n) * (1 + q ^ n) := by rw [two_mul, pow_add]; ring
    have hq2 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    have hqn_div : q ^ n * q / q = q ^ n := by field_simp [hq0]
    rw [hp1, hp2, qPochhammer_one, hsign, hqpow, h2n, hq2, hqn_div]
    have hne1 : qPochhammer q q (n - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    have hne2 : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
    have hne3 : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq1 one_pos
    have hne4 : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
    have hne5 : 1 + q ^ n ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
    have hne6 : 1 - q ^ n ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
    field_simp [hq0, hne1, hne2, hne3, hne4, hne5, hne6]
    ring
  have hch_succ : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  rw [hsumV, hsumU, hGn1, zero_sub, hs0, hG1_val] at hsum
  rw [hch_succ, pow_add]
  linear_combination hsum

/-- Rational-function identity behind Andrews' Lemma 11 (`p7:lem:a86-11`). -/
private theorem certU_alg {q x X : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hX0 : X ≠ 0)
    (h1mx2 : 1 - x ^ 2 ≠ 0) (h1mqx2 : 1 - q * x ^ 2 ≠ 0)
    (h1mXx : 1 - X * x ≠ 0) (h1mXxq : 1 - X * x / q ≠ 0) (h1mXxq2 : 1 - X * x / q ^ 2 ≠ 0) :
    (X * (q - X) * ((q * x) ^ 2 - q) * (q * x + q) /
        (q ^ 3 * (q * x) * (1 - X * x) * (1 - X * x / q))) *
        (-(1 - X * x) * (1 - X / x) * (1 - x) * q * x /
          (X * (1 - x ^ 2) * (1 - q * x ^ 2))) -
      X * (q - X) * (x ^ 2 - q) * (x + q) /
        (q ^ 3 * x * (1 - X * x / q) * (1 - X * x / q ^ 2)) =
    1 - (X ^ 3 / q ^ 5) *
      (q ^ 3 * x ^ 2 * (1 - X / x) * (1 - X / (q * x)) /
        (X ^ 2 * (1 - X * x / q ^ 2) * (1 - X * x / q))) := by
  have h1 : 1 - X * x / q = (q - X * x) / q := by field_simp [hq0]
  have h2 : 1 - X * x / q ^ 2 = (q ^ 2 - X * x) / q ^ 2 := by field_simp [hq0]
  have hne1 : q - X * x ≠ 0 := by intro h; apply h1mXxq; rw [h1, h, zero_div]
  have hne2 : q ^ 2 - X * x ≠ 0 := by intro h; apply h1mXxq2; rw [h2, h, zero_div]
  rw [h1, h2]
  field_simp [hq0, hx0, hX0, h1mx2, h1mqx2, h1mXx, hne1, hne2]
  ring

private theorem tTermAux_shift {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    tTermAux q n (j + 1) =
      tTermAux q n j *
        (-(1 - q ^ n * q ^ j) * (1 - q ^ n / q ^ j) * (1 - q ^ j) * q * q ^ j /
          (q ^ n * (1 - (q ^ j) ^ 2) * (1 - q * (q ^ j) ^ 2))) := by
  have hc1 : 1 ≤ j + 1 ∧ j + 1 ≤ n := ⟨by omega, hjn⟩
  have hc2 : 1 ≤ j ∧ j ≤ n := ⟨hj1, by omega⟩
  unfold tTermAux
  simp only [hc1, hc2, and_self, ↓reduceIte]
  rw [gaussBinom_of_le (show n - (j + 1) ≤ n + (j + 1) - 1 by omega),
    gaussBinom_of_le (show n - j ≤ n + j - 1 by omega)]
  rw [show n + (j + 1) - 1 - (n - (j + 1)) = 2 * j + 1 by omega,
    show n + j - 1 - (n - j) = 2 * j - 1 by omega,
    show n + (j + 1) - 1 = n + j by omega, Nat.add_sub_cancel]
  have hp_nj : qPochhammer q q (n + j) =
      qPochhammer q q (n + j - 1) * (1 - q ^ (n + j)) := by
    rw [show n + j = (n + j - 1) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show n + j - 1 + 1 = n + j by omega]
  have hp_nmsub : qPochhammer q q (n - j) =
      qPochhammer q q (n - (j + 1)) * (1 - q ^ (n - j)) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show n - (j + 1) + 1 = n - j by omega]
  have hp_2j : qPochhammer q q (2 * j + 1) =
      qPochhammer q q (2 * j - 1) * (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 1)) := by
    rw [show 2 * j + 1 = (2 * j - 1 + 1) + 1 by omega, qPochhammer_succ_right,
      qPochhammer_succ_right, ← pow_succ', ← pow_succ',
      show 2 * j - 1 + 1 = 2 * j by omega]
  have hp_j : qPochhammer q q j = qPochhammer q q (j - 1) * (1 - q ^ j) := by
    rw [show j = (j - 1) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
      show j - 1 + 1 = j by omega]
  have hsign : (-1 : ℂ) ^ (n - j) = -((-1 : ℂ) ^ (n - (j + 1))) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
  have hch : (n - j).choose 2 = (n - (j + 1)).choose 2 + (n - (j + 1)) := by
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hqpow_ch : q ^ ((n - j).choose 2) = q ^ ((n - (j + 1)).choose 2) * q ^ (n - (j + 1)) := by
    rw [hch, pow_add]
  have hq_nj : q ^ (n - j) = q ^ n / q ^ j := by
    rw [eq_div_iff (pow_ne_zero j hq0), ← pow_add, show n - j + j = n by omega]
  have hq_nj1 : q ^ (n - (j + 1)) = q ^ n / (q * q ^ j) := by
    rw [eq_div_iff (mul_ne_zero hq0 (pow_ne_zero j hq0)), ← pow_succ', ← pow_add,
      show n - (j + 1) + (j + 1) = n by omega]
  have hq_nx : q ^ (n + j) = q ^ n * q ^ j := pow_add q n j
  have hq_2j : q ^ (2 * j) = (q ^ j) ^ 2 := by rw [two_mul, pow_add, ← sq]
  have hq_2j1 : q ^ (2 * j + 1) = q * (q ^ j) ^ 2 := by rw [pow_succ', two_mul, pow_add, ← sq]
  rw [hp_nj, hp_nmsub, hp_2j, hp_j, hsign, hqpow_ch, hq_nj, hq_nj1, hq_nx, hq_2j, hq_2j1]
  have hne1 : qPochhammer q q (n - (j + 1)) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne2 : qPochhammer q q (2 * j - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
  have hne3 : 1 - (q ^ j) ^ 2 ≠ 0 := by rw [← hq_2j]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne4 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by rw [← hq_2j1]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne5 : 1 - q ^ n / q ^ j ≠ 0 := by rw [← hq_nj]; exact one_sub_pow_ne_zero hq1 (by omega)
  have hne5' : q ^ j - q ^ n ≠ 0 := by
    intro h; apply hne5; rw [sub_eq_zero, eq_div_iff (pow_ne_zero j hq0), one_mul]
    linear_combination h
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  field_simp [hq0, hqj, hqn, hne1, hne2, hne3, hne4, hne5, hne5']

private theorem tTermAux_sub2 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    tTermAux q (n - 2) j =
      tTermAux q n j *
        (q ^ 3 * (q ^ j) ^ 2 * (1 - q ^ n / q ^ j) * (1 - q ^ n / (q * q ^ j)) /
          ((q ^ n) ^ 2 * (1 - q ^ n * q ^ j / q ^ 2) * (1 - q ^ n * q ^ j / q))) := by
  by_cases hj_last : j = n - 1
  · subst j
    have hL : tTermAux q (n - 2) (n - 1) = 0 := by
      simp only [tTermAux, show ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega, ↓reduceIte]
    have hfac : 1 - q ^ n / (q * q ^ (n - 1)) = 0 := by
      rw [← pow_succ', show n - 1 + 1 = n by omega, div_self (pow_ne_zero n hq0), sub_self]
    rw [hL, hfac, mul_zero, zero_div, mul_zero]
  · have hjle : j ≤ n - 2 := by omega
    have hc1 : 1 ≤ j ∧ j ≤ n - 2 := ⟨hj1, hjle⟩
    have hc2 : 1 ≤ j ∧ j ≤ n := ⟨hj1, by omega⟩
    unfold tTermAux
    simp only [hc1, hc2, and_self, ↓reduceIte]
    rw [gaussBinom_of_le (show n - 2 - j ≤ n - 2 + j - 1 by omega),
      gaussBinom_of_le (show n - j ≤ n + j - 1 by omega)]
    rw [show n - 2 + j - 1 - (n - 2 - j) = 2 * j - 1 by omega,
      show n + j - 1 - (n - j) = 2 * j - 1 by omega,
      show n - 2 + j - 1 = n + j - 3 by omega]
    have hp_nj : qPochhammer q q (n + j - 1) =
        qPochhammer q q (n + j - 3) * (1 - q ^ (n + j - 2)) * (1 - q ^ (n + j - 1)) := by
      rw [show n + j - 1 = (n + j - 3 + 1) + 1 by omega, qPochhammer_succ_right,
        qPochhammer_succ_right, ← pow_succ', ← pow_succ',
        show n + j - 3 + 1 = n + j - 2 by omega, show n + j - 2 + 1 = n + j - 1 by omega]
    have hp_nmsub : qPochhammer q q (n - j) =
        qPochhammer q q (n - 2 - j) * (1 - q ^ (n - 1 - j)) * (1 - q ^ (n - j)) := by
      rw [show n - j = (n - 2 - j + 1) + 1 by omega, qPochhammer_succ_right,
        qPochhammer_succ_right, ← pow_succ', ← pow_succ',
        show n - 2 - j + 1 = n - 1 - j by omega, show n - 1 - j + 1 = n - j by omega]
    have hsign : (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ (n - 2 - j) := by
      rw [show n - j = (n - 2 - j) + 2 by omega, pow_add]; norm_num
    have hch : (n - j).choose 2 = (n - 2 - j).choose 2 + (n - 2 - j) + (n - 1 - j) := by
      have h1 : n - j = (n - 2 - j) + 2 := by omega
      have h2 : n - 1 - j = (n - 2 - j) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ ((n - 2 - j) + 1) 1, Nat.choose_one_right,
        Nat.choose_succ_succ (n - 2 - j) 1, Nat.choose_one_right]
      ring
    have hqpow_ch : q ^ ((n - j).choose 2) =
        q ^ ((n - 2 - j).choose 2) * q ^ (n - 2 - j) * q ^ (n - 1 - j) := by
      rw [hch, pow_add, pow_add]
    have hq_nj : q ^ (n - j) = q ^ n / q ^ j := by
      rw [eq_div_iff (pow_ne_zero j hq0), ← pow_add, show n - j + j = n by omega]
    have hq_nj1 : q ^ (n - 1 - j) = q ^ n / (q * q ^ j) := by
      rw [eq_div_iff (mul_ne_zero hq0 (pow_ne_zero j hq0)), ← pow_succ', ← pow_add,
        show n - 1 - j + (j + 1) = n by omega]
    have hq_nj2 : q ^ (n - 2 - j) = q ^ n / (q ^ 2 * q ^ j) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hq0) (pow_ne_zero j hq0)),
        ← pow_add, ← pow_add, show n - 2 - j + (2 + j) = n by omega]
    have hq_add1 : q ^ (n + j - 1) = q ^ n * q ^ j / q := by
      rw [eq_div_iff hq0, ← pow_succ, ← pow_add, show n + j - 1 + 1 = n + j by omega]
    have hq_add2 : q ^ (n + j - 2) = q ^ n * q ^ j / q ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hq0), ← pow_add, ← pow_add, show n + j - 2 + 2 = n + j by omega]
    rw [hp_nj, hp_nmsub, hsign, hqpow_ch, hq_nj, hq_nj1, hq_nj2, hq_add1, hq_add2]
    have hne1 : qPochhammer q q (n - 2 - j) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    have hne2 : qPochhammer q q (2 * j - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    have hne3 : 1 - q ^ n * q ^ j / q ≠ 0 := by
      rw [← hq_add1]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : 1 - q ^ n * q ^ j / q ^ 2 ≠ 0 := by
      rw [← hq_add2]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne5 : 1 - q ^ n / q ^ j ≠ 0 := by rw [← hq_nj]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne6 : 1 - q ^ n / (q * q ^ j) ≠ 0 := by
      rw [← hq_nj1]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne3' : q - q ^ n * q ^ j ≠ 0 := by
      intro h; apply hne3; rw [sub_eq_zero, eq_div_iff hq0, one_mul]; linear_combination h
    have hne4' : q ^ 2 - q ^ n * q ^ j ≠ 0 := by
      intro h; apply hne4; rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hq0), one_mul]
      linear_combination h
    have hne5' : q ^ j - q ^ n ≠ 0 := by
      intro h; apply hne5; rw [sub_eq_zero, eq_div_iff (pow_ne_zero j hq0), one_mul]
      linear_combination h
    have hne6' : q * q ^ j - q ^ n ≠ 0 := by
      intro h; apply hne6; rw [sub_eq_zero, eq_div_iff (mul_ne_zero hq0 (pow_ne_zero j hq0)),
        one_mul]; linear_combination h
    have hne6'' : q ^ j * q - q ^ n ≠ 0 := by rwa [mul_comm]
    have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
    field_simp [hq0, hqj, hqn, hne1, hne2, hne3, hne4, hne5, hne6, hne3', hne4', hne5', hne6',
      hne6'']

/-- Certificate `G(j) = t_n(j) y(q^j)` for Andrews' Lemma 11 (`p7:lem:a86-11`). -/
private noncomputable def certU (q : ℂ) (n j : ℕ) : ℂ :=
  if 1 ≤ j ∧ j ≤ n then
    tTermAux q n j *
      (q ^ n * (q - q ^ n) * ((q ^ j) ^ 2 - q) * (q ^ j + q) /
        (q ^ 3 * q ^ j * (1 - q ^ n * q ^ j / q) * (1 - q ^ n * q ^ j / q ^ 2)))
  else 0

private theorem Tpoly_rec (q : ℂ) {m : ℕ} (hm : 2 ≤ m) :
    Tpoly q m = q ^ (m - 1) * Tpoly q (m - 2) + 2 := by
  unfold Tpoly
  have hsplit : Finset.range (m + 1) =
      insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0nm : 0 ∉ insert m (Finset.Icc 1 (m - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hmnm : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0nm, Finset.sum_insert hmnm]
  simp only [zero_mul, Nat.sub_self, mul_zero, pow_zero]
  have hmid : ∑ i ∈ Finset.Icc 1 (m - 1), q ^ (i * (m - i)) =
      q ^ (m - 1) * ∑ k ∈ Finset.range (m - 2 + 1), q ^ (k * (m - 2 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro k _; omega
    · intro i hi
      obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
      rw [← pow_add]
      congr 1
      have h1 : i * (m - i) = (i - 1 + 1) * (m - 1 - (i - 1)) := by
        congr 1 <;> omega
      have h2 : (i - 1) * (m - 2 - (i - 1)) + (i - 1) = (i - 1) * (m - 1 - (i - 1)) := by
        have : m - 1 - (i - 1) = (m - 2 - (i - 1)) + 1 := by omega
        rw [this, mul_add, mul_one]
      have h3 : (i - 1 + 1) * (m - 1 - (i - 1)) =
          (i - 1) * (m - 1 - (i - 1)) + (m - 1 - (i - 1)) := by ring
      omega
  rw [hmid]; ring

private theorem U_closed_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n ≥ 2, UpolyAux q n - q ^ (3 * n - 5) * UpolyAux q (n - 2) =
      -((-1 : ℂ) ^ n) * 2 * q ^ (n.choose 2)) ∧
    (∀ n ≥ 1, UpolyAux q n =
      (-1 : ℂ) ^ (n - 1) * q ^ (n.choose 2) * Tpoly q (n - 1)) := by
  have hrec : ∀ n ≥ 2, UpolyAux q n - q ^ (3 * n - 5) * UpolyAux q (n - 2) =
      -((-1 : ℂ) ^ n) * 2 * q ^ (n.choose 2) := by
    intro n hn
    have hstep : ∀ j ∈ Finset.Icc 1 n,
        tTermAux q n j - q ^ (3 * n - 5) * tTermAux q (n - 2) j =
          certU q n (j + 1) - certU q n j := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      by_cases hjeq : j = n
      · subst j
        have ht0 : tTermAux q (n - 2) n = 0 := by
          simp only [tTermAux, show ¬ (1 ≤ n ∧ n ≤ n - 2) by omega, ↓reduceIte]
        have hG1 : certU q n (n + 1) = 0 := by
          simp only [certU, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte]
        have hGn : certU q n n = -tTermAux q n n := by
          simp only [certU, show 1 ≤ n ∧ n ≤ n by omega, and_self, ↓reduceIte]
          have h1 : 1 - q ^ n * q ^ n / q = (q - (q ^ n) ^ 2) / q := by
            field_simp [hq0]
          have h2 : 1 - q ^ n * q ^ n / q ^ 2 = (q - q ^ n) * (q + q ^ n) / q ^ 2 := by
            field_simp [hq0]; ring
          have hne1 : 1 - q ^ n * q ^ n / q ≠ 0 := by
            have hp : q ^ n * q ^ n / q = q ^ (2 * n - 1) := by
              rw [div_eq_iff hq0, ← pow_add, ← pow_succ, show 2 * n - 1 + 1 = n + n by omega]
            rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
          have hne2 : 1 - q ^ n * q ^ n / q ^ 2 ≠ 0 := by
            have hp : q ^ n * q ^ n / q ^ 2 = q ^ (2 * n - 2) := by
              rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add, ← pow_add,
                show 2 * n - 2 + 2 = n + n by omega]
            rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
          have hne1' : q - (q ^ n) ^ 2 ≠ 0 := by
            intro h; apply hne1; rw [h1, h, zero_div]
          have hne2' : (q - q ^ n) * (q + q ^ n) ≠ 0 := by
            intro h; apply hne2; rw [h2, h, zero_div]
          have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
          have hval : q ^ n * (q - q ^ n) * ((q ^ n) ^ 2 - q) * (q ^ n + q) /
              (q ^ 3 * q ^ n * (1 - q ^ n * q ^ n / q) * (1 - q ^ n * q ^ n / q ^ 2)) = -1 := by
            rw [h1, h2]
            have hq2_ne : q - q ^ n ≠ 0 := left_ne_zero_of_mul hne2'
            have hq2p_ne : q + q ^ n ≠ 0 := right_ne_zero_of_mul hne2'
            field_simp [hq0, hqn, hne1', hq2_ne, hq2p_ne]
            ring
          rw [hval]; ring
        rw [ht0, mul_zero, sub_zero, hG1, hGn, zero_sub, neg_neg]
      · have hjlt : j + 1 ≤ n := by omega
        have hG1 : certU q n (j + 1) =
            tTermAux q n (j + 1) *
              (q ^ n * (q - q ^ n) * ((q * q ^ j) ^ 2 - q) * (q * q ^ j + q) /
                (q ^ 3 * (q * q ^ j) * (1 - q ^ n * q ^ j) * (1 - q ^ n * q ^ j / q))) := by
          simp only [certU, show 1 ≤ j + 1 ∧ j + 1 ≤ n by omega, and_self, ↓reduceIte]
          have hp1 : q ^ (j + 1) = q * q ^ j := pow_succ' q j
          have hp2 : q ^ n * (q * q ^ j) / q = q ^ n * q ^ j := by field_simp [hq0]
          have hp3 : q ^ n * (q * q ^ j) / q ^ 2 = q ^ n * q ^ j / q := by field_simp [hq0]
          rw [hp1, hp2, hp3]
        have hG0 : certU q n j =
            tTermAux q n j *
              (q ^ n * (q - q ^ n) * ((q ^ j) ^ 2 - q) * (q ^ j + q) /
                (q ^ 3 * q ^ j * (1 - q ^ n * q ^ j / q) * (1 - q ^ n * q ^ j / q ^ 2))) := by
          simp only [certU, show 1 ≤ j ∧ j ≤ n by omega, and_self, ↓reduceIte]
        have hq3n5 : q ^ (3 * n - 5) = (q ^ n) ^ 3 / q ^ 5 := by
          rw [eq_div_iff (pow_ne_zero 5 hq0), ← pow_mul, ← pow_add,
            show 3 * n - 5 + 5 = n * 3 by omega]
        rw [hG1, hG0, tTermAux_shift hq0 hq1 hj1 hjlt, tTermAux_sub2 hq0 hq1 hn hj1 hjlt, hq3n5]
        have h1mx2 : 1 - (q ^ j) ^ 2 ≠ 0 := by
          rw [← pow_mul, mul_comm j 2]; exact one_sub_pow_ne_zero hq1 (by omega)
        have h1mqx2 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by
          have hp : q * (q ^ j) ^ 2 = q ^ (2 * j + 1) := by
            rw [← pow_mul, mul_comm j 2, ← pow_succ']
          rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
        have h1mXx : 1 - q ^ n * q ^ j ≠ 0 := by
          rw [← pow_add]; exact one_sub_pow_ne_zero hq1 (by omega)
        have h1mXxq : 1 - q ^ n * q ^ j / q ≠ 0 := by
          have hp : q ^ n * q ^ j / q = q ^ (n + j - 1) := by
            rw [div_eq_iff hq0, ← pow_add, ← pow_succ, show n + j - 1 + 1 = n + j by omega]
          rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
        have h1mXxq2 : 1 - q ^ n * q ^ j / q ^ 2 ≠ 0 := by
          have hp : q ^ n * q ^ j / q ^ 2 = q ^ (n + j - 2) := by
            rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add, ← pow_add,
              show n + j - 2 + 2 = n + j by omega]
          rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
        have halg := certU_alg hq0 (pow_ne_zero j hq0) (pow_ne_zero n hq0)
          h1mx2 h1mqx2 h1mXx h1mXxq h1mXxq2
        calc
          tTermAux q n j - (q ^ n) ^ 3 / q ^ 5 *
              (tTermAux q n j * (q ^ 3 * (q ^ j) ^ 2 * (1 - q ^ n / q ^ j) *
                (1 - q ^ n / (q * q ^ j)) /
                ((q ^ n) ^ 2 * (1 - q ^ n * q ^ j / q ^ 2) * (1 - q ^ n * q ^ j / q))))
            = tTermAux q n j * (1 - (q ^ n) ^ 3 / q ^ 5 *
                (q ^ 3 * (q ^ j) ^ 2 * (1 - q ^ n / q ^ j) * (1 - q ^ n / (q * q ^ j)) /
                  ((q ^ n) ^ 2 * (1 - q ^ n * q ^ j / q ^ 2) * (1 - q ^ n * q ^ j / q)))) := by
                ring
          _ = tTermAux q n j *
                ((q ^ n * (q - q ^ n) * ((q * q ^ j) ^ 2 - q) * (q * q ^ j + q) /
                    (q ^ 3 * (q * q ^ j) * (1 - q ^ n * q ^ j) * (1 - q ^ n * q ^ j / q))) *
                  (-(1 - q ^ n * q ^ j) * (1 - q ^ n / q ^ j) * (1 - q ^ j) * q * q ^ j /
                    (q ^ n * (1 - (q ^ j) ^ 2) * (1 - q * (q ^ j) ^ 2))) -
                  q ^ n * (q - q ^ n) * ((q ^ j) ^ 2 - q) * (q ^ j + q) /
                    (q ^ 3 * q ^ j * (1 - q ^ n * q ^ j / q) * (1 - q ^ n * q ^ j / q ^ 2))) := by
                rw [← halg]
          _ = _ := by ring
    have hsum := Finset.sum_congr rfl hstep
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_telescope (certU q n) (by omega)] at hsum
    have hGn1 : certU q n (n + 1) = 0 := by
      simp only [certU, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte]
    have hsumU1 : ∑ j ∈ Finset.Icc 1 n, tTermAux q n j = UpolyAux q n := by
      cases n with
      | zero => omega
      | succ m => rfl
    have hsumU2 : ∑ j ∈ Finset.Icc 1 n, tTermAux q (n - 2) j = UpolyAux q (n - 2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hsub : 2 + k - 2 = k := by omega
      rw [hsub]
      cases k with
      | zero =>
        simp only [add_zero, UpolyAux]
        apply Finset.sum_eq_zero
        intro j _
        simp only [tTermAux, show ¬ (1 ≤ j ∧ j ≤ 0) by omega, ↓reduceIte]
      | succ m =>
        simp only [UpolyAux]
        have hsplit : Finset.Icc 1 (2 + (m + 1)) =
            insert (2 + (m + 1)) (insert (1 + (m + 1)) (Finset.Icc 1 (m + 1))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm1 : 2 + (m + 1) ∉ insert (1 + (m + 1)) (Finset.Icc 1 (m + 1)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnm2 : 1 + (m + 1) ∉ Finset.Icc 1 (m + 1) := by
          simp only [Finset.mem_Icc]; omega
        have ht1 : tTermAux q (m + 1) (2 + (m + 1)) = 0 := by
          simp only [tTermAux, show ¬ (1 ≤ 2 + (m + 1) ∧ 2 + (m + 1) ≤ m + 1) by omega, ↓reduceIte]
        have ht2 : tTermAux q (m + 1) (1 + (m + 1)) = 0 := by
          simp only [tTermAux, show ¬ (1 ≤ 1 + (m + 1) ∧ 1 + (m + 1) ≤ m + 1) by omega, ↓reduceIte]
        rw [hsplit, Finset.sum_insert hnm1, Finset.sum_insert hnm2, ht1, ht2, zero_add, zero_add]
    have hG1_val : certU q n 1 = (-1 : ℂ) ^ n * 2 * q ^ (n.choose 2) := by
      simp only [certU, show 1 ≤ 1 ∧ 1 ≤ n by omega, and_self, ↓reduceIte, pow_one]
      unfold tTermAux
      simp only [show 1 ≤ 1 ∧ 1 ≤ n by omega, and_self, ↓reduceIte, Nat.add_sub_cancel,
        Nat.sub_self, qPochhammer_zero, mul_one]
      rw [gaussBinom_of_le (show n - 1 ≤ n by omega), show n - (n - 1) = 1 by omega]
      have hp1 : qPochhammer q q n = qPochhammer q q (n - 1) * (1 - q ^ n) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [qPochhammer_succ_right, ← pow_succ', show n - 1 + 1 = n by omega]
      have hsign : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hch : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hqpow : q ^ (n.choose 2) = q ^ ((n - 1).choose 2) * q ^ n / q := by
        rw [eq_div_iff hq0, hch, pow_add, mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
      have hdiv1 : q ^ n * q / q = q ^ n := by field_simp [hq0]
      have hdiv2 : 1 - q ^ n * q / q ^ 2 = (q - q ^ n) / q := by field_simp [hq0]
      have hne_qsub : q - q ^ n ≠ 0 := by
        have hp : q ^ n * q / q ^ 2 = q ^ (n - 1) := by
          rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_succ, ← pow_add,
            show n - 1 + 2 = n + 1 by omega]
        have hne : 1 - q ^ n * q / q ^ 2 ≠ 0 := by
          rw [hp]; exact one_sub_pow_ne_zero hq1 (by omega)
        intro h; apply hne; rw [hdiv2, h, zero_div]
      rw [hp1, qPochhammer_one, hsign, hqpow, hdiv1, hdiv2]
      have hne1 : qPochhammer q q (n - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
      have hne2 : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
      have hne3 : 1 - q ^ n ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
      field_simp [hq0, hne1, hne2, hne3, hne_qsub]
      ring
    rw [hsumU1, hsumU2, hGn1, hG1_val] at hsum
    linear_combination hsum
  refine ⟨hrec, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hU1 : UpolyAux q 1 = 1 := by
        simp only [UpolyAux, Finset.Icc_self, Finset.sum_singleton, tTermAux, le_refl, and_self,
          ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, qPochhammer_zero, pow_zero,
          Nat.choose_zero_succ, mul_one]
        exact gaussBinom_zero 1 (qPochhammer_self_ne_zero hq1 1)
      have hT0 : Tpoly q 0 = 1 := by simp [Tpoly]
      rw [hU1, hT0]
      simp
    | 2 =>
      have hU2 : UpolyAux q 2 = -2 * q := by
        simp only [UpolyAux]
        have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
        rw [hI, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
        have ht1 : tTermAux q 2 1 = -(1 + q) := by
          simp only [tTermAux, show 1 ≤ 1 ∧ 1 ≤ 2 by omega, and_self, ↓reduceIte,
            show 2 + 1 - 1 = 2 by rfl, show 2 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl,
            qPochhammer_zero, mul_one, pow_one, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero]
          rw [gaussBinom_of_le (by omega : 1 ≤ 2), show 2 - 1 = 1 by rfl,
            show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ_right, qPochhammer_one, ← pow_succ']
          have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
          have hsq : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
          rw [hsq]; field_simp [h1q]
        have ht2 : tTermAux q 2 2 = 1 - q := by
          simp only [tTermAux, show 1 ≤ 2 ∧ 2 ≤ 2 by omega, and_self, ↓reduceIte,
            show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl, qPochhammer_one, pow_zero,
            Nat.choose_zero_succ, mul_one]
          rw [gaussBinom_zero _ (qPochhammer_self_ne_zero hq1 _), one_mul]
        rw [ht1, ht2]; ring
      have hT1 : Tpoly q 1 = 2 := by
        simp only [Tpoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        norm_num
      rw [hU2, hT1]
      simp only [show 2 - 1 = 1 by rfl, show (2 : ℕ).choose 2 = 1 by rfl, pow_one]
      ring
    | m + 3 =>
      have hrec_m := hrec (m + 3) (by omega)
      have hih := ih (m + 1) (by omega) (by omega)
      have hT := Tpoly_rec q (show 2 ≤ m + 2 by omega)
      simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 1 - 1 = m by omega] at hrec_m hih hT ⊢
      have hpow_eq : q ^ (3 * (m + 3) - 5) * q ^ ((m + 1).choose 2) =
          q ^ ((m + 3).choose 2) * q ^ (m + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have h1 : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        have h2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        omega
      have hsign_eq : (-1 : ℂ) ^ (m + 3) = -((-1 : ℂ) ^ (m + 2)) := by rw [pow_succ]; ring
      have hsign_m : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + 2) := by rw [pow_add]; norm_num
      have hU_eq : UpolyAux q (m + 3) =
          q ^ (3 * (m + 3) - 5) * UpolyAux q (m + 1) -
            (-1 : ℂ) ^ (m + 3) * 2 * q ^ ((m + 3).choose 2) := by
        linear_combination hrec_m
      rw [hU_eq, hih, hT, hsign_eq, hsign_m]
      calc
        q ^ (3 * (m + 3) - 5) * ((-1 : ℂ) ^ (m + 2) * q ^ (m + 1).choose 2 * Tpoly q m) -
            -((-1 : ℂ) ^ (m + 2)) * 2 * q ^ (m + 3).choose 2
          = (-1 : ℂ) ^ (m + 2) *
              (q ^ (3 * (m + 3) - 5) * q ^ (m + 1).choose 2) * Tpoly q m +
              (-1 : ℂ) ^ (m + 2) * q ^ (m + 3).choose 2 * 2 := by ring
        _ = (-1 : ℂ) ^ (m + 2) *
              (q ^ (m + 3).choose 2 * q ^ (m + 1)) * Tpoly q m +
              (-1 : ℂ) ^ (m + 2) * q ^ (m + 3).choose 2 * 2 := by rw [hpow_eq]
        _ = (-1 : ℂ) ^ (m + 2) * q ^ (m + 3).choose 2 * (q ^ (m + 1) * Tpoly q m + 2) := by ring

private noncomputable def andrewsA0Aux (q : ℂ) (n : ℕ) : ℂ := VpolyAux q n

private noncomputable def andrewsA1Aux (q : ℂ) (n : ℕ) : ℂ := (1 - q ^ (2 * n)) * UpolyAux q n

private noncomputable def andrewsA2Aux (q : ℂ) (n : ℕ) : ℂ :=
  (UpolyAux q (n + 1) - q ^ (2 * n) * UpolyAux q n) / (1 - q)

private noncomputable def andrewsB0Aux (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n)

private noncomputable def andrewsB1Aux (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => qPochhammer q q n / qPochhammer q q (2 * n + 1)

private noncomputable def andrewsB2Aux (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n + 1)

private theorem three_pairs_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    BaileyPair 1 q (andrewsA0Aux q) (andrewsB0Aux q) ∧
    BaileyPair 1 q (andrewsA1Aux q) (andrewsB1Aux q) ∧
    BaileyPair q q (andrewsA2Aux q) (andrewsB2Aux q) := by
  have ha1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h; rw [one_mul] at h
    exact one_sub_pow_ne_zero hq1 (Nat.succ_pos k) (sub_eq_zero.mpr h.symm)
  have haq : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
    intro k h; rw [← pow_succ'] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
  refine ⟨?_, ?_, ?_⟩
  · -- i = 0, a = 1
    rw [BaileyPair_alpha_of_beta hq0 hq1 one_ne_zero ha1]
    intro n
    cases n with
    | zero => simp [andrewsA0Aux, VpolyAux, andrewsB0Aux, baileyInvCoeff]
    | succ m =>
      simp only [andrewsA0Aux, VpolyAux]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [sTermAux, baileyInvCoeff, Nat.succ_ne_zero, false_and, ↓reduceIte, one_mul,
        andrewsB0Aux]
      rw [gaussBinom_of_le (show m + 1 - j ≤ m + 1 + j by omega),
        show m + 1 + j - (m + 1 - j) = 2 * j by omega]
      have hp : qPochhammer q q (m + 1 + j) =
          qPochhammer q q (m + j) * (1 - q ^ (m + 1 + j)) := by
        rw [show m + 1 + j = (m + j) + 1 by omega, qPochhammer_succ_right, ← pow_succ']
      have hidx : m + 1 + j - 1 = m + j := by omega
      rw [hp, hidx]
      have hne1 : qPochhammer q q (m + 1 - j) ≠ 0 := qPochhammer_self_ne_zero hq1 _
      have hne2 : qPochhammer q q (2 * j) ≠ 0 := qPochhammer_self_ne_zero hq1 _
      have hne3 : 1 - q ^ (m + 1 + j) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
      field_simp [hne1, hne2, hne3]
  · -- i = 1, a = 1
    rw [BaileyPair_alpha_of_beta hq0 hq1 one_ne_zero ha1]
    intro n
    cases n with
    | zero => simp [andrewsA1Aux, UpolyAux, andrewsB1Aux]
    | succ m =>
      simp only [andrewsA1Aux, UpolyAux, Finset.mul_sum]
      have hsplit : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0nm : 0 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert h0nm, andrewsB1Aux, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      cases j with
      | zero => omega
      | succ k =>
        simp only [tTermAux, show 1 ≤ k + 1 ∧ k + 1 ≤ m + 1 by omega, and_self, ↓reduceIte,
          baileyInvCoeff, Nat.succ_ne_zero, one_mul, andrewsB1Aux, Nat.add_sub_cancel]
        rw [gaussBinom_of_le (show m + 1 - (k + 1) ≤ m + 1 + (k + 1) - 1 by omega),
          show m + 1 + (k + 1) - 1 - (m + 1 - (k + 1)) = 2 * k + 1 by omega]
        ring
  · -- i = 2, a = q
    rw [BaileyPair_alpha_of_beta hq0 hq1 hq0 haq]
    intro n
    cases n with
    | zero =>
      simp only [andrewsA2Aux, UpolyAux, zero_add, Finset.Icc_self, Finset.sum_singleton,
        tTermAux, le_refl, and_self, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
        qPochhammer_zero, pow_zero, Nat.choose_zero_succ, mul_one, mul_zero, sub_zero,
        Finset.range_one, baileyInvCoeff, andrewsB2Aux, qPochhammer_one, div_one]
      rw [gaussBinom_zero 1 (qPochhammer_self_ne_zero hq1 1), one_mul]
    | succ m =>
      set n : ℕ := m + 1
      have hU_diff : UpolyAux q (n + 1) - q ^ (2 * n) * UpolyAux q n =
          ∑ k ∈ Finset.range (n + 1),
            (tTermAux q (n + 1) (k + 1) - q ^ (2 * n) * tTermAux q n (k + 1)) := by
        have hUn1 : UpolyAux q (n + 1) =
            ∑ k ∈ Finset.range (n + 1), tTermAux q (n + 1) (k + 1) := by
          simp only [UpolyAux]
          refine Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; omega
          · intro k _; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
        have hUn : UpolyAux q n =
            ∑ k ∈ Finset.range (n + 1), tTermAux q n (k + 1) := by
          rw [Finset.sum_range_succ,
            show tTermAux q n (n + 1) = 0 by
              simp only [tTermAux, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte],
            add_zero]
          dsimp only [n]
          simp only [UpolyAux]
          refine Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; omega
          · intro k _; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
        rw [hUn1, hUn, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [andrewsA2Aux]
      rw [hU_diff, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hbailey_term :
          baileyInvCoeff q q n k *
              (((-1 : ℂ) ^ (n - k) * q ^ ((n - k).choose 2)) / qPochhammer q q (n - k)) *
              andrewsB2Aux q k =
            ((1 - q ^ (2 * n + 1)) / (1 - q)) *
              (qPochhammer q q (n + k) * qPochhammer q q k /
                (qPochhammer q q (n - k) * qPochhammer q q (2 * k + 1))) *
              (-1 : ℂ) ^ (n - k) * q ^ ((n - k).choose 2) := by
        simp only [baileyInvCoeff, show ¬ (n = 0 ∧ k = 0) by omega, ↓reduceIte, andrewsB2Aux]
        have hqq : qPochhammer q q (n + k) = (1 - q) * qPochhammer (q * q) q (n + k - 1) := by
          conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega]
          exact qPochhammer_succ_left q q (n + k - 1)
        have hqpow : q * q ^ (2 * n) = q ^ (2 * n + 1) := (pow_succ' q (2 * n)).symm
        rw [hqpow, hqq]
        have hne1 : qPochhammer q q (n - k) ≠ 0 := qPochhammer_self_ne_zero hq1 _
        have hne2 : qPochhammer q q (2 * k + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
        field_simp [h1q, hne1, hne2]
      rw [hbailey_term, div_eq_iff h1q]
      by_cases hkeq : k = n
      · subst k
        have ht0 : tTermAux q n (n + 1) = 0 := by
          simp only [tTermAux, show ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) by omega, ↓reduceIte]
        have ht1 : tTermAux q (n + 1) (n + 1) = qPochhammer q q n := by
          simp only [tTermAux, show 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 by omega, and_self, ↓reduceIte,
            Nat.sub_self, Nat.add_sub_cancel, pow_zero, Nat.choose_zero_succ, mul_one]
          rw [gaussBinom_zero _ (qPochhammer_self_ne_zero hq1 _), one_mul]
        rw [ht0, mul_zero, sub_zero, ht1, Nat.sub_self, qPochhammer_zero, pow_zero,
          Nat.choose_zero_succ, pow_zero, mul_one, mul_one, one_mul]
        have hp : qPochhammer q q (2 * n + 1) =
            qPochhammer q q (n + n) * (1 - q ^ (2 * n + 1)) := by
          rw [two_mul, qPochhammer_succ_right, ← pow_succ', ← two_mul]
        rw [hp]
        have hne1 : qPochhammer q q (n + n) ≠ 0 := qPochhammer_self_ne_zero hq1 _
        have hne2 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
        field_simp [h1q, hne1, hne2]
      · have hklt : k + 1 ≤ n := by omega
        simp only [tTermAux, show 1 ≤ k + 1 ∧ k + 1 ≤ n + 1 by omega,
          show 1 ≤ k + 1 ∧ k + 1 ≤ n by omega, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [gaussBinom_of_le (show n + 1 - (k + 1) ≤ n + 1 + (k + 1) - 1 by omega),
          gaussBinom_of_le (show n - (k + 1) ≤ n + (k + 1) - 1 by omega)]
        rw [show n + 1 + (k + 1) - 1 = n + k + 1 by omega,
          show n + 1 - (k + 1) = n - k by omega,
          show n + k + 1 - (n - k) = 2 * k + 1 by omega,
          show n + (k + 1) - 1 = n + k by omega,
          show n + k - (n - (k + 1)) = 2 * k + 1 by omega]
        have hp1 : qPochhammer q q (n + k + 1) =
            qPochhammer q q (n + k) * (1 - q ^ (n + k + 1)) := by
          rw [qPochhammer_succ_right, ← pow_succ']
        have hp2 : qPochhammer q q (n - k) =
            qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, qPochhammer_succ_right, ← pow_succ',
            show n - (k + 1) + 1 = n - k by omega]
        have hsign : (-1 : ℂ) ^ (n - k) = -((-1 : ℂ) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        have hch : (n - k).choose 2 = (n - (k + 1)).choose 2 + (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.choose_succ_succ,
            Nat.choose_one_right]; ring
        have hqpow_ch : q ^ ((n - k).choose 2) =
            q ^ ((n - (k + 1)).choose 2) * q ^ (n - (k + 1)) := by rw [hch, pow_add]
        have hq_id : (1 - q ^ (n + k + 1)) * q ^ (n - (k + 1)) +
            q ^ (2 * n) * (1 - q ^ (n - k)) =
            q ^ (n - (k + 1)) * (1 - q ^ (2 * n + 1)) := by
          have h1 : q ^ (n + k + 1) * q ^ (n - (k + 1)) = q ^ (2 * n) := by
            rw [← pow_add]; congr 1; omega
          have h2 : q ^ (2 * n) * q ^ (n - k) = q ^ (n - (k + 1)) * q ^ (2 * n + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          linear_combination -h1 - h2
        rw [hp1, hp2, hsign, hqpow_ch]
        have hne1 : qPochhammer q q (n - (k + 1)) ≠ 0 := qPochhammer_self_ne_zero hq1 _
        have hne2 : qPochhammer q q (2 * k + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
        have hne3 : 1 - q ^ (n - k) ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
        calc
          qPochhammer q q (n + k) * (1 - q ^ (n + k + 1)) /
              (qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) * qPochhammer q q (2 * k + 1)) *
              qPochhammer q q k * -((-1 : ℂ) ^ (n - (k + 1))) *
              (q ^ (n - (k + 1)).choose 2 * q ^ (n - (k + 1))) -
            q ^ (2 * n) *
              (qPochhammer q q (n + k) /
                (qPochhammer q q (n - (k + 1)) * qPochhammer q q (2 * k + 1)) *
                qPochhammer q q k * (-1 : ℂ) ^ (n - (k + 1)) * q ^ (n - (k + 1)).choose 2)
            = -(qPochhammer q q (n + k) * qPochhammer q q k * (-1 : ℂ) ^ (n - (k + 1)) *
                q ^ (n - (k + 1)).choose 2 /
                (qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) *
                  qPochhammer q q (2 * k + 1))) *
                ((1 - q ^ (n + k + 1)) * q ^ (n - (k + 1)) +
                  q ^ (2 * n) * (1 - q ^ (n - k))) := by
              field_simp [hne1, hne2, hne3]; ring
          _ = -(qPochhammer q q (n + k) * qPochhammer q q k * (-1 : ℂ) ^ (n - (k + 1)) *
                q ^ (n - (k + 1)).choose 2 /
                (qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) *
                  qPochhammer q q (2 * k + 1))) *
                (q ^ (n - (k + 1)) * (1 - q ^ (2 * n + 1))) := by rw [hq_id]
          _ = (1 - q ^ (2 * n + 1)) / (1 - q) *
                (qPochhammer q q (n + k) * qPochhammer q q k /
                  (qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) *
                    qPochhammer q q (2 * k + 1))) *
                -((-1 : ℂ) ^ (n - (k + 1))) *
                (q ^ (n - (k + 1)).choose 2 * q ^ (n - (k + 1))) * (1 - q) := by
              field_simp [h1q, hne1, hne2, hne3]

private theorem Tpoly'_eq (q : ℂ) {n : ℕ} (hn : 1 ≤ n) : Tpoly' q n = Tpoly q n - 2 := by
  unfold Tpoly' Tpoly
  have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  have h0nm : 0 ∉ insert n (Finset.Ioo 0 n) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
  have hnnm : n ∉ Finset.Ioo 0 n := by simp
  rw [hsplit, Finset.sum_insert h0nm, Finset.sum_insert hnnm]
  simp only [zero_mul, Nat.sub_self, mul_zero, pow_zero]
  ring

private theorem pairs_of_Andrews_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n, andrewsA0Aux q n = alpha0 q n) ∧
    (∀ n ≥ 1, andrewsA1Aux q n = alpha1 q (n - 1)) ∧
    (∀ n, andrewsA2Aux q n = alpha2 q n / (1 - q)) ∧
    (∀ n, ∑ r ∈ Finset.range (n + 1), alpha0 q r * gaussBinom (2 * n) (n - r) q =
      qPochhammer q q n) ∧
    (∀ n, ∑ r ∈ Finset.range (n + 1), alpha1 q r * gaussBinom (2 * n + 2) (n - r) q =
      qPochhammer q q n * (1 - q ^ (2 * n + 2))) ∧
    (∀ n, ∑ r ∈ Finset.range (n + 1), alpha2 q r * gaussBinom (2 * n + 1) (n - r) q =
      qPochhammer q q n) ∧
    BaileyPair 1 q (alpha0 q) (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n)) ∧
    BaileyPair (q ^ 2) q (fun n ↦ alpha1 q n / ((1 - q) * (1 - q ^ 2)))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) ∧
    BaileyPair q q (fun n ↦ alpha2 q n / (1 - q))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
  have hU := (U_closed_aux hq0 hq1).2
  have h3 := three_pairs_aux hq0 hq1
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq1 (by norm_num)
  have hA0 : ∀ n, andrewsA0Aux q n = alpha0 q n := by
    intro n
    match n with
    | 0 =>
      simp [andrewsA0Aux, VpolyAux, alpha0, Tpoly, Tpoly']
    | 1 =>
      have hV1 := V_of_U_aux hq0 hq1 (show 1 ≤ 1 by omega)
      simp only [andrewsA0Aux, hV1, Nat.sub_self, UpolyAux, mul_zero, sub_zero, alpha0, pow_one,
        show (2 : ℕ).choose 2 = 1 by rfl, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero, one_mul]
      have hT1 : Tpoly q 1 = 2 := by
        simp only [Tpoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        norm_num
      have hT1' : Tpoly' q 1 = 0 := by
        simp [Tpoly', show Finset.Ioo 0 1 = ∅ by decide]
      rw [hT1, hT1']; ring
    | m + 2 =>
      have hV := V_of_U_aux hq0 hq1 (show 1 ≤ m + 2 by omega)
      have hUm := hU (m + 1) (by omega)
      have hT' := Tpoly'_eq q (show 1 ≤ m + 2 by omega)
      have hTrec := Tpoly_rec q (show 2 ≤ m + 2 by omega)
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 1 - 1 = m by omega, show 2 * (m + 2) - 2 = 2 * m + 2 by omega] at hV hUm hTrec
      simp only [andrewsA0Aux, hV, hUm, alpha0, hT', hTrec]
      have hch1 : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hch2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hp1 : q ^ ((m + 3).choose 2) = q ^ ((m + 2).choose 2) * q ^ (m + 2) := by
        rw [hch1, pow_add]
      have hp2 : q ^ (2 * m + 2) * q ^ ((m + 1).choose 2) =
          q ^ ((m + 2).choose 2) * q ^ (m + 1) := by
        rw [← pow_add, ← pow_add, hch2]; congr 1; omega
      have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + 2) := by rw [pow_add]; norm_num
      rw [hsign]
      calc
        (-1 : ℂ) ^ (m + 2) * 2 * q ^ (m + 2 + 1).choose 2 -
            (1 - q ^ (m + 2)) * q ^ (2 * m + 2) *
              ((-1 : ℂ) ^ (m + 2) * q ^ (m + 1).choose 2 * Tpoly q m)
          = (-1 : ℂ) ^ (m + 2) * (2 * (q ^ (m + 2).choose 2 * q ^ (m + 2)) -
              (1 - q ^ (m + 2)) * (q ^ (2 * m + 2) * q ^ (m + 1).choose 2) * Tpoly q m) := by
            rw [← hp1]; ring
        _ = (-1 : ℂ) ^ (m + 2) * (2 * (q ^ (m + 2).choose 2 * q ^ (m + 2)) -
              (1 - q ^ (m + 2)) * (q ^ (m + 2).choose 2 * q ^ (m + 1)) * Tpoly q m) := by
            rw [hp2]
        _ = (-1 : ℂ) ^ (m + 2) *
              ((q ^ (m + 2).choose 2 * q ^ (m + 2)) * (q ^ (m + 1) * Tpoly q m + 2) -
                q ^ (m + 2).choose 2 * (q ^ (m + 1) * Tpoly q m + 2 - 2)) := by ring
        _ = _ := by rw [← hp1]
  have hA1 : ∀ n ≥ 1, andrewsA1Aux q n = alpha1 q (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [andrewsA1Aux, Nat.succ_sub_one, alpha1, hU (m + 1) (by omega),
      show 2 * (m + 1) = 2 * m + 2 by omega]
    ring
  have hA2 : ∀ n, andrewsA2Aux q n = alpha2 q n / (1 - q) := by
    intro n
    cases n with
    | zero =>
      simp only [andrewsA2Aux, zero_add, UpolyAux, Finset.Icc_self, Finset.sum_singleton,
        tTermAux, le_refl, and_self, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
        qPochhammer_zero, pow_zero, Nat.choose_zero_succ, mul_one, mul_zero, sub_zero, alpha2]
      rw [gaussBinom_zero 1 (qPochhammer_self_ne_zero hq1 1)]
      simp [Tpoly]
    | succ m =>
      simp only [andrewsA2Aux, hU (m + 2) (by omega), hU (m + 1) (by omega),
        show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, alpha2]
      have hsign : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
      have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hp : q ^ (2 * (m + 1)) * q ^ ((m + 1).choose 2) =
          q ^ ((m + 2).choose 2) * q ^ (m + 1) := by
        rw [← pow_add, ← pow_add, hch]; congr 1; omega
      rw [hsign]
      congr 1
      calc
        -((-1 : ℂ) ^ m) * q ^ (m + 2).choose 2 * Tpoly q (m + 1) -
            q ^ (2 * (m + 1)) * ((-1 : ℂ) ^ m * q ^ (m + 1).choose 2 * Tpoly q m)
          = -((-1 : ℂ) ^ m) * (q ^ (m + 2).choose 2 * Tpoly q (m + 1) +
              (q ^ (2 * (m + 1)) * q ^ (m + 1).choose 2) * Tpoly q m) := by ring
        _ = -((-1 : ℂ) ^ m) * (q ^ (m + 2).choose 2 * Tpoly q (m + 1) +
              (q ^ (m + 2).choose 2 * q ^ (m + 1)) * Tpoly q m) := by rw [hp]
        _ = -((-1 : ℂ) ^ m) * q ^ (m + 2).choose 2 *
              (Tpoly q (m + 1) + q ^ (m + 1) * Tpoly q m) := by ring
  have hbp0 : BaileyPair 1 q (alpha0 q) (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n)) := by
    have h := h3.1
    rwa [show andrewsA0Aux q = alpha0 q from funext hA0] at h
  have hbp2 : BaileyPair q q (fun n ↦ alpha2 q n / (1 - q))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
    have h := h3.2.2
    rwa [show andrewsA2Aux q = (fun n ↦ alpha2 q n / (1 - q)) from funext hA2] at h
  have hbp1 : BaileyPair (q ^ 2) q (fun n ↦ alpha1 q n / ((1 - q) * (1 - q ^ 2)))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
    intro m
    have h := h3.2.1 (m + 1)
    simp only [andrewsB1Aux] at h
    dsimp only
    rw [h]
    have hsplit : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0nm : 0 ∉ Finset.Icc 1 (m + 1) := by simp
    have hA1_0 : andrewsA1Aux q 0 = 0 := by simp [andrewsA1Aux, UpolyAux]
    rw [hsplit, Finset.sum_insert h0nm, hA1_0, zero_div, zero_add]
    refine Finset.sum_nbij' (fun r ↦ r - 1) (fun s ↦ s + 1) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
    · intro s hs; simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro s _; omega
    · intro r hr
      obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
      rw [hA1 r hr1, one_mul, show m + 1 - r = m - (r - 1) by omega]
      have hp : qPochhammer q q (m + 1 + r) =
          (1 - q) * (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (m + (r - 1)) := by
        have h1 : qPochhammer q q (m + 1 + r) =
            (1 - q) * qPochhammer (q * q) q (m + r) := by
          rw [show m + 1 + r = (m + r) + 1 by omega]
          exact qPochhammer_succ_left q q (m + r)
        have h2 : qPochhammer (q * q) q (m + r) =
            (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (m + (r - 1)) := by
          rw [show m + r = (m + (r - 1)) + 1 by omega, show q * q = q ^ 2 by ring]
          exact qPochhammer_succ_left (q ^ 2) q (m + (r - 1))
        rw [h1, h2]; ring
      rw [hp]
      have hne1 : qPochhammer q q (m - (r - 1)) ≠ 0 := qPochhammer_self_ne_zero hq1 _
      have hne2 : qPochhammer (q ^ 2 * q) q (m + (r - 1)) ≠ 0 := by
        apply qPochhammer_ne_zero; intro k _
        have hpow : q ^ 2 * q * q ^ k = q ^ (k + 3) := by
          rw [← pow_succ, ← pow_add, add_comm]
        rw [hpow]
        intro heq
        exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr heq.symm)
      field_simp [h1q, h1q2, hne1, hne2]
  have hS0 : ∀ n, ∑ r ∈ Finset.range (n + 1), alpha0 q r * gaussBinom (2 * n) (n - r) q =
      qPochhammer q q n := by
    intro n
    have h := (BaileyPair_finite hq1 _ _).1.mp hbp0 n
    rw [h]
    exact mul_div_cancel₀ _ (qPochhammer_self_ne_zero hq1 (2 * n))
  have hS2 : ∀ n, ∑ r ∈ Finset.range (n + 1), alpha2 q r * gaussBinom (2 * n + 1) (n - r) q =
      qPochhammer q q n := by
    intro n
    have h := (BaileyPair_finite hq1 _ _).2.1.mp hbp2 n
    have hmul := congrArg (fun x ↦ (1 - q) * x) h
    rw [Finset.mul_sum] at hmul
    have hL : (∑ r ∈ Finset.range (n + 1),
          (1 - q) * (alpha2 q r / (1 - q) * gaussBinom (2 * n + 1) (n - r) q)) =
        ∑ r ∈ Finset.range (n + 1), alpha2 q r * gaussBinom (2 * n + 1) (n - r) q := by
      apply Finset.sum_congr rfl; intro r _; field_simp [h1q]
    rw [hL] at hmul
    rw [hmul]
    have hne : qPochhammer q q (2 * n + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    field_simp [h1q, hne]
  have hS1 : ∀ n, ∑ r ∈ Finset.range (n + 1), alpha1 q r * gaussBinom (2 * n + 2) (n - r) q =
      qPochhammer q q n * (1 - q ^ (2 * n + 2)) := by
    intro n
    have h := ((BaileyPair_finite hq1 _ _).2.2 2).mp hbp1 n
    have hmul := congrArg (fun x ↦ ((1 - q) * (1 - q ^ 2)) * x) h
    rw [Finset.mul_sum] at hmul
    have hL : (∑ r ∈ Finset.range (n + 1),
          (1 - q) * (1 - q ^ 2) *
            (alpha1 q r / ((1 - q) * (1 - q ^ 2)) * gaussBinom (2 * n + 2) (n - r) q)) =
        ∑ r ∈ Finset.range (n + 1), alpha1 q r * gaussBinom (2 * n + 2) (n - r) q := by
      apply Finset.sum_congr rfl; intro r _; field_simp [h1q, h1q2]
    rw [hL] at hmul
    rw [hmul]
    have hp2 : qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ_right, qPochhammer_one, ← pow_succ']
    have hp2n2 : qPochhammer q q (2 * n + 2) =
        qPochhammer q q (2 * n + 1) * (1 - q ^ (2 * n + 2)) := by
      rw [qPochhammer_succ_right, ← pow_succ']
    rw [hp2, hp2n2]
    have hne : qPochhammer q q (2 * n + 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    field_simp [h1q, h1q2, hne]
  exact ⟨hA0, hA1, hA2, hS0, hS1, hS2, hbp0, hbp1, hbp2⟩

end SeventhAux

end MockTheta.BaileyChain

namespace MockTheta.SeventhOrder

open MockTheta.BaileyChain

private theorem gaussBinom_zero_base {N k : ℕ} (hk : k ≤ N) : gaussBinom N k 0 = 1 := by
  rw [gaussBinom_of_le hk, qPochhammer_zero_left, qPochhammer_zero_left, qPochhammer_zero_left]
  simp

private theorem alpha0_zero_eq (r : ℕ) : alpha0 0 r = if r = 0 then 1 else 0 := by
  match r with
  | 0 => simp [alpha0, Tpoly, Tpoly']
  | 1 =>
    simp only [alpha0, Nat.one_ne_zero, ↓reduceIte, pow_one, show (1 + 1).choose 2 = 1 by rfl,
      show (1 : ℕ).choose 2 = 0 by rfl, zero_mul, sub_eq_zero, pow_zero, one_mul]
    simp [Tpoly', show Finset.Ioo 0 1 = ∅ by decide]
  | m + 2 =>
    have h1 : 0 < (m + 2).choose 2 := by
      have h : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      omega
    have h2 : 0 < (m + 2 + 1).choose 2 := by
      have h : (m + 2 + 1).choose 2 = (m + 2).choose 2 + (m + 2) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      omega
    simp [alpha0, zero_pow h1.ne', zero_pow h2.ne']

private theorem alpha1_zero_eq (r : ℕ) : alpha1 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [alpha1, Tpoly]
  | succ m =>
    have h : 0 < (m + 1 + 1).choose 2 := by
      have h' : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      omega
    simp [alpha1, zero_pow h.ne']

private theorem alpha2_zero_eq (r : ℕ) : alpha2 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [alpha2, Tpoly]
  | succ m =>
    have h : 0 < (m + 2).choose 2 := by
      have h' : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      omega
    simp [alpha2, zero_pow h.ne']

/-! ### Row 8.9.2: `SeventhOrder`'s three seventh-order Bailey pairs (`p7:prop:bp7`, `p4:prop:BP`) -/

/-- **Proposition 8.9.2 / 5.2.9** (`p7:prop:bp7`, `p4:prop:BP`, first pair `(BP_0)`).
For `‖q‖ < 1`, `∑_{r=0}^n A^{(0)}_r [2n; n-r]_q = (q)_n` for all `n`, and equivalently
`(A^{(0)}, (q)_n / (q)_{2n})` is a Bailey pair relative to `a = 1`. -/
theorem baileyPair_F0 {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha0 q r * gaussBinom (2 * n) (n - r) q =
        qPochhammer q q n) ∧
    BaileyPair 1 q (alpha0 q) (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n)) := by
  by_cases hq0 : q = 0
  · subst hq0
    constructor
    · intro n
      rw [Finset.sum_eq_single 0]
      · rw [alpha0_zero_eq, if_pos rfl, one_mul, gaussBinom_zero_base (by omega),
          qPochhammer_zero_left]
      · intro r _ hr; rw [alpha0_zero_eq, if_neg hr, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    · intro n
      rw [Finset.sum_eq_single 0]
      · simp [alpha0_zero_eq, qPochhammer_zero_left]
      · intro r _ hr; simp [alpha0_zero_eq, hr]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  · obtain ⟨_, _, _, hS0, _, _, hbp0, _, _⟩ := MockTheta.BaileyChain.pairs_of_Andrews_aux hq0 hq
    exact ⟨hS0, hbp0⟩

/-- **Proposition 8.9.2 / 5.2.9** (`p7:prop:bp7`, `p4:prop:BP`, second pair `(BP_1)`).
For `‖q‖ < 1`, `∑_{r=0}^n A^{(1)}_r [2n+2; n-r]_q = (q)_n (1 - q^{2n+2})` for all `n`, and
equivalently `(A^{(1)} / ((1 - q)(1 - q^2)), (q)_n / (q)_{2n+1})` is a Bailey pair relative
to `a = q^2`. -/
theorem baileyPair_F1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha1 q r * gaussBinom (2 * n + 2) (n - r) q =
        qPochhammer q q n * (1 - q ^ (2 * n + 2))) ∧
    BaileyPair (q ^ 2) q (fun n ↦ alpha1 q n / ((1 - q) * (1 - q ^ 2)))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    constructor
    · intro n
      rw [Finset.sum_eq_single 0]
      · rw [alpha1_zero_eq, if_pos rfl, one_mul, gaussBinom_zero_base (by omega),
          qPochhammer_zero_left, zero_pow (by omega), sub_zero, mul_one]
      · intro r _ hr; rw [alpha1_zero_eq, if_neg hr, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    · intro n
      rw [Finset.sum_eq_single 0]
      · simp [alpha1_zero_eq, qPochhammer_zero_left]
      · intro r _ hr; simp [alpha1_zero_eq, hr]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  · obtain ⟨_, _, _, _, hS1, _, _, hbp1, _⟩ := MockTheta.BaileyChain.pairs_of_Andrews_aux hq0 hq
    exact ⟨hS1, hbp1⟩

/-- **Proposition 8.9.2 / 5.2.9** (`p7:prop:bp7`, `p4:prop:BP`, third pair `(BP_2)`).
For `‖q‖ < 1`, `∑_{r=0}^n A^{(2)}_r [2n+1; n-r]_q = (q)_n` for all `n`, and equivalently
`(A^{(2)} / (1 - q), (q)_n / (q)_{2n+1})` is a Bailey pair relative to `a = q`. -/
theorem baileyPair_F2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha2 q r * gaussBinom (2 * n + 1) (n - r) q =
        qPochhammer q q n) ∧
    BaileyPair q q (fun n ↦ alpha2 q n / (1 - q))
      (fun n ↦ qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    constructor
    · intro n
      rw [Finset.sum_eq_single 0]
      · rw [alpha2_zero_eq, if_pos rfl, one_mul, gaussBinom_zero_base (by omega),
          qPochhammer_zero_left]
      · intro r _ hr; rw [alpha2_zero_eq, if_neg hr, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    · intro n
      rw [Finset.sum_eq_single 0]
      · simp [alpha2_zero_eq, qPochhammer_zero_left]
      · intro r _ hr; simp [alpha2_zero_eq, hr]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  · obtain ⟨_, _, _, _, _, hS2, _, _, hbp2⟩ := MockTheta.BaileyChain.pairs_of_Andrews_aux hq0 hq
    exact ⟨hS2, hbp2⟩

end MockTheta.SeventhOrder

namespace MockTheta.BaileyChain

open MockTheta.SeventhOrder (Tpoly Tpoly' alpha0 alpha1 alpha2)

namespace Seventh

/-- Left-hand side `S_0(n) = ∑_{r=0}^n A^{(0)}_r [2n; n-r]_q` of `(BP_0)`. -/
noncomputable def S0 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha0 q r * gaussBinom (2 * n) (n - r) q

/-- Left-hand side `S_1(n) = ∑_{r=0}^n A^{(1)}_r [2n+2; n-r]_q` of `(BP_1)`. -/
noncomputable def S1 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha1 q r * gaussBinom (2 * n + 2) (n - r) q

/-- Left-hand side `S_2(n) = ∑_{r=0}^n A^{(2)}_r [2n+1; n-r]_q` of `(BP_2)`. -/
noncomputable def S2 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha2 q r * gaussBinom (2 * n + 1) (n - r) q

end Seventh

/-! ### Row 8.9.3: Recurrence reduction (`p7:prop:bprec`) -/

/-- **Proposition 8.9.3** (`p7:prop:bprec`). Each of `(BP_0)`, `(BP_2)`, `(BP_1)` holds for
all `n : ℕ` if and only if the corresponding sum `S_i(n)` satisfies its initial value and
first-order recurrence. -/
theorem BP0_iff_recurrence {q : ℂ} (hq : ‖q‖ < 1) :
    ((∀ n, Seventh.S0 q n = qPochhammer q q n) ↔
      Seventh.S0 q 0 = 1 ∧
        ∀ n, Seventh.S0 q (n + 1) = (1 - q ^ (n + 1)) * Seventh.S0 q n) ∧
    ((∀ n, Seventh.S2 q n = qPochhammer q q n) ↔
      Seventh.S2 q 0 = 1 ∧
        ∀ n, Seventh.S2 q (n + 1) = (1 - q ^ (n + 1)) * Seventh.S2 q n) ∧
    ((∀ n, Seventh.S1 q n = qPochhammer q q n * (1 - q ^ (2 * n + 2))) ↔
      Seventh.S1 q 0 = 1 - q ^ 2 ∧
        ∀ n, Seventh.S1 q (n + 1) =
          (1 - q ^ (n + 1)) * ((1 - q ^ (2 * n + 4)) / (1 - q ^ (2 * n + 2))) *
            Seventh.S1 q n) := by
  have hiff : ∀ {f g : ℕ → ℂ} {r : ℕ → ℂ} {c0 : ℂ},
      g 0 = c0 → (∀ n, g (n + 1) = r n * g n) →
      ((∀ n, f n = g n) ↔ f 0 = c0 ∧ ∀ n, f (n + 1) = r n * f n) := by
    intro f g r c0 hg0 hgr
    constructor
    · intro h
      refine ⟨by rw [h 0, hg0], fun n ↦ by rw [h (n + 1), h n, hgr n]⟩
    · rintro ⟨hf0, hfr⟩ n
      induction n with
      | zero => rw [hf0, hg0]
      | succ n ih => rw [hfr n, hgr n, ih]
  have hqrec : ∀ n, qPochhammer q q (n + 1) = (1 - q ^ (n + 1)) * qPochhammer q q n := by
    intro n
    rw [qPochhammer_succ_right, ← pow_succ', mul_comm]
  refine ⟨hiff (qPochhammer_zero q q) hqrec, hiff (qPochhammer_zero q q) hqrec,
    hiff (by simp) (fun n ↦ ?_)⟩
  rw [hqrec n]
  have hne : 1 - q ^ (2 * n + 2) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
  have h4 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
  rw [h4]
  field_simp [hne]

namespace Seventh

/-! ### Row 8.9.5: Andrews' sums `U_n` and `V_n` (`p7:def:uvw`) -/

/-- Term `t_n(j)` in Andrews' sum `U_n` (`p7:def:uvw`), `0` outside `1 ≤ j ≤ n`. -/
noncomputable def tTerm (q : ℂ) (n j : ℕ) : ℂ :=
  if 1 ≤ j ∧ j ≤ n then
    gaussBinom (n + j - 1) (n - j) q * qPochhammer q q (j - 1) *
      (-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)
  else 0

/-- **Definition 8.9.5** (`p7:def:uvw`). Andrews' sum `U_n` (`U_0 = 0`). -/
noncomputable def Upoly (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ∑ j ∈ Finset.Icc 1 (n + 1), tTerm q (n + 1) j

/-- Term `s_n(j)` in Andrews' sum `V_n` (`p7:def:uvw`) for `n ≥ 1`, `0 ≤ j ≤ n`. -/
noncomputable def sTerm (q : ℂ) (n j : ℕ) : ℂ :=
  (1 - q ^ (2 * n)) * gaussBinom (n + j) (n - j) q *
    (qPochhammer q q j / (1 - q ^ (n + j))) *
    (-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)

/-- **Definition 8.9.5** (`p7:def:uvw`). Andrews' sum `V_n` (`V_0 = 1`). -/
noncomputable def Vpoly (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ∑ j ∈ Finset.range (n + 2), sTerm q (n + 1) j

/-! ### Row 8.9.6: Certificate for `V_n` in terms of `U_{n-1}` (`p7:lem:a86-10`) -/

private theorem Upoly_eq_aux (q : ℂ) (n : ℕ) : Upoly q n = UpolyAux q n := by
  cases n <;> rfl

private theorem Vpoly_eq_aux (q : ℂ) (n : ℕ) : Vpoly q n = VpolyAux q n := by
  cases n <;> rfl

/-- **Lemma 8.9.6** (`p7:lem:a86-10`). For `n ≥ 1`,
`V_n = (-1)^n * 2 q^{C(n+1, 2)} - (1 - q^n) q^{2n-2} U_{n-1}`. -/
theorem V_of_U {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    Vpoly q n =
      (-1 : ℂ) ^ n * 2 * q ^ ((n + 1).choose 2) -
        (1 - q ^ n) * q ^ (2 * n - 2) * Upoly q (n - 1) := by
  rw [Vpoly_eq_aux, Upoly_eq_aux]
  exact V_of_U_aux hq0 hq1 hn

/-! ### Row 8.9.7: Andrews' Lemma 11 in closed form (`p7:lem:a86-11`) -/

/-- **Lemma 8.9.7** (`p7:lem:a86-11`). Recurrence `U_n - q^{3n-5} U_{n-2} = -(-1)^n 2 q^{C(n,2)}`
for `n ≥ 2`, and closed form `U_n = (-1)^{n-1} q^{C(n,2)} T_{n-1}` for `n ≥ 1`. -/
theorem U_closed {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n ≥ 2, Upoly q n - q ^ (3 * n - 5) * Upoly q (n - 2) =
      -((-1 : ℂ) ^ n) * 2 * q ^ (n.choose 2)) ∧
    (∀ n ≥ 1, Upoly q n =
      (-1 : ℂ) ^ (n - 1) * q ^ (n.choose 2) * Tpoly q (n - 1)) := by
  simpa only [Upoly_eq_aux] using U_closed_aux hq0 hq1

/-! ### Row 8.9.8: Andrews' Lemma 12 (`p7:thm:a86-12`) -/

/-- Andrews' `𝒜_n(0) = V_n` (`p7:thm:a86-12`). -/
noncomputable def andrewsA0 (q : ℂ) (n : ℕ) : ℂ := Vpoly q n

/-- Andrews' `𝒜_n(1) = (1 - q^{2n}) U_n` (`p7:thm:a86-12`). -/
noncomputable def andrewsA1 (q : ℂ) (n : ℕ) : ℂ := (1 - q ^ (2 * n)) * Upoly q n

/-- Andrews' `𝒜_n(2) = (U_{n+1} - q^{2n} U_n) / (1 - q)` (`p7:thm:a86-12`). -/
noncomputable def andrewsA2 (q : ℂ) (n : ℕ) : ℂ :=
  (Upoly q (n + 1) - q ^ (2 * n) * Upoly q n) / (1 - q)

/-- Andrews' `ℬ_n(0) = (q)_n / (q)_{2n}` (`p7:thm:a86-12`). -/
noncomputable def andrewsB0 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n)

/-- Andrews' `ℬ_n(1) = (q)_{n-1} / (q)_{2n-1}` for `n ≥ 1`, `0` at `n = 0` (`p7:thm:a86-12`). -/
noncomputable def andrewsB1 (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => qPochhammer q q n / qPochhammer q q (2 * n + 1)

/-- Andrews' `ℬ_n(2) = (q)_n / (q)_{2n+1}` (`p7:thm:a86-12`). -/
noncomputable def andrewsB2 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n + 1)

private theorem andrewsB1_eq_aux (q : ℂ) (n : ℕ) : andrewsB1 q n = andrewsB1Aux q n := by
  cases n <;> rfl

/-- **Theorem 8.9.8** (`p7:thm:a86-12`). `(𝒜(i), ℬ(i))` is a Bailey pair relative to
`a = 1` for `i = 0, 1` and relative to `a = q` for `i = 2`. -/
theorem three_pairs {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    BaileyPair 1 q (andrewsA0 q) (andrewsB0 q) ∧
    BaileyPair 1 q (andrewsA1 q) (andrewsB1 q) ∧
    BaileyPair q q (andrewsA2 q) (andrewsB2 q) := by
  have h := three_pairs_aux hq0 hq1
  have hA0 : andrewsA0 q = andrewsA0Aux q := funext fun n ↦ Vpoly_eq_aux q n
  have hA1 : andrewsA1 q = andrewsA1Aux q := funext fun n ↦ by
    simp only [andrewsA1, andrewsA1Aux, Upoly_eq_aux]
  have hA2 : andrewsA2 q = andrewsA2Aux q := funext fun n ↦ by
    simp only [andrewsA2, andrewsA2Aux, Upoly_eq_aux]
  have hB0 : andrewsB0 q = andrewsB0Aux q := rfl
  have hB1 : andrewsB1 q = andrewsB1Aux q := funext fun n ↦ andrewsB1_eq_aux q n
  have hB2 : andrewsB2 q = andrewsB2Aux q := rfl
  simpa only [hA0, hA1, hA2, hB0, hB1, hB2] using h

/-! ### Row 8.9.9: Identification with `SeventhOrder`'s data (`p7:prop:a86-7id`) -/

/-- **Proposition 8.9.9** (`p7:prop:a86-7id`). Identification of Andrews' `𝒜(i)` with `SeventhOrder`'s
`A^{(i)}`, and the resulting finite Bailey-pair identities `(BP_0)`, `(BP_1)`, `(BP_2)`. -/
theorem pairs_of_Andrews {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n, andrewsA0 q n = alpha0 q n) ∧
    (∀ n ≥ 1, andrewsA1 q n = alpha1 q (n - 1)) ∧
    (∀ n, andrewsA2 q n = alpha2 q n / (1 - q)) ∧
    (∀ n, S0 q n = qPochhammer q q n) ∧
    (∀ n, S1 q n = qPochhammer q q n * (1 - q ^ (2 * n + 2))) ∧
    (∀ n, S2 q n = qPochhammer q q n) := by
  obtain ⟨hA0, hA1, hA2, hS0, hS1, hS2, _, _, _⟩ := pairs_of_Andrews_aux hq0 hq1
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, fun n ↦ ?_, hS0, hS1, hS2⟩
  · rw [show andrewsA0 q n = andrewsA0Aux q n from Vpoly_eq_aux q n]; exact hA0 n
  · rw [show andrewsA1 q n = andrewsA1Aux q n by
      simp only [andrewsA1, andrewsA1Aux, Upoly_eq_aux]]
    exact hA1 n hn
  · rw [show andrewsA2 q n = andrewsA2Aux q n by
      simp only [andrewsA2, andrewsA2Aux, Upoly_eq_aux]]
    exact hA2 n

end Seventh

end MockTheta.BaileyChain
