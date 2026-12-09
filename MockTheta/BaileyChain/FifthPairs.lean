import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.BaileyChain.Bailey

/-!
# The four fifth order Bailey pairs

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.10 The four fifth order pairs.

Proves that `FifthOrder`'s data give four fifth order Bailey pairs (`p7:prop:bp5`), reduces the pair
property to a recurrence (`p7:prop:bp5rec`), proves Andrews' two-parameter Bailey pair family
(Lemma 1, Lemma 2, Theorem 3 and Theorem 4 of Andrews 1986), and identifies the four fifth order
pairs as specialisations (`p7:prop:a86-id`).

## Main declarations
* `MockTheta.BaileyChain.Fifth.alpha_f0`, `alpha_f1`, `alpha_F0`, `alpha_F1` — `FifthOrder`'s data
  (`p7:def:p5data`).
* `MockTheta.BaileyChain.Fifth.four_pairs` — the four Bailey pairs.
* `MockTheta.BaileyChain.Fifth.BPf0_iff_recurrence` — recurrence reduction.
* `MockTheta.BaileyChain.Andrews86.pair_one`, `lemma_two`, `thm_three`, `thm_four` — Andrews' family.
* `MockTheta.BaileyChain.Fifth.four_pairs_of_Andrews` — the specialisation.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `8.10.1`, `8.10.2`,
`8.10.3`, `8.10.4`, `8.10.5`, `8.10.6`, `8.10.7`, `8.10.8`.
-/

namespace MockTheta.BaileyChain

namespace Fifth

/-! ### Row 8.10.1: `FifthOrder`'s `c_n`, `e_n` and `α`-sequences (`p7:def:p5data`) -/

/-- **Definition 8.10.1** (`p7:def:p5data`).
`c_n(q) = ∑_{|j| ≤ n} (-1)^j q^{n^2 - j^2}`. -/
noncomputable def cPoly (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    (-1 : ℂ) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)

/-- **Definition 8.10.1** (`p7:def:p5data`).
`e_n(q) = ∑_{|j| ≤ n} q^{2n^2 + n - 2j^2 - j}`. -/
def ePoly (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    q ^ ((2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j).toNat)

/-- Sequence `α^{(f₀)}_n` (`p7:def:p5data`, with `c_{-1} = 0`). -/
noncomputable def alpha_f0 (q : ℂ) : ℕ → ℂ
  | 0 => cPoly q 0
  | n + 1 =>
    q ^ ((n + 2).choose 2) * cPoly q (n + 1) -
      q ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) * cPoly q n

/-- Sequence `α^{(f₁)}_n` (`p7:def:p5data`). -/
noncomputable def alpha_f1 (q : ℂ) (n : ℕ) : ℂ :=
  q ^ ((n + 1).choose 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) * cPoly q n

/-- Sequence `α^{(F₀)}_n` (`p7:def:p5data`, with `e_{-1} = 0`). -/
def alpha_F0 (q : ℂ) : ℕ → ℂ
  | 0 => ePoly q 0
  | n + 1 =>
    (-1 : ℂ) ^ (n + 1) *
      (q ^ ((n + 1) ^ 2 + (n + 1)) * ePoly q (n + 1) -
        q ^ ((n + 1) ^ 2 + n) * ePoly q n)

/-- Sequence `α^{(F₁)}_n` (`p7:def:p5data`). -/
noncomputable def alpha_F1 (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) * ((1 + q ^ (2 * n + 1)) / (1 + q)) * ePoly q n

/-! ### Private auxiliary proofs for Section 8.10 (declared ahead of `four_pairs`) -/

private theorem one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 - q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by rw [sub_eq_zero.mp h |>.symm, norm_one]
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
  linarith

private noncomputable def andrewsBAux (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * qPochhammer b q n * q ^ (-(n.choose 2 : ℤ)) * a ^ (-(n : ℤ)) /
    (qPochhammer q q n * qPochhammer (b * q) q n)

private noncomputable def andrewsAAux (a b q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    ((-1 : ℂ) ^ (n + 1) * qPochhammer (a * q) q n * (1 - a * q ^ (2 * (n + 1))) *
      q ^ ((n + 1).choose 2) / qPochhammer (b * q) q (n + 1)) *
      ∑ j ∈ Finset.range (n + 2),
        qPochhammer b q j * q ^ ((j : ℤ) * (1 - (n + 1 : ℤ))) * a ^ (-(j : ℤ)) /
          qPochhammer q q j

private theorem qPochhammer_mul_q_eq_prod_Icc (b q : ℂ) (N : ℕ) :
    qPochhammer (b * q) q N = ∏ i ∈ Finset.Icc 1 N, (1 - b * q ^ i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [qPochhammer_succ_right, ih, hsplit, Finset.prod_insert hnm, mul_assoc, ← pow_succ',
      mul_comm]

private theorem qPochhammer_inv_neg_prod {q : ℂ} (hq0 : q ≠ 0) (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, (1 - q ^ (-(k : ℤ))) =
      (-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * qPochhammer q q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.prod_insert hnm, ih, qPochhammer_succ_right,
      show q * q ^ m = q ^ (m + 1) from (pow_succ' q m).symm]
    have hfac : 1 - q ^ (-((m + 1 : ℕ) : ℤ)) =
        (-1 : ℂ) * q ^ (-((m + 1 : ℕ) : ℤ)) * (1 - q ^ (m + 1)) := by
      have hmul : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (m + 1) = 1 := by
        rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      linear_combination -hmul
    have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]; ring
    have hqexp : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) =
        q ^ (-(((m + 2).choose 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq0]
      congr 1
      rw [hch]
      push_cast
      ring
    rw [hfac, pow_succ' (-1 : ℂ) m]
    calc
      (-1 : ℂ) * q ^ (-((m + 1 : ℕ) : ℤ)) * (1 - q ^ (m + 1)) *
          ((-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * qPochhammer q q m)
        = (-1 : ℂ) * (-1 : ℂ) ^ m *
            (q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) *
            (qPochhammer q q m * (1 - q ^ (m + 1))) := by ring
      _ = (-1 : ℂ) * (-1 : ℂ) ^ m * q ^ (-(((m + 2).choose 2 : ℕ) : ℤ)) *
            (qPochhammer q q m * (1 - q ^ (m + 1))) := by rw [hqexp]

private theorem qPochhammer_rev_neg {a q : ℂ} (ha0 : a ≠ 0) (hq0 : q ≠ 0) (N m : ℕ) :
    qPochhammer ((q ^ (1 - (N : ℤ)) / a) * q ^ (-(m : ℤ))) q m =
      (-1 : ℂ) ^ m * a ^ (-(m : ℤ)) * q ^ (-((m * N : ℕ) : ℤ) - (m.choose 2 : ℤ)) *
        qPochhammer (a * q ^ N) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ_left]
    have hshift : (q ^ (1 - (N : ℤ)) / a) * q ^ (-((m + 1 : ℕ) : ℤ)) * q =
        (q ^ (1 - (N : ℤ)) / a) * q ^ (-(m : ℤ)) := by
      calc
        (q ^ (1 - (N : ℤ)) / a) * q ^ (-((m + 1 : ℕ) : ℤ)) * q
          = (q ^ (1 - (N : ℤ)) / a) * (q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (1 : ℤ)) := by
            rw [mul_assoc, zpow_one]
        _ = (q ^ (1 - (N : ℤ)) / a) * q ^ (-(m : ℤ)) := by
            rw [← zpow_add₀ hq0]; congr 2; push_cast; ring
    rw [hshift, ih, qPochhammer_succ_right]
    have harg : (q ^ (1 - (N : ℤ)) / a) * q ^ (-((m + 1 : ℕ) : ℤ)) =
        a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) := by
      rw [div_eq_mul_inv, mul_comm (q ^ _), mul_assoc, ← zpow_add₀ hq0]
      congr 2; push_cast; ring
    have hfac : 1 - a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) =
        (-1 : ℂ) * a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) * (1 - a * q ^ N * q ^ m) := by
      have ha1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0
      have hq1 : q ^ (-((N + m : ℕ) : ℤ)) * (q ^ N * q ^ m) = 1 := by
        rw [← pow_add, ← zpow_natCast q (N + m), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      have hprod : a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) * (a * q ^ N * q ^ m) = 1 := by
        calc
          a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) * (a * q ^ N * q ^ m)
            = (a⁻¹ * a) * (q ^ (-((N + m : ℕ) : ℤ)) * (q ^ N * q ^ m)) := by ring
          _ = 1 := by rw [ha1, hq1, mul_one]
      linear_combination -hprod
    have haexp : a⁻¹ * a ^ (-(m : ℤ)) = a ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one a, ← zpow_add₀ ha0]
      congr 1; push_cast; ring
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring
    have hqexp : q ^ (-((N + m : ℕ) : ℤ)) * q ^ (-((m * N : ℕ) : ℤ) - (m.choose 2 : ℤ)) =
        q ^ (-(((m + 1) * N : ℕ) : ℤ) - ((m + 1).choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq0]
      congr 1
      rw [hch]
      push_cast
      ring
    rw [harg, hfac, pow_succ']
    calc
      (-1 : ℂ) * a⁻¹ * q ^ (-((N + m : ℕ) : ℤ)) * (1 - a * q ^ N * q ^ m) *
          ((-1 : ℂ) ^ m * a ^ (-(m : ℤ)) * q ^ (-((m * N : ℕ) : ℤ) - (m.choose 2 : ℤ)) *
            qPochhammer (a * q ^ N) q m)
        = (-1 : ℂ) * (-1 : ℂ) ^ m * (a⁻¹ * a ^ (-(m : ℤ))) *
            (q ^ (-((N + m : ℕ) : ℤ)) * q ^ (-((m * N : ℕ) : ℤ) - (m.choose 2 : ℤ))) *
            (qPochhammer (a * q ^ N) q m * (1 - a * q ^ N * q ^ m)) := by ring
      _ = (-1 : ℂ) * (-1 : ℂ) ^ m * a ^ (-((m + 1 : ℕ) : ℤ)) *
            q ^ (-(((m + 1) * N : ℕ) : ℤ) - ((m + 1).choose 2 : ℤ)) *
            (qPochhammer (a * q ^ N) q m * (1 - a * q ^ N * q ^ m)) := by
          rw [haexp, hqexp]

private noncomputable def qPochPoly (q : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (1 - Polynomial.C (q ^ i) * Polynomial.X)

private theorem qPochPoly_eval (q b : ℂ) (k : ℕ) :
    (qPochPoly q k).eval b = qPochhammer b q k := by
  simp only [qPochPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, qPochhammer]
  apply Finset.prod_congr rfl
  intro i _
  ring

private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem natDegree_one_sub_C_mul_X (c : ℂ) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_one]
  exact max_le (Nat.zero_le 1)
    ((Polynomial.natDegree_C_mul_le c Polynomial.X).trans (by rw [Polynomial.natDegree_X]))

private theorem natDegree_prod_linear_le (q : ℂ) (s : Finset ℕ) :
    (∏ i ∈ s, (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  have h := Finset.sum_le_card_nsmul s
    (fun i ↦ (1 - Polynomial.C (q ^ i) * Polynomial.X).natDegree) 1
    (fun i _ ↦ natDegree_one_sub_C_mul_X (q ^ i))
  exact h.trans_eq ((smul_eq_mul s.card 1).trans (mul_one s.card))

private theorem qPochPoly_natDegree_le (q : ℂ) (k : ℕ) :
    (qPochPoly q k).natDegree ≤ k := by
  simpa only [qPochPoly, Finset.card_range] using natDegree_prod_linear_le q (Finset.range k)

private noncomputable def lamPoly (q : ℂ) (N j : ℕ) : Polynomial ℂ :=
  if j = 0 then
    ∏ i ∈ Finset.Icc 1 N, (1 - Polynomial.C (q ^ i) * Polynomial.X)
  else
    (1 - Polynomial.X) *
      ∏ i ∈ (Finset.Icc 1 N).erase j, (1 - Polynomial.C (q ^ i) * Polynomial.X)

private theorem lamPoly_natDegree_le (q : ℂ) {N j : ℕ} (hj : j ≤ N) :
    (lamPoly q N j).natDegree ≤ N := by
  by_cases hj0 : j = 0
  · simp only [lamPoly, hj0, ↓reduceIte]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using natDegree_prod_linear_le q (Finset.Icc 1 N)
  · simp only [lamPoly, hj0, ↓reduceIte]
    have hdeg1 : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
      simpa only [map_one, one_mul] using natDegree_one_sub_C_mul_X 1
    have hmem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hj⟩
    have hdeg2 : (∏ i ∈ (Finset.Icc 1 N).erase j,
        (1 - Polynomial.C (q ^ i) * Polynomial.X)).natDegree ≤ N - 1 := by
      refine (natDegree_prod_linear_le q ((Finset.Icc 1 N).erase j)).trans ?_
      rw [Finset.card_erase_of_mem hmem]
      simp
    refine (Polynomial.natDegree_mul_le).trans ?_
    omega

private theorem lamPoly_eval_mul (q b : ℂ) {N j : ℕ} (hj : j ≤ N) :
    (lamPoly q N j).eval b * qPochhammer (b * q) q j =
      qPochhammer (b * q) q N * qPochhammer b q j := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [lamPoly, ↓reduceIte, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, qPochhammer_zero, mul_one,
      qPochhammer_mul_q_eq_prod_Icc]
    apply Finset.prod_congr rfl
    intro i _; ring
  · simp only [lamPoly, hj0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
    have hmem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hj⟩
    have hN : qPochhammer (b * q) q N =
        (1 - b * q ^ j) * ∏ i ∈ (Finset.Icc 1 N).erase j, (1 - b * q ^ i) := by
      rw [qPochhammer_mul_q_eq_prod_Icc, ← Finset.mul_prod_erase _ _ hmem]
    have hprod_eq : ∏ i ∈ (Finset.Icc 1 N).erase j, (1 - q ^ i * b) =
        ∏ i ∈ (Finset.Icc 1 N).erase j, (1 - b * q ^ i) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    have hbj : qPochhammer b q j = (1 - b) * qPochhammer (b * q) q (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      exact qPochhammer_succ_left b q (j - 1)
    have hbqj : qPochhammer (b * q) q j = qPochhammer (b * q) q (j - 1) * (1 - b * q ^ j) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_right, mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega]
    rw [hN, hprod_eq, hbj, hbqj]
    ring

private theorem pair_one_aux {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (andrewsAAux a b q) (andrewsBAux a b q) := by
  rw [BaileyPair_alpha_of_beta hq0 hq1 ha0 ha]
  intro n
  cases n with
  | zero =>
    simp [andrewsAAux, andrewsBAux, baileyInvCoeff]
  | succ m =>
    set N : ℕ := m + 1
    have hNpos : 1 ≤ N := Nat.succ_pos m
    have hbqN_ne : qPochhammer (b * q) q N ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _
      rw [mul_assoc, ← pow_succ']
      exact hb k
    have hbq_ne : ∀ j : ℕ, qPochhammer (b * q) q j ≠ 0 := by
      intro j
      apply qPochhammer_ne_zero
      intro k _
      rw [mul_assoc, ← pow_succ']
      exact hb k
    -- Factor out common prefactor from both sides
    let pref : ℂ :=
      (-1 : ℂ) ^ N * qPochhammer (a * q) q m * (1 - a * q ^ (2 * N)) * q ^ (N.choose 2)
    let ell : ℕ → ℂ := fun j ↦
      qPochhammer (a * q ^ N) q j * q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
        (qPochhammer q q (N - j) * qPochhammer q q j)
    let PL : Polynomial ℂ :=
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (ell j) * lamPoly q N j
    let PR : Polynomial ℂ :=
      ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) / qPochhammer q q j) *
          qPochPoly q j
    have hPL_deg : PL.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j hj ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (lamPoly_natDegree_le q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hPR_deg : PR.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j hj ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((qPochPoly_natDegree_le q j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hpoly_eq : PL = PR := by
      let pts : Fin (N + 1) → ℂ := fun k ↦ q ^ (-(k.val : ℤ))
      have hpts_inj : Function.Injective pts := by
        intro i j hij
        dsimp only [pts] at hij
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        rcases hlt_or with hlt | hlt
        · have h1 : q ^ (j.val - i.val) = 1 := by
            have := congr_arg (fun z ↦ z * q ^ j.val) hij
            rw [← zpow_natCast q j.val, ← zpow_add₀ hq0, ← zpow_add₀ hq0, neg_add_cancel,
              zpow_zero] at this
            rw [← zpow_natCast q (j.val - i.val), Nat.cast_sub hlt.le]
            convert this using 2; ring
          exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h1.symm)
        · have h1 : q ^ (i.val - j.val) = 1 := by
            have := congr_arg (fun z ↦ z * q ^ i.val) hij
            rw [← zpow_natCast q i.val, ← zpow_add₀ hq0, ← zpow_add₀ hq0, neg_add_cancel,
              zpow_zero] at this
            rw [← zpow_natCast q (i.val - j.val), Nat.cast_sub hlt.le]
            convert this.symm using 2; ring
          exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h1.symm)
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq PL PR hpts_inj ?_ ?_
      · intro k
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · -- Evaluation at `pts k = 1`
          have hpt1 : pts k = 1 := by simp [pts, hk0]
          rw [hpt1]
          have hPL1 : PL.eval 1 = 1 := by
            simp only [PL, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C]
            rw [Finset.sum_eq_single 0]
            · simp only [ell, lamPoly, ↓reduceIte, qPochhammer_zero, Nat.sub_zero,
                Nat.cast_zero, zero_mul, neg_zero, zpow_zero, mul_one,
                Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              have hprod : ∏ i ∈ Finset.Icc 1 N, (1 - q ^ i) = qPochhammer q q N := by
                simpa only [one_mul] using (qPochhammer_mul_q_eq_prod_Icc 1 q N).symm
              rw [hprod]
              exact div_mul_cancel₀ 1 (qPochhammer_self_ne_zero hq1 N)
            · intro j _ hj0
              simp only [lamPoly, hj0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul, mul_zero]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
          have hPR1 : PR.eval 1 = 1 := by
            simp only [PR, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
              qPochPoly_eval]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j _ hj0
              have : qPochhammer 1 q j = 0 := by
                rw [qPochhammer_eq_zero_iff]
                exact ⟨0, Nat.pos_of_ne_zero hj0, by simp⟩
              rw [this, mul_zero]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
          rw [hPL1, hPR1]
        · -- Evaluation at `pts k = q^{-r}` for `1 ≤ r ≤ N`
          set r : ℕ := k.val
          have hrN : r ≤ N := Nat.lt_succ_iff.mp k.isLt
          have hpt : pts k = q ^ (-(r : ℤ)) := rfl
          rw [hpt]
          -- Compute `PL.eval (q^{-r})`
          have hPLr : PL.eval (q ^ (-(r : ℤ))) =
              (-1 : ℂ) ^ r * a ^ (-(r : ℤ)) *
                q ^ (-((r * N : ℕ) : ℤ) - (r.choose 2 : ℤ)) * qPochhammer (a * q ^ N) q r := by
            simp only [PL, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C]
            rw [Finset.sum_eq_single r]
            · have hr0 : r ≠ 0 := Nat.ne_of_gt hkpos
              simp only [lamPoly, hr0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
              have herase_split : (Finset.Icc 1 N).erase r =
                  Finset.Icc 1 (r - 1) ∪ Finset.Icc (r + 1) N := by
                ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
              have hdisj : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc (r + 1) N) := by
                rw [Finset.disjoint_left]
                intro i hi1 hi2
                simp only [Finset.mem_Icc] at hi1 hi2; omega
              rw [herase_split, Finset.prod_union hdisj]
              have hprod1 : (1 - q ^ (-(r : ℤ))) *
                  ∏ i ∈ Finset.Icc 1 (r - 1), (1 - q ^ i * q ^ (-(r : ℤ))) =
                  ∏ j ∈ Finset.Icc 1 r, (1 - q ^ (-(j : ℤ))) := by
                have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
                  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hrnm : r ∉ Finset.Icc 1 (r - 1) := by simp only [Finset.mem_Icc]; omega
                rw [hsplit, Finset.prod_insert hrnm]
                congr 1
                refine Finset.prod_nbij' (fun i ↦ r - i) (fun j ↦ r - j) ?_ ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
                · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
                · intro i hi; simp only [Finset.mem_Icc] at hi; omega
                · intro j hj; simp only [Finset.mem_Icc] at hj; omega
                · intro i hi
                  simp only [Finset.mem_Icc] at hi
                  congr 1
                  rw [← zpow_natCast q i, ← zpow_add₀ hq0, Nat.cast_sub (by omega : i ≤ r)]
                  congr 1; ring
              have hprod2 : ∏ i ∈ Finset.Icc (r + 1) N, (1 - q ^ i * q ^ (-(r : ℤ))) =
                  qPochhammer q q (N - r) := by
                rw [qPochhammer]
                refine Finset.prod_nbij' (fun i ↦ i - (r + 1)) (fun j ↦ j + (r + 1)) ?_ ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
                · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
                · intro i hi; simp only [Finset.mem_Icc] at hi; omega
                · intro j _; omega
                · intro i hi
                  simp only [Finset.mem_Icc] at hi
                  congr 1
                  rw [← pow_succ', ← zpow_natCast q i, ← zpow_natCast q (i - (r + 1) + 1),
                    ← zpow_add₀ hq0]
                  congr 1
                  have : i - (r + 1) + 1 = i - r := by omega
                  rw [this, Nat.cast_sub (by omega : r ≤ i)]; ring
              rw [← mul_assoc (1 - q ^ (-(r : ℤ))), hprod1, hprod2,
                qPochhammer_inv_neg_prod hq0 r]
              dsimp only [ell]
              have hq1_ne : qPochhammer q q (N - r) ≠ 0 := qPochhammer_self_ne_zero hq1 _
              have hq2_ne : qPochhammer q q r ≠ 0 := qPochhammer_self_ne_zero hq1 _
              have hqexp : q ^ ((r : ℤ) * (1 - (N : ℤ))) *
                  q ^ (-(((r + 1).choose 2 : ℕ) : ℤ)) =
                  q ^ (-((r * N : ℕ) : ℤ) - (r.choose 2 : ℤ)) := by
                rw [← zpow_add₀ hq0]
                congr 1
                have hch : (r + 1).choose 2 = r.choose 2 + r := by
                  rw [Nat.choose_succ_succ r 1, Nat.choose_one_right]; ring
                rw [hch]; push_cast; ring
              calc
                qPochhammer (a * q ^ N) q r * q ^ ((r : ℤ) * (1 - (N : ℤ))) * a ^ (-(r : ℤ)) /
                    (qPochhammer q q (N - r) * qPochhammer q q r) *
                    ((-1 : ℂ) ^ r * q ^ (-(((r + 1).choose 2 : ℕ) : ℤ)) *
                      qPochhammer q q r * qPochhammer q q (N - r))
                  = (-1 : ℂ) ^ r * a ^ (-(r : ℤ)) *
                      (q ^ ((r : ℤ) * (1 - (N : ℤ))) * q ^ (-(((r + 1).choose 2 : ℕ) : ℤ))) *
                      qPochhammer (a * q ^ N) q r := by
                    field_simp [hq1_ne, hq2_ne]
                _ = (-1 : ℂ) ^ r * a ^ (-(r : ℤ)) *
                      q ^ (-((r * N : ℕ) : ℤ) - (r.choose 2 : ℤ)) *
                      qPochhammer (a * q ^ N) q r := by rw [hqexp]
            · intro j _ hjr
              have hrmem : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hkpos, hrN⟩
              have hzero : 1 - q ^ r * q ^ (-(r : ℤ)) = 0 := by
                rw [← zpow_natCast q r, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, sub_self]
              by_cases hj0 : j = 0
              · simp only [lamPoly, hj0, ↓reduceIte, Polynomial.eval_prod, Polynomial.eval_sub,
                  Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                rw [Finset.prod_eq_zero hrmem hzero, mul_zero]
              · simp only [lamPoly, hj0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
                  Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_C]
                have hmem_er : r ∈ (Finset.Icc 1 N).erase j :=
                  Finset.mem_erase.mpr ⟨Ne.symm hjr, hrmem⟩
                rw [Finset.prod_eq_zero hmem_er hzero, mul_zero, mul_zero]
            · intro hrnm
              exact absurd (Finset.mem_range.mpr k.isLt) hrnm
          -- Compute `PR.eval (q^{-r})` via `qBinomialTheorem_terminating`
          have hPRr : PR.eval (q ^ (-(r : ℤ))) =
              (-1 : ℂ) ^ r * a ^ (-(r : ℤ)) *
                q ^ (-((r * N : ℕ) : ℤ) - (r.choose 2 : ℤ)) * qPochhammer (a * q ^ N) q r := by
            simp only [PR, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
              qPochPoly_eval]
            have htrunc : ∑ j ∈ Finset.range (N + 1),
                  q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) / qPochhammer q q j *
                    qPochhammer (q ^ (-(r : ℤ))) q j =
                ∑ j ∈ Finset.range (r + 1),
                  (qPochhammer (q ^ (-(r : ℤ))) q j / qPochhammer q q j) *
                    (q ^ (1 - (N : ℤ)) / a) ^ j := by
              rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrN))]
              · apply Finset.sum_congr rfl
                intro j _
                have hpow : (q ^ (1 - (N : ℤ)) / a) ^ j =
                    q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) := by
                  rw [div_pow, div_eq_mul_inv, ← zpow_natCast (q ^ (1 - (N : ℤ))) j,
                    ← zpow_mul, mul_comm (1 - (N : ℤ)) (j : ℤ), ← zpow_natCast a j, ← zpow_neg]
                rw [hpow]; ring
              · intro j _ hjr
                have hgt : r < j := by
                  simp only [Finset.mem_range] at hjr; omega
                rw [qPochhammer_neg_of_gt hq0 hgt, mul_zero]
            rw [htrunc, qBinomialTheorem_terminating hq0 hq1 r (q ^ (1 - (N : ℤ)) / a),
              qPochhammer_rev_neg ha0 hq0 N r]
          rw [hPLr, hPRr]
      · rw [Fintype.card_fin]
        exact max_lt (Nat.lt_succ_of_le hPL_deg) (Nat.lt_succ_of_le hPR_deg)
    have heval_eq : PL.eval b = PR.eval b := congr_arg (Polynomial.eval b) hpoly_eq
    have hPLb : PL.eval b = qPochhammer (b * q) q N *
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer (a * q ^ N) q j * qPochhammer b q j *
            q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
            (qPochhammer q q (N - j) * qPochhammer q q j * qPochhammer (b * q) q j) := by
      simp only [PL, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlam := lamPoly_eval_mul q b hjN
      have hne := hbq_ne j
      have hlam' : (lamPoly q N j).eval b =
          qPochhammer (b * q) q N * qPochhammer b q j / qPochhammer (b * q) q j := by
        rw [eq_div_iff hne]; exact hlam
      rw [hlam']
      dsimp only [ell]
      ring
    have hPRb : PR.eval b =
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j := by
      simp only [PR, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
        qPochPoly_eval]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hrat :
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer (a * q ^ N) q j * qPochhammer b q j *
            q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
            (qPochhammer q q (N - j) * qPochhammer q q j * qPochhammer (b * q) q j) =
        (1 / qPochhammer (b * q) q N) *
          ∑ j ∈ Finset.range (N + 1),
            qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
              qPochhammer q q j := by
      rw [one_div, inv_mul_eq_div, eq_div_iff hbqN_ne, mul_comm, ← hPLb, ← hPRb, heval_eq]
    -- Now rewrite both sides of the Bailey inversion formula using `hrat`
    have hRHS_eq :
        ∑ j ∈ Finset.range (N + 1),
          baileyInvCoeff a q N j *
            (((-1 : ℂ) ^ (N - j) * q ^ ((N - j).choose 2)) / qPochhammer q q (N - j)) *
            andrewsBAux a b q j =
        pref *
          ∑ j ∈ Finset.range (N + 1),
            qPochhammer (a * q ^ N) q j * qPochhammer b q j *
              q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
              (qPochhammer q q (N - j) * qPochhammer q q j * qPochhammer (b * q) q j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [baileyInvCoeff, show ¬ (N = 0 ∧ j = 0) by omega, ↓reduceIte, andrewsBAux]
      have hsplit : qPochhammer (a * q) q (N + j - 1) =
          qPochhammer (a * q) q m * qPochhammer (a * q ^ N) q j := by
        have h := qPochhammer_split (a * q) q (show m ≤ N + j - 1 by omega)
        have hsub : N + j - 1 - m = j := by omega
        have haq : a * q * q ^ m = a * q ^ N := by
          rw [mul_assoc, ← pow_succ']
        rwa [hsub, haq] at h
      have hsign : (-1 : ℂ) ^ (N - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hjN]
      have hqpow : q ^ ((N - j).choose 2) * q ^ (-(j.choose 2 : ℤ)) =
          q ^ (N.choose 2) * q ^ ((j : ℤ) * (1 - (N : ℤ))) := by
        rw [← zpow_natCast q ((N - j).choose 2), ← zpow_natCast q (N.choose 2),
          ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        have h2 : 2 * (((N - j).choose 2 : ℤ) + -(j.choose 2 : ℤ)) =
            2 * ((N.choose 2 : ℤ) + (j : ℤ) * (1 - (N : ℤ))) := by
          have hc1 : (2 : ℤ) * ((N - j).choose 2 : ℤ) =
              ((N - j : ℕ) : ℤ) * (((N - j : ℕ) : ℤ) - 1) := by
            have := Nat.choose_two_right (N - j)
            have h2dvd : 2 ∣ (N - j) * ((N - j) - 1) := Nat.even_mul_pred_self (N - j) |>.two_dvd
            have hnat : 2 * (N - j).choose 2 = (N - j) * ((N - j) - 1) := by
              rw [this]; exact Nat.mul_div_cancel' h2dvd
            rcases Nat.eq_zero_or_pos (N - j) with h0 | hpos
            · simp [h0]
            · zify [hpos] at hnat; linarith
          have hc2 : (2 : ℤ) * (j.choose 2 : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
            have := Nat.choose_two_right j
            have h2dvd : 2 ∣ j * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
            have hnat : 2 * j.choose 2 = j * (j - 1) := by
              rw [this]; exact Nat.mul_div_cancel' h2dvd
            rcases Nat.eq_zero_or_pos j with h0 | hpos
            · simp [h0]
            · zify [hpos] at hnat; linarith
          have hc3 : (2 : ℤ) * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
            have := Nat.choose_two_right N
            have h2dvd : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
            have hnat : 2 * N.choose 2 = N * (N - 1) := by
              rw [this]; exact Nat.mul_div_cancel' h2dvd
            zify [hNpos] at hnat; linarith
          rw [mul_add, mul_neg, hc1, hc2, mul_add, hc3, Nat.cast_sub hjN]
          ring
        linarith
      rw [hsplit]
      dsimp only [pref]
      calc
        (1 - a * q ^ (2 * N)) * (qPochhammer (a * q) q m * qPochhammer (a * q ^ N) q j) *
            ((-1 : ℂ) ^ (N - j) * q ^ (N - j).choose 2 / qPochhammer q q (N - j)) *
            ((-1 : ℂ) ^ j * qPochhammer b q j * q ^ (-(j.choose 2 : ℤ)) * a ^ (-(j : ℤ)) /
              (qPochhammer q q j * qPochhammer (b * q) q j))
          = ((-1 : ℂ) ^ (N - j) * (-1 : ℂ) ^ j) *
              (q ^ (N - j).choose 2 * q ^ (-(j.choose 2 : ℤ))) *
              qPochhammer (a * q) q m * (1 - a * q ^ (2 * N)) *
              qPochhammer (a * q ^ N) q j * qPochhammer b q j * a ^ (-(j : ℤ)) /
              (qPochhammer q q (N - j) * qPochhammer q q j * qPochhammer (b * q) q j) := by ring
        _ = (-1 : ℂ) ^ N * (q ^ (N.choose 2) * q ^ ((j : ℤ) * (1 - (N : ℤ)))) *
              qPochhammer (a * q) q m * (1 - a * q ^ (2 * N)) *
              qPochhammer (a * q ^ N) q j * qPochhammer b q j * a ^ (-(j : ℤ)) /
              (qPochhammer q q (N - j) * qPochhammer q q j * qPochhammer (b * q) q j) := by
            rw [hsign, hqpow]
        _ = _ := by ring
    rw [hRHS_eq, hrat]
    have hsum_cast :
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j =
        ∑ j ∈ Finset.range (m + 2),
          qPochhammer b q j * q ^ ((j : ℤ) * (1 - (m + 1 : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j := by
      apply Finset.sum_congr rfl
      intro j _
      have hexp : (j : ℤ) * (1 - (N : ℤ)) = (j : ℤ) * (1 - (m + 1 : ℤ)) := by
        dsimp only [N]; push_cast; ring
      rw [hexp]
    rw [hsum_cast]
    dsimp only [andrewsAAux, pref, N]
    ring

private theorem lemma_two_gen {a b q : ℂ} (hb0 : b ≠ 0) (n : ℕ)
    (hqq : ∀ k ≤ n, qPochhammer q q k ≠ 0)
    (hden : qPochhammer (a * q / b) q n ≠ 0) :
    1 + ∑ j ∈ Finset.Icc 1 n,
        (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
          a ^ j * q ^ (j ^ 2) * b ^ (-(j : ℤ))) /
          (qPochhammer q q j * qPochhammer (a * q / b) q j) =
      (qPochhammer (a * q) q n / qPochhammer (a * q / b) q n) *
        ∑ j ∈ Finset.range (n + 1),
          (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1) / b) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    set y : ℂ := a * q ^ (n + 1) / b
    have hden_rec : qPochhammer (a * q / b) q (n + 1) =
        qPochhammer (a * q / b) q n * (1 - y) := by
      rw [qPochhammer_succ_right]
      congr 2
      dsimp only [y]
      rw [div_mul_eq_mul_div, mul_assoc, ← pow_succ']
    have hden_n : qPochhammer (a * q / b) q n ≠ 0 := by
      intro h0; apply hden; rw [hden_rec, h0, zero_mul]
    have h1my : 1 - y ≠ 0 := by
      intro h0; apply hden; rw [hden_rec, h0, mul_zero]
    have hih := ih (fun k hk ↦ hqq k (by omega)) hden_n
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
    -- Show `R(n + 1) - R(n) = ℓ(n + 1)`
    have hby : b * y = a * q ^ (n + 1) := mul_div_cancel₀ _ hb0
    have hqy : a * q ^ (n + 1 + 1) / b = q * y := by
      dsimp only [y]; rw [pow_succ' q (n + 1)]; ring
    have haq_rec : qPochhammer (a * q) q (n + 1) =
        qPochhammer (a * q) q n * (1 - a * q ^ (n + 1)) := by
      rw [qPochhammer_succ_right, mul_assoc, ← pow_succ']
    have hqq_rec : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [qPochhammer_succ_right, ← pow_succ']
    have hqqn : qPochhammer q q n ≠ 0 := hqq n (by omega)
    have hqqn1 : qPochhammer q q (n + 1) ≠ 0 := hqq (n + 1) le_rfl
    -- Telescoping function `g`
    let g : ℕ → ℂ := fun k ↦ match k with
      | 0 => 0
      | k + 1 => qPochhammer b q (k + 1) * y ^ (k + 1) / qPochhammer q q k
    have htele :
        ∑ j ∈ Finset.range (n + 1),
          (qPochhammer b q j / qPochhammer q q j) * y ^ j *
            ((1 - a * q ^ (n + 1)) * q ^ j - (1 - y)) =
        qPochhammer b q (n + 1) * y ^ (n + 1) / qPochhammer q q n := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (qPochhammer b q j / qPochhammer q q j) * y ^ j *
            ((1 - a * q ^ (n + 1)) * q ^ j - (1 - y)) =
          g (j + 1) - g j := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        cases j with
        | zero =>
          simp only [g, zero_add, qPochhammer_zero, qPochhammer_one, div_one, pow_zero, pow_one,
            mul_one, one_mul, sub_zero]
          rw [← hby]; ring
        | succ k =>
          dsimp only [g]
          have hbk : qPochhammer b q (k + 1 + 1) =
              qPochhammer b q (k + 1) * (1 - b * q ^ (k + 1)) :=
            qPochhammer_succ_right b q (k + 1)
          have hqk : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ_right, ← pow_succ']
          have hqk_ne : qPochhammer q q k ≠ 0 := hqq k (by omega)
          have hqk1_ne : qPochhammer q q (k + 1) ≠ 0 := hqq (k + 1) (by omega)
          rw [hbk, pow_succ y (k + 1), ← hby]
          have h1mq : 1 - q ^ (k + 1) ≠ 0 := by
            intro h0; apply hqk1_ne; rw [hqk, h0, mul_zero]
          rw [hqk]
          field_simp [hqk_ne, h1mq]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g (n + 1)]
      simp [g]
    -- Expand `R(n + 1) - R(n)` using `htele`
    have hdiff :
        (qPochhammer (a * q) q (n + 1) / qPochhammer (a * q / b) q (n + 1)) *
            ∑ j ∈ Finset.range (n + 1 + 1),
              (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1 + 1) / b) ^ j -
          (qPochhammer (a * q) q n / qPochhammer (a * q / b) q n) *
            ∑ j ∈ Finset.range (n + 1),
              (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1) / b) ^ j =
        (qPochhammer (a * q) q n / qPochhammer (a * q / b) q (n + 1)) *
          ((1 - a * q ^ (n + 1)) * (qPochhammer b q (n + 1) / qPochhammer q q (n + 1)) *
              (q * y) ^ (n + 1) +
            qPochhammer b q (n + 1) * y ^ (n + 1) / qPochhammer q q n) := by
      rw [Finset.sum_range_succ, mul_add, haq_rec]
      have hcomb :
          (qPochhammer (a * q) q n * (1 - a * q ^ (n + 1)) /
              qPochhammer (a * q / b) q (n + 1)) *
            (∑ j ∈ Finset.range (n + 1),
              (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1 + 1) / b) ^ j) -
          (qPochhammer (a * q) q n / qPochhammer (a * q / b) q n) *
            (∑ j ∈ Finset.range (n + 1),
              (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1) / b) ^ j) =
          (qPochhammer (a * q) q n / qPochhammer (a * q / b) q (n + 1)) *
            ∑ j ∈ Finset.range (n + 1),
              (qPochhammer b q j / qPochhammer q q j) * y ^ j *
                ((1 - a * q ^ (n + 1)) * q ^ j - (1 - y)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hqy, mul_pow, hden_rec]
        have hy_def : a * q ^ (n + 1) / b = y := rfl
        rw [hy_def]
        field_simp [hden_n, h1my]
      rw [add_sub_right_comm, hcomb, htele, hqy]
      ring
    -- Simplify RHS of `hdiff` to `ℓ(n + 1)`
    have hyn1 : y ^ (n + 1) =
        a ^ (n + 1) * q ^ ((n + 1) ^ 2) * b ^ (-((n + 1 : ℕ) : ℤ)) := by
      dsimp only [y]
      rw [div_pow, mul_pow, ← pow_mul, ← sq, div_eq_mul_inv,
        ← zpow_natCast b (n + 1), ← zpow_neg]
    have hterm_eq :
        (qPochhammer (a * q) q n / qPochhammer (a * q / b) q (n + 1)) *
          ((1 - a * q ^ (n + 1)) * (qPochhammer b q (n + 1) / qPochhammer q q (n + 1)) *
              (q * y) ^ (n + 1) +
            qPochhammer b q (n + 1) * y ^ (n + 1) / qPochhammer q q n) =
        (qPochhammer (a * q) q (n + 1 - 1) * (1 - a * q ^ (2 * (n + 1))) *
          qPochhammer b q (n + 1) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) *
          b ^ (-((n + 1 : ℕ) : ℤ))) /
          (qPochhammer q q (n + 1) * qPochhammer (a * q / b) q (n + 1)) := by
      rw [Nat.add_sub_cancel, mul_pow, hyn1]
      have h1mqn : 1 - q ^ (n + 1) ≠ 0 := by
        intro h0; apply hqqn1; rw [hqq_rec, h0, mul_zero]
      have hq2 : q ^ (2 * (n + 1)) = q ^ (n + 1) * q ^ (n + 1) := by
        rw [← pow_add, two_mul]
      rw [hqq_rec, hq2]
      field_simp [hqqn, h1mqn, hden]
      ring
    rw [hsplit, Finset.sum_insert hnm]
    calc
      1 + ((qPochhammer (a * q) q (n + 1 - 1) * (1 - a * q ^ (2 * (n + 1))) *
              qPochhammer b q (n + 1) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) *
              b ^ (-((n + 1 : ℕ) : ℤ))) /
              (qPochhammer q q (n + 1) * qPochhammer (a * q / b) q (n + 1)) +
            ∑ j ∈ Finset.Icc 1 n,
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ j * q ^ (j ^ 2) * b ^ (-(j : ℤ))) /
                (qPochhammer q q j * qPochhammer (a * q / b) q j))
        = (qPochhammer (a * q) q (n + 1 - 1) * (1 - a * q ^ (2 * (n + 1))) *
              qPochhammer b q (n + 1) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) *
              b ^ (-((n + 1 : ℕ) : ℤ))) /
              (qPochhammer q q (n + 1) * qPochhammer (a * q / b) q (n + 1)) +
            (1 + ∑ j ∈ Finset.Icc 1 n,
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ j * q ^ (j ^ 2) * b ^ (-(j : ℤ))) /
                (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by ring
      _ = _ := by rw [hih, ← hterm_eq, ← hdiff]; ring

private theorem qPochhammer_inv_base {x q : ℂ} (hx : x ≠ 0) (hq : q ≠ 0) (j : ℕ) :
    qPochhammer x q⁻¹ j =
      (-x) ^ j * q ^ (-(j.choose 2 : ℤ)) * qPochhammer x⁻¹ q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [qPochhammer_succ_right, qPochhammer_succ_right, ih]
    have hfac : 1 - x * (q⁻¹) ^ j = (-x) * q ^ (-(j : ℤ)) * (1 - x⁻¹ * q ^ j) := by
      have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      have hq1 : (q⁻¹) ^ j = q ^ (-(j : ℤ)) := by
        rw [inv_pow, ← zpow_natCast q j, ← zpow_neg]
      have hq2 : q ^ (-(j : ℤ)) * q ^ j = 1 := by
        rw [← zpow_natCast q j, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
      have hprod : x * q ^ (-(j : ℤ)) * (x⁻¹ * q ^ j) = 1 := by
        calc
          x * q ^ (-(j : ℤ)) * (x⁻¹ * q ^ j)
            = (x * x⁻¹) * (q ^ (-(j : ℤ)) * q ^ j) := by ring
          _ = 1 := by rw [hx1, hq2, mul_one]
      rw [hq1]; linear_combination -hprod
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]; ring
    have hqexp : q ^ (-(j.choose 2 : ℤ)) * q ^ (-(j : ℤ)) = q ^ (-((j + 1).choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1; rw [hch]; push_cast; ring
    rw [hfac, pow_succ (-x) j]
    calc
      (-x) ^ j * q ^ (-(j.choose 2 : ℤ)) * qPochhammer x⁻¹ q j *
          ((-x) * q ^ (-(j : ℤ)) * (1 - x⁻¹ * q ^ j))
        = (-x) ^ j * (-x) * (q ^ (-(j.choose 2 : ℤ)) * q ^ (-(j : ℤ))) *
            (qPochhammer x⁻¹ q j * (1 - x⁻¹ * q ^ j)) := by ring
      _ = (-x) ^ j * (-x) * q ^ (-((j + 1).choose 2 : ℤ)) *
            (qPochhammer x⁻¹ q j * (1 - x⁻¹ * q ^ j)) := by rw [hqexp]

private theorem thm_three_aux {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb0 : b ≠ 0) (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1)
    (hab : ∀ k : ℕ, (a * q / b) * q ^ k ≠ 1) :
    andrewsAAux a b q 0 = 1 ∧
      ∀ n ≥ 1,
        andrewsAAux a b q n =
          ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer b q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
              (qPochhammer (b * q) q n * qPochhammer q q n) +
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ (n - 1) *
            qPochhammer (a * q / b) q (n - 1) * (1 - a * q ^ (2 * n)) /
              qPochhammer (b * q) q n) *
            (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ (-(j : ℤ))) /
                  (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by
  have _ := hb
  refine ⟨rfl, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ N =>
    have haq_ne0 : a⁻¹ * q⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero hq0)
    have haqb_ne0 : a⁻¹ * q⁻¹ / b⁻¹ ≠ 0 := div_ne_zero haq_ne0 (inv_ne_zero hb0)
    have haq_inv : (a⁻¹ * q⁻¹)⁻¹ = a * q := by field_simp [ha0, hq0]
    have haqb_inv : (a⁻¹ * q⁻¹ / b⁻¹)⁻¹ = a * q / b := by field_simp [ha0, hb0, hq0]
    have hqq_inv_ne : ∀ k : ℕ, qPochhammer q⁻¹ q⁻¹ k ≠ 0 := by
      intro k
      rw [qPochhammer_inv_base (inv_ne_zero hq0) hq0 k, inv_inv]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (inv_ne_zero hq0))) (zpow_ne_zero _ hq0))
        (qPochhammer_self_ne_zero hq1 k)
    have hden_aqb : ∀ k : ℕ, qPochhammer (a * q / b) q k ≠ 0 :=
      fun k ↦ qPochhammer_ne_zero fun i _ ↦ hab i
    have hden_inv_ne : qPochhammer (a⁻¹ * q⁻¹ / b⁻¹) q⁻¹ N ≠ 0 := by
      rw [qPochhammer_inv_base haqb_ne0 hq0 N, haqb_inv]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero N (neg_ne_zero.mpr haqb_ne0)) (zpow_ne_zero _ hq0))
        (hden_aqb N)
    have hL2 := lemma_two_gen (a := a⁻¹) (b := b⁻¹) (q := q⁻¹) (inv_ne_zero hb0) N
      (fun k _ ↦ hqq_inv_ne k) hden_inv_ne
    -- Simplify LHS sum of `hL2`
    have hLHS_congr :
        ∑ j ∈ Finset.Icc 1 N,
          (qPochhammer (a⁻¹ * q⁻¹) q⁻¹ (j - 1) * (1 - a⁻¹ * (q⁻¹) ^ (2 * j)) *
            qPochhammer b⁻¹ q⁻¹ j * (a⁻¹) ^ j * (q⁻¹) ^ (j ^ 2) * (b⁻¹) ^ (-(j : ℤ))) /
            (qPochhammer q⁻¹ q⁻¹ j * qPochhammer (a⁻¹ * q⁻¹ / b⁻¹) q⁻¹ j) =
        ∑ j ∈ Finset.Icc 1 N,
          (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ (-(j : ℤ))) /
            (qPochhammer q q j * qPochhammer (a * q / b) q j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [qPochhammer_inv_base haq_ne0 hq0 (j - 1), haq_inv,
        qPochhammer_inv_base (inv_ne_zero hb0) hq0 j, inv_inv,
        qPochhammer_inv_base (inv_ne_zero hq0) hq0 j, inv_inv,
        qPochhammer_inv_base haqb_ne0 hq0 j, haqb_inv]
      have h1ma : 1 - a⁻¹ * (q⁻¹) ^ (2 * j) =
          (-1 : ℂ) * a⁻¹ * q ^ (-((2 * j : ℕ) : ℤ)) * (1 - a * q ^ (2 * j)) := by
        have hqinv : (q⁻¹) ^ (2 * j) = q ^ (-((2 * j : ℕ) : ℤ)) := by
          rw [inv_pow, ← zpow_natCast q (2 * j), ← zpow_neg]
        have hprod : a⁻¹ * q ^ (-((2 * j : ℕ) : ℤ)) * (a * q ^ (2 * j)) = 1 := by
          have ha1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0
          have hq1' : q ^ (-((2 * j : ℕ) : ℤ)) * q ^ (2 * j) = 1 := by
            rw [← zpow_natCast q (2 * j), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
          calc
            a⁻¹ * q ^ (-((2 * j : ℕ) : ℤ)) * (a * q ^ (2 * j))
              = (a⁻¹ * a) * (q ^ (-((2 * j : ℕ) : ℤ)) * q ^ (2 * j)) := by ring
            _ = 1 := by rw [ha1, hq1', mul_one]
        rw [hqinv]; linear_combination -hprod
      have hpow_aq : (-(a⁻¹ * q⁻¹)) ^ (j - 1) =
          (-1 : ℂ) ^ (j - 1) * a ^ (-((j - 1 : ℕ) : ℤ)) * q ^ (-((j - 1 : ℕ) : ℤ)) := by
        rw [show -(a⁻¹ * q⁻¹) = (-1 : ℂ) * a⁻¹ * q⁻¹ by ring, mul_pow, mul_pow, inv_pow, inv_pow,
          ← zpow_natCast a, ← zpow_neg, ← zpow_natCast q, ← zpow_neg]
      have hpow_b : (-b⁻¹) ^ j = (-1 : ℂ) ^ j * b ^ (-(j : ℤ)) := by
        rw [show -b⁻¹ = (-1 : ℂ) * b⁻¹ by ring, mul_pow, inv_pow, ← zpow_natCast b, ← zpow_neg]
      have hpow_q : (-q⁻¹) ^ j = (-1 : ℂ) ^ j * q ^ (-(j : ℤ)) := by
        rw [show -q⁻¹ = (-1 : ℂ) * q⁻¹ by ring, mul_pow, inv_pow, ← zpow_natCast q, ← zpow_neg]
      have hpow_aqb : (-(a⁻¹ * q⁻¹ / b⁻¹)) ^ j =
          (-1 : ℂ) ^ j * a ^ (-(j : ℤ)) * q ^ (-(j : ℤ)) * b ^ j := by
        rw [show -(a⁻¹ * q⁻¹ / b⁻¹) = (-1 : ℂ) * a⁻¹ * q⁻¹ * b by
            rw [div_inv_eq_mul]; ring,
          mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
          ← zpow_natCast a, ← zpow_neg, ← zpow_natCast q, ← zpow_neg]
      have hpow_a : (a⁻¹) ^ j = a ^ (-(j : ℤ)) := by
        rw [inv_pow, ← zpow_natCast a, ← zpow_neg]
      have hpow_q2 : (q⁻¹) ^ (j ^ 2) = q ^ (-((j ^ 2 : ℕ) : ℤ)) := by
        rw [inv_pow, ← zpow_natCast q, ← zpow_neg]
      have hpow_binv : (b⁻¹) ^ (-(j : ℤ)) = b ^ j := by
        rw [inv_zpow, zpow_neg, inv_inv, zpow_natCast]
      have hsign : (-1 : ℂ) ^ (j - 1) * (-1 : ℂ) = (-1 : ℂ) ^ j := by
        conv_rhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
      have ha_comb : a ^ (-((j - 1 : ℕ) : ℤ)) * a⁻¹ = a ^ (-(j : ℤ)) := by
        rw [← zpow_neg_one a, ← zpow_add₀ ha0]
        congr 1; omega
      have hq_ch : q ^ (-((j - 1 : ℕ) : ℤ)) * q ^ (-((j - 1).choose 2 : ℤ)) =
          q ^ (-(j.choose 2 : ℤ)) := by
        rw [← zpow_add₀ hq0]
        congr 1
        have hch : j.choose 2 = (j - 1).choose 2 + (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          rw [Nat.choose_succ_succ (j - 1) 1, Nat.choose_one_right]; ring
        rw [hch]; push_cast; ring
      have hq_2j : q ^ (-((2 * j : ℕ) : ℤ)) = q ^ (-(j : ℤ)) * q ^ (-(j : ℤ)) := by
        rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
      have hb_cancel : b ^ (-(j : ℤ)) * b ^ j = 1 := by
        rw [← zpow_natCast b j, ← zpow_add₀ hb0, neg_add_cancel, zpow_zero]
      have hb_inv : (b ^ j)⁻¹ = b ^ (-(j : ℤ)) := by
        rw [← zpow_natCast b j, ← zpow_neg]
      rw [h1ma, hpow_aq, hpow_b, hpow_q, hpow_aqb, hpow_a, hpow_q2, hpow_binv, hq_2j]
      have hne_s : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hne_a : a ^ (-(j : ℤ)) ≠ 0 := zpow_ne_zero _ ha0
      have hne_q1 : q ^ (-(j : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      have hne_q2 : q ^ (-(j.choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      have hne_b : b ^ j ≠ 0 := pow_ne_zero j hb0
      calc
        ((-1 : ℂ) ^ (j - 1) * a ^ (-((j - 1 : ℕ) : ℤ)) * q ^ (-((j - 1 : ℕ) : ℤ)) *
              q ^ (-((j - 1).choose 2 : ℤ)) * qPochhammer (a * q) q (j - 1) *
            ((-1 : ℂ) * a⁻¹ * (q ^ (-(j : ℤ)) * q ^ (-(j : ℤ))) * (1 - a * q ^ (2 * j))) *
            ((-1 : ℂ) ^ j * b ^ (-(j : ℤ)) * q ^ (-(j.choose 2 : ℤ)) * qPochhammer b q j) *
            a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ j) /
          ((-1 : ℂ) ^ j * q ^ (-(j : ℤ)) * q ^ (-(j.choose 2 : ℤ)) * qPochhammer q q j *
            ((-1 : ℂ) ^ j * a ^ (-(j : ℤ)) * q ^ (-(j : ℤ)) * b ^ j *
              q ^ (-(j.choose 2 : ℤ)) * qPochhammer (a * q / b) q j))
          = (((-1 : ℂ) ^ (j - 1) * (-1 : ℂ)) * (-1 : ℂ) ^ j *
              (a ^ (-((j - 1 : ℕ) : ℤ)) * a⁻¹) *
              (q ^ (-((j - 1 : ℕ) : ℤ)) * q ^ (-((j - 1).choose 2 : ℤ))) *
              q ^ (-(j.choose 2 : ℤ)) * (q ^ (-(j : ℤ)) * q ^ (-(j : ℤ))) *
              (b ^ (-(j : ℤ)) * b ^ j) *
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)))) /
            (((-1 : ℂ) ^ j * (-1 : ℂ) ^ j * a ^ (-(j : ℤ)) *
              q ^ (-(j.choose 2 : ℤ)) * q ^ (-(j.choose 2 : ℤ)) *
              (q ^ (-(j : ℤ)) * q ^ (-(j : ℤ)))) * b ^ j *
              (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by ring
        _ = (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
              a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (b ^ j)⁻¹) /
            (qPochhammer q q j * qPochhammer (a * q / b) q j) := by
          rw [hsign, ha_comb, hq_ch, hb_cancel]
          field_simp [hne_s, hne_a, hne_q1, hne_q2, hne_b]
        _ = _ := by rw [hb_inv]
    -- Simplify RHS of `hL2`
    have hRHS_pref :
        qPochhammer (a⁻¹ * q⁻¹) q⁻¹ N / qPochhammer (a⁻¹ * q⁻¹ / b⁻¹) q⁻¹ N =
        b ^ (-(N : ℤ)) * (qPochhammer (a * q) q N / qPochhammer (a * q / b) q N) := by
      rw [qPochhammer_inv_base haq_ne0 hq0 N, haq_inv,
        qPochhammer_inv_base haqb_ne0 hq0 N, haqb_inv]
      have hfac : (-(a⁻¹ * q⁻¹ / b⁻¹)) ^ N = (-(a⁻¹ * q⁻¹)) ^ N * b ^ N := by
        rw [div_inv_eq_mul, show -(a⁻¹ * q⁻¹ * b) = (-(a⁻¹ * q⁻¹)) * b by ring, mul_pow]
      have hne1 : (-(a⁻¹ * q⁻¹)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr haq_ne0)
      have hne2 : q ^ (-(N.choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      have hne3 : b ^ N ≠ 0 := pow_ne_zero N hb0
      have hbinv : (b ^ N)⁻¹ = b ^ (-(N : ℤ)) := by rw [← zpow_natCast b N, ← zpow_neg]
      rw [hfac, ← hbinv]
      field_simp [hne1, hne2, hne3]
    have hRHS_sum :
        ∑ j ∈ Finset.range (N + 1),
          (qPochhammer b⁻¹ q⁻¹ j / qPochhammer q⁻¹ q⁻¹ j) *
            (a⁻¹ * (q⁻¹) ^ (N + 1) / b⁻¹) ^ j =
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [qPochhammer_inv_base (inv_ne_zero hb0) hq0 j, inv_inv,
        qPochhammer_inv_base (inv_ne_zero hq0) hq0 j, inv_inv]
      have hpow_b : (-b⁻¹) ^ j = (-1 : ℂ) ^ j * b ^ (-(j : ℤ)) := by
        rw [show -b⁻¹ = (-1 : ℂ) * b⁻¹ by ring, mul_pow, inv_pow, ← zpow_natCast b, ← zpow_neg]
      have hpow_q : (-q⁻¹) ^ j = (-1 : ℂ) ^ j * q ^ (-(j : ℤ)) := by
        rw [show -q⁻¹ = (-1 : ℂ) * q⁻¹ by ring, mul_pow, inv_pow, ← zpow_natCast q, ← zpow_neg]
      have harg : (a⁻¹ * (q⁻¹) ^ (N + 1) / b⁻¹) ^ j =
          a ^ (-(j : ℤ)) * q ^ (-(((N + 1) * j : ℕ) : ℤ)) * b ^ j := by
        rw [div_inv_eq_mul, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul,
          ← zpow_natCast a, ← zpow_neg, ← zpow_natCast q, ← zpow_neg]
      have hb_cancel : b ^ (-(j : ℤ)) * b ^ j = 1 := by
        rw [← zpow_natCast b j, ← zpow_add₀ hb0, neg_add_cancel, zpow_zero]
      have hq_comb : q ^ (-(((N + 1) * j : ℕ) : ℤ)) / q ^ (-(j : ℤ)) =
          q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) := by
        rw [← zpow_sub₀ hq0]
        congr 1; push_cast; ring
      have hne_s : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hne_q1 : q ^ (-(j : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      have hne_q2 : q ^ (-(j.choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      rw [hpow_b, hpow_q, harg]
      calc
        ((-1 : ℂ) ^ j * b ^ (-(j : ℤ)) * q ^ (-(j.choose 2 : ℤ)) * qPochhammer b q j /
            ((-1 : ℂ) ^ j * q ^ (-(j : ℤ)) * q ^ (-(j.choose 2 : ℤ)) * qPochhammer q q j)) *
          (a ^ (-(j : ℤ)) * q ^ (-(((N + 1) * j : ℕ) : ℤ)) * b ^ j)
          = (b ^ (-(j : ℤ)) * b ^ j) *
              (q ^ (-(((N + 1) * j : ℕ) : ℤ)) / q ^ (-(j : ℤ))) *
              (((-1 : ℂ) ^ j * q ^ (-(j.choose 2 : ℤ))) /
                ((-1 : ℂ) ^ j * q ^ (-(j.choose 2 : ℤ)))) *
              (qPochhammer b q j * a ^ (-(j : ℤ)) / qPochhammer q q j) := by ring
        _ = qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
              qPochhammer q q j := by
          rw [hb_cancel, hq_comb, div_self (mul_ne_zero hne_s hne_q2)]; ring
    rw [hLHS_congr, hRHS_pref, hRHS_sum] at hL2
    -- Solve for the truncated sum `∑_{j=0}^N`
    have haqN_ne : qPochhammer (a * q) q N ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _
      rw [mul_assoc, ← pow_succ']
      exact ha k
    have htrunc :
        ∑ j ∈ Finset.range (N + 1),
          qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j =
        (b ^ N * qPochhammer (a * q / b) q N / qPochhammer (a * q) q N) *
          (1 + ∑ j ∈ Finset.Icc 1 N,
            (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
              a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ (-(j : ℤ))) /
              (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by
      rw [hL2]
      have hb_cancel : b ^ N * b ^ (-(N : ℤ)) = 1 := by
        rw [← zpow_natCast b N, ← zpow_add₀ hb0, add_neg_cancel, zpow_zero]
      have hdenN := hden_aqb N
      symm
      calc
        b ^ N * qPochhammer (a * q / b) q N / qPochhammer (a * q) q N *
            (b ^ (-(N : ℤ)) * (qPochhammer (a * q) q N / qPochhammer (a * q / b) q N) *
              ∑ j ∈ Finset.range (N + 1),
                qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
                  qPochhammer q q j)
          = (b ^ N * b ^ (-(N : ℤ))) *
              (qPochhammer (a * q / b) q N / qPochhammer (a * q / b) q N) *
              (qPochhammer (a * q) q N / qPochhammer (a * q) q N) *
              ∑ j ∈ Finset.range (N + 1),
                qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
                  qPochhammer q q j := by ring
        _ = ∑ j ∈ Finset.range (N + 1),
              qPochhammer b q j * q ^ ((j : ℤ) * (1 - (N + 1 : ℤ))) * a ^ (-(j : ℤ)) /
                qPochhammer q q j := by
          rw [hb_cancel, div_self hdenN, div_self haqN_ne, one_mul, one_mul, one_mul]
    -- Split `j = N + 1` from `andrewsAAux a b q (N + 1)`
    simp only [andrewsAAux, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, htrunc, mul_add, add_comm]
    have hq_last :
        q ^ ((N + 1).choose 2) * q ^ (((N + 1 : ℕ) : ℤ) * (1 - (N + 1 : ℤ))) =
        q ^ (-((N + 1).choose 2 : ℤ)) := by
      rw [← zpow_natCast q ((N + 1).choose 2), ← zpow_add₀ hq0]
      congr 1
      have hch : (2 : ℤ) * ((N + 1).choose 2 : ℤ) = ((N + 1 : ℕ) : ℤ) * (N : ℤ) := by
        have h2dvd : 2 ∣ (N + 1) * N := by
          simpa only [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (N + 1)).two_dvd
        have hnat : 2 * (N + 1).choose 2 = (N + 1) * N := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]; exact Nat.mul_div_cancel' h2dvd
        exact_mod_cast hnat
      have hcast : ((N + 1 : ℕ) : ℤ) * (1 - (N + 1 : ℤ)) = -(((N + 1 : ℕ) : ℤ) * (N : ℤ)) := by
        push_cast; ring
      linarith
    apply congr_arg₂ (· + ·)
    · calc
        (-1 : ℂ) ^ (N + 1) * qPochhammer (a * q) q N * (1 - a * q ^ (2 * (N + 1))) *
              q ^ (N + 1).choose 2 / qPochhammer (b * q) q (N + 1) *
            (qPochhammer b q (N + 1) * q ^ (((N + 1 : ℕ) : ℤ) * (1 - (N + 1 : ℤ))) *
              a ^ (-((N + 1 : ℕ) : ℤ)) / qPochhammer q q (N + 1))
          = ((-1 : ℂ) ^ (N + 1) * qPochhammer (a * q) q N * qPochhammer b q (N + 1) *
              a ^ (-((N + 1 : ℕ) : ℤ)) *
              (q ^ (N + 1).choose 2 * q ^ (((N + 1 : ℕ) : ℤ) * (1 - (N + 1 : ℤ)))) *
              (1 - a * q ^ (2 * (N + 1)))) /
            (qPochhammer (b * q) q (N + 1) * qPochhammer q q (N + 1)) := by ring
        _ = _ := by rw [hq_last]
    · rw [← mul_assoc]
      apply congr_arg (· * _)
      field_simp [haqN_ne]

private noncomputable def andrewsA'Aux (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) * andrewsAAux a b q n

private noncomputable def andrewsB'Aux (b q : ℂ) (n : ℕ) : ℂ :=
  1 / qPochhammer (b * q) q n

private theorem thm_four_ne_zero {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb0 : b ≠ 0) (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (andrewsA'Aux a b q) (andrewsB'Aux b q) := by
  have hbp := baileyLemma_limit hq0 hq1 ha0 ha (pair_one_aux hq0 hq1 ha0 ha hb)
  intro N
  have hN := hbp N
  have hB_eq :
      ∑ j ∈ Finset.range (N + 1),
        (a ^ j * q ^ (j ^ 2) / qPochhammer q q (N - j)) * andrewsBAux a b q j =
      andrewsB'Aux b q N := by
    have hqN : qPochhammer q q N ≠ 0 := qPochhammer_self_ne_zero hq1 N
    have hsum1 :
        ∑ j ∈ Finset.range (N + 1),
          (a ^ j * q ^ (j ^ 2) / qPochhammer q q (N - j)) * andrewsBAux a b q j =
        (1 / qPochhammer q q N) *
          ∑ j ∈ Finset.range (N + 1),
            (qPochhammer (q ^ (-(N : ℤ))) q j * qPochhammer b q j /
              (qPochhammer q q j * qPochhammer (b * q) q j)) * (q ^ (N + 1)) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub := one_div_qPochhammer_sub hq0 hjN hqN
      have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have ha_cancel : a ^ j * a ^ (-(j : ℤ)) = 1 := by
        rw [← zpow_natCast a j, ← zpow_add₀ ha0, add_neg_cancel, zpow_zero]
      have hq_exp :
          q ^ (j ^ 2) * q ^ ((N * j : ℤ) - (j.choose 2 : ℤ)) * q ^ (-(j.choose 2 : ℤ)) =
          (q ^ (N + 1)) ^ j := by
        rw [← pow_mul, ← zpow_natCast q (j ^ 2), ← zpow_natCast q ((N + 1) * j),
          ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        have h2ch : (2 : ℤ) * (j.choose 2 : ℤ) + (j : ℤ) = ((j ^ 2 : ℕ) : ℤ) := by
          have h2dvd : 2 ∣ j * (j - 1) := (Nat.even_mul_pred_self j).two_dvd
          have hnat : 2 * j.choose 2 = j * (j - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' h2dvd
          cases j with
          | zero => simp
          | succ k =>
            have hnat' : 2 * (k + 1).choose 2 + (k + 1) = (k + 1) ^ 2 := by
              rw [hnat, Nat.add_sub_cancel]; ring
            exact_mod_cast hnat'
        push_cast at h2ch ⊢
        linarith
      simp only [andrewsBAux]
      calc
        a ^ j * q ^ (j ^ 2) / qPochhammer q q (N - j) *
            ((-1 : ℂ) ^ j * qPochhammer b q j * q ^ (-(j.choose 2 : ℤ)) * a ^ (-(j : ℤ)) /
              (qPochhammer q q j * qPochhammer (b * q) q j))
          = (1 / qPochhammer q q (N - j)) *
              (a ^ j * q ^ (j ^ 2) * (-1 : ℂ) ^ j * qPochhammer b q j * q ^ (-(j.choose 2 : ℤ)) *
                a ^ (-(j : ℤ)) / (qPochhammer q q j * qPochhammer (b * q) q j)) := by ring
        _ = (qPochhammer (q ^ (-(N : ℤ))) q j / qPochhammer q q N * (-1 : ℂ) ^ j *
              q ^ ((N * j : ℤ) - (j.choose 2 : ℤ))) *
              (a ^ j * q ^ (j ^ 2) * (-1 : ℂ) ^ j * qPochhammer b q j * q ^ (-(j.choose 2 : ℤ)) *
                a ^ (-(j : ℤ)) / (qPochhammer q q j * qPochhammer (b * q) q j)) := by rw [hsub]
        _ = (1 / qPochhammer q q N) *
              (qPochhammer (q ^ (-(N : ℤ))) q j * qPochhammer b q j /
                (qPochhammer q q j * qPochhammer (b * q) q j)) *
              ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (a ^ j * a ^ (-(j : ℤ))) *
              (q ^ (j ^ 2) * q ^ ((N * j : ℤ) - (j.choose 2 : ℤ)) * q ^ (-(j.choose 2 : ℤ))) := by
            ring
        _ = _ := by rw [hsign, ha_cancel, hq_exp]; ring
    have hhyper :
        ∑ j ∈ Finset.range (N + 1),
          (qPochhammer (q ^ (-(N : ℤ))) q j * qPochhammer b q j /
            (qPochhammer q q j * qPochhammer (b * q) q j)) * (q ^ (N + 1)) ^ j =
        basicHypergeom [q ^ (-(N : ℤ)), b] [b * q] q (q ^ (N + 1)) := by
      rw [basicHypergeom_two_one]
      symm
      apply tsum_eq_sum
      intro j hj
      have hgt : N < j := by
        simp only [Finset.mem_range] at hj; omega
      rw [qPochhammer_neg_of_gt hq0 hgt, zero_mul, zero_div, zero_mul]
    have harg_eq : (b * q) / (q ^ (-(N : ℤ)) * b) = q ^ (N + 1) := by
      rw [div_eq_iff (mul_ne_zero (zpow_ne_zero _ hq0) hb0)]
      have hq1' : q ^ (N + 1) * q ^ (-(N : ℤ)) = q := by
        rw [← zpow_natCast q (N + 1), ← zpow_add₀ hq0]
        have : ((N + 1 : ℕ) : ℤ) + -(N : ℤ) = 1 := by push_cast; ring
        rw [this, zpow_one]
      calc
        b * q = b * (q ^ (N + 1) * q ^ (-(N : ℤ))) := by rw [hq1']
        _ = q ^ (N + 1) * (q ^ (-(N : ℤ)) * b) := by ring
    have harg_lt : ‖(b * q) / (q ^ (-(N : ℤ)) * b)‖ < 1 := by
      rw [harg_eq, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero N)
    have hc : ∀ m : ℕ, (b * q) * q ^ m ≠ 1 := by
      intro m; rw [mul_assoc, ← pow_succ']; exact hb m
    have hG := qGauss hq1 (zpow_ne_zero _ hq0) hb0 hc harg_lt
    rw [harg_eq] at hG
    have hca : (b * q) / q ^ (-(N : ℤ)) = (b * q) * q ^ N := by
      rw [div_eq_mul_inv, zpow_neg, inv_inv, zpow_natCast]
    have hcb : (b * q) / b = q := mul_div_cancel_left₀ q hb0
    have hqN1 : q ^ (N + 1) = q * q ^ N := pow_succ' q N
    have hne_bqN : qPochhammerInf ((b * q) * q ^ N) q ≠ 0 := by
      apply qPochhammerInf_ne_zero hq1
      intro k
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_succ']
      exact hb (N + k)
    have hne_qN : qPochhammerInf (q * q ^ N) q ≠ 0 := by
      apply qPochhammerInf_ne_zero hq1
      intro k h
      rw [mul_assoc, ← pow_add, ← pow_succ'] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    rw [hsum1, hhyper, hG, hca, hcb, hqN1]
    simp only [qPochhammerInfList_cons, qPochhammerInfList_nil, mul_one, andrewsB'Aux]
    rw [qPochhammerInf_split (b * q) hq1 N, qPochhammerInf_split q hq1 N]
    have hbqN_ne : qPochhammer (b * q) q N ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _; rw [mul_assoc, ← pow_succ']; exact hb k
    field_simp [hqN, hbqN_ne, hne_bqN, hne_qN]
  simpa only [hB_eq, andrewsA'Aux] using hN

private theorem tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem thm_four_aux {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (andrewsA'Aux a b q) (andrewsB'Aux b q) := by
  by_cases hb0 : b = 0
  · subst hb0
    intro N
    let u : ℕ → ℂ := fun m ↦ (((m : ℝ) + 2)⁻¹ : ℂ)
    have hu_ne : ∀ m : ℕ, u m ≠ 0 := by
      intro m
      simp only [u, ne_eq, inv_eq_zero]
      exact_mod_cast (show (m : ℝ) + 2 ≠ 0 by positivity)
    have hu_hb : ∀ m k : ℕ, u m * q ^ (k + 1) ≠ 1 := by
      intro m k h
      have h1 : ‖u m * q ^ (k + 1)‖ = 1 := by rw [h, norm_one]
      have hu_norm : ‖u m‖ < 1 := by
        dsimp only [u]
        have hcast : (((m : ℝ) + 2 : ℝ) : ℂ) = ((m : ℝ) : ℂ) + 2 := by push_cast; rfl
        rw [norm_inv, ← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_lt_one_iff₀]
        right; linarith
      have hq_le : ‖q ^ (k + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
      rw [norm_mul] at h1
      have hlt : ‖u m‖ * ‖q ^ (k + 1)‖ < 1 :=
        (mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)).trans_lt (by simpa using hu_norm)
      linarith
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds (0 : ℂ)) := by
      have hreal : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
      simpa only [u, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_zero] using hcomp
    have h_eq : ∀ m : ℕ,
        andrewsB'Aux (u m) q N =
          ∑ r ∈ Finset.range (N + 1),
            andrewsA'Aux a (u m) q r /
              (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) :=
      fun m ↦ thm_four_ne_zero hq0 hq1 ha0 ha (hu_ne m) (hu_hb m) N
    have hL : Filter.Tendsto (fun m ↦ andrewsB'Aux (u m) q N) Filter.atTop
        (nhds (andrewsB'Aux 0 q N)) := by
      simp only [andrewsB'Aux]
      have hden0 : qPochhammer (0 * q) q N ≠ 0 := by simp [qPochhammer_zero_left]
      exact tendsto_const_nhds.div
        (((continuous_qPochhammer q N).continuousAt.tendsto).comp (hu_lim.mul_const q)) hden0
    have hA_lim : ∀ r : ℕ,
        Filter.Tendsto (fun m ↦ andrewsAAux a (u m) q r) Filter.atTop
          (nhds (andrewsAAux a 0 q r)) := by
      intro r
      cases r with
      | zero => exact tendsto_const_nhds
      | succ s =>
        simp only [andrewsAAux]
        have hden0 : qPochhammer (0 * q) q (s + 1) ≠ 0 := by simp [qPochhammer_zero_left]
        have hpref : Filter.Tendsto
            (fun m ↦ (-1 : ℂ) ^ (s + 1) * qPochhammer (a * q) q s *
              (1 - a * q ^ (2 * (s + 1))) * q ^ (s + 1).choose 2 /
                qPochhammer (u m * q) q (s + 1))
            Filter.atTop
            (nhds ((-1 : ℂ) ^ (s + 1) * qPochhammer (a * q) q s *
              (1 - a * q ^ (2 * (s + 1))) * q ^ (s + 1).choose 2 /
                qPochhammer (0 * q) q (s + 1))) :=
          tendsto_const_nhds.div
            (((continuous_qPochhammer q (s + 1)).continuousAt.tendsto).comp (hu_lim.mul_const q))
            hden0
        have hsum : Filter.Tendsto
            (fun m ↦ ∑ j ∈ Finset.range (s + 2),
              qPochhammer (u m) q j * q ^ ((j : ℤ) * (1 - (s + 1 : ℤ))) * a ^ (-(j : ℤ)) /
                qPochhammer q q j)
            Filter.atTop
            (nhds (∑ j ∈ Finset.range (s + 2),
              qPochhammer 0 q j * q ^ ((j : ℤ) * (1 - (s + 1 : ℤ))) * a ^ (-(j : ℤ)) /
                qPochhammer q q j)) := by
          apply tendsto_finset_sum_aux
          intro j _
          exact (((((continuous_qPochhammer q j).continuousAt.tendsto).comp hu_lim).mul_const _).mul_const _).div_const _
        exact hpref.mul hsum
    have hR : Filter.Tendsto
        (fun m ↦ ∑ r ∈ Finset.range (N + 1),
          andrewsA'Aux a (u m) q r /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)))
        Filter.atTop
        (nhds (∑ r ∈ Finset.range (N + 1),
          andrewsA'Aux a 0 q r /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)))) := by
      apply tendsto_finset_sum_aux
      intro r _
      simp only [andrewsA'Aux]
      exact ((hA_lim r).const_mul _).div_const _
    exact tendsto_nhds_unique hL (by simpa only [← h_eq] using hR)
  · exact thm_four_ne_zero hq0 hq1 ha0 ha hb0 hb

private theorem one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 + q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by
    have : q ^ k = -1 := by linear_combination h
    rw [this, norm_neg, norm_one]
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
  linarith

private theorem two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  have h2dvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' h2dvd
  cases n with
  | zero => simp
  | succ k => rw [hnat, Nat.add_sub_cancel]; ring

private theorem sum_Icc_eq_of_rec {S τ : ℕ → ℂ} (h1 : S 1 = 1)
    (hstep : ∀ n ≥ 1, S (n + 1) - S n = τ n) :
    ∀ n ≥ 1, 1 + ∑ j ∈ Finset.Icc 1 (n - 1), τ j = S n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using h1.symm
    | succ k =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
      simp only [Nat.add_sub_cancel]
      rw [hsplit, Finset.sum_insert hnm]
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih
      have hs := hstep (k + 1) (by omega)
      linear_combination hih - hs

private theorem cPoly_zero (q : ℂ) : cPoly q 0 = 1 := by
  simp [cPoly]

private theorem neg_one_zpow_neg_nat (n : ℕ) : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private theorem cPoly_succ (q : ℂ) (n : ℕ) :
    cPoly q (n + 1) = q ^ (2 * n + 1) * cPoly q n + 2 * (-1 : ℂ) ^ (n + 1) := by
  simp only [cPoly]
  have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
      insert (-((n + 1 : ℕ) : ℤ))
        (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm1 : -((n + 1 : ℕ) : ℤ) ∉
      insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnm2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.mul_sum]
  have hinner :
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (-1 : ℂ) ^ j * q ^ ((((n + 1 : ℕ) : ℤ) ^ 2 - j ^ 2).toNat) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        q ^ (2 * n + 1) * ((-1 : ℂ) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hnn : 0 ≤ (n : ℤ) ^ 2 - j ^ 2 := by nlinarith
    have hsplit_int : ((n + 1 : ℕ) : ℤ) ^ 2 - j ^ 2 =
        ((2 * n + 1 : ℕ) : ℤ) + ((n : ℤ) ^ 2 - j ^ 2) := by push_cast; ring
    have hexp : (((n + 1 : ℕ) : ℤ) ^ 2 - j ^ 2).toNat =
        (2 * n + 1) + ((n : ℤ) ^ 2 - j ^ 2).toNat := by
      rw [hsplit_int, Int.toNat_add (by omega) hnn, Int.toNat_natCast]
    rw [hexp, pow_add]; ring
  rw [hinner]
  simp only [neg_sq, sub_self, Int.toNat_zero, pow_zero, mul_one, zpow_natCast,
    neg_one_zpow_neg_nat]
  ring

private theorem cPoly_one (q : ℂ) : cPoly q 1 = q - 2 := by
  have h := cPoly_succ q 0
  rw [cPoly_zero] at h
  simpa [sub_eq_add_neg] using h

private theorem ePoly_zero (q : ℂ) : ePoly q 0 = 1 := by
  simp [ePoly]

private theorem ePoly_succ (q : ℂ) (n : ℕ) :
    ePoly q (n + 1) = q ^ (4 * n + 3) * ePoly q n + 1 + q ^ (2 * n + 2) := by
  simp only [ePoly]
  have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
      insert (-((n + 1 : ℕ) : ℤ))
        (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm1 : -((n + 1 : ℕ) : ℤ) ∉
      insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnm2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.mul_sum]
  have hinner :
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        q ^ ((2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) - 2 * j ^ 2 - j).toNat) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        q ^ (4 * n + 3) * q ^ ((2 * (n : ℤ) ^ 2 + (n : ℤ) - 2 * j ^ 2 - j).toNat) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hnn : 0 ≤ 2 * (n : ℤ) ^ 2 + (n : ℤ) - 2 * j ^ 2 - j := by
      have : 2 * (n : ℤ) ^ 2 + (n : ℤ) - 2 * j ^ 2 - j =
          ((n : ℤ) - j) * (2 * ((n : ℤ) + j) + 1) := by ring
      rw [this]; nlinarith
    have hsplit_int : 2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) - 2 * j ^ 2 - j =
        ((4 * n + 3 : ℕ) : ℤ) + (2 * (n : ℤ) ^ 2 + (n : ℤ) - 2 * j ^ 2 - j) := by
      push_cast; ring
    have hexp : (2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) - 2 * j ^ 2 - j).toNat =
        (4 * n + 3) + (2 * (n : ℤ) ^ 2 + (n : ℤ) - 2 * j ^ 2 - j).toNat := by
      rw [hsplit_int, Int.toNat_add (by omega) hnn, Int.toNat_natCast]
    rw [hexp, pow_add]
  have he1 : (2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) -
      2 * (-((n + 1 : ℕ) : ℤ)) ^ 2 - -((n + 1 : ℕ) : ℤ)).toNat = 2 * n + 2 := by
    have : 2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) -
        2 * (-((n + 1 : ℕ) : ℤ)) ^ 2 - -((n + 1 : ℕ) : ℤ) = ((2 * n + 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  have he2 : (2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) -
      2 * ((n + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ)).toNat = 0 := by
    have : 2 * ((n + 1 : ℕ) : ℤ) ^ 2 + ((n + 1 : ℕ) : ℤ) -
        2 * ((n + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) = 0 := by ring
    rw [this]; rfl
  rw [hinner, he1, he2, pow_zero]
  ring

private theorem ePoly_one (q : ℂ) : ePoly q 1 = q ^ 3 + 1 + q ^ 2 := by
  have h := ePoly_succ q 0
  rw [ePoly_zero] at h
  simpa using h

private theorem alpha_f0_eq_andrewsA' {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_f0 q n = andrewsA'Aux 1 (-1) q n := by
  cases n with
  | zero => simp [alpha_f0, cPoly_zero, andrewsA'Aux, andrewsAAux]
  | succ m =>
    set N : ℕ := m + 1
    have hN1 : 1 ≤ N := Nat.succ_pos m
    have ha : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
      intro k h; rw [one_mul] at h
      exact one_sub_pow_ne_zero hq1 (Nat.succ_pos k) (sub_eq_zero.mpr h.symm)
    have hb : ∀ k : ℕ, (-1 : ℂ) * q ^ (k + 1) ≠ 1 := by
      intro k h
      exact one_add_pow_ne_zero hq1 (by omega : 0 < k + 1) (by linear_combination -h)
    have hab : ∀ k : ℕ, ((1 : ℂ) * q / (-1 : ℂ)) * q ^ k ≠ 1 := by
      intro k h
      have : (-1 : ℂ) * q ^ (k + 1) = 1 := by
        rw [show q ^ (k + 1) = q * q ^ k from pow_succ' q k]
        linear_combination h
      exact hb k this
    have h3 := (thm_three_aux hq0 hq1 one_ne_zero ha (by norm_num) hb hab).2 N hN1
    have hτ_eq : ∀ j ∈ Finset.Icc 1 (N - 1),
        (qPochhammer (1 * q) q (j - 1) * (1 - 1 * q ^ (2 * j)) * qPochhammer (-1) q j *
          (1 : ℂ) ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (-(j : ℤ))) /
          (qPochhammer q q j * qPochhammer (1 * q / -1) q j) =
        2 * (-1 : ℂ) ^ j / ((q ^ (j.choose 2)) ^ 2 * q ^ j) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : qPochhammer q q j = qPochhammer q q (j - 1) * (1 - q ^ j) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_right, ← pow_succ', show j - 1 + 1 = j by omega]
      have h2 : qPochhammer (-1) q j = 2 * qPochhammer (-q) q (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_left]; norm_num
      have h3' : qPochhammer (-q) q j = qPochhammer (-q) q (j - 1) * (1 + q ^ j) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_right]
        have hqp : q * q ^ (j - 1) = q ^ j := by
          rw [← pow_succ', show j - 1 + 1 = j by omega]
        rw [show -q * q ^ (j - 1) = -(q * q ^ (j - 1)) by ring, hqp]; ring
      have hq2 : q ^ (2 * j) = (q ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
      have hqinv : q ^ (-((j ^ 2 : ℕ) : ℤ)) = ((q ^ (j.choose 2)) ^ 2 * q ^ j)⁻¹ := by
        rw [zpow_neg, zpow_natCast, ← two_mul_choose_two_add_self j, pow_add,
          show 2 * j.choose 2 = j.choose 2 * 2 by ring, pow_mul]
      have hne1 : qPochhammer q q (j - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
      have hne2 : qPochhammer (-q) q (j - 1) ≠ 0 := by
        apply qPochhammer_ne_zero
        intro k _; rw [show -q * q ^ k = (-1 : ℂ) * q ^ (k + 1) by rw [pow_succ']; ring]
        exact hb k
      have hne3 : 1 - q ^ j ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
      have hne4 : 1 + q ^ j ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
      have hne5 : q ^ (j.choose 2) ≠ 0 := pow_ne_zero _ hq0
      have hne6 : q ^ j ≠ 0 := pow_ne_zero _ hq0
      rw [one_mul, one_mul, one_zpow, mul_one, show q / (-1 : ℂ) = -q by ring,
        h1, h2, h3', hq2, hqinv, neg_one_zpow_neg_nat]
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
      ring
    let St : ℕ → ℂ := fun k ↦ (cPoly q k - 2 * (-1 : ℂ) ^ k) / ((q ^ (k.choose 2)) ^ 2 * q ^ k)
    have hS1 : St 1 = 1 := by
      dsimp only [St]
      rw [cPoly_one, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero, one_pow, one_mul, pow_one,
        pow_one]
      field_simp [hq0]; ring
    have hSstep : ∀ k ≥ 1, St (k + 1) - St k =
        2 * (-1 : ℂ) ^ k / ((q ^ (k.choose 2)) ^ 2 * q ^ k) := by
      intro k _
      dsimp only [St]
      rw [cPoly_succ,
        show q ^ (2 * k + 1) = q * (q ^ k) ^ 2 by rw [pow_succ, ← pow_mul, mul_comm k 2]; ring]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring
      rw [hch, pow_add q (k.choose 2) k, pow_succ' q k, pow_succ (-1 : ℂ) k]
      have hne1 : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq0
      have hne2 : q ^ k ≠ 0 := pow_ne_zero _ hq0
      field_simp [hq0, hne1, hne2]
      ring
    have hS_eq :
        1 + ∑ j ∈ Finset.Icc 1 (N - 1),
          (qPochhammer (1 * q) q (j - 1) * (1 - 1 * q ^ (2 * j)) * qPochhammer (-1) q j *
            (1 : ℂ) ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (-(j : ℤ))) /
            (qPochhammer q q j * qPochhammer (1 * q / -1) q j) = St N := by
      rw [Finset.sum_congr rfl hτ_eq]
      exact sum_Icc_eq_of_rec hS1 hSstep N hN1
    -- Simplify `Φ_N` and `Π_N`
    have h1 : qPochhammer q q N = qPochhammer q q (N - 1) * (1 - q ^ N) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right, ← pow_succ', show N - 1 + 1 = N by omega]
    have h2 : qPochhammer (-1) q N = 2 * qPochhammer (-q) q (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_left]; norm_num
    have h3' : qPochhammer (-q) q N = qPochhammer (-q) q (N - 1) * (1 + q ^ N) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      have hqp : q * q ^ (N - 1) = q ^ N := by
        rw [← pow_succ', show N - 1 + 1 = N by omega]
      rw [show -q * q ^ (N - 1) = -(q * q ^ (N - 1)) by ring, hqp]; ring
    have hq2 : q ^ (2 * N) = (q ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
    have hqN2 : q ^ (N ^ 2) = (q ^ (N.choose 2)) ^ 2 * q ^ N := by
      rw [← two_mul_choose_two_add_self N, pow_add,
        show 2 * N.choose 2 = N.choose 2 * 2 by ring, pow_mul]
    have hqNch_neg : q ^ (-(N.choose 2 : ℤ)) = (q ^ (N.choose 2))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hne1 : qPochhammer q q (N - 1) ≠ 0 := qPochhammer_self_ne_zero hq1 _
    have hne2 : qPochhammer (-q) q (N - 1) ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _; rw [show -q * q ^ k = (-1 : ℂ) * q ^ (k + 1) by rw [pow_succ']; ring]
      exact hb k
    have hne3 : 1 - q ^ N ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : 1 + q ^ N ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
    have hne5 : q ^ (N.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne6 : q ^ N ≠ 0 := pow_ne_zero _ hq0
    have hsign_prod : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - 1) = -1 := by
      rw [← pow_add, show N + (N - 1) = 2 * (N - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hA'_val : andrewsA'Aux 1 (-1) q N =
        q ^ (N.choose 2) * ((q ^ N - 1) * cPoly q N + 2 * (-1 : ℂ) ^ N) := by
      simp only [andrewsA'Aux, one_pow, one_mul]
      rw [h3, hS_eq]
      dsimp only [St]
      rw [one_mul, one_mul, one_zpow, show (q / (-1 : ℂ)) = -q by ring,
        show (-1 : ℂ) * q = -q by ring,
        show (-1 : ℂ) ^ N * q ^ N.choose 2 * (-1 : ℂ) ^ (N - 1) = -q ^ N.choose 2 by
          rw [mul_right_comm, hsign_prod]; ring,
        h1, h2, h3', hq2, hqN2, hqNch_neg]
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
      ring
    -- Match `alpha_f0 q (m + 1)` with `hA'_val`
    rw [hA'_val]
    simp only [alpha_f0]
    have hch1 : (m + 2).choose 2 = N.choose 2 + N := by
      dsimp only [N]; rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]; ring
    have hexp2 : ((m + 1) ^ 2 + 3 * (m + 1) - 2) / 2 = N.choose 2 + 2 * N - 1 := by
      have h2ch := two_mul_choose_two_add_self N
      dsimp only [N] at h2ch ⊢; omega
    have hpow2 : q ^ (((m + 1) ^ 2 + 3 * (m + 1) - 2) / 2) * q =
        q ^ (N.choose 2) * (q ^ N) ^ 2 := by
      rw [hexp2, ← pow_succ, show N.choose 2 + 2 * N - 1 + 1 = N.choose 2 + 2 * N by omega,
        pow_add, ← pow_mul, mul_comm 2 N]
    have hcrec : (q ^ N) ^ 2 * cPoly q m = q * (cPoly q N - 2 * (-1 : ℂ) ^ N) := by
      have hc := cPoly_succ q m
      have hq2m : q ^ (2 * m + 1) * q = (q ^ N) ^ 2 := by
        rw [← pow_succ, ← pow_mul]; congr 1; dsimp only [N]; omega
      calc
        (q ^ N) ^ 2 * cPoly q m = q ^ (2 * m + 1) * q * cPoly q m := by rw [hq2m]
        _ = q * (q ^ (2 * m + 1) * cPoly q m) := by ring
        _ = q * (cPoly q N - 2 * (-1 : ℂ) ^ N) := by rw [hc]; ring
    apply mul_right_cancel₀ hq0
    calc
      (q ^ (m + 2).choose 2 * cPoly q (m + 1) -
          q ^ (((m + 1) ^ 2 + 3 * (m + 1) - 2) / 2) * cPoly q m) * q
        = q ^ (m + 2).choose 2 * cPoly q N * q -
            (q ^ (((m + 1) ^ 2 + 3 * (m + 1) - 2) / 2) * q) * cPoly q m := by ring
      _ = q ^ (N.choose 2) * q ^ N * cPoly q N * q -
            q ^ (N.choose 2) * ((q ^ N) ^ 2 * cPoly q m) := by rw [hch1, pow_add, hpow2]; ring
      _ = q ^ (N.choose 2) * q ^ N * cPoly q N * q -
            q ^ (N.choose 2) * (q * (cPoly q N - 2 * (-1 : ℂ) ^ N)) := by rw [hcrec]
      _ = q ^ (N.choose 2) * ((q ^ N - 1) * cPoly q N + 2 * (-1 : ℂ) ^ N) * q := by ring

private theorem alpha_f1_eq_andrewsA' {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_f1 q n = andrewsA'Aux q (-1) q n := by
  cases n with
  | zero =>
    have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
    simp [alpha_f1, cPoly_zero, andrewsA'Aux, andrewsAAux, div_self h1q]
  | succ m =>
    set N : ℕ := m + 1
    have hN1 : 1 ≤ N := Nat.succ_pos m
    have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
    have h1pq : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq1 one_pos
    have ha : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
      intro k h; rw [← pow_succ'] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hb : ∀ k : ℕ, (-1 : ℂ) * q ^ (k + 1) ≠ 1 := by
      intro k h
      exact one_add_pow_ne_zero hq1 (by omega : 0 < k + 1) (by linear_combination -h)
    have hab : ∀ k : ℕ, (q * q / (-1 : ℂ)) * q ^ k ≠ 1 := by
      intro k h
      have : (-1 : ℂ) * q ^ (k + 1 + 1) = 1 := by
        rw [show q ^ (k + 1 + 1) = q * q * q ^ k by rw [pow_succ', pow_succ']; ring]
        linear_combination h
      exact hb (k + 1) this
    have h3 := (thm_three_aux hq0 hq1 hq0 ha (by norm_num) hb hab).2 N hN1
    have hτ_eq : ∀ j ∈ Finset.Icc 1 (N - 1),
        (qPochhammer (q * q) q (j - 1) * (1 - q * q ^ (2 * j)) * qPochhammer (-1) q j *
          q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (-(j : ℤ))) /
          (qPochhammer q q j * qPochhammer (q * q / -1) q j) =
        2 * (1 + q) * (-1 : ℂ) ^ j * (1 - q * (q ^ j) ^ 2) /
          ((1 - q) * (1 + q ^ j) * (1 + q * q ^ j) * (q ^ (j.choose 2)) ^ 2 * (q ^ j) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : qPochhammer q q j = (1 - q) * qPochhammer (q * q) q (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        exact qPochhammer_succ_left q q (j - 1)
      have h2 : qPochhammer (-1) q j = 2 * qPochhammer (-q) q (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_left]; norm_num
      have h3' : qPochhammer (-q) q j = qPochhammer (-q) q (j - 1) * (1 + q ^ j) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_right]
        have hqp : q * q ^ (j - 1) = q ^ j := by
          rw [← pow_succ', show j - 1 + 1 = j by omega]
        rw [show -q * q ^ (j - 1) = -(q * q ^ (j - 1)) by ring, hqp]; ring
      have h4 : qPochhammer (-q) q j = (1 + q) * qPochhammer (-(q * q)) q (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_left]; ring
      have h5 : qPochhammer (-(q * q)) q j =
          qPochhammer (-(q * q)) q (j - 1) * (1 + q * q ^ j) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qPochhammer_succ_right]
        have : q * q * q ^ (j - 1) = q * q ^ j := by
          rw [mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega]
        rw [show -(q * q) * q ^ (j - 1) = -(q * q * q ^ (j - 1)) by ring, this]; ring
      have hq2 : q ^ (2 * j) = (q ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
      have hqinv1 : q ^ (-(j : ℤ)) = (q ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have hqinv2 : q ^ (-((j ^ 2 : ℕ) : ℤ)) = ((q ^ (j.choose 2)) ^ 2 * q ^ j)⁻¹ := by
        rw [zpow_neg, zpow_natCast, ← two_mul_choose_two_add_self j, pow_add,
          show 2 * j.choose 2 = j.choose 2 * 2 by ring, pow_mul]
      have hne_qq : qPochhammer (q * q) q (j - 1) ≠ 0 := by
        intro h0; apply qPochhammer_self_ne_zero hq1 j; rw [h1, h0, mul_zero]
      have hne_mq : qPochhammer (-q) q (j - 1) ≠ 0 := by
        apply qPochhammer_ne_zero
        intro k _; rw [show -q * q ^ k = (-1 : ℂ) * q ^ (k + 1) by rw [pow_succ']; ring]
        exact hb k
      have hne3 : 1 + q ^ j ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
      have hne4 : 1 + q * q ^ j ≠ 0 := by
        rw [← pow_succ']; exact one_add_pow_ne_zero hq1 (by omega)
      have hne5 : q ^ (j.choose 2) ≠ 0 := pow_ne_zero _ hq0
      have hne6 : q ^ j ≠ 0 := pow_ne_zero _ hq0
      have hrel : qPochhammer (-(q * q)) q (j - 1) =
          qPochhammer (-q) q (j - 1) * (1 + q ^ j) / (1 + q) := by
        rw [eq_div_iff h1pq, mul_comm, ← h4, h3']
      rw [show q * q / (-1 : ℂ) = -(q * q) by ring, h1, h2, h5, hrel, hq2, hqinv1, hqinv2,
        neg_one_zpow_neg_nat]
      set Pqq : ℂ := qPochhammer (q * q) q (j - 1)
      field_simp [h1q, h1pq, hne_qq, hne_mq, hne3, hne4, hne5, hne6]
    let St : ℕ → ℂ := fun k ↦
      -((1 + q) * (cPoly q k - 2 * (-1 : ℂ) ^ k / (1 + q ^ k))) /
        ((1 - q) * (q ^ (k.choose 2)) ^ 2 * q ^ k)
    have hS1 : St 1 = 1 := by
      dsimp only [St]
      rw [cPoly_one, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero, one_pow, mul_one, pow_one,
        pow_one]
      field_simp [hq0, h1q, h1pq]; ring
    have hSstep : ∀ k ≥ 1, St (k + 1) - St k =
        2 * (1 + q) * (-1 : ℂ) ^ k * (1 - q * (q ^ k) ^ 2) /
          ((1 - q) * (1 + q ^ k) * (1 + q * q ^ k) * (q ^ (k.choose 2)) ^ 2 * (q ^ k) ^ 2) := by
      intro k hk
      dsimp only [St]
      rw [cPoly_succ,
        show q ^ (2 * k + 1) = q * (q ^ k) ^ 2 by rw [pow_succ, ← pow_mul, mul_comm k 2]; ring]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring
      rw [hch, pow_add q (k.choose 2) k, pow_succ' q k, pow_succ (-1 : ℂ) k]
      have hne1 : 1 + q ^ k ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
      have hne2 : 1 + q * q ^ k ≠ 0 := by
        rw [← pow_succ']; exact one_add_pow_ne_zero hq1 (by omega)
      have hne3 : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq0
      have hne4 : q ^ k ≠ 0 := pow_ne_zero _ hq0
      field_simp [hq0, h1q, h1pq, hne1, hne2, hne3, hne4]
      ring
    have hS_eq :
        1 + ∑ j ∈ Finset.Icc 1 (N - 1),
          (qPochhammer (q * q) q (j - 1) * (1 - q * q ^ (2 * j)) * qPochhammer (-1) q j *
            q ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (-(j : ℤ))) /
            (qPochhammer q q j * qPochhammer (q * q / -1) q j) = St N := by
      rw [Finset.sum_congr rfl hτ_eq]
      exact sum_Icc_eq_of_rec hS1 hSstep N hN1
    have h1 : qPochhammer q q N = (1 - q) * qPochhammer (q * q) q (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      exact qPochhammer_succ_left q q (N - 1)
    have h2 : qPochhammer (-1) q N = 2 * qPochhammer (-q) q (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_left]; norm_num
    have h3' : qPochhammer (-q) q N = qPochhammer (-q) q (N - 1) * (1 + q ^ N) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      have hqp : q * q ^ (N - 1) = q ^ N := by
        rw [← pow_succ', show N - 1 + 1 = N by omega]
      rw [show -q * q ^ (N - 1) = -(q * q ^ (N - 1)) by ring, hqp]; ring
    have h4 : qPochhammer (-q) q N = (1 + q) * qPochhammer (-(q * q)) q (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_left]; ring
    have hrel : qPochhammer (-(q * q)) q (N - 1) =
        qPochhammer (-q) q (N - 1) * (1 + q ^ N) / (1 + q) := by
      rw [eq_div_iff h1pq, mul_comm, ← h4, h3']
    have hq2 : q ^ (2 * N) = (q ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
    have hqN2 : q ^ (N ^ 2) = (q ^ (N.choose 2)) ^ 2 * q ^ N := by
      rw [← two_mul_choose_two_add_self N, pow_add,
        show 2 * N.choose 2 = N.choose 2 * 2 by ring, pow_mul]
    have hqinv1 : q ^ (-(N : ℤ)) = (q ^ N)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hqNch_neg : q ^ (-(N.choose 2 : ℤ)) = (q ^ (N.choose 2))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hsign_prod : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - 1) = -1 := by
      rw [← pow_add, show N + (N - 1) = 2 * (N - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hch1 : (N + 1).choose 2 = N.choose 2 + N := by
      rw [Nat.choose_succ_succ N 1, Nat.choose_one_right]; ring
    have hne_qq : qPochhammer (q * q) q (N - 1) ≠ 0 := by
      intro h0; apply qPochhammer_self_ne_zero hq1 N; rw [h1, h0, mul_zero]
    have hne_mq : qPochhammer (-q) q (N - 1) ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _; rw [show -q * q ^ k = (-1 : ℂ) * q ^ (k + 1) by rw [pow_succ']; ring]
      exact hb k
    have hne3 : 1 + q ^ N ≠ 0 := one_add_pow_ne_zero hq1 (by omega)
    have hne5 : q ^ (N.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne6 : q ^ N ≠ 0 := pow_ne_zero _ hq0
    simp only [alpha_f1, andrewsA'Aux]
    rw [h3, hS_eq]
    dsimp only [St]
    rw [show q * q / (-1 : ℂ) = -(q * q) by ring, show (-1 : ℂ) * q = -q by ring,
      show (-1 : ℂ) ^ N * q ^ N.choose 2 * (-1 : ℂ) ^ (N - 1) = -q ^ N.choose 2 by
        rw [mul_right_comm, hsign_prod]; ring,
      h1, h2, h3', hrel, hq2, hqN2, hqinv1, hqNch_neg, hch1, pow_add q (N.choose 2) N,
      show q ^ (2 * N + 1) = q * (q ^ N) ^ 2 by rw [pow_succ, ← pow_mul, mul_comm N 2]; ring]
    set Pqq : ℂ := qPochhammer (q * q) q (N - 1)
    field_simp [h1q, h1pq, hne_qq, hne_mq, hne3, hne5, hne6]
    ring

private theorem alpha_F0_S_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {N : ℕ} (hN1 : 1 ≤ N) :
    1 + ∑ j ∈ Finset.Icc 1 (N - 1),
      (qPochhammer (1 * q ^ 2) (q ^ 2) (j - 1) * (1 - 1 * (q ^ 2) ^ (2 * j)) *
        qPochhammer q⁻¹ (q ^ 2) j * (1 : ℂ) ^ (-(j : ℤ)) *
        (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) * (q⁻¹) ^ (-(j : ℤ))) /
        (qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (1 * q ^ 2 / q⁻¹) (q ^ 2) j) =
    -((1 - q) * (ePoly q N - 1 - q * (q ^ N) ^ 2 / (q - (q ^ N) ^ 2))) /
      (q * (q ^ (N.choose 2)) ^ 4 * (q ^ N) ^ 3) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
  have hq_odd_ne : ∀ k : ℕ, qPochhammer q (q ^ 2) k ≠ 0 := by
    intro k; apply qPochhammer_ne_zero
    intro i _; rw [← pow_mul, ← pow_succ']
    intro h; exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hq_sub_ne : ∀ k ≥ 1, q - (q ^ k) ^ 2 ≠ 0 := by
    intro k hk h
    have : 1 - q ^ (2 * k - 1) = 0 := by
      apply mul_left_cancel₀ hq0
      rw [mul_zero, mul_sub, mul_one, ← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega,
        show q ^ (2 * k) = (q ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
      exact h
    exact one_sub_pow_ne_zero hq1 (by omega) this
  have hτ_eq : ∀ j ∈ Finset.Icc 1 (N - 1),
      (qPochhammer (1 * q ^ 2) (q ^ 2) (j - 1) * (1 - 1 * (q ^ 2) ^ (2 * j)) *
        qPochhammer q⁻¹ (q ^ 2) j * (1 : ℂ) ^ (-(j : ℤ)) *
        (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) * (q⁻¹) ^ (-(j : ℤ))) /
        (qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (1 * q ^ 2 / q⁻¹) (q ^ 2) j) =
      -((1 - q) ^ 2 * (1 + (q ^ j) ^ 2)) /
        ((q ^ (j.choose 2)) ^ 4 * q ^ j * (q - (q ^ j) ^ 2) * (1 - q * (q ^ j) ^ 2)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 : qPochhammer (q ^ 2) (q ^ 2) j =
        qPochhammer (q ^ 2) (q ^ 2) (j - 1) * (1 - (q ^ j) ^ 2) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_right, ← pow_succ', show j - 1 + 1 = j by omega,
        ← pow_mul, mul_comm 2 j, pow_mul]
    have h2 : qPochhammer q⁻¹ (q ^ 2) j = (1 - q⁻¹) * qPochhammer q (q ^ 2) (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_left, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
    have h3' : qPochhammer q (q ^ 2) j =
        qPochhammer q (q ^ 2) (j - 1) * (1 - (q ^ j) ^ 2 / q) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      congr 2
      rw [eq_div_iff hq0, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ]
      congr 1; omega
    have h4 : qPochhammer q (q ^ 2) j = (1 - q) * qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      exact qPochhammer_succ_left q (q ^ 2) (j - 1)
    have h5 : qPochhammer (q * q ^ 2) (q ^ 2) j =
        qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) * (1 - q * (q ^ j) ^ 2) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      congr 2
      rw [mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega,
        ← pow_mul, mul_comm 2 j, pow_mul]
    have hrel : qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) =
        qPochhammer q (q ^ 2) (j - 1) * (1 - (q ^ j) ^ 2 / q) / (1 - q) := by
      rw [eq_div_iff h1q, mul_comm, ← h4, h3']
    have hQ4 : (q ^ 2) ^ (2 * j) = ((q ^ j) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQinv : (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) =
        ((q ^ (j.choose 2)) ^ 4 * (q ^ j) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul,
        show 2 * j ^ 2 = 4 * j.choose 2 + 2 * j by
          have := two_mul_choose_two_add_self j; omega,
        pow_add, show 4 * j.choose 2 = j.choose 2 * 4 by ring, pow_mul,
        show 2 * j = j * 2 by ring, pow_mul]
    have hbinv : (q⁻¹) ^ (-(j : ℤ)) = q ^ j := by
      rw [inv_zpow, zpow_neg, inv_inv, zpow_natCast]
    have hdiv1 : 1 - (q ^ j) ^ 2 / q = (q - (q ^ j) ^ 2) / q := by field_simp [hq0]
    have hne1 : qPochhammer (q ^ 2) (q ^ 2) (j - 1) ≠ 0 := qPochhammer_self_ne_zero hQ1 _
    have hne2 : qPochhammer q (q ^ 2) (j - 1) ≠ 0 := hq_odd_ne _
    have hne3 : 1 - (q ^ j) ^ 2 ≠ 0 := by
      rw [← pow_mul]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : q - (q ^ j) ^ 2 ≠ 0 := hq_sub_ne j hj1
    have hne5 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by
      rw [← pow_mul, ← pow_succ']; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne6 : q ^ (j.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne7 : q ^ j ≠ 0 := pow_ne_zero _ hq0
    rw [one_mul, one_mul, one_zpow, mul_one,
      show q ^ 2 / q⁻¹ = q * q ^ 2 by rw [div_inv_eq_mul]; ring,
      h1, h2, h5, hrel, hdiv1, hQ4, hQinv, hbinv]
    field_simp [hq0, h1q, hne1, hne2, hne3, hne4, hne5, hne6, hne7]
    ring
  let St : ℕ → ℂ := fun k ↦
    -((1 - q) * (ePoly q k - 1 - q * (q ^ k) ^ 2 / (q - (q ^ k) ^ 2))) /
      (q * (q ^ (k.choose 2)) ^ 4 * (q ^ k) ^ 3)
  have hS1 : St 1 = 1 := by
    dsimp only [St]
    rw [ePoly_one, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero, one_pow, mul_one, pow_one]
    have hne : q - q ^ 2 ≠ 0 := by simpa only [pow_one] using hq_sub_ne 1 le_rfl
    field_simp [hq0, h1q, hne]; ring
  have hSstep : ∀ k ≥ 1, St (k + 1) - St k =
      -((1 - q) ^ 2 * (1 + (q ^ k) ^ 2)) /
        ((q ^ (k.choose 2)) ^ 4 * q ^ k * (q - (q ^ k) ^ 2) * (1 - q * (q ^ k) ^ 2)) := by
    intro k hk
    dsimp only [St]
    rw [ePoly_succ,
      show q ^ (4 * k + 3) = q ^ 3 * (q ^ k) ^ 4 by
        rw [pow_add, ← pow_mul, mul_comm k 4]; ring,
      show q ^ (2 * k + 2) = q ^ 2 * (q ^ k) ^ 2 by
        rw [pow_add, ← pow_mul, mul_comm k 2]; ring]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring
    rw [hch, pow_add q (k.choose 2) k, pow_succ' q k]
    have hne1 : q - (q ^ k) ^ 2 ≠ 0 := hq_sub_ne k hk
    have hne2 : 1 - q * (q ^ k) ^ 2 ≠ 0 := by
      rw [← pow_mul, ← pow_succ']; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne2' : q - (q * q ^ k) ^ 2 ≠ 0 := by
      have : q - (q * q ^ k) ^ 2 = q * (1 - q * (q ^ k) ^ 2) := by ring
      rw [this]; exact mul_ne_zero hq0 hne2
    have hne3 : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne4 : q ^ k ≠ 0 := pow_ne_zero _ hq0
    field_simp [hq0, h1q, hne1, hne2, hne2', hne3, hne4]
    ring
  rw [Finset.sum_congr rfl hτ_eq]
  exact sum_Icc_eq_of_rec hS1 hSstep N hN1

private theorem alpha_F0_eq_andrewsA' {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_F0 q n = andrewsA'Aux 1 q⁻¹ (q ^ 2) n := by
  cases n with
  | zero => simp [alpha_F0, ePoly_zero, andrewsA'Aux, andrewsAAux]
  | succ m =>
    set N : ℕ := m + 1
    have hN1 : 1 ≤ N := Nat.succ_pos m
    have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
    have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
    have ha : ∀ k : ℕ, (1 : ℂ) * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h; rw [one_mul, ← pow_mul] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hb : ∀ k : ℕ, q⁻¹ * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h
      have hp : q⁻¹ * (q ^ 2) ^ (k + 1) = q ^ (2 * k + 1) := by
        rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hq0, one_mul]
      rw [hp] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hab : ∀ k : ℕ, ((1 : ℂ) * q ^ 2 / q⁻¹) * (q ^ 2) ^ k ≠ 1 := by
      intro k h
      have hp : ((1 : ℂ) * q ^ 2 / q⁻¹) * (q ^ 2) ^ k = q ^ (2 * k + 3) := by
        rw [one_mul, div_inv_eq_mul, ← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
      rw [hp] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have h3 := (thm_three_aux hQ0 hQ1 one_ne_zero ha (inv_ne_zero hq0) hb hab).2 N hN1
    have hq_odd_ne : ∀ k : ℕ, qPochhammer q (q ^ 2) k ≠ 0 := by
      intro k; apply qPochhammer_ne_zero
      intro i _; rw [← pow_mul, ← pow_succ']
      intro h; exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hq_sub_ne : ∀ k ≥ 1, q - (q ^ k) ^ 2 ≠ 0 := by
      intro k hk h
      have : 1 - q ^ (2 * k - 1) = 0 := by
        apply mul_left_cancel₀ hq0
        rw [mul_zero, mul_sub, mul_one, ← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega,
          show q ^ (2 * k) = (q ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
        exact h
      exact one_sub_pow_ne_zero hq1 (by omega) this
    have hS_eq := alpha_F0_S_eq hq0 hq1 hN1
    have h1 : qPochhammer (q ^ 2) (q ^ 2) N =
        qPochhammer (q ^ 2) (q ^ 2) (N - 1) * (1 - (q ^ N) ^ 2) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right, ← pow_succ', show N - 1 + 1 = N by omega,
        ← pow_mul, mul_comm 2 N, pow_mul]
    have h2 : qPochhammer q⁻¹ (q ^ 2) N = (1 - q⁻¹) * qPochhammer q (q ^ 2) (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_left, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
    have h3' : qPochhammer q (q ^ 2) N =
        qPochhammer q (q ^ 2) (N - 1) * (1 - (q ^ N) ^ 2 / q) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      congr 2
      rw [eq_div_iff hq0, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ]
      congr 1; omega
    have h4 : qPochhammer q (q ^ 2) N = (1 - q) * qPochhammer (q * q ^ 2) (q ^ 2) (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      exact qPochhammer_succ_left q (q ^ 2) (N - 1)
    have hrel : qPochhammer (q * q ^ 2) (q ^ 2) (N - 1) =
        qPochhammer q (q ^ 2) (N - 1) * (1 - (q ^ N) ^ 2 / q) / (1 - q) := by
      rw [eq_div_iff h1q, mul_comm, ← h4, h3']
    have hQ4 : (q ^ 2) ^ (2 * N) = ((q ^ N) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQN2 : (q ^ 2) ^ (N ^ 2) = (q ^ (N.choose 2)) ^ 4 * (q ^ N) ^ 2 := by
      rw [← pow_mul, show 2 * N ^ 2 = 4 * N.choose 2 + 2 * N by
            have := two_mul_choose_two_add_self N; omega,
        pow_add, show 4 * N.choose 2 = N.choose 2 * 4 by ring, pow_mul,
        show 2 * N = N * 2 by ring, pow_mul]
    have hQNch : (q ^ 2) ^ (N.choose 2) = (q ^ (N.choose 2)) ^ 2 := by
      rw [← pow_mul, mul_comm 2, pow_mul]
    have hQNch_neg : (q ^ 2) ^ (-(N.choose 2 : ℤ)) = ((q ^ (N.choose 2)) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, hQNch]
    have hbm1 : (q⁻¹) ^ (N - 1) = q / q ^ N := by
      rw [inv_pow, eq_div_iff (pow_ne_zero N hq0),
        show q ^ N = q ^ (N - 1) * q by rw [← pow_succ, show N - 1 + 1 = N by omega],
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]
    have hdiv1 : 1 - (q ^ N) ^ 2 / q = (q - (q ^ N) ^ 2) / q := by field_simp [hq0]
    have hne1 : qPochhammer (q ^ 2) (q ^ 2) (N - 1) ≠ 0 := qPochhammer_self_ne_zero hQ1 _
    have hne2 : qPochhammer q (q ^ 2) (N - 1) ≠ 0 := hq_odd_ne _
    have hne3 : 1 - (q ^ N) ^ 2 ≠ 0 := by
      rw [← pow_mul]; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : q - (q ^ N) ^ 2 ≠ 0 := hq_sub_ne N hN1
    have hne5 : q ^ (N.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne6 : q ^ N ≠ 0 := pow_ne_zero _ hq0
    have hA'_val : andrewsA'Aux 1 q⁻¹ (q ^ 2) N =
        (-1 : ℂ) ^ N * (q ^ (N.choose 2)) ^ 2 *
          (((q ^ N) ^ 4 - 1) * ePoly q N + 1 + (q ^ N) ^ 2) / (q ^ N) ^ 2 := by
      simp only [andrewsA'Aux, one_pow, one_mul]
      rw [h3, hS_eq]
      rw [one_mul, one_mul, one_zpow,
        show q⁻¹ * q ^ 2 = q by field_simp [hq0],
        show q ^ 2 / q⁻¹ = q * q ^ 2 by rw [div_inv_eq_mul]; ring,
        h1, h2, h3', hrel, hdiv1, hQ4, hQN2, hQNch, hQNch_neg, hbm1]
      set X : ℂ := q ^ N
      set Y : ℂ := q ^ (N.choose 2)
      set P1 : ℂ := qPochhammer (q ^ 2) (q ^ 2) (N - 1)
      set P2 : ℂ := qPochhammer q (q ^ 2) (N - 1)
      field_simp [hq0, h1q, hne1, hne2, hne3, hne4, hne5, hne6]
      ring
    -- Match `alpha_F0 q (m + 1)` with `hA'_val`
    rw [hA'_val]
    simp only [alpha_F0]
    have hpow1 : q ^ (N ^ 2 + N) = (q ^ (N.choose 2)) ^ 2 * (q ^ N) ^ 2 := by
      rw [pow_add, ← two_mul_choose_two_add_self N, pow_add,
        show 2 * N.choose 2 = N.choose 2 * 2 by ring, pow_mul]; ring
    have hpow2 : q ^ (N ^ 2 + m) * q = (q ^ (N.choose 2)) ^ 2 * (q ^ N) ^ 2 := by
      rw [← pow_succ, show N ^ 2 + m + 1 = N ^ 2 + N by dsimp only [N]; omega, hpow1]
    have herec : (q ^ N) ^ 4 * ePoly q m = q * (ePoly q N - 1 - (q ^ N) ^ 2) := by
      have he := ePoly_succ q m
      have hq4m : q ^ (4 * m + 3) * q = (q ^ N) ^ 4 := by
        rw [← pow_succ, ← pow_mul]; congr 1; dsimp only [N]; omega
      have hq2m : q ^ (2 * m + 2) = (q ^ N) ^ 2 := by
        rw [← pow_mul]; congr 1; dsimp only [N]; omega
      calc
        (q ^ N) ^ 4 * ePoly q m = q ^ (4 * m + 3) * q * ePoly q m := by rw [hq4m]
        _ = q * (q ^ (4 * m + 3) * ePoly q m) := by ring
        _ = q * (ePoly q N - 1 - (q ^ N) ^ 2) := by rw [he, hq2m]; ring
    apply mul_right_cancel₀ (mul_ne_zero hq0 (pow_ne_zero 2 hne6))
    calc
      ((-1 : ℂ) ^ N * (q ^ (N ^ 2 + N) * ePoly q N - q ^ (N ^ 2 + m) * ePoly q m)) *
          (q * (q ^ N) ^ 2)
        = (-1 : ℂ) ^ N *
            (q ^ (N ^ 2 + N) * (q ^ N) ^ 2 * ePoly q N * q -
              (q ^ (N ^ 2 + m) * q) * (q ^ N) ^ 2 * ePoly q m) := by ring
      _ = (-1 : ℂ) ^ N *
            ((q ^ (N.choose 2)) ^ 2 * (q ^ N) ^ 4 * ePoly q N * q -
              (q ^ (N.choose 2)) ^ 2 * ((q ^ N) ^ 4 * ePoly q m)) := by
          rw [hpow1, hpow2]; ring
      _ = (-1 : ℂ) ^ N *
            ((q ^ (N.choose 2)) ^ 2 * (q ^ N) ^ 4 * ePoly q N * q -
              (q ^ (N.choose 2)) ^ 2 * (q * (ePoly q N - 1 - (q ^ N) ^ 2))) := by rw [herec]
      _ = ((-1 : ℂ) ^ N * (q ^ (N.choose 2)) ^ 2 *
            (((q ^ N) ^ 4 - 1) * ePoly q N + 1 + (q ^ N) ^ 2) / (q ^ N) ^ 2) *
          (q * (q ^ N) ^ 2) := by
          field_simp [hne6]; ring

private theorem alpha_F1_S_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {N : ℕ} (hN1 : 1 ≤ N) :
    1 + ∑ j ∈ Finset.Icc 1 (N - 1),
      (qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (j - 1) * (1 - q ^ 2 * (q ^ 2) ^ (2 * j)) *
        qPochhammer q (q ^ 2) j * (q ^ 2) ^ (-(j : ℤ)) *
        (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) * q ^ (-(j : ℤ))) /
        (qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2 * q ^ 2 / q) (q ^ 2) j) =
    q * (ePoly q N - 1) / ((1 + q) * (q ^ (N.choose 2)) ^ 4 * (q ^ N) ^ 3) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
  have h1pq : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq1 one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
  have hb : ∀ k : ℕ, q * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h; rw [← pow_mul, ← pow_succ'] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hτ_eq : ∀ j ∈ Finset.Icc 1 (N - 1),
      (qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (j - 1) * (1 - q ^ 2 * (q ^ 2) ^ (2 * j)) *
        qPochhammer q (q ^ 2) j * (q ^ 2) ^ (-(j : ℤ)) *
        (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) * q ^ (-(j : ℤ))) /
        (qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2 * q ^ 2 / q) (q ^ 2) j) =
      (1 + q * (q ^ j) ^ 2) / ((1 + q) * (q ^ (j.choose 2)) ^ 4 * (q ^ j) ^ 5) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 : qPochhammer (q ^ 2) (q ^ 2) j =
        (1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      exact qPochhammer_succ_left (q ^ 2) (q ^ 2) (j - 1)
    have h2 : qPochhammer q (q ^ 2) j = (1 - q) * qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      exact qPochhammer_succ_left q (q ^ 2) (j - 1)
    have h3' : qPochhammer (q * q ^ 2) (q ^ 2) j =
        qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) * (1 - q * (q ^ j) ^ 2) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      congr 2
      rw [mul_assoc, ← pow_succ', show j - 1 + 1 = j by omega,
        ← pow_mul, mul_comm 2 j, pow_mul]
    have hQ4 : (q ^ 2) ^ (2 * j) = ((q ^ j) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hqinv1 : (q ^ 2) ^ (-(j : ℤ)) = ((q ^ j) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm 2 j, pow_mul]
    have hqinv2 : (q ^ 2) ^ (-((j ^ 2 : ℕ) : ℤ)) =
        ((q ^ (j.choose 2)) ^ 4 * (q ^ j) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul,
        show 2 * j ^ 2 = 4 * j.choose 2 + 2 * j by
          have := two_mul_choose_two_add_self j; omega,
        pow_add, show 4 * j.choose 2 = j.choose 2 * 4 by ring, pow_mul,
        show 2 * j = j * 2 by ring, pow_mul]
    have hqinv3 : q ^ (-(j : ℤ)) = (q ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hne1 : qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (j - 1) ≠ 0 := by
      intro h0; apply qPochhammer_self_ne_zero hQ1 j; rw [h1, h0, mul_zero]
    have hne2 : qPochhammer (q * q ^ 2) (q ^ 2) (j - 1) ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _; rw [mul_assoc, ← pow_succ']; exact hb k
    have hne3 : 1 - q * (q ^ j) ^ 2 ≠ 0 := by
      rw [← pow_mul, ← pow_succ']; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : q ^ (j.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne5 : q ^ j ≠ 0 := pow_ne_zero _ hq0
    rw [show q ^ 2 * q ^ 2 / q = q * q ^ 2 by field_simp [hq0],
      h1, h2, h3', hQ4, hqinv1, hqinv2, hqinv3]
    set P1 : ℂ := qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (j - 1)
    set P2 : ℂ := qPochhammer (q * q ^ 2) (q ^ 2) (j - 1)
    field_simp [h1q, h1pq, h1q2, hne1, hne2, hne3, hne4, hne5]
    ring
  let St : ℕ → ℂ := fun k ↦
    q * (ePoly q k - 1) / ((1 + q) * (q ^ (k.choose 2)) ^ 4 * (q ^ k) ^ 3)
  have hS1 : St 1 = 1 := by
    dsimp only [St]
    rw [ePoly_one, show (1 : ℕ).choose 2 = 0 by rfl, pow_zero, one_pow, mul_one, pow_one]
    field_simp [hq0, h1pq]; ring
  have hSstep : ∀ k ≥ 1, St (k + 1) - St k =
      (1 + q * (q ^ k) ^ 2) / ((1 + q) * (q ^ (k.choose 2)) ^ 4 * (q ^ k) ^ 5) := by
    intro k _
    dsimp only [St]
    rw [ePoly_succ,
      show q ^ (4 * k + 3) = q ^ 3 * (q ^ k) ^ 4 by
        rw [pow_add, ← pow_mul, mul_comm k 4]; ring,
      show q ^ (2 * k + 2) = q ^ 2 * (q ^ k) ^ 2 by
        rw [pow_add, ← pow_mul, mul_comm k 2]; ring]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring
    rw [hch, pow_add q (k.choose 2) k, pow_succ' q k]
    have hne3 : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne4 : q ^ k ≠ 0 := pow_ne_zero _ hq0
    field_simp [hq0, h1pq, hne3, hne4]
    ring
  rw [Finset.sum_congr rfl hτ_eq]
  exact sum_Icc_eq_of_rec hS1 hSstep N hN1

private theorem alpha_F1_eq_andrewsA' {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_F1 q n = andrewsA'Aux (q ^ 2) q (q ^ 2) n := by
  cases n with
  | zero =>
    have h1pq : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq1 one_pos
    simp [alpha_F1, ePoly_zero, andrewsA'Aux, andrewsAAux, div_self h1pq]
  | succ m =>
    set N : ℕ := m + 1
    have hN1 : 1 ≤ N := Nat.succ_pos m
    have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
    have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq1 one_pos
    have h1pq : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq1 one_pos
    have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq1 (by omega)
    have ha : ∀ k : ℕ, q ^ 2 * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h; rw [← pow_mul, ← pow_add] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hb : ∀ k : ℕ, q * (q ^ 2) ^ (k + 1) ≠ 1 := by
      intro k h; rw [← pow_mul, ← pow_succ'] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have hab : ∀ k : ℕ, (q ^ 2 * q ^ 2 / q) * (q ^ 2) ^ k ≠ 1 := by
      intro k h
      have hp : (q ^ 2 * q ^ 2 / q) * (q ^ 2) ^ k = q ^ (2 * k + 3) := by
        rw [show q ^ 2 * q ^ 2 / q = q ^ 3 by field_simp [hq0], ← pow_mul, ← pow_add]
        congr 1; omega
      rw [hp] at h
      exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
    have h3 := (thm_three_aux hQ0 hQ1 hQ0 ha hq0 hb hab).2 N hN1
    have hS_eq := alpha_F1_S_eq hq0 hq1 hN1
    have h1 : qPochhammer (q ^ 2) (q ^ 2) N =
        (1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      exact qPochhammer_succ_left (q ^ 2) (q ^ 2) (N - 1)
    have h2 : qPochhammer q (q ^ 2) N = (1 - q) * qPochhammer (q * q ^ 2) (q ^ 2) (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      exact qPochhammer_succ_left q (q ^ 2) (N - 1)
    have h3' : qPochhammer (q * q ^ 2) (q ^ 2) N =
        qPochhammer (q * q ^ 2) (q ^ 2) (N - 1) * (1 - q * (q ^ N) ^ 2) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qPochhammer_succ_right]
      congr 2
      rw [mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega,
        ← pow_mul, mul_comm 2 N, pow_mul]
    have hQ4 : (q ^ 2) ^ (2 * N) = ((q ^ N) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQN2 : (q ^ 2) ^ (N ^ 2) = (q ^ (N.choose 2)) ^ 4 * (q ^ N) ^ 2 := by
      rw [← pow_mul, show 2 * N ^ 2 = 4 * N.choose 2 + 2 * N by
            have := two_mul_choose_two_add_self N; omega,
        pow_add, show 4 * N.choose 2 = N.choose 2 * 4 by ring, pow_mul,
        show 2 * N = N * 2 by ring, pow_mul]
    have hQ2N : (q ^ 2) ^ N = (q ^ N) ^ 2 := by rw [← pow_mul, mul_comm 2 N, pow_mul]
    have hQNch : (q ^ 2) ^ (N.choose 2) = (q ^ (N.choose 2)) ^ 2 := by
      rw [← pow_mul, mul_comm 2, pow_mul]
    have hQNch_neg : (q ^ 2) ^ (-(N.choose 2 : ℤ)) = ((q ^ (N.choose 2)) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, hQNch]
    have hqinv1 : (q ^ 2) ^ (-(N : ℤ)) = ((q ^ N) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast, hQ2N]
    have hbm1 : q ^ (N - 1) = q ^ N / q := by
      rw [eq_div_iff hq0]
      conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    have hpow_lhs : q ^ (N ^ 2 + N) = (q ^ (N.choose 2)) ^ 2 * (q ^ N) ^ 2 := by
      rw [pow_add, ← two_mul_choose_two_add_self N, pow_add,
        show 2 * N.choose 2 = N.choose 2 * 2 by ring, pow_mul]; ring
    have hq2N1 : q ^ (2 * N + 1) = q * (q ^ N) ^ 2 := by
      rw [pow_succ, ← pow_mul, mul_comm N 2]; ring
    have hne1 : qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N - 1) ≠ 0 := by
      intro h0; apply qPochhammer_self_ne_zero hQ1 N; rw [h1, h0, mul_zero]
    have hne2 : qPochhammer (q * q ^ 2) (q ^ 2) (N - 1) ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _; rw [mul_assoc, ← pow_succ']; exact hb k
    have hne3 : 1 - q * (q ^ N) ^ 2 ≠ 0 := by
      rw [← pow_mul, ← pow_succ']; exact one_sub_pow_ne_zero hq1 (by omega)
    have hne4 : q ^ (N.choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hne5 : q ^ N ≠ 0 := pow_ne_zero _ hq0
    simp only [alpha_F1, andrewsA'Aux]
    rw [h3, hS_eq]
    rw [show q ^ 2 * q ^ 2 / q = q * q ^ 2 by field_simp [hq0],
      h1, h2, h3', hQ4, hQN2, hQ2N, hQNch, hQNch_neg, hqinv1, hbm1, hpow_lhs, hq2N1]
    set X : ℂ := q ^ N
    set Y : ℂ := q ^ (N.choose 2)
    set P1 : ℂ := qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N - 1)
    set P2 : ℂ := qPochhammer (q * q ^ 2) (q ^ 2) (N - 1)
    have hne3' : 1 - X ^ 2 * q ≠ 0 := by rwa [mul_comm]
    field_simp [hq0, h1q, h1pq, h1q2, hne1, hne2, hne3, hne3', hne4, hne5]
    ring

private theorem four_pairs_of_Andrews_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_f0 q n = andrewsA'Aux 1 (-1) q n ∧
    alpha_f1 q n = andrewsA'Aux q (-1) q n ∧
    alpha_F0 q n = andrewsA'Aux 1 q⁻¹ (q ^ 2) n ∧
    alpha_F1 q n = andrewsA'Aux (q ^ 2) q (q ^ 2) n :=
  ⟨alpha_f0_eq_andrewsA' hq0 hq1 n, alpha_f1_eq_andrewsA' hq0 hq1 n,
    alpha_F0_eq_andrewsA' hq0 hq1 n, alpha_F1_eq_andrewsA' hq0 hq1 n⟩

/-! ### Row 8.10.2: `FifthOrder`'s four fifth-order Bailey pairs (`p7:prop:bp5`) -/

/-- **Proposition 8.10.2** (`p7:prop:bp5`). The four finite Gaussian-binomial identities
`(BPf_0)`, `(BPf_1)`, `(BPF_0)`, `(BPF_1)` and their equivalent Bailey-pair forms. -/
theorem four_pairs {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_f0 q r * gaussBinom (2 * n) (n - r) q =
        qPochhammer q q (2 * n) / qPochhammer (-q) q n) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_f1 q r * gaussBinom (2 * n + 1) (n - r) q =
        qPochhammer q q (2 * n + 1) / ((1 - q) * qPochhammer (-q) q n)) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_F0 q r * gaussBinom (2 * n) (n - r) (q ^ 2) =
        qPochhammer (q ^ 2) (q ^ 2) (2 * n) / qPochhammer q (q ^ 2) n) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_F1 q r * gaussBinom (2 * n + 1) (n - r) (q ^ 2) =
        qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) /
          ((1 - q ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n)) ∧
    BaileyPairBase 1 q (alpha_f0 q) (fun n ↦ 1 / qPochhammer (-q) q n) ∧
    BaileyPairBase q q (alpha_f1 q) (fun n ↦ 1 / qPochhammer (-q) q n) ∧
    BaileyPairBase 1 (q ^ 2) (alpha_F0 q) (fun n ↦ 1 / qPochhammer q (q ^ 2) n) ∧
    BaileyPairBase (q ^ 2) (q ^ 2) (alpha_F1 q) (fun n ↦ 1 / qPochhammer (q ^ 3) (q ^ 2) n) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ1 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have ha1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h; rw [one_mul] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have haq : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
    intro k h; rw [← pow_succ'] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hbm1 : ∀ k : ℕ, (-1 : ℂ) * q ^ (k + 1) ≠ 1 := by
    intro k h
    exact one_add_pow_ne_zero hq1 (by omega : 0 < k + 1) (by linear_combination -h)
  have ha1Q : ∀ k : ℕ, (1 : ℂ) * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h; rw [one_mul, ← pow_mul] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have haQQ : ∀ k : ℕ, q ^ 2 * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h; rw [← pow_mul, ← pow_add] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hbqinv : ∀ k : ℕ, q⁻¹ * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h
    have hp : q⁻¹ * (q ^ 2) ^ (k + 1) = q ^ (2 * k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ hq0, one_mul]
    rw [hp] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hbqQ : ∀ k : ℕ, q * (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h; rw [← pow_mul, ← pow_succ'] at h
    exact one_sub_pow_ne_zero hq1 (by omega) (sub_eq_zero.mpr h.symm)
  have hbp_f0 : BaileyPairBase 1 q (alpha_f0 q) (fun n ↦ 1 / qPochhammer (-q) q n) := by
    have h := thm_four_aux hq0 hq1 one_ne_zero ha1 hbm1
    have hA : alpha_f0 q = andrewsA'Aux 1 (-1) q := funext fun n ↦ alpha_f0_eq_andrewsA' hq0 hq1 n
    have hB : (fun n ↦ 1 / qPochhammer (-q) q n) = andrewsB'Aux (-1) q := funext fun n ↦ by
      simp [andrewsB'Aux]
    rwa [hA, hB]
  have hbp_f1 : BaileyPairBase q q (alpha_f1 q) (fun n ↦ 1 / qPochhammer (-q) q n) := by
    have h := thm_four_aux hq0 hq1 hq0 haq hbm1
    have hA : alpha_f1 q = andrewsA'Aux q (-1) q := funext fun n ↦ alpha_f1_eq_andrewsA' hq0 hq1 n
    have hB : (fun n ↦ 1 / qPochhammer (-q) q n) = andrewsB'Aux (-1) q := funext fun n ↦ by
      simp [andrewsB'Aux]
    rwa [hA, hB]
  have hbp_F0 : BaileyPairBase 1 (q ^ 2) (alpha_F0 q) (fun n ↦ 1 / qPochhammer q (q ^ 2) n) := by
    have h := thm_four_aux hQ0 hQ1 one_ne_zero ha1Q hbqinv
    have hA : alpha_F0 q = andrewsA'Aux 1 q⁻¹ (q ^ 2) :=
      funext fun n ↦ alpha_F0_eq_andrewsA' hq0 hq1 n
    have hB : (fun n ↦ 1 / qPochhammer q (q ^ 2) n) = andrewsB'Aux q⁻¹ (q ^ 2) := funext fun n ↦ by
      simp only [andrewsB'Aux, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
    rwa [hA, hB]
  have hbp_F1 :
      BaileyPairBase (q ^ 2) (q ^ 2) (alpha_F1 q) (fun n ↦ 1 / qPochhammer (q ^ 3) (q ^ 2) n) := by
    have h := thm_four_aux hQ0 hQ1 hQ0 haQQ hbqQ
    have hA : alpha_F1 q = andrewsA'Aux (q ^ 2) q (q ^ 2) :=
      funext fun n ↦ alpha_F1_eq_andrewsA' hq0 hq1 n
    have hB : (fun n ↦ 1 / qPochhammer (q ^ 3) (q ^ 2) n) = andrewsB'Aux q (q ^ 2) :=
      funext fun n ↦ by simp only [andrewsB'Aux, show q * q ^ 2 = q ^ 3 by ring]
    rwa [hA, hB]
  refine ⟨?_, ?_, ?_, ?_, hbp_f0, hbp_f1, hbp_F0, hbp_F1⟩
  · intro n
    have h := (BaileyPair_finite hq1 _ _).1.mp hbp_f0 n
    rw [h]; ring
  · intro n
    have h := (BaileyPair_finite hq1 _ _).2.1.mp hbp_f1 n
    rw [h, div_mul_div_comm, mul_one]
  · intro n
    have h := (BaileyPair_finite hQ1 _ _).1.mp hbp_F0 n
    rw [h]; ring
  · intro n
    have h := (BaileyPair_finite hQ1 _ _).2.1.mp hbp_F1 n
    rw [h, div_mul_div_comm, mul_one]

/-! ### Row 8.10.3: Recurrence reduction, fifth order (`p7:prop:bp5rec`) -/

/-- Left-hand side of `(BPf_0)` at index `n`. -/
noncomputable def Sf0 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha_f0 q r * gaussBinom (2 * n) (n - r) q

/-- Right-hand side of `(BPf_0)` at index `n`. -/
noncomputable def Rf0 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q (2 * n) / qPochhammer (-q) q n

/-- Left-hand side of `(BPf_1)` at index `n`. -/
noncomputable def Sf1 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha_f1 q r * gaussBinom (2 * n + 1) (n - r) q

/-- Right-hand side of `(BPf_1)` at index `n`. -/
noncomputable def Rf1 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q (2 * n + 1) / ((1 - q) * qPochhammer (-q) q n)

/-- Left-hand side of `(BPF_0)` at index `n`. -/
noncomputable def SF0 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha_F0 q r * gaussBinom (2 * n) (n - r) (q ^ 2)

/-- Right-hand side of `(BPF_0)` at index `n`. -/
noncomputable def RF0 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (q ^ 2) (q ^ 2) (2 * n) / qPochhammer q (q ^ 2) n

/-- Left-hand side of `(BPF_1)` at index `n`. -/
noncomputable def SF1 (q : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), alpha_F1 q r * gaussBinom (2 * n + 1) (n - r) (q ^ 2)

/-- Right-hand side of `(BPF_1)` at index `n`. -/
noncomputable def RF1 (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) /
    ((1 - q ^ 2) * qPochhammer (q ^ 3) (q ^ 2) n)

/-- **Proposition 8.10.3** (`p7:prop:bp5rec`). Recurrence reformulation for the four
fifth-order Bailey pair identities, with explicit step ratios for `f₀`, `f₁`, `F₀`, `F₁`. -/
theorem BPf0_iff_recurrence {q : ℂ} (hq : ‖q‖ < 1) :
    ((∀ n, Sf0 q n = Rf0 q n) ↔
      Sf0 q 0 = 1 ∧
        ∀ n, Sf0 q (n + 1) =
          ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) / (1 + q ^ (n + 1))) * Sf0 q n) ∧
    ((∀ n, Sf1 q n = Rf1 q n) ↔
      Sf1 q 0 = 1 ∧
        ∀ n, Sf1 q (n + 1) =
          ((1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 3)) / (1 + q ^ (n + 1))) * Sf1 q n) ∧
    ((∀ n, SF0 q n = RF0 q n) ↔
      SF0 q 0 = 1 ∧
        ∀ n, SF0 q (n + 1) =
          ((1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) / (1 - q ^ (2 * n + 1))) * SF0 q n) ∧
    ((∀ n, SF1 q n = RF1 q n) ↔
      SF1 q 0 = 1 ∧
        ∀ n, SF1 q (n + 1) =
          ((1 - q ^ (4 * n + 4)) * (1 - q ^ (4 * n + 6)) / (1 - q ^ (2 * n + 3))) *
            SF1 q n) := by
  have hiff : ∀ {f g : ℕ → ℂ} {r : ℕ → ℂ},
      g 0 = 1 → (∀ n, g (n + 1) = r n * g n) →
      ((∀ n, f n = g n) ↔ f 0 = 1 ∧ ∀ n, f (n + 1) = r n * f n) := by
    intro f g r hg0 hgr
    constructor
    · intro h
      refine ⟨by rw [h 0, hg0], fun n ↦ by rw [h (n + 1), h n, hgr n]⟩
    · rintro ⟨hf0, hfr⟩ n
      induction n with
      | zero => rw [hf0, hg0]
      | succ n ih => rw [hfr n, hgr n, ih]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_pos
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq (by omega)
  have hmq_ne : ∀ n : ℕ, qPochhammer (-q) q n ≠ 0 := by
    intro n; apply qPochhammer_ne_zero
    intro k _ h
    exact one_add_pow_ne_zero hq (by omega : 0 < k + 1)
      (by rw [pow_succ']; linear_combination -h)
  have hqodd_ne : ∀ n : ℕ, qPochhammer q (q ^ 2) n ≠ 0 := by
    intro n; apply qPochhammer_ne_zero
    intro k _ h; rw [← pow_mul, ← pow_succ'] at h
    exact one_sub_pow_ne_zero hq (by omega) (sub_eq_zero.mpr h.symm)
  have hq3_ne : ∀ n : ℕ, qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 := by
    intro n; apply qPochhammer_ne_zero
    intro k _ h; rw [← pow_mul, ← pow_add] at h
    exact one_sub_pow_ne_zero hq (by omega) (sub_eq_zero.mpr h.symm)
  refine ⟨hiff (by simp [Rf0]) (fun n ↦ ?_), hiff (by simp [Rf1, div_self h1q]) (fun n ↦ ?_),
    hiff (by simp [RF0]) (fun n ↦ ?_), hiff (by simp [RF1, div_self h1q2]) (fun n ↦ ?_)⟩
  · -- Rf0
    simp only [Rf0]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ_right,
      qPochhammer_succ_right, qPochhammer_succ_right]
    rw [show q * q ^ (2 * n) = q ^ (2 * n + 1) from (pow_succ' q (2 * n)).symm,
      show q * q ^ (2 * n + 1) = q ^ (2 * n + 2) from (pow_succ' q (2 * n + 1)).symm,
      show 1 - -q * q ^ n = 1 + q ^ (n + 1) by rw [pow_succ']; ring]
    have hne1 : 1 + q ^ (n + 1) ≠ 0 := one_add_pow_ne_zero hq (by omega)
    field_simp [hmq_ne n, hne1]
  · -- Rf1
    simp only [Rf1]
    have hnum : qPochhammer q q (2 * (n + 1) + 1) =
        qPochhammer q q (2 * n + 1) * (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 3)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, qPochhammer_succ_right,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, qPochhammer_succ_right,
        show q * q ^ (2 * n + 1) = q ^ (2 * n + 2) from (pow_succ' q (2 * n + 1)).symm,
        show q * q ^ (2 * n + 1 + 1) = q ^ (2 * n + 3) by rw [← pow_succ']]
    have hden : qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
      rw [qPochhammer_succ_right, show 1 - -q * q ^ n = 1 + q ^ (n + 1) by rw [pow_succ']; ring]
    rw [hnum, hden]
    have hne1 : 1 + q ^ (n + 1) ≠ 0 := one_add_pow_ne_zero hq (by omega)
    field_simp [h1q, hmq_ne n, hne1]
  · -- RF0
    simp only [RF0]
    have hnum : qPochhammer (q ^ 2) (q ^ 2) (2 * (n + 1)) =
        qPochhammer (q ^ 2) (q ^ 2) (2 * n) * (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ_right,
        qPochhammer_succ_right,
        show q ^ 2 * (q ^ 2) ^ (2 * n) = q ^ (4 * n + 2) by
          rw [← pow_mul, ← pow_add]; congr 1; omega,
        show q ^ 2 * (q ^ 2) ^ (2 * n + 1) = q ^ (4 * n + 4) by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
    have hden : qPochhammer q (q ^ 2) (n + 1) =
        qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
      rw [qPochhammer_succ_right, show q * (q ^ 2) ^ n = q ^ (2 * n + 1) by
        rw [← pow_mul, ← pow_succ']]
    rw [hnum, hden]
    have hne1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    field_simp [hqodd_ne n, hne1]
  · -- RF1
    simp only [RF1]
    have hnum : qPochhammer (q ^ 2) (q ^ 2) (2 * (n + 1) + 1) =
        qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) * (1 - q ^ (4 * n + 4)) *
          (1 - q ^ (4 * n + 6)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, qPochhammer_succ_right,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, qPochhammer_succ_right,
        show q ^ 2 * (q ^ 2) ^ (2 * n + 1) = q ^ (4 * n + 4) by
          rw [← pow_mul, ← pow_add]; congr 1; omega,
        show q ^ 2 * (q ^ 2) ^ (2 * n + 1 + 1) = q ^ (4 * n + 6) by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
    have hden : qPochhammer (q ^ 3) (q ^ 2) (n + 1) =
        qPochhammer (q ^ 3) (q ^ 2) n * (1 - q ^ (2 * n + 3)) := by
      rw [qPochhammer_succ_right, show q ^ 3 * (q ^ 2) ^ n = q ^ (2 * n + 3) by
        rw [← pow_mul, ← pow_add]; congr 1; omega]
    rw [hnum, hden]
    have hne1 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    field_simp [h1q2, hq3_ne n, hne1]

end Fifth

/-! ### Rows 8.10.4–8.10.7: Andrews' two-parameter family (`Andrews86`) -/

namespace Andrews86

/-- Andrews' seed sequence `B_n(a, b, q)` (`p7:eq:a86B`). -/
noncomputable def andrewsB (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * qPochhammer b q n * q ^ (-(n.choose 2 : ℤ)) * a ^ (-(n : ℤ)) /
    (qPochhammer q q n * qPochhammer (b * q) q n)

/-- Andrews' dual sequence `A_n(a, b, q)` (`p7:eq:a86A`, with `A_0 = 1`; regular at `b = 0`). -/
noncomputable def andrewsA (a b q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    ((-1 : ℂ) ^ (n + 1) * qPochhammer (a * q) q n * (1 - a * q ^ (2 * (n + 1))) *
      q ^ ((n + 1).choose 2) / qPochhammer (b * q) q (n + 1)) *
      ∑ j ∈ Finset.range (n + 2),
        qPochhammer b q j * q ^ ((j : ℤ) * (1 - (n + 1 : ℤ))) * a ^ (-(j : ℤ)) /
          qPochhammer q q j

/-- **Lemma 8.10.4** (`p7:lem:a86-1`). Andrews' Lemma 1: `(A_n, B_n)` is a Bailey pair
relative to `a` in base `q`. -/
theorem pair_one {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (andrewsA a b q) (andrewsB a b q) := by
  have hA : andrewsA a b q = Fifth.andrewsAAux a b q := funext fun n ↦ by cases n <;> rfl
  have hB : andrewsB a b q = Fifth.andrewsBAux a b q := rfl
  rw [hA, hB]
  exact Fifth.pair_one_aux hq0 hq1 ha0 ha hb

/-- **Lemma 8.10.5** (`p7:lem:a86-2`). Andrews' Lemma 2 summation identity (`p7:eq:a86sum`). -/
theorem lemma_two {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hb0 : b ≠ 0) (n : ℕ)
    (hden : qPochhammer (a * q / b) q n ≠ 0) :
    1 + ∑ j ∈ Finset.Icc 1 n,
        (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
          a ^ j * q ^ (j ^ 2) * b ^ (-(j : ℤ))) /
          (qPochhammer q q j * qPochhammer (a * q / b) q j) =
      (qPochhammer (a * q) q n / qPochhammer (a * q / b) q n) *
        ∑ j ∈ Finset.range (n + 1),
          (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1) / b) ^ j := by
  have _ := hq0
  exact Fifth.lemma_two_gen hb0 n (fun k _ ↦ qPochhammer_self_ne_zero hq1 k) hden

/-- **Theorem 8.10.6** (`p7:thm:a86-3`). Andrews' Theorem 3: alternate form (`p7:eq:a86A2`)
of `A_n(a, b, q)` for `n ≥ 1`, with `A_0 = 1`. -/
theorem thm_three {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb0 : b ≠ 0) (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1)
    (hab : ∀ k : ℕ, (a * q / b) * q ^ k ≠ 1) :
    andrewsA a b q 0 = 1 ∧
      ∀ n ≥ 1,
        andrewsA a b q n =
          ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer b q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
              (qPochhammer (b * q) q n * qPochhammer q q n) +
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ (n - 1) *
            qPochhammer (a * q / b) q (n - 1) * (1 - a * q ^ (2 * n)) /
              qPochhammer (b * q) q n) *
            (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ (-(j : ℤ))) /
                  (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by
  have hA : andrewsA a b q = Fifth.andrewsAAux a b q := funext fun n ↦ by cases n <;> rfl
  rw [hA]
  exact Fifth.thm_three_aux hq0 hq1 ha0 ha hb0 hb hab

/-- Limiting-Bailey image `A'_n(a, b, q) = a^n q^{n^2} A_n(a, b, q)` (`p7:eq:a86prime`). -/
noncomputable def andrewsA' (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) * andrewsA a b q n

/-- Limiting-Bailey image `B'_n(b, q) = 1 / (bq; q)_n` (`p7:eq:a86prime`). -/
noncomputable def andrewsB' (b q : ℂ) (n : ℕ) : ℂ :=
  1 / qPochhammer (b * q) q n

/-- **Theorem 8.10.7** (`p7:thm:a86-4`). Andrews' Theorem 4 (including `b = 0`):
`(A'_n(a, b, q), 1 / (bq; q)_n)` is a Bailey pair relative to `a` in base `q`. -/
theorem thm_four {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb : ∀ k : ℕ, b * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (andrewsA' a b q) (andrewsB' b q) := by
  have hA : andrewsA' a b q = Fifth.andrewsA'Aux a b q := funext fun n ↦ by
    cases n <;> simp [andrewsA', Fifth.andrewsA'Aux, andrewsA, Fifth.andrewsAAux]
  have hB : andrewsB' b q = Fifth.andrewsB'Aux b q := rfl
  rw [hA, hB]
  exact Fifth.thm_four_aux hq0 hq1 ha0 ha hb

end Andrews86

/-! ### Row 8.10.8: Four fifth-order pairs as specialisations (`p7:prop:a86-id`) -/

namespace Fifth

/-- **Proposition 8.10.8** (`p7:prop:a86-id`). The four fifth-order `α`-sequences are
specialisations of Andrews' `A'_n(a, b; Q)` at `(1, -1; q)`, `(q, -1; q)`,
`(1, q^{-1}; q^2)`, and `(q^2, q; q^2)`. -/
theorem four_pairs_of_Andrews {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    alpha_f0 q n = Andrews86.andrewsA' 1 (-1) q n ∧
    alpha_f1 q n = Andrews86.andrewsA' q (-1) q n ∧
    alpha_F0 q n = Andrews86.andrewsA' 1 q⁻¹ (q ^ 2) n ∧
    alpha_F1 q n = Andrews86.andrewsA' (q ^ 2) q (q ^ 2) n := by
  have hA' : ∀ a b Q k, Andrews86.andrewsA' a b Q k = andrewsA'Aux a b Q k := fun a b Q k ↦ by
    cases k <;> simp [Andrews86.andrewsA', andrewsA'Aux, Andrews86.andrewsA, andrewsAAux]
  simpa only [hA'] using four_pairs_of_Andrews_aux hq0 hq1 n

end Fifth

end MockTheta.BaileyChain
