import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.MockThetaConjectures.Riemann
import MockTheta.BaileyChain.Bailey

/-!
# Ramanujan's `Φ`, `Ψ` and Hickerson's `g`

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.1 Statement of the result (`p9:def:PhiPsi`); §10.4 The function `g(x,q)` and
its Appell–Lerch form (`p9:def:g`, `p9:thm:g-lambert`).

Defines Ramanujan's rank-type functions `Φ` and `Ψ` and Hickerson's function `g(x, q)`, expresses
`Φ` and `Ψ` through `g`, and proves the Appell–Lerch (Lambert series) form of `g`.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.Phi`, `Psi` — Ramanujan's functions (`p9:def:PhiPsi`).
* `MockTheta.MockThetaConjectures.Hickerson.g` — Hickerson's `g` (`p9:def:g`).
* `MockTheta.MockThetaConjectures.Hickerson.Phi_eq_g`, `Psi_eq_g` — `Φ` and `Ψ` through `g` (`p9:eq:PhiPsi-g`).
* `MockTheta.MockThetaConjectures.Hickerson.g_eq_lambert` — the Appell–Lerch form (`p9:thm:g-lambert`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.1.1`, `10.4.1`,
`10.4.2`.
-/

namespace MockTheta.MockThetaConjectures.Hickerson

open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

/-! ### Row 10.1.1: The rank-type functions `Φ`, `Ψ` (`p9:def:PhiPsi`) -/

/-- **Definition 10.1.1 (`Φ`)** (`p9:def:PhiPsi`).
`Φ(q) := -1 + ∑_{n ≥ 0} q^{5 n^2} / ((q; q^5)_{n+1} (q^4; q^5)_n)`. -/
noncomputable def Phi (q : ℂ) : ℂ :=
  -1 + ∑' n : ℕ, q ^ (5 * n ^ 2) / (qPochhammer q (q ^ 5) (n + 1) * qPochhammer (q ^ 4) (q ^ 5) n)

/-- **Definition 10.1.1 (`Ψ`)** (`p9:def:PhiPsi`).
`Ψ(q) := -1 + ∑_{n ≥ 0} q^{5 n^2} / ((q^2; q^5)_{n+1} (q^3; q^5)_n)`. -/
noncomputable def Psi (q : ℂ) : ℂ :=
  -1 + ∑' n : ℕ,
    q ^ (5 * n ^ 2) / (qPochhammer (q ^ 2) (q ^ 5) (n + 1) * qPochhammer (q ^ 3) (q ^ 5) n)

/-! ### Row 10.4.1: Hickerson's function `g` (`p9:def:g`) -/

/-- **Definition 10.4.1 (`g`)** (`p9:def:g`).
For `0 < ‖q‖ < 1`, `x ≠ 0`, `x ∉ q^ℤ`:
`g(x, q) := x⁻¹ * (-1 + ∑_{n ≥ 0} q^{n²} / ((x; q)_{n+1} (q/x; q)_n))`. -/
noncomputable def g (x q : ℂ) : ℂ :=
  x⁻¹ * (-1 + ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer x q (n + 1) * qPochhammer (q / x) q n))

/-- Relation `(p9:eq:PhiPsi-g)` for `Φ`: `Φ(q) = q g(q, q⁵)`. -/
lemma Phi_eq_g {q : ℂ} (hq : q ≠ 0) : Phi q = q * g q (q ^ 5) := by
  have hdiv : q ^ 5 / q = q ^ 4 := by field_simp [hq]
  have hsum : (∑' n : ℕ, q ^ (5 * n ^ 2) /
        (qPochhammer q (q ^ 5) (n + 1) * qPochhammer (q ^ 4) (q ^ 5) n)) =
      ∑' n : ℕ, (q ^ 5) ^ (n ^ 2) /
        (qPochhammer q (q ^ 5) (n + 1) * qPochhammer (q ^ 5 / q) (q ^ 5) n) := by
    refine tsum_congr fun n ↦ ?_
    rw [hdiv, ← pow_mul]
  simp only [Phi, g, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, hsum]

/-- Relation `(p9:eq:PhiPsi-g)` for `Ψ`: `Ψ(q) = q² g(q², q⁵)`. -/
lemma Psi_eq_g {q : ℂ} (hq : q ≠ 0) : Psi q = q ^ 2 * g (q ^ 2) (q ^ 5) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hdiv : q ^ 5 / q ^ 2 = q ^ 3 := by field_simp [hq]
  have hsum : (∑' n : ℕ, q ^ (5 * n ^ 2) /
        (qPochhammer (q ^ 2) (q ^ 5) (n + 1) * qPochhammer (q ^ 3) (q ^ 5) n)) =
      ∑' n : ℕ, (q ^ 5) ^ (n ^ 2) /
        (qPochhammer (q ^ 2) (q ^ 5) (n + 1) * qPochhammer (q ^ 5 / q ^ 2) (q ^ 5) n) := by
    refine tsum_congr fun n ↦ ?_
    rw [hdiv, ← pow_mul]
  simp only [Psi, g, ← mul_assoc, mul_inv_cancel₀ hq2, one_mul, hsum]

/-! ### Row 10.4.2: Appell–Lerch form of `g` (`p9:thm:g-lambert`) -/

private noncomputable def watsonAlpha (x q : ℂ) : ℕ → ℂ
  | 0 => 1
  | r + 1 =>
    (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1).choose 2) * (1 + q ^ (r + 1)) *
      ((1 - x) ^ 2 / ((1 - x * q ^ (r + 1)) * (1 - x * q ^ (-(r + 1 : ℤ)))))

private noncomputable def watsonBeta (x q : ℂ) (n : ℕ) : ℂ :=
  1 / (qPochhammer (x * q) q n * qPochhammer (q / x) q n)

private lemma two_mul_choose_two_add_eq (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    ring_nf at ih ⊢
    omega

private lemma one_sub_pow_ne_zero' {q : ℂ} (hq1 : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    1 - q ^ k ≠ 0 := by
  intro h0
  have h1 : ‖q ^ k‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_pow] at h1
  linarith [pow_lt_one₀ (norm_nonneg q) hq1 hk.ne']

private lemma qPochhammer_q_ne_zero' {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q q n ≠ 0 := by
  rw [qPochhammer]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [← pow_succ']
  exact one_sub_pow_ne_zero' hq1 (Nat.succ_pos k)

private lemma sum_Icc_one_sub (m : ℕ) : ∑ k ∈ Finset.Icc 1 (m - 1), k = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h1] at ih
      rw [h2, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]; ring

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma baileyPair_watson {x q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hxnot : ∀ k : ℤ, x ≠ q ^ k) :
    MockTheta.BaileyChain.BaileyPair 1 q (watsonAlpha x q) (watsonBeta x q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq_poch_ne : ∀ k : ℕ, qPochhammer q q k ≠ 0 := qPochhammer_q_ne_zero' hq1
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [watsonAlpha, watsonBeta]
  let fac : ℕ → Polynomial ℂ := fun k ↦
    (1 - Polynomial.C (q ^ k) * Polynomial.X) * (Polynomial.X - Polynomial.C (q ^ k))
  let P : Polynomial ℂ := ∏ k ∈ Finset.Icc 1 n, fac k
  let Pskip : ℕ → Polynomial ℂ := fun r ↦ ∏ k ∈ (Finset.Icc 1 n).erase r, fac k
  let coeff : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r) * (-q ^ r) /
      (qPochhammer q q (n - r) * qPochhammer q q (n + r))
  let Q : Polynomial ℂ :=
    Polynomial.C (1 / (qPochhammer q q n * qPochhammer q q n)) * P +
      (∑ r ∈ Finset.Icc 1 n, Polynomial.C (coeff r) * ((1 - Polynomial.X) ^ 2 * Pskip r)) -
      Polynomial.X ^ n
  have hfac_deg : ∀ k : ℕ, (fac k).natDegree ≤ 2 := by
    intro k
    have h1 : (1 - Polynomial.C (q ^ k) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    have h2 : (Polynomial.X - Polynomial.C (q ^ k)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hP_deg : P.natDegree ≤ 2 * n := by
    calc P.natDegree ≤ ∑ k ∈ Finset.Icc 1 n, (fac k).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, 2 := Finset.sum_le_sum fun k _ ↦ hfac_deg k
      _ = 2 * n := by simp [Nat.card_Icc]; omega
  have hQ_deg : Q.natDegree ≤ 2 * n := by
    have h1 : (Polynomial.C (1 / (qPochhammer q q n * qPochhammer q q n)) * P).natDegree ≤ 2 * n :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) hP_deg
    have h2 : (∑ r ∈ Finset.Icc 1 n,
        Polynomial.C (coeff r) * ((1 - Polynomial.X) ^ 2 * Pskip r)).natDegree ≤ 2 * n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
      have h1X : ((1 - Polynomial.X : Polynomial ℂ) ^ 2).natDegree ≤ 2 := by
        have hlin : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) Polynomial.natDegree_X_le)
        calc ((1 - Polynomial.X : Polynomial ℂ) ^ 2).natDegree
            ≤ 2 * (1 - Polynomial.X : Polynomial ℂ).natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 := by omega
      have hPs : (Pskip r).natDegree ≤ 2 * (n - 1) := by
        calc (Pskip r).natDegree
            ≤ ∑ k ∈ (Finset.Icc 1 n).erase r, (fac k).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _k ∈ (Finset.Icc 1 n).erase r, 2 := Finset.sum_le_sum fun k _ ↦ hfac_deg k
          _ = 2 * ((Finset.Icc 1 n).erase r).card := by simp [mul_comm]
          _ = 2 * (n - 1) := by
            rw [Finset.card_erase_of_mem hr, Nat.card_Icc]; omega
      calc (Polynomial.C (coeff r) * ((1 - Polynomial.X) ^ 2 * Pskip r)).natDegree
          ≤ ((1 - Polynomial.X : Polynomial ℂ) ^ 2 * Pskip r).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ((1 - Polynomial.X : Polynomial ℂ) ^ 2).natDegree + (Pskip r).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 + 2 * (n - 1) := add_le_add h1X hPs
        _ = 2 * n := by omega
    have h3 : (Polynomial.X ^ n : Polynomial ℂ).natDegree ≤ 2 * n := by
      rw [Polynomial.natDegree_X_pow]; omega
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)) h3)
  have hfac_eval_nat : ∀ (k : ℕ) (z : ℂ), (fac k).eval z = (1 - q ^ k * z) * (z - q ^ k) :=
    fun k z ↦ by simp [fac]
  have hQ_eval_qm : ∀ m ∈ Finset.Icc 1 n, Q.eval (q ^ m) = 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hPm : P.eval (q ^ m) = 0 := by
      simp only [P, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hm (by simp [hfac_eval_nat])
    have hPskip_zero : ∀ r ∈ Finset.Icc 1 n, r ≠ m → (Pskip r).eval (q ^ m) = 0 := by
      intro r _ hrm
      simp only [Pskip, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrm.symm, hm⟩) (by simp [hfac_eval_nat])
    have hsum_single : (∑ r ∈ Finset.Icc 1 n,
          (Polynomial.C (coeff r) * ((1 - Polynomial.X) ^ 2 * Pskip r)).eval (q ^ m)) =
        coeff m * ((1 - q ^ m) ^ 2 * (Pskip m).eval (q ^ m)) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro r hr hrm
        simp [hPskip_zero r hr hrm]
      · intro hnot; exact absurd hm hnot
    -- Evaluate `(Pskip m).eval (q ^ m)`
    have hPskip_split : (Pskip m).eval (q ^ m) =
        (∏ k ∈ (Finset.Icc 1 n).erase m, (1 - q ^ (k + m))) *
          (∏ k ∈ (Finset.Icc 1 n).erase m, (q ^ m - q ^ k)) := by
      simp only [Pskip, Polynomial.eval_prod, hfac_eval_nat, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← pow_add]
    have hprod1 : qPochhammer q q m * (1 - q ^ (2 * m)) *
        (∏ k ∈ (Finset.Icc 1 n).erase m, (1 - q ^ (k + m))) = qPochhammer q q (n + m) := by
      have hmul_m : (1 - q ^ (2 * m)) * (∏ k ∈ (Finset.Icc 1 n).erase m, (1 - q ^ (k + m))) =
          ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (k + m)) := by
        rw [show 2 * m = m + m by omega]
        exact Finset.mul_prod_erase (Finset.Icc 1 n) (fun k ↦ 1 - q ^ (k + m)) hm
      have hIcc_eq : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ (k + m)) =
          qPochhammer (q * q ^ m) q n := by
        rw [qPochhammer]
        refine Finset.prod_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          congr 1
          rw [mul_assoc, ← pow_add, ← pow_succ']
          congr 1; omega
      rw [mul_assoc, hmul_m, hIcc_eq, ← MockTheta.BaileyChain.qPochhammer_add, add_comm]
    have hprod2 : ∏ k ∈ (Finset.Icc 1 n).erase m, (q ^ m - q ^ k) =
        (-1 : ℂ) ^ (m - 1) * q ^ (m.choose 2 + m * (n - m)) *
          qPochhammer q q (m - 1) * qPochhammer q q (n - m) := by
      have hunion : (Finset.Icc 1 n).erase m = Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) n := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (m + 1) n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2; omega
      rw [hunion, Finset.prod_union hdisj]
      have hleft : ∏ k ∈ Finset.Icc 1 (m - 1), (q ^ m - q ^ k) =
          (-1 : ℂ) ^ (m - 1) * q ^ (m.choose 2) * qPochhammer q q (m - 1) := by
        have hrew : ∀ k ∈ Finset.Icc 1 (m - 1),
            q ^ m - q ^ k = (-1 : ℂ) * q ^ k * (1 - q ^ (m - k)) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hpow : q ^ k * q ^ (m - k) = q ^ m := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          linear_combination -hpow
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega,
          Finset.prod_pow_eq_pow_sum, sum_Icc_one_sub]
        congr 1
        rw [qPochhammer]
        refine Finset.prod_bij (fun k _ ↦ m - k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          congr 1; rw [← pow_succ']; congr 1; omega
      have hright : ∏ k ∈ Finset.Icc (m + 1) n, (q ^ m - q ^ k) =
          q ^ (m * (n - m)) * qPochhammer q q (n - m) := by
        have hrew : ∀ k ∈ Finset.Icc (m + 1) n,
            q ^ m - q ^ k = q ^ m * (1 - q ^ (k - m)) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hpow : q ^ m * q ^ (k - m) = q ^ k := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          linear_combination hpow
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show n + 1 - (m + 1) = n - m by omega, ← pow_mul]
        congr 1
        rw [qPochhammer]
        refine Finset.prod_bij (fun k _ ↦ k - m - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          congr 1; rw [← pow_succ']; congr 1; omega
      rw [hleft, hright, pow_add]; ring
    have h1q2m : 1 - q ^ (2 * m) ≠ 0 := one_sub_pow_ne_zero' hq1 (by omega)
    have hP1_val : ∏ k ∈ (Finset.Icc 1 n).erase m, (1 - q ^ (k + m)) =
        qPochhammer q q (n + m) / (qPochhammer q q m * (1 - q ^ (2 * m))) :=
      eq_div_of_mul_eq (mul_ne_zero (hq_poch_ne m) h1q2m) (by rw [mul_comm]; exact hprod1)
    have hpoch_m : qPochhammer q q m = qPochhammer q q (m - 1) * (1 - q ^ m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, MockTheta.BaileyChain.qPochhammer_succ_right]
      congr 1; rw [← pow_succ', ← hm_eq]
    have hsign_m : (-1 : ℂ) ^ m * (-1 : ℂ) * (-1 : ℂ) ^ (m - 1) = 1 := by
      have : (-1 : ℂ) ^ m * (-1 : ℂ) * (-1 : ℂ) ^ (m - 1) = (-1 : ℂ) ^ (2 * m) := by
        rw [show (-1 : ℂ) ^ m * (-1 : ℂ) * (-1 : ℂ) ^ (m - 1) =
            (-1 : ℂ) ^ m * ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ (m - 1)) by ring,
          ← pow_add, ← pow_add]
        congr 1; omega
      rw [this, pow_mul]; norm_num
    have hqpow_m : q ^ (m.choose 2) * q ^ m * q ^ (m.choose 2 + m * (n - m)) = (q ^ m) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      congr 1
      have hch := two_mul_choose_two_add_eq m
      have hmul_sub : m * (n - m) + m ^ 2 = m * n := by
        rw [sq, ← mul_add, Nat.sub_add_cancel hmn]
      omega
    have hterm_eq : coeff m * ((1 - q ^ m) ^ 2 * (Pskip m).eval (q ^ m)) = (q ^ m) ^ n := by
      rw [hPskip_split, hP1_val, hprod2]
      dsimp only [coeff]
      have h1m2 : (1 + q ^ m) * (1 - q ^ m) = 1 - q ^ (2 * m) := by
        rw [show 2 * m = m + m by omega, pow_add]; ring
      have hpoch_nm := hq_poch_ne (n - m)
      have hpoch_naddm := hq_poch_ne (n + m)
      have hpoch_m_ne := hq_poch_ne m
      have hsub1 : (-1 : ℂ) ^ m * q ^ (m.choose 2) * (1 + q ^ m) * (-q ^ m) /
            (qPochhammer q q (n - m) * qPochhammer q q (n + m)) *
          ((1 - q ^ m) ^ 2 *
            (qPochhammer q q (n + m) / (qPochhammer q q m * (1 - q ^ (2 * m))) *
              ((-1 : ℂ) ^ (m - 1) * q ^ (m.choose 2 + m * (n - m)) *
                qPochhammer q q (m - 1) * qPochhammer q q (n - m)))) =
          ((-1 : ℂ) ^ m * (-1 : ℂ) * (-1 : ℂ) ^ (m - 1)) *
            (q ^ (m.choose 2) * q ^ m * q ^ (m.choose 2 + m * (n - m))) *
            (((1 + q ^ m) * (1 - q ^ m)) * (qPochhammer q q (m - 1) * (1 - q ^ m)) /
              (qPochhammer q q m * (1 - q ^ (2 * m)))) := by
        field_simp [hpoch_nm, hpoch_naddm, hpoch_m_ne, h1q2m]
      rw [hsub1, hsign_m, hqpow_m, h1m2, ← hpoch_m, mul_comm (1 - q ^ (2 * m)) (qPochhammer q q m),
        div_self (mul_ne_zero hpoch_m_ne h1q2m), one_mul, mul_one]
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hPm, mul_zero, zero_add, eval_finset_sum, hsum_single, hterm_eq, Polynomial.eval_pow,
      Polynomial.eval_X, sub_self]
  -- Inversion symmetry `Q.eval z⁻¹ = (z⁻¹) ^ (2 * n) * Q.eval z`
  have hQ_inv : ∀ z : ℂ, z ≠ 0 → Q.eval z⁻¹ = (z⁻¹) ^ (2 * n) * Q.eval z := by
    intro z hz
    have hfac_inv : ∀ k : ℕ, (fac k).eval z⁻¹ = (z⁻¹) ^ 2 * (fac k).eval z := fun k ↦ by
      rw [hfac_eval_nat, hfac_eval_nat]; field_simp [hz]
    have hP_inv : P.eval z⁻¹ = (z⁻¹) ^ (2 * n) * P.eval z := by
      simp only [P, Polynomial.eval_prod, hfac_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, show n + 1 - 1 = n by omega, ← pow_mul]
    have hPskip_inv : ∀ r ∈ Finset.Icc 1 n,
        (1 - z⁻¹) ^ 2 * (Pskip r).eval z⁻¹ = (z⁻¹) ^ (2 * n) * ((1 - z) ^ 2 * (Pskip r).eval z) := by
      intro r hr
      have hps : (Pskip r).eval z⁻¹ = (z⁻¹) ^ (2 * (n - 1)) * (Pskip r).eval z := by
        simp only [Pskip, Polynomial.eval_prod, hfac_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hr, Nat.card_Icc, show n + 1 - 1 = n by omega, ← pow_mul]
      rw [hps]
      have h1z : (1 - z⁻¹) ^ 2 = (z⁻¹) ^ 2 * (1 - z) ^ 2 := by field_simp [hz]; ring
      rw [h1z]
      have hpow : (z⁻¹) ^ 2 * (z⁻¹) ^ (2 * (n - 1)) = (z⁻¹) ^ (2 * n) := by
        rw [← pow_add]; congr 1; omega
      linear_combination ((1 - z) ^ 2 * (Pskip r).eval z) * hpow
    have hXn_inv : (z⁻¹) ^ n = (z⁻¹) ^ (2 * n) * z ^ n := by
      rw [show 2 * n = n + n by omega, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz,
        one_pow, mul_one]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [hP_inv]
    have hsum_inv : ∑ r ∈ Finset.Icc 1 n, coeff r * ((1 - z⁻¹) ^ 2 * (Pskip r).eval z⁻¹) =
        (z⁻¹) ^ (2 * n) * ∑ r ∈ Finset.Icc 1 n, coeff r * ((1 - z) ^ 2 * (Pskip r).eval z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hPskip_inv r hr]; ring
    rw [hsum_inv, hXn_inv]; ring
  have hQ_eval_qmi : ∀ m ∈ Finset.Icc 1 n, Q.eval ((q ^ m)⁻¹) = 0 := by
    intro m hm
    rw [hQ_inv (q ^ m) (pow_ne_zero m hqne), hQ_eval_qm m hm, mul_zero]
  -- Vanishing at `z = 0` from `BaileyChain.unitBaileyPair`
  have hQ_eval_zero : Q.eval 0 = 0 := by
    have hP0_skip : ∀ r ∈ Finset.Icc 1 n, (-q ^ r) * (Pskip r).eval 0 = P.eval 0 := by
      intro r hr
      simp only [P, Pskip, Polynomial.eval_prod, hfac_eval_nat, mul_zero, sub_zero, zero_sub,
        one_mul]
      exact Finset.mul_prod_erase (Finset.Icc 1 n) (fun k ↦ -q ^ k) hr
    have hunit := MockTheta.BaileyChain.unitBaileyPair hqne hq1 (a := 1) one_ne_zero (fun k ↦ by
      rw [one_mul]; intro h
      exact one_sub_pow_ne_zero' hq1 (Nat.succ_pos k) (sub_eq_zero.mpr h.symm)) n
    have hbeta0 : MockTheta.BaileyChain.unitBeta n = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rfl
    rw [hbeta0, Finset.sum_range_succ'] at hunit
    have hunit_r : ∀ r ∈ Finset.Icc 1 n,
        MockTheta.BaileyChain.unitAlpha 1 q r = (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp only [MockTheta.BaileyChain.unitAlpha, one_mul]
      have hpoch : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
        rw [MockTheta.BaileyChain.qPochhammer_succ_right, ← pow_succ']
      have h1m : 1 - q ^ (m + 1) ≠ 0 := one_sub_pow_ne_zero' hq1 (Nat.succ_pos m)
      have hdiff : 1 - q ^ (2 * (m + 1)) = (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) := by
        rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring
      rw [hpoch, hdiff]
      have hpne := hq_poch_ne m
      field_simp [hpne, h1m]
    have hsum_eq : ∑ r ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r) /
            (qPochhammer q q (n - r) * qPochhammer q q (n + r)) =
        -(1 / (qPochhammer q q n * qPochhammer q q n)) := by
      have hrew : ∑ k ∈ Finset.range n,
            MockTheta.BaileyChain.unitAlpha 1 q (k + 1) /
              (qPochhammer q q (n - (k + 1)) * qPochhammer (1 * q) q (n + (k + 1))) =
          ∑ r ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r) /
              (qPochhammer q q (n - r) * qPochhammer q q (n + r)) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hk' : k + 1 ∈ Finset.Icc 1 n :=
            Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩
          rw [hunit_r (k + 1) hk', one_mul]
      rw [hrew] at hunit
      simp only [MockTheta.BaileyChain.unitAlpha, Nat.sub_zero, add_zero, one_mul] at hunit
      linear_combination -hunit
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_zero, one_pow, one_mul, zero_pow hn.ne']
    have hterm_zero : ∑ r ∈ Finset.Icc 1 n, coeff r * (Pskip r).eval 0 =
        P.eval 0 * ∑ r ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r) /
            (qPochhammer q q (n - r) * qPochhammer q q (n + r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [coeff]
      rw [div_mul_eq_mul_div, mul_assoc, hP0_skip r hr]; ring
    rw [hterm_zero, hsum_eq]; ring
  -- Build `2 * n + 1` distinct roots of `Q`
  let S1 : Finset ℂ := (Finset.Icc 1 n).image (fun m : ℕ ↦ q ^ m)
  let S2 : Finset ℂ := (Finset.Icc 1 n).image (fun m : ℕ ↦ (q ^ m)⁻¹)
  let S : Finset ℂ := insert 0 (S1 ∪ S2)
  have hS1_card : S1.card = n := by
    rw [Finset.card_image_of_injective]
    · simp [Nat.card_Icc]
    · intro a b hab
      have h := zpow_injective_of_norm_lt_one hq0 hq1
        (show q ^ (a : ℤ) = q ^ (b : ℤ) by rw [zpow_natCast, zpow_natCast]; exact hab)
      exact Int.ofNat.inj h
  have hS2_card : S2.card = n := by
    rw [Finset.card_image_of_injective]
    · simp [Nat.card_Icc]
    · intro a b hab
      have h := zpow_injective_of_norm_lt_one hq0 hq1
        (show q ^ (a : ℤ) = q ^ (b : ℤ) by rw [zpow_natCast, zpow_natCast]; exact inv_injective hab)
      exact Int.ofNat.inj h
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz2
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hlt : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hgt : 1 < ‖(q ^ b)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact one_lt_inv_iff₀.mpr ⟨pow_pos hq0 b, pow_lt_one₀ (norm_nonneg q) hq1 (by omega)⟩
    rw [hab] at hgt; linarith
  have h0not : (0 : ℂ) ∉ S1 ∪ S2 := by
    intro h0
    rcases Finset.mem_union.mp h0 with h1 | h2
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
      exact pow_ne_zero a hqne ha
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
      exact inv_ne_zero (pow_ne_zero b hqne) hb
  have hS_card : S.card = 2 * n + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj12,
      hS1_card, hS2_card]
    omega
  have hQ_zero : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S (fun z hz ↦ ?_)
      (by omega : Q.natDegree < S.card)
    rcases Finset.mem_insert.mp hz with rfl | hz12
    · exact hQ_eval_zero
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz1
        exact hQ_eval_qm m hm
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz2
        exact hQ_eval_qmi m hm
  -- Evaluate `Q = 0` at `x` and divide by `P.eval x ≠ 0`
  have hQx : Q.eval x = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  have hPx_ne : P.eval x ≠ 0 := by
    simp only [P, Polynomial.eval_prod, hfac_eval_nat]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero ?_ ?_
    · intro h0
      have : x = q ^ (-(k : ℤ)) := by
        have h1 : q ^ k * x = 1 := (sub_eq_zero.mp h0).symm
        rw [zpow_neg, zpow_natCast]
        exact eq_inv_of_mul_eq_one_right h1
      exact hxnot (-(k : ℤ)) this
    · intro h0
      exact hxnot (k : ℤ) (by rw [zpow_natCast]; exact sub_eq_zero.mp h0)
  have hP_poch : qPochhammer (x * q) q n * qPochhammer (q / x) q n = P.eval x / x ^ n := by
    simp only [P, Polynomial.eval_prod, hfac_eval_nat, qPochhammer, ← Finset.prod_mul_distrib]
    have hbij : ∏ j ∈ Finset.range n, (1 - x * q * q ^ j) * (1 - q / x * q ^ j) =
        ∏ k ∈ Finset.Icc 1 n, ((1 - q ^ k * x) * (x - q ^ k) / x) := by
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [pow_succ']
        field_simp [hx0]
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega]
  have hterm_x : ∀ r ∈ Finset.Icc 1 n,
      coeff r * ((1 - x) ^ 2 * (Pskip r).eval x) =
        P.eval x * (watsonAlpha x q r / (qPochhammer q q (n - r) * qPochhammer q q (n + r))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hPsplit : P.eval x = (1 - q ^ (m + 1) * x) * (x - q ^ (m + 1)) * (Pskip (m + 1)).eval x := by
      simp only [P, Pskip, Polynomial.eval_prod, hfac_eval_nat]
      exact (Finset.mul_prod_erase (Finset.Icc 1 n) (fun k ↦ (1 - q ^ k * x) * (x - q ^ k)) hr).symm
    have hden1 : 1 - x * q ^ (m + 1) ≠ 0 := fun h0 ↦
      hxnot (-(m + 1 : ℤ)) (by
        rw [zpow_neg, show ((m + 1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
        exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm)
    have hden2 : 1 - x * q ^ (-(m + 1 : ℤ)) ≠ 0 := fun h0 ↦
      hxnot ((m + 1 : ℕ) : ℤ) (by
        have h1 : x * (q ^ (m + 1))⁻¹ = 1 := by
          have := (sub_eq_zero.mp h0).symm
          rwa [zpow_neg, show ((m + 1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast] at this
        rw [zpow_natCast]
        exact eq_of_mul_inv_eq_one h1)
    have hfac_eq : (1 - x * q ^ (m + 1)) * (1 - x * q ^ (-(m + 1 : ℤ))) =
        -(q ^ (m + 1))⁻¹ * ((1 - q ^ (m + 1) * x) * (x - q ^ (m + 1))) := by
      rw [zpow_neg, show ((m + 1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have hqm := pow_ne_zero (m + 1) hqne
      field_simp [hqm]; ring
    rw [hPsplit]
    dsimp only [coeff, watsonAlpha]
    rw [hfac_eq]
    have hqm := pow_ne_zero (m + 1) hqne
    have h1 : 1 - q ^ (m + 1) * x ≠ 0 := by rwa [mul_comm] at hden1
    have h2 : x - q ^ (m + 1) ≠ 0 := fun h0 ↦
      hxnot ((m + 1 : ℕ) : ℤ) (by rw [zpow_natCast]; exact sub_eq_zero.mp h0)
    have hp1 := hq_poch_ne (n - (m + 1))
    have hp2 := hq_poch_ne (n + (m + 1))
    field_simp [hqm, h1, h2, hp1, hp2]
  have hsum_all : (∑ r ∈ Finset.range (n + 1),
        watsonAlpha x q r / (qPochhammer q q (n - r) * qPochhammer (1 * q) q (n + r))) =
      1 / (qPochhammer q q n * qPochhammer q q n) +
        ∑ r ∈ Finset.Icc 1 n,
          watsonAlpha x q r / (qPochhammer q q (n - r) * qPochhammer q q (n + r)) := by
    rw [Finset.sum_range_succ']
    simp only [watsonAlpha, Nat.sub_zero, add_zero, one_mul]
    rw [add_comm]
    refine congrArg (1 / (qPochhammer q q n * qPochhammer q q n) + ·) ?_
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hQx
  rw [Finset.sum_congr rfl hterm_x, ← Finset.mul_sum] at hQx
  have hfactor : P.eval x * (1 / (qPochhammer q q n * qPochhammer q q n) +
      ∑ r ∈ Finset.Icc 1 n,
        watsonAlpha x q r / (qPochhammer q q (n - r) * qPochhammer q q (n + r)) -
      watsonBeta x q n) = 0 := by
    have hbeta_mul : P.eval x * watsonBeta x q n = x ^ n := by
      dsimp only [watsonBeta]
      rw [hP_poch]
      have hxn := pow_ne_zero n hx0
      field_simp [hPx_ne, hxn]
    rw [mul_sub, mul_add, hbeta_mul]
    rw [mul_comm (P.eval x) (1 / (qPochhammer q q n * qPochhammer q q n))]
    exact hQx
  rw [hsum_all]
  have hsub0 := (mul_eq_zero.mp hfactor).resolve_left hPx_ne
  exact (sub_eq_zero.mp hsub0).symm

private lemma norm_qPochhammer_pos_lower_bound {a q : ℂ} (hq1 : ‖q‖ < 1)
    (hinf : qPochhammerInf a q ≠ 0) (hfin : ∀ n : ℕ, qPochhammer a q n ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖qPochhammer a q n‖ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖qPochhammer a q n‖) Filter.atTop
      (nhds ‖qPochhammerInf a q‖) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hq1).norm
  have hL : 0 < ‖qPochhammerInf a q‖ := norm_pos_iff.mpr hinf
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖qPochhammerInf a q‖ / 2 < ‖qPochhammer a q n‖ :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hL))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℝ := insert (‖qPochhammerInf a q‖ / 2)
    ((Finset.range N).image (fun n ↦ ‖qPochhammer a q n‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, fun n ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · positivity
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy'
      exact norm_pos_iff.mpr (hfin k)
  · by_cases hn : N ≤ n
    · exact le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) (hN n hn).le
    · push Not at hn
      exact Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))

private lemma norm_one_sub_mul_zpow_lower_bound {x q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hxnot : ∀ k : ℤ, x ≠ q ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ ‖1 - x * q ^ n‖ := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hne : ∀ n : ℤ, 1 - x * q ^ n ≠ 0 := by
    intro n h0
    have h1 : x * q ^ n = 1 := (sub_eq_zero.mp h0).symm
    have h2 : x = q ^ (-n) := by
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left h1
    exact hxnot (-n) h2
  have hlim_pos : Filter.Tendsto (fun n : ℕ ↦ ‖x‖ * ‖q‖ ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul ‖x‖
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hlim_pos.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlim_neg : Filter.Tendsto (fun n : ℕ ↦ ‖q‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hpos_eps : 0 < ‖x‖ / 2 := div_pos (norm_pos_iff.mpr hx0) two_pos
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hlim_neg.eventually (Iio_mem_nhds hpos_eps))
  let N : ℕ := max N1 N2
  let S : Finset ℝ := insert (1 / 2 : ℝ)
    ((Finset.Icc (-(N : ℤ)) N).image (fun n : ℤ ↦ ‖1 - x * q ^ n‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, fun n ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy'
      exact norm_pos_iff.mpr (hne k)
  · by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) N
    · exact Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, hmem, rfl⟩))
    · refine le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) ?_
      rw [Finset.mem_Icc] at hmem
      by_cases hgt : (N : ℤ) < n
      · have hn_nn : 0 ≤ n := by omega
        have hn_ge : N1 ≤ n.toNat := by omega
        have hlt : ‖x * q ^ n‖ < 1 / 2 := by
          rw [norm_mul, norm_zpow, ← Int.toNat_of_nonneg hn_nn, zpow_natCast]
          exact hN1 n.toNat hn_ge
        have htri := norm_sub_norm_le (1 : ℂ) (x * q ^ n)
        rw [norm_one] at htri
        linarith
      · have hlt : n < -(N : ℤ) := by omega
        have hm_nn : 0 ≤ -n := by omega
        have hm_ge : N2 ≤ (-n).toNat := by omega
        have hqn : ‖q‖ ^ (-n).toNat < ‖x‖ / 2 := hN2 (-n).toNat hm_ge
        have hbig : 2 < ‖x * q ^ n‖ := by
          rw [norm_mul, norm_zpow, show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
            ← div_eq_mul_inv]
          have hqp : 0 < ‖q‖ ^ (-n).toNat := pow_pos hq0 _
          rw [lt_div_iff₀ hqp]
          linarith
        have htri := norm_sub_norm_le (x * q ^ n) (1 : ℂ)
        rw [norm_sub_rev, norm_one] at htri
        linarith

/-- **Theorem 10.4.2** (`p9:thm:g-lambert`, Hickerson Thm. 2.0).
For `0 < ‖q‖ < 1`, `x ≠ 0`, `x ∉ q^ℤ`:
`J₁(q) * g(x, q) = ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2} / (1 - x q^n)`. -/
theorem g_eq_lambert {x q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hxnot : ∀ k : ℤ, x ≠ q ^ k) :
    Jprod 1 q * g x q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have h1x_ne : 1 - x ≠ 0 := fun h0 ↦ hxnot 0 (by rw [zpow_zero]; exact (sub_eq_zero.mp h0).symm)
  -- Nonvanishing of `(q; q)_n`, `(x q; q)_n`, `(q/x; q)_n` and their infinite limits
  have hq_poch_ne : ∀ n : ℕ, qPochhammer q q n ≠ 0 := qPochhammer_q_ne_zero' hq1
  have hxq_ne : ∀ n : ℕ, qPochhammer (x * q) q n ≠ 0 := by
    intro n
    rw [qPochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ ?_
    have h1 : x * q ^ (k + 1) = 1 := by
      have := (sub_eq_zero.mp h0).symm
      rwa [mul_assoc, ← pow_succ'] at this
    exact hxnot (-(k + 1 : ℤ)) (by
      rw [zpow_neg, show ((k + 1 : ℤ)) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left h1)
  have hqx_ne : ∀ n : ℕ, qPochhammer (q / x) q n ≠ 0 := by
    intro n
    rw [qPochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ ?_
    have h1 : q ^ (k + 1) / x = 1 := by
      have := (sub_eq_zero.mp h0).symm
      rwa [div_mul_eq_mul_div, ← pow_succ'] at this
    exact hxnot ((k + 1 : ℕ) : ℤ) (by
      rw [zpow_natCast]; exact ((div_eq_one_iff_eq hx0).mp h1).symm)
  have hjx_ne : j x q ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hx0).mp h0
    exact hxnot k hk
  have hxq_inf_ne : qPochhammerInf (x * q) q ≠ 0 := by
    intro h0
    have h1 : qPochhammerInf x q = 0 := by
      rw [MockTheta.BaileyChain.qPochhammerInf_shift x hq1, h0, mul_zero]
    exact hjx_ne (by simp [j, h1])
  have hqx_inf_ne : qPochhammerInf (q / x) q ≠ 0 := by
    intro h0; exact hjx_ne (by simp [j, h0])
  -- Positive lower bounds on denominators
  obtain ⟨cq, hcq0, hcq⟩ := norm_qPochhammer_pos_lower_bound hq1
    (by simpa [Jprod] using hJ1_ne) hq_poch_ne
  obtain ⟨cxq, hcxq0, hcxq⟩ := norm_qPochhammer_pos_lower_bound hq1 hxq_inf_ne hxq_ne
  obtain ⟨cqx, hcqx0, hcqx⟩ := norm_qPochhammer_pos_lower_bound hq1 hqx_inf_ne hqx_ne
  obtain ⟨cd, hcd0, hcd⟩ := norm_one_sub_mul_zpow_lower_bound hq0 hq1 hx0 hxnot
  -- Apply limiting Bailey lemma (`a = 1`) to `baileyPair_watson`
  have hbp := MockTheta.BaileyChain.baileyLemma_limit hqne hq1 (a := 1) one_ne_zero (fun k ↦ by
    rw [one_mul]; intro h
    exact one_sub_pow_ne_zero' hq1 (Nat.succ_pos k) (sub_eq_zero.mpr h.symm))
    (baileyPair_watson hq0 hq1 hx0 hxnot)
  -- Express both sides of `hbp N` as `tsum` over `ℕ` and pass to `N → ∞`
  let L_N : ℕ → ℕ → ℂ := fun N j ↦
    if j ≤ N then (q ^ (j ^ 2) / qPochhammer q q (N - j)) * watsonBeta x q j else 0
  let L_lim : ℕ → ℂ := fun j ↦ (q ^ (j ^ 2) / Jprod 1 q) * watsonBeta x q j
  let R_N : ℕ → ℕ → ℂ := fun N r ↦
    if r ≤ N then (q ^ (r ^ 2) * watsonAlpha x q r) /
      (qPochhammer q q (N - r) * qPochhammer q q (N + r)) else 0
  let R_lim : ℕ → ℂ := fun r ↦ q ^ (r ^ 2) * watsonAlpha x q r / (Jprod 1 q * Jprod 1 q)
  have hLR_eq : ∀ N : ℕ, (∑' j : ℕ, L_N N j) = ∑' r : ℕ, R_N N r := by
    intro N
    have hL : (∑' j : ℕ, L_N N j) =
        ∑ j ∈ Finset.range (N + 1), (q ^ (j ^ 2) / qPochhammer q q (N - j)) * watsonBeta x q j := by
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [L_N, hle, ↓reduceIte]
      · intro j hj
        have hgt : ¬ j ≤ N := by rw [Finset.mem_range] at hj; omega
        simp only [L_N, hgt, ↓reduceIte]
    have hR : (∑' r : ℕ, R_N N r) =
        ∑ r ∈ Finset.range (N + 1),
          (q ^ (r ^ 2) * watsonAlpha x q r) /
            (qPochhammer q q (N - r) * qPochhammer q q (N + r)) := by
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [R_N, hle, ↓reduceIte]
      · intro r hr
        have hgt : ¬ r ≤ N := by rw [Finset.mem_range] at hr; omega
        simp only [R_N, hgt, ↓reduceIte]
    rw [hL, hR]
    simpa only [one_pow, one_mul] using hbp N
  -- Dominated convergence for `L_N`
  have hq_sq_summ : Summable (fun k : ℕ ↦ ‖q‖ ^ (k ^ 2)) := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq1).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun k ↦ ?_)
    exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (Nat.le_self_pow two_ne_zero k)
  have hL_dom : Summable (fun j : ℕ ↦ (1 / (cq * cxq * cqx)) * ‖q‖ ^ (j ^ 2)) :=
    hq_sq_summ.mul_left _
  have hL_tendsto : Filter.Tendsto (fun N : ℕ ↦ ∑' j : ℕ, L_N N j) Filter.atTop
      (nhds (∑' j : ℕ, L_lim j)) := by
    refine tendsto_tsum_of_dominated_convergence hL_dom (fun j ↦ ?_) (Filter.Eventually.of_forall fun N j ↦ ?_)
    · have hsub : Filter.Tendsto (fun N : ℕ ↦ qPochhammer q q (N - j)) Filter.atTop
          (nhds (Jprod 1 q)) := by
        simpa only [Jprod, pow_one, Function.comp_def] using
          (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq1).comp
            (Filter.tendsto_sub_atTop_nat j)
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (q ^ (j ^ 2) / qPochhammer q q (N - j)) * watsonBeta x q j)
          Filter.atTop (nhds (L_lim j)) :=
        ((tendsto_const_nhds (x := q ^ (j ^ 2))).div hsub hJ1_ne).mul_const _
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop j] with N hNj
      simp only [L_N, hNj, ↓reduceIte]
    · dsimp only [L_N]
      split_ifs with hjN
      · dsimp only [watsonBeta]
        rw [norm_mul, norm_div, norm_div, norm_pow, norm_one, norm_mul]
        have h1 : ‖q‖ ^ (j ^ 2) / ‖qPochhammer q q (N - j)‖ ≤ ‖q‖ ^ (j ^ 2) / cq :=
          div_le_div_of_nonneg_left (by positivity) hcq0 (hcq (N - j))
        have h2 : 1 / (‖qPochhammer (x * q) q j‖ * ‖qPochhammer (q / x) q j‖) ≤ 1 / (cxq * cqx) :=
          one_div_le_one_div_of_le (mul_pos hcxq0 hcqx0)
            (mul_le_mul (hcxq j) (hcqx j) hcqx0.le (by positivity))
        calc ‖q‖ ^ (j ^ 2) / ‖qPochhammer q q (N - j)‖ *
              (1 / (‖qPochhammer (x * q) q j‖ * ‖qPochhammer (q / x) q j‖))
            ≤ (‖q‖ ^ (j ^ 2) / cq) * (1 / (cxq * cqx)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 1 / (cq * cxq * cqx) * ‖q‖ ^ (j ^ 2) := by ring
      · rw [norm_zero]; positivity
  -- Dominated convergence for `R_N`
  have halpha_bound : ∀ r : ℕ, ‖watsonAlpha x q r‖ ≤ max 1 (2 * ‖1 - x‖ ^ 2 / cd ^ 2) := by
    intro r
    cases r with
    | zero => simp [watsonAlpha]
    | succ m =>
      refine le_trans ?_ (le_max_right 1 _)
      simp only [watsonAlpha, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hqch : ‖q‖ ^ ((m + 1).choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      have h1q : ‖(1 : ℂ) + q ^ (m + 1)‖ ≤ 2 := by
        calc ‖(1 : ℂ) + q ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (m + 1)‖ := norm_add_le _ _
          _ = 1 + ‖q‖ ^ (m + 1) := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg q) hq1.le (n := m + 1)]
          _ = 2 := by norm_num
      have hd1 : cd ≤ ‖1 - x * q ^ (m + 1)‖ := by
        simpa only [zpow_natCast] using hcd ((m + 1 : ℕ) : ℤ)
      have hd2 : cd ≤ ‖1 - x * q ^ (-(m + 1 : ℤ))‖ := hcd (-(m + 1 : ℤ))
      have hdiv : ‖1 - x‖ ^ 2 / (‖1 - x * q ^ (m + 1)‖ * ‖1 - x * q ^ (-(m + 1 : ℤ))‖) ≤
          ‖1 - x‖ ^ 2 / cd ^ 2 := by
        rw [show cd ^ 2 = cd * cd by ring]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hcd0 hcd0)
          (mul_le_mul hd1 hd2 hcd0.le (by positivity))
      calc ‖q‖ ^ ((m + 1).choose 2) * ‖1 + q ^ (m + 1)‖ *
            (‖1 - x‖ ^ 2 / (‖1 - x * q ^ (m + 1)‖ * ‖1 - x * q ^ (-(m + 1 : ℤ))‖))
          ≤ 1 * 2 * (‖1 - x‖ ^ 2 / cd ^ 2) := by
            refine mul_le_mul (mul_le_mul hqch h1q (norm_nonneg _) zero_le_one) hdiv
              (by positivity) (by positivity)
        _ = 2 * ‖1 - x‖ ^ 2 / cd ^ 2 := by ring
  let C_α : ℝ := max 1 (2 * ‖1 - x‖ ^ 2 / cd ^ 2)
  have hC_α0 : 0 ≤ C_α := le_trans zero_le_one (le_max_left _ _)
  have hR_dom : Summable (fun r : ℕ ↦ (C_α / (cq * cq)) * ‖q‖ ^ (r ^ 2)) :=
    hq_sq_summ.mul_left _
  have hR_tendsto : Filter.Tendsto (fun N : ℕ ↦ ∑' r : ℕ, R_N N r) Filter.atTop
      (nhds (∑' r : ℕ, R_lim r)) := by
    refine tendsto_tsum_of_dominated_convergence hR_dom (fun r ↦ ?_) (Filter.Eventually.of_forall fun N r ↦ ?_)
    · have hsub : Filter.Tendsto (fun N : ℕ ↦ qPochhammer q q (N - r)) Filter.atTop
          (nhds (Jprod 1 q)) := by
        simpa only [Jprod, pow_one, Function.comp_def] using
          (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq1).comp
            (Filter.tendsto_sub_atTop_nat r)
      have hadd : Filter.Tendsto (fun N : ℕ ↦ qPochhammer q q (N + r)) Filter.atTop
          (nhds (Jprod 1 q)) := by
        simpa only [Jprod, pow_one, Function.comp_def] using
          (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq1).comp
            (Filter.tendsto_add_atTop_nat r)
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (q ^ (r ^ 2) * watsonAlpha x q r) /
          (qPochhammer q q (N - r) * qPochhammer q q (N + r))) Filter.atTop (nhds (R_lim r)) :=
        (tendsto_const_nhds (x := q ^ (r ^ 2) * watsonAlpha x q r)).div
          (hsub.mul hadd) (mul_ne_zero hJ1_ne hJ1_ne)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop r] with N hrN
      simp only [R_N, hrN, ↓reduceIte]
    · dsimp only [R_N]
      split_ifs with hrN
      · rw [norm_div, norm_mul, norm_mul, norm_pow]
        have hnum : ‖q‖ ^ (r ^ 2) * ‖watsonAlpha x q r‖ ≤ ‖q‖ ^ (r ^ 2) * C_α :=
          mul_le_mul_of_nonneg_left (halpha_bound r) (by positivity)
        have hden : cq * cq ≤ ‖qPochhammer q q (N - r)‖ * ‖qPochhammer q q (N + r)‖ :=
          mul_le_mul (hcq (N - r)) (hcq (N + r)) hcq0.le (by positivity)
        calc ‖q‖ ^ (r ^ 2) * ‖watsonAlpha x q r‖ /
              (‖qPochhammer q q (N - r)‖ * ‖qPochhammer q q (N + r)‖)
            ≤ (‖q‖ ^ (r ^ 2) * C_α) / (cq * cq) :=
              div_le_div₀ (by positivity) hnum (mul_pos hcq0 hcq0) hden
          _ = C_α / (cq * cq) * ‖q‖ ^ (r ^ 2) := by ring
      · rw [norm_zero]; positivity
  -- Equate limits -> Watson's master identity
  have hmaster : Jprod 1 q * (∑' j : ℕ, q ^ (j ^ 2) * watsonBeta x q j) =
      ∑' r : ℕ, q ^ (r ^ 2) * watsonAlpha x q r := by
    have heq_lim : (∑' j : ℕ, L_lim j) = ∑' r : ℕ, R_lim r := by
      have hL' : Filter.Tendsto (fun N : ℕ ↦ ∑' r : ℕ, R_N N r) Filter.atTop
          (nhds (∑' j : ℕ, L_lim j)) := by
        simpa only [hLR_eq] using hL_tendsto
      exact tendsto_nhds_unique hL' hR_tendsto
    have hL_pull : (∑' j : ℕ, L_lim j) =
        (Jprod 1 q)⁻¹ * ∑' j : ℕ, q ^ (j ^ 2) * watsonBeta x q j := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_; dsimp only [L_lim]; ring
    have hR_pull : (∑' r : ℕ, R_lim r) =
        (Jprod 1 q * Jprod 1 q)⁻¹ * ∑' r : ℕ, q ^ (r ^ 2) * watsonAlpha x q r := by
      rw [← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_; dsimp only [R_lim]; ring
    rw [hL_pull, hR_pull] at heq_lim
    have halg : ∀ (A B J : ℂ), J ≠ 0 → J⁻¹ * A = (J * J)⁻¹ * B → J * A = B := by
      intro A B J hJ h
      have h1 := congrArg (fun t ↦ (J * J) * t) h
      field_simp [hJ] at h1 ⊢
      linear_combination h1
    exact halg _ _ _ hJ1_ne heq_lim
  -- Relate LHS to `J_1 * (1 + x * g x q)`
  have hLHS : Jprod 1 q * (1 + x * g x q) =
      (1 / (1 - x)) * (∑' r : ℕ, q ^ (r ^ 2) * watsonAlpha x q r) := by
    rw [← hmaster]
    have h1 : 1 + x * g x q =
        ∑' j : ℕ, q ^ (j ^ 2) / (qPochhammer x q (j + 1) * qPochhammer (q / x) q j) := by
      simp only [g, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]; ring
    have h2 : (∑' j : ℕ, q ^ (j ^ 2) / (qPochhammer x q (j + 1) * qPochhammer (q / x) q j)) =
        (1 / (1 - x)) * ∑' j : ℕ, q ^ (j ^ 2) * watsonBeta x q j := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [MockTheta.BaileyChain.qPochhammer_succ_left]
      dsimp only [watsonBeta]
      rw [mul_assoc, one_div, one_div, div_eq_mul_inv, mul_inv]; ring
    rw [h1, h2]; ring
  -- Step 3: Split RHS via partial fractions + `pentagonal_j`
  have h2dvd_penta : ∀ r : ℕ, 2 ∣ (r + 1) * (3 * (r + 1) - 1) := by
    intro r
    rcases Nat.even_or_odd (r + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (3 * (r + 1) - 1), by rw [hm]; ring⟩
    · exact ⟨(r + 1) * (3 * m + 1), by
        rw [show 3 * (r + 1) - 1 = 2 * (3 * m + 1) by omega]; ring⟩
  have hpenta_nat_int : ∀ r : ℕ,
      (((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1)) / 2 =
        (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) := by
    intro r
    have h1 : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * (r + 1) - 1) :=
      Nat.mul_div_cancel' (h2dvd_penta r)
    have h2 : (((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1)) =
        2 * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) := by
      have hcast : (3 * (r + 1) - 1 : ℕ) = (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * (r + 1))]; push_cast; ring
      have h1z : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
          (((r + 1) * (3 * (r + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast h1
      rw [h1z, Nat.cast_mul, hcast]
    rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hpenta_neg_int : ∀ r : ℕ,
      (-((r + 1 : ℕ) : ℤ)) * (3 * (-((r + 1 : ℕ) : ℤ)) - 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1) : ℕ) : ℤ) := by
    intro r
    have h1 : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
        ((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
      have := hpenta_nat_int r
      have h2 : (2 : ℤ) ∣ (((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1)) := by
        have hcast : (3 * (r + 1) - 1 : ℕ) = (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 3 * (r + 1))]; push_cast; ring
        rw [← hcast, ← Nat.cast_mul]
        exact_mod_cast h2dvd_penta r
      rw [← this]; exact Int.mul_ediv_cancel' h2
    have h3 : (-((r + 1 : ℕ) : ℤ)) * (3 * (-((r + 1 : ℕ) : ℤ)) - 1) =
        2 * (((r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1) : ℕ) : ℤ) := by
      push_cast at h1 ⊢; linarith
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hlam_pos_int : ∀ r : ℕ,
      3 * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 1) / 2 + 2 * (r + 1) : ℕ) : ℤ) := by
    intro r
    have h1 : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
        ((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
      have hcast : (3 * (r + 1) - 1 : ℕ) = (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * (r + 1))]; push_cast; ring
      have h2 : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * (r + 1) - 1) :=
        Nat.mul_div_cancel' (h2dvd_penta r)
      have h2z : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
          (((r + 1) * (3 * (r + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      rw [h2z, Nat.cast_mul, hcast]
    have h3 : 3 * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) =
        2 * (((r + 1) * (3 * (r + 1) - 1) / 2 + 2 * (r + 1) : ℕ) : ℤ) := by
      push_cast at h1 ⊢; linarith
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hlam_neg_int : ∀ r : ℕ,
      3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) + -(r + 1 : ℤ) := by
    intro r
    have h1 : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
        ((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
      have hcast : (3 * (r + 1) - 1 : ℕ) = (3 * ((r + 1 : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * (r + 1))]; push_cast; ring
      have h2 : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * (r + 1) - 1) :=
        Nat.mul_div_cancel' (h2dvd_penta r)
      have h2z : (2 : ℤ) * (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) =
          (((r + 1) * (3 * (r + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      rw [h2z, Nat.cast_mul, hcast]
    have h3 : 3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) =
        2 * ((((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) + -(r + 1 : ℤ)) := by
      push_cast at h1 ⊢; linarith
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hneg1_zpow : ∀ r : ℕ, (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (r + 1) := by
    intro r
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  -- First prove summability of the pentagonal series and the Lambert series
  have hpenta_summ : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)) := by
    have hmaj : Summable (fun n : ℤ ↦ ‖q‖ ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hg := summable_geometric_of_lt_one (norm_nonneg q) hq1
      exact ⟨by simpa using hg, by simpa using hg⟩
    refine Summable.of_norm (hmaj.of_nonneg_of_le
      (fun n ↦ norm_nonneg ((-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2))) fun n ↦ ?_)
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
    have hge : (n.natAbs : ℤ) ≤ n * (3 * n - 1) / 2 := by
      rcases le_or_gt n 0 with hn | hn
      · have h1 : (n.natAbs : ℤ) = -n := by omega
        rw [h1]
        have : 2 * (-n) ≤ n * (3 * n - 1) := by
          rcases eq_or_lt_of_le hn with rfl | hn'
          · norm_num
          · nlinarith
        omega
      · have h1 : (n.natAbs : ℤ) = n := by omega
        rw [h1]
        have : 2 * n ≤ n * (3 * n - 1) := by nlinarith
        omega
    simpa only [zpow_natCast] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hge
  have hlam_summ : Summable (fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n)) := by
    have hmaj : Summable (fun n : ℤ ↦ (1 / (cd * ‖q‖)) * ‖q‖ ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left (1 / (cd * ‖q‖))
      exact ⟨by simpa using hg, by simpa using hg⟩
    refine Summable.of_norm (hmaj.of_nonneg_of_le
      (fun n ↦ norm_nonneg ((-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n))) fun n ↦ ?_)
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
    have hge : (n.natAbs : ℤ) - 1 ≤ 3 * n * (n + 1) / 2 := by
      rcases le_or_gt n 0 with hn | hn
      · have h1 : (n.natAbs : ℤ) = -n := by omega
        rw [h1]
        have : 2 * (-n - 1) ≤ 3 * n * (n + 1) := by
          by_cases h0 : n = 0
          · subst h0; norm_num
          · by_cases hm1 : n = -1
            · subst hm1; norm_num
            · have : n ≤ -2 := by omega
              nlinarith
        omega
      · have h1 : (n.natAbs : ℤ) = n := by omega
        rw [h1]
        have : 2 * (n - 1) ≤ 3 * n * (n + 1) := by nlinarith
        omega
    have hqle : ‖q‖ ^ (3 * n * (n + 1) / 2) ≤ ‖q‖ ^ ((n.natAbs : ℤ) - 1) :=
      (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hge
    have hqeq : ‖q‖ ^ ((n.natAbs : ℤ) - 1) = ‖q‖⁻¹ * ‖q‖ ^ n.natAbs := by
      rw [zpow_sub₀ hq0.ne', zpow_natCast, zpow_one, div_eq_inv_mul]
    calc ‖q‖ ^ (3 * n * (n + 1) / 2) / ‖1 - x * q ^ n‖
        ≤ ‖q‖ ^ ((n.natAbs : ℤ) - 1) / cd :=
          div_le_div₀ (by positivity) hqle hcd0 (hcd n)
      _ = (1 / (cd * ‖q‖)) * ‖q‖ ^ n.natAbs := by
          rw [hqeq]; field_simp [hcd0.ne', hq0.ne']
  have hR_summ : Summable (fun r : ℕ ↦ q ^ (r ^ 2) * watsonAlpha x q r) := by
    refine Summable.of_norm ((hq_sq_summ.mul_left C_α).of_nonneg_of_le
      (fun r ↦ norm_nonneg (q ^ (r ^ 2) * watsonAlpha x q r)) fun r ↦ ?_)
    rw [norm_mul, norm_pow, mul_comm C_α]
    exact mul_le_mul_of_nonneg_left (halpha_bound r) (by positivity)
  -- Helper summability of the 4 half-series
  have hsP1 : Summable (fun r : ℕ ↦ (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2)) := by
    have := (hpenta_summ.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
    refine this.congr fun r ↦ ?_
    simp only [Function.comp_def, Int.ofNat_eq_natCast, zpow_natCast, hpenta_nat_int]
  have hsP2 : Summable (fun r : ℕ ↦
      (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * q ^ (r + 1)) := by
    have := hpenta_summ.comp_injective
      (fun a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega)
    refine this.congr fun r ↦ ?_
    simp only [Function.comp_def, hneg1_zpow, hpenta_neg_int, zpow_natCast, pow_add]; ring
  have hsL1 : Summable (fun r : ℕ ↦ (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
      (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)))) := by
    have := (hlam_summ.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
    refine this.congr fun r ↦ ?_
    simp only [Function.comp_def, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]
    rw [zpow_natCast, hlam_pos_int, zpow_natCast, zpow_natCast, pow_add]; ring
  have hsL2 : Summable (fun r : ℕ ↦ (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
      (q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ))))) := by
    have := hlam_summ.comp_injective
      (fun a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega)
    refine this.congr fun r ↦ ?_
    have hm : -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) := by push_cast; ring
    simp only [Function.comp_def]
    rw [hneg1_zpow, hlam_neg_int, zpow_add₀ hqne, zpow_natCast, hm]; ring
  -- Combine `pentagonal_j` and the Lambert sum
  have hpenta_split : Jprod 1 q =
      1 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
        (1 + q ^ (r + 1)) := by
    rw [← (pentagonal_j hq0 hq1).1, tsum_int_split_nat_neg hpenta_summ]
    have hpos : (∑' n : ℕ, (-1 : ℂ) ^ (n : ℤ) * q ^ ((n : ℤ) * (3 * (n : ℤ) - 1) / 2)) =
        1 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) := by
      have hs : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ (n : ℤ) * q ^ ((n : ℤ) * (3 * (n : ℤ) - 1) / 2)) :=
        hpenta_summ.comp_injective Int.ofNat_injective
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zpow_zero, zero_mul, Int.zero_ediv, mul_one]
      congr 1
      refine tsum_congr fun r ↦ ?_
      rw [zpow_natCast, hpenta_nat_int, zpow_natCast]
    have hneg : (∑' r : ℕ, (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) *
          q ^ ((-((r + 1 : ℕ) : ℤ)) * (3 * (-((r + 1 : ℕ) : ℤ)) - 1) / 2)) =
        ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * q ^ (r + 1) := by
      refine tsum_congr fun r ↦ ?_
      rw [hneg1_zpow, hpenta_neg_int, zpow_natCast, pow_add]; ring
    rw [hpos, hneg, add_assoc]
    congr 1
    rw [← hsP1.tsum_add hsP2]
    refine tsum_congr fun r ↦ by ring
  have hlam_split : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n)) =
      1 / (1 - x) + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
        (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)) +
          q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ)))) := by
    rw [tsum_int_split_nat_neg hlam_summ]
    have hpos : (∑' n : ℕ, (-1 : ℂ) ^ (n : ℤ) * q ^ (3 * (n : ℤ) * ((n : ℤ) + 1) / 2) /
          (1 - x * q ^ (n : ℤ))) =
        1 / (1 - x) + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
          (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1))) := by
      have hs : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ (n : ℤ) *
          q ^ (3 * (n : ℤ) * ((n : ℤ) + 1) / 2) / (1 - x * q ^ (n : ℤ))) :=
        hlam_summ.comp_injective Int.ofNat_injective
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zpow_zero, mul_zero, zero_mul, Int.zero_ediv, mul_one]
      refine congrArg (1 / (1 - x) + ·) ?_
      refine tsum_congr fun r ↦ ?_
      rw [zpow_natCast, hlam_pos_int, zpow_natCast, zpow_natCast, pow_add]; ring
    have hneg : (∑' r : ℕ, (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) *
          q ^ (3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2) /
            (1 - x * q ^ (-((r + 1 : ℕ) : ℤ)))) =
        ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
          (q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ)))) := by
      refine tsum_congr fun r ↦ ?_
      have hm : -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) := by push_cast; ring
      rw [hneg1_zpow, hlam_neg_int, zpow_add₀ hqne, zpow_natCast, hm]; ring
    rw [hpos, hneg, add_assoc]
    congr 1
    rw [← hsL1.tsum_add hsL2]
    refine tsum_congr fun r ↦ by ring
  -- Combine `hLHS`, `hpenta_split`, `hlam_split` using the partial fraction identity
  have hcomb : Jprod 1 q * (1 + x * g x q) =
      Jprod 1 q + x * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n) := by
    rw [hLHS, hR_summ.tsum_eq_zero_add, hpenta_split, hlam_split]
    rw [mul_add (1 / (1 - x)), mul_add x, ← tsum_mul_left, ← tsum_mul_left]
    have h0 : 1 / (1 - x) * (q ^ (0 ^ 2) * watsonAlpha x q 0) = 1 + x * (1 / (1 - x)) := by
      simp only [watsonAlpha, zero_pow two_ne_zero, pow_zero, mul_one]
      field_simp [h1x_ne]; ring
    rw [h0]
    have hsP : Summable (fun r : ℕ ↦
        (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * (1 + q ^ (r + 1))) :=
      (hsP1.add hsP2).congr fun r ↦ by ring
    have hsL : Summable (fun r : ℕ ↦ x * ((-1 : ℂ) ^ (r + 1) *
        q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
          (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)) +
            q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ)))))) :=
      ((hsL1.add hsL2).congr fun r ↦ by ring).mul_left x
    have hsum_eq : (∑' r : ℕ, 1 / (1 - x) * (q ^ ((r + 1) ^ 2) * watsonAlpha x q (r + 1))) =
        (∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * (1 + q ^ (r + 1))) +
        (∑' r : ℕ, x * ((-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
          (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)) +
            q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ)))))) := by
      rw [← hsP.tsum_add hsL]
      refine tsum_congr fun r ↦ ?_
      dsimp only [watsonAlpha]
      have hexp : (r + 1) ^ 2 + (r + 1).choose 2 = (r + 1) * (3 * (r + 1) - 1) / 2 := by
        have hch := two_mul_choose_two_add_eq (r + 1)
        have h2 : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * (r + 1) - 1) :=
          Nat.mul_div_cancel' (h2dvd_penta r)
        have h3 : (r + 1) * (3 * (r + 1) - 1) = 3 * (r + 1) ^ 2 - (r + 1) := by
          have : 1 ≤ 3 * (r + 1) := by omega
          zify [this, show r + 1 ≤ 3 * (r + 1) ^ 2 by nlinarith]
          ring
        omega
      have hden1 : 1 - x * q ^ (r + 1) ≠ 0 := by
        intro h0
        have := hcd ((r + 1 : ℕ) : ℤ)
        rw [zpow_natCast, h0, norm_zero] at this; linarith
      have hden2 : 1 - x * q ^ (-(r + 1 : ℤ)) ≠ 0 := by
        intro h0
        have := hcd (-(r + 1 : ℤ))
        rw [h0, norm_zero] at this; linarith
      have hqm := pow_ne_zero (r + 1) hqne
      have hinv_q : q ^ (-(r + 1 : ℤ)) = (q ^ (r + 1))⁻¹ := by
        rw [zpow_neg, show ((r + 1 : ℤ)) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have hq2r : q ^ (2 * (r + 1)) = (q ^ (r + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      have hpf : (1 + q ^ (r + 1)) * (1 - x) /
            ((1 - x * q ^ (r + 1)) * (1 - x * q ^ (-(r + 1 : ℤ)))) =
          (1 + q ^ (r + 1)) + x * (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)) +
            q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ)))) := by
        rw [hinv_q] at hden2 ⊢
        rw [hq2r]
        have halg : ∀ (a b : ℂ), a ≠ 0 → 1 - b * a ≠ 0 → 1 - b * a⁻¹ ≠ 0 →
            (1 + a) * (1 - b) / ((1 - b * a) * (1 - b * a⁻¹)) =
              (1 + a) + b * (a ^ 2 / (1 - b * a) + a⁻¹ / (1 - b * a⁻¹)) := by
          intro a b ha h1 h2
          have hab : a - b ≠ 0 := fun h0 ↦ h2 (by rw [← sub_eq_zero.mp h0, mul_inv_cancel₀ ha, sub_self])
          have h1' : 1 - a * b ≠ 0 := by rwa [mul_comm]
          rw [show 1 - b * a⁻¹ = (a - b) / a by field_simp [ha]]
          field_simp [ha, h1, h1', hab]
          ring
        exact halg (q ^ (r + 1)) x hqm hden1 hden2
      have hpow_comb : q ^ ((r + 1) ^ 2) * q ^ ((r + 1).choose 2) =
          q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) := by
        rw [← pow_add, hexp]
      calc 1 / (1 - x) * (q ^ ((r + 1) ^ 2) *
            ((-1 : ℂ) ^ (r + 1) * q ^ ((r + 1).choose 2) * (1 + q ^ (r + 1)) *
              ((1 - x) ^ 2 / ((1 - x * q ^ (r + 1)) * (1 - x * q ^ (-(r + 1 : ℤ)))))))
          = (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) ^ 2) * q ^ ((r + 1).choose 2)) *
              ((1 + q ^ (r + 1)) * (1 - x) /
                ((1 - x * q ^ (r + 1)) * (1 - x * q ^ (-(r + 1 : ℤ))))) := by
            field_simp [h1x_ne, hden1, hden2]
        _ = (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
              ((1 + q ^ (r + 1)) + x * (q ^ (2 * (r + 1)) / (1 - x * q ^ (r + 1)) +
                q ^ (-(r + 1 : ℤ)) / (1 - x * q ^ (-(r + 1 : ℤ))))) := by
            rw [hpow_comb, hpf]
        _ = _ := by ring
    rw [hsum_eq]; ring
  have hcancel : x * (Jprod 1 q * g x q) =
      x * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n) := by
    linear_combination hcomb
  exact mul_left_cancel₀ hx0 hcancel

end MockTheta.MockThetaConjectures.Hickerson
