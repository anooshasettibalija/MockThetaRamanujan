import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.BaileyChain.Hypergeom

/-!
# Bailey pairs, Bailey's lemma and the Bailey chain

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.5 Bailey pairs, Bailey's lemma, and the chain; §8.6 The machine running:
Rogers–Ramanujan; §8.7 Bailey pairs in a base other than `q`.

Defines Bailey pairs in base `q` and in base `Q` (`p7:def:bp`, `p7:def:bpbase`) and proves Bailey
inversion, the finite Gaussian-binomial form, Bailey's lemma (with `a ≠ 0`), the Bailey chain,
the limiting Bailey lemma, the unit Bailey pair, the Rogers–Ramanujan identities, and the Jacobi
triple product.

## Main declarations
* `MockTheta.BaileyChain.BaileyPair`, `BaileyPairBase` — Bailey pairs.
* `MockTheta.BaileyChain.BaileyPair_alpha_of_beta` — Bailey inversion (`p7:lem:bpinv`).
* `MockTheta.BaileyChain.BaileyPair_finite` — finite form (`p7:lem:bpfinite`).
* `MockTheta.BaileyChain.baileyLemma` — Bailey's lemma (`p7:thm:baileylemma`).
* `MockTheta.BaileyChain.baileyChain` — the Bailey chain (`p7:cor:chain`).
* `MockTheta.BaileyChain.baileyLemma_limit` — the limiting Bailey lemma (`p7:cor:limbailey`).
* `MockTheta.BaileyChain.unitBaileyPair` — the unit Bailey pair (`p7:prop:unit`).
* `MockTheta.BaileyChain.rogersRamanujan` — the Rogers–Ramanujan identities (`p7:thm:rr`).
* `MockTheta.BaileyChain.jacobiTripleProduct` — the Jacobi triple product (`p7:thm:jtp`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.2.1`, `8.5.1`, `8.5.2`,
`8.5.3`, `8.5.4`, `8.5.5`, `8.5.6`, `8.5.7`, `8.6.1`, `8.6.2`, `8.7.1`.
-/

namespace MockTheta.BaileyChain

/-! ### Row 8.5.1 & Row 8.7.1: Bailey pairs (`p7:def:bp`, `p7:def:bpbase`) -/

/-- **Definition 8.5.1** (`p7:def:bp`). Sequences `(α, β)` form a Bailey pair relative to `a`
in base `q` if for every `n : ℕ`,
`β n = ∑ r ∈ Finset.range (n + 1), α r / ((q)_{n-r} (aq)_{n+r})`. -/
def BaileyPair (a q : ℂ) (α β : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, β n =
    ∑ r ∈ Finset.range (n + 1),
      α r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r))

/-- **Definition 8.7.1** (`p7:def:bpbase`). A Bailey pair relative to `a` in an arbitrary
base `Q` is `BaileyPair a Q α β`. -/
abbrev BaileyPairBase (a Q : ℂ) (α β : ℕ → ℂ) : Prop :=
  BaileyPair a Q α β

/-! ### Row 8.5.2: Inversion of the Bailey relation (`p7:lem:bpinv`) -/

/-- Coefficient `c_{n,j}` in Bailey inversion (`p7:lem:bpinv`): `c_{0,0} = 1`, and
`c_{n,j} = (1 - a q^{2n}) (aq; q)_{n+j-1}` for `(n, j) ≠ (0, 0)`. -/
def baileyInvCoeff (a q : ℂ) (n j : ℕ) : ℂ :=
  if n = 0 ∧ j = 0 then 1
  else (1 - a * q ^ (2 * n)) * qPochhammer (a * q) q (n + j - 1)

/-- Uniqueness of `α` in a Bailey pair when `(aq; q)_{2n} ≠ 0` for all `n`. -/
private theorem baileyPair_alpha_unique {a q : ℂ} (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    {α α' β : ℕ → ℂ} (h1 : BaileyPair a q α β) (h2 : BaileyPair a q α' β) :
    ∀ n : ℕ, α n = α' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have heq : ∑ r ∈ Finset.range (n + 1),
          α r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) =
        ∑ r ∈ Finset.range (n + 1),
          α' r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) := by
      rw [← h1 n, ← h2 n]
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hlt : ∑ r ∈ Finset.range n,
          α r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) =
        ∑ r ∈ Finset.range n,
          α' r / (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [ih r (Finset.mem_range.mp hr)]
    rw [hlt] at heq
    have hlast := add_left_cancel heq
    simp only [Nat.sub_self, qPochhammer_zero, one_mul] at hlast
    have hden : qPochhammer (a * q) q (n + n) ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _
      rw [mul_assoc, ← pow_succ']
      exact ha k
    exact (div_left_inj₀ hden).mp hlast

/-- Orthogonality relation for Bailey inversion (`p7:lem:bpinv`). -/
private theorem baileyInv_orth {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1) {j N : ℕ} (hjN : j ≤ N) :
    ∑ m ∈ Finset.range (N - j + 1),
      baileyInvCoeff a q (j + m) j *
        (((-1 : ℂ) ^ m * q ^ (m.choose 2)) / qPochhammer q q m) /
        (qPochhammer q q (N - (j + m)) * qPochhammer (a * q) q (N + (j + m))) =
      if j = N then 1 else 0 := by
  by_cases heq : j = N
  · subst heq
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
      Nat.choose_zero_succ, pow_zero, mul_one, qPochhammer_zero, div_one, one_mul, ↓reduceIte]
    cases j with
    | zero => simp [baileyInvCoeff]
    | succ r =>
      have hden : qPochhammer (a * q) q (r + 1 + (r + 1)) ≠ 0 := by
        apply qPochhammer_ne_zero
        intro k _
        rw [mul_assoc, ← pow_succ']
        exact ha k
      have hnum : baileyInvCoeff a q (r + 1) (r + 1) =
          qPochhammer (a * q) q (r + 1 + (r + 1)) := by
        simp only [baileyInvCoeff, Nat.succ_ne_zero, and_self, ↓reduceIte]
        have hidx : r + 1 + (r + 1) = (r + 1 + (r + 1) - 1) + 1 := by omega
        conv_rhs => rw [hidx, qPochhammer_succ_right]
        have hexp : a * q * q ^ (r + 1 + (r + 1) - 1) = a * q ^ (2 * (r + 1)) := by
          rw [mul_assoc, ← pow_succ']
          congr 2; omega
        rw [hexp, mul_comm]
      rw [hnum, div_self hden]
  · simp only [heq, ↓reduceIte]
    set M : ℕ := N - j
    have hM_pos : 0 < M := by omega
    set A : ℂ := a * q ^ (2 * j)
    have hA0 : A ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hq0)
    set lam : ℂ := if j = 0 then 1 else (1 - A) * qPochhammer (a * q) q (2 * j - 1)
    have hc_eq : ∀ m : ℕ, baileyInvCoeff a q (j + m) j = lam * veryWellPoisedWeight A q m := by
      intro m
      by_cases hj0 : j = 0
      · subst hj0
        simp only [zero_add, ↓reduceIte, one_mul, mul_zero, pow_zero, mul_one, lam, A]
        cases m with
        | zero => simp [baileyInvCoeff, veryWellPoisedWeight]
        | succ s => simp [baileyInvCoeff, veryWellPoisedWeight]
      · simp only [hj0, ↓reduceIte, lam]
        have hj_ne : j + m ≠ 0 := by omega
        simp only [baileyInvCoeff, hj_ne, false_and, ↓reduceIte]
        have hsplit : qPochhammer (a * q) q (j + m + j - 1) =
            qPochhammer (a * q) q (2 * j - 1) * qPochhammer A q m := by
          have hle : 2 * j - 1 ≤ j + m + j - 1 := by omega
          have h := qPochhammer_split (a * q) q hle
          have hsub : j + m + j - 1 - (2 * j - 1) = m := by omega
          have hAq : a * q * q ^ (2 * j - 1) = A := by
            rw [mul_assoc, ← pow_succ']
            dsimp only [A]; congr 2; omega
          rwa [hsub, hAq] at h
        rw [hsplit]
        cases m with
        | zero =>
          simp only [add_zero, qPochhammer_zero, mul_one, veryWellPoisedWeight, A]
        | succ s =>
          simp only [veryWellPoisedWeight, qPochhammer_succ_left]
          have h2 : a * q ^ (2 * (j + (s + 1))) = A * q ^ (2 * (s + 1)) := by
            dsimp only [A]; rw [mul_assoc, ← pow_add]; congr 2; omega
          rw [h2]
          ring
    have hqM : qPochhammer q q M ≠ 0 := qPochhammer_self_ne_zero hq1 M
    have hsum_fac :
        ∑ m ∈ Finset.range (M + 1),
          baileyInvCoeff a q (j + m) j *
            (((-1 : ℂ) ^ m * q ^ (m.choose 2)) / qPochhammer q q m) /
            (qPochhammer q q (N - (j + m)) * qPochhammer (a * q) q (N + (j + m))) =
        (lam / (qPochhammer q q M * qPochhammer (a * q) q (N + j))) *
          ∑ m ∈ Finset.range (M + 1),
            (veryWellPoisedWeight A q m * qPochhammer (q ^ (-(M : ℤ))) q m /
              (qPochhammer q q m * qPochhammer (A * q ^ (M + 1)) q m)) *
              (q ^ M) ^ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hc_eq m]
      have hsub_idx : N - (j + m) = M - m := by omega
      have hsplit_aq : qPochhammer (a * q) q (N + (j + m)) =
          qPochhammer (a * q) q (N + j) * qPochhammer (A * q ^ (M + 1)) q m := by
        have hle : N + j ≤ N + (j + m) := by omega
        have h := qPochhammer_split (a * q) q hle
        have hd : N + (j + m) - (N + j) = m := by omega
        have hshift : a * q * q ^ (N + j) = A * q ^ (M + 1) := by
          dsimp only [A]
          rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
          congr 2; omega
        rwa [hd, hshift] at h
      have h1div := one_div_qPochhammer_sub hq0 hmM hqM
      have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hqpow : q ^ (m.choose 2) * q ^ ((M * m : ℤ) - (m.choose 2 : ℤ)) = (q ^ M) ^ m := by
        rw [← zpow_natCast q (m.choose 2), ← zpow_add₀ hq0]
        have hexp : (m.choose 2 : ℤ) + ((M * m : ℤ) - (m.choose 2 : ℤ)) = ((M * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [hexp, zpow_natCast, pow_mul]
      rw [hsub_idx, hsplit_aq]
      have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
      have haqNj : qPochhammer (a * q) q (N + j) ≠ 0 := by
        apply qPochhammer_ne_zero; intro k _; rw [mul_assoc, ← pow_succ']; exact ha k
      have hAMm : qPochhammer (A * q ^ (M + 1)) q m ≠ 0 := by
        apply qPochhammer_ne_zero
        intro k _
        have hpow : A * q ^ (M + 1) * q ^ k = a * q ^ ((2 * j + M + k) + 1) := by
          dsimp only [A]; rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
        rw [hpow]; exact ha _
      have hqMm : qPochhammer q q (M - m) ≠ 0 := qPochhammer_self_ne_zero hq1 (M - m)
      have hrewrite :
          lam * veryWellPoisedWeight A q m *
            (((-1 : ℂ) ^ m * q ^ (m.choose 2)) / qPochhammer q q m) /
            (qPochhammer q q (M - m) *
              (qPochhammer (a * q) q (N + j) * qPochhammer (A * q ^ (M + 1)) q m)) =
          (1 / qPochhammer q q (M - m)) *
            (lam * veryWellPoisedWeight A q m * (-1 : ℂ) ^ m * q ^ (m.choose 2) /
              (qPochhammer q q m * qPochhammer (a * q) q (N + j) *
                qPochhammer (A * q ^ (M + 1)) q m)) := by
        field_simp [hqMm, hqm, haqNj, hAMm]
      rw [hrewrite, h1div]
      simp only [div_eq_mul_inv, mul_inv]
      calc
        qPochhammer (q ^ (-(M : ℤ))) q m * (qPochhammer q q M)⁻¹ * (-1 : ℂ) ^ m *
            q ^ ((M * m : ℤ) - (m.choose 2 : ℤ)) *
            (lam * veryWellPoisedWeight A q m * (-1 : ℂ) ^ m * q ^ (m.choose 2) *
              ((qPochhammer q q m)⁻¹ * (qPochhammer (a * q) q (N + j))⁻¹ *
                (qPochhammer (A * q ^ (M + 1)) q m)⁻¹))
          = lam * (qPochhammer q q M)⁻¹ * (qPochhammer (a * q) q (N + j))⁻¹ *
              (veryWellPoisedWeight A q m * qPochhammer (q ^ (-(M : ℤ))) q m *
                ((qPochhammer q q m)⁻¹ * (qPochhammer (A * q ^ (M + 1)) q m)⁻¹)) *
              ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
              (q ^ (m.choose 2) * q ^ ((M * m : ℤ) - (m.choose 2 : ℤ))) := by ring
        _ = lam * ((qPochhammer q q M)⁻¹ * (qPochhammer (a * q) q (N + j))⁻¹) *
              (veryWellPoisedWeight A q m * qPochhammer (q ^ (-(M : ℤ))) q m *
                ((qPochhammer q q m)⁻¹ * (qPochhammer (A * q ^ (M + 1)) q m)⁻¹) *
                (q ^ M) ^ m) := by
            rw [hsign, hqpow]; ring
    rw [hsum_fac]
    -- Evaluate the inner sum as 0 using Jackson's `₆φ₅` (`jackson6phi5`) at `c = A * q / b`
    let R : ℝ := max (‖A * q‖ + 1) ((‖q‖ ^ M)⁻¹ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖A * q‖ + 1) (le_max_left _ _)
    let b : ℂ := (R : ℂ)
    have hb0 : b ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hbnorm : ‖b‖ = R := by
      dsimp only [b]; rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    let c : ℂ := A * q / b
    have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero hA0 hq0) hb0
    have hAqc : A * q / c = b := by dsimp only [c]; field_simp [hA0, hq0, hb0]
    have hAqb_lt : ‖A * q / b‖ < 1 := by
      rw [norm_div, hbnorm, div_lt_one hR_pos]
      have hle : ‖A * q‖ + 1 ≤ R := le_max_left _ _
      linarith
    have hab : qPochhammer (A * q / b) q M ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _ hk
      have h1 : ‖A * q / b * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_pow] at h1
      have hlt : ‖A * q / b‖ * ‖q‖ ^ k < 1 := by
        calc ‖A * q / b‖ * ‖q‖ ^ k ≤ ‖A * q / b‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq1.le) (norm_nonneg _)
          _ = ‖A * q / b‖ := mul_one _
          _ < 1 := hAqb_lt
      linarith
    have hbn : qPochhammer b q M ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k hk heq1
      have h1 : ‖b * q ^ k‖ = 1 := by rw [heq1, norm_one]
      rw [norm_mul, hbnorm, norm_pow] at h1
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hqM_pos : 0 < ‖q‖ ^ M := pow_pos hqpos M
      have hq_le : ‖q‖ ^ M ≤ ‖q‖ ^ k := pow_le_pow_of_le_one hqpos.le hq1.le hk.le
      have hR_gt : (‖q‖ ^ M)⁻¹ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hgt1 : 1 < R * ‖q‖ ^ k := by
        calc
          (1 : ℝ) = (‖q‖ ^ M)⁻¹ * ‖q‖ ^ M := (inv_mul_cancel₀ hqM_pos.ne').symm
          _ < R * ‖q‖ ^ M := mul_lt_mul_of_pos_right hR_gt hqM_pos
          _ ≤ R * ‖q‖ ^ k := mul_le_mul_of_nonneg_left hq_le hR_pos.le
      linarith
    have hac : qPochhammer (A * q / c) q M ≠ 0 := by rwa [hAqc]
    have hAn : qPochhammer (A * q ^ (M + 1)) q M ≠ 0 := by
      apply qPochhammer_ne_zero
      intro k _
      have hpow : A * q ^ (M + 1) * q ^ k = a * q ^ ((2 * j + M + k) + 1) := by
        dsimp only [A]; rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
      rw [hpow]; exact ha _
    have hjack := jackson6phi5 (a := A) (b := b) (c := c) hq0 hq1 M hb0 hc0 hab hac hAn
    have hbc_arg : A * q ^ (M + 1) / (b * c) = q ^ M := by
      dsimp only [c]; rw [pow_succ]; field_simp [hA0, hq0, hb0]
    have hAqbc : A * q / (b * c) = 1 := by dsimp only [c]; field_simp [hA0, hq0, hb0]
    have hpoch1 : qPochhammer 1 q M = 0 := by
      obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
      rw [hM', qPochhammer_succ_left, sub_self, zero_mul]
    have hRHS0 : qPochhammerList [A * q, A * q / (b * c)] q M /
        qPochhammerList [A * q / b, A * q / c] q M = 0 := by
      simp only [qPochhammerList_cons, qPochhammerList_nil, mul_one, hAqbc, hpoch1, mul_zero,
        zero_div]
    rw [hbc_arg, hRHS0] at hjack
    have hLHS_eq :
        veryWellPoised A [b, c, q ^ (-(M : ℤ))] q (q ^ M) =
        ∑ m ∈ Finset.range (M + 1),
          (veryWellPoisedWeight A q m * qPochhammer (q ^ (-(M : ℤ))) q m /
            (qPochhammer q q m * qPochhammer (A * q ^ (M + 1)) q m)) *
            (q ^ M) ^ m := by
      have hqA : A * q / q ^ (-(M : ℤ)) = A * q ^ (M + 1) := by
        rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_assoc, ← pow_succ']
      unfold veryWellPoised
      simp only [List.map_cons, List.map_nil, qPochhammerList_cons, qPochhammerList_nil, mul_one,
        hqA, hAqc]
      rw [tsum_eq_sum (s := Finset.range (M + 1))]
      · apply Finset.sum_congr rfl
        intro m hm
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hbm : qPochhammer b q m ≠ 0 := qPochhammer_ne_zero_of_le hmM hbn
        have hcm : qPochhammer c q m ≠ 0 := qPochhammer_ne_zero_of_le hmM hab
        have hqm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq1 m
        have hAm : qPochhammer (A * q ^ (M + 1)) q m ≠ 0 := qPochhammer_ne_zero_of_le hmM hAn
        have hc_eq' : A * q / b = c := rfl
        rw [hc_eq']
        field_simp [hbm, hcm, hqm, hAm]
      · intro m hm
        have hlt : M < m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        rw [qPochhammer_neg_of_gt hq0 hlt]
        simp
    rw [← hLHS_eq, hjack, mul_zero]

/-- Kernel summand in the proof of Bailey inversion (`p7:lem:bpinv`). -/
private noncomputable def baileyInvKernel (a q : ℂ) (N r j : ℕ) : ℂ :=
  baileyInvCoeff a q r j *
    (((-1 : ℂ) ^ (r - j) * q ^ ((r - j).choose 2)) / qPochhammer q q (r - j)) /
    (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))

/-- **Lemma 8.5.2** (`p7:lem:bpinv`). For `q ≠ 0`, `‖q‖ < 1`, `a ≠ 0`, and
`a ∉ {q^{-k} : k ≥ 1}`, `(α, β)` is a Bailey pair relative to `a` if and only if
`α_n = ∑_{j=0}^n c_{n,j} ((-1)^{n-j} q^{C(n-j, 2)} / (q)_{n-j}) β_j` for all `n`. -/
theorem BaileyPair_alpha_of_beta {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1) (α β : ℕ → ℂ) :
    BaileyPair a q α β ↔
      ∀ n : ℕ, α n =
        ∑ j ∈ Finset.range (n + 1),
          baileyInvCoeff a q n j *
            (((-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)) / qPochhammer q q (n - j)) * β j := by
  have hmpr : ∀ α' : ℕ → ℂ, (∀ n : ℕ, α' n =
        ∑ j ∈ Finset.range (n + 1),
          baileyInvCoeff a q n j *
            (((-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)) / qPochhammer q q (n - j)) * β j) →
      BaileyPair a q α' β := by
    intro α' hα N
    symm
    have hstep1 :
        ∑ r ∈ Finset.range (N + 1),
          α' r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) =
        ∑ r ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          if j ≤ r then baileyInvKernel a q N r j * β j else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hα r, Finset.sum_div, ← Finset.sum_filter]
      have hfilt : (Finset.range (N + 1)).filter (fun j ↦ j ≤ r) = Finset.range (r + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro j _
      simp only [baileyInvKernel]; ring
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
          (if j ≤ r then baileyInvKernel a q N r j * β j else 0) =
        ∑ j ∈ Finset.range (N + 1), (if j = N then 1 else 0) * β j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.sum_filter]
      have hreindex :
          ∑ r ∈ (Finset.range (N + 1)).filter (fun r ↦ j ≤ r),
            baileyInvKernel a q N r j * β j =
          (∑ m ∈ Finset.range (N - j + 1), baileyInvKernel a q N (j + m) j) * β j := by
        rw [Finset.sum_mul]
        refine Finset.sum_nbij' (fun r ↦ r - j) (fun m ↦ j + m) ?_ ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr; omega
        · intro m _; omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          rw [Nat.add_sub_of_le hr.2]
      rw [hreindex]
      have horth : ∑ m ∈ Finset.range (N - j + 1), baileyInvKernel a q N (j + m) j =
          if j = N then 1 else 0 := by
        simpa only [baileyInvKernel, Nat.add_sub_cancel_left] using
          baileyInv_orth hq0 hq1 ha0 ha hjN
      rw [horth]
    rw [hstep2]
    have hdelta : ∑ j ∈ Finset.range (N + 1), (if j = N then 1 else 0) * β j =
        ∑ j ∈ Finset.range (N + 1), if j = N then β j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hdelta, Finset.sum_ite_eq']
    simp
  refine ⟨fun hbp ↦ ?_, hmpr α⟩
  let α' : ℕ → ℂ := fun n ↦
    ∑ j ∈ Finset.range (n + 1),
      baileyInvCoeff a q n j *
        (((-1 : ℂ) ^ (n - j) * q ^ ((n - j).choose 2)) / qPochhammer q q (n - j)) * β j
  have hbp' : BaileyPair a q α' β := hmpr α' (fun _ ↦ rfl)
  exact baileyPair_alpha_unique ha hbp hbp'

/-! ### Row 8.5.3: Finite Gaussian-binomial form (`p7:lem:bpfinite`) -/

/-- **Lemma 8.5.3** (`p7:lem:bpfinite`). Finite Gaussian-binomial equivalences for a Bailey
pair in base `Q` (`‖Q‖ < 1`) relative to `a = 1`, `a = Q`, and `a = Q^m`. -/
theorem BaileyPair_finite {Q : ℂ} (hQ : ‖Q‖ < 1) (α β : ℕ → ℂ) :
    (BaileyPairBase 1 Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n) (n - r) Q =
          qPochhammer Q Q (2 * n) * β n) ∧
    (BaileyPairBase Q Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n + 1) (n - r) Q =
          (qPochhammer Q Q (2 * n + 1) / (1 - Q)) * β n) ∧
    (∀ m : ℕ, BaileyPairBase (Q ^ m) Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n + m) (n - r) Q =
          (qPochhammer Q Q (2 * n + m) / qPochhammer Q Q m) * β n) := by
  have h3 : ∀ m : ℕ, BaileyPairBase (Q ^ m) Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n + m) (n - r) Q =
          (qPochhammer Q Q (2 * n + m) / qPochhammer Q Q m) * β n := by
    intro m
    have hQm : qPochhammer Q Q m ≠ 0 := qPochhammer_self_ne_zero hQ m
    have hsum : ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinom (2 * n + m) (n - r) Q =
          (qPochhammer Q Q (2 * n + m) / qPochhammer Q Q m) *
            ∑ r ∈ Finset.range (n + 1),
              α r / (qPochhammer Q Q (n - r) * qPochhammer (Q ^ m * Q) Q (n + r)) := by
      intro n
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hle : n - r ≤ 2 * n + m := by omega
      have hsub : 2 * n + m - (n - r) = n + r + m := by omega
      rw [gaussBinom_of_le hle, hsub]
      have hsplit : qPochhammer Q Q (n + r + m) =
          qPochhammer Q Q m * qPochhammer (Q ^ m * Q) Q (n + r) := by
        have h := qPochhammer_split Q Q (show m ≤ n + r + m by omega)
        have hd : n + r + m - m = n + r := by omega
        rwa [hd, mul_comm Q (Q ^ m)] at h
      have hqnr : qPochhammer Q Q (n - r) ≠ 0 := qPochhammer_self_ne_zero hQ (n - r)
      have hqmid : qPochhammer (Q ^ m * Q) Q (n + r) ≠ 0 :=
        right_ne_zero_of_mul (hsplit ▸ qPochhammer_self_ne_zero hQ (n + r + m))
      rw [hsplit]
      field_simp [hQm, hqnr, hqmid]
    constructor
    · intro hbp n
      rw [hsum n, ← hbp n]
    · intro heq n
      have hQnm : qPochhammer Q Q (2 * n + m) ≠ 0 := qPochhammer_self_ne_zero hQ (2 * n + m)
      have hfac : qPochhammer Q Q (2 * n + m) / qPochhammer Q Q m ≠ 0 := div_ne_zero hQnm hQm
      have hn := heq n
      rw [hsum n] at hn
      exact (mul_left_cancel₀ hfac hn).symm
  refine ⟨?_, ?_, h3⟩
  · simpa only [pow_zero, add_zero, qPochhammer_zero, div_one] using h3 0
  · simpa only [pow_one, qPochhammer_one] using h3 1

/-! ### Row 8.5.4: Bailey's lemma (`p7:thm:baileylemma`) -/

/-- Transformed `α'` sequence in Bailey's lemma (`p7:thm:baileylemma`). -/
noncomputable def baileyAlpha' (a q ρ σ : ℂ) (α : ℕ → ℂ) (n : ℕ) : ℂ :=
  (qPochhammerList [ρ, σ] q n / qPochhammerList [a * q / ρ, a * q / σ] q n) *
    (a * q / (ρ * σ)) ^ n * α n

/-- Transformed `β'` sequence in Bailey's lemma (`p7:thm:baileylemma`). -/
noncomputable def baileyBeta' (a q ρ σ : ℂ) (β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (qPochhammerList [ρ, σ] q j * qPochhammer (a * q / (ρ * σ)) q (n - j) /
      (qPochhammer q q (n - j) * qPochhammerList [a * q / ρ, a * q / σ] q n)) *
      (a * q / (ρ * σ)) ^ j * β j

/-- Single `k`-summand of `baileyCoeffSum` (`p7:thm:baileylemma`). -/
private noncomputable def baileyCoeffTerm (a q ρ σ : ℂ) (N r k : ℕ) : ℂ :=
  (qPochhammer ρ q (r + k) * qPochhammer σ q (r + k) *
    qPochhammer (a * q / (ρ * σ)) q (N - r - k) /
    (qPochhammer q q (N - r - k) * qPochhammer (a * q / ρ) q N *
      qPochhammer (a * q / σ) q N * qPochhammer q q k * qPochhammer (a * q) q (2 * r + k))) *
    (a * q / (ρ * σ)) ^ (r + k)

/-- Coefficient of `α r` after substituting `hbp` into `baileyBeta'` (`p7:thm:baileylemma`). -/
private noncomputable def baileyCoeffSum (a q ρ σ : ℂ) (N r : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N - r + 1), baileyCoeffTerm a q ρ σ N r k

/-- Target coefficient of `α r` in `BaileyPair a q (baileyAlpha' ...) (baileyBeta' ...)`. -/
private noncomputable def baileyCoeffTarget (a q ρ σ : ℂ) (N r : ℕ) : ℂ :=
  (qPochhammer ρ q r * qPochhammer σ q r /
    (qPochhammer (a * q / ρ) q r * qPochhammer (a * q / σ) q r)) *
    (a * q / (ρ * σ)) ^ r / (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))

/-- Coefficient identity for Bailey's lemma in the generic case `(ρσ q^{-L}/a; q)_L ≠ 0`. -/
private theorem baileyCoeffSum_eq_generic {a q ρ σ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {N r : ℕ} (hrN : r ≤ N)
    (hdenρ : qPochhammer (a * q / ρ) q N ≠ 0)
    (hdenσ : qPochhammer (a * q / σ) q N ≠ 0)
    (hd : qPochhammer (ρ * σ * q ^ (-((N - r : ℕ) : ℤ)) / a) q (N - r) ≠ 0) :
    baileyCoeffSum a q ρ σ N r = baileyCoeffTarget a q ρ σ N r := by
  set L : ℕ := N - r
  set x : ℂ := a * q / (ρ * σ)
  set d : ℂ := ρ * σ * q ^ (-(L : ℤ)) / a
  have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero ha0 hq0) (mul_ne_zero hρ hσ)
  have hqL : qPochhammer q q L ≠ 0 := qPochhammer_self_ne_zero hq1 L
  have hqx : q ^ ((1 : ℤ) - L) / x = d := by
    dsimp only [x, d]
    have hpow : q ^ ((1 : ℤ) - L) = q * q ^ (-(L : ℤ)) := by
      rw [show (1 : ℤ) - L = 1 + -(L : ℤ) by ring, zpow_add₀ hq0, zpow_one]
    rw [hpow]
    field_simp [ha0, hq0, hρ, hσ]
  have hxrev : qPochhammer x q L =
      (-x) ^ L * q ^ ((L : ℤ) * ((L : ℤ) - 1) - (L.choose 2 : ℤ)) * qPochhammer d q L := by
    have h := qPochhammer_reverse hx0 hq0 (le_refl L)
    simpa only [Nat.sub_self, pow_zero, mul_one, hqx] using h
  have hxL : qPochhammer x q L ≠ 0 := by
    rw [hxrev]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero L (neg_ne_zero.mpr hx0)) (zpow_ne_zero _ hq0)) hd
  have haq2r : qPochhammer (a * q) q (2 * r) ≠ 0 := by
    apply qPochhammer_ne_zero; intro k _; rw [mul_assoc, ← pow_succ']; exact ha k
  have hc' : qPochhammer (a * q ^ (2 * r + 1)) q L ≠ 0 := by
    apply qPochhammer_ne_zero
    intro k _
    rw [mul_assoc, ← pow_add]
    have hexp : 2 * r + 1 + k = (2 * r + k) + 1 := by omega
    rw [hexp]; exact ha _
  -- Factor `baileyCoeffSum` as a prefactor times a terminating balanced `₃φ₂`
  have hfactor : baileyCoeffSum a q ρ σ N r =
      (qPochhammer ρ q r * qPochhammer σ q r * qPochhammer x q L * x ^ r /
        (qPochhammer (a * q / ρ) q N * qPochhammer (a * q / σ) q N *
          qPochhammer q q L * qPochhammer (a * q) q (2 * r))) *
      ∑ k ∈ Finset.range (L + 1),
        (qPochhammer (ρ * q ^ r) q k * qPochhammer (σ * q ^ r) q k *
          qPochhammer (q ^ (-(L : ℤ))) q k /
          (qPochhammer q q k * qPochhammer (a * q ^ (2 * r + 1)) q k * qPochhammer d q k)) *
          q ^ k := by
    simp only [baileyCoeffSum, baileyCoeffTerm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit_ρ : qPochhammer ρ q (r + k) = qPochhammer ρ q r * qPochhammer (ρ * q ^ r) q k := by
      have h := qPochhammer_split ρ q (Nat.le_add_right r k)
      rwa [Nat.add_sub_cancel_left] at h
    have hsplit_σ : qPochhammer σ q (r + k) = qPochhammer σ q r * qPochhammer (σ * q ^ r) q k := by
      have h := qPochhammer_split σ q (Nat.le_add_right r k)
      rwa [Nat.add_sub_cancel_left] at h
    have hsplit_a : qPochhammer (a * q) q (2 * r + k) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r + 1)) q k := by
      have h := qPochhammer_split (a * q) q (Nat.le_add_right (2 * r) k)
      have harg : a * q * q ^ (2 * r) = a * q ^ (2 * r + 1) := by rw [mul_assoc, ← pow_succ']
      rwa [Nat.add_sub_cancel_left, harg] at h
    have hdk : qPochhammer d q k ≠ 0 := qPochhammer_ne_zero_of_le hkL hd
    have hsub := qPochhammer_sub_div hx0 hq0 hkL hqL (by rwa [hqx])
    rw [hqx] at hsub
    have hqk : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq1 k
    have hck : qPochhammer (a * q ^ (2 * r + 1)) q k ≠ 0 := qPochhammer_ne_zero_of_le hkL hc'
    have hqLk : qPochhammer q q (L - k) ≠ 0 := qPochhammer_self_ne_zero hq1 (L - k)
    have hrew :
        qPochhammer ρ q (r + k) * qPochhammer σ q (r + k) * qPochhammer x q (L - k) /
            (qPochhammer q q (L - k) * qPochhammer (a * q / ρ) q N *
              qPochhammer (a * q / σ) q N * qPochhammer q q k *
              qPochhammer (a * q) q (2 * r + k)) * x ^ (r + k) =
        (qPochhammer x q (L - k) / qPochhammer q q (L - k)) *
          (qPochhammer ρ q (r + k) * qPochhammer σ q (r + k) * x ^ (r + k) /
            (qPochhammer (a * q / ρ) q N * qPochhammer (a * q / σ) q N *
              qPochhammer q q k * qPochhammer (a * q) q (2 * r + k))) := by
      have haqk : qPochhammer (a * q) q (2 * r + k) ≠ 0 := by
        rw [hsplit_a]; exact mul_ne_zero haq2r hck
      field_simp [hqLk, hdenρ, hdenσ, hqk, haqk]
    change qPochhammer ρ q (r + k) * qPochhammer σ q (r + k) * qPochhammer x q (L - k) /
        (qPochhammer q q (L - k) * qPochhammer (a * q / ρ) q N *
          qPochhammer (a * q / σ) q N * qPochhammer q q k *
          qPochhammer (a * q) q (2 * r + k)) * x ^ (r + k) = _
    rw [hrew, hsub, hsplit_ρ, hsplit_σ, hsplit_a, pow_add, zpow_neg x (k : ℤ), zpow_natCast]
    have hxk : x ^ k ≠ 0 := pow_ne_zero k hx0
    field_simp [hqL, hdenρ, hdenσ, hqk, haq2r, hck, hdk, hxk]
  -- Evaluate the `₃φ₂` by `qPfaffSaalschutz`
  have hbal : (ρ * q ^ r) * (σ * q ^ r) * q ^ ((1 : ℤ) - L) = a * q ^ (2 * r + 1) * d := by
    dsimp only [d]
    have hpow : q ^ (2 * r + 1) * q ^ (-(L : ℤ)) = q ^ r * q ^ r * q ^ ((1 : ℤ) - L) := by
      rw [← zpow_natCast q (2 * r + 1), ← zpow_natCast q r, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
        ← zpow_add₀ hq0]
      congr 1; push_cast; ring
    calc
      (ρ * q ^ r) * (σ * q ^ r) * q ^ ((1 : ℤ) - L)
        = ρ * σ * (q ^ r * q ^ r * q ^ ((1 : ℤ) - L)) := by ring
      _ = ρ * σ * (q ^ (2 * r + 1) * q ^ (-(L : ℤ))) := by rw [← hpow]
      _ = a * q ^ (2 * r + 1) * (ρ * σ * q ^ (-(L : ℤ)) / a) := by field_simp [ha0]
  have hqps := qPfaffSaalschutz (a := ρ * q ^ r) (b := σ * q ^ r)
    (c := a * q ^ (2 * r + 1)) (d := d) hq0 hq1 L
    (mul_ne_zero hρ (pow_ne_zero r hq0)) (mul_ne_zero hσ (pow_ne_zero r hq0)) hbal hc' hd
  have hsum_eq_phi :
      basicHypergeom [ρ * q ^ r, σ * q ^ r, q ^ (-(L : ℤ))] [a * q ^ (2 * r + 1), d] q q =
      ∑ k ∈ Finset.range (L + 1),
        (qPochhammer (ρ * q ^ r) q k * qPochhammer (σ * q ^ r) q k *
          qPochhammer (q ^ (-(L : ℤ))) q k /
          (qPochhammer q q k * qPochhammer (a * q ^ (2 * r + 1)) q k * qPochhammer d q k)) *
          q ^ k := by
    simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      List.length_cons, List.length_nil]
    have hexp : (1 + (0 + 1 + 1 : ℕ) : ℤ) - ((0 + 1 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
    simp only [hexp, zpow_zero, mul_one]
    rw [tsum_eq_sum (s := Finset.range (L + 1))]
    · apply Finset.sum_congr rfl; intro k _; ring
    · intro k hk
      have hlt : L < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      rw [qPochhammer_neg_of_gt hq0 hlt]; simp
  rw [hfactor, ← hsum_eq_phi, hqps]
  simp only [qPochhammerList_cons, qPochhammerList_nil, mul_one, baileyCoeffTarget]
  have hca : a * q ^ (2 * r + 1) / (ρ * q ^ r) = a * q / ρ * q ^ r := by
    have hpow : q ^ (2 * r + 1) = q * q ^ r * q ^ r := by
      rw [show 2 * r + 1 = 1 + r + r by omega, pow_add, pow_add, pow_one]
    rw [hpow]; field_simp [hρ, pow_ne_zero r hq0]
  have hcb : a * q ^ (2 * r + 1) / (σ * q ^ r) = a * q / σ * q ^ r := by
    have hpow : q ^ (2 * r + 1) = q * q ^ r * q ^ r := by
      rw [show 2 * r + 1 = 1 + r + r by omega, pow_add, pow_add, pow_one]
    rw [hpow]; field_simp [hσ, pow_ne_zero r hq0]
  have hcab : a * q ^ (2 * r + 1) / (ρ * q ^ r * (σ * q ^ r)) = x := by
    dsimp only [x]
    have hpow : q ^ (2 * r + 1) = q * q ^ r * q ^ r := by
      rw [show 2 * r + 1 = 1 + r + r by omega, pow_add, pow_add, pow_one]
    rw [hpow]; field_simp [hρ, hσ, pow_ne_zero r hq0]
  have hsplit_Nρ : qPochhammer (a * q / ρ) q N =
      qPochhammer (a * q / ρ) q r * qPochhammer (a * q / ρ * q ^ r) q L :=
    qPochhammer_split (a * q / ρ) q hrN
  have hsplit_Nσ : qPochhammer (a * q / σ) q N =
      qPochhammer (a * q / σ) q r * qPochhammer (a * q / σ * q ^ r) q L :=
    qPochhammer_split (a * q / σ) q hrN
  have hsplit_Nr : qPochhammer (a * q) q (N + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r + 1)) q L := by
    have h := qPochhammer_split (a * q) q (show 2 * r ≤ N + r by omega)
    have hd' : N + r - 2 * r = L := by omega
    have harg : a * q * q ^ (2 * r) = a * q ^ (2 * r + 1) := by rw [mul_assoc, ← pow_succ']
    rwa [hd', harg] at h
  have hdenρ_r : qPochhammer (a * q / ρ) q r ≠ 0 := left_ne_zero_of_mul (hsplit_Nρ ▸ hdenρ)
  have hdenρ_L : qPochhammer (a * q / ρ * q ^ r) q L ≠ 0 := right_ne_zero_of_mul (hsplit_Nρ ▸ hdenρ)
  have hdenσ_r : qPochhammer (a * q / σ) q r ≠ 0 := left_ne_zero_of_mul (hsplit_Nσ ▸ hdenσ)
  have hdenσ_L : qPochhammer (a * q / σ * q ^ r) q L ≠ 0 := right_ne_zero_of_mul (hsplit_Nσ ▸ hdenσ)
  rw [hca, hcb, hcab, hsplit_Nρ, hsplit_Nσ, hsplit_Nr]
  change _ = (qPochhammer ρ q r * qPochhammer σ q r /
      (qPochhammer (a * q / ρ) q r * qPochhammer (a * q / σ) q r)) *
      x ^ r / (qPochhammer q q L *
        (qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r + 1)) q L))
  generalize qPochhammer (a * q / ρ * q ^ r) q L = PρL,
    qPochhammer (a * q / σ * q ^ r) q L = PσL at hdenρ_L hdenσ_L ⊢
  field_simp [hdenρ_r, hdenρ_L, hdenσ_r, hdenσ_L, hqL, haq2r, hc', hxL]

/-- Continuity of `x ↦ (x; q)_m` on `ℂ`. -/
theorem continuous_qPochhammer (q : ℂ) (m : ℕ) : Continuous (fun x : ℂ ↦ qPochhammer x q m) := by
  induction m with
  | zero => simp only [qPochhammer_zero]; exact continuous_const
  | succ m ih =>
    simp only [qPochhammer_succ_right]
    exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))

private theorem continuousAt_qPochhammer_comp {f : ℂ → ℂ} {x q : ℂ} (m : ℕ)
    (hf : ContinuousAt f x) : ContinuousAt (fun z ↦ qPochhammer (f z) q m) x :=
  (continuous_qPochhammer q m).continuousAt.comp hf

private theorem continuousAt_div_const_mul {c σ ρ : ℂ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) :
    ContinuousAt (fun ρ' : ℂ ↦ c / (ρ' * σ)) ρ :=
  (continuous_const (y := c)).continuousAt.div
    (continuous_id.mul (continuous_const (y := σ))).continuousAt (mul_ne_zero hρ hσ)

private theorem continuousAt_div_id {c ρ : ℂ} (hρ : ρ ≠ 0) :
    ContinuousAt (fun ρ' : ℂ ↦ c / ρ') ρ :=
  (continuous_const (y := c)).continuousAt.div continuous_id.continuousAt hρ

private theorem continuousAt_baileyCoeffTerm {a q ρ σ : ℂ} (hq1 : ‖q‖ < 1)
    (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1) (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (N r k : ℕ)
    (hdenρ : qPochhammer (a * q / ρ) q N ≠ 0) (hdenσ : qPochhammer (a * q / σ) q N ≠ 0) :
    ContinuousAt (fun ρ' : ℂ ↦ baileyCoeffTerm a q ρ' σ N r k) ρ := by
  unfold baileyCoeffTerm
  have hinv_at : ContinuousAt (fun ρ' : ℂ ↦ a * q / ρ') ρ := continuousAt_div_id hρ
  have hxs_at : ContinuousAt (fun ρ' : ℂ ↦ a * q / (ρ' * σ)) ρ :=
    continuousAt_div_const_mul hρ hσ
  have hdenρ_at : ContinuousAt (fun ρ' : ℂ ↦ qPochhammer (a * q / ρ') q N) ρ :=
    continuousAt_qPochhammer_comp N hinv_at
  have haqk : qPochhammer (a * q) q (2 * r + k) ≠ 0 := by
    apply qPochhammer_ne_zero; intro j _; rw [mul_assoc, ← pow_succ']; exact ha j
  have hden_ne : qPochhammer q q (N - r - k) * qPochhammer (a * q / ρ) q N *
      qPochhammer (a * q / σ) q N * qPochhammer q q k *
      qPochhammer (a * q) q (2 * r + k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammer_self_ne_zero hq1 (N - r - k)) hdenρ) hdenσ)
      (qPochhammer_self_ne_zero hq1 k)) haqk
  have hnum : ContinuousAt (fun ρ' : ℂ ↦
      qPochhammer ρ' q (r + k) * qPochhammer σ q (r + k) *
        qPochhammer (a * q / (ρ' * σ)) q (N - r - k)) ρ :=
    ((continuous_qPochhammer q (r + k)).continuousAt.mul
      (continuous_const (y := qPochhammer σ q (r + k))).continuousAt).mul
      (continuousAt_qPochhammer_comp (N - r - k) hxs_at)
  have hden : ContinuousAt (fun ρ' : ℂ ↦
      qPochhammer q q (N - r - k) * qPochhammer (a * q / ρ') q N *
        qPochhammer (a * q / σ) q N * qPochhammer q q k *
        qPochhammer (a * q) q (2 * r + k)) ρ :=
    ((((continuous_const (y := qPochhammer q q (N - r - k))).continuousAt.mul
        hdenρ_at).mul
      (continuous_const (y := qPochhammer (a * q / σ) q N)).continuousAt).mul
      (continuous_const (y := qPochhammer q q k)).continuousAt).mul
      (continuous_const (y := qPochhammer (a * q) q (2 * r + k))).continuousAt
  exact (hnum.div hden hden_ne).mul (hxs_at.pow (r + k))

/-- Coefficient identity for Bailey's lemma for all valid `(ρ, σ)` by continuity in `ρ`. -/
private theorem baileyCoeffSum_eq {a q ρ σ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {N r : ℕ} (hrN : r ≤ N)
    (hdenρ : qPochhammer (a * q / ρ) q N ≠ 0)
    (hdenσ : qPochhammer (a * q / σ) q N ≠ 0) :
    baileyCoeffSum a q ρ σ N r = baileyCoeffTarget a q ρ σ N r := by
  have hinv_at : ContinuousAt (fun ρ' : ℂ ↦ a * q / ρ') ρ := continuousAt_div_id hρ
  have hxs_at : ContinuousAt (fun ρ' : ℂ ↦ a * q / (ρ' * σ)) ρ :=
    continuousAt_div_const_mul hρ hσ
  have hdenρ_at : ContinuousAt (fun ρ' : ℂ ↦ qPochhammer (a * q / ρ') q N) ρ :=
    continuousAt_qPochhammer_comp N hinv_at
  have hcont_L : ContinuousAt (fun ρ' : ℂ ↦ baileyCoeffSum a q ρ' σ N r) ρ := by
    unfold baileyCoeffSum
    have hsum : ∀ s : Finset ℕ,
        (∀ k ∈ s, ContinuousAt (fun ρ' : ℂ ↦ baileyCoeffTerm a q ρ' σ N r k) ρ) →
        ContinuousAt (fun ρ' : ℂ ↦ ∑ k ∈ s, baileyCoeffTerm a q ρ' σ N r k) ρ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp [continuousAt_const]
      | @insert k s hk ih =>
        intro hs
        have h1 := hs k (Finset.mem_insert_self k s)
        have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        exact (h1.add h2).congr (Filter.Eventually.of_forall fun ρ' ↦ (Finset.sum_insert hk).symm)
    exact hsum (Finset.range (N - r + 1)) (fun k _ ↦
      continuousAt_baileyCoeffTerm hq1 ha hρ hσ N r k hdenρ hdenσ)
  have hcont_R : ContinuousAt (fun ρ' : ℂ ↦ baileyCoeffTarget a q ρ' σ N r) ρ := by
    unfold baileyCoeffTarget
    have hdenρ_r : qPochhammer (a * q / ρ) q r ≠ 0 := qPochhammer_ne_zero_of_le hrN hdenρ
    have hdenσ_r : qPochhammer (a * q / σ) q r ≠ 0 := qPochhammer_ne_zero_of_le hrN hdenσ
    have hnum : ContinuousAt (fun ρ' : ℂ ↦ qPochhammer ρ' q r * qPochhammer σ q r) ρ :=
      (continuous_qPochhammer q r).continuousAt.mul
        (continuous_const (y := qPochhammer σ q r)).continuousAt
    have hden : ContinuousAt (fun ρ' : ℂ ↦
        qPochhammer (a * q / ρ') q r * qPochhammer (a * q / σ) q r) ρ :=
      (continuousAt_qPochhammer_comp r hinv_at).mul
        (continuous_const (y := qPochhammer (a * q / σ) q r)).continuousAt
    exact ((hnum.div hden (mul_ne_zero hdenρ_r hdenσ_r)).mul (hxs_at.pow r)).div_const _
  set L : ℕ := N - r
  let bad : Finset ℂ :=
    (Finset.range L).image (fun j ↦ a / (σ * q ^ (-(L : ℤ)) * q ^ j))
  have hU_open : IsOpen ((bad : Set ℂ) \ {ρ})ᶜ :=
    (bad.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hne0 : ∀ᶠ ρ' : ℂ in nhds ρ, ρ' ≠ 0 := continuousAt_id.eventually_ne hρ
  have hne_denρ : ∀ᶠ ρ' : ℂ in nhds ρ, qPochhammer (a * q / ρ') q N ≠ 0 :=
    hdenρ_at.eventually_ne hdenρ
  have hev : (fun ρ' : ℂ ↦ baileyCoeffSum a q ρ' σ N r) =ᶠ[nhdsWithin ρ {ρ}ᶜ]
      (fun ρ' : ℂ ↦ baileyCoeffTarget a q ρ' σ N r) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds (by simp)), self_mem_nhdsWithin,
      nhdsWithin_le_nhds hne0, nhdsWithin_le_nhds hne_denρ] with ρ' hnotbad hne hρ' hdenρ'
    refine baileyCoeffSum_eq_generic hq0 hq1 ha0 ha hρ' hσ hrN hdenρ' hdenσ ?_
    apply qPochhammer_ne_zero
    intro j hj heq
    apply hnotbad
    refine ⟨?_, hne⟩
    simp only [Finset.mem_coe, bad, Finset.mem_image, Finset.mem_range]
    refine ⟨j, hj, ?_⟩
    have hfac0 : σ * q ^ (-(L : ℤ)) * q ^ j ≠ 0 :=
      mul_ne_zero (mul_ne_zero hσ (zpow_ne_zero _ hq0)) (pow_ne_zero j hq0)
    have heq' : ρ' * (σ * q ^ (-(L : ℤ)) * q ^ j) = a := by
      have h1 : ρ' * σ * q ^ (-(L : ℤ)) / a * q ^ j =
          ρ' * (σ * q ^ (-(L : ℤ)) * q ^ j) / a := by ring
      rw [h1] at heq
      exact (div_eq_one_iff_eq ha0).mp heq
    exact eq_div_of_mul_eq hfac0 heq' |>.symm
  exact tendsto_nhds_unique (hcont_L.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_R.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- Kernel summand for interchanging finite sums in `baileyLemma`. -/
private noncomputable def baileyLemmaKernel (a q ρ σ : ℂ) (N j r : ℕ) : ℂ :=
  (qPochhammerList [ρ, σ] q j * qPochhammer (a * q / (ρ * σ)) q (N - j) /
    (qPochhammer q q (N - j) * qPochhammerList [a * q / ρ, a * q / σ] q N)) *
    (a * q / (ρ * σ)) ^ j / (qPochhammer q q (j - r) * qPochhammer (a * q) q (j + r))

/-- **Theorem 8.5.4** (`p7:thm:baileylemma`). Bailey's lemma (with binding hypothesis `a ≠ 0`):
if `(α, β)` is a Bailey pair relative to `a`, then `(baileyAlpha' a q ρ σ α, baileyBeta' a q ρ σ β)`
is again a Bailey pair relative to `a`. -/
theorem baileyLemma {a q ρ σ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hdenρ : ∀ n : ℕ, qPochhammer (a * q / ρ) q n ≠ 0)
    (hdenσ : ∀ n : ℕ, qPochhammer (a * q / σ) q n ≠ 0)
    {α β : ℕ → ℂ} (hbp : BaileyPair a q α β) :
    BaileyPair a q (baileyAlpha' a q ρ σ α) (baileyBeta' a q ρ σ β) := by
  intro N
  simp only [baileyBeta']
  have hstep1 :
      ∑ j ∈ Finset.range (N + 1),
        (qPochhammerList [ρ, σ] q j * qPochhammer (a * q / (ρ * σ)) q (N - j) /
          (qPochhammer q q (N - j) * qPochhammerList [a * q / ρ, a * q / σ] q N)) *
          (a * q / (ρ * σ)) ^ j * β j =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        if r ≤ j then baileyLemmaKernel a q ρ σ N j r * α r else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hbp j, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun r ↦ r ≤ j) = Finset.range (j + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro r _
    simp only [baileyLemmaKernel]; ring
  rw [hstep1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← Finset.sum_filter]
  have hreindex :
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ r ≤ j),
        baileyLemmaKernel a q ρ σ N j r * α r =
      (∑ k ∈ Finset.range (N - r + 1), baileyLemmaKernel a q ρ σ N (r + k) r) * α r := by
    rw [Finset.sum_mul]
    refine Finset.sum_nbij' (fun j ↦ j - r) (fun k ↦ r + k) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj; omega
    · intro k _; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [Nat.add_sub_of_le hj.2]
  rw [hreindex]
  have hker_eq : ∑ k ∈ Finset.range (N - r + 1), baileyLemmaKernel a q ρ σ N (r + k) r =
      baileyCoeffSum a q ρ σ N r := by
    unfold baileyCoeffSum baileyCoeffTerm
    apply Finset.sum_congr rfl
    intro k _
    simp only [baileyLemmaKernel, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      Nat.add_sub_cancel_left]
    have hsub : N - (r + k) = N - r - k := by omega
    have hadd : r + k + r = 2 * r + k := by omega
    rw [hsub, hadd]
    ring
  rw [hker_eq, baileyCoeffSum_eq hq0 hq1 ha0 ha hρ hσ hrN (hdenρ N) (hdenσ N)]
  simp only [baileyCoeffTarget, baileyAlpha', qPochhammerList_cons, qPochhammerList_nil, mul_one]
  ring

/-! ### Row 8.5.5: The Bailey chain (`p7:cor:chain`) -/

/-- `k`-fold iteration of Bailey's lemma along a sequence of parameter pairs `(ρᵢ, σᵢ)`. -/
noncomputable def baileyChainSeq (a q : ℂ) (params : ℕ → ℂ × ℂ)
    (α β : ℕ → ℂ) : ℕ → (ℕ → ℂ) × (ℕ → ℂ)
  | 0 => (α, β)
  | k + 1 =>
    let p := baileyChainSeq a q params α β k
    let ρ := (params k).1
    let σ := (params k).2
    (baileyAlpha' a q ρ σ p.1, baileyBeta' a q ρ σ p.2)

/-- **Corollary 8.5.5** (`p7:cor:chain`). Iterating Bailey's lemma preserves the Bailey pair
property relative to the same `a`. -/
theorem baileyChain {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (params : ℕ → ℂ × ℂ)
    (hρ : ∀ i, (params i).1 ≠ 0) (hσ : ∀ i, (params i).2 ≠ 0)
    (hdenρ : ∀ i n, qPochhammer (a * q / (params i).1) q n ≠ 0)
    (hdenσ : ∀ i n, qPochhammer (a * q / (params i).2) q n ≠ 0)
    {α β : ℕ → ℂ} (hbp : BaileyPair a q α β) (k : ℕ) :
    BaileyPair a q (baileyChainSeq a q params α β k).1
      (baileyChainSeq a q params α β k).2 := by
  induction k with
  | zero => exact hbp
  | succ k ih =>
    exact baileyLemma hq0 hq1 ha0 ha (hρ k) (hσ k) (hdenρ k) (hdenσ k) ih

/-! ### Row 8.5.6: Limiting form of Bailey's lemma (`p7:cor:limbailey`) -/

private theorem qPochhammer_inv_mul_pow (z q : ℂ) (hz : z ≠ 0) (j : ℕ) :
    qPochhammer z⁻¹ q j * z ^ j = ∏ i ∈ Finset.range j, (z - q ^ i) := by
  unfold qPochhammer
  rw [show z ^ j = ∏ _i ∈ Finset.range j, z by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hz]

private theorem prod_neg_pow_eq (q : ℂ) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((0 : ℂ) - q ^ i) = (-1 : ℂ) ^ j * q ^ (j.choose 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hch, pow_succ, pow_add]
    ring

private theorem two_mul_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hch]
    ring_nf at ih ⊢
    omega

/-- **Corollary 8.5.6** (`p7:cor:limbailey`). Limiting Bailey lemma (`ρ, σ → ∞`):
if `(α, β)` is a Bailey pair relative to `a`, then
`α'_n = a^n q^{n^2} α_n`, `β'_n = ∑_{j=0}^n (a^j q^{j^2} / (q)_{n-j}) β_j`
is again a Bailey pair relative to `a`. -/
theorem baileyLemma_limit {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    {α β : ℕ → ℂ} (hbp : BaileyPair a q α β) :
    BaileyPair a q
      (fun n ↦ a ^ n * q ^ (n ^ 2) * α n)
      (fun n ↦ ∑ j ∈ Finset.range (n + 1),
        (a ^ j * q ^ (j ^ 2) / qPochhammer q q (n - j)) * β j) := by
  intro N
  let u : ℕ → ℂ := fun m ↦ (((m : ℝ) + 2)⁻¹ : ℂ)
  have hu_ne : ∀ m : ℕ, u m ≠ 0 := by
    intro m
    simp only [u, ne_eq, inv_eq_zero]
    exact_mod_cast (show (m : ℝ) + 2 ≠ 0 by positivity)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (0 : ℂ)) := by
    have hreal : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    simpa only [u, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_zero] using hcomp
  have hfin_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∏ i ∈ s, f i m) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
    intro s f l
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      have h1 := hs k (Finset.mem_insert_self k s)
      have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.prod_insert hk] using h1.mul h2
  have hfin_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
      (∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
    intro s f l
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hs
      have h1 := hs k (Finset.mem_insert_self k s)
      have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hk] using h1.add h2
  have hprod_lim : ∀ j : ℕ,
      Filter.Tendsto (fun m ↦ (∏ i ∈ Finset.range j, (u m - q ^ i)) ^ 2 * (a * q) ^ j)
        Filter.atTop (nhds (a ^ j * q ^ (j ^ 2))) := by
    intro j
    have hp : Filter.Tendsto (fun m ↦ ∏ i ∈ Finset.range j, (u m - q ^ i)) Filter.atTop
        (nhds (∏ i ∈ Finset.range j, ((0 : ℂ) - q ^ i))) :=
      hfin_prod _ _ _ fun i _ ↦ hu_lim.sub tendsto_const_nhds
    have hval : (∏ i ∈ Finset.range j, ((0 : ℂ) - q ^ i)) ^ 2 * (a * q) ^ j =
        a ^ j * q ^ (j ^ 2) := by
      rw [prod_neg_pow_eq, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul,
        ← pow_mul, mul_pow, mul_comm (j.choose 2) 2]
      calc
        q ^ (2 * j.choose 2) * (a ^ j * q ^ j) = a ^ j * (q ^ (2 * j.choose 2) * q ^ j) := by ring
        _ = a ^ j * q ^ (2 * j.choose 2 + j) := by rw [← pow_add]
        _ = a ^ j * q ^ (j ^ 2) := by rw [two_mul_choose_two_add]
    rw [← hval]
    exact (hp.pow 2).mul tendsto_const_nhds
  have hpoch_u : ∀ k : ℕ,
      Filter.Tendsto (fun m ↦ qPochhammer (a * q * u m) q k) Filter.atTop (nhds 1) := by
    intro k
    have h1 : Filter.Tendsto (fun m ↦ a * q * u m) Filter.atTop (nhds (a * q * 0)) :=
      tendsto_const_nhds.mul hu_lim
    rw [mul_zero] at h1
    simpa only [Function.comp_def, qPochhammer_zero_left] using
      ((continuous_qPochhammer q k).tendsto 0).comp h1
  have hpoch_u2 : ∀ k : ℕ,
      Filter.Tendsto (fun m ↦ qPochhammer (a * q * u m ^ 2) q k) Filter.atTop (nhds 1) := by
    intro k
    have h1 : Filter.Tendsto (fun m ↦ a * q * u m ^ 2) Filter.atTop (nhds (a * q * (0 : ℂ) ^ 2)) :=
      tendsto_const_nhds.mul (hu_lim.pow 2)
    rw [zero_pow (by norm_num), mul_zero] at h1
    simpa only [Function.comp_def, qPochhammer_zero_left] using
      ((continuous_qPochhammer q k).tendsto 0).comp h1
  have hnorm_small : ∀ᶠ m in Filter.atTop, ‖a * q * u m‖ < 1 := by
    have h0 : Filter.Tendsto (fun m ↦ ‖a * q * u m‖) Filter.atTop (nhds (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun m ↦ a * q * u m) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hu_lim
      simpa only [norm_zero] using h1.norm
    exact h0.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Set.Iio 1 by norm_num))
  have hev_eq : ∀ᶠ m in Filter.atTop,
      baileyBeta' a q (u m)⁻¹ (u m)⁻¹ β N =
        ∑ r ∈ Finset.range (N + 1),
          baileyAlpha' a q (u m)⁻¹ (u m)⁻¹ α r /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
    filter_upwards [hnorm_small] with m hm
    have hinv_ne : (u m)⁻¹ ≠ 0 := inv_ne_zero (hu_ne m)
    have hden : ∀ n : ℕ, qPochhammer (a * q / (u m)⁻¹) q n ≠ 0 := by
      intro n
      rw [div_inv_eq_mul]
      apply qPochhammer_ne_zero
      intro i _ h1
      have hlt : ‖a * q * u m * q ^ i‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc
          ‖a * q * u m‖ * ‖q‖ ^ i ≤ ‖a * q * u m‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq1.le) (norm_nonneg _)
          _ < 1 := by linarith
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    exact baileyLemma hq0 hq1 ha0 ha hinv_ne hinv_ne hden hden hbp N
  have hL_rew : ∀ m : ℕ, baileyBeta' a q (u m)⁻¹ (u m)⁻¹ β N =
      ∑ j ∈ Finset.range (N + 1),
        (((∏ i ∈ Finset.range j, (u m - q ^ i)) ^ 2 * (a * q) ^ j) *
          qPochhammer (a * q * u m ^ 2) q (N - j) /
          (qPochhammer q q (N - j) * (qPochhammer (a * q * u m) q N) ^ 2)) * β j := by
    intro m
    simp only [baileyBeta', qPochhammerList_cons, qPochhammerList_nil, mul_one]
    apply Finset.sum_congr rfl
    intro j _
    have hdiv1 : a * q / (u m)⁻¹ = a * q * u m := div_inv_eq_mul _ _
    have hdiv2 : a * q / ((u m)⁻¹ * (u m)⁻¹) = a * q * u m ^ 2 := by
      rw [← mul_inv, div_inv_eq_mul, sq]
    rw [hdiv1, hdiv2]
    have hfac : qPochhammer (u m)⁻¹ q j * qPochhammer (u m)⁻¹ q j * (a * q * u m ^ 2) ^ j =
        (∏ i ∈ Finset.range j, (u m - q ^ i)) ^ 2 * (a * q) ^ j := by
      rw [← qPochhammer_inv_mul_pow (u m) q (hu_ne m) j, mul_pow, ← pow_mul, mul_comm 2 j,
        pow_mul, mul_pow]
      ring
    rw [sq (qPochhammer (a * q * u m) q N)]
    calc
      qPochhammer (u m)⁻¹ q j * qPochhammer (u m)⁻¹ q j *
          qPochhammer (a * q * u m ^ 2) q (N - j) /
          (qPochhammer q q (N - j) * (qPochhammer (a * q * u m) q N *
            qPochhammer (a * q * u m) q N)) * (a * q * u m ^ 2) ^ j * β j
        = (qPochhammer (u m)⁻¹ q j * qPochhammer (u m)⁻¹ q j * (a * q * u m ^ 2) ^ j) *
            qPochhammer (a * q * u m ^ 2) q (N - j) /
            (qPochhammer q q (N - j) * (qPochhammer (a * q * u m) q N *
              qPochhammer (a * q * u m) q N)) * β j := by ring
      _ = _ := by rw [hfac]
  have hR_rew : ∀ m : ℕ, ∀ r : ℕ, baileyAlpha' a q (u m)⁻¹ (u m)⁻¹ α r =
      ((∏ i ∈ Finset.range r, (u m - q ^ i)) ^ 2 * (a * q) ^ r /
        (qPochhammer (a * q * u m) q r) ^ 2) * α r := by
    intro m r
    simp only [baileyAlpha', qPochhammerList_cons, qPochhammerList_nil, mul_one]
    have hdiv1 : a * q / (u m)⁻¹ = a * q * u m := div_inv_eq_mul _ _
    have hdiv2 : a * q / ((u m)⁻¹ * (u m)⁻¹) = a * q * u m ^ 2 := by
      rw [← mul_inv, div_inv_eq_mul, sq]
    rw [hdiv1, hdiv2]
    have hfac : qPochhammer (u m)⁻¹ q r * qPochhammer (u m)⁻¹ q r * (a * q * u m ^ 2) ^ r =
        (∏ i ∈ Finset.range r, (u m - q ^ i)) ^ 2 * (a * q) ^ r := by
      rw [← qPochhammer_inv_mul_pow (u m) q (hu_ne m) r, mul_pow, ← pow_mul, mul_comm 2 r,
        pow_mul, mul_pow]
      ring
    rw [sq (qPochhammer (a * q * u m) q r)]
    calc
      qPochhammer (u m)⁻¹ q r * qPochhammer (u m)⁻¹ q r /
          (qPochhammer (a * q * u m) q r * qPochhammer (a * q * u m) q r) *
          (a * q * u m ^ 2) ^ r * α r
        = (qPochhammer (u m)⁻¹ q r * qPochhammer (u m)⁻¹ q r * (a * q * u m ^ 2) ^ r) /
            (qPochhammer (a * q * u m) q r * qPochhammer (a * q * u m) q r) * α r := by ring
      _ = _ := by rw [hfac]
  have hlim_L : Filter.Tendsto (fun m ↦ baileyBeta' a q (u m)⁻¹ (u m)⁻¹ β N) Filter.atTop
      (nhds (∑ j ∈ Finset.range (N + 1),
        (a ^ j * q ^ (j ^ 2) / qPochhammer q q (N - j)) * β j)) := by
    simp_rw [hL_rew]
    refine hfin_sum _ _ _ fun j _ ↦ ?_
    have hnum := (hprod_lim j).mul (hpoch_u2 (N - j))
    have hden := (tendsto_const_nhds (x := qPochhammer q q (N - j))).mul ((hpoch_u N).pow 2)
    have hden_ne : qPochhammer q q (N - j) * (1 : ℂ) ^ 2 ≠ 0 := by
      rw [one_pow, mul_one]; exact qPochhammer_self_ne_zero hq1 (N - j)
    have hq := (hnum.div hden hden_ne).mul (tendsto_const_nhds (x := β j))
    simpa only [Pi.div_apply, mul_one, one_pow] using hq
  have hlim_R : Filter.Tendsto
      (fun m ↦ ∑ r ∈ Finset.range (N + 1),
        baileyAlpha' a q (u m)⁻¹ (u m)⁻¹ α r /
          (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)))
      Filter.atTop
      (nhds (∑ r ∈ Finset.range (N + 1),
        a ^ r * q ^ (r ^ 2) * α r /
          (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)))) := by
    refine hfin_sum _ _ _ fun r _ ↦ ?_
    simp_rw [hR_rew _ r]
    have hα := ((hprod_lim r).div ((hpoch_u r).pow 2) (by norm_num)).mul
      (tendsto_const_nhds (x := α r))
    have hq := hα.div_const (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))
    simpa only [Pi.div_apply, one_pow, div_one] using hq
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-! ### Row 8.5.7: The unit Bailey pair (`p7:prop:unit`) -/

/-- The `α`-sequence of the unit Bailey pair relative to `a` (`p7:prop:unit`). -/
noncomputable def unitAlpha (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) *
      ((1 - a * q ^ (2 * (n + 1))) * qPochhammer (a * q) q n / qPochhammer q q (n + 1))

/-- The `β`-sequence `δ_{n, 0}` of the unit Bailey pair (`p7:prop:unit`). -/
def unitBeta : ℕ → ℂ
  | 0 => 1
  | _ + 1 => 0

/-- **Proposition 8.5.7** (`p7:prop:unit`). For `q ≠ 0`, `‖q‖ < 1`, `a ≠ 0`, and
`a ∉ {q^{-k} : k ≥ 1}`, `(unitAlpha a q, unitBeta)` is a Bailey pair relative to `a`. -/
theorem unitBaileyPair {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1) :
    BaileyPair a q (unitAlpha a q) unitBeta := by
  rw [BaileyPair_alpha_of_beta hq0 hq1 ha0 ha]
  intro n
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, unitBeta, mul_one]
    cases n with
    | zero => simp [unitAlpha, baileyInvCoeff]
    | succ m =>
      simp only [unitAlpha, baileyInvCoeff, Nat.succ_ne_zero, false_and, ↓reduceIte,
        add_zero, Nat.add_sub_cancel]
      ring
  · intro j _ hj0
    cases j with
    | zero => exact absurd rfl hj0
    | succ _ => simp [unitBeta]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-! ### Helpers for Rows 8.6.2 and 8.6.1 (Jacobi triple product and Rogers–Ramanujan) -/

private theorem qPochhammerInf_zero_right (x : ℂ) : qPochhammerInf x 0 = 1 - x := by
  have h1 := tendsto_qPochhammer_qPochhammerInf x (show ‖(0 : ℂ)‖ < 1 by simp)
  have h2 : Filter.Tendsto (fun n ↦ qPochhammer x 0 n) Filter.atTop (nhds (1 - x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [qPochhammer_succ_left, mul_zero, qPochhammer_zero_left, mul_one]
  exact tendsto_nhds_unique h1 h2

private theorem int_two_mul_choose_two (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private theorem int_tri_props (n : ℤ) :
    0 ≤ n * (n - 1) / 2 ∧ 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmul : (m + m) * (m + m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
    exact ⟨by rcases le_or_gt m 0 with hm | hm <;> nlinarith, rfl⟩
  · have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
    exact ⟨by rcases lt_or_ge m 0 with hm | hm <;> nlinarith, rfl⟩

private theorem int_tri_toNat_nat (k : ℕ) :
    ((k : ℤ) * ((k : ℤ) - 1) / 2).toNat = k.choose 2 := by
  have h2 := int_two_mul_choose_two k
  have hdiv : (k : ℤ) * ((k : ℤ) - 1) / 2 = (k.choose 2 : ℤ) := by
    rw [← h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv, Int.toNat_natCast]

private theorem int_tri_toNat_neg (k : ℕ) :
    ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2).toNat = k.choose 2 + k := by
  have h2 := int_two_mul_choose_two k
  have hmul : (-(k : ℤ)) * (-(k : ℤ) - 1) = (2 : ℤ) * ((k.choose 2 + k : ℕ) : ℤ) := by
    push_cast; linarith
  have hdiv : (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 = ((k.choose 2 + k : ℕ) : ℤ) := by
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv, Int.toNat_natCast]

private theorem summable_norm_pow_choose_two_bailey {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := by
  obtain ⟨M, _, hb⟩ := qPochhammer_norm_bdd q hq
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((euler_two_summable_norm hq z).mul_left M)
  have hne : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq k
  have heq : ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k =
      ‖qPochhammer q q k‖ * ‖(q ^ (k.choose 2) / qPochhammer q q k) * z ^ k‖ := by
    rw [← norm_mul, show qPochhammer q q k * (q ^ (k.choose 2) / qPochhammer q q k * z ^ k) =
      q ^ (k.choose 2) * z ^ k by field_simp [hne], norm_mul, norm_pow, norm_pow]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

private theorem summable_jtp_norm {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖q‖ ^ ((n * (n - 1) / 2).toNat) * ‖z‖ ^ n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [int_tri_toNat_nat, zpow_natCast] using summable_norm_pow_choose_two_bailey hq z
  · have h : (fun k : ℕ ↦ ‖q‖ ^ ((-(k : ℤ) * (-(k : ℤ) - 1) / 2).toNat) * ‖z‖ ^ (-(k : ℤ))) =
        fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖q / z‖ ^ k := by
      ext k
      rw [int_tri_toNat_neg, pow_add, zpow_neg, zpow_natCast, norm_div, div_pow, div_eq_mul_inv]
      ring
    rw [h]
    exact summable_norm_pow_choose_two_bailey hq (q / z)

/-- Finite bilateral form of Jacobi's triple product derived from `qBinomialTheorem_terminating`. -/
private theorem jacobiTripleProduct_finite {q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz : z ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (qPochhammer q q (2 * N) /
        (qPochhammer q q (N + n).toNat * qPochhammer q q (N - n).toNat)) *
        ((-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n) =
      qPochhammer z q N * qPochhammer (q / z) q N := by
  have hqb := qBinomialTheorem_terminating hq0 hq1 (2 * N) (z * q ^ N)
  set C : ℂ := (-1 : ℂ) ^ N * z ^ N * q ^ (-((N.choose 2 + N : ℕ) : ℤ))
  have hC0 : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero N hz))
      (zpow_ne_zero _ hq0)
  have hRHS : qPochhammer (z * q ^ N * q ^ (-((2 * N : ℕ) : ℤ))) q (2 * N) =
      C * (qPochhammer z q N * qPochhammer (q / z) q N) := by
    have harg : z * q ^ N * q ^ (-((2 * N : ℕ) : ℤ)) = z * q ^ (-(N : ℤ)) := by
      rw [mul_assoc, ← zpow_natCast q N, ← zpow_add₀ hq0]
      congr 2; push_cast; ring
    rw [harg]
    have hsplit := qPochhammer_split (z * q ^ (-(N : ℤ))) q (show N ≤ 2 * N by omega)
    have hsub : 2 * N - N = N := by omega
    have harg2 : z * q ^ (-(N : ℤ)) * q ^ N = z := by
      rw [mul_assoc, ← zpow_natCast q N, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
    rw [hsub, harg2] at hsplit
    rw [hsplit]
    have hrefl : qPochhammer (z * q ^ (-(N : ℤ))) q N = C * qPochhammer (q / z) q N := by
      unfold qPochhammer
      rw [← Finset.prod_range_reflect (fun m ↦ 1 - z * q ^ (-(N : ℤ)) * q ^ m) N]
      have hterm : ∀ m ∈ Finset.range N,
          1 - z * q ^ (-(N : ℤ)) * q ^ (N - 1 - m) =
            (-z * q ^ (-((m + 1 : ℕ) : ℤ))) * (1 - (q / z) * q ^ m) := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have hpow1 : q ^ (-(N : ℤ)) * q ^ (N - 1 - m) = q ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast q (N - 1 - m), ← zpow_add₀ hq0]
          congr 1; omega
        have hpow2 : q ^ (-((m + 1 : ℕ) : ℤ)) * (q * q ^ m) = 1 := by
          rw [← pow_succ', ← zpow_natCast q (m + 1), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
        rw [mul_assoc z, hpow1]
        calc
          1 - z * q ^ (-((m + 1 : ℕ) : ℤ))
            = -z * q ^ (-((m + 1 : ℕ) : ℤ)) + q ^ (-((m + 1 : ℕ) : ℤ)) * (q * q ^ m) := by
              rw [hpow2]; ring
          _ = (-z * q ^ (-((m + 1 : ℕ) : ℤ))) * (1 - (q / z) * q ^ m) := by
              field_simp [hz]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hneg : (-z) ^ N = (-1 : ℂ) ^ N * z ^ N := by rw [← mul_pow, neg_one_mul]
      have hqprod : ∏ m ∈ Finset.range N, q ^ (-((m + 1 : ℕ) : ℤ)) =
          q ^ (-((N.choose 2 + N : ℕ) : ℤ)) := by
        clear hqb hsplit hterm harg harg2 hsub C hC0 hneg
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq0]
          congr 1
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
          push_cast; ring
      rw [hneg, hqprod]
    rw [hrefl]; ring
  have hLHS :
      ∑ k ∈ Finset.range (2 * N + 1),
        (qPochhammer (q ^ (-((2 * N : ℕ) : ℤ))) q k / qPochhammer q q k) * (z * q ^ N) ^ k =
      C * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (qPochhammer q q (2 * N) /
          (qPochhammer q q (N + n).toNat * qPochhammer q q (N - n).toNat)) *
          ((-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k ↦ (k : ℤ) - (N : ℤ)) (fun n ↦ (N + n).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro k hk; simp only [Finset.mem_range] at hk; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro k hk
      have hk2N : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set n : ℤ := (k : ℤ) - (N : ℤ)
      have hNn1 : ((N : ℤ) + n).toNat = k := by omega
      have hNn2 : ((N : ℤ) - n).toNat = 2 * N - k := by omega
      rw [hNn1, hNn2]
      rw [qPochhammer_neg hq0 hk2N (qPochhammer_self_ne_zero hq1 _)]
      have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ n = (-1 : ℂ) ^ k := by
        rw [← zpow_natCast (-1 : ℂ) N, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (N : ℤ) + n = (k : ℤ) by omega, zpow_natCast]
      have hzpow : z ^ N * z ^ n = z ^ k := by
        rw [← zpow_natCast z N, ← zpow_add₀ hz, show (N : ℤ) + n = (k : ℤ) by omega, zpow_natCast]
      have hqexp : q ^ (-((N.choose 2 + N : ℕ) : ℤ)) * q ^ ((n * (n - 1) / 2).toNat) =
          q ^ ((k.choose 2 : ℤ) - ((2 * N : ℕ) * (k : ℕ) : ℤ)) * (q ^ N) ^ k := by
        have htri := int_tri_props n
        have htri_toNat : ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) / 2 :=
          Int.toNat_of_nonneg htri.1
        have h2k := int_two_mul_choose_two k
        have h2N := int_two_mul_choose_two N
        have hexp_eq :
            -((N.choose 2 + N : ℕ) : ℤ) + ((n * (n - 1) / 2).toNat : ℤ) =
            ((k.choose 2 : ℤ) - ((2 * N : ℕ) * (k : ℕ) : ℤ)) + ((N * k : ℕ) : ℤ) := by
          rw [htri_toNat]
          have h2eq : (2 : ℤ) * (-((N.choose 2 + N : ℕ) : ℤ) + n * (n - 1) / 2) =
              (2 : ℤ) * (((k.choose 2 : ℤ) - ((2 * N : ℕ) * (k : ℕ) : ℤ)) + ((N * k : ℕ) : ℤ)) := by
            have h2tri : (2 : ℤ) * (n * (n - 1) / 2) = n * (n - 1) := htri.2
            have hn_def : n = (k : ℤ) - (N : ℤ) := rfl
            push_cast
            nlinarith
          omega
        rw [← zpow_natCast q ((n * (n - 1) / 2).toNat), ← zpow_add₀ hq0, ← pow_mul,
          ← zpow_natCast q (N * k), ← zpow_add₀ hq0, hexp_eq]
      rw [mul_pow]
      dsimp only [C]
      have hq1_ne : qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero hq1 k
      have hq2_ne : qPochhammer q q (2 * N - k) ≠ 0 := qPochhammer_self_ne_zero hq1 (2 * N - k)
      calc
        qPochhammer q q (2 * N) / qPochhammer q q (2 * N - k) * (-1 : ℂ) ^ k *
            q ^ ((k.choose 2 : ℤ) - ((2 * N : ℕ) * (k : ℕ) : ℤ)) / qPochhammer q q k *
            (z ^ k * (q ^ N) ^ k)
          = (qPochhammer q q (2 * N) / (qPochhammer q q k * qPochhammer q q (2 * N - k))) *
              ((-1 : ℂ) ^ k * z ^ k *
                (q ^ ((k.choose 2 : ℤ) - ((2 * N : ℕ) * (k : ℕ) : ℤ)) * (q ^ N) ^ k)) := by
              field_simp [hq1_ne, hq2_ne]
        _ = (qPochhammer q q (2 * N) / (qPochhammer q q k * qPochhammer q q (2 * N - k))) *
              (((-1 : ℂ) ^ N * (-1 : ℂ) ^ n) * (z ^ N * z ^ n) *
                (q ^ (-((N.choose 2 + N : ℕ) : ℤ)) * q ^ ((n * (n - 1) / 2).toNat))) := by
              rw [hsign, hzpow, hqexp]
        _ = (-1 : ℂ) ^ N * z ^ N * q ^ (-((N.choose 2 + N : ℕ) : ℤ)) *
              (qPochhammer q q (2 * N) / (qPochhammer q q k * qPochhammer q q (2 * N - k)) *
                ((-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n)) := by ring
  rw [hLHS, hRHS] at hqb
  exact mul_left_cancel₀ hC0 hqb

/-- Self-contained proof of Jacobi's triple product (`p7:thm:jtp`), placed here so both
`rogersRamanujan` (row `8.6.1`) and `jacobiTripleProduct` (row `8.6.2`) can invoke it. -/
private theorem jacobiTripleProduct_aux {q z : ℂ} (hz : z ≠ 0) (hq : ‖q‖ < 1) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n =
      qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_div, qPochhammerInf_zero_right, qPochhammerInf_zero_right,
      sub_zero, mul_one, mul_one]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · simp only [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      norm_num
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : 0 < (n * (n - 1) / 2).toNat := by
        have htri := int_tri_props n
        have hgt : 0 < n * (n - 1) := by
          rcases lt_or_gt_of_ne hn.1 with hlt | hgt
          · nlinarith
          · have : 2 ≤ n := by omega
            nlinarith
        omega
      rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · let F : ℕ → ℤ → ℂ := fun N n ↦
      if |n| ≤ (N : ℤ) then
        (qPochhammer q q (2 * N) /
          (qPochhammer q q (N + n).toNat * qPochhammer q q (N - n).toNat)) *
          ((-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n)
      else 0
    have hF_sum : ∀ N : ℕ, ∑' n : ℤ, F N n = qPochhammer z q N * qPochhammer (q / z) q N := by
      intro N
      rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
      · rw [← jacobiTripleProduct_finite hq0 hq hz N]
        apply Finset.sum_congr rfl
        intro n hn
        have habs : |n| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
        simp only [F, habs, ↓reduceIte]
      · intro n hn
        have habs : ¬ |n| ≤ (N : ℤ) := by
          rw [abs_le]
          exact fun h ↦ hn (Finset.mem_Icc.mpr h)
        simp only [F, habs, ↓reduceIte]
    have hqinf_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    obtain ⟨M₁, hM₁, hb₁⟩ := qPochhammer_norm_bdd q hq
    obtain ⟨M₂, hM₂, hb₂⟩ := qPochhammer_self_inv_norm_bdd hq
    have hbound : ∀ N n, ‖F N n‖ ≤
        (M₁ * M₂ * M₂) * (‖q‖ ^ ((n * (n - 1) / 2).toNat) * ‖z‖ ^ n) := by
      intro N n
      dsimp only [F]
      split_ifs with h
      · rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_zpow, norm_neg, norm_one,
          one_zpow, one_mul, norm_pow, norm_zpow]
        have hrat : ‖qPochhammer q q (2 * N)‖ /
            (‖qPochhammer q q (N + n).toNat‖ * ‖qPochhammer q q (N - n).toNat‖) ≤
            M₁ * M₂ * M₂ := by
          rw [div_eq_mul_inv, mul_inv, ← norm_inv, ← norm_inv]
          calc
            ‖qPochhammer q q (2 * N)‖ *
                (‖(qPochhammer q q (N + n).toNat)⁻¹‖ * ‖(qPochhammer q q (N - n).toNat)⁻¹‖)
              ≤ M₁ * (M₂ * M₂) :=
                mul_le_mul (hb₁ _) (mul_le_mul (hb₂ _) (hb₂ _) (norm_nonneg _) hM₂.le)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM₁.le
            _ = M₁ * M₂ * M₂ := by ring
        exact mul_le_mul_of_nonneg_right hrat (by positivity)
      · rw [norm_zero]
        positivity
    have hlim_pt : ∀ n : ℤ, Filter.Tendsto (fun N ↦ F N n) Filter.atTop
        (nhds ((qPochhammerInf q q)⁻¹ *
          ((-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n))) := by
      intro n
      have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
      have hadd : Filter.Tendsto (fun N : ℕ ↦ ((N : ℤ) + n).toNat) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + n.natAbs, fun N hN ↦ by omega⟩
      have hsub : Filter.Tendsto (fun N : ℕ ↦ ((N : ℤ) - n).toNat) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + n.natAbs, fun N hN ↦ by omega⟩
      have h1 := (tendsto_qPochhammer_qPochhammerInf q hq).comp h2N
      have h2 := (tendsto_qPochhammer_qPochhammerInf q hq).comp hadd
      have h3 := (tendsto_qPochhammer_qPochhammerInf q hq).comp hsub
      have hrat : Filter.Tendsto
          (fun N : ℕ ↦ qPochhammer q q (2 * N) /
            (qPochhammer q q (N + n).toNat * qPochhammer q q (N - n).toNat))
          Filter.atTop (nhds (qPochhammerInf q q / (qPochhammerInf q q * qPochhammerInf q q))) :=
        h1.div (h2.mul h3) (mul_ne_zero hqinf_ne hqinf_ne)
      have hval : qPochhammerInf q q / (qPochhammerInf q q * qPochhammerInf q q) =
          (qPochhammerInf q q)⁻¹ := by field_simp [hqinf_ne]
      rw [hval] at hrat
      have hmul := hrat.mul (tendsto_const_nhds (x :=
        (-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n))
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
      have habs : |n| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      simp only [F, habs, ↓reduceIte]
    have hdom := tendsto_tsum_of_dominated_convergence
      ((summable_jtp_norm (z := z) hq).mul_left (M₁ * M₂ * M₂)) hlim_pt
      (Filter.Eventually.of_forall hbound)
    have hRHS_lim : Filter.Tendsto (fun N ↦ ∑' n : ℤ, F N n) Filter.atTop
        (nhds (qPochhammerInf z q * qPochhammerInf (q / z) q)) := by
      simp_rw [hF_sum]
      exact (tendsto_qPochhammer_qPochhammerInf z hq).mul
        (tendsto_qPochhammer_qPochhammerInf (q / z) hq)
    have heq := tendsto_nhds_unique hdom hRHS_lim
    rw [tsum_mul_left] at heq
    calc
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n
        = ((qPochhammerInf q q)⁻¹ *
            ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n) *
            qPochhammerInf q q := by field_simp [hqinf_ne]
      _ = qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q := by rw [heq]

/-! ### Row 8.6.1: Rogers–Ramanujan identities (`p7:thm:rr`) -/

private theorem qPochhammerInf_succ_left (x q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInf x q = (1 - x) * qPochhammerInf (x * q) q := by
  have h1 := tendsto_qPochhammer_qPochhammerInf x hq
  have h2 : Filter.Tendsto (fun n : ℕ ↦ qPochhammer x q (n + 1)) Filter.atTop
      (nhds (qPochhammerInf x q)) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun n : ℕ ↦ (1 - x) * qPochhammer (x * q) q n) Filter.atTop
      (nhds ((1 - x) * qPochhammerInf (x * q) q)) :=
    (tendsto_const_nhds (x := 1 - x)).mul (tendsto_qPochhammer_qPochhammerInf (x * q) hq)
  simp_rw [qPochhammer_succ_left] at h2
  exact tendsto_nhds_unique h2 h3

private theorem qPochhammerInf_split5 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5) := by
  have hfin : ∀ N : ℕ, qPochhammer q q (5 * N) =
      qPochhammer q (q ^ 5) N * qPochhammer (q ^ 2) (q ^ 5) N *
        qPochhammer (q ^ 3) (q ^ 5) N * qPochhammer (q ^ 4) (q ^ 5) N *
        qPochhammer (q ^ 5) (q ^ 5) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h5 : 5 * (N + 1) = ((((5 * N + 1) + 1) + 1) + 1) + 1 := by omega
      rw [h5, qPochhammer_succ_right, qPochhammer_succ_right, qPochhammer_succ_right,
        qPochhammer_succ_right, qPochhammer_succ_right, ih,
        qPochhammer_succ_right, qPochhammer_succ_right, qPochhammer_succ_right,
        qPochhammer_succ_right, qPochhammer_succ_right]
      have hp0 : q * q ^ (5 * N) = q * (q ^ 5) ^ N := by rw [← pow_mul]
      have hp1 : q * q ^ (5 * N + 1) = q ^ 2 * (q ^ 5) ^ N := by
        rw [← pow_mul, pow_succ]; ring
      have hp2 : q * q ^ (5 * N + 1 + 1) = q ^ 3 * (q ^ 5) ^ N := by
        rw [← pow_mul, pow_succ, pow_succ]; ring
      have hp3 : q * q ^ (5 * N + 1 + 1 + 1) = q ^ 4 * (q ^ 5) ^ N := by
        rw [← pow_mul, pow_succ, pow_succ, pow_succ]; ring
      have hp4 : q * q ^ (5 * N + 1 + 1 + 1 + 1) = q ^ 5 * (q ^ 5) ^ N := by
        rw [← pow_mul, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      rw [hp0, hp1, hp2, hp3, hp4]
      ring
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hL : Filter.Tendsto (fun N : ℕ ↦ qPochhammer q q (5 * N)) Filter.atTop
      (nhds (qPochhammerInf q q)) :=
    (tendsto_qPochhammer_qPochhammerInf q hq).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩)
  have hR : Filter.Tendsto (fun N : ℕ ↦
        qPochhammer q (q ^ 5) N * qPochhammer (q ^ 2) (q ^ 5) N *
          qPochhammer (q ^ 3) (q ^ 5) N * qPochhammer (q ^ 4) (q ^ 5) N *
          qPochhammer (q ^ 5) (q ^ 5) N)
      Filter.atTop
      (nhds (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5))) :=
    ((((tendsto_qPochhammer_qPochhammerInf q hq5).mul
      (tendsto_qPochhammer_qPochhammerInf (q ^ 2) hq5)).mul
      (tendsto_qPochhammer_qPochhammerInf (q ^ 3) hq5)).mul
      (tendsto_qPochhammer_qPochhammerInf (q ^ 4) hq5)).mul
      (tendsto_qPochhammer_qPochhammerInf (q ^ 5) hq5)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

/-- Double application of `baileyLemma_limit` to `unitBaileyPair`, passed to `N → ∞`. -/
private theorem rogersRamanujan_bailey_limit {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hα_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖unitAlpha a q r‖ ≤ C * ‖q‖ ^ (r.choose 2)) :
    ∑' j : ℕ, a ^ j * q ^ (j ^ 2) / qPochhammer q q j =
      (1 / qPochhammerInf (a * q) q) *
        ∑' r : ℕ, a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r := by
  have hbp0 := unitBaileyPair hq0 hq1 ha0 ha
  have hbp1 := baileyLemma_limit hq0 hq1 ha0 ha hbp0
  have hbp2 := baileyLemma_limit hq0 hq1 ha0 ha hbp1
  have hβ1 : ∀ j : ℕ,
      (∑ k ∈ Finset.range (j + 1),
        (a ^ k * q ^ (k ^ 2) / qPochhammer q q (j - k)) * unitBeta k) =
      1 / qPochhammer q q j := by
    intro j
    rw [Finset.sum_eq_single 0]
    · simp [unitBeta]
    · intro k _ hk0
      cases k with
      | zero => exact absurd rfl hk0
      | succ _ => simp [unitBeta]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  have hpairN : ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1),
        (a ^ j * q ^ (j ^ 2) / qPochhammer q q j) / qPochhammer q q (N - j) =
      ∑ r ∈ Finset.range (N + 1),
        (a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) /
          (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
    intro N
    have hN := hbp2 N
    have hL : (∑ j ∈ Finset.range (N + 1),
          (a ^ j * q ^ (j ^ 2) / qPochhammer q q (N - j)) *
            ∑ k ∈ Finset.range (j + 1),
              (a ^ k * q ^ (k ^ 2) / qPochhammer q q (j - k)) * unitBeta k) =
        ∑ j ∈ Finset.range (N + 1),
          (a ^ j * q ^ (j ^ 2) / qPochhammer q q j) / qPochhammer q q (N - j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hβ1 j]; ring
    have hR : (∑ r ∈ Finset.range (N + 1),
          (a ^ r * q ^ (r ^ 2) * (a ^ r * q ^ (r ^ 2) * unitAlpha a q r)) /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))) =
        ∑ r ∈ Finset.range (N + 1),
          (a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
      apply Finset.sum_congr rfl
      intro r _
      have ha2 : a ^ r * a ^ r = a ^ (2 * r) := by rw [← pow_add, two_mul]
      have hq2 : q ^ (r ^ 2) * q ^ (r ^ 2) = q ^ (2 * r ^ 2) := by rw [← pow_add, two_mul]
      calc
        a ^ r * q ^ (r ^ 2) * (a ^ r * q ^ (r ^ 2) * unitAlpha a q r) /
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))
          = (a ^ r * a ^ r) * (q ^ (r ^ 2) * q ^ (r ^ 2)) * unitAlpha a q r /
              (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by ring
        _ = _ := by rw [ha2, hq2]
    dsimp only at hN
    rw [hL, hR] at hN
    exact hN
  have hqinf_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have haq_ne_one : ∀ k : ℕ, (a * q) * q ^ k ≠ 1 := by
    intro k; rw [mul_assoc, ← pow_succ']; exact ha k
  have haqinf_ne : qPochhammerInf (a * q) q ≠ 0 := qPochhammerInf_ne_zero hq1 haq_ne_one
  obtain ⟨M₂, hM₂, hb₂⟩ := qPochhammer_self_inv_norm_bdd hq1
  obtain ⟨M₃, hM₃, hb₃⟩ := qPochhammer_inv_norm_bdd hq1 haq_ne_one
  obtain ⟨C, hC, hαC⟩ := hα_bdd
  -- Dominated convergence on the LHS
  let L : ℕ → ℕ → ℂ := fun N j ↦
    if j ≤ N then (a ^ j * q ^ (j ^ 2) / qPochhammer q q j) / qPochhammer q q (N - j) else 0
  have hL_tsum : ∀ N : ℕ, ∑' j : ℕ, L N j =
      ∑ j ∈ Finset.range (N + 1),
        (a ^ j * q ^ (j ^ 2) / qPochhammer q q j) / qPochhammer q q (N - j) := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [L, hjN, ↓reduceIte]
    · intro j hj
      have hjN : ¬ j ≤ N := by simp only [Finset.mem_range, not_lt] at hj; omega
      simp only [L, hjN, ↓reduceIte]
  have hL_pt : ∀ j : ℕ, Filter.Tendsto (fun N ↦ L N j) Filter.atTop
      (nhds ((a ^ j * q ^ (j ^ 2) / qPochhammer q q j) / qPochhammerInf q q)) := by
    intro j
    have hsub : Filter.Tendsto (fun N : ℕ ↦ N - j) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun N hN ↦ by omega⟩
    have hden := (tendsto_qPochhammer_qPochhammerInf q hq1).comp hsub
    have hlim := (tendsto_const_nhds (x := a ^ j * q ^ (j ^ 2) / qPochhammer q q j)).div
      hden hqinf_ne
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j] with N hN
    simp only [L, hN, ↓reduceIte, Pi.div_apply, Function.comp_def]
  have hL_bound : ∀ N j, ‖L N j‖ ≤ (M₂ * M₂) * (‖q‖ ^ (j.choose 2) * ‖a‖ ^ j) := by
    intro N j
    dsimp only [L]
    split_ifs with h
    · rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hpow_le : ‖q‖ ^ (j ^ 2) ≤ ‖q‖ ^ (j.choose 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le
          (by have := two_mul_choose_two_add j; omega)
      calc
        ‖a‖ ^ j * ‖q‖ ^ (j ^ 2) * ‖(qPochhammer q q j)⁻¹‖ * ‖(qPochhammer q q (N - j))⁻¹‖
          = (‖(qPochhammer q q j)⁻¹‖ * ‖(qPochhammer q q (N - j))⁻¹‖) *
              (‖q‖ ^ (j ^ 2) * ‖a‖ ^ j) := by ring
        _ ≤ (M₂ * M₂) * (‖q‖ ^ (j.choose 2) * ‖a‖ ^ j) :=
            mul_le_mul (mul_le_mul (hb₂ j) (hb₂ (N - j)) (norm_nonneg _) hM₂.le)
              (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (norm_nonneg a) j))
              (by positivity) (by positivity)
    · rw [norm_zero]; positivity
  have hdom_L := tendsto_tsum_of_dominated_convergence
    ((summable_norm_pow_choose_two_bailey hq1 a).mul_left (M₂ * M₂)) hL_pt
    (Filter.Eventually.of_forall hL_bound)
  -- Dominated convergence on the RHS
  let R : ℕ → ℕ → ℂ := fun N r ↦
    if r ≤ N then
      (a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) /
        (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r))
    else 0
  have hR_tsum : ∀ N : ℕ, ∑' r : ℕ, R N r =
      ∑ r ∈ Finset.range (N + 1),
        (a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) /
          (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [R, hrN, ↓reduceIte]
    · intro r hr
      have hrN : ¬ r ≤ N := by simp only [Finset.mem_range, not_lt] at hr; omega
      simp only [R, hrN, ↓reduceIte]
  have hR_pt : ∀ r : ℕ, Filter.Tendsto (fun N ↦ R N r) Filter.atTop
      (nhds ((a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) /
        (qPochhammerInf q q * qPochhammerInf (a * q) q))) := by
    intro r
    have hsub : Filter.Tendsto (fun N : ℕ ↦ N - r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + r, fun N hN ↦ by omega⟩
    have hadd : Filter.Tendsto (fun N : ℕ ↦ N + r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
    have hden := ((tendsto_qPochhammer_qPochhammerInf q hq1).comp hsub).mul
      ((tendsto_qPochhammer_qPochhammerInf (a * q) hq1).comp hadd)
    have hlim := (tendsto_const_nhds (x := a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r)).div
      hden (mul_ne_zero hqinf_ne haqinf_ne)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with N hN
    simp only [R, hN, ↓reduceIte, Pi.div_apply, Function.comp_def]
  have hR_bound : ∀ N r, ‖R N r‖ ≤ (M₂ * M₃ * C) * (‖q‖ ^ (r.choose 2) * ‖a ^ 2‖ ^ r) := by
    intro N r
    dsimp only [R]
    split_ifs with h
    · rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        pow_mul, norm_pow]
      have hq2_le : ‖q‖ ^ (2 * r ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      calc
        (‖a‖ ^ 2) ^ r * ‖q‖ ^ (2 * r ^ 2) * ‖unitAlpha a q r‖ *
            (‖(qPochhammer q q (N - r))⁻¹‖ * ‖(qPochhammer (a * q) q (N + r))⁻¹‖)
          ≤ (‖a‖ ^ 2) ^ r * 1 * (C * ‖q‖ ^ (r.choose 2)) * (M₂ * M₃) := by
              have h1 : (‖a‖ ^ 2) ^ r * ‖q‖ ^ (2 * r ^ 2) ≤ (‖a‖ ^ 2) ^ r * 1 :=
                mul_le_mul_of_nonneg_left hq2_le (by positivity)
              have h2 : (‖a‖ ^ 2) ^ r * ‖q‖ ^ (2 * r ^ 2) * ‖unitAlpha a q r‖ ≤
                  (‖a‖ ^ 2) ^ r * 1 * (C * ‖q‖ ^ (r.choose 2)) :=
                mul_le_mul h1 (hαC r) (norm_nonneg _) (by positivity)
              exact mul_le_mul h2 (mul_le_mul (hb₂ (N - r)) (hb₃ (N + r)) (norm_nonneg _) hM₂.le)
                (by positivity) (by positivity)
        _ = (M₂ * M₃ * C) * (‖q‖ ^ (r.choose 2) * (‖a‖ ^ 2) ^ r) := by ring
    · rw [norm_zero]; positivity
  have hdom_R := tendsto_tsum_of_dominated_convergence
    ((summable_norm_pow_choose_two_bailey hq1 (a ^ 2)).mul_left (M₂ * M₃ * C)) hR_pt
    (Filter.Eventually.of_forall hR_bound)
  have hseq_eq : (fun N ↦ ∑' j : ℕ, L N j) = (fun N ↦ ∑' r : ℕ, R N r) := by
    funext N; rw [hL_tsum N, hR_tsum N, hpairN N]
  rw [hseq_eq] at hdom_L
  have heq := tendsto_nhds_unique hdom_L hdom_R
  simp_rw [div_eq_mul_inv, tsum_mul_right] at heq
  have heq' :
      (∑' j : ℕ, a ^ j * q ^ (j ^ 2) * (qPochhammer q q j)⁻¹) * (qPochhammerInf q q)⁻¹ =
      ((1 / qPochhammerInf (a * q) q) *
        ∑' r : ℕ, a ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha a q r) *
        (qPochhammerInf q q)⁻¹ := by
    rw [heq, mul_inv]; ring
  have hcancel := mul_right_cancel₀ (inv_ne_zero hqinf_ne) heq'
  simpa only [div_eq_mul_inv] using hcancel

/-- **Theorem 8.6.1** (`p7:thm:rr`). The two Rogers–Ramanujan identities for `‖q‖ < 1`. -/
theorem rogersRamanujan {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) / qPochhammer q q n =
      1 / (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5))) ∧
    (∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer q q n =
      1 / (qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpow0 : ∀ k : ℕ, 0 < k → (0 : ℂ) ^ k = 0 := fun k hk ↦ zero_pow hk.ne'
    have hq5 : (0 : ℂ) ^ 5 = 0 := hpow0 5 (by norm_num)
    have hq2 : (0 : ℂ) ^ 2 = 0 := hpow0 2 (by norm_num)
    have hq3 : (0 : ℂ) ^ 3 = 0 := hpow0 3 (by norm_num)
    have hq4 : (0 : ℂ) ^ 4 = 0 := hpow0 4 (by norm_num)
    rw [hq5, hq2, hq3, hq4, qPochhammerInf_zero_right, sub_zero, mul_one, div_one]
    constructor
    · rw [tsum_eq_single 0]
      · simp
      · intro n hn
        rw [zero_pow (by positivity : n ^ 2 ≠ 0), zero_div]
    · rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have hpos : n ^ 2 + n ≠ 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          omega
        rw [zero_pow hpos, zero_div]
  · have hq5_norm : ‖q ^ 5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hqi_ne : ∀ i : ℕ, 1 ≤ i → qPochhammerInf (q ^ i) (q ^ 5) ≠ 0 := by
      intro i hi
      apply qPochhammerInf_ne_zero_of_norm_lt_one hq5_norm
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hq1_ne : qPochhammerInf q (q ^ 5) ≠ 0 := by simpa only [pow_one] using hqi_ne 1 (by omega)
    have hq2_ne : qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 := hqi_ne 2 (by omega)
    have hq3_ne : qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 := hqi_ne 3 (by omega)
    have hq4_ne : qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 := hqi_ne 4 (by omega)
    have hq5_ne : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 := hqi_ne 5 (by omega)
    have hqinf_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hneg1 : ∀ k : ℕ, (-1 : ℂ) ^ (-((k : ℕ) : ℤ)) = (-1 : ℂ) ^ k := by
      intro k
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    constructor
    · -- First Rogers–Ramanujan identity (`a = 1`)
      have ha1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
        intro k h
        rw [one_mul] at h
        have hn : ‖q‖ ^ (k + 1) = 1 := by rw [← norm_pow, h, norm_one]
        have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
        linarith
      have hα1 : ∀ m : ℕ, unitAlpha 1 q (m + 1) =
          (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1).choose 2) * (1 + q ^ (m + 1)) := by
        intro m
        simp only [unitAlpha, one_mul]
        have hfac : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
          rw [qPochhammer_succ_right, ← pow_succ']
        have h1m : 1 - q ^ (m + 1) ≠ 0 := by
          intro h
          have h1 := ha1 m
          rw [one_mul] at h1
          exact h1 (sub_eq_zero.mp h).symm
        have hpm : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq m
        have hsq : 1 - q ^ (2 * (m + 1)) = (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) := by
          rw [two_mul, pow_add]; ring
        rw [hfac, hsq]
        field_simp [hpm, h1m]
      have hα1_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖unitAlpha 1 q r‖ ≤ C * ‖q‖ ^ (r.choose 2) := by
        refine ⟨2, by norm_num, fun r ↦ ?_⟩
        cases r with
        | zero => simp [unitAlpha]
        | succ m =>
          rw [hα1 m, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
          have hle : ‖(1 : ℂ) + q ^ (m + 1)‖ ≤ 2 := by
            calc
              ‖(1 : ℂ) + q ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (m + 1)‖ := norm_add_le _ _
              _ = 1 + ‖q‖ ^ (m + 1) := by rw [norm_one, norm_pow]
              _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
              _ = 2 := by norm_num
          calc
            ‖q‖ ^ (m + 1).choose 2 * ‖(1 : ℂ) + q ^ (m + 1)‖
              ≤ ‖q‖ ^ (m + 1).choose 2 * 2 :=
                mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg q) _)
            _ = 2 * ‖q‖ ^ (m + 1).choose 2 := by ring
      have hbl := rogersRamanujan_bailey_limit hq0 hq (one_ne_zero) ha1 hα1_bdd
      simp only [one_pow, one_mul] at hbl
      rw [hbl]
      let g : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (q ^ 5) ^ ((n * (n - 1) / 2).toNat) * (q ^ 2) ^ n
      have hg_summable : Summable g := by
        refine Summable.of_norm_bounded (summable_jtp_norm (q := q ^ 5) (z := q ^ 2) hq5_norm) ?_
        intro n
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_zpow]
      have hg_nat : Summable (fun r : ℕ ↦ g (r : ℤ)) :=
        hg_summable.comp_injective Nat.cast_injective
      have hg_neg : Summable (fun m : ℕ ↦ g (-((m + 1 : ℕ) : ℤ))) :=
        hg_summable.comp_injective (fun m₁ m₂ h ↦ by omega)
      have hsum_eq : ∑' r : ℕ, q ^ (2 * r ^ 2) * unitAlpha 1 q r = ∑' n : ℤ, g n := by
        have hpos_summable : Summable (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ)) :=
          (summable_nat_add_iff 1).mpr hg_nat
        have hcomb : (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) =
            fun m : ℕ ↦ q ^ (2 * (m + 1) ^ 2) * unitAlpha 1 q (m + 1) := by
          ext m
          rw [hα1 m]
          dsimp only [g]
          rw [int_tri_toNat_nat (m + 1), int_tri_toNat_neg (m + 1), zpow_natCast, zpow_natCast,
            hneg1 (m + 1)]
          have hexp1 : (q ^ 5) ^ (m + 1).choose 2 * (q ^ 2) ^ (m + 1) =
              q ^ (2 * (m + 1) ^ 2) * q ^ (m + 1).choose 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            have h := two_mul_choose_two_add (m + 1)
            omega
          have hexp2 : (q ^ 5) ^ ((m + 1).choose 2 + (m + 1)) *
              (q ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) =
              q ^ (2 * (m + 1) ^ 2) * q ^ (m + 1).choose 2 * q ^ (m + 1) := by
            rw [← pow_mul, ← zpow_natCast q (5 * ((m + 1).choose 2 + (m + 1))),
              ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0,
              ← zpow_natCast q (2 * (m + 1) ^ 2), ← zpow_natCast q ((m + 1).choose 2),
              ← zpow_natCast q (m + 1), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
            congr 1
            have h : (2 * ((m + 1).choose 2 : ℤ) + ((m + 1 : ℕ) : ℤ)) = (((m + 1 : ℕ) : ℤ) ^ 2) := by
              exact_mod_cast two_mul_choose_two_add (m + 1)
            push_cast at h ⊢
            linarith
          rw [mul_assoc ((-1 : ℂ) ^ (m + 1)), mul_assoc ((-1 : ℂ) ^ (m + 1)), hexp1, hexp2]
          ring
        have hα_summable : Summable (fun r : ℕ ↦ q ^ (2 * r ^ 2) * unitAlpha 1 q r) := by
          rw [← summable_nat_add_iff 1, ← hcomb]
          exact hpos_summable.add hg_neg
        rw [hα_summable.tsum_eq_zero_add, ← hcomb, hpos_summable.tsum_add hg_neg]
        have hz0 : q ^ (2 * 0 ^ 2) * unitAlpha 1 q 0 = g ((0 : ℕ) : ℤ) := by simp [g, unitAlpha]
        have hg_neg' : Summable (fun m : ℕ ↦ g (-((m : ℤ) + 1))) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hg_neg
        rw [hz0, ← add_assoc, ← hg_nat.tsum_eq_zero_add,
          tsum_of_nat_of_neg_add_one hg_nat hg_neg']
        simp only [Nat.cast_add, Nat.cast_one]
      rw [hsum_eq]
      have hjtp := jacobiTripleProduct_aux (q := q ^ 5) (z := q ^ 2) (pow_ne_zero 2 hq0) hq5_norm
      have hdiv : q ^ 5 / q ^ 2 = q ^ 3 := by
        rw [show q ^ 5 = q ^ 3 * q ^ 2 by ring, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq0)]
      rw [hdiv] at hjtp
      rw [hjtp, qPochhammerInf_split5 hq]
      field_simp [hq1_ne, hq2_ne, hq3_ne, hq4_ne, hq5_ne]
    · -- Second Rogers–Ramanujan identity (`a = q`)
      have haq : ∀ k : ℕ, q * q ^ (k + 1) ≠ 1 := by
        intro k h
        have h1 : q ^ (k + 2) = 1 := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; exact h
        have hn : ‖q‖ ^ (k + 2) = 1 := by rw [← norm_pow, h1, norm_one]
        have hlt : ‖q‖ ^ (k + 2) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith
      have h1q_ne : (1 : ℂ) - q ≠ 0 := by
        intro h
        have h1 : q = 1 := (sub_eq_zero.mp h).symm
        rw [h1, norm_one] at hq
        exact lt_irrefl _ hq
      have hαq : ∀ r : ℕ, unitAlpha q q r =
          (-1 : ℂ) ^ r * q ^ (r.choose 2) * ((1 - q ^ (2 * r + 1)) / (1 - q)) := by
        intro r
        cases r with
        | zero =>
          simp only [unitAlpha, pow_zero, Nat.choose_zero_succ, mul_zero, zero_add, pow_one,
            one_mul, div_self h1q_ne]
        | succ m =>
          simp only [unitAlpha]
          have hfac : qPochhammer q q (m + 1) = (1 - q) * qPochhammer (q * q) q m :=
            qPochhammer_succ_left q q m
          have hpm : qPochhammer (q * q) q m ≠ 0 := by
            apply qPochhammer_ne_zero
            intro j _
            rw [mul_assoc, ← pow_succ']
            exact haq j
          have hexp : q * q ^ (2 * (m + 1)) = q ^ (2 * (m + 1) + 1) := by rw [← pow_succ']
          rw [hfac, hexp]
          generalize qPochhammer (q * q) q m = P at hpm ⊢
          field_simp [hpm, h1q_ne]
      have hαq_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ‖unitAlpha q q r‖ ≤ C * ‖q‖ ^ (r.choose 2) := by
        refine ⟨2 / ‖(1 : ℂ) - q‖, by positivity, fun r ↦ ?_⟩
        rw [hαq r, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          norm_div]
        have hle : ‖(1 : ℂ) - q ^ (2 * r + 1)‖ ≤ 2 := by
          calc
            ‖(1 : ℂ) - q ^ (2 * r + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * r + 1)‖ := norm_sub_le _ _
            _ = 1 + ‖q‖ ^ (2 * r + 1) := by rw [norm_one, norm_pow]
            _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
            _ = 2 := by norm_num
        calc
          ‖q‖ ^ r.choose 2 * (‖(1 : ℂ) - q ^ (2 * r + 1)‖ / ‖(1 : ℂ) - q‖)
            ≤ ‖q‖ ^ r.choose 2 * (2 / ‖(1 : ℂ) - q‖) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hle (norm_nonneg _))
                (pow_nonneg (norm_nonneg q) _)
          _ = (2 / ‖(1 : ℂ) - q‖) * ‖q‖ ^ r.choose 2 := by ring
      have hbl := rogersRamanujan_bailey_limit hq0 hq hq0 haq hαq_bdd
      have hLHS_rew : (fun j : ℕ ↦ q ^ j * q ^ (j ^ 2) / qPochhammer q q j) =
          fun j : ℕ ↦ q ^ (j ^ 2 + j) / qPochhammer q q j := by
        ext j; rw [← pow_add, add_comm]
      rw [hLHS_rew] at hbl
      rw [hbl]
      have hqq_inf : qPochhammerInf (q * q) q = qPochhammerInf q q / (1 - q) := by
        have h := qPochhammerInf_succ_left q q hq
        rw [h, mul_div_cancel_left₀ _ h1q_ne]
      let f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (q ^ 5) ^ ((n * (n - 1) / 2).toNat) * (q ^ 4) ^ n
      have hf_summable : Summable f := by
        refine Summable.of_norm_bounded (summable_jtp_norm (q := q ^ 5) (z := q ^ 4) hq5_norm) ?_
        intro n
        dsimp only [f]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_zpow]
      have hf_nat : Summable (fun r : ℕ ↦ f (r : ℤ)) :=
        hf_summable.comp_injective Nat.cast_injective
      have hf_neg : Summable (fun r : ℕ ↦ f (-((r + 1 : ℕ) : ℤ))) :=
        hf_summable.comp_injective (fun r₁ r₂ h ↦ by omega)
      have hsum_eq :
          ∑' r : ℕ, q ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha q q r =
          (1 / (1 - q)) * ∑' n : ℤ, f n := by
        have hterm : ∀ r : ℕ,
            q ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha q q r =
            (1 / (1 - q)) * (f (r : ℤ) + f (-((r + 1 : ℕ) : ℤ))) := by
          intro r
          rw [hαq r]
          dsimp only [f]
          rw [int_tri_toNat_nat r, int_tri_toNat_neg (r + 1), zpow_natCast, zpow_natCast,
            hneg1 (r + 1)]
          have hexp1 : (q ^ 5) ^ r.choose 2 * (q ^ 4) ^ r =
              q ^ (2 * r) * q ^ (2 * r ^ 2) * q ^ r.choose 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
            congr 1
            have h := two_mul_choose_two_add r
            omega
          have hexp2 : (q ^ 5) ^ ((r + 1).choose 2 + (r + 1)) *
              (q ^ 4) ^ (-((r + 1 : ℕ) : ℤ)) =
              q ^ (2 * r) * q ^ (2 * r ^ 2) * q ^ r.choose 2 * q ^ (2 * r + 1) := by
            rw [← pow_mul, ← zpow_natCast q (5 * ((r + 1).choose 2 + (r + 1))),
              ← zpow_natCast q 4, ← zpow_mul, ← zpow_add₀ hq0,
              ← zpow_natCast q (2 * r), ← zpow_natCast q (2 * r ^ 2),
              ← zpow_natCast q (r.choose 2), ← zpow_natCast q (2 * r + 1),
              ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
            congr 1
            have h : (2 * (r.choose 2 : ℤ) + (r : ℤ)) = (r : ℤ) ^ 2 := by
              exact_mod_cast two_mul_choose_two_add r
            have hch : (r + 1).choose 2 = r.choose 2 + r := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
            rw [hch]
            push_cast at h ⊢
            linarith
          conv_rhs =>
            rw [mul_assoc ((-1 : ℂ) ^ r), mul_assoc ((-1 : ℂ) ^ (r + 1)), hexp1, hexp2]
          rw [pow_succ]
          ring
        have hf_neg' : Summable (fun r : ℕ ↦ f (-((r : ℤ) + 1))) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hf_neg
        rw [show (fun r : ℕ ↦ q ^ (2 * r) * q ^ (2 * r ^ 2) * unitAlpha q q r) =
            fun r : ℕ ↦ (1 / (1 - q)) * (f (r : ℤ) + f (-((r + 1 : ℕ) : ℤ))) from funext hterm,
          tsum_mul_left, hf_nat.tsum_add hf_neg, tsum_of_nat_of_neg_add_one hf_nat hf_neg']
        simp only [Nat.cast_add, Nat.cast_one]
      rw [hsum_eq, hqq_inf]
      have hjtp := jacobiTripleProduct_aux (q := q ^ 5) (z := q ^ 4) (pow_ne_zero 4 hq0) hq5_norm
      have hdiv : q ^ 5 / q ^ 4 = q := by
        rw [show q ^ 5 = q * q ^ 4 by ring, mul_div_cancel_right₀ _ (pow_ne_zero 4 hq0)]
      rw [hdiv] at hjtp
      rw [hjtp, qPochhammerInf_split5 hq]
      field_simp [hq1_ne, hq2_ne, hq3_ne, hq4_ne, hq5_ne, h1q_ne]

/-! ### Row 8.6.2: Jacobi triple product (`p7:thm:jtp`) -/

/-- **Theorem 8.6.2** (`p7:thm:jtp`). Jacobi triple product:
for `z ≠ 0` and `‖q‖ < 1`,
`∑_{n ∈ ℤ} (-1)^n q^{n(n-1)/2} z^n = (z; q)_∞ (q/z; q)_∞ (q; q)_∞`. -/
theorem jacobiTripleProduct {q z : ℂ} (hz : z ≠ 0) (hq : ‖q‖ < 1) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (n - 1) / 2).toNat) * z ^ n =
      qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q :=
  jacobiTripleProduct_aux hz hq

end MockTheta.BaileyChain
