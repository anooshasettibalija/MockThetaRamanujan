import Mathlib
import MockTheta.Kernel.QPoch

/-!
# The seven third order functions and `g₃`

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions; Definition `p2:def:g3` of
§3.2 Hecke-type (Appell–Lerch) representations.

Ramanujan's and Watson's seven third order mock theta functions `f, φ, ψ, χ, ω, ν, ρ` as `q`-series,
with absolute convergence for `|q| < 1`, and the universal mock theta function `g₃(ζ; q)` defined by
its Appell–Lerch sum, with absolute convergence for `0 < |q| < 1`, `ζ ∉ q^ℤ`.

## Main declarations
* `MockTheta.ThirdOrder.zeta` — the root of unity `ζ_n = e^{2πi/n}`.
* `MockTheta.ThirdOrder.ThirdOrderName` — the names `f, φ, ψ, χ, ω, ν, ρ`.
* `MockTheta.ThirdOrder.thirdOrder` — Definition `p2:def:seven` (summands `thirdOrderTerm`).
* `MockTheta.ThirdOrder.thirdOrder_summable` — absolute convergence for `|q| < 1`.
* `MockTheta.ThirdOrder.g3` — Definition `p2:def:g3`: `g₃(ζ; q) = (1/(q)_∞) ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2} / (1 - ζ q^n)`.
* `MockTheta.ThirdOrder.g3_summable` — absolute convergence of the Appell–Lerch sum.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.1.4`, `3.2.10`, `7.3.1`,
`7.3.4`.

Rows 7.3.1 and 7.3.4 restate Definition `p2:def:seven` and use `thirdOrder`. Row 3.1.1
(`p2:def:mock`) is declared in `MockTheta.ThirdOrder.MockDef`. Row 3.1.3 (`p2:def:poch`) is
`MockTheta.BaileyChain.qPochhammer` / `qPochhammerInf` (`MockTheta.Kernel.QPoch`), not redeclared.
-/

namespace MockTheta.ThirdOrder

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

/-- Primitive `n`-th root of unity `ζ_n = e^{2πi/n}` used in `ThirdOrder`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  cexp (2 * π * I / (n : ℂ))

/-! ### Row 3.1.4: The seven third order functions (`p2:def:seven`) -/

/-- Names of the seven third order mock theta functions `f, φ, ψ, χ, ω, ν, ρ`. -/
inductive ThirdOrderName
  | f | phi | psi | chi | omega | nu | rho
  deriving DecidableEq

/-- The `n`-th summand of the defining series of each third order function (`p2:def:seven`).
For `ψ` the series `∑_{n ≥ 1}` is reindexed as `n ↦ n + 1`. -/
noncomputable def thirdOrderTerm : ThirdOrderName → ℂ → ℕ → ℂ
  | .f, q, n => q ^ (n ^ 2) / qPochhammer (-q) q n ^ 2
  | .phi, q, n => q ^ (n ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) n
  | .psi, q, n => q ^ ((n + 1) ^ 2) / qPochhammer q (q ^ 2) (n + 1)
  | .chi, q, n => q ^ (n ^ 2) * qPochhammer (-q) q n / qPochhammer (-q ^ 3) (q ^ 3) n
  | .omega, q, n => q ^ (2 * n * (n + 1)) / qPochhammer q (q ^ 2) (n + 1) ^ 2
  | .nu, q, n => q ^ (n * (n + 1)) / qPochhammer (-q) (q ^ 2) (n + 1)
  | .rho, q, n => q ^ (2 * n * (n + 1)) * qPochhammer q (q ^ 2) (n + 1) /
      qPochhammer (q ^ 3) (q ^ 6) (n + 1)

/-- **Definition 3.1.4** (`p2:def:seven`). The seven third order mock theta functions, for `|q| < 1`:
`f(q) = ∑_{n≥0} q^{n²}/(-q;q)_n²`, `φ(q) = ∑_{n≥0} q^{n²}/(-q²;q²)_n`,
`ψ(q) = ∑_{n≥1} q^{n²}/(q;q²)_n`, `χ(q) = ∑_{n≥0} q^{n²}(-q;q)_n/(-q³;q³)_n`,
`ω(q) = ∑_{n≥0} q^{2n(n+1)}/(q;q²)_{n+1}²`, `ν(q) = ∑_{n≥0} q^{n(n+1)}/(-q;q²)_{n+1}`,
`ρ(q) = ∑_{n≥0} q^{2n(n+1)}(q;q²)_{n+1}/(q³;q⁶)_{n+1}`. -/
noncomputable def thirdOrder (F : ThirdOrderName) (q : ℂ) : ℂ :=
  ∑' n : ℕ, thirdOrderTerm F q n

private theorem poch3_inv_norm_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q s : ℂ), ‖q‖ ≤ r → ‖s‖ = 1 → ∀ (a d k : ℕ), 1 ≤ a → 1 ≤ d →
      ‖(qPochhammer (s * q ^ a) (q ^ d) k)⁻¹‖ ≤ M := by
  let f : ℕ → ℝ := fun j ↦ 1 - r ^ (j + 1)
  have hf_pos : ∀ j : ℕ, 0 < f j := fun j ↦ by
    simp only [f]; have h : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j); linarith
  have hf_le1 : ∀ j : ℕ, f j ≤ 1 := fun j ↦ by
    simp only [f]; linarith [pow_nonneg hr0 (j + 1)]
  have hsum : Summable (fun j : ℕ ↦ ‖-(r ^ (j + 1))‖) := by
    have hgeom : Summable (fun j : ℕ ↦ r * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left r
    refine hgeom.congr fun j ↦ ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), pow_succ']
  have hmult : Multipliable f :=
    multipliable_one_sub_of_summable (f := fun j : ℕ ↦ r ^ (j + 1)) (by
      simpa only [norm_neg] using hsum)
  have hP_ne : (∏' j : ℕ, f j) ≠ 0 := by
    have hterm : ∀ j : ℕ, 1 + -(r ^ (j + 1)) ≠ 0 := fun j ↦ by
      have := hf_pos j; simp only [f] at this; linarith
    simpa only [f, sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hterm hsum
  have hP_pos : 0 < ∏' j : ℕ, f j :=
    lt_of_le_of_ne (tprod_nonneg fun j ↦ (hf_pos j).le) (Ne.symm hP_ne)
  have hanti : Antitone (fun k : ℕ ↦ ∏ j ∈ Finset.range k, f j) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hf_pos j).le) (hf_le1 k)
  have hP_le : ∀ k : ℕ, ∏' j : ℕ, f j ≤ ∏ j ∈ Finset.range k, f j := fun k ↦
    hanti.le_of_tendsto hmult.hasProd.tendsto_prod_nat k
  refine ⟨(∏' j : ℕ, f j)⁻¹, inv_pos.mpr hP_pos, fun q s hqr hs a d k ha hd ↦ ?_⟩
  have hlow : ∏' j : ℕ, f j ≤ ‖qPochhammer (s * q ^ a) (q ^ d) k‖ := by
    refine (hP_le k).trans ?_
    induction k with
    | zero => simp [qPochhammer]
    | succ k ih =>
      rw [Finset.prod_range_succ, MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul]
      have hfac : f k ≤ ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖ := by
        have h1 : ‖s * q ^ a * (q ^ d) ^ k‖ ≤ r ^ (k + 1) := by
          rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
          have hle1 : ‖q‖ ^ (a + d * k) ≤ r ^ (a + d * k) :=
            pow_le_pow_left₀ (norm_nonneg q) hqr _
          have hidx : k + 1 ≤ a + d * k := by nlinarith
          exact hle1.trans (pow_le_pow_of_le_one hr0 hr1.le hidx)
        have htri : 1 - ‖s * q ^ a * (q ^ d) ^ k‖ ≤ ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖ := by
          simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (s * q ^ a * (q ^ d) ^ k)
        simp only [f]; linarith
      exact mul_le_mul ih hfac (hf_pos k).le (norm_nonneg _)
  rw [norm_inv]
  exact inv_anti₀ hP_pos hlow

private theorem poch3_norm_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q s : ℂ), ‖q‖ ≤ r → ‖s‖ = 1 → ∀ (a d k : ℕ), 1 ≤ a → 1 ≤ d →
      ‖qPochhammer (s * q ^ a) (q ^ d) k‖ ≤ M := by
  refine ⟨Real.exp (1 / (1 - r)), Real.exp_pos _, fun q s hqr hs a d k ha hd ↦ ?_⟩
  have hprod_le : ‖qPochhammer (s * q ^ a) (q ^ d) k‖ ≤
      Real.exp (∑ j ∈ Finset.range k, r ^ j) := by
    induction k with
    | zero => simp [qPochhammer]
    | succ k ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul, Finset.sum_range_succ, Real.exp_add]
      have hfac : ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖ ≤ Real.exp (r ^ k) := by
        have h1 : ‖s * q ^ a * (q ^ d) ^ k‖ ≤ r ^ k := by
          rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
          have hle1 : ‖q‖ ^ (a + d * k) ≤ r ^ (a + d * k) :=
            pow_le_pow_left₀ (norm_nonneg q) hqr _
          have hidx : k ≤ a + d * k := by nlinarith
          exact hle1.trans (pow_le_pow_of_le_one hr0 hr1.le hidx)
        calc
          ‖(1 : ℂ) - s * q ^ a * (q ^ d) ^ k‖
            ≤ ‖(1 : ℂ)‖ + ‖s * q ^ a * (q ^ d) ^ k‖ := norm_sub_le _ _
          _ ≤ r ^ k + 1 := by rw [norm_one]; linarith
          _ ≤ Real.exp (r ^ k) := Real.add_one_le_exp (r ^ k)
      exact mul_le_mul ih hfac (norm_nonneg _) (Real.exp_pos _).le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have h1mr : 0 < 1 - r := by linarith
  have hgeom : ∑ j ∈ Finset.range k, r ^ j = (1 - r ^ k) / (1 - r) := by
    have h := geom_sum_eq hr1.ne k
    rw [h]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr1.ne)]; ring
  rw [hgeom]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) h1mr.le

/-- **Definition 3.1.4** (`p2:def:seven`), convergence: each defining series converges absolutely
for `|q| < 1` (Formalization order, item 2). -/
theorem thirdOrder_summable (F : ThirdOrderName) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖thirdOrderTerm F q n‖) := by
  obtain ⟨Mi, hMi, hinv⟩ := poch3_inv_norm_bdd (norm_nonneg q) hq
  obtain ⟨Mn, hMn, hnorm⟩ := poch3_norm_bdd (norm_nonneg q) hq
  have hgeo : Summable (fun n : ℕ ↦ ‖q‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) hq
  have key : ∀ (E : ℕ → ℕ), (∀ n, n ≤ E n) → ∀ C : ℝ,
      Summable (fun n ↦ C * ‖q‖ ^ E n) := fun E hE C ↦
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ pow_le_pow_of_le_one (norm_nonneg _) hq.le (hE n)) hgeo).mul_left C
  have hn1 : ‖(-1 : ℂ)‖ = 1 := by simp
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp
  -- the seven denominators/numerators in the normal form `(s q^a; q^d)_k`
  have e1 : ∀ k, qPochhammer (-q) q k = qPochhammer (-1 * q ^ 1) (q ^ 1) k := by simp
  have e2 : ∀ k, qPochhammer (-q ^ 2) (q ^ 2) k = qPochhammer (-1 * q ^ 2) (q ^ 2) k := by simp
  have e3 : ∀ k, qPochhammer q (q ^ 2) k = qPochhammer (1 * q ^ 1) (q ^ 2) k := by simp
  have e4 : ∀ k, qPochhammer (-q ^ 3) (q ^ 3) k = qPochhammer (-1 * q ^ 3) (q ^ 3) k := by simp
  have e5 : ∀ k, qPochhammer (-q) (q ^ 2) k = qPochhammer (-1 * q ^ 1) (q ^ 2) k := by simp
  have e6 : ∀ k, qPochhammer (q ^ 3) (q ^ 6) k = qPochhammer (1 * q ^ 3) (q ^ 6) k := by simp
  cases F
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ n ^ 2) (fun n ↦ Nat.le_self_pow (by norm_num) n) (Mi ^ 2))
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_pow, ← inv_pow, norm_pow, e1, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (hinv q (-1) le_rfl hn1 1 1 n le_rfl le_rfl) 2) (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ n ^ 2) (fun n ↦ Nat.le_self_pow (by norm_num) n) Mi)
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_pow, e2, mul_comm]
    exact mul_le_mul_of_nonneg_right (hinv q (-1) le_rfl hn1 2 2 n (by norm_num) (by norm_num))
      (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ (n + 1) ^ 2) (fun n ↦ by nlinarith) Mi)
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_pow, e3, mul_comm]
    exact mul_le_mul_of_nonneg_right (hinv q 1 le_rfl h1 1 2 (n + 1) le_rfl (by norm_num))
      (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ n ^ 2) (fun n ↦ Nat.le_self_pow (by norm_num) n) (Mn * Mi))
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, e1, e4]
    have := mul_le_mul (hnorm q (-1) le_rfl hn1 1 1 n le_rfl le_rfl)
      (hinv q (-1) le_rfl hn1 3 3 n (by norm_num) (by norm_num)) (norm_nonneg _) hMn.le
    calc ‖q‖ ^ n ^ 2 * ‖qPochhammer (-1 * q ^ 1) (q ^ 1) n‖ *
          ‖(qPochhammer (-1 * q ^ 3) (q ^ 3) n)⁻¹‖
        = ‖q‖ ^ n ^ 2 * (‖qPochhammer (-1 * q ^ 1) (q ^ 1) n‖ *
          ‖(qPochhammer (-1 * q ^ 3) (q ^ 3) n)⁻¹‖) := by ring
      _ ≤ ‖q‖ ^ n ^ 2 * (Mn * Mi) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ 2 * n * (n + 1)) (fun n ↦ by nlinarith) (Mi ^ 2))
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_pow, ← inv_pow, norm_pow, e3, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (hinv q 1 le_rfl h1 1 2 (n + 1) le_rfl (by norm_num)) 2) (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ n * (n + 1)) (fun n ↦ by nlinarith) Mi)
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_pow, e5, mul_comm]
    exact mul_le_mul_of_nonneg_right (hinv q (-1) le_rfl hn1 1 2 (n + 1) le_rfl (by norm_num))
      (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (key (fun n ↦ 2 * n * (n + 1)) (fun n ↦ by nlinarith) (Mn * Mi))
    simp only [thirdOrderTerm]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, e3, e6]
    have := mul_le_mul (hnorm q 1 le_rfl h1 1 2 (n + 1) le_rfl (by norm_num))
      (hinv q 1 le_rfl h1 3 6 (n + 1) (by norm_num) (by norm_num)) (norm_nonneg _) hMn.le
    calc ‖q‖ ^ (2 * n * (n + 1)) * ‖qPochhammer (1 * q ^ 1) (q ^ 2) (n + 1)‖ *
          ‖(qPochhammer (1 * q ^ 3) (q ^ 6) (n + 1))⁻¹‖
        = ‖q‖ ^ (2 * n * (n + 1)) * (‖qPochhammer (1 * q ^ 1) (q ^ 2) (n + 1)‖ *
          ‖(qPochhammer (1 * q ^ 3) (q ^ 6) (n + 1))⁻¹‖) := by ring
      _ ≤ ‖q‖ ^ (2 * n * (n + 1)) * (Mn * Mi) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-! ### Row 3.2.10: The universal mock theta function `g₃` (`p2:def:g3`) -/

/-- The summand `(-1)^n q^{3n(n+1)/2} / (1 - ζ q^n)` of the Appell–Lerch sum defining `g₃`. -/
noncomputable def g3Term (ζ q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - ζ * q ^ n)

/-- **Definition 3.2.10** (`p2:def:g3`). For `0 < |q| < 1` and `ζ ∈ ℂ^×`, `ζ ∉ q^ℤ`,
`g₃(ζ; q) = (1/(q)_∞) ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2} / (1 - ζ q^n)`. -/
noncomputable def g3 (ζ q : ℂ) : ℂ :=
  1 / qPochhammerInf q q * ∑' n : ℤ, g3Term ζ q n

private lemma g3_exp_ge (n : ℤ) : (|n| - 1 : ℤ) ≤ 3 * n * (n + 1) / 2 := by
  have h2 : (2 : ℤ) ∣ 3 * n * (n + 1) := by
    have : (2 : ℤ) ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; ring⟩
      · exact ⟨n * (k + 1), by rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := this; exact ⟨3 * m, by rw [mul_assoc, hm]; ring⟩
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  rcases le_or_gt 0 n with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

/-- **Definition 3.2.10** (`p2:def:g3`), convergence: the Appell–Lerch sum converges absolutely
for `0 < |q| < 1`, `ζ ≠ 0`, `ζ ∉ q^ℤ`. -/
theorem g3_summable {ζ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hζ0 : ζ ≠ 0)
    (hζ : ∀ n : ℤ, ζ ≠ q ^ n) :
    Summable (fun n : ℤ ↦ ‖g3Term ζ q n‖) := by
  set r := ‖q‖ with hr
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  -- majorant `2 r⁻¹ r^{|n|}`
  have hgeo : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hq0.le hq1
  have hmaj : Summable (fun n : ℤ ↦ 2 * r⁻¹ * r ^ n.natAbs) := by
    refine Summable.mul_left _ (Summable.of_nat_of_neg ?_ ?_)
    · simpa using hgeo
    · simpa using hgeo
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (1 / (2 * ‖ζ‖)) (‖ζ‖ / 2) by
    positivity) hq1
  refine Summable.of_norm_bounded_eventually hmaj ?_
  have hfin : {n : ℤ | ¬ ‖‖g3Term ζ q n‖‖ ≤ 2 * r⁻¹ * r ^ n.natAbs} ⊆
      (Finset.Ioo (-(N : ℤ)) N : Set ℤ) := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Finset.coe_Ioo, Set.mem_Ioo]
    by_contra hout
    apply hn
    rw [norm_norm]
    have hE : r ^ (3 * n * (n + 1) / 2) ≤ r⁻¹ * r ^ n.natAbs := by
      calc r ^ (3 * n * (n + 1) / 2) ≤ r ^ (|n| - 1) :=
            zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (g3_exp_ge n)
        _ = r⁻¹ * r ^ n.natAbs := by
            rw [zpow_sub₀ hq0.ne', zpow_one, Int.abs_eq_natAbs, zpow_natCast]; ring
    have hden : (1 / 2 : ℝ) ≤ ‖1 - ζ * q ^ n‖ := by
      rcases le_or_gt (N : ℤ) n with h | h
      · -- `n ≥ N`: `‖ζ q^n‖ ≤ 1/2`
        have hn0 : 0 ≤ n := le_trans (by positivity) h
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
        have hmN : N ≤ m := by exact_mod_cast h
        have h1 : ‖ζ * q ^ (m : ℤ)‖ ≤ 1 / 2 := by
          rw [norm_mul, zpow_natCast, norm_pow]
          have : r ^ m ≤ r ^ N := pow_le_pow_of_le_one hq0.le hq1.le hmN
          have h' : r ^ N < 1 / (2 * ‖ζ‖) := lt_of_lt_of_le hN (min_le_left _ _)
          calc ‖ζ‖ * r ^ m ≤ ‖ζ‖ * (1 / (2 * ‖ζ‖)) :=
                mul_le_mul_of_nonneg_left (this.trans h'.le) hζn.le
            _ = 1 / 2 := by field_simp
        have := norm_sub_norm_le (1 : ℂ) (ζ * q ^ (m : ℤ))
        rw [norm_one] at this; linarith
      · -- `n ≤ -N`: `‖ζ q^n‖ ≥ 2`
        have hnN : n ≤ -(N : ℤ) := by
          by_contra h'; exact hout ⟨by omega, h⟩
        have hn0 : n ≤ 0 := le_trans hnN (by simp)
        obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn0
        subst hm
        have hmN : N ≤ m := by omega
        have h1 : 2 ≤ ‖ζ * q ^ (-(m : ℤ))‖ := by
          rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow]
          have hpow : r ^ m ≤ r ^ N := pow_le_pow_of_le_one hq0.le hq1.le hmN
          have h' : r ^ N < ‖ζ‖ / 2 := lt_of_lt_of_le hN (min_le_right _ _)
          have hrm : 0 < r ^ m := pow_pos hq0 m
          rw [← div_eq_mul_inv, le_div_iff₀ hrm]; linarith
        have := norm_sub_norm_le (ζ * q ^ (-(m : ℤ))) (1 : ℂ)
        rw [norm_one, norm_sub_rev] at this; linarith
    unfold g3Term
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
    have hpos : 0 < ‖1 - ζ * q ^ n‖ := by linarith
    rw [div_le_iff₀ hpos]
    have : r ^ (3 * n * (n + 1) / 2) * 1 ≤ 2 * r⁻¹ * r ^ n.natAbs * ‖1 - ζ * q ^ n‖ := by
      nlinarith [zpow_pos hq0 (3 * n * (n + 1) / 2), pow_pos hq0 n.natAbs, inv_pos.2 hq0]
    simpa using this
  exact (Finset.Ioo (-(N : ℤ)) N).finite_toSet.subset hfin

end MockTheta.ThirdOrder
