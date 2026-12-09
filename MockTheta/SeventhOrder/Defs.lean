import Mathlib
import MockTheta.Kernel.QPoch

/-!
# Ramanujan's three seventh order functions

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.1 Ramanujan's three functions.

Ramanujan's three seventh-order mock theta functions `ℱ₀, ℱ₁, ℱ₂`, their Eulerian rewriting via the
sequences `β^♭`, `β^♯`, and their absolute and locally uniform convergence on the open unit disc
`‖q‖ < 1`.

## Main declarations
* `MockTheta.SeventhOrder.zeta` — the root of unity `ζ_n = e^{2πi/n}`.
* `MockTheta.SeventhOrder.F0`, `MockTheta.SeventhOrder.F1`, `MockTheta.SeventhOrder.F2` — Definition `p4:def:F`:
  `ℱ₀(q) = ∑_{n ≥ 0} q^{n^2} / (q^{n+1}; q)_n`, `ℱ₁(q) = ∑_{n ≥ 1} q^{n^2} / (q^n; q)_n`,
  `ℱ₂(q) = ∑_{n ≥ 0} q^{n^2 + n} / (q^{n+1}; q)_{n+1}`.
* `MockTheta.SeventhOrder.betaFlat`, `MockTheta.SeventhOrder.betaSharp` — the sequences `β^♭`, `β^♯`.
* `MockTheta.SeventhOrder.F_eulerian` — Lemma `p4:lem:euler`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.1.1`, `5.1.2`, `7.3.3`.

Row 7.3.3 (`p6:def:seventh`) restates Definition `p4:def:F` and uses `F0`, `F1`, `F2`.
-/

namespace MockTheta.SeventhOrder

open Complex Real
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

/-- Primitive `n`-th root of unity `ζ_n = e^{2πi/n}` used throughout `SeventhOrder`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  cexp (2 * π * I / (n : ℂ))

/-! ### Row 5.1.1: The seventh-order mock theta functions (`p4:def:F`) -/

/-- **Definition 5.1.1** (`p4:def:F`). Ramanujan's first seventh-order mock theta function
`ℱ₀(q) = ∑_{n ≥ 0} q^{n^2} / (q^{n+1}; q)_n`. -/
noncomputable def F0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n

/-- **Definition 5.1.1** (`p4:def:F`). Ramanujan's second seventh-order mock theta function
`ℱ₁(q) = ∑_{n ≥ 1} q^{n^2} / (q^n; q)_n = ∑_{n ≥ 0} q^{(n+1)^2} / (q^{n+1}; q)_{n+1}`. -/
noncomputable def F1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)

/-- **Definition 5.1.1** (`p4:def:F`). Ramanujan's third seventh-order mock theta function
`ℱ₂(q) = ∑_{n ≥ 0} q^{n^2 + n} / (q^{n+1}; q)_{n+1}`. -/
noncomputable def F2 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)

/-! ### Row 5.1.2: Eulerian rewriting and convergence (`p4:lem:euler`) -/

/-- Sequence `β^♭_n = (q)_n / (q)_{2n}` (`p4:lem:euler`). -/
noncomputable def betaFlat (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n)

/-- Sequence `β^♯_n = (q)_n / (q)_{2n+1}` (`p4:lem:euler`). -/
noncomputable def betaSharp (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q q n / qPochhammer q q (2 * n + 1)

/-- Uniform lower bound on `‖(q^a; q)_k‖` for `‖q‖ ≤ r < 1` and `a ≥ 1`. -/
private theorem qPochhammer_pow_inv_norm_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℂ), ‖q‖ ≤ r → ∀ (a k : ℕ), 1 ≤ a →
      ‖(qPochhammer (q ^ a) q k)⁻¹‖ ≤ M := by
  let f : ℕ → ℝ := fun j ↦ 1 - r ^ (j + 1)
  have hf_pos : ∀ j : ℕ, 0 < f j := by
    intro j
    simp only [f]
    have hlt : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j)
    linarith
  have hf_le1 : ∀ j : ℕ, f j ≤ 1 := by
    intro j
    simp only [f]
    have hnn : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 (j + 1)
    linarith
  have hsum : Summable (fun j : ℕ ↦ ‖-(r ^ (j + 1))‖) := by
    have hgeom : Summable (fun j : ℕ ↦ r * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left r
    refine hgeom.congr fun j ↦ ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), pow_succ']
  have hmult : Multipliable f := by
    have h := multipliable_one_sub_of_summable (f := fun j : ℕ ↦ r ^ (j + 1)) (by
      simpa only [norm_neg] using hsum)
    exact h
  have hP_ne : (∏' j : ℕ, f j) ≠ 0 := by
    have hterm : ∀ j : ℕ, 1 + -(r ^ (j + 1)) ≠ 0 := fun j ↦ by
      have := hf_pos j; simp only [f] at this; linarith
    have h := tprod_one_add_ne_zero_of_summable hterm hsum
    simpa only [f, sub_eq_add_neg] using h
  have hP_nonneg : 0 ≤ ∏' j : ℕ, f j := tprod_nonneg (fun j ↦ (hf_pos j).le)
  have hP_pos : 0 < ∏' j : ℕ, f j := lt_of_le_of_ne hP_nonneg (Ne.symm hP_ne)
  have hanti : Antitone (fun k : ℕ ↦ ∏ j ∈ Finset.range k, f j) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hf_pos j).le) (hf_le1 k)
  have hP_le : ∀ k : ℕ, ∏' j : ℕ, f j ≤ ∏ j ∈ Finset.range k, f j := fun k ↦
    hanti.le_of_tendsto hmult.hasProd.tendsto_prod_nat k
  refine ⟨(∏' j : ℕ, f j)⁻¹, inv_pos.mpr hP_pos, fun q hqr a k ha ↦ ?_⟩
  have hlow : ∏' j : ℕ, f j ≤ ‖qPochhammer (q ^ a) q k‖ := by
    refine (hP_le k).trans ?_
    induction k with
    | zero => simp [qPochhammer]
    | succ k ih =>
      rw [Finset.prod_range_succ, MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul]
      have hfac : f k ≤ ‖(1 : ℂ) - q ^ a * q ^ k‖ := by
        have h1 : ‖q ^ a * q ^ k‖ ≤ r ^ (k + 1) := by
          rw [norm_mul, norm_pow, norm_pow, ← pow_add]
          have hle1 : ‖q‖ ^ (a + k) ≤ r ^ (a + k) := pow_le_pow_left₀ (norm_nonneg q) hqr _
          have hle2 : r ^ (a + k) ≤ r ^ (k + 1) := pow_le_pow_of_le_one hr0 hr1.le (by omega)
          exact hle1.trans hle2
        have htri : 1 - ‖q ^ a * q ^ k‖ ≤ ‖(1 : ℂ) - q ^ a * q ^ k‖ := by
          have := norm_sub_norm_le (1 : ℂ) (q ^ a * q ^ k)
          simpa only [norm_one] using this
        simp only [f]; linarith
      exact mul_le_mul ih hfac (hf_pos k).le (norm_nonneg _)
  rw [norm_inv]
  exact inv_anti₀ hP_pos hlow

/-- Helper: a series of functions holomorphic on the open unit disc, bounded uniformly on each
closed disc `‖q‖ ≤ r < 1` by a summable sequence, defines a holomorphic function on the disc. -/
private theorem differentiableOn_disc_of_norm_le {g : ℕ → ℂ → ℂ}
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (g n) {q : ℂ | ‖q‖ < 1})
    (hbound : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ q : ℂ, ‖q‖ ≤ r → ‖g n q‖ ≤ u n) :
    DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) {q : ℂ | ‖q‖ < 1} := by
  intro q₀ hq₀
  change ‖q₀‖ < 1 at hq₀
  let r : ℝ := (‖q₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by simp only [r]; linarith [norm_nonneg q₀]
  have hr1 : r < 1 := by simp only [r]; linarith
  have hq0_ball : q₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; simp only [r]; linarith
  obtain ⟨u, hu_sum, hu_le⟩ := hbound r hr0 hr1
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, g n q)
      (fun q ↦ ∑' n : ℕ, g n q) Filter.atTop (Metric.ball (0 : ℂ) r) :=
    tendstoUniformlyOn_tsum hu_sum fun n q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact hu_le n q hq.le
  have hdiff_ball : DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) (Metric.ball (0 : ℂ) r) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball
    refine DifferentiableOn.fun_sum fun n _ ↦ (hdiff n).mono fun q hq ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hq
    exact hq.trans hr1
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hq0_ball)).differentiableWithinAt

private theorem differentiableOn_qPochhammer_pow (a k : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammer (q ^ a) q k) {q : ℂ | ‖q‖ < 1} := by
  have hd : Differentiable ℂ (fun q : ℂ ↦ qPochhammer (q ^ a) q k) := by
    induction k with
    | zero =>
      simp only [MockTheta.BaileyChain.qPochhammer_zero]
      exact differentiable_const 1
    | succ k ih =>
      simp_rw [MockTheta.BaileyChain.qPochhammer_succ_right]
      exact ih.mul (by fun_prop)
  exact hd.differentiableOn

private theorem qPochhammer_pow_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ}
    (ha : 1 ≤ a) (k : ℕ) : qPochhammer (q ^ a) q k ≠ 0 := by
  apply MockTheta.BaileyChain.qPochhammer_ne_zero
  intro j _ hj
  have h1 : ‖q ^ a * q ^ j‖ = 1 := by rw [hj, norm_one]
  rw [norm_mul, norm_pow, norm_pow, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + j) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

/-- **Lemma 5.1.2** (`p4:lem:euler`). Termwise quotient identities, Eulerian rewritings of
`ℱ₀, ℱ₁, ℱ₂` via `β^♭, β^♯`, absolute and locally uniform convergence on `{q : ℂ | ‖q‖ < 1}`,
and holomorphy on the open unit disc. -/
theorem F_eulerian :
    (∀ {q : ℂ}, ‖q‖ < 1 →
      (∀ n : ℕ, 1 / qPochhammer (q ^ (n + 1)) q n = betaFlat q n) ∧
      (∀ n : ℕ, 1 / qPochhammer (q ^ (n + 1)) q (n + 1) = betaSharp q n) ∧
      (∀ n : ℕ, 1 ≤ n →
        1 / qPochhammer (q ^ n) q n = qPochhammer q q (n - 1) / qPochhammer q q (2 * n - 1)) ∧
      F0 q = ∑' n : ℕ, q ^ (n ^ 2) * betaFlat q n ∧
      F1 q = q * ∑' n : ℕ, (q ^ 2) ^ n * q ^ (n ^ 2) * betaSharp q n ∧
      F2 q = ∑' n : ℕ, q ^ n * q ^ (n ^ 2) * betaSharp q n ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)‖)) ∧
    DifferentiableOn ℂ F0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F2 {q : ℂ | ‖q‖ < 1} := by
  refine ⟨fun {q} hq ↦ ?_, ?_, ?_, ?_⟩
  · have hq_flat : ∀ n : ℕ, 1 / qPochhammer (q ^ (n + 1)) q n = betaFlat q n := by
      intro n
      unfold betaFlat
      have hsp := MockTheta.BaileyChain.qPochhammer_add q q n n
      rw [show n + n = 2 * n by omega, ← pow_succ'] at hsp
      have hne1 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n)
      have hne2 := qPochhammer_pow_ne_zero_of_norm_lt_one hq (a := n + 1) (by omega) n
      rw [div_eq_div_iff hne2 hne1, one_mul, hsp, mul_comm]
    have hq_sharp : ∀ n : ℕ, 1 / qPochhammer (q ^ (n + 1)) q (n + 1) = betaSharp q n := by
      intro n
      unfold betaSharp
      have hsp := MockTheta.BaileyChain.qPochhammer_add q q n (n + 1)
      rw [show n + (n + 1) = 2 * n + 1 by omega, ← pow_succ'] at hsp
      have hne1 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n + 1)
      have hne2 := qPochhammer_pow_ne_zero_of_norm_lt_one hq (a := n + 1) (by omega) (n + 1)
      rw [div_eq_div_iff hne2 hne1, one_mul, hsp, mul_comm]
    have hq_shift : ∀ n : ℕ, 1 ≤ n →
        1 / qPochhammer (q ^ n) q n = qPochhammer q q (n - 1) / qPochhammer q q (2 * n - 1) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have h := hq_sharp m
      unfold betaSharp at h
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h
    have hF0 : F0 q = ∑' n : ℕ, q ^ (n ^ 2) * betaFlat q n := by
      unfold F0
      refine tsum_congr fun n ↦ ?_
      rw [div_eq_mul_one_div, hq_flat]
    have hF1 : F1 q = q * ∑' n : ℕ, (q ^ 2) ^ n * q ^ (n ^ 2) * betaSharp q n := by
      unfold F1
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [div_eq_mul_one_div, hq_sharp]
      have hp : q ^ ((n + 1) ^ 2) = q * ((q ^ 2) ^ n * q ^ (n ^ 2)) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
      rw [hp]; ring
    have hF2 : F2 q = ∑' n : ℕ, q ^ n * q ^ (n ^ 2) * betaSharp q n := by
      unfold F2
      refine tsum_congr fun n ↦ ?_
      rw [div_eq_mul_one_div, hq_sharp, pow_add, mul_comm (q ^ (n ^ 2))]
    obtain ⟨M, _, hM⟩ := qPochhammer_pow_inv_norm_bdd (norm_nonneg q) hq
    have hgeom : Summable (fun n : ℕ ↦ M * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M
    have hs0 : Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow (by norm_num) n)
      calc
        ‖q‖ ^ (n ^ 2) * ‖(qPochhammer (q ^ (n + 1)) q n)⁻¹‖
          ≤ ‖q‖ ^ n * M :=
            mul_le_mul hqp (hM q le_rfl (n + 1) n (by omega)) (norm_nonneg _)
              (pow_nonneg (norm_nonneg q) n)
        _ = M * ‖q‖ ^ n := mul_comm _ _
    have hs1 : Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc
        ‖q‖ ^ ((n + 1) ^ 2) * ‖(qPochhammer (q ^ (n + 1)) q (n + 1))⁻¹‖
          ≤ ‖q‖ ^ n * M :=
            mul_le_mul hqp (hM q le_rfl (n + 1) (n + 1) (by omega)) (norm_nonneg _)
              (pow_nonneg (norm_nonneg q) n)
        _ = M * ‖q‖ ^ n := mul_comm _ _
    have hs2 : Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc
        ‖q‖ ^ (n ^ 2 + n) * ‖(qPochhammer (q ^ (n + 1)) q (n + 1))⁻¹‖
          ≤ ‖q‖ ^ n * M :=
            mul_le_mul hqp (hM q le_rfl (n + 1) (n + 1) (by omega)) (norm_nonneg _)
              (pow_nonneg (norm_nonneg q) n)
        _ = M * ‖q‖ ^ n := mul_comm _ _
    exact ⟨hq_flat, hq_sharp, hq_shift, hF0, hF1, hF2, hs0, hs1, hs2⟩
  · refine differentiableOn_disc_of_norm_le (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
    · refine ((differentiable_id.pow (n ^ 2)).differentiableOn).div
        (differentiableOn_qPochhammer_pow (n + 1) n) fun q hq ↦
        qPochhammer_pow_ne_zero_of_norm_lt_one hq (by omega) n
    · obtain ⟨M, _, hM⟩ := qPochhammer_pow_inv_norm_bdd hr0 hr1
      refine ⟨fun n ↦ M * r ^ n, (summable_geometric_of_lt_one hr0 hr1).mul_left M, fun n q hqr ↦ ?_⟩
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (n ^ 2) ≤ r ^ n :=
        (pow_le_pow_left₀ (norm_nonneg q) hqr _).trans
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_self_pow (by norm_num) n))
      calc
        ‖q‖ ^ (n ^ 2) * ‖(qPochhammer (q ^ (n + 1)) q n)⁻¹‖
          ≤ r ^ n * M := mul_le_mul hqp (hM q hqr (n + 1) n (by omega)) (norm_nonneg _)
            (pow_nonneg hr0 n)
        _ = M * r ^ n := mul_comm _ _
  · refine differentiableOn_disc_of_norm_le (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
    · refine ((differentiable_id.pow ((n + 1) ^ 2)).differentiableOn).div
        (differentiableOn_qPochhammer_pow (n + 1) (n + 1)) fun q hq ↦
        qPochhammer_pow_ne_zero_of_norm_lt_one hq (by omega) (n + 1)
    · obtain ⟨M, _, hM⟩ := qPochhammer_pow_inv_norm_bdd hr0 hr1
      refine ⟨fun n ↦ M * r ^ n, (summable_geometric_of_lt_one hr0 hr1).mul_left M, fun n q hqr ↦ ?_⟩
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ ((n + 1) ^ 2) ≤ r ^ n :=
        (pow_le_pow_left₀ (norm_nonneg q) hqr _).trans
          (pow_le_pow_of_le_one hr0 hr1.le (by nlinarith))
      calc
        ‖q‖ ^ ((n + 1) ^ 2) * ‖(qPochhammer (q ^ (n + 1)) q (n + 1))⁻¹‖
          ≤ r ^ n * M := mul_le_mul hqp (hM q hqr (n + 1) (n + 1) (by omega)) (norm_nonneg _)
            (pow_nonneg hr0 n)
        _ = M * r ^ n := mul_comm _ _
  · refine differentiableOn_disc_of_norm_le (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
    · refine ((differentiable_id.pow (n ^ 2 + n)).differentiableOn).div
        (differentiableOn_qPochhammer_pow (n + 1) (n + 1)) fun q hq ↦
        qPochhammer_pow_ne_zero_of_norm_lt_one hq (by omega) (n + 1)
    · obtain ⟨M, _, hM⟩ := qPochhammer_pow_inv_norm_bdd hr0 hr1
      refine ⟨fun n ↦ M * r ^ n, (summable_geometric_of_lt_one hr0 hr1).mul_left M, fun n q hqr ↦ ?_⟩
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (n ^ 2 + n) ≤ r ^ n :=
        (pow_le_pow_left₀ (norm_nonneg q) hqr _).trans
          (pow_le_pow_of_le_one hr0 hr1.le (by nlinarith))
      calc
        ‖q‖ ^ (n ^ 2 + n) * ‖(qPochhammer (q ^ (n + 1)) q (n + 1))⁻¹‖
          ≤ r ^ n * M := mul_le_mul hqp (hM q hqr (n + 1) (n + 1) (by omega)) (norm_nonneg _)
            (pow_nonneg hr0 n)
        _ = M * r ^ n := mul_comm _ _

end MockTheta.SeventhOrder
