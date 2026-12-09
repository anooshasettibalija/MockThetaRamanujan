import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder

/-!
# Convergence and holomorphy of the ten fifth order functions

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.1 Ramanujan's ten fifth order functions (Lemma `p5:lem:fifth-conv`).

Absolute and locally uniform convergence and holomorphy of Ramanujan's ten fifth-order mock theta
functions on the open unit disc `‖q‖ < 1`.

## Main declarations
* `MockTheta.FifthOrder.Fifth.hasSum` — Lemma `p5:lem:fifth-conv` (convergence).
* `MockTheta.FifthOrder.Fifth.analyticAt` — Lemma `p5:lem:fifth-conv` (holomorphy).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.1.4`.

The ten functions `f0, f1, F0, F1, psi0, psi1, phi0, phi1, chi0, chi1` (`p5:def:fifth-order` /
`p6:def:fifth`, row 7.3.2) are declared once in `MockTheta.Kernel.FifthOrder` (namespace
`MockTheta.SeventeenFunctions.Fifth`) and imported here.
-/

namespace MockTheta.FifthOrder.Fifth

open Filter Topology
open MockTheta.BaileyChain (qPochhammer)
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1 chi0 chi1)

/-! ### Helper lemmas for Row 6.1.4 -/

private theorem qPochhammer_unit_pow_ne_zero {q s : ℂ} (hq : ‖q‖ < 1) (hs : ‖s‖ = 1)
    {a d : ℕ} (ha : 1 ≤ a) (_hd : 1 ≤ d) (k : ℕ) :
    qPochhammer (s * q ^ a) (q ^ d) k ≠ 0 := by
  apply MockTheta.BaileyChain.qPochhammer_ne_zero
  intro j _ hj
  have h1 : ‖s * q ^ a * (q ^ d) ^ j‖ = 1 := by rw [hj, norm_one]
  rw [norm_mul, norm_mul, hs, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + d * j) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private theorem qPochhammer_unit_inv_norm_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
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

private theorem qPochhammer_unit_norm_bdd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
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

private theorem differentiableOn_qPochhammer_unit (s : ℂ) (a d k : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammer (s * q ^ a) (q ^ d) k) {q : ℂ | ‖q‖ < 1} := by
  have hd : Differentiable ℂ (fun q : ℂ ↦ qPochhammer (s * q ^ a) (q ^ d) k) := by
    induction k with
    | zero =>
      simp only [MockTheta.BaileyChain.qPochhammer_zero]
      exact differentiable_const 1
    | succ k ih =>
      simp_rw [MockTheta.BaileyChain.qPochhammer_succ_right]
      exact ih.mul (by fun_prop)
  exact hd.differentiableOn

private theorem weierstrass_disc {g : ℕ → ℂ → ℂ}
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (g n) {q : ℂ | ‖q‖ < 1})
    (hbound : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ q : ℂ, ‖q‖ ≤ r → ‖g n q‖ ≤ u n) :
    (∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖g n q‖)) ∧
    TendstoLocallyUniformlyOn (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, g n q)
      (fun q ↦ ∑' n : ℕ, g n q) atTop {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) {q : ℂ | ‖q‖ < 1} := by
  have hsum : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖g n q‖) := by
    intro q hq
    obtain ⟨u, hu_sum, hu_le⟩ := hbound ‖q‖ (norm_nonneg q) hq
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hu_le n q le_rfl) hu_sum
  have hball : ∀ q₀ : ℂ, ‖q₀‖ < 1 →
      ∃ r : ℝ, q₀ ∈ Metric.ball (0 : ℂ) r ∧ Metric.ball (0 : ℂ) r ⊆ {q : ℂ | ‖q‖ < 1} ∧
        TendstoUniformlyOn (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, g n q)
          (fun q ↦ ∑' n : ℕ, g n q) atTop (Metric.ball (0 : ℂ) r) := by
    intro q₀ hq₀
    let r : ℝ := (‖q₀‖ + 1) / 2
    have hr0 : 0 ≤ r := by simp only [r]; linarith [norm_nonneg q₀]
    have hr1 : r < 1 := by simp only [r]; linarith
    have hq0_mem : q₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; simp only [r]; linarith
    have hsub : Metric.ball (0 : ℂ) r ⊆ {q : ℂ | ‖q‖ < 1} := by
      intro q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      change ‖q‖ < 1; linarith
    obtain ⟨u, hu_sum, hu_le⟩ := hbound r hr0 hr1
    have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, g n q)
        (fun q ↦ ∑' n : ℕ, g n q) atTop (Metric.ball (0 : ℂ) r) :=
      tendstoUniformlyOn_tsum hu_sum fun n q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hq
        exact hu_le n q hq.le
    exact ⟨r, hq0_mem, hsub, hunif⟩
  refine ⟨hsum, ?_, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_lt_norm_one]
    intro K hK_sub hK_comp
    by_cases hK_ne : K.Nonempty
    · obtain ⟨q₀, hq₀_K, hq₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hq₀_lt : ‖q₀‖ < 1 := hK_sub hq₀_K
      obtain ⟨u, hu_sum, hu_le⟩ := hbound ‖q₀‖ (norm_nonneg q₀) hq₀_lt
      exact tendstoUniformlyOn_tsum hu_sum fun n q hq ↦ hu_le n q (hq₀_max hq)
    · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]
      exact tendstoUniformlyOn_empty
  · intro q₀ hq₀
    change ‖q₀‖ < 1 at hq₀
    obtain ⟨r, hq0_mem, hsub, hunif⟩ := hball q₀ hq₀
    have hd_ball : DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) (Metric.ball (0 : ℂ) r) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦ (hdiff n).mono hsub)
        Metric.isOpen_ball
    exact (hd_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hq0_mem)).differentiableWithinAt
where
  isOpen_lt_norm_one : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const

private theorem weierstrass_div_series (s : ℂ) (hs : ‖s‖ = 1) (E a d k : ℕ → ℕ)
    (hE : ∀ n, n ≤ E n) (ha : ∀ n, 1 ≤ a n) (hd : ∀ n, 1 ≤ d n) :
    let g : ℕ → ℂ → ℂ := fun n q ↦ q ^ E n / qPochhammer (s * q ^ a n) (q ^ d n) (k n)
    (∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖g n q‖)) ∧
    TendstoLocallyUniformlyOn (fun (S : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ S, g n q)
      (fun q ↦ ∑' n : ℕ, g n q) atTop {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · refine ((differentiable_id.pow (E n)).differentiableOn).div
      (differentiableOn_qPochhammer_unit s (a n) (d n) (k n)) fun q hq ↦
      qPochhammer_unit_pow_ne_zero hq hs (ha n) (hd n) (k n)
  · obtain ⟨M, _, hM⟩ := qPochhammer_unit_inv_norm_bdd hr0 hr1
    refine ⟨fun n ↦ M * r ^ n, (summable_geometric_of_lt_one hr0 hr1).mul_left M, fun n q hqr ↦ ?_⟩
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    have hqp : ‖q‖ ^ E n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr _).trans (pow_le_pow_of_le_one hr0 hr1.le (hE n))
    calc
      ‖q‖ ^ E n * ‖(qPochhammer (s * q ^ a n) (q ^ d n) (k n))⁻¹‖
        ≤ r ^ n * M := mul_le_mul hqp (hM q s hqr hs (a n) (d n) (k n) (ha n) (hd n))
            (norm_nonneg _) (pow_nonneg hr0 n)
      _ = M * r ^ n := mul_comm _ _

private theorem weierstrass_mul_series (s : ℂ) (hs : ‖s‖ = 1) (E a d k : ℕ → ℕ)
    (hE : ∀ n, n ≤ E n) (ha : ∀ n, 1 ≤ a n) (hd : ∀ n, 1 ≤ d n) :
    let g : ℕ → ℂ → ℂ := fun n q ↦ q ^ E n * qPochhammer (s * q ^ a n) (q ^ d n) (k n)
    (∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖g n q‖)) ∧
    TendstoLocallyUniformlyOn (fun (S : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ S, g n q)
      (fun q ↦ ∑' n : ℕ, g n q) atTop {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ (fun q ↦ ∑' n : ℕ, g n q) {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · exact ((differentiable_id.pow (E n)).differentiableOn).mul
      (differentiableOn_qPochhammer_unit s (a n) (d n) (k n))
  · obtain ⟨M, _, hM⟩ := qPochhammer_unit_norm_bdd hr0 hr1
    refine ⟨fun n ↦ M * r ^ n, (summable_geometric_of_lt_one hr0 hr1).mul_left M, fun n q hqr ↦ ?_⟩
    rw [norm_mul, norm_pow]
    have hqp : ‖q‖ ^ E n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr _).trans (pow_le_pow_of_le_one hr0 hr1.le (hE n))
    calc
      ‖q‖ ^ E n * ‖qPochhammer (s * q ^ a n) (q ^ d n) (k n)‖
        ≤ r ^ n * M := mul_le_mul hqp (hM q s hqr hs (a n) (d n) (k n) (ha n) (hd n))
            (norm_nonneg _) (pow_nonneg hr0 n)
      _ = M * r ^ n := mul_comm _ _

private theorem ten_series_props :
    (∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) / qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2 + n) / qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1)‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ n / qPochhammer (q ^ (n + 1)) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1)‖)) ∧
    (TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2) / qPochhammer (-q) q n)
      f0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2 + n) / qPochhammer (-q) q n)
      f1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n)
      F0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1))
      F1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n)
      psi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n)
      psi1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n)
      phi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n)
      phi1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ n / qPochhammer (q ^ (n + 1)) q n)
      chi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1))
      chi1 atTop {q : ℂ | ‖q‖ < 1}) ∧
    (DifferentiableOn ℂ f0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ f1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ psi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ psi1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ phi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ phi1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ chi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ chi1 {q : ℂ | ‖q‖ < 1}) := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hf0 := weierstrass_div_series (-1) hm1 (fun n ↦ n ^ 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun n ↦ n)
    (fun n ↦ Nat.le_self_pow (by norm_num) n) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hf1 := weierstrass_div_series (-1) hm1 (fun n ↦ n ^ 2 + n) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun n ↦ n) (fun n ↦ by omega) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hF0 := weierstrass_div_series 1 h1 (fun n ↦ 2 * n ^ 2) (fun _ ↦ 1) (fun _ ↦ 2) (fun n ↦ n)
    (fun n ↦ by have := Nat.le_self_pow (by norm_num : 2 ≠ 0) n; omega)
    (fun _ ↦ le_rfl) (fun _ ↦ by omega)
  have hF1 := weierstrass_div_series 1 h1 (fun n ↦ 2 * n ^ 2 + 2 * n) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun n ↦ n + 1) (fun n ↦ by omega) (fun _ ↦ le_rfl) (fun _ ↦ by omega)
  have hpsi0 := weierstrass_mul_series (-1) hm1 (fun n ↦ (n + 1) * (n + 2) / 2) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun n ↦ n) (fun n ↦ by
      have : 2 * n ≤ (n + 1) * (n + 2) := by nlinarith
      omega)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hpsi1 := weierstrass_mul_series (-1) hm1 (fun n ↦ n * (n + 1) / 2) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun n ↦ n) (fun n ↦ by
      have : 2 * n ≤ n * (n + 1) := by cases n with | zero => simp | succ m => nlinarith
      omega)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hphi0 := weierstrass_mul_series (-1) hm1 (fun n ↦ n ^ 2) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun n ↦ n) (fun n ↦ Nat.le_self_pow (by norm_num) n) (fun _ ↦ le_rfl) (fun _ ↦ by omega)
  have hphi1 := weierstrass_mul_series (-1) hm1 (fun n ↦ (n + 1) ^ 2) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun n ↦ n) (fun n ↦ by nlinarith) (fun _ ↦ le_rfl) (fun _ ↦ by omega)
  have hchi0 := weierstrass_div_series 1 h1 (fun n ↦ n) (fun n ↦ n + 1) (fun _ ↦ 1) (fun n ↦ n)
    (fun _ ↦ le_rfl) (fun _ ↦ by omega) (fun _ ↦ le_rfl)
  have hchi1 := weierstrass_div_series 1 h1 (fun n ↦ n) (fun n ↦ n + 1) (fun _ ↦ 1)
    (fun n ↦ n + 1) (fun _ ↦ le_rfl) (fun _ ↦ by omega) (fun _ ↦ le_rfl)
  simp only [pow_one, one_mul, neg_one_mul] at hf0 hf1 hF0 hF1 hpsi0 hpsi1 hphi0 hphi1 hchi0 hchi1
  refine ⟨fun q hq ↦ ⟨hf0.1 q hq, hf1.1 q hq, hF0.1 q hq, hF1.1 q hq, hpsi0.1 q hq, hpsi1.1 q hq,
      hphi0.1 q hq, hphi1.1 q hq, hchi0.1 q hq, hchi1.1 q hq⟩,
    ⟨hf0.2.1, hf1.2.1, hF0.2.1, hF1.2.1, hpsi0.2.1, hpsi1.2.1, hphi0.2.1, hphi1.2.1,
      hchi0.2.1, hchi1.2.1⟩,
    ⟨hf0.2.2, hf1.2.2, hF0.2.2, hF1.2.2, hpsi0.2.2, hpsi1.2.2, hphi0.2.2, hphi1.2.2,
      hchi0.2.2, hchi1.2.2⟩⟩

/-! ### Row 6.1.4: Convergence and holomorphy of the ten fifth-order series (`p5:lem:fifth-conv`) -/

/-- **Lemma 6.1.4 (convergence)** (`p5:lem:fifth-conv`). Each of Ramanujan's ten fifth-order
series converges absolutely and locally uniformly on `{q : ℂ | ‖q‖ < 1}`. -/
theorem hasSum :
    (∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) / qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2 + n) / qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1)‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ n / qPochhammer (q ^ (n + 1)) q n‖) ∧
      Summable (fun n : ℕ ↦ ‖q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1)‖)) ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2) / qPochhammer (-q) q n)
      f0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2 + n) / qPochhammer (-q) q n)
      f1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n)
      F0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1))
      F1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n)
      psi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦
        ∑ n ∈ s, q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n)
      psi1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n)
      phi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n)
      phi1 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ n / qPochhammer (q ^ (n + 1)) q n)
      chi0 atTop {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) ↦ ∑ n ∈ s, q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1))
      chi1 atTop {q : ℂ | ‖q‖ < 1} :=
  ⟨ten_series_props.1, ten_series_props.2.1⟩

/-- **Lemma 6.1.4 (holomorphy)** (`p5:lem:fifth-conv`). Each of Ramanujan's ten fifth-order
mock theta functions is holomorphic on `{q : ℂ | ‖q‖ < 1}`. -/
theorem analyticAt :
    DifferentiableOn ℂ f0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ f1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ F1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ psi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ psi1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ phi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ phi1 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ chi0 {q : ℂ | ‖q‖ < 1} ∧
    DifferentiableOn ℂ chi1 {q : ℂ | ‖q‖ < 1} :=
  ten_series_props.2.2

end MockTheta.FifthOrder.Fifth
