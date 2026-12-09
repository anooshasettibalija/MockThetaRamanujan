import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.LerchSums.Theta
import MockTheta.BaileyChain.Bailey

/-!
# The theta quotients `j(x, q)`: elementary toolkit

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.2 The theta quotients `j(x,q)`: elementary toolkit.

Defines Hickerson's theta quotients `j(x, q)`, `J_{a,m}`, `J̄_{a,m}`, `J_m` (`p9:def:j`) and
proves their zeros (`p9:lem:jzeros`), the elementary rules (`p9:lem:jbasic`), the exponent
function principle for products of `q`-Pochhammer symbols (`p9:lem:expfun`), and the four
product identities `(P1)`–`(P4)` (`p9:lem:four-prod`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.j`, `J`, `Jbar`, `Jprod` — the theta quotients.
* `MockTheta.MockThetaConjectures.Hickerson.j_zeros` — zeros of `j`.
* `MockTheta.MockThetaConjectures.Hickerson.j_basic`, `J_rules` — elementary rules.
* `MockTheta.MockThetaConjectures.Hickerson.exponent_function_principle` — the exponent function principle.
* `MockTheta.MockThetaConjectures.Hickerson.product_identities` — `(P1)`–`(P4)`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.2.1`, `10.2.2`,
`10.2.3`, `10.2.4`, `10.2.5`.
-/

namespace MockTheta.MockThetaConjectures.Hickerson

open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

/-! ### Row 10.2.1: Definition of `j`, `J`, `Jbar`, `Jprod` (`p9:def:j`) -/

/-- **Definition 10.2.1** (`p9:def:j`). For `x, q : ℂ`,
`j(x, q) := (x; q)_∞ (q / x; q)_∞ (q; q)_∞`. -/
noncomputable def j (x q : ℂ) : ℂ :=
  qPochhammerInf x q * qPochhammerInf (q / x) q * qPochhammerInf q q

/-- **Definition 10.2.1 (`J_{a,m}`)** (`p9:def:j`). For `a : ℤ`, `m : ℕ`, `q : ℂ`,
`J a m q := j (q ^ a) (q ^ m)`. -/
noncomputable def J (a : ℤ) (m : ℕ) (q : ℂ) : ℂ :=
  j (q ^ a) (q ^ m)

/-- **Definition 10.2.1 (`J̄_{a,m}`)** (`p9:def:j`). For `a : ℤ`, `m : ℕ`, `q : ℂ`,
`Jbar a m q := j (-q ^ a) (q ^ m)`. -/
noncomputable def Jbar (a : ℤ) (m : ℕ) (q : ℂ) : ℂ :=
  j (-q ^ a) (q ^ m)

/-- **Definition 10.2.1 (`J_m`)** (`p9:def:j`). For `m : ℕ`, `q : ℂ`,
`Jprod m q := (q^m; q^m)_∞`. -/
noncomputable def Jprod (m : ℕ) (q : ℂ) : ℂ :=
  qPochhammerInf (q ^ m) (q ^ m)

/-! ### Row 10.2.2: Zeros of `j` (`p9:lem:jzeros`) -/

private theorem zpow_inj_of_norm_lt_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {a b : ℤ}
    (h : q ^ a = q ^ b) : a = b := by
  have hnorm : ‖q‖ ^ a = ‖q‖ ^ b := by rw [← norm_zpow, ← norm_zpow, h]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict : ‖q‖ ^ b < ‖q‖ ^ a := by
      have hpos : 0 < b - a := by omega
      have hmul : ‖q‖ ^ b = ‖q‖ ^ a * ‖q‖ ^ (b - a) := by
        rw [← zpow_add₀ hq0.ne', add_sub_cancel]
      have hlt1 : ‖q‖ ^ (b - a) < 1 := by
        have hnat : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
        rw [← hnat, zpow_natCast]
        exact pow_lt_one₀ hq0.le hq1 (by omega)
      have ha_pos : 0 < ‖q‖ ^ a := zpow_pos hq0 a
      nlinarith
    linarith
  · have hstrict : ‖q‖ ^ a < ‖q‖ ^ b := by
      have hpos : 0 < a - b := by omega
      have hmul : ‖q‖ ^ a = ‖q‖ ^ b * ‖q‖ ^ (a - b) := by
        rw [← zpow_add₀ hq0.ne', add_sub_cancel]
      have hlt1 : ‖q‖ ^ (a - b) < 1 := by
        have hnat : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
        rw [← hnat, zpow_natCast]
        exact pow_lt_one₀ hq0.le hq1 (by omega)
      have hb_pos : 0 < ‖q‖ ^ b := zpow_pos hq0 b
      nlinarith
    linarith

private theorem compact_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖x‖ ≤ C := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖x₀‖, norm_nonneg x₀, fun x hx ↦ hx₀ hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩

private theorem compact_inv_norm_bound {K : Set ℂ} (hKU : K ⊆ {x : ℂ | x ≠ 0}) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖x‖⁻¹ ≤ C := by
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun x : ℂ ↦ ‖x‖⁻¹) K :=
      continuous_norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (hKU hx)
    obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hcont
    exact ⟨‖x₀‖⁻¹, inv_nonneg.mpr (norm_nonneg x₀), fun x hx ↦ hx₀ hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩

/-- **Lemma 10.2.2** (`p9:lem:jzeros`). For `0 < ‖q‖ < 1`:
1. `x ↦ j(x, q)` is holomorphic on `ℂˣ = {x | x ≠ 0}`;
2. its zeros on `ℂˣ` are exactly `q^k` (`k ∈ ℤ`);
3. every zero `x = q^k` is simple (`deriv (j · q) (q^k) ≠ 0`);
4. `Jprod m q = (q^m; q^m)_∞ ≠ 0` for every `m ≥ 1`. -/
theorem j_zeros {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun x ↦ j x q) {x : ℂ | x ≠ 0} ∧
    (∀ {x : ℂ}, x ≠ 0 → (j x q = 0 ↔ ∃ k : ℤ, x = q ^ k)) ∧
    (∀ k : ℤ, deriv (fun x ↦ j x q) (q ^ k) ≠ 0) ∧
    (∀ m : ℕ, 1 ≤ m → Jprod m q ≠ 0) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  set U : Set ℂ := {x : ℂ | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  let a1 : ℕ → ℂ → ℂ := fun n x ↦ -(x * q ^ n)
  let a2 : ℕ → ℂ → ℂ := fun n x ↦ -(q / x * q ^ n)
  have ha1_diff : ∀ n : ℕ, DifferentiableOn ℂ (a1 n) U := fun n ↦
    ((differentiable_id.mul (differentiable_const (q ^ n))).neg).differentiableOn
  have ha2_diff : ∀ n : ℕ, DifferentiableOn ℂ (a2 n) U := fun n ↦ by
    refine (((differentiableOn_const q).div differentiableOn_id fun x hx ↦ hx).mul
      (differentiableOn_const (q ^ n))).neg
  have ha1_sum : ∀ K ⊆ U, IsCompact K →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ x ∈ K, ‖a1 n x‖ ≤ M n := by
    intro K _ hK
    obtain ⟨C, hC0, hC⟩ := compact_norm_bound hK
    refine ⟨fun n ↦ C * ‖q‖ ^ n,
      (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left C, fun n x hx ↦ ?_⟩
    simp only [a1, norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC x hx) (pow_nonneg (norm_nonneg q) n)
  have ha2_sum : ∀ K ⊆ U, IsCompact K →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ x ∈ K, ‖a2 n x‖ ≤ M n := by
    intro K hKU hK
    obtain ⟨C, hC0, hC⟩ := compact_inv_norm_bound hKU hK
    refine ⟨fun n ↦ (C * ‖q‖) * ‖q‖ ^ n,
      (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left (C * ‖q‖), fun n x hx ↦ ?_⟩
    simp only [a2, norm_neg, norm_mul, norm_pow, div_eq_mul_inv, norm_inv]
    calc
      ‖q‖ * ‖x‖⁻¹ * ‖q‖ ^ n = ‖x‖⁻¹ * ‖q‖ * ‖q‖ ^ n := by ring
      _ ≤ C * ‖q‖ * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg q))
            (pow_nonneg (norm_nonneg q) n)
  have hP1_eq : ∀ x : ℂ, qPochhammerInf x q = ∏' n : ℕ, (1 + a1 n x) := fun x ↦ by
    simp only [qPochhammerInf, a1, sub_eq_add_neg]
  have hP2_eq : ∀ x : ℂ, qPochhammerInf (q / x) q = ∏' n : ℕ, (1 + a2 n x) := fun x ↦ by
    simp only [qPochhammerInf, a2, sub_eq_add_neg]
  have hP1_diff : DifferentiableOn ℂ (fun x ↦ qPochhammerInf x q) U := by
    simp_rw [hP1_eq]
    exact MockTheta.LerchSums.differentiableOn_tprod_one_add hU ha1_diff ha1_sum
  have hP2_diff : DifferentiableOn ℂ (fun x ↦ qPochhammerInf (q / x) q) U := by
    simp_rw [hP2_eq]
    exact MockTheta.LerchSums.differentiableOn_tprod_one_add hU ha2_diff ha2_sum
  have hj_diff : DifferentiableOn ℂ (fun x ↦ j x q) U := by
    simpa only [j] using (hP1_diff.fun_mul hP2_diff).fun_mul (differentiableOn_const _)
  have hJprod_ne : ∀ m : ℕ, 1 ≤ m → Jprod m q ≠ 0 := by
    intro m hm
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    exact MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hqm
  have hJ1_ne : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hP1_zero : ∀ {x : ℂ}, x ≠ 0 →
      (qPochhammerInf x q = 0 ↔ ∃ n : ℕ, x = q ^ (-(n : ℤ))) := by
    intro x hx
    rw [hP1_eq x, MockTheta.LerchSums.tprod_one_add_eq_zero_iff hU ha1_diff ha1_sum hx]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : x * q ^ n = 1 := by simp only [a1] at hn; linear_combination -hn
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left h1
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simp only [a1, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hqne), add_neg_cancel]
  have hP2_zero : ∀ {x : ℂ}, x ≠ 0 →
      (qPochhammerInf (q / x) q = 0 ↔ ∃ n : ℕ, x = q ^ ((n + 1 : ℕ) : ℤ)) := by
    intro x hx
    rw [hP2_eq x, MockTheta.LerchSums.tprod_one_add_eq_zero_iff hU ha2_diff ha2_sum hx]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : q / x * q ^ n = 1 := by simp only [a2] at hn; linear_combination -hn
      rw [zpow_natCast, pow_succ']
      have h2 : q * q ^ n = x := by
        have hq' : q * q ^ n / x = 1 := by rw [div_mul_eq_mul_div] at h1; exact h1
        simpa only [one_mul] using (div_eq_iff hx).mp hq'
      exact h2.symm
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simp only [a2, zpow_natCast, pow_succ']
      have hmul : q / (q * q ^ n) * q ^ n = 1 := by field_simp [hqne, pow_ne_zero n hqne]
      rw [hmul, add_neg_cancel]
  have hj_zero : ∀ {x : ℂ}, x ≠ 0 → (j x q = 0 ↔ ∃ k : ℤ, x = q ^ k) := by
    intro x hx
    simp only [j, mul_eq_zero, hJ1_ne, or_false, hP1_zero hx, hP2_zero hx]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨-(n : ℤ), rfl⟩
      · exact ⟨((n + 1 : ℕ) : ℤ), rfl⟩
    · rintro ⟨k, rfl⟩
      rcases le_or_gt k 0 with hk | hk
      · left; refine ⟨(-k).toNat, ?_⟩
        have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        rw [this, neg_neg]
      · right; refine ⟨(k - 1).toNat, ?_⟩
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; congr 1; omega
  have hsimple : ∀ k : ℤ, deriv (fun x ↦ j x q) (q ^ k) ≠ 0 := by
    intro k
    have hqk_mem : q ^ k ∈ U := zpow_ne_zero k hqne
    have hU0 : U ∈ nhds (q ^ k) := hU.mem_nhds hqk_mem
    have hd1 : DifferentiableAt ℂ (fun x ↦ qPochhammerInf x q) (q ^ k) :=
      hP1_diff.differentiableAt hU0
    have hd2 : DifferentiableAt ℂ (fun x ↦ qPochhammerInf (q / x) q) (q ^ k) :=
      hP2_diff.differentiableAt hU0
    have hderiv_j : deriv (fun x ↦ j x q) (q ^ k) =
        (deriv (fun x ↦ qPochhammerInf x q) (q ^ k) * qPochhammerInf (q / q ^ k) q +
          qPochhammerInf (q ^ k) q * deriv (fun x ↦ qPochhammerInf (q / x) q) (q ^ k)) *
          qPochhammerInf q q := by
      have hmul := (hd1.hasDerivAt.fun_mul hd2.hasDerivAt).mul_const (qPochhammerInf q q)
      simpa only [j] using hmul.deriv
    rw [hderiv_j]
    rcases le_or_gt k 0 with hk | hk
    · set m : ℕ := (-k).toNat
      have hm_eq : -(m : ℤ) = k := by
        have : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        omega
      have hP1_simp : qPochhammerInf (q ^ k) q = 0 ∧
          deriv (fun x ↦ qPochhammerInf x q) (q ^ k) ≠ 0 := by
        simp_rw [hP1_eq]
        refine MockTheta.LerchSums.tprod_one_add_simple_zero hU ha1_diff ha1_sum hqk_mem (k := m)
          ?_ ?_ ?_
        · simp only [a1, ← hm_eq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hqne),
            add_neg_cancel]
        · intro n hn h0
          apply hn
          have h1 : q ^ k * q ^ n = 1 := by simp only [a1] at h0; linear_combination -h0
          have h2 : q ^ (k + (n : ℤ)) = q ^ (0 : ℤ) := by
            rw [zpow_add₀ hqne, zpow_natCast, zpow_zero, h1]
          have h3 := zpow_inj_of_norm_lt_one hq0 hq1 h2
          omega
        · have hd : HasDerivAt (a1 m) (-(q ^ m)) (q ^ k) := by
            simpa [a1] using ((hasDerivAt_id (q ^ k)).mul_const (q ^ m)).fun_neg
          rw [hd.deriv]
          exact neg_ne_zero.mpr (pow_ne_zero m hqne)
      have hP2_ne : qPochhammerInf (q / q ^ k) q ≠ 0 := by
        rw [ne_eq, hP2_zero hqk_mem]
        rintro ⟨n, hn⟩
        have := zpow_inj_of_norm_lt_one hq0 hq1 hn
        omega
      rw [hP1_simp.1, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero hP1_simp.2 hP2_ne) hJ1_ne
    · set m : ℕ := (k - 1).toNat
      have hm_eq : ((m + 1 : ℕ) : ℤ) = k := by
        have : (m : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        push_cast; omega
      have hP2_simp : qPochhammerInf (q / q ^ k) q = 0 ∧
          deriv (fun x ↦ qPochhammerInf (q / x) q) (q ^ k) ≠ 0 := by
        simp_rw [hP2_eq]
        refine MockTheta.LerchSums.tprod_one_add_simple_zero hU ha2_diff ha2_sum hqk_mem (k := m)
          ?_ ?_ ?_
        · simp only [a2, ← hm_eq, zpow_natCast, pow_succ']
          have hmul : q / (q * q ^ m) * q ^ m = 1 := by field_simp [hqne, pow_ne_zero m hqne]
          rw [hmul, add_neg_cancel]
        · intro n hn h0
          apply hn
          have h1 : q / q ^ k * q ^ n = 1 := by simp only [a2] at h0; linear_combination -h0
          have h2 : q ^ ((n + 1 : ℕ) : ℤ) = q ^ k := by
            have : q ^ (n + 1) = q ^ k := by
              rw [pow_succ']
              have hdiv := (div_eq_iff hqk_mem).mp
                (show q * q ^ n / q ^ k = 1 by rw [div_mul_eq_mul_div] at h1; exact h1)
              simpa only [one_mul] using hdiv
            rwa [zpow_natCast]
          have h3 := zpow_inj_of_norm_lt_one hq0 hq1 h2
          omega
        · have hd_inv : HasDerivAt (fun x : ℂ ↦ x⁻¹) (-((q ^ k) ^ 2)⁻¹) (q ^ k) :=
            hasDerivAt_inv hqk_mem
          have hfun : a2 m = fun x ↦ -(q * q ^ m) * x⁻¹ := by
            funext x; simp only [a2, div_eq_mul_inv]; ring
          have hd : HasDerivAt (a2 m) (-(q * q ^ m) * -((q ^ k) ^ 2)⁻¹) (q ^ k) := by
            rw [hfun]; exact hd_inv.const_mul (-(q * q ^ m))
          rw [hd.deriv]
          exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hqne (pow_ne_zero m hqne)))
            (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hqk_mem)))
      have hP1_ne : qPochhammerInf (q ^ k) q ≠ 0 := by
        rw [ne_eq, hP1_zero hqk_mem]
        rintro ⟨n, hn⟩
        have := zpow_inj_of_norm_lt_one hq0 hq1 hn
        omega
      rw [hP2_simp.1, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero hP1_ne hP2_simp.2) hJ1_ne
  exact ⟨hj_diff, hj_zero, hsimple, hJprod_ne⟩

/-! ### Row 10.2.3: Elementary rules for `j` (`p9:lem:jbasic`) -/

theorem qPochhammerInf_even_odd {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p = qPochhammerInf a (p ^ 2) * qPochhammerInf (p * a) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ,
      qPochhammer a p (2 * N) = qPochhammer a (p ^ 2) N * qPochhammer (p * a) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right, ih,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right]
      have h1 : a * (p ^ 2) ^ N = a * p ^ (2 * N) := by rw [← pow_mul]
      have h2 : p * a * (p ^ 2) ^ N = a * p ^ (2 * N + 1) := by
        rw [← pow_mul, pow_succ']; ring
      rw [h1, h2]; ring
  have hL : Filter.Tendsto (fun N : ℕ ↦ qPochhammer a p (2 * N))
      Filter.atTop (nhds (qPochhammerInf a p)) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hR := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp2).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (p * a) hp2)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

theorem qPochhammerInf_split3 {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p =
      qPochhammerInf a (p ^ 3) * qPochhammerInf (p * a) (p ^ 3) *
        qPochhammerInf (p ^ 2 * a) (p ^ 3) := by
  have hp3 : ‖p ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hfin : ∀ N : ℕ,
      qPochhammer a p (3 * N) =
        qPochhammer a (p ^ 3) N * qPochhammer (p * a) (p ^ 3) N *
          qPochhammer (p ^ 2 * a) (p ^ 3) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = ((3 * N + 1) + 1) + 1 by omega,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right, ih,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right]
      have h1 : a * (p ^ 3) ^ N = a * p ^ (3 * N) := by rw [← pow_mul]
      have h2 : p * a * (p ^ 3) ^ N = a * p ^ (3 * N + 1) := by
        rw [← pow_mul, pow_succ']; ring
      have h3 : p ^ 2 * a * (p ^ 3) ^ N = a * p ^ (3 * N + 1 + 1) := by
        rw [← pow_mul, pow_succ', pow_succ']; ring
      rw [h1, h2, h3]; ring
  have hL : Filter.Tendsto (fun N : ℕ ↦ qPochhammer a p (3 * N))
      Filter.atTop (nhds (qPochhammerInf a p)) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hR := ((MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp3).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (p * a) hp3)).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (p ^ 2 * a) hp3)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

theorem qPochhammerInf_mul_neg {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p * qPochhammerInf (-a) p = qPochhammerInf (a ^ 2) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ,
      qPochhammer a p N * qPochhammer (-a) p N = qPochhammer (a ^ 2) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right]
      calc
        qPochhammer a p N * (1 - a * p ^ N) * (qPochhammer (-a) p N * (1 - -a * p ^ N))
          = (qPochhammer a p N * qPochhammer (-a) p N) *
              ((1 - a * p ^ N) * (1 - -a * p ^ N)) := by ring
        _ = qPochhammer (a ^ 2) (p ^ 2) N * (1 - a ^ 2 * (p ^ 2) ^ N) := by
            rw [ih, ← pow_mul, mul_comm 2 N, pow_mul]; ring
  have hL := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (-a) hp)
  have hR := MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (a ^ 2) hp2
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private theorem qPochhammerInf_peel {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p = (1 - a) * qPochhammerInf (p * a) p := by
  have h := MockTheta.BaileyChain.qPochhammerInf_split a hp 1
  simpa only [MockTheta.BaileyChain.qPochhammer_one, pow_one, mul_comm a p] using h

theorem j_mul_q {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    j (q * x) q = -x⁻¹ * j x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  by_cases hx1 : x = 1
  · subst hx1
    have h1 : j 1 q = 0 := ((j_zeros hq0 hq1).2.1 one_ne_zero).mpr ⟨0, by simp⟩
    have h2 : j (q * 1) q = 0 := ((j_zeros hq0 hq1).2.1 (by simp [hqne])).mpr ⟨1, by simp⟩
    rw [h1, h2, mul_zero]
  · have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have hpeel1 : qPochhammerInf x q = (1 - x) * qPochhammerInf (q * x) q :=
      qPochhammerInf_peel hq1
    have hpeel2 : qPochhammerInf (1 / x) q = (1 - 1 / x) * qPochhammerInf (q / x) q := by
      have h := qPochhammerInf_peel (a := 1 / x) hq1
      rwa [mul_one_div] at h
    have hdiv : q / (q * x) = 1 / x := by field_simp [hqne, hx]
    simp only [j, hdiv, hpeel1, hpeel2]
    have hrat : 1 - 1 / x = -x⁻¹ * (1 - x) := by field_simp [hx]; ring
    rw [hrat]; ring

theorem j_jtp {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    j x q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * x ^ n := by
  have _ := hq0
  rw [j, ← MockTheta.BaileyChain.jacobiTripleProduct hx hq1]
  refine tsum_congr fun n ↦ ?_
  have hnn : 0 ≤ n * (n - 1) / 2 :=
    Int.ediv_nonneg (by rcases le_or_gt n 0 with h | h <;> nlinarith) (by norm_num)
  rw [← zpow_natCast q, Int.toNat_of_nonneg hnn]

theorem j_symm {q x : ℂ} (hq0 : 0 < ‖q‖) (hx : x ≠ 0) : j (q / x) q = j x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hdiv : q / (q / x) = x := by field_simp [hqne, hx]
  simp only [j, hdiv]; ring

theorem j_div_q {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    j (x / q) q = -(x / q) * j x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hxq : x / q ≠ 0 := div_ne_zero hx hqne
  have h1 := j_mul_q hq0 hq1 hxq
  rw [mul_div_cancel₀ x hqne] at h1
  have hmul : -(x / q) * j x q = -(x / q) * (-(x / q)⁻¹ * j (x / q) q) := by rw [h1]
  rw [hmul]
  field_simp [hqne, hx]

theorem j_shift_zpow {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) (n : ℤ) :
    j (q ^ n * x) q = (-1 : ℂ) ^ n * q ^ (-(n * (n - 1) / 2)) * x ^ (-n) * j x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hdvd2 : ∀ k : ℤ, 2 ∣ k * (k - 1) := fun k ↦ by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by ring⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk1 : q ^ ((k : ℤ) + 1) * x = q * (q ^ (k : ℤ) * x) := by
      rw [zpow_add₀ hqne, zpow_one]; ring
    rw [hk1, j_mul_q hq0 hq1 (mul_ne_zero (zpow_ne_zero _ hqne) hx), ih]
    have htri : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2 = (k : ℤ) * ((k : ℤ) - 1) / 2 + k := by
      have h1 := Int.mul_ediv_cancel' (hdvd2 ((k : ℤ) + 1))
      have h2 := Int.mul_ediv_cancel' (hdvd2 (k : ℤ))
      linarith
    rw [htri, neg_add, zpow_add₀ hqne, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      neg_add, zpow_add₀ hx, zpow_neg_one, mul_inv, zpow_neg, zpow_neg, zpow_neg]
    ring
  | pred k ih =>
    have hkm1 : q ^ (-(k : ℤ) - 1) * x = (q ^ (-(k : ℤ)) * x) / q := by
      rw [sub_eq_add_neg, zpow_add₀ hqne, zpow_neg_one, div_eq_mul_inv]; ring
    rw [hkm1, j_div_q hq0 hq1 (mul_ne_zero (zpow_ne_zero _ hqne) hx), ih]
    have htri : (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2 =
        (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 + ((k : ℤ) + 1) := by
      have h1 := Int.mul_ediv_cancel' (hdvd2 (-(k : ℤ) - 1))
      have h2 := Int.mul_ediv_cancel' (hdvd2 (-(k : ℤ)))
      linarith
    have hxq_neg : x ^ (-(-(k : ℤ) - 1)) = x ^ (k : ℤ) * x := by
      rw [show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, zpow_add₀ hx, zpow_one]
    have hq_exp : q ^ (-((-(k : ℤ)) * (-(k : ℤ) - 1) / 2 + ((k : ℤ) + 1))) =
        q ^ (-((-(k : ℤ)) * (-(k : ℤ) - 1) / 2)) * q ^ (-(k : ℤ)) * q⁻¹ := by
      rw [neg_add, zpow_add₀ hqne, neg_add, zpow_add₀ hqne, zpow_neg_one, mul_assoc]
    have hm1_exp : (-1 : ℂ) ^ (-(k : ℤ) - 1) = -((-1 : ℂ) ^ (-(k : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg_one]; ring
    rw [htri, hxq_neg, hq_exp, hm1_exp, neg_neg, div_eq_mul_inv]
    ring

theorem J_rules {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℕ) (hm : 1 ≤ m) :
    Jprod m q = J m (3 * m) q ∧
    ∀ a : ℤ, J a m q = J ((m : ℤ) - a) m q ∧ J a m q = J (a + (m : ℤ)) m q * (-q ^ a) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm_0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; positivity
  have hqm_1 : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hqne
  refine ⟨?_, fun a ↦ ⟨?_, ?_⟩⟩
  · simp only [Jprod, J, j]
    rw [qPochhammerInf_split3 (a := q ^ m) (p := q ^ m) hqm_1]
    have h1 : (q ^ m) ^ 3 = q ^ (3 * m) := by rw [← pow_mul, mul_comm]
    have h2 : q ^ (m : ℤ) = q ^ m := zpow_natCast q m
    have h3 : q ^ m * q ^ m = q ^ (3 * m) / q ^ m := by
      rw [show 3 * m = m + m + m by omega, pow_add, pow_add]
      field_simp [hqm_ne]
    have h4 : (q ^ m) ^ 2 * q ^ m = q ^ (3 * m) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, h2, h3, h4]
  · simp only [J]
    have hdiv : q ^ m / q ^ a = q ^ ((m : ℤ) - a) := by
      rw [← zpow_natCast q m, zpow_sub₀ hqne]
    rw [← hdiv, j_symm hqm_0 (zpow_ne_zero a hqne)]
  · simp only [J]
    have hadd : q ^ (a + (m : ℤ)) = q ^ m * q ^ a := by
      rw [zpow_add₀ hqne, zpow_natCast, mul_comm]
    rw [hadd, j_mul_q hqm_0 hqm_1 (zpow_ne_zero a hqne)]
    have hqa : q ^ a ≠ 0 := zpow_ne_zero a hqne
    field_simp [hqa]

theorem pentagonal_j {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)) = Jprod 1 q ∧
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2)) = Jprod 1 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq3_1 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have h1 : Jprod 1 q = j q (q ^ 3) := by
    rw [(J_rules hq0 hq1 1 le_rfl).1]
    simp only [J, mul_one, Nat.cast_one, zpow_one]
  have he1 : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)) = Jprod 1 q := by
    rw [h1, j, ← MockTheta.BaileyChain.jacobiTripleProduct hqne hq3_1]
    refine tsum_congr fun n ↦ ?_
    have hnn : 0 ≤ n * (n - 1) / 2 :=
      Int.ediv_nonneg (by rcases le_or_gt n 0 with h | h <;> nlinarith) (by norm_num)
    have hdvd1 : 2 ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
    have hdvd2 : 2 ∣ n * (3 * n - 1) := by
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (3 * (m + m) - 1), by ring⟩
      · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
    rw [← zpow_natCast (q ^ 3), Int.toNat_of_nonneg hnn, ← zpow_natCast q 3, ← zpow_mul,
      mul_assoc, ← zpow_add₀ hqne]
    congr 2
    have hA := Int.mul_ediv_cancel' hdvd1
    have hB := Int.mul_ediv_cancel' hdvd2
    push_cast; linarith
  refine ⟨he1, ?_⟩
  rw [← he1]
  let eNeg : ℤ ≃ ℤ := Equiv.neg ℤ
  rw [← eNeg.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [eNeg, Equiv.neg_apply]
  have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [zpow_neg]
    have : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
      norm_num
    exact (eq_inv_of_mul_eq_one_left this).symm
  have hexp : (-n) * (3 * (-n) + 1) / 2 = n * (3 * n - 1) / 2 := by
    congr 1; ring
  rw [hsign, hexp]

theorem j_neg_eq {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0)
    (hnot : ¬ ∃ k : ℤ, x = q ^ k) :
    j (-x) q = (Jprod 1 q ^ 2 / Jprod 2 q) * (j (x ^ 2) (q ^ 2) / j x q) := by
  have hJ2_ne : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hjx_ne : j x q ≠ 0 := fun h0 ↦ hnot (((j_zeros hq0 hq1).2.1 hx).mp h0)
  have hmul : j x q * j (-x) q = Jprod 1 q ^ 2 / Jprod 2 q * j (x ^ 2) (q ^ 2) := by
    simp only [j, Jprod, pow_one]
    have h1 := qPochhammerInf_mul_neg (a := x) hq1
    have h2 : qPochhammerInf (q / x) q * qPochhammerInf (q / -x) q =
        qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2) := by
      have h := qPochhammerInf_mul_neg (a := q / x) hq1
      rwa [← div_neg, div_pow] at h
    have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := hJ2_ne
    rw [div_mul_eq_mul_div, eq_div_iff hJ2]
    calc
      qPochhammerInf x q * qPochhammerInf (q / x) q * qPochhammerInf q q *
          (qPochhammerInf (-x) q * qPochhammerInf (q / -x) q * qPochhammerInf q q) *
          qPochhammerInf (q ^ 2) (q ^ 2)
        = (qPochhammerInf x q * qPochhammerInf (-x) q) *
            (qPochhammerInf (q / x) q * qPochhammerInf (q / -x) q) *
            qPochhammerInf q q ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) := by ring
      _ = qPochhammerInf q q ^ 2 *
            (qPochhammerInf (x ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / x ^ 2) (q ^ 2) *
              qPochhammerInf (q ^ 2) (q ^ 2)) := by rw [h1, h2]; ring
  rw [mul_div_assoc', eq_div_iff hjx_ne, mul_comm (j (-x) q)]
  exact hmul

theorem j_neg_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    j (-1) q = 2 * Jprod 2 q ^ 2 / Jprod 1 q := by
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 (by omega)
  simp only [j, Jprod, pow_one, div_neg, div_one]
  have hpeel : qPochhammerInf (-1) q = 2 * qPochhammerInf (-q) q := by
    have h := qPochhammerInf_peel (a := -1) hq1
    have h1 : (1 : ℂ) - -1 = 2 := by norm_num
    rw [h1, mul_neg_one] at h
    exact h
  have hneg : qPochhammerInf q q * qPochhammerInf (-q) q = qPochhammerInf (q ^ 2) (q ^ 2) :=
    qPochhammerInf_mul_neg (a := q) hq1
  have hJ1 : qPochhammerInf q q ≠ 0 := by simpa only [Jprod, pow_one] using hJ1_ne
  rw [hpeel, eq_div_iff hJ1]
  calc
    2 * qPochhammerInf (-q) q * qPochhammerInf (-q) q * qPochhammerInf q q *
        qPochhammerInf q q
      = 2 * (qPochhammerInf q q * qPochhammerInf (-q) q) ^ 2 := by ring
    _ = 2 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by rw [hneg]

theorem j_double_neg {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    j (-x) (q ^ 2) * j (-q * x) (q ^ 2) = (Jprod 2 q ^ 2 / Jprod 1 q) * j (-x) q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 (by omega)
  simp only [j, Jprod, pow_one]
  have h1 : qPochhammerInf (-x) q =
      qPochhammerInf (-x) (q ^ 2) * qPochhammerInf (-q * x) (q ^ 2) := by
    have h := qPochhammerInf_even_odd (a := -x) hq1
    rwa [show q * -x = -q * x by ring] at h
  have h2 : qPochhammerInf (q / -x) q =
      qPochhammerInf (q ^ 2 / (-q * x)) (q ^ 2) * qPochhammerInf (q ^ 2 / -x) (q ^ 2) := by
    have h := qPochhammerInf_even_odd (a := q / -x) hq1
    have ha1 : q / -x = q ^ 2 / (-q * x) := by field_simp [hqne, hx]
    have ha2 : q * (q / -x) = q ^ 2 / -x := by field_simp [hx]
    rw [ha2] at h
    conv_rhs at h => rw [ha1]
    exact h
  have hJ1 : qPochhammerInf q q ≠ 0 := by simpa only [Jprod, pow_one] using hJ1_ne
  rw [div_mul_eq_mul_div, eq_div_iff hJ1, h1, h2]
  ring

theorem j_base_neg_q {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ {x : ℂ}, x ≠ 0 → j x (-q) = j x (q ^ 2) * j (-q * x) (q ^ 2) / J 1 4 q) ∧
    J 1 4 q = Jprod 1 q * Jprod 4 q / Jprod 2 q ∧
    J 2 4 q = Jprod 2 q ^ 2 / Jprod 4 q ∧
    j q (q ^ 2) = Jprod 1 q ^ 2 / Jprod 2 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 (by omega)
  have hJ2_ne : Jprod 2 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 2 (by omega)
  have hJ4_ne : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have hi_J14 : J 1 4 q = Jprod 1 q * Jprod 4 q / Jprod 2 q := by
    simp only [J, j, Jprod, zpow_one, pow_one]
    have h1 := qPochhammerInf_even_odd (a := q) hq1
    have h2 := qPochhammerInf_even_odd (a := q) hq2_1
    have hq4div : q ^ 4 / q = q ^ 3 := by field_simp [hqne]
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q = q ^ 3 by ring] at h2
    rw [show q * q = q ^ 2 by ring] at h1
    rw [hq4div, ← h2]
    have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := hJ2_ne
    rw [eq_div_iff hJ2]
    calc
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (q ^ 2) (q ^ 2)
        = (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) *
            qPochhammerInf (q ^ 4) (q ^ 4) := by ring
      _ = qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) := by rw [← h1]
  have hi_J24 : J 2 4 q = Jprod 2 q ^ 2 / Jprod 4 q := by
    simp only [J, j, Jprod]
    have h1 := qPochhammerInf_even_odd (a := q ^ 2) hq2_1
    have hq4div : q ^ 4 / q ^ 2 = q ^ 2 := by field_simp [hqne]
    have hz2 : q ^ (2 : ℤ) = q ^ 2 := zpow_ofNat q 2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h1
    rw [hz2, hq4div]
    have hJ4 : qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 := hJ4_ne
    rw [eq_div_iff hJ4]
    calc
      qPochhammerInf (q ^ 2) (q ^ 4) * qPochhammerInf (q ^ 2) (q ^ 4) *
          qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (q ^ 4) (q ^ 4)
        = (qPochhammerInf (q ^ 2) (q ^ 4) * qPochhammerInf (q ^ 4) (q ^ 4)) ^ 2 := by ring
      _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by rw [← h1]
  have hi_jq2 : j q (q ^ 2) = Jprod 1 q ^ 2 / Jprod 2 q := by
    simp only [j, Jprod, pow_one]
    have h1 := qPochhammerInf_even_odd (a := q) hq1
    have hq2div : q ^ 2 / q = q := by field_simp [hqne]
    rw [show q * q = q ^ 2 by ring] at h1
    rw [hq2div]
    have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := hJ2_ne
    rw [eq_div_iff hJ2]
    calc
      qPochhammerInf q (q ^ 2) * qPochhammerInf q (q ^ 2) *
          qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)
        = (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 := by ring
      _ = qPochhammerInf q q ^ 2 := by rw [← h1]
  have hi_neg : ∀ {x : ℂ}, x ≠ 0 →
      j x (-q) = j x (q ^ 2) * j (-q * x) (q ^ 2) / J 1 4 q := by
    intro x hx
    have hmq : ‖-q‖ < 1 := by rwa [norm_neg]
    have h1 := qPochhammerInf_even_odd (a := x) hmq
    have h2 := qPochhammerInf_even_odd (a := -q / x) hmq
    have h3 := qPochhammerInf_even_odd (a := -q) hmq
    rw [neg_sq] at h1 h2 h3
    have ha2 : -q * (-q / x) = q ^ 2 / x := by field_simp [hx]
    have ha2' : -q / x = q ^ 2 / (-q * x) := by field_simp [hqne, hx]
    have ha3 : -q * -q = q ^ 2 := by ring
    rw [ha2] at h2
    conv_rhs at h2 => rw [ha2']
    rw [ha3] at h3
    have hJ14_ne : J 1 4 q ≠ 0 := by
      rw [hi_J14]; exact div_ne_zero (mul_ne_zero hJ1_ne hJ4_ne) hJ2_ne
    have hneg_q2 : qPochhammerInf (-q) (q ^ 2) * J 1 4 q = Jprod 2 q := by
      have hmul_neg := qPochhammerInf_mul_neg (a := q) hq2_1
      have h1_odd := qPochhammerInf_even_odd (a := q) hq1
      have h2_odd := qPochhammerInf_even_odd (a := q ^ 2) hq2_1
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hmul_neg h2_odd
      rw [show q * q = q ^ 2 by ring] at h1_odd
      rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h2_odd
      rw [hi_J14]
      simp only [Jprod, pow_one]
      have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := hJ2_ne
      rw [mul_div_assoc', div_eq_iff hJ2]
      calc
        qPochhammerInf (-q) (q ^ 2) * (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4))
          = (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) (q ^ 2)) *
              qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4) := by
              rw [h1_odd]; ring
        _ = (qPochhammerInf (q ^ 2) (q ^ 4) * qPochhammerInf (q ^ 4) (q ^ 4)) *
              qPochhammerInf (q ^ 2) (q ^ 2) := by rw [hmul_neg]; ring
        _ = qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
              rw [← h2_odd]
    rw [eq_div_iff hJ14_ne]
    simp only [j] at *
    rw [h1, h2, h3]
    calc
      qPochhammerInf x (q ^ 2) * qPochhammerInf (-q * x) (q ^ 2) *
          (qPochhammerInf (q ^ 2 / (-q * x)) (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2)) *
          (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) * J 1 4 q
        = qPochhammerInf x (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2) *
            qPochhammerInf (-q * x) (q ^ 2) * qPochhammerInf (q ^ 2 / (-q * x)) (q ^ 2) *
            (qPochhammerInf (-q) (q ^ 2) * J 1 4 q) * qPochhammerInf (q ^ 2) (q ^ 2) := by ring
      _ = qPochhammerInf x (q ^ 2) * qPochhammerInf (q ^ 2 / x) (q ^ 2) *
            qPochhammerInf (-q * x) (q ^ 2) * qPochhammerInf (q ^ 2 / (-q * x)) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
            rw [hneg_q2]; rfl
      _ = _ := by ring
  exact ⟨hi_neg, hi_J14, hi_J24, hi_jq2⟩

theorem j_double_q2 {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    Jprod 4 q ^ 2 * j x (q ^ 2) = Jprod 2 q * j x (q ^ 4) * j (q ^ 2 * x) (q ^ 4) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  simp only [j, Jprod]
  have h1 := qPochhammerInf_even_odd (a := x) hq2_1
  have h2 := qPochhammerInf_even_odd (a := q ^ 2 / x) hq2_1
  have hq2sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have ha1 : q ^ 2 / x = q ^ 4 / (q ^ 2 * x) := by field_simp [hqne, hx]
  have ha2 : q ^ 2 * (q ^ 2 / x) = q ^ 4 / x := by field_simp [hx]
  rw [hq2sq] at h1 h2
  rw [ha2] at h2
  conv_rhs at h2 => rw [ha1]
  rw [h1, h2]; ring

/-- **Lemma 10.2.3** (`p9:lem:jbasic`). Elementary rules `(a)`–`(j)` for Hickerson's `j(x, q)`
on `0 < ‖q‖ < 1`. -/
theorem j_basic {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    -- (a) Jacobi triple product
    (∀ {x : ℂ}, x ≠ 0 →
      j x q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * x ^ n) ∧
    -- (b) Symmetry
    (∀ {x : ℂ}, x ≠ 0 → j (q / x) q = j x q) ∧
    -- (c) Quasi-periodicity
    (∀ {x : ℂ}, x ≠ 0 →
      j (q * x) q = -x⁻¹ * j x q ∧
      (∀ n : ℤ, j (q ^ n * x) q =
        (-1 : ℂ) ^ n * q ^ (-(n * (n - 1) / 2)) * x ^ (-n) * j x q) ∧
      j (x / q) q = -(x / q) * j x q) ∧
    -- (d) `J_m` and `J_{a,m}` rules
    (∀ (m : ℕ), 1 ≤ m →
      Jprod m q = J m (3 * m) q ∧
      ∀ a : ℤ, J a m q = J ((m : ℤ) - a) m q ∧
        J a m q = J (a + (m : ℤ)) m q * (-q ^ a)) ∧
    -- (e) Euler's pentagonal number theorem
    ((∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)) = Jprod 1 q ∧
     (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2)) = Jprod 1 q) ∧
    -- (f) Sign flip
    (∀ {x : ℂ}, x ≠ 0 → (¬ ∃ k : ℤ, x = q ^ k) →
      j (-x) q = (Jprod 1 q ^ 2 / Jprod 2 q) * (j (x ^ 2) (q ^ 2) / j x q)) ∧
    -- (g) Value at `-1`
    (j (-1) q = 2 * Jprod 2 q ^ 2 / Jprod 1 q) ∧
    -- (h) Doubling product for `-x`
    (∀ {x : ℂ}, x ≠ 0 →
      j (-x) (q ^ 2) * j (-q * x) (q ^ 2) = (Jprod 2 q ^ 2 / Jprod 1 q) * j (-x) q) ∧
    -- (i) Base `-q` and special values
    ((∀ {x : ℂ}, x ≠ 0 →
        j x (-q) = j x (q ^ 2) * j (-q * x) (q ^ 2) / J 1 4 q) ∧
      J 1 4 q = Jprod 1 q * Jprod 4 q / Jprod 2 q ∧
      J 2 4 q = Jprod 2 q ^ 2 / Jprod 4 q ∧
      j q (q ^ 2) = Jprod 1 q ^ 2 / Jprod 2 q) ∧
    -- (j) Base `q^2` to `q^4`
    (∀ {x : ℂ}, x ≠ 0 →
      Jprod 4 q ^ 2 * j x (q ^ 2) = Jprod 2 q * j x (q ^ 4) * j (q ^ 2 * x) (q ^ 4)) :=
  ⟨fun hx ↦ j_jtp hq0 hq1 hx,
   fun hx ↦ j_symm hq0 hx,
   fun hx ↦ ⟨j_mul_q hq0 hq1 hx, j_shift_zpow hq0 hq1 hx, j_div_q hq0 hq1 hx⟩,
   fun m hm ↦ J_rules hq0 hq1 m hm,
   pentagonal_j hq0 hq1,
   fun hx hnot ↦ j_neg_eq hq0 hq1 hx hnot,
   j_neg_one hq0 hq1,
   fun hx ↦ j_double_neg hq0 hq1 hx,
   j_base_neg_q hq0 hq1,
   fun hx ↦ j_double_q2 hq0 hq1 hx⟩

/-! ### Row 10.2.4: Exponent function principle (`p9:lem:expfun`) -/

/-- Finite product `∏_{(a, m, ε) ∈ L} (q^a; q^m)_∞^ε` of `q`-Pochhammer symbols. -/
noncomputable def qPochProd (L : List (ℕ × ℕ × ℤ)) (q : ℂ) : ℂ :=
  (L.map fun t ↦ qPochhammerInf (q ^ t.1) (q ^ t.2.1) ^ t.2.2).prod

/-- Exponent function `e_L(n) = ∑_{(a, m, ε) ∈ L, n ≡ a (mod m)} ε`. -/
def expFun (L : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (L.map fun t ↦ if n % t.2.1 = t.1 % t.2.1 then t.2.2 else 0).sum

/-- Validity predicate for a list of `(a, m, ε)` triples: `1 ≤ a ≤ m`. -/
def ValidPochList (L : List (ℕ × ℕ × ℤ)) : Prop :=
  ∀ t ∈ L, 1 ≤ t.1 ∧ t.1 ≤ t.2.1

theorem qPochhammerInf_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ}
    (ha : 1 ≤ a) (hm : 1 ≤ m) : qPochhammerInf (q ^ a) (q ^ m) ≠ 0 := by
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hqm
  intro k hk
  have h1 : ‖q ^ a * (q ^ m) ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + m * k) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  linarith

private theorem tendsto_filter_prod_qPochhammerInf {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % m = a % m), (1 - q ^ n))
      Filter.atTop (nhds (qPochhammerInf (q ^ a) (q ^ m))) := by
  have hm : 1 ≤ m := le_trans ha ham
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hev : ∀ᶠ N in Filter.atTop,
      (∏ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % m = a % m), (1 - q ^ n)) =
        qPochhammer (q ^ a) (q ^ m) ((N - a) / m + 1) := by
    filter_upwards [Filter.eventually_ge_atTop a] with N hNa
    unfold qPochhammer
    symm
    refine Finset.prod_nbij' (fun k ↦ a + k * m) (fun n ↦ (n - a) / m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hkm : k ≤ (N - a) / m := Nat.lt_succ_iff.mp hk
      have hmul : k * m ≤ N - a := (Nat.le_div_iff_mul_le (by omega)).mp hkm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by simp [Nat.add_mul_mod_self_right]⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      have hle : (n - a) / m ≤ (N - a) / m := Nat.div_le_div_right (by omega)
      omega
    · intro k _
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel k (by omega)]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases lt_or_eq_of_le ham with hlt | heq
      · have hmod : n % m = a := by rw [hn.2, Nat.mod_eq_of_lt hlt]
        have hdiv := Nat.div_add_mod n m
        have hsub : n - a = m * (n / m) := by omega
        rw [hsub, Nat.mul_div_right (n / m) (by omega), mul_comm]
        omega
      · subst heq
        have hmod : n % a = 0 := by simpa only [Nat.mod_self] using hn.2
        have hdiv : a * (n / a) = n := by
          have := Nat.div_add_mod n a; rw [hmod, add_zero] at this; exact this
        have hqpos : 0 < n / a := Nat.pos_of_ne_zero fun hq0 ↦ by
          rw [hq0, mul_zero] at hdiv; omega
        have han : a ≤ n := by
          rw [← hdiv]; exact Nat.le_mul_of_pos_right a hqpos
        have hsub : n - a = a * (n / a - 1) := by
          have h1 : a * (n / a) = a * (n / a - 1) + a := by
            conv_lhs => rw [← Nat.sub_add_cancel hqpos]
            simp [mul_add]
          omega
        rw [hsub, Nat.mul_div_right (n / a - 1) (by omega), mul_comm]
        omega
    · intro k _
      rw [← pow_mul, ← pow_add, mul_comm k m]
  have hidx : Filter.Tendsto (fun N : ℕ ↦ (N - a) / m + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨a + b * m, fun N hN ↦ ?_⟩
    have h1 : b * m ≤ N - a := by omega
    have h2 : b ≤ (N - a) / m := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    omega
  have hlim := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (q ^ a) hqm).comp hidx
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private theorem qPochProd_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {L : List (ℕ × ℕ × ℤ)}
    (hL : ValidPochList L) : qPochProd L q ≠ 0 := by
  induction L with
  | nil => simp [qPochProd]
  | cons t rest ih =>
    have ht : 1 ≤ t.1 ∧ t.1 ≤ t.2.1 := hL t (by simp)
    have hrest : ValidPochList rest := fun u hu ↦ hL u (by simp [hu])
    simp only [qPochProd, List.map_cons, List.prod_cons]
    exact mul_ne_zero
      (zpow_ne_zero t.2.2 (qPochhammerInf_pow_ne_zero hq1 ht.1 (le_trans ht.1 ht.2)))
      (ih hrest)

private theorem prod_expFun_eq_list_prod {q : ℂ} (hq1 : ‖q‖ < 1) (L : List (ℕ × ℕ × ℤ)) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L n)) =
      (L.map fun t ↦
        (∏ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % t.2.1 = t.1 % t.2.1), (1 - q ^ n)) ^
          t.2.2).prod := by
  induction L with
  | nil => simp [expFun]
  | cons t rest ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    have hsplit : ∀ n ∈ Finset.Icc 1 N,
        (1 - q ^ n) ^ (expFun (t :: rest) n) =
          (1 - q ^ n) ^ (if n % t.2.1 = t.1 % t.2.1 then t.2.2 else 0) *
            (1 - q ^ n) ^ (expFun rest n) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hne : (1 : ℂ) - q ^ n ≠ 0 := by
        intro h0
        have h1 : ‖q ^ n‖ = 1 := by
          have : q ^ n = 1 := sub_eq_zero.mp h0 |>.symm
          rw [this, norm_one]
        rw [norm_pow] at h1
        have hlt : ‖q‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
        linarith
      simp only [expFun, List.map_cons, List.sum_cons]
      exact zpow_add₀ hne _ _
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    congr 1
    have hite : ∀ n ∈ Finset.Icc 1 N,
        (1 - q ^ n) ^ (if n % t.2.1 = t.1 % t.2.1 then t.2.2 else 0) =
          if n % t.2.1 = t.1 % t.2.1 then (1 - q ^ n) ^ t.2.2 else 1 := by
      intro n _
      split_ifs <;> simp
    rw [Finset.prod_congr rfl hite, ← Finset.prod_filter, Finset.prod_zpow]

private theorem tendsto_prod_expFun {q : ℂ} (hq1 : ‖q‖ < 1) {L : List (ℕ × ℕ × ℤ)}
    (hL : ValidPochList L) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L n))
      Filter.atTop (nhds (qPochProd L q)) := by
  simp_rw [prod_expFun_eq_list_prod hq1 L]
  induction L with
  | nil => simp [qPochProd]
  | cons t rest ih =>
    have ht : 1 ≤ t.1 ∧ t.1 ≤ t.2.1 := hL t (by simp)
    have hrest : ValidPochList rest := fun u hu ↦ hL u (by simp [hu])
    simp only [qPochProd, List.map_cons, List.prod_cons]
    have hbase := tendsto_filter_prod_qPochhammerInf hq1 ht.1 ht.2
    have hne : qPochhammerInf (q ^ t.1) (q ^ t.2.1) ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq1 ht.1 (le_trans ht.1 ht.2)
    have hpow : Filter.Tendsto
        (fun N : ℕ ↦
          (∏ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % t.2.1 = t.1 % t.2.1), (1 - q ^ n)) ^
            t.2.2)
        Filter.atTop (nhds (qPochhammerInf (q ^ t.1) (q ^ t.2.1) ^ t.2.2)) :=
      hbase.zpow₀ t.2.2 (Or.inl hne)
    exact hpow.mul (ih hrest)

/-- **Lemma 10.2.4** (`p9:lem:expfun`). Exponent function principle:
1. For any valid list `L` (`1 ≤ a ≤ m`) and `0 < ‖q‖ < 1`, `qPochProd L q ≠ 0` and
   `∏_{n=1}^N (1 - q^n)^{e_L(n)} → qPochProd L q` as `N → ∞`;
2. If two valid lists `L₁, L₂` have the same exponent function for all `n ≥ 1`, then
   `qPochProd L₁ q = qPochProd L₂ q`;
3. For `1 ≤ a ≤ m`, `(-q^a; q^m)_∞ = (q^{2a}; q^{2m})_∞ / (q^a; q^m)_∞`;
4. For `0 < a < m`, `J_{a,m}`, `J̄_{a,m}`, `J_m` expand as products of `(±q^b; q^m)_∞`. -/
theorem exponent_function_principle {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ {L : List (ℕ × ℕ × ℤ)}, ValidPochList L →
      qPochProd L q ≠ 0 ∧
      Filter.Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L n))
        Filter.atTop (nhds (qPochProd L q))) ∧
    (∀ {L₁ L₂ : List (ℕ × ℕ × ℤ)}, ValidPochList L₁ → ValidPochList L₂ →
      (∀ n : ℕ, 1 ≤ n → expFun L₁ n = expFun L₂ n) → qPochProd L₁ q = qPochProd L₂ q) ∧
    (∀ {a m : ℕ}, 1 ≤ a → a ≤ m →
      qPochhammerInf (-q ^ a) (q ^ m) =
        qPochhammerInf (q ^ (2 * a)) (q ^ (2 * m)) / qPochhammerInf (q ^ a) (q ^ m)) ∧
    (∀ {a m : ℕ}, 1 ≤ a → a < m →
      J a m q =
        qPochhammerInf (q ^ a) (q ^ m) * qPochhammerInf (q ^ (m - a)) (q ^ m) *
          qPochhammerInf (q ^ m) (q ^ m) ∧
      Jbar a m q =
        qPochhammerInf (-q ^ a) (q ^ m) * qPochhammerInf (-q ^ (m - a)) (q ^ m) *
          qPochhammerInf (q ^ m) (q ^ m) ∧
      Jprod m q = qPochhammerInf (q ^ m) (q ^ m)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  refine ⟨fun {_} hL ↦ ⟨qPochProd_ne_zero hq1 hL, tendsto_prod_expFun hq1 hL⟩,
    fun {L₁ L₂} hL₁ hL₂ heq ↦ ?_, fun {a m} ha ham ↦ ?_, fun {a m} ha ham ↦ ⟨?_, ?_, rfl⟩⟩
  · have h1 := tendsto_prod_expFun hq1 hL₁
    have h2 := tendsto_prod_expFun hq1 hL₂
    have hfun : (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L₁ n)) =
        (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L₂ n)) := by
      funext N
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      rw [heq n (Finset.mem_Icc.mp hn).1]
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 h2
  · have hm : 1 ≤ m := le_trans ha ham
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hmul := qPochhammerInf_mul_neg (a := q ^ a) (p := q ^ m) hqm
    have hne := qPochhammerInf_pow_ne_zero hq1 ha hm
    rw [← pow_mul, ← pow_mul, mul_comm a 2, mul_comm m 2] at hmul
    rw [eq_div_iff hne, mul_comm]
    exact hmul
  · simp only [J, j, zpow_natCast]
    have hdiv : q ^ m / q ^ a = q ^ (m - a) := by
      have h1 : q ^ m = q ^ (m - a) * q ^ a := by rw [← pow_add, Nat.sub_add_cancel ham.le]
      rw [h1, mul_div_cancel_right₀ _ (pow_ne_zero a hqne)]
    rw [hdiv]
  · simp only [Jbar, j, zpow_natCast]
    have hdiv : q ^ m / -(q ^ a) = -(q ^ (m - a)) := by
      have h1 : q ^ m = q ^ (m - a) * q ^ a := by rw [← pow_add, Nat.sub_add_cancel ham.le]
      rw [div_neg, h1, mul_div_cancel_right₀ _ (pow_ne_zero a hqne)]
    rw [hdiv]

/-- Periodicity of `expFun`: if every modulus in `L` divides `M`, then `expFun L n` depends
only on `n % M`. -/
theorem expFun_mod_eq {L : List (ℕ × ℕ × ℤ)} {M : ℕ} (hM : ∀ t ∈ L, t.2.1 ∣ M) (n : ℕ) :
    expFun L n = expFun L (n % M) := by
  induction L with
  | nil => rfl
  | cons t rest ih =>
    have hcons : ∀ k : ℕ, expFun (t :: rest) k =
        (if k % t.2.1 = t.1 % t.2.1 then t.2.2 else 0) + expFun rest k := fun k ↦ by
      simp only [expFun, List.map_cons, List.sum_cons]
    rw [hcons n, hcons (n % M)]
    have hdvd : t.2.1 ∣ M := hM t (by simp)
    have hmod : n % M % t.2.1 = n % t.2.1 := Nat.mod_mod_of_dvd n hdvd
    rw [hmod, ih (fun u hu ↦ hM u (by simp [hu]))]

/-- Mechanical check for `q`-Pochhammer product identities via exponent functions modulo `M`. -/
theorem qPochProd_eq_of_expFun_mod {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M)
    {L₁ L₂ : List (ℕ × ℕ × ℤ)}
    (h1 : ValidPochList L₁) (h2 : ValidPochList L₂)
    (hd1 : ∀ t ∈ L₁, t.2.1 ∣ M) (hd2 : ∀ t ∈ L₂, t.2.1 ∣ M)
    (hmod : ∀ r : Fin M, expFun L₁ r.1 = expFun L₂ r.1) :
    qPochProd L₁ q = qPochProd L₂ q := by
  refine (exponent_function_principle hq0 hq1).2.1 h1 h2 fun n _ ↦ ?_
  rw [expFun_mod_eq hd1 n, expFun_mod_eq hd2 n]
  exact hmod ⟨n % M, Nat.mod_lt n (by omega)⟩

theorem qPochProd_append (L₁ L₂ : List (ℕ × ℕ × ℤ)) (q : ℂ) :
    qPochProd L₁ q * qPochProd L₂ q = qPochProd (L₁ ++ L₂) q := by
  simp [qPochProd]

theorem qPochhammerInf_eq_qPochProd (a m : ℕ) (q : ℂ) :
    qPochhammerInf (q ^ a) (q ^ m) = qPochProd [(a, m, 1)] q := by
  simp [qPochProd]

theorem Jprod_eq_qPochProd (m : ℕ) (q : ℂ) :
    Jprod m q = qPochProd [(m, m, 1)] q := by
  simp [Jprod, qPochProd]

instance instDecidableValidPochList (L : List (ℕ × ℕ × ℤ)) : Decidable (ValidPochList L) := by
  unfold ValidPochList; infer_instance

theorem J_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ) (m : ℕ)
    (ha : 1 ≤ a := by omega) (ham : a < m := by omega) :
    J a m q = qPochProd [(a.toNat, m, 1), (m - a.toNat, m, 1), (m, m, 1)] q := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have h1 : 1 ≤ a.toNat := by omega
  have h2 : a.toNat < m := by omega
  conv_lhs => rw [← ha']
  rw [((exponent_function_principle hq0 hq1).2.2.2 h1 h2).1]
  simp [qPochProd, mul_assoc]

theorem Jbar_eq_qPochProd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ) (m : ℕ)
    (ha : 1 ≤ a := by omega) (ham : a < m := by omega) :
    Jbar a m q =
      qPochProd [(2 * a.toNat, 2 * m, 1), (a.toNat, m, -1), (2 * (m - a.toNat), 2 * m, 1),
        (m - a.toNat, m, -1), (m, m, 1)] q := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have h1 : 1 ≤ a.toNat := by omega
  have h2 : a.toNat < m := by omega
  have hexp := exponent_function_principle hq0 hq1
  conv_lhs => rw [← ha']
  rw [(hexp.2.2.2 h1 h2).2.1, hexp.2.2.1 h1 h2.le,
    hexp.2.2.1 (by omega : 1 ≤ m - a.toNat) (by omega : m - a.toNat ≤ m)]
  simp only [qPochProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    zpow_one, zpow_neg_one, div_eq_mul_inv, mul_one, mul_assoc]

/-- The auxiliary product `W(q) = J₂ · (q⁵; q¹⁰)_∞` of Lemma 10.2.5 (`p9:lem:four-prod`). -/
noncomputable def W (q : ℂ) : ℂ :=
  Jprod 2 q * qPochhammerInf (q ^ 5) (q ^ 10)

theorem W_eq_qPochProd (q : ℂ) :
    W q = qPochProd [(2, 2, 1), (5, 10, 1)] q := by
  simp [W, Jprod, qPochProd]

/-- **Lemma 10.2.5** (`p9:lem:four-prod`). The four product identities `(P1)`–`(P4)` used in
Hickerson's proof of the mock theta conjectures. -/
theorem product_identities {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (J 2 5 q * J 4 10 q = W q * J 3 10 q ∧
      J 1 5 q * J 2 10 q = W q * J 1 10 q) ∧
    (J 1 5 q * J 2 5 q = Jprod 1 q * Jprod 5 q ∧
      J 10 30 q = Jprod 10 q) ∧
    (J 5 10 q * W q * J 2 20 q * J 14 20 q * Jbar 5 10 q =
      Jprod 1 q * Jprod 10 q ^ 2 * Jbar 1 10 q * Jbar 3 10 q) ∧
    (W q * J 1 10 q * J 3 10 q * J 5 10 q * Jprod 20 q ^ 2 =
      Jprod 1 q * Jprod 10 q ^ 3 * J 5 20 q ^ 2) := by
  have hP1a : J 2 5 q * J 4 10 q = W q * J 3 10 q := by
    rw [J_eq_qPochProd hq0 hq1 2 5, J_eq_qPochProd hq0 hq1 4 10,
      W_eq_qPochProd, J_eq_qPochProd hq0 hq1 3 10]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 10) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP1b : J 1 5 q * J 2 10 q = W q * J 1 10 q := by
    rw [J_eq_qPochProd hq0 hq1 1 5, J_eq_qPochProd hq0 hq1 2 10,
      W_eq_qPochProd, J_eq_qPochProd hq0 hq1 1 10]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 10) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP2a : J 1 5 q * J 2 5 q = Jprod 1 q * Jprod 5 q := by
    rw [J_eq_qPochProd hq0 hq1 1 5, J_eq_qPochProd hq0 hq1 2 5,
      Jprod_eq_qPochProd, Jprod_eq_qPochProd]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 5) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP2b : J 10 30 q = Jprod 10 q := by
    rw [J_eq_qPochProd hq0 hq1 10 30, Jprod_eq_qPochProd]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 30) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP3 : J 5 10 q * W q * J 2 20 q * J 14 20 q * Jbar 5 10 q =
      Jprod 1 q * Jprod 10 q ^ 2 * Jbar 1 10 q * Jbar 3 10 q := by
    rw [sq, J_eq_qPochProd hq0 hq1 5 10, W_eq_qPochProd,
      J_eq_qPochProd hq0 hq1 2 20, J_eq_qPochProd hq0 hq1 14 20,
      Jbar_eq_qPochProd hq0 hq1 5 10,
      Jprod_eq_qPochProd, Jprod_eq_qPochProd,
      Jbar_eq_qPochProd hq0 hq1 1 10, Jbar_eq_qPochProd hq0 hq1 3 10]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP4 : W q * J 1 10 q * J 3 10 q * J 5 10 q * Jprod 20 q ^ 2 =
      Jprod 1 q * Jprod 10 q ^ 3 * J 5 20 q ^ 2 := by
    rw [show Jprod 10 q ^ 3 = Jprod 10 q * Jprod 10 q * Jprod 10 q by ring, sq, sq,
      W_eq_qPochProd,
      J_eq_qPochProd hq0 hq1 1 10, J_eq_qPochProd hq0 hq1 3 10,
      J_eq_qPochProd hq0 hq1 5 10,
      Jprod_eq_qPochProd, Jprod_eq_qPochProd, Jprod_eq_qPochProd,
      J_eq_qPochProd hq0 hq1 5 20]
    simp only [qPochProd_append, List.cons_append, List.nil_append]
    exact qPochProd_eq_of_expFun_mod hq0 hq1 (M := 20) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨hP1a, hP1b⟩, ⟨hP2a, hP2b⟩, hP3, hP4⟩

end MockTheta.MockThetaConjectures.Hickerson
