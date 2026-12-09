import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder
import MockTheta.BaileyChain.FifthHecke

/-!
# From Bailey pairs to Hecke-type double sums (fifth order)

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.3 From Bailey pairs to Hecke-type double sums.

Absolute convergence of the cone sums `∑_{|j| ≤ |n|} …` with quadratic exponent `E(n, j)`, and the cone
forms of Andrews' identities `(A1)`–`(A4)` for `ψ₀, ψ₁, φ₀, φ₁`.

## Main declarations
* `MockTheta.FifthOrder.Fifth.cone_summable` — Lemma `p5:lem:cone-abs`.
* `MockTheta.FifthOrder.Fifth.cone_psi0`, `MockTheta.FifthOrder.Fifth.cone_psi1`,
  `MockTheta.FifthOrder.Fifth.cone_phi0`, `MockTheta.FifthOrder.Fifth.cone_phi1` — Lemma `p5:lem:psiphi-cone`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.3.1`, `6.3.7`.

Row 6.3.6 (`p5:thm:hecke-psiphi`, shared with row 8.11.1): `MockTheta.FifthOrder.Fifth.hecke_psi0`,
`hecke_psi1`, `hecke_phi0`, `hecke_phi1` are declared in `MockTheta.BaileyChain.FifthHecke` and imported
here.
-/

namespace MockTheta.FifthOrder.Fifth

open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.SeventeenFunctions.Fifth (psi0 psi1 phi0 phi1)

/-! ### Row 6.3.1: Absolute convergence of the cone sums (`p5:lem:cone-abs`) -/

/-- **Lemma 6.3.1** (`p5:lem:cone-abs`). Let `E(n, j) = α n² + β n - γ j² - δ j` with
`γ ≥ 0` and `α - γ ≥ 1`. On the cone `𝒞 = {(n, j) ∈ ℤ² : |j| ≤ |n|}`, for every `q ∈ ℂ`
with `0 < ‖q‖ < 1`, `∑_{(n, j) ∈ 𝒞} ‖q‖^{E(n, j)} < ∞`. -/
theorem cone_summable {α β γ δ : ℝ} (hγ : 0 ≤ γ) (hαγ : 1 ≤ α - γ)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦
      ‖q‖ ^ (α * (p.1.1 : ℝ) ^ 2 + β * (p.1.1 : ℝ) -
        γ * (p.1.2 : ℝ) ^ 2 - δ * (p.1.2 : ℝ))) := by
  set c : ℝ := α - γ
  have hc0 : 0 < c := by linarith
  set C₀ : ℝ := (β ^ 2 + δ ^ 2) / c
  set r : ℝ := ‖q‖ ^ (c / 4)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hsum_nat : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hsum_int_abs : Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hsum_nat, by simpa using hsum_nat⟩
  have hsum_1d : Summable (fun n : ℤ ↦ ‖q‖ ^ ((c / 4) * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hq0.le _) (fun n ↦ ?_) hsum_int_abs
    have hpow_eq : ‖q‖ ^ ((c / 4) * (n : ℝ) ^ 2) = r ^ (n.natAbs ^ 2) := by
      rw [← Real.rpow_natCast r, ← Real.rpow_mul hq0.le]
      congr 1
      have hsq : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
        have hZ : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := Int.natAbs_sq n
        have hR := congrArg (Int.cast (R := ℝ)) hZ
        simpa using hR
      rw [hsq]
    rw [hpow_eq]
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.le_self_pow (by norm_num) n.natAbs)
  have hsum_2d : Summable (fun p : ℤ × ℤ ↦
      ‖q‖ ^ (-C₀) * (‖q‖ ^ ((c / 4) * (p.1 : ℝ) ^ 2) * ‖q‖ ^ ((c / 4) * (p.2 : ℝ) ^ 2))) :=
    (hsum_1d.mul_of_nonneg hsum_1d (fun _ ↦ Real.rpow_nonneg hq0.le _)
      (fun _ ↦ Real.rpow_nonneg hq0.le _)).mul_left (‖q‖ ^ (-C₀))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hq0.le _) (fun p ↦ ?_)
    (hsum_2d.comp_injective Subtype.val_injective)
  have hj_le : |(p.1.2 : ℝ)| ≤ |(p.1.1 : ℝ)| := by exact_mod_cast p.2
  have hj2 : (p.1.2 : ℝ) ^ 2 ≤ (p.1.1 : ℝ) ^ 2 := sq_le_sq.mpr hj_le
  have hsq1 : 0 ≤ (c / 4) * ((p.1.1 : ℝ) + 2 * β / c) ^ 2 := by positivity
  have hsq2 : 0 ≤ (c / 4) * ((p.1.2 : ℝ) - 2 * δ / c) ^ 2 := by positivity
  have hid1 : (c / 4) * ((p.1.1 : ℝ) + 2 * β / c) ^ 2 =
      (c / 4) * (p.1.1 : ℝ) ^ 2 + β * (p.1.1 : ℝ) + β ^ 2 / c := by
    field_simp [hc0.ne']; ring
  have hid2 : (c / 4) * ((p.1.2 : ℝ) - 2 * δ / c) ^ 2 =
      (c / 4) * (p.1.2 : ℝ) ^ 2 - δ * (p.1.2 : ℝ) + δ ^ 2 / c := by
    field_simp [hc0.ne']; ring
  have hC₀_eq : C₀ = β ^ 2 / c + δ ^ 2 / c := by simp only [C₀, add_div]
  have hexp : -C₀ + ((c / 4) * (p.1.1 : ℝ) ^ 2 + (c / 4) * (p.1.2 : ℝ) ^ 2) ≤
      α * (p.1.1 : ℝ) ^ 2 + β * (p.1.1 : ℝ) - γ * (p.1.2 : ℝ) ^ 2 - δ * (p.1.2 : ℝ) := by
    have hc_def : α = c + γ := by simp only [c]; ring
    nlinarith
  have hrpow := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp
  refine hrpow.trans_eq ?_
  rw [Real.rpow_add hq0, Real.rpow_add hq0]; rfl

/-! ### Helper lemmas for Row 6.3.7 -/

private theorem two_dvd_mul_five_add_one (n : ℤ) : 2 ∣ n * (5 * n + 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (5 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 3), by ring⟩

private theorem two_dvd_mul_five_add_three (n : ℤ) : 2 ∣ n * (5 * n + 3) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (5 * (k + k) + 3), by ring⟩
  · exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩

private theorem two_dvd_mul_three_add_one (j : ℤ) : 2 ∣ j * (3 * j + 1) := by
  rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private theorem cast_ediv_two_of_dvd {a : ℤ} (h : 2 ∣ a) : ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
  rcases h with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k (by norm_num)]
  push_cast
  ring

private theorem cone_summable_of_zpow {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {α β γ δ : ℝ} (hγ : 0 ≤ γ) (hαγ : 1 ≤ α - γ)
    (E : ℤ × ℤ → ℤ)
    (hE : ∀ p : ℤ × ℤ,
      (E p : ℝ) = α * (p.1 : ℝ) ^ 2 + β * (p.1 : ℝ) - γ * (p.2 : ℝ) ^ 2 - δ * (p.2 : ℝ)) :
    Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ (-1 : ℂ) ^ p.1.2 * q ^ E p.1) := by
  refine Summable.of_norm ?_
  refine (cone_summable (α := α) (β := β) (γ := γ) (δ := δ) hγ hαγ hq0 hq1).congr fun p ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
    ← Real.rpow_intCast ‖q‖ (E p.1), hE p.1]

private theorem cone_summable_sub {P : ℤ × ℤ → Prop} (hP : ∀ p : ℤ × ℤ, P p → |p.2| ≤ |p.1|)
    {g : ℤ × ℤ → ℂ} (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    Summable (fun p : {p : ℤ × ℤ // P p} ↦ g p.1) := by
  let incl : {p : ℤ × ℤ // P p} → {p : ℤ × ℤ // |p.2| ≤ |p.1|} := fun p ↦ ⟨p.1, hP p.1 p.2⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ x.1) h)
  exact hg.comp_injective hinj

private theorem tsum_Icc_sub_eq_cone_sub {g : ℤ × ℤ → ℂ}
    (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (g (n, j) - g (-(n : ℤ) - 1, j))) =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2}, g p.1) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p.1) := by
  let ePlus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃
      {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2} :=
    { toFun := fun s ↦ ⟨((s.1 : ℤ), s.2.1), by
        have h := Finset.mem_Icc.mp s.2.2; constructor <;> omega⟩
      invFun := fun p ↦ ⟨p.1.1.toNat, ⟨p.1.2, by
        rw [Finset.mem_Icc]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : (p.1.1.toNat : ℤ) = p.1.1 := Int.toNat_of_nonneg (by omega)
        omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        simp only [Int.toNat_natCast]
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        apply Subtype.ext
        have hn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        exact Prod.ext hn rfl }
  let eMinus : (Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ)) ≃
      {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} :=
    { toFun := fun s ↦ ⟨(-(s.1 : ℤ) - 1, s.2.1), by
        have h := Finset.mem_Icc.mp s.2.2; constructor <;> omega⟩
      invFun := fun p ↦ ⟨(-p.1.1 - 1).toNat, ⟨p.1.2, by
        rw [Finset.mem_Icc]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : ((-p.1.1 - 1).toNat : ℤ) = -p.1.1 - 1 := Int.toNat_of_nonneg (by omega)
        omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        dsimp only
        have h1 : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
        exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1])).mpr rfl)
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hn : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        exact Prod.ext (by omega) rfl }
  have hsumP : Summable (fun p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_nonneg (by omega)]; constructor <;> omega) hg
  have hsumM : Summable (fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_neg (by omega)]; constructor <;> omega) hg
  have hsigP : Summable (fun s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ g ((s.1 : ℤ), s.2.1)) :=
    (ePlus.summable_iff (f := fun p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2} ↦ g p.1)).mpr
      hsumP
  have hsigM :
      Summable (fun s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ g (-(s.1 : ℤ) - 1, s.2.1)) :=
    (eMinus.summable_iff (f := fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ↦ g p.1)).mpr
      hsumM
  have hsum1 : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j)) :=
    ((hsigP.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable).congr fun n ↦
      Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (n, j))
  have hsum2 : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j)) :=
    ((hsigM.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable).congr fun n ↦
      Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (-(n : ℤ) - 1, j))
  have hEq1 : (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j)) =
      ∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2}, g p.1 := by
    rw [← ePlus.tsum_eq]
    change _ = ∑' s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ), g ((s.1 : ℤ), s.2.1)
    rw [hsigP.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (n, j))).symm
  have hEq2 : (∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j)) =
      ∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p.1 := by
    rw [← eMinus.tsum_eq]
    change _ = ∑' s : Σ n : ℕ, Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(s.1 : ℤ) - 1, s.2.1)
    rw [hsigM.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun j ↦ g (-(n : ℤ) - 1, j))).symm
  simp_rw [Finset.sum_sub_distrib]
  rw [hsum1.tsum_sub hsum2, hEq1, hEq2]

private theorem qPochhammerInf_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q ≠ 0 := by
  apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq
  intro k hk
  have h1 : ‖(-q) * q ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
  have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  linarith

private theorem qPochhammerInf_neg_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  apply MockTheta.BaileyChain.qPochhammerInf_ne_zero hq2
  intro k hk
  have h1 : ‖(-q) * (q ^ 2) ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_neg, norm_pow, norm_pow, ← pow_mul, ← pow_succ'] at h1
  have hlt : ‖q‖ ^ (2 * k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private theorem qPochhammerInf_even_odd_self {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q = qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hfin : ∀ N : ℕ,
      MockTheta.BaileyChain.qPochhammer q q (2 * N) =
        MockTheta.BaileyChain.qPochhammer q (q ^ 2) N *
          MockTheta.BaileyChain.qPochhammer (q ^ 2) (q ^ 2) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right, ih,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right]
      have h1 : q * (q ^ 2) ^ N = q * q ^ (2 * N) := by rw [← pow_mul]
      have h2 : q ^ 2 * (q ^ 2) ^ N = q * q ^ (2 * N + 1) := by
        rw [← pow_mul, sq, mul_assoc, ← pow_succ']
      rw [h1, h2]; ring
  have hL : Filter.Tendsto (fun N : ℕ ↦ MockTheta.BaileyChain.qPochhammer q q (2 * N))
      Filter.atTop (nhds (qPochhammerInf q q)) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hR : Filter.Tendsto (fun N : ℕ ↦
        MockTheta.BaileyChain.qPochhammer q (q ^ 2) N *
          MockTheta.BaileyChain.qPochhammer (q ^ 2) (q ^ 2) N)
      Filter.atTop (nhds (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2))) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq2).mul
      (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (q ^ 2) hq2)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private theorem qPochhammerInf_mul_neg_self {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q * qPochhammerInf (-q) q = qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hfin : ∀ N : ℕ,
      MockTheta.BaileyChain.qPochhammer q q N * MockTheta.BaileyChain.qPochhammer (-q) q N =
        MockTheta.BaileyChain.qPochhammer (q ^ 2) (q ^ 2) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right]
      calc
        MockTheta.BaileyChain.qPochhammer q q N * (1 - q * q ^ N) *
            (MockTheta.BaileyChain.qPochhammer (-q) q N * (1 - -q * q ^ N))
          = (MockTheta.BaileyChain.qPochhammer q q N * MockTheta.BaileyChain.qPochhammer (-q) q N) *
              ((1 - q * q ^ N) * (1 - -q * q ^ N)) := by ring
        _ = MockTheta.BaileyChain.qPochhammer (q ^ 2) (q ^ 2) N *
              (1 - q ^ 2 * (q ^ 2) ^ N) := by
            rw [ih, ← pow_mul, mul_comm 2 N, pow_mul]; ring
  have hL := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf q hq).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (-q) hq)
  have hR := MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (q ^ 2) hq2
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private theorem lambda_eq_jtp_sum {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf q q / qPochhammerInf (-q) q =
      1 + 2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := q ^ 2) (z := q) hqne hq2
  have hq2div : q ^ 2 / q = q := by field_simp [hqne]
  rw [hq2div] at hjtp
  have hprod :
      qPochhammerInf q (q ^ 2) * qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) =
        qPochhammerInf q q / qPochhammerInf (-q) q := by
    have h1 := qPochhammerInf_even_odd_self hq1
    have h2 := qPochhammerInf_mul_neg_self hq1
    have hne_neg := qPochhammerInf_neg_ne_zero hq1
    have hne_q2 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq2
    rw [eq_div_iff hne_neg]
    have hmul :
        qPochhammerInf q (q ^ 2) * qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2) =
          qPochhammerInf q q * qPochhammerInf (q ^ 2) (q ^ 2) := by
      calc
        qPochhammerInf q (q ^ 2) * qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (-q) q * qPochhammerInf (q ^ 2) (q ^ 2)
          = (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 *
              qPochhammerInf (-q) q := by ring
        _ = qPochhammerInf q q ^ 2 * qPochhammerInf (-q) q := by rw [← h1]
        _ = qPochhammerInf q q * (qPochhammerInf q q * qPochhammerInf (-q) q) := by ring
        _ = qPochhammerInf q q * qPochhammerInf (q ^ 2) (q ^ 2) := by rw [h2]
    exact mul_right_cancel₀ hne_q2 hmul
  rw [← hprod, ← hjtp]
  have hterm : ∀ n : ℤ,
      (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1) / 2).toNat * q ^ n = (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
    intro n
    have hnn : 0 ≤ n * (n - 1) / 2 := by
      have : 0 ≤ n * (n - 1) := by
        rcases le_or_gt n 0 with h | h <;> nlinarith
      exact Int.ediv_nonneg this (by norm_num)
    have hdvd : 2 ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    have hmul2 : 2 * ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) := by
      rw [Int.toNat_of_nonneg hnn, Int.mul_ediv_cancel' hdvd]
    rw [← zpow_natCast (q ^ 2), ← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hqne]
    congr 2
    push_cast
    linarith
  simp_rw [hterm]
  have hsum_int : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2)) := by
    refine Summable.of_norm ?_
    have hnat : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq1
    have hint_abs : Summable (fun n : ℤ ↦ ‖q‖ ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hnat, by simpa using hnat⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hint_abs
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      show n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) from (Int.natAbs_sq n).symm, zpow_natCast]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (Nat.le_self_pow (by norm_num) n.natAbs)
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_int]
  have h0 : (-1 : ℂ) ^ (0 : ℤ) * q ^ ((0 : ℤ) ^ 2) = 1 := by simp
  let eP : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have hpos_eq : (∑' n : ℕ+, (-1 : ℂ) ^ ((n : ℕ) : ℤ) * q ^ (((n : ℕ) : ℤ) ^ 2)) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) := by
    rw [← eP.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hm : ((eP m : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
    rw [hm, zpow_natCast, show (((m + 1 : ℕ) : ℤ) ^ 2) = (((m + 1) ^ 2 : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast]
  have hneg_eq : (∑' n : ℕ+, (-1 : ℂ) ^ (-((n : ℕ) : ℤ)) * q ^ ((-((n : ℕ) : ℤ)) ^ 2)) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) := by
    rw [← eP.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hm : ((eP m : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
    rw [hm, neg_sq, zpow_neg, zpow_natCast,
      show ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) by rw [← inv_pow, inv_neg, inv_one],
      show (((m + 1 : ℕ) : ℤ) ^ 2) = (((m + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [h0, hpos_eq, hneg_eq]; ring

/-! ### Row 6.3.7: Cone forms of (A1)–(A4) (`p5:lem:psiphi-cone`) -/

/-- **Lemma 6.3.7 (first identity)** (`p5:lem:psiphi-cone`). With `Λ = (q; q)_∞ / (-q; q)_∞`,
for `0 < ‖q‖ < 1`,
`Λ ψ₀(q) = [∑_{n+j ≥ 0, n-j > 0} - ∑_{n+j < 0, n-j ≤ 0}] (-1)^j q^{n(5n+1)/2 - j(3j+1)/2}`. -/
theorem cone_psi0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (qPochhammerInf q q / qPochhammerInf (-q) q) * psi0 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (p.1.1 * (5 * p.1.1 + 1) / 2 - p.1.2 * (3 * p.1.2 + 1) / 2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (p.1.1 * (5 * p.1.1 + 1) / 2 - p.1.2 * (3 * p.1.2 + 1) / 2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  let g : ℤ × ℤ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 1) / 2 - p.2 * (3 * p.2 + 1) / 2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) := by
    refine cone_summable_of_zpow hq0 hq1 (α := 5 / 2) (β := 1 / 2) (γ := 3 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num)
      (fun p ↦ p.1 * (5 * p.1 + 1) / 2 - p.2 * (3 * p.2 + 1) / 2) (fun p ↦ ?_)
    rw [Int.cast_sub, cast_ediv_two_of_dvd (two_dvd_mul_five_add_one p.1),
      cast_ediv_two_of_dvd (two_dvd_mul_three_add_one p.2)]
    push_cast; ring
  have hsum_SP : Summable (fun p : {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_nonneg (by omega)]; constructor <;> omega) hg
  have hsum_SM : Summable (fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_neg (by omega)]; constructor <;> omega) hg
  have hsum_P' : Summable (fun p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_nonneg (by omega)]; constructor <;> omega) hg
  have hsum_M' : Summable (fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0} ↦ g p.1) :=
    cone_summable_sub (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_neg (by omega)]; constructor <;> omega) hg
  -- Step 1: Identify `- ∑_n ∑_{|j| < n+1} ...` with `S_pos - S_neg`.
  let eSP : (Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)) ≃
      {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2} :=
    { toFun := fun s ↦ ⟨(((s.1 + 1 : ℕ) : ℤ), s.2.1), by
        have h := Finset.mem_Ioo.mp s.2.2; constructor <;> omega⟩
      invFun := fun p ↦ ⟨(p.1.1 - 1).toNat, ⟨p.1.2, by
        rw [Finset.mem_Ioo]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : ((p.1.1 - 1).toNat : ℤ) = p.1.1 - 1 := Int.toNat_of_nonneg (by omega)
        push_cast; omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        dsimp only
        have h1 : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
        exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1])).mpr rfl)
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hn : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
        exact Prod.ext (by push_cast; omega) rfl }
  let eSM : (Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)) ≃
      {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} :=
    { toFun := fun s ↦ ⟨(-((s.1 + 1 : ℕ) : ℤ), s.2.1), by
        have h := Finset.mem_Ioo.mp s.2.2; constructor <;> omega⟩
      invFun := fun p ↦ ⟨(-p.1.1 - 1).toNat, ⟨p.1.2, by
        rw [Finset.mem_Ioo]
        have h1 := p.2.1; have h2 := p.2.2
        have hn : ((-p.1.1 - 1).toNat : ℤ) = -p.1.1 - 1 := Int.toNat_of_nonneg (by omega)
        push_cast; omega⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        dsimp only
        have h1 : (-(-((n + 1 : ℕ) : ℤ)) - 1).toNat = n := by omega
        exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1])).mpr rfl)
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hn : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        exact Prod.ext (by push_cast; omega) rfl }
  have hsigSP :
      Summable (fun s : Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ↦
        g (((s.1 + 1 : ℕ) : ℤ), s.2.1)) :=
    (eSP.summable_iff (f := fun p : {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2} ↦ g p.1)).mpr
      hsum_SP
  have hsigSM :
      Summable (fun s : Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) ↦
        g (-((s.1 + 1 : ℕ) : ℤ), s.2.1)) :=
    (eSM.summable_iff (f := fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ↦ g p.1)).mpr
      hsum_SM
  have hsum_Ioo1 :
      Summable (fun n : ℕ ↦
        ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          g (((n + 1 : ℕ) : ℤ), j)) :=
    ((hsigSP.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable).congr fun n ↦
      Finset.sum_coe_sort (Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ))
        (fun j ↦ g (((n + 1 : ℕ) : ℤ), j))
  have hsum_Ioo2 :
      Summable (fun n : ℕ ↦
        ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          g (-((n + 1 : ℕ) : ℤ), j)) :=
    ((hsigSM.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable).congr fun n ↦
      Finset.sum_coe_sort (Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ))
        (fun j ↦ g (-((n + 1 : ℕ) : ℤ), j))
  have hS_eq :
      -(∑' n : ℕ,
          ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            (-1 : ℂ) ^ j *
              q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
              (1 - q ^ (n + 1))) =
        (∑' p : {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2}, g p.1) -
        (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p.1) := by
    rw [← tsum_neg]
    have hterm_eq : ∀ n : ℕ,
        -(∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            (-1 : ℂ) ^ j *
              q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
              (1 - q ^ (n + 1))) =
          (∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            g (((n + 1 : ℕ) : ℤ), j)) -
          (∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            g (-((n + 1 : ℕ) : ℤ), j)) := by
      intro n
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g]
      set k : ℕ := n + 1
      have hdvd_nat : 2 ∣ k * (5 * k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · refine ⟨m * (5 * (m + m) - 1), ?_⟩
          rw [hm]; ring
        · refine ⟨(2 * m + 1) * (5 * m + 2), ?_⟩
          rw [hm]
          have hsub : 5 * (2 * m + 1) - 1 = 2 * (5 * m + 2) := by omega
          rw [hsub]; ring
      have hn_mul : 2 * (((k * (5 * k - 1) / 2 : ℕ) : ℤ)) = (k : ℤ) * (5 * (k : ℤ) - 1) := by
        have hn : 2 * (k * (5 * k - 1) / 2) = k * (5 * k - 1) := Nat.mul_div_cancel' hdvd_nat
        have hZ := congrArg (Nat.cast (R := ℤ)) hn
        rw [Int.natCast_mul, Int.natCast_mul, Nat.cast_sub (by omega : 1 ≤ 5 * k),
          Int.natCast_mul] at hZ
        simpa using hZ
      have hcast_eq : (((k * (5 * k - 1) / 2 : ℕ) : ℤ)) =
          (-(k : ℤ)) * (5 * (-(k : ℤ)) + 1) / 2 := by
        have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one (-(k : ℤ)))
        linarith
      have hadd_eq : (((k * (5 * k - 1) / 2 : ℕ) : ℤ)) + (k : ℤ) =
          (k : ℤ) * (5 * (k : ℤ) + 1) / 2 := by
        have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one (k : ℤ))
        linarith
      have hqp :
          q ^ ((((k * (5 * k - 1) / 2 : ℕ) : ℤ)) - j * (3 * j + 1) / 2) * q ^ k =
            q ^ ((k : ℤ) * (5 * (k : ℤ) + 1) / 2 - j * (3 * j + 1) / 2) := by
        rw [← zpow_natCast q k, ← zpow_add₀ hqne]
        congr 1; linarith
      rw [mul_sub, mul_one, mul_assoc, hqp, hcast_eq]
      ring
    simp_rw [hterm_eq]
    rw [hsum_Ioo1.tsum_sub hsum_Ioo2]
    have hEq1 : (∑' n : ℕ, ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          g (((n + 1 : ℕ) : ℤ), j)) =
        ∑' p : {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2}, g p.1 := by
      rw [← eSP.tsum_eq]
      change _ = ∑' s : Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
        g (((s.1 + 1 : ℕ) : ℤ), s.2.1)
      rw [hsigSP.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      refine tsum_congr fun n ↦ ?_
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort (Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ))
        (fun j ↦ g (((n + 1 : ℕ) : ℤ), j))).symm
    have hEq2 : (∑' n : ℕ, ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          g (-((n + 1 : ℕ) : ℤ), j)) =
        ∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p.1 := by
      rw [← eSM.tsum_eq]
      change _ = ∑' s : Σ n : ℕ, Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
        g (-((s.1 + 1 : ℕ) : ℤ), s.2.1)
      rw [hsigSM.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      refine tsum_congr fun n ↦ ?_
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort (Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ))
        (fun j ↦ g (-((n + 1 : ℕ) : ℤ), j))).symm
    rw [hEq1, hEq2]
  -- Step 2: Split the two target cones into strict cones plus boundary diagonals.
  let ePosSplit :
      {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2} ⊕ ℕ ≃
      {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2} :=
    { toFun := fun s ↦ match s with
        | Sum.inl p => ⟨p.1, ⟨p.2.1.le, p.2.2⟩⟩
        | Sum.inr n => ⟨(((n + 1 : ℕ) : ℤ), -((n + 1 : ℕ) : ℤ)), by omega⟩
      invFun := fun p ↦
        if h0 : 0 < p.1.1 + p.1.2 then Sum.inl ⟨p.1, ⟨h0, p.2.2⟩⟩
        else Sum.inr (p.1.1 - 1).toNat
      left_inv := fun s ↦ by
        cases s with
        | inl p => simp [p.2.1]
        | inr n => simp
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        by_cases h0 : 0 < n + j
        · simp [h0]
        · simp only [h0]
          apply Subtype.ext; dsimp only
          have hn : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
          exact Prod.ext (by push_cast; omega) (by push_cast; omega) }
  let eNegSplit :
      {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ⊕ ℕ ≃
      {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0} :=
    { toFun := fun s ↦ match s with
        | Sum.inl p => ⟨p.1, ⟨p.2.1, p.2.2.le⟩⟩
        | Sum.inr m => ⟨(-((m + 1 : ℕ) : ℤ), -((m + 1 : ℕ) : ℤ)), by omega⟩
      invFun := fun p ↦
        if h0 : p.1.1 - p.1.2 < 0 then Sum.inl ⟨p.1, ⟨p.2.1, h0⟩⟩
        else Sum.inr (-p.1.1 - 1).toNat
      left_inv := fun s ↦ by
        cases s with
        | inl p => simp [p.2.2]
        | inr m => simp
      right_inv := fun ⟨⟨n, j⟩, ⟨h1, h2⟩⟩ ↦ by
        by_cases h0 : n - j < 0
        · simp [h0]
        · simp only [h0]
          apply Subtype.ext; dsimp only
          have hn : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
          exact Prod.ext (by push_cast; omega) (by push_cast; omega) }
  have hP'_split :
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2}, g p.1) =
        (∑' p : {p : ℤ × ℤ // 0 < p.1 + p.2 ∧ 0 < p.1 - p.2}, g p.1) +
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) := by
    have hsum_s : Summable (fun s ↦ g (ePosSplit s).1) :=
      (ePosSplit.summable_iff (f := fun p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2} ↦ g p.1)).mpr
        hsum_P'
    rw [← ePosSplit.tsum_eq,
      (HasSum.sum (hsum_s.comp_injective Sum.inl_injective).hasSum
        (hsum_s.comp_injective Sum.inr_injective).hasSum).tsum_eq]
    refine congrArg₂ (· + ·) (tsum_congr fun _ ↦ rfl) (tsum_congr fun n ↦ ?_)
    simp only [Function.comp_apply, ePosSplit, g, Equiv.coe_fn_mk]
    set k : ℕ := n + 1
    have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hexp : (k : ℤ) * (5 * (k : ℤ) + 1) / 2 - (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) / 2 =
        ((k ^ 2 + k : ℕ) : ℤ) := by
      have h1 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one (k : ℤ))
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_three_add_one (-(k : ℤ)))
      push_cast; linarith
    rw [hsign, hexp, zpow_natCast]
  have hM'_split :
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0}, g p.1) =
        (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p.1) +
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) := by
    have hsum_s : Summable (fun s ↦ g (eNegSplit s).1) :=
      (eNegSplit.summable_iff (f := fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0} ↦ g p.1)).mpr
        hsum_M'
    rw [← eNegSplit.tsum_eq,
      (HasSum.sum (hsum_s.comp_injective Sum.inl_injective).hasSum
        (hsum_s.comp_injective Sum.inr_injective).hasSum).tsum_eq]
    refine congrArg₂ (· + ·) (tsum_congr fun _ ↦ rfl) (tsum_congr fun m ↦ ?_)
    simp only [Function.comp_apply, eNegSplit, g, Equiv.coe_fn_mk]
    set k : ℕ := m + 1
    have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hexp : (-(k : ℤ)) * (5 * (-(k : ℤ)) + 1) / 2 - (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) / 2 =
        ((k ^ 2 : ℕ) : ℤ) := by
      have h1 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_one (-(k : ℤ)))
      have h2 := Int.mul_ediv_cancel' (two_dvd_mul_three_add_one (-(k : ℤ)))
      push_cast; linarith
    rw [hsign, hexp, zpow_natCast]
  -- Step 3: Combine with `hecke_psi0` and `lambda_eq_jtp_sum`.
  have hA1 := hecke_psi0 hq0 hq1
  have hLam := lambda_eq_jtp_sum hq0 hq1
  have hne_q := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hne_neg := qPochhammerInf_neg_ne_zero hq1
  have hmul_A1 :
      (qPochhammerInf q q / qPochhammerInf (-q) q) * (1 + 2 * psi0 q) =
        1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
                (1 - q ^ (n + 1)) := by
    rw [hA1, ← mul_assoc]
    have hcancel : (qPochhammerInf q q / qPochhammerInf (-q) q) *
        (qPochhammerInf (-q) q / qPochhammerInf q q) = 1 := by
      field_simp [hne_q, hne_neg]
    rw [hcancel, one_mul]
  change (qPochhammerInf q q / qPochhammerInf (-q) q) * psi0 q =
    (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2}, g p.1) -
    (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0}, g p.1)
  rw [hP'_split, hM'_split]
  linear_combination (hmul_A1 - hLam) / 2 + hS_eq

/-- **Lemma 6.3.7 (second identity)** (`p5:lem:psiphi-cone`). With `Λ = (q; q)_∞ / (-q; q)_∞`,
for `0 < ‖q‖ < 1`,
`Λ ψ₁(q) = [∑_{n+j ≥ 0, n-j ≥ 0} - ∑_{n+j < 0, n-j < 0}] (-1)^j q^{n(5n+3)/2 - j(3j+1)/2}`. -/
theorem cone_psi1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (qPochhammerInf q q / qPochhammerInf (-q) q) * psi1 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (p.1.1 * (5 * p.1.1 + 3) / 2 - p.1.2 * (3 * p.1.2 + 1) / 2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (p.1.1 * (5 * p.1.1 + 3) / 2 - p.1.2 * (3 * p.1.2 + 1) / 2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  let g : ℤ × ℤ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 3) / 2 - p.2 * (3 * p.2 + 1) / 2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) := by
    refine cone_summable_of_zpow hq0 hq1 (α := 5 / 2) (β := 3 / 2) (γ := 3 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num)
      (fun p ↦ p.1 * (5 * p.1 + 3) / 2 - p.2 * (3 * p.2 + 1) / 2) (fun p ↦ ?_)
    rw [Int.cast_sub, cast_ediv_two_of_dvd (two_dvd_mul_five_add_three p.1),
      cast_ediv_two_of_dvd (two_dvd_mul_three_add_one p.2)]
    push_cast; ring
  have hA2 := hecke_psi1 hq0 hq1
  have hne_q := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hne_neg := qPochhammerInf_neg_ne_zero hq1
  rw [hA2, ← mul_assoc]
  have hcancel : (qPochhammerInf q q / qPochhammerInf (-q) q) *
      (qPochhammerInf (-q) q / qPochhammerInf q q) = 1 := by
    field_simp [hne_q, hne_neg]
  rw [hcancel, one_mul, ← tsum_Icc_sub_eq_cone_sub hg]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g]
  have hcast : ((n * (5 * n + 3) / 2 : ℕ) : ℤ) = (n : ℤ) * (5 * (n : ℤ) + 3) / 2 := by
    rw [Int.natCast_ediv]; push_cast; rfl
  have hshift : (n : ℤ) * (5 * (n : ℤ) + 3) / 2 + (2 * (n : ℤ) + 1) =
      (-(n : ℤ) - 1) * (5 * (-(n : ℤ) - 1) + 3) / 2 := by
    have h1 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three (n : ℤ))
    have h2 := Int.mul_ediv_cancel' (two_dvd_mul_five_add_three (-(n : ℤ) - 1))
    linarith
  have hqp :
      q ^ ((n : ℤ) * (5 * (n : ℤ) + 3) / 2 - j * (3 * j + 1) / 2) * q ^ (2 * n + 1) =
        q ^ ((-(n : ℤ) - 1) * (5 * (-(n : ℤ) - 1) + 3) / 2 - j * (3 * j + 1) / 2) := by
    rw [← zpow_natCast q (2 * n + 1), ← zpow_add₀ hqne]
    congr 1; push_cast; linarith
  rw [hcast, mul_sub, mul_one, mul_assoc, hqp]

/-- **Lemma 6.3.7 (third identity)** (`p5:lem:psiphi-cone`). With `Π = (q²; q²)_∞ / (-q; q²)_∞`,
for `0 < ‖q‖ < 1`,
`Π φ₀(q) = [∑_{n+j ≥ 0, n-j ≥ 0} - ∑_{n+j < 0, n-j < 0}] (-1)^j q^{5n² + 2n - 3j² - j}`. -/
theorem cone_phi0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (-q) (q ^ 2)) * phi0 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (5 * p.1.1 ^ 2 + 2 * p.1.1 - 3 * p.1.2 ^ 2 - p.1.2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (5 * p.1.1 ^ 2 + 2 * p.1.1 - 3 * p.1.2 ^ 2 - p.1.2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  let g : ℤ × ℤ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.2 * q ^ (5 * p.1 ^ 2 + 2 * p.1 - 3 * p.2 ^ 2 - p.2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) := by
    refine cone_summable_of_zpow hq0 hq1 (α := 5) (β := 2) (γ := 3) (δ := 1)
      (by norm_num) (by norm_num)
      (fun p ↦ 5 * p.1 ^ 2 + 2 * p.1 - 3 * p.2 ^ 2 - p.2) (fun p ↦ by push_cast; ring)
  have hA3 := hecke_phi0 hq0 hq1
  have hne_q2 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq2
  have hne_neg := qPochhammerInf_neg_sq_ne_zero hq1
  rw [hA3, ← mul_assoc]
  have hcancel : (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (-q) (q ^ 2)) *
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) = 1 := by
    field_simp [hne_q2, hne_neg]
  rw [hcancel, one_mul, ← tsum_Icc_sub_eq_cone_sub hg]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g]
  have hqp :
      q ^ (5 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 3 * j ^ 2 - j) * q ^ (6 * n + 3) =
        q ^ (5 * (-(n : ℤ) - 1) ^ 2 + 2 * (-(n : ℤ) - 1) - 3 * j ^ 2 - j) := by
    rw [← zpow_natCast q (6 * n + 3), ← zpow_add₀ hqne]
    congr 1; push_cast; ring
  rw [mul_sub, mul_one, mul_assoc, hqp]

/-- **Lemma 6.3.7 (fourth identity)** (`p5:lem:psiphi-cone`). With `Π = (q²; q²)_∞ / (-q; q²)_∞`,
for `0 < ‖q‖ < 1`,
`q⁻¹ Π φ₁(q) = [∑_{n+j ≥ 0, n-j ≥ 0} - ∑_{n+j < 0, n-j < 0}] (-1)^j q^{5n² + 4n - 3j² - j}`. -/
theorem cone_phi1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    q⁻¹ * (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (-q) (q ^ 2)) * phi1 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (5 * p.1.1 ^ 2 + 4 * p.1.1 - 3 * p.1.2 ^ 2 - p.1.2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 *
          q ^ (5 * p.1.1 ^ 2 + 4 * p.1.1 - 3 * p.1.2 ^ 2 - p.1.2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  let g : ℤ × ℤ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.2 * q ^ (5 * p.1 ^ 2 + 4 * p.1 - 3 * p.2 ^ 2 - p.2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) := by
    refine cone_summable_of_zpow hq0 hq1 (α := 5) (β := 4) (γ := 3) (δ := 1)
      (by norm_num) (by norm_num)
      (fun p ↦ 5 * p.1 ^ 2 + 4 * p.1 - 3 * p.2 ^ 2 - p.2) (fun p ↦ by push_cast; ring)
  have hA4 := hecke_phi1 hq0 hq1
  have hne_q2 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq2
  have hne_neg := qPochhammerInf_neg_sq_ne_zero hq1
  rw [hA4]
  have hcancel :
      q⁻¹ * (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf (-q) (q ^ 2)) *
          (q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
            ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              (-1 : ℂ) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 3 * j ^ 2 - j) *
                (1 - q ^ (2 * n + 1))) =
        ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 3 * j ^ 2 - j) *
            (1 - q ^ (2 * n + 1)) := by
    field_simp [hqne, hne_q2, hne_neg]
  rw [hcancel, ← tsum_Icc_sub_eq_cone_sub hg]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g]
  have hqp :
      q ^ (5 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 3 * j ^ 2 - j) * q ^ (2 * n + 1) =
        q ^ (5 * (-(n : ℤ) - 1) ^ 2 + 4 * (-(n : ℤ) - 1) - 3 * j ^ 2 - j) := by
    rw [← zpow_natCast q (2 * n + 1), ← zpow_add₀ hqne]
    congr 1; push_cast; ring
  rw [mul_sub, mul_one, mul_assoc, hqp]

end MockTheta.FifthOrder.Fifth
