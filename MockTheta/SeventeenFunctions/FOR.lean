import Mathlib
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.CorrectionR
import MockTheta.LerchSums.MuTilde
import MockTheta.LerchSums.Theta
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.ChoiBailey
import MockTheta.Kernel.QPoch
import MockTheta.FifthOrderVector.Basic

/-!
# The Folsom–Ono–Rhoades theorems and the two limit principles

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (`p6:lem:blockbound`, `p6:lem:Rbound`,
`p6:lem:cuspsize`, `p6:lem:thetalawgamma`, `p6:prop:gammatransform`, `p6:thm:forproved`,
`p6:cor:for11`, `p6:cor:ramasym`, `p6:lem:blocklower`, `p6:prop:twolimit`).

Proves upper and lower bounds for `q`-Pochhammer blocks, a size bound for the correction `R` on
the real line, theta and eta bounds at cusps, the theta law for `γ`, Folsom–Ono–Rhoades Theorems
1.2 and 1.1 (rank and crank generating functions at roots of unity), Ramanujan's asymptotic
formula for `f(-e^{-t})`, and the two limit principles.

## Main declarations
* `MockTheta.SeventeenFunctions.pochhammer_block_bound`, `pochhammer_block_lower` — block bounds.
* `MockTheta.SeventeenFunctions.correctionR_real_bound` — the size bound for `R`.
* `MockTheta.SeventeenFunctions.theta_eta_cusp_bounds`, `theta_gamma_law` — cusp bounds and theta law.
* `MockTheta.SeventeenFunctions.FOR.gamma_transform` — the transformation under `γ`.
* `MockTheta.SeventeenFunctions.FOR.theorem12`, `theorem11` — Folsom–Ono–Rhoades Theorems 1.2 and 1.1.
* `MockTheta.SeventeenFunctions.ramanujan_asymptotic` — Ramanujan's asymptotic formula.
* `MockTheta.SeventeenFunctions.two_limit_principles` — the two limit principles (`p6:prop:twolimit`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.9.22`, `7.9.24`,
`7.9.25`, `7.9.26`, `7.9.27`, `7.9.28`, `7.9.29`, `7.9.32`, `7.9.33`, `7.9.34`.
-/

open Complex Real Filter Topology Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch etaMultiplier jacobiTheta correctionR muTilde)
open MockTheta.SeventeenFunctions.ThirdLocal (thirdF)
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)
open MockTheta.FifthOrderVector.Theta (ee)

namespace MockTheta.SeventeenFunctions

/-! ### Rows 7.9.22, 7.9.24–7.9.26: Analytic bounds and theta transformation -/

/-- Partial product `P_n(t) = ∏_{j=1}^n (1 + y_j e^{-s_j t})` with `s_j = κ j - κ'`
(Lemmas `7.9.22`, `7.9.33`, Proposition `7.9.34`). -/
noncomputable def blockProd (y : ℕ → ℂ) (κ κ' : ℕ) (n : ℕ) (t : ℝ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 n, (1 + y j * cexp (-((κ * j - κ' : ℤ) : ℂ) * (t : ℂ)))

/-- Helper: polynomial root factorization `∏_{r=1}^N (1 + y_r σ) = 1 - (-1)^N α σ^N`
when `y₁, …, y_N` are distinct roots of `y^N = α`. -/
private lemma prod_one_add_roots {N : ℕ} (hN : 1 ≤ N) {α : ℂ} {y : ℕ → ℂ}
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (hy_root : ∀ j ∈ Finset.Icc 1 N, y j ^ N = α) (σ : ℂ) :
    ∏ r ∈ Finset.Icc 1 N, (1 + y r * σ) = 1 - (-1 : ℂ) ^ N * α * σ ^ N := by
  by_cases hσ : σ = 0
  · subst hσ
    have hN0 : N ≠ 0 := by omega
    simp [zero_pow hN0]
  · -- Polynomial identity `∏_{r ∈ Icc 1 N} (X - C (y r)) = X ^ N - C α`
    let s : Finset ℕ := Finset.Icc 1 N
    let S : Finset ℂ := s.image y
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injOn hy_inj]; simp [s]
    let p : Polynomial ℂ := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
    let q : Polynomial ℂ := Polynomial.X ^ N - Polynomial.C α
    have hp_monic : p.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z
    have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C α (by omega : N ≠ 0)
    have hp_deg : p.natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z]
      simp [Polynomial.natDegree_X_sub_C, hcard]
    have hq_deg : q.natDegree = N := Polynomial.natDegree_X_pow_sub_C α
    have hdvd : p ∣ q := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab
      · intro z hz
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero]
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact hy_root j hj
    have hpq : p = q :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp_monic hq_monic hdvd (by omega)).symm
    have heval := congrArg (Polynomial.eval (-σ⁻¹)) hpq
    simp only [p, q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow] at heval
    rw [Finset.prod_image (fun a ha b hb h ↦ hy_inj ha hb h)] at heval
    have hscale : ∏ r ∈ s, (1 + y r * σ) =
        (-σ) ^ N * ∏ r ∈ s, (-σ⁻¹ - y r) := by
      have hcard_s : s.card = N := by simp [s]
      rw [← hcard_s, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      field_simp [hσ]; ring
    rw [hscale, heval]
    have h1 : (-σ) ^ N * (-σ⁻¹) ^ N = 1 := by
      rw [← mul_pow]; field_simp [hσ]; norm_num
    calc (-σ) ^ N * ((-σ⁻¹) ^ N - α)
        = (-σ) ^ N * (-σ⁻¹) ^ N - (-1 : ℂ) ^ N * α * σ ^ N := by
          rw [mul_sub, show (-σ) ^ N = (-1 : ℂ) ^ N * σ ^ N by rw [← mul_pow]; ring_nf]
          ring
      _ = 1 - (-1 : ℂ) ^ N * α * σ ^ N := by rw [h1]

/-- Helper: telescoping bound for products of `N` factors each of norm `≤ 2`. -/
private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 2) (hb : ∀ i ∈ s, ‖b i‖ ≤ 2) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * (2 : ℝ) ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ (2 : ℝ) ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖a i‖ ≤ ∏ _i ∈ s, (2 : ℝ) := by
            gcongr with i hi; exact ha i (Finset.mem_insert_of_mem hi)
        _ = (2 : ℝ) ^ s.card := by simp
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))
    have hbx : ‖b x‖ ≤ 2 := hb x (Finset.mem_insert_self x s)
    have hax : ‖a x - b x‖ ≤ δ := hab x (Finset.mem_insert_self x s)
    calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ δ * (2 : ℝ) ^ s.card + 2 * ((s.card : ℝ) * (2 : ℝ) ^ (s.card - 1) * δ) := by
          gcongr
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.card + 1 - 1) * δ := by
          rcases s.card with _ | k
          · simp
          · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            have : 2 * ((k + 1 : ℝ) * (2 : ℝ) ^ k * δ) = (k + 1 : ℝ) * (2 : ℝ) ^ (k + 1) * δ := by
              rw [pow_succ]; ring
            linarith

/-- Helper: periodicity `y (m * N + r) = y r` from `∀ j, y (j + N) = y j`. -/
private lemma per_mul_add {N : ℕ} {y : ℕ → ℂ} (hy : ∀ j : ℕ, y (j + N) = y j) (m r : ℕ) :
    y (m * N + r) = y r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * N + r = (m * N + r) + N by ring, hy, ih]

/-- Helper: `‖y j‖ = 1` when `y j ^ N = (-1)^k` and `1 ≤ N`. -/
private lemma norm_eq_one_of_pow_eq_neg_one_pow {N k : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ^ N = (-1 : ℂ) ^ k) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ N = 1 := by
    rw [← norm_pow, hz, norm_pow, norm_neg, norm_one, one_pow]
  have hpos : 0 ≤ ‖z‖ := norm_nonneg z
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (pow_lt_one₀ hpos hlt (by omega)) h1
  · exact ne_of_gt (one_lt_pow₀ hgt (by omega)) h1

/-- Helper: splitting `blockProd` into `M = n / N` complete blocks and a remainder of `< N` factors. -/
private lemma blockProd_split {N κ κ' : ℕ} (hN : 1 ≤ N) (y : ℕ → ℂ)
    (hy_per : ∀ j : ℕ, y (j + N) = y j) (n : ℕ) (t : ℝ) :
    blockProd y κ κ' n t =
      (∏ m ∈ Finset.range (n / N),
        ∏ r ∈ Finset.Icc 1 N,
          (1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
            cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))) *
      (∏ r ∈ Finset.Icc 1 (n % N),
        (1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))) := by
  have hfactor : ∀ (m r : ℕ),
      (1 : ℂ) + y (m * N + r) * cexp (-(((κ : ℤ) * ((m * N + r : ℕ) : ℤ) - (κ' : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
        cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)) := by
    intro m r
    rw [per_mul_add hy_per m r, mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hstep : ∀ (a b : ℕ),
      blockProd y κ κ' (a + b) t =
        blockProd y κ κ' a t *
          ∏ r ∈ Finset.Icc 1 b,
            (1 + y (a + r) * cexp (-(((κ : ℤ) * ((a + r : ℕ) : ℤ) - (κ' : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
    intro a b
    unfold blockProd
    induction b with
    | zero => simp
    | succ b ih =>
      have h1 : Finset.Icc 1 (a + (b + 1)) = insert (a + b + 1) (Finset.Icc 1 (a + b)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : a + b + 1 ∉ Finset.Icc 1 (a + b) := by simp
      have hnot2 : b + 1 ∉ Finset.Icc 1 b := by simp
      rw [h1, Finset.prod_insert hnot1, ih, h2, Finset.prod_insert hnot2]
      have harg : a + b + 1 = a + (b + 1) := by omega
      rw [harg]; ring
  have hblocks : ∀ M : ℕ,
      blockProd y κ κ' (M * N) t =
        ∏ m ∈ Finset.range M,
          ∏ r ∈ Finset.Icc 1 N,
            (1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
              cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))) := by
    intro M
    induction M with
    | zero => simp [blockProd]
    | succ M ih =>
      rw [show (M + 1) * N = M * N + N by ring, hstep (M * N) N, ih, Finset.prod_range_succ]
      have hlast : ∏ r ∈ Finset.Icc 1 N,
            (1 + y (M * N + r) * cexp (-(((κ : ℤ) * ((M * N + r : ℕ) : ℤ) - (κ' : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          ∏ r ∈ Finset.Icc 1 N,
            (1 + y r * cexp (-((κ * M * N : ℕ) : ℂ) * (t : ℂ)) *
              cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))) :=
        Finset.prod_congr rfl fun r _ ↦ hfactor M r
      rw [hlast]
  have hdiv : n = (n / N) * N + n % N := by
    have := Nat.div_add_mod n N; linarith
  conv_lhs => rw [hdiv]
  rw [hstep ((n / N) * N) (n % N), hblocks (n / N)]
  have hrem : ∏ r ∈ Finset.Icc 1 (n % N),
        (1 + y ((n / N) * N + r) *
          cexp (-(((κ : ℤ) * (((n / N) * N + r : ℕ) : ℤ) - (κ' : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
      ∏ r ∈ Finset.Icc 1 (n % N),
        (1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))) :=
    Finset.prod_congr rfl fun r _ ↦ hfactor (n / N) r
  rw [hrem]

/-- Helper: single-block perturbation estimate `|B_m - (1 - (-1)^N α σ_m^N)| ≤ C_N t σ_m`. -/
private lemma block_perturbation_bound {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    {α : ℂ} {y : ℕ → ℂ} (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (hy_root : ∀ j ∈ Finset.Icc 1 N, y j ^ N = α)
    (hα_norm : ∃ k : ℕ, α = (-1 : ℂ) ^ k)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let σm : ℝ := Real.exp (-((κ * m * N : ℕ) : ℝ) * t)
    let CN : ℝ := (κ : ℝ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (N - 1)
    ‖(∏ r ∈ Finset.Icc 1 N,
        (1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))) -
      (1 - (-1 : ℂ) ^ N * α * (σm : ℂ) ^ N)‖ ≤ CN * t * σm := by
  intro σm CN
  have hσ_eq : cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) = (σm : ℂ) := by
    simp only [σm, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hσ_pos : 0 < σm := Real.exp_pos _
  have hσ_le1 : σm ≤ 1 := by
    simp only [σm, Real.exp_le_one_iff]
    have : 0 ≤ ((κ * m * N : ℕ) : ℝ) * t := by positivity
    linarith
  rw [← prod_one_add_roots hN hy_inj hy_root (σm : ℂ)]
  have hδ : 0 ≤ (κ : ℝ) * (N : ℝ) * t * σm := by positivity
  have hle := norm_prod_sub_prod_le (Finset.Icc 1 N)
    (fun r ↦ 1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
      cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))
    (fun r ↦ 1 + y r * (σm : ℂ)) hδ
    (fun r hr ↦ by
      obtain ⟨k0, hk0⟩ := hα_norm
      have hy1 : ‖y r‖ = 1 := norm_eq_one_of_pow_eq_neg_one_pow hN (hk0 ▸ hy_root r hr)
      have hs_nn : (0 : ℝ) ≤ ((κ * r - κ' : ℤ) : ℝ) := by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have : κ' ≤ κ * r := hκle.trans (Nat.le_mul_of_pos_right κ hr1)
        exact_mod_cast (by omega : (0 : ℤ) ≤ (κ * r : ℤ) - (κ' : ℤ))
      have he1 : ‖cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)).re = -(((κ * r - κ' : ℤ) : ℝ) * t) := by
          simp [Complex.mul_re]; ring
        rw [hre]; nlinarith
      calc ‖1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
              cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖y r * (σm : ℂ) * cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ := by
            rw [hσ_eq]; exact norm_add_le _ _
        _ = 1 + ‖y r‖ * σm * ‖cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ := by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos]
        _ ≤ 1 + 1 * 1 * 1 := by rw [hy1]; gcongr
        _ = 2 := by norm_num)
    (fun r hr ↦ by
      obtain ⟨k0, hk0⟩ := hα_norm
      have hy1 : ‖y r‖ = 1 := norm_eq_one_of_pow_eq_neg_one_pow hN (hk0 ▸ hy_root r hr)
      calc ‖1 + y r * (σm : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖y r * (σm : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖y r‖ * σm := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos]
        _ ≤ 1 + 1 * 1 := by rw [hy1]; linarith
        _ = 2 := by norm_num)
    (fun r hr ↦ by
      obtain ⟨k0, hk0⟩ := hα_norm
      have hy1 : ‖y r‖ = 1 := norm_eq_one_of_pow_eq_neg_one_pow hN (hk0 ▸ hy_root r hr)
      rw [hσ_eq]
      have hdiff : (1 + y r * (σm : ℂ) * cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))) -
          (1 + y r * (σm : ℂ)) =
          y r * (σm : ℂ) * (cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)) - 1) := by ring
      rw [hdiff, norm_mul, norm_mul, hy1, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hσ_pos]
      set u : ℝ := ((κ * r - κ' : ℤ) : ℝ) * t
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2
      have hs_nn : (0 : ℝ) ≤ ((κ * r - κ' : ℤ) : ℝ) := by
        have : κ' ≤ κ * r := hκle.trans (Nat.le_mul_of_pos_right κ hr1)
        exact_mod_cast (by omega : (0 : ℤ) ≤ (κ * r : ℤ) - (κ' : ℤ))
      have hs_le : ((κ * r - κ' : ℤ) : ℝ) ≤ (κ : ℝ) * (N : ℝ) := by
        have h1 : (κ * r : ℤ) - (κ' : ℤ) ≤ (κ * N : ℤ) := by
          have : κ * r ≤ κ * N := Nat.mul_le_mul_left κ hrN
          omega
        exact_mod_cast h1
      have hu_nn : 0 ≤ u := mul_nonneg hs_nn ht.le
      have hexp_diff : ‖cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)) - 1‖ = 1 - Real.exp (-u) := by
        have harg : -((κ * r - κ' : ℤ) : ℂ) * (t : ℂ) = ((-u : ℝ) : ℂ) := by
          simp only [u]; push_cast; ring
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [harg, ← Complex.ofReal_exp, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      rw [hexp_diff]
      have h1m : 1 - Real.exp (-u) ≤ u := by
        have := Real.add_one_le_exp (-u)
        linarith
      have hu_le : u ≤ (κ : ℝ) * (N : ℝ) * t := mul_le_mul_of_nonneg_right hs_le ht.le
      calc σm * (1 - Real.exp (-u)) ≤ σm * u := by gcongr
        _ ≤ σm * ((κ : ℝ) * (N : ℝ) * t) := by gcongr
        _ = (κ : ℝ) * (N : ℝ) * t * σm := by ring)
  have hcard : (Finset.Icc 1 N).card = N := by simp
  rw [hcard] at hle
  refine hle.trans_eq ?_
  simp only [CN]; ring

/-- Helper: geometric sum bound `∑_{m < M} t * exp(-a * m * t) ≤ 2 / a` when `0 < a * t ≤ 1/2`. -/
private lemma sum_t_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1 / 2) (M : ℕ) :
    ∑ m ∈ Finset.range M, t * Real.exp (-(a * (m : ℝ) * t)) ≤ 2 / a := by
  have hgeom : ∑ m ∈ Finset.range M, t * Real.exp (-(a * (m : ℝ) * t)) =
      t * ∑ m ∈ Finset.range M, (Real.exp (-(a * t))) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  rw [hgeom]
  have hlt1 : Real.exp (-(a * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [geom_sum_eq hlt1.ne]
  have h1m_ge : a * t / 2 ≤ 1 - Real.exp (-(a * t)) := by
    -- `exp(-u) ≤ 1 / (1 + u) ≤ 1 - u/2` for `0 ≤ u ≤ 1/2` (actually `u ≤ 1`)
    have h1 : 1 + a * t ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
    have h2 : Real.exp (-(a * t)) = (Real.exp (a * t))⁻¹ := Real.exp_neg _
    rw [h2]
    have h3 : (Real.exp (a * t))⁻¹ ≤ (1 + a * t)⁻¹ := inv_anti₀ (by positivity) h1
    have h4 : (1 + a * t)⁻¹ ≤ 1 - a * t / 2 := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have h5 : (1 - a * t / 2) * (1 + a * t) = 1 + a * t / 2 * (1 - a * t) := by ring
      have h6 : 0 ≤ a * t / 2 * (1 - a * t) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hnum : 1 - Real.exp (-(a * t)) ^ M ≤ 1 := by
    have : 0 ≤ Real.exp (-(a * t)) ^ M := pow_nonneg (Real.exp_pos _).le M
    linarith
  have hnum_nn : 0 ≤ 1 - Real.exp (-(a * t)) ^ M := by
    have : Real.exp (-(a * t)) ^ M ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hlt1.le
    linarith
  have hdiv : (Real.exp (-(a * t)) ^ M - 1) / (Real.exp (-(a * t)) - 1) ≤ 2 / (a * t) := by
    rw [show (Real.exp (-(a * t)) ^ M - 1) / (Real.exp (-(a * t)) - 1) =
        (1 - Real.exp (-(a * t)) ^ M) / (1 - Real.exp (-(a * t))) by
      rw [← neg_sub 1 _, ← neg_sub 1 _, neg_div_neg_eq]]
    have hden_pos : 0 < 1 - Real.exp (-(a * t)) := by linarith
    calc (1 - Real.exp (-(a * t)) ^ M) / (1 - Real.exp (-(a * t)))
        ≤ 1 / (a * t / 2) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          calc (1 - Real.exp (-(a * t)) ^ M) * (a * t / 2)
              ≤ 1 * (a * t / 2) := mul_le_mul_of_nonneg_right hnum (by positivity)
            _ ≤ 1 * (1 - Real.exp (-(a * t))) := by linarith
      _ = 2 / (a * t) := by field_simp [ha.ne', ht.ne']
  calc t * ((Real.exp (-(a * t)) ^ M - 1) / (Real.exp (-(a * t)) - 1))
      ≤ t * (2 / (a * t)) := by gcongr
    _ = 2 / a := by field_simp [ha.ne', ht.ne']

/-- **Lemma 7.9.22** (`p6:lem:blockbound`). Bounded Pochhammer products at a root of unity when
`y₁, …, y_N` are the `N` distinct roots of `y^N = (-1)^N` extended `N`-periodically. -/
theorem pochhammer_block_bound {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    (y : ℕ → ℂ)
    (hy_per : ∀ j : ℕ, y (j + N) = y j)
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (hy_root : ∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ N) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (∀ n : ℕ, ‖blockProd y κ κ' n t‖ ≤ C) ∧
        (∀ n : ℕ, N ≤ n → ‖blockProd y κ κ' n t‖ ≤ C * t) ∧
        (∀ n : ℕ, 2 * N ≤ n → ‖blockProd y κ κ' n t‖ ≤ C * t ^ 2) := by
  have hκ_pos : 0 < κ := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_posR : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ_pos
  let CN : ℝ := (κ : ℝ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (N - 1)
  have hCN_pos : 0 < CN := by positivity
  let a : ℝ := (κ : ℝ) * (N : ℝ)
  have ha_pos : 0 < a := by positivity
  let C' : ℝ := Real.exp (2 * CN / a)
  have hC'_pos : 0 < C' := Real.exp_pos _
  let K1 : ℝ := (κ : ℝ) * (N : ℝ) ^ 2 + CN
  have hK1_pos : 0 < K1 := by positivity
  let C : ℝ := (2 : ℝ) ^ N * C' * max 1 (max CN (CN * K1))
  let t₀ : ℝ := 1 / (2 * a)
  refine ⟨C, t₀, by positivity, by positivity, fun t ht ht0 ↦ ?_⟩
  have hat : a * t ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht0 ha_pos.le
    have h2 : a * t₀ = 1 / 2 := by simp only [t₀]; field_simp [ha_pos.ne']
    linarith
  let B : ℕ → ℂ := fun m ↦ ∏ r ∈ Finset.Icc 1 N,
    (1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
      cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))
  have hB_pert : ∀ m : ℕ,
      ‖B m - (1 - (Real.exp (-((κ * m * N : ℕ) : ℝ) * t) : ℂ) ^ N)‖ ≤
        CN * t * Real.exp (-((κ * m * N : ℕ) : ℝ) * t) := by
    intro m
    have h := block_perturbation_bound hN hκ hκ' hκle hy_inj hy_root ⟨N, rfl⟩ m ht
    have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    simpa only [B, CN, hsign, one_mul] using h
  have hB_le : ∀ m : ℕ, ‖B m‖ ≤ 1 + CN * t * Real.exp (-(a * (m : ℝ) * t)) := by
    intro m
    have hp := hB_pert m
    set σm : ℝ := Real.exp (-((κ * m * N : ℕ) : ℝ) * t)
    have hσ_eq : -((κ * m * N : ℕ) : ℝ) * t = -(a * (m : ℝ) * t) := by
      simp only [a]; push_cast; ring
    have hσ_pos : 0 < σm := Real.exp_pos _
    have hσ_le1 : σm ≤ 1 := by
      simp only [σm, Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) (κ * m * N)]
    have h1m_le : ‖(1 : ℂ) - (σm : ℂ) ^ N‖ ≤ 1 := by
      rw [← Complex.ofReal_pow, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h0 : 0 ≤ σm ^ N := pow_nonneg hσ_pos.le N
      have h1 : σm ^ N ≤ 1 := pow_le_one₀ hσ_pos.le hσ_le1
      rw [abs_of_nonneg (by linarith)]; linarith
    have htri := norm_add_le (B m - (1 - (σm : ℂ) ^ N)) (1 - (σm : ℂ) ^ N)
    rw [sub_add_cancel] at htri
    rw [← hσ_eq]
    linarith
  have hB0 : ‖B 0‖ ≤ CN * t := by
    have hp := hB_pert 0
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
      Complex.ofReal_one, one_pow, sub_self, sub_zero, mul_one] at hp
    exact hp
  have hB1 : ‖B 1‖ ≤ K1 * t := by
    have hp := hB_pert 1
    set σ1 : ℝ := Real.exp (-((κ * 1 * N : ℕ) : ℝ) * t)
    have hσ1_le1 : σ1 ≤ 1 := by
      simp only [σ1, Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) (κ * 1 * N)]
    have h1m_le : ‖(1 : ℂ) - (σ1 : ℂ) ^ N‖ ≤ (κ : ℝ) * (N : ℝ) ^ 2 * t := by
      rw [← Complex.ofReal_pow, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hσ1_pow : σ1 ^ N = Real.exp (-((κ : ℝ) * (N : ℝ) ^ 2 * t)) := by
        simp only [σ1, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hσ1_pow]
      have hle1 : Real.exp (-((κ : ℝ) * (N : ℝ) ^ 2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      rw [abs_of_nonneg (by linarith)]
      linarith [Real.add_one_le_exp (-((κ : ℝ) * (N : ℝ) ^ 2 * t))]
    have htri := norm_add_le (B 1 - (1 - (σ1 : ℂ) ^ N)) (1 - (σ1 : ℂ) ^ N)
    rw [sub_add_cancel] at htri
    have hCNt : CN * t * σ1 ≤ CN * t := mul_le_of_le_one_right (by positivity) hσ1_le1
    simp only [K1]; linarith
  have hprod_le : ∀ s : Finset ℕ, ∏ m ∈ s, ‖B m‖ ≤ C' := by
    intro s
    let M : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range M := fun m hm ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    calc ∏ m ∈ s, ‖B m‖
        ≤ ∏ m ∈ s, Real.exp (CN * t * Real.exp (-(a * (m : ℝ) * t))) := by
          gcongr with m _
          exact (hB_le m).trans (by linarith [Real.add_one_le_exp (CN * t * Real.exp (-(a * (m : ℝ) * t)))])
      _ = Real.exp (∑ m ∈ s, CN * t * Real.exp (-(a * (m : ℝ) * t))) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (∑ m ∈ Finset.range M, CN * t * Real.exp (-(a * (m : ℝ) * t))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      _ = Real.exp (CN * ∑ m ∈ Finset.range M, t * Real.exp (-(a * (m : ℝ) * t))) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ Real.exp (CN * (2 / a)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_t_exp_le ha_pos ht hat M) hCN_pos.le)
      _ = C' := by simp only [C']; ring_nf
  have htail_le : ∀ n : ℕ,
      ‖∏ r ∈ Finset.Icc 1 (n % N),
        (1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))‖ ≤ (2 : ℝ) ^ N := by
    intro n
    rw [norm_prod]
    have hfac : ∀ r ∈ Finset.Icc 1 (n % N),
        ‖1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ ≤ 2 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrN : r ≤ N := le_of_lt ((Finset.mem_Icc.mp hr).2.trans_lt (Nat.mod_lt n (by omega)))
      have hy1 : ‖y r‖ = 1 :=
        norm_eq_one_of_pow_eq_neg_one_pow hN (hy_root r (Finset.mem_Icc.mpr ⟨hr1, hrN⟩))
      have he1 : ‖cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have : (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)).re = -(((κ * (n / N) * N : ℕ) : ℝ) * t) := by
          simp [Complex.mul_re]
        rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) (κ * (n / N) * N)]
      have hs_nn : (0 : ℝ) ≤ ((κ * r - κ' : ℤ) : ℝ) := by
        have : κ' ≤ κ * r := hκle.trans (Nat.le_mul_of_pos_right κ hr1)
        exact_mod_cast (by omega : (0 : ℤ) ≤ (κ * r : ℤ) - (κ' : ℤ))
      have he2 : ‖cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have : (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)).re = -(((κ * r - κ' : ℤ) : ℝ) * t) := by
          simp [Complex.mul_re]; ring
        rw [this]; nlinarith
      calc ‖1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
              cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
              cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ := norm_add_le _ _
        _ = 1 + ‖y r‖ * ‖cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ))‖ *
              ‖cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ := by rw [norm_one, norm_mul, norm_mul]
        _ ≤ 1 + 1 * 1 * 1 := by rw [hy1]; gcongr
        _ = 2 := by norm_num
    calc ∏ r ∈ Finset.Icc 1 (n % N), _
        ≤ ∏ _r ∈ Finset.Icc 1 (n % N), (2 : ℝ) := by
          gcongr with r hr; exact hfac r hr
      _ = (2 : ℝ) ^ (n % N) := by simp
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (le_of_lt (Nat.mod_lt n (by omega)))
  have h2C'_nn : 0 ≤ (2 : ℝ) ^ N * C' := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [blockProd_split hN y hy_per n t, norm_mul, norm_prod]
    calc (∏ m ∈ Finset.range (n / N), ‖B m‖) * _
        ≤ C' * (2 : ℝ) ^ N := mul_le_mul (hprod_le _) (htail_le n) (norm_nonneg _) hC'_pos.le
      _ ≤ C := by
          have h1 : (1 : ℝ) ≤ max 1 (max CN (CN * K1)) := le_max_left _ _
          simp only [C]; nlinarith
  · intro n hn
    have hM1 : 1 ≤ n / N := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    rw [blockProd_split hN y hy_per n t, norm_mul, norm_prod]
    have h0mem : 0 ∈ Finset.range (n / N) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range (n / N)) (fun m ↦ ‖B m‖) h0mem]
    calc ‖B 0‖ * (∏ m ∈ (Finset.range (n / N)).erase 0, ‖B m‖) * _
        ≤ (CN * t) * C' * (2 : ℝ) ^ N := by
          gcongr
          · exact hprod_le _
          · exact htail_le n
      _ = (2 : ℝ) ^ N * C' * CN * t := by ring
      _ ≤ C * t := by
          have h1 : CN ≤ max 1 (max CN (CN * K1)) := le_trans (le_max_left _ _) (le_max_right _ _)
          have h2 : (2 : ℝ) ^ N * C' * CN ≤ C := by simp only [C]; nlinarith
          exact mul_le_mul_of_nonneg_right h2 ht.le
  · intro n hn
    have hM2 : 2 ≤ n / N := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    rw [blockProd_split hN y hy_per n t, norm_mul, norm_prod]
    have h0mem : 0 ∈ Finset.range (n / N) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (n / N)).erase 0 :=
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.mul_prod_erase (Finset.range (n / N)) (fun m ↦ ‖B m‖) h0mem,
      ← Finset.mul_prod_erase ((Finset.range (n / N)).erase 0) (fun m ↦ ‖B m‖) h1mem]
    calc ‖B 0‖ * (‖B 1‖ * ∏ m ∈ ((Finset.range (n / N)).erase 0).erase 1, ‖B m‖) * _
        ≤ (CN * t) * ((K1 * t) * C') * (2 : ℝ) ^ N := by
          gcongr
          · exact hprod_le _
          · exact htail_le n
      _ = (2 : ℝ) ^ N * C' * (CN * K1) * t ^ 2 := by ring
      _ ≤ C * t ^ 2 := by
          have h1 : CN * K1 ≤ max 1 (max CN (CN * K1)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have h2 : (2 : ℝ) ^ N * C' * (CN * K1) ≤ C := by simp only [C]; nlinarith
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg t)

/-- **Lemma 7.9.24** (`p6:lem:Rbound`). For `v ∈ ℝ` and `τ ∈ ℍ` with `y = Im τ`,
`|R(v; τ)| ≤ 2 + y^{-1/2}`. -/
theorem correctionR_real_bound (v : ℝ) (τ : ℍ) :
    ‖correctionR (v : ℂ) (τ : ℂ)‖ ≤ 2 + ((τ : ℂ).im) ^ (-(1 / 2 : ℝ)) := by
  set y : ℝ := (τ : ℂ).im
  have hy : 0 < y := τ.im_pos
  have h2y : 0 < 2 * y := by linarith
  have hsq2y : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr h2y
  have hterm_le : ∀ n : ℤ,
      ‖MockTheta.LerchSums.correctionRTerm n (v : ℂ) (τ : ℂ)‖ ≤
        Real.exp (-π * y * ((n : ℝ) + 1 / 2) ^ 2) := by
    intro n
    unfold MockTheta.LerchSums.correctionRTerm MockTheta.LerchSums.coordA
    simp only [Complex.ofReal_im, zero_div, add_zero]
    set ν : ℝ := (n : ℝ) + 1 / 2
    have hsgn : Real.sign (ν * Real.sqrt (2 * y)) = Real.sign ν := by
      rcases lt_trichotomy ν 0 with h | h | h
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h hsq2y), Real.sign_of_neg h]
      · simp [h]
      · rw [Real.sign_of_pos (mul_pos h hsq2y), Real.sign_of_pos h]
    rw [MockTheta.LerchSums.errE_eq_sgn_beta (ν * Real.sqrt (2 * y)), hsgn]
    have hsq : (ν * Real.sqrt (2 * y)) ^ 2 = 2 * y * ν ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2y.le]; ring
    rw [hsq]
    have hdiff : ((Real.sign ν : ℝ) : ℂ) -
        ((Real.sign ν * (1 - MockTheta.LerchSums.betaFn (2 * y * ν ^ 2)) : ℝ) : ℂ) =
        ((Real.sign ν * MockTheta.LerchSums.betaFn (2 * y * ν ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
    have hsgn_le : |Real.sign ν| ≤ 1 := by
      rcases lt_trichotomy ν 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    have hbeta_nn : 0 ≤ MockTheta.LerchSums.betaFn (2 * y * ν ^ 2) :=
      MockTheta.LerchSums.betaFn_nonneg (by positivity)
    have hbeta_le : MockTheta.LerchSums.betaFn (2 * y * ν ^ 2) ≤
        Real.exp (-π * (2 * y * ν ^ 2)) :=
      MockTheta.LerchSums.betaFn_le_exp (by positivity)
    have hre : (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) -
        2 * π * I * ((n : ℂ) + 1 / 2) * (v : ℂ)).re = π * y * ν ^ 2 := by
      have hνc : ((n : ℂ) + 1 / 2) = (ν : ℂ) := by simp [ν]
      rw [hνc]
      simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, sq, y]; ring
    rw [hre, abs_of_nonneg hbeta_nn]
    calc |Real.sign ν| * MockTheta.LerchSums.betaFn (2 * y * ν ^ 2) * Real.exp (π * y * ν ^ 2)
        ≤ 1 * Real.exp (-π * (2 * y * ν ^ 2)) * Real.exp (π * y * ν ^ 2) := by
          gcongr
      _ = Real.exp (-π * y * ν ^ 2) := by
          rw [one_mul, ← Real.exp_add]; congr 1; ring
  -- Bound the Gaussian sum via integral comparison
  set g : ℝ → ℝ := fun x ↦ Real.exp (-π * y * x ^ 2)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [g, Real.exp_le_exp]
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have hmul : π * y * a ^ 2 ≤ π * y * b ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    have h := integrable_exp_neg_mul_sq (by positivity : 0 < π * y)
    have heq : g = fun x ↦ Real.exp (-(π * y) * x ^ 2) := by funext x; simp [g]
    rw [heq]
    exact h.integrableOn
  have hg_nat_le : ∀ m : ℕ, g ((m : ℝ) + 1 + 1 / 2) ≤ ∫ x in (m : ℝ)..((m : ℝ) + 1), g x := by
    intro m
    have hcont : ContinuousOn g (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) :=
      (Continuous.continuousOn (by fun_prop))
    have hle : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), g ((m : ℝ) + 1 + 1 / 2) ≤ g x := fun x hx ↦
      hg_anti (Set.mem_Ici.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]))
        (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by linarith [hx.2])
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := (m : ℝ)) (b := (m : ℝ) + 1) (by linarith)
      intervalIntegrable_const (hcont.intervalIntegrable) hle
    simpa [intervalIntegral.integral_const] using h1
  have hsum_nat_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1), g ((k : ℝ) + 1 / 2) ≤
        1 + ∫ x in Set.Ioi (0 : ℝ), g x := by
    intro N
    rw [Finset.sum_range_succ']
    have h0 : g ((0 : ℕ) + 1 / 2) ≤ 1 := by
      simp only [g, Nat.cast_zero, zero_add, Real.exp_le_one_iff]
      have : 0 ≤ π * y * ((1 / 2 : ℝ) ^ 2) := by positivity
      linarith
    have htail : ∑ m ∈ Finset.range N, g (((m + 1 : ℕ) : ℝ) + 1 / 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), g x := by
      calc ∑ m ∈ Finset.range N, g (((m + 1 : ℕ) : ℝ) + 1 / 2)
          ≤ ∑ m ∈ Finset.range N, ∫ x in (m : ℝ)..((m : ℝ) + 1), g x := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            push_cast; exact hg_nat_le m
        _ = ∫ x in (0 : ℝ)..(N : ℝ), g x := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, Nat.cast_succ]
              exact intervalIntegral.integral_add_adjacent_intervals
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _)
        _ = ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), g x :=
            intervalIntegral.integral_of_le (Nat.cast_nonneg N)
        _ ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
            MeasureTheory.setIntegral_mono_set hg_int
              (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
              (Filter.Eventually.of_forall fun x hx ↦ hx.1)
    linarith
  have hsum_nat : Summable (fun k : ℕ ↦ g ((k : ℝ) + 1 / 2)) :=
    summable_of_sum_range_le (c := 1 + ∫ x in Set.Ioi (0 : ℝ), g x)
      (fun _ ↦ (Real.exp_pos _).le) fun N ↦ by
        rcases N with _ | N
        · have hI : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
            MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
          simp; linarith
        · exact hsum_nat_le N
  have hsum_nat_bound : ∑' k : ℕ, g ((k : ℝ) + 1 / 2) ≤ 1 + ∫ x in Set.Ioi (0 : ℝ), g x :=
    hsum_nat.tsum_le_of_sum_range_le fun N ↦ by
      rcases N with _ | N
      · have hI : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
          MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
        simp; linarith
      · exact hsum_nat_le N
  have hgauss : ∫ x in Set.Ioi (0 : ℝ), g x = (1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ)) := by
    have heq : g = fun x ↦ Real.exp (-(π * y) * x ^ 2) := by funext x; simp [g]
    rw [heq, integral_gaussian_Ioi (π * y)]
    rw [div_eq_mul_inv, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
      div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', one_div,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]
    ring
  have hsym_sum : ∀ M : ℕ,
      ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g ((n : ℝ) + 1 / 2) =
        2 * ∑ k ∈ Finset.range M, g ((k : ℝ) + 1 / 2) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsub : Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ)) (insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ))) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot1 : (M : ℤ) ∉ Finset.Ico (-(M : ℤ)) (M : ℤ) := by simp
      have hnot2 : (-((M + 1 : ℕ) : ℤ)) ∉ insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsub, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih, Finset.sum_range_succ]
      have hge : g (((-((M + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 / 2) = g ((M : ℝ) + 1 / 2) := by
        simp only [g]; congr 1; push_cast; ring
      rw [hge, Int.cast_natCast]; ring
  have hfin_bound : ∀ s : Finset ℤ,
      ∑ n ∈ s, g ((n : ℝ) + 1 / 2) ≤ 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), g x) := by
    intro s
    let M : ℕ := s.sup Int.natAbs + 1
    have hsub : s ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
      intro n hn
      have hle : n.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn
      simp only [Finset.mem_Ico, M]
      omega
    have hle1 : ∑ n ∈ s, g ((n : ℝ) + 1 / 2) ≤
        ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g ((n : ℝ) + 1 / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
    rw [hsym_sum M] at hle1
    have hle2 : ∑ k ∈ Finset.range M, g ((k : ℝ) + 1 / 2) ≤ 1 + ∫ x in Set.Ioi (0 : ℝ), g x := by
      rcases M with _ | M'
      · have hI : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
          MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
        simp; linarith
      · exact hsum_nat_le M'
    linarith
  have hsum_int : Summable (fun n : ℤ ↦ g ((n : ℝ) + 1 / 2)) :=
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin_bound
  have hsum_int_bound : ∑' n : ℤ, g ((n : ℝ) + 1 / 2) ≤ 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), g x) :=
    hsum_int.tsum_le_of_sum_le hfin_bound
  have hsumm_R : Summable (fun n : ℤ ↦ ‖MockTheta.LerchSums.correctionRTerm n (v : ℂ) (τ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_int
  calc ‖correctionR (v : ℂ) (τ : ℂ)‖
      ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.correctionRTerm n (v : ℂ) (τ : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumm_R
    _ ≤ ∑' n : ℤ, g ((n : ℝ) + 1 / 2) := hsumm_R.tsum_le_tsum hterm_le hsum_int
    _ ≤ 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), g x) := hsum_int_bound
    _ = 2 + y ^ (-(1 / 2 : ℝ)) := by rw [hgauss]; ring

/-- Helper for `7.9.25`: `‖(w q; q)_∞ - 1‖ ≤ 4 ‖q‖` when `‖w‖ = 1` and `‖q‖ ≤ 1/4`. -/
private lemma norm_qPochhammerInf_mul_sub_one_le {w q : ℂ} (hw : ‖w‖ = 1) (hq : ‖q‖ ≤ 1 / 4) :
    ‖qPochhammerInf (w * q) q - 1‖ ≤ 4 * ‖q‖ := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hm : Multipliable (fun n : ℕ ↦ 1 - w * q * q ^ n) :=
    MockTheta.BaileyChain.multipliable_qPochhammerInf (w * q) hq1
  have hlimN : Tendsto (fun N : ℕ ↦ ‖(∏ n ∈ Finset.range N, (1 - w * q * q ^ n)) - 1‖)
      atTop (𝓝 ‖qPochhammerInf (w * q) q - 1‖) :=
    (hm.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm
  refine le_of_tendsto' hlimN fun N ↦ ?_
  have hind : ∀ N : ℕ,
      ‖(∏ n ∈ Finset.range N, (1 - w * q * q ^ n)) - 1‖ ≤
        (∏ n ∈ Finset.range N, (1 + ‖q‖ ^ (n + 1))) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set P := ∏ n ∈ Finset.range N, (1 - w * q * q ^ n)
      set Q := ∏ n ∈ Finset.range N, (1 + ‖q‖ ^ (n + 1))
      have hP_le : ‖P‖ ≤ Q := by
        rw [norm_prod]; simp only [Q]; gcongr with n _
        calc ‖1 - w * q * q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖w * q * q ^ n‖ := norm_sub_le _ _
          _ = 1 + ‖q‖ ^ (n + 1) := by
              rw [norm_one, norm_mul, norm_mul, hw, one_mul, norm_pow, pow_succ']
      have hsplit : P * (1 - w * q * q ^ N) - 1 = (P - 1) - P * (w * q * q ^ N) := by ring
      rw [hsplit]
      calc ‖(P - 1) - P * (w * q * q ^ N)‖
          ≤ ‖P - 1‖ + ‖P * (w * q * q ^ N)‖ := norm_sub_le _ _
        _ = ‖P - 1‖ + ‖P‖ * ‖q‖ ^ (N + 1) := by
            rw [norm_mul, norm_mul, norm_mul, hw, one_mul, norm_pow, pow_succ']
        _ ≤ (Q - 1) + Q * ‖q‖ ^ (N + 1) := by gcongr
        _ = Q * (1 + ‖q‖ ^ (N + 1)) - 1 := by ring
  have hQ_le : (∏ n ∈ Finset.range N, (1 + ‖q‖ ^ (n + 1))) ≤ Real.exp (2 * ‖q‖) := by
    calc ∏ n ∈ Finset.range N, (1 + ‖q‖ ^ (n + 1))
        ≤ ∏ n ∈ Finset.range N, Real.exp (‖q‖ ^ (n + 1)) := by
          gcongr with n _
          linarith [Real.add_one_le_exp (‖q‖ ^ (n + 1))]
      _ = Real.exp (∑ n ∈ Finset.range N, ‖q‖ ^ (n + 1)) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (2 * ‖q‖) := by
          apply Real.exp_le_exp.mpr
          have hgeom : ∑ n ∈ Finset.range N, ‖q‖ ^ (n + 1) = ‖q‖ * ∑ n ∈ Finset.range N, ‖q‖ ^ n := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']
          rw [hgeom, geom_sum_eq hq1.ne]
          have hdiv : (‖q‖ ^ N - 1) / (‖q‖ - 1) ≤ 2 := by
            rw [show (‖q‖ ^ N - 1) / (‖q‖ - 1) = (1 - ‖q‖ ^ N) / (1 - ‖q‖) by
              rw [← neg_sub (1 : ℝ) (‖q‖ ^ N), ← neg_sub (1 : ℝ) ‖q‖, neg_div_neg_eq]]
            rw [div_le_iff₀ (by linarith)]
            have : 0 ≤ ‖q‖ ^ N := pow_nonneg (norm_nonneg q) N
            linarith
          nlinarith [norm_nonneg q]
  have hexp_le : Real.exp (2 * ‖q‖) - 1 ≤ 4 * ‖q‖ := by
    have h1 : 1 - 2 * ‖q‖ ≤ Real.exp (-(2 * ‖q‖)) := by linarith [Real.add_one_le_exp (-(2 * ‖q‖))]
    have h2 : Real.exp (2 * ‖q‖) ≤ (1 - 2 * ‖q‖)⁻¹ := by
      rw [← inv_inv (Real.exp (2 * ‖q‖)), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (1 - 2 * ‖q‖)⁻¹ ≤ 1 + 4 * ‖q‖ := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      have h4 : (1 - 2 * ‖q‖) * (1 + 4 * ‖q‖) = 1 + 2 * ‖q‖ * (1 - 4 * ‖q‖) := by ring
      have h5 : 0 ≤ 2 * ‖q‖ * (1 - 4 * ‖q‖) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  linarith [hind N, hQ_le, hexp_le]

/-- **Lemma 7.9.25** (`p6:lem:cuspsize`). Bounds on `ϑ(x; τ)` and `η(τ)` for `Im τ ≥ 1` and
`x ∈ ℝ`. -/
theorem theta_eta_cusp_bounds {τ : ℍ} (hY : 1 ≤ (τ : ℂ).im) (x : ℝ) :
    let Y : ℝ := (τ : ℂ).im
    let q1 : ℂ := ee (τ : ℂ)
    ‖jacobiTheta (x : ℂ) (τ : ℂ)‖ ≤ 4 * Real.exp (-π * Y / 4) ∧
    ((1 / 2 : ℝ) * Real.exp (-π * Y / 12) ≤ ‖LerchSums.eta (τ : ℂ)‖ ∧
      ‖LerchSums.eta (τ : ℂ)‖ ≤ 2 * Real.exp (-π * Y / 12)) ∧
    ((∀ m : ℤ, x ≠ (m : ℝ)) →
      ∃ δ : ℂ,
        ‖δ‖ ≤ 20 * ‖q1‖ ∧
        jacobiTheta (x : ℂ) (τ : ℂ) / LerchSums.eta (τ : ℂ) ^ 3 =
          -I * cexp (-π * I * (x : ℂ)) * (1 - ee (x : ℂ)) * (1 + δ) ∧
        (1 / 8 : ℝ) * ‖1 - ee (x : ℂ)‖ * Real.exp (-π * Y / 4) ≤
          ‖jacobiTheta (x : ℂ) (τ : ℂ)‖) := by
  intro Y q1
  have hY_pos : 0 < Y := lt_of_lt_of_le one_pos hY
  have hq1_norm : ‖q1‖ = Real.exp (-2 * π * Y) := by
    simp only [q1, ee, Complex.norm_exp]
    congr 1; simp [Y, Complex.mul_re, Complex.mul_im]
  have hexp6 : (100 : ℝ) ≤ Real.exp 6 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hq1_small : ‖q1‖ ≤ 1 / 100 := by
    rw [hq1_norm]
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hle1 : Real.exp (-2 * π * Y) ≤ Real.exp (-6) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle2 : Real.exp (-6 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
      linarith
    exact hle1.trans hle2
  have hq1_lt1 : ‖q1‖ < 1 := by linarith
  have hP0_sub : ‖qPochhammerInf q1 q1 - 1‖ ≤ 4 * ‖q1‖ := by
    have h := norm_qPochhammerInf_mul_sub_one_le (w := 1) (q := q1) norm_one (by linarith)
    simpa only [one_mul] using h
  -- Part (i): `‖ϑ(x; τ)‖ ≤ 4 exp(-π Y / 4)`
  have hpart1 : ‖jacobiTheta (x : ℂ) (τ : ℂ)‖ ≤ 4 * Real.exp (-π * Y / 4) := by
    let g : ℤ → ℝ := fun n ↦ Real.exp (-π * Y * ((n : ℝ) + 1 / 2) ^ 2)
    have hterm_eq : ∀ n : ℤ, ‖MockTheta.LerchSums.jacobiThetaTerm n (x : ℂ) (τ : ℂ)‖ = g n := by
      intro n
      unfold MockTheta.LerchSums.jacobiThetaTerm
      rw [Complex.norm_exp]
      simp only [g]; congr 1
      simp [Y, sq]; ring
    have hsym : ∀ M : ℕ, ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g n =
        2 * ∑ k ∈ Finset.range M, Real.exp (-π * Y * ((k : ℝ) + 1 / 2) ^ 2) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hsub : Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ)) (insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ))) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : (M : ℤ) ∉ Finset.Ico (-(M : ℤ)) (M : ℤ) := by simp
        have hnot2 : (-((M + 1 : ℕ) : ℤ)) ∉ insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsub, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih, Finset.sum_range_succ]
        have hge : g (-((M + 1 : ℕ) : ℤ)) = g (M : ℤ) := by
          simp only [g]; congr 1; push_cast; ring
        rw [hge]; simp only [g, Int.cast_natCast]; ring
    have hfin : ∀ s : Finset ℤ, ∑ n ∈ s, g n ≤ 4 * Real.exp (-π * Y / 4) := by
      intro s
      let M : ℕ := s.sup Int.natAbs + 1
      have hsub : s ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
        intro n hn
        have hle := Finset.le_sup (f := Int.natAbs) hn
        simp only [Finset.mem_Ico, M]; omega
      have h1 : ∑ n ∈ s, g n ≤ ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      rw [hsym M] at h1
      have h2 : ∑ k ∈ Finset.range M, Real.exp (-π * Y * ((k : ℝ) + 1 / 2) ^ 2) ≤
          Real.exp (-π * Y / 4) * ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hfac : Real.exp (-π * Y * ((k : ℝ) + 1 / 2) ^ 2) =
            Real.exp (-π * Y / 4) * Real.exp (-π * Y * ((k : ℝ) ^ 2 + (k : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rcases k with _ | k'
        · simp
        · have hk2 : (2 : ℝ) * ((k' + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) ^ 2 + ((k' + 1 : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
            nlinarith
          have hq_half : Real.exp (-2 * π * Y) ≤ 1 / 2 := by rw [← hq1_norm]; linarith
          have hpiY : 0 ≤ π * Y := by positivity
          calc Real.exp (-π * Y * (((k' + 1 : ℕ) : ℝ) ^ 2 + ((k' + 1 : ℕ) : ℝ)))
              ≤ Real.exp (-π * Y * (2 * ((k' + 1 : ℕ) : ℝ))) :=
                Real.exp_le_exp.mpr (by nlinarith)
            _ = (Real.exp (-2 * π * Y)) ^ (k' + 1) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 2 : ℝ) ^ (k' + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hq_half _
      have hgeom : ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        rw [show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) by ring]
        have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
        linarith
      have h3 : Real.exp (-π * Y / 4) * ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ k) ≤
          2 * Real.exp (-π * Y / 4) := by
        nlinarith [Real.exp_pos (-π * Y / 4)]
      linarith
    have hg_sum : Summable g := summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin
    have hth_sum : Summable (fun n : ℤ ↦ ‖MockTheta.LerchSums.jacobiThetaTerm n (x : ℂ) (τ : ℂ)‖) := by
      simpa only [hterm_eq] using hg_sum
    calc ‖jacobiTheta (x : ℂ) (τ : ℂ)‖
        ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.jacobiThetaTerm n (x : ℂ) (τ : ℂ)‖ :=
          norm_tsum_le_tsum_norm hth_sum
      _ = ∑' n : ℤ, g n := by simp only [hterm_eq]
      _ ≤ 4 * Real.exp (-π * Y / 4) := hg_sum.tsum_le_of_sum_le hfin
  -- Part (ii): `1/2 exp(-π Y / 12) ≤ ‖η(τ)‖ ≤ 2 exp(-π Y / 12)`
  have heta_eq : LerchSums.eta (τ : ℂ) = cexp (2 * π * I * (τ : ℂ) / 24) * qPochhammerInf q1 q1 := by
    unfold LerchSums.eta qPochhammerInf
    congr 1; refine tprod_congr fun n ↦ ?_; simp only [q1, ee]; rw [pow_succ']
  have hnorm_eta : ‖LerchSums.eta (τ : ℂ)‖ = Real.exp (-π * Y / 12) * ‖qPochhammerInf q1 q1‖ := by
    rw [heta_eq, norm_mul, Complex.norm_exp]
    congr 2; simp [Y, Complex.mul_re, Complex.mul_im]; ring
  have hP0_lo : (24 / 25 : ℝ) ≤ ‖qPochhammerInf q1 q1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (qPochhammerInf q1 q1)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hP0_hi : ‖qPochhammerInf q1 q1‖ ≤ 26 / 25 := by
    have htri := norm_sub_norm_le (qPochhammerInf q1 q1) (1 : ℂ)
    rw [norm_one] at htri
    linarith
  have hpart2 : (1 / 2 : ℝ) * Real.exp (-π * Y / 12) ≤ ‖LerchSums.eta (τ : ℂ)‖ ∧
      ‖LerchSums.eta (τ : ℂ)‖ ≤ 2 * Real.exp (-π * Y / 12) := by
    rw [hnorm_eta]
    constructor <;> nlinarith [Real.exp_pos (-π * Y / 12)]
  -- Part (iii): ratio `ϑ(x; τ) / η(τ)^3` and lower bound on `‖ϑ(x; τ)‖`
  have hpart3 : (∀ m : ℤ, x ≠ (m : ℝ)) →
      ∃ δ : ℂ,
        ‖δ‖ ≤ 20 * ‖q1‖ ∧
        jacobiTheta (x : ℂ) (τ : ℂ) / LerchSums.eta (τ : ℂ) ^ 3 =
          -I * cexp (-π * I * (x : ℂ)) * (1 - ee (x : ℂ)) * (1 + δ) ∧
        (1 / 8 : ℝ) * ‖1 - ee (x : ℂ)‖ * Real.exp (-π * Y / 4) ≤
          ‖jacobiTheta (x : ℂ) (τ : ℂ)‖ := by
    intro _hx
    set wx : ℂ := ee (x : ℂ)
    have hwx_norm : ‖wx‖ = 1 := by
      simp only [wx, ee, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; simp
    have hwxinv_norm : ‖wx⁻¹‖ = 1 := by rw [norm_inv, hwx_norm, inv_one]
    have hth_jtp := MockTheta.LerchSums.jacobiTheta_triple_product (x : ℂ) (τ : ℂ) τ.im_pos
    have hm1 : Multipliable (fun n : ℕ ↦ 1 - q1 ^ (n + 1)) :=
      (MockTheta.BaileyChain.multipliable_qPochhammerInf q1 hq1_lt1).congr fun n ↦ by rw [pow_succ']
    have hm2 : Multipliable (fun n : ℕ ↦ 1 - wx * q1 ^ n) :=
      MockTheta.BaileyChain.multipliable_qPochhammerInf wx hq1_lt1
    have hm3 : Multipliable (fun n : ℕ ↦ 1 - wx⁻¹ * q1 ^ (n + 1)) :=
      (MockTheta.BaileyChain.multipliable_qPochhammerInf (wx⁻¹ * q1) hq1_lt1).congr fun n ↦ by
        rw [mul_assoc, ← pow_succ']
    have hprod_split : (∏' n : ℕ, ((1 - q1 ^ (n + 1)) * (1 - wx * q1 ^ n) *
          (1 - wx⁻¹ * q1 ^ (n + 1)))) =
        qPochhammerInf q1 q1 * ((1 - wx) * qPochhammerInf (wx * q1) q1) *
          qPochhammerInf (wx⁻¹ * q1) q1 := by
      rw [(hm1.mul hm2).tprod_mul hm3, hm1.tprod_mul hm2]
      have h1 : (∏' n : ℕ, (1 - q1 ^ (n + 1))) = qPochhammerInf q1 q1 := by
        unfold qPochhammerInf; refine tprod_congr fun n ↦ ?_; rw [pow_succ']
      have h2 : (∏' n : ℕ, (1 - wx * q1 ^ n)) = (1 - wx) * qPochhammerInf (wx * q1) q1 :=
        MockTheta.BaileyChain.qPochhammerInf_shift wx hq1_lt1
      have h3 : (∏' n : ℕ, (1 - wx⁻¹ * q1 ^ (n + 1))) = qPochhammerInf (wx⁻¹ * q1) q1 := by
        unfold qPochhammerInf; refine tprod_congr fun n ↦ ?_; rw [mul_assoc, ← pow_succ']
      rw [h1, h2, h3]
    set P0 := qPochhammerInf q1 q1
    set P1 := qPochhammerInf (wx * q1) q1
    set P2 := qPochhammerInf (wx⁻¹ * q1) q1
    have hth_eq : jacobiTheta (x : ℂ) (τ : ℂ) =
        -I * cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * (x : ℂ)) *
          (1 - wx) * P0 * P1 * P2 := by
      have hwx_def : cexp (2 * π * I * (x : ℂ)) = wx := rfl
      have hq1_def : cexp (2 * π * I * (τ : ℂ)) = q1 := rfl
      rw [hth_jtp, hwx_def, hq1_def, hprod_split]
      ring
    have heta3_eq : LerchSums.eta (τ : ℂ) ^ 3 = cexp (π * I * (τ : ℂ) / 4) * P0 ^ 3 := by
      rw [heta_eq, mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have hP0_ne : P0 ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1_lt1
    have hP1_sub : ‖P1 - 1‖ ≤ 4 * ‖q1‖ := norm_qPochhammerInf_mul_sub_one_le hwx_norm (by linarith)
    have hP2_sub : ‖P2 - 1‖ ≤ 4 * ‖q1‖ := norm_qPochhammerInf_mul_sub_one_le hwxinv_norm (by linarith)
    have hP1_lo : (1 / 2 : ℝ) ≤ ‖P1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) P1; rw [norm_one, norm_sub_rev] at htri; linarith
    have hP2_lo : (1 / 2 : ℝ) ≤ ‖P2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) P2; rw [norm_one, norm_sub_rev] at htri; linarith
    have hP2_hi : ‖P2‖ ≤ 26 / 25 := by
      have htri := norm_sub_norm_le P2 (1 : ℂ); rw [norm_one] at htri; linarith
    refine ⟨P1 * P2 / P0 ^ 2 - 1, ?_, ?_, ?_⟩
    · -- `‖P1 * P2 / P0^2 - 1‖ ≤ 20 * ‖q1‖`
      have hdiff_eq : P1 * P2 / P0 ^ 2 - 1 = (P1 * P2 - P0 ^ 2) / P0 ^ 2 := by
        field_simp [hP0_ne]
      rw [hdiff_eq, norm_div, norm_pow]
      have hnum1 : ‖P1 * P2 - 1‖ ≤ (204 / 25 : ℝ) * ‖q1‖ := by
        have hs : P1 * P2 - 1 = (P1 - 1) * P2 + (P2 - 1) := by ring
        rw [hs]
        calc ‖(P1 - 1) * P2 + (P2 - 1)‖
            ≤ ‖(P1 - 1) * P2‖ + ‖P2 - 1‖ := norm_add_le _ _
          _ = ‖P1 - 1‖ * ‖P2‖ + ‖P2 - 1‖ := by rw [norm_mul]
          _ ≤ (4 * ‖q1‖) * (26 / 25) + 4 * ‖q1‖ := by gcongr
          _ = (204 / 25 : ℝ) * ‖q1‖ := by ring
      have hnum2 : ‖P0 ^ 2 - 1‖ ≤ (204 / 25 : ℝ) * ‖q1‖ := by
        have hs : P0 ^ 2 - 1 = (P0 - 1) * (P0 + 1) := by ring
        rw [hs, norm_mul]
        have hp1 : ‖P0 + 1‖ ≤ 51 / 25 := by
          calc ‖P0 + 1‖ ≤ ‖P0‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ 26 / 25 + 1 := by rw [norm_one]; linarith
            _ = 51 / 25 := by norm_num
        calc ‖P0 - 1‖ * ‖P0 + 1‖ ≤ (4 * ‖q1‖) * (51 / 25) := by gcongr
          _ = (204 / 25 : ℝ) * ‖q1‖ := by ring
      have hnum : ‖P1 * P2 - P0 ^ 2‖ ≤ (408 / 25 : ℝ) * ‖q1‖ := by
        have hs : P1 * P2 - P0 ^ 2 = (P1 * P2 - 1) - (P0 ^ 2 - 1) := by ring
        rw [hs]
        calc ‖(P1 * P2 - 1) - (P0 ^ 2 - 1)‖
            ≤ ‖P1 * P2 - 1‖ + ‖P0 ^ 2 - 1‖ := norm_sub_le _ _
          _ ≤ (204 / 25 : ℝ) * ‖q1‖ + (204 / 25 : ℝ) * ‖q1‖ := add_le_add hnum1 hnum2
          _ = (408 / 25 : ℝ) * ‖q1‖ := by ring
      have hden : (576 / 625 : ℝ) ≤ ‖P0‖ ^ 2 := by nlinarith
      calc ‖P1 * P2 - P0 ^ 2‖ / ‖P0‖ ^ 2
          ≤ ((408 / 25 : ℝ) * ‖q1‖) / (576 / 625 : ℝ) := by gcongr
        _ = (425 / 24 : ℝ) * ‖q1‖ := by ring
        _ ≤ 20 * ‖q1‖ := by nlinarith [norm_nonneg q1]
    · -- Algebraic identity
      rw [hth_eq, heta3_eq, add_sub_cancel]
      have hexp_ne : cexp (π * I * (τ : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp_ne, hP0_ne]
    · -- Lower bound `‖ϑ(x; τ)‖ ≥ (1/8) ‖1 - e(x)‖ exp(-π Y / 4)`
      rw [hth_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (π * I * (τ : ℂ) / 4).re = -π * Y / 4 := by
        simp [Y, Complex.mul_re, Complex.mul_im]
      have hre2 : (-π * I * (x : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hprod_lo : (1 / 8 : ℝ) ≤ ‖P0‖ * ‖P1‖ * ‖P2‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖P0‖ := by linarith
        calc (1 / 8 : ℝ) = (1 / 2) * (1 / 2) * (1 / 2) := by norm_num
          _ ≤ ‖P0‖ * ‖P1‖ * ‖P2‖ := by gcongr
      calc (1 / 8 : ℝ) * ‖1 - wx‖ * Real.exp (-π * Y / 4)
          = Real.exp (-π * Y / 4) * ‖1 - wx‖ * (1 / 8 : ℝ) := by ring
        _ ≤ Real.exp (-π * Y / 4) * ‖1 - wx‖ * (‖P0‖ * ‖P1‖ * ‖P2‖) := by gcongr
        _ = Real.exp (-π * Y / 4) * ‖1 - wx‖ * ‖P0‖ * ‖P1‖ * ‖P2‖ := by ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Lemma 7.9.26** (`p6:lem:thetalawgamma`). The `SL(2, ℤ)` transformation law of `ϑ` with
`v(γ)³`, and the `m`-fold `τ`-shift `ϑ(z + m τ; τ) = (-1)^m e^{-πi m² τ - 2πi m z} ϑ(z; τ)`. -/
theorem theta_gamma_law (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    let s : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    jacobiTheta (z / s) ((γ • τ : ℍ) : ℂ) =
      etaMultiplier γ (τ : ℂ) ^ 3 * sqrtBranch s *
        cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) * jacobiTheta z (τ : ℂ) ∧
    ∀ m : ℤ,
      jacobiTheta (z + (m : ℂ) * (τ : ℂ)) (τ : ℂ) =
        (-1 : ℂ) ^ m * cexp (-π * I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (m : ℂ) * z) *
          jacobiTheta z (τ : ℂ) := by
  constructor
  · obtain ⟨χ, hL, _, hχ⟩ := MockTheta.LerchSums.jacobiTheta_modular_multiplier γ
    have hsm : ((γ • τ : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    rw [hsm, ← hχ (τ : ℂ) τ.im_pos]
    exact hL z (τ : ℂ) τ.im_pos
  · intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : z + (((k : ℤ) + 1 : ℤ) : ℂ) * (τ : ℂ) =
          (z + ((k : ℤ) : ℂ) * (τ : ℂ)) + (τ : ℂ) := by push_cast; ring
      rw [h1, MockTheta.LerchSums.jacobiTheta_add_tau _ _ τ.im_pos, ih]
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have hexp : cexp (-π * I * (τ : ℂ) - 2 * π * I * (z + ((k : ℤ) : ℂ) * (τ : ℂ))) *
          cexp (-π * I * ((k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * ((k : ℤ) : ℂ) * z) =
          cexp (-π * I * (((k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * I * (((k : ℤ) + 1 : ℤ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc -cexp (-π * I * (τ : ℂ) - 2 * π * I * (z + ((k : ℤ) : ℂ) * (τ : ℂ))) *
            ((-1 : ℂ) ^ (k : ℤ) *
              cexp (-π * I * ((k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * ((k : ℤ) : ℂ) * z) *
              jacobiTheta z (τ : ℂ))
          = ((-1 : ℂ) ^ (k : ℤ) * (-1 : ℂ)) *
              (cexp (-π * I * (τ : ℂ) - 2 * π * I * (z + ((k : ℤ) : ℂ) * (τ : ℂ))) *
                cexp (-π * I * ((k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * ((k : ℤ) : ℂ) * z)) *
              jacobiTheta z (τ : ℂ) := by ring
        _ = (-1 : ℂ) ^ (k : ℤ) * (-1 : ℂ) *
              cexp (-π * I * (((k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
                2 * π * I * (((k : ℤ) + 1 : ℤ) : ℂ) * z) * jacobiTheta z (τ : ℂ) := by rw [hexp]
    | pred k ih =>
      have hstep := MockTheta.LerchSums.jacobiTheta_add_tau
        (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ)) (τ : ℂ) τ.im_pos
      have hadd : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ) + (τ : ℂ) =
          z + ((-(k : ℤ) : ℤ) : ℂ) * (τ : ℂ) := by push_cast; ring
      rw [hadd, ih] at hstep
      have hne : -cexp (-π * I * (τ : ℂ) -
          2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) ≠ 0 :=
        neg_ne_zero.mpr (Complex.exp_ne_zero _)
      have hmul : -cexp (-π * I * (τ : ℂ) -
            2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) *
          ((-1 : ℂ) ^ (-(k : ℤ) - 1) *
            cexp (-π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
              2 * π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) * z) * jacobiTheta z (τ : ℂ)) =
          (-1 : ℂ) ^ (-(k : ℤ)) *
            cexp (-π * I * (-(k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (-(k : ℤ) : ℂ) * z) *
            jacobiTheta z (τ : ℂ) := by
        have hsign : -((-1 : ℂ) ^ (-(k : ℤ) - 1)) = (-1 : ℂ) ^ (-(k : ℤ)) := by
          have : -(k : ℤ) = (-(k : ℤ) - 1) + 1 := by ring
          conv_rhs => rw [this, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          ring
        have hexp : cexp (-π * I * (τ : ℂ) -
              2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) *
            cexp (-π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
              2 * π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) * z) =
            cexp (-π * I * (-(k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (-(k : ℤ) : ℂ) * z) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc -cexp (-π * I * (τ : ℂ) -
                2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) *
              ((-1 : ℂ) ^ (-(k : ℤ) - 1) *
                cexp (-π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
                  2 * π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) * z) * jacobiTheta z (τ : ℂ))
            = (-((-1 : ℂ) ^ (-(k : ℤ) - 1))) *
                (cexp (-π * I * (τ : ℂ) -
                    2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ))) *
                  cexp (-π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
                    2 * π * I * ((-(k : ℤ) - 1 : ℤ) : ℂ) * z)) * jacobiTheta z (τ : ℂ) := by ring
          _ = (-1 : ℂ) ^ (-(k : ℤ)) *
                cexp (-π * I * (-(k : ℤ) : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (-(k : ℤ) : ℂ) * z) *
                jacobiTheta z (τ : ℂ) := by rw [hsign, hexp]
      exact mul_left_cancel₀ hne (hstep.symm.trans hmul.symm)

/-! ### Rows 7.9.27–7.9.29: Folsom–Ono–Rhoades transformation and Theorems 1.2 & 1.1 -/

namespace FOR

/-- Parameters `(k, h, h', b, a)` for the Folsom–Ono–Rhoades transformation (§7.9). -/
structure FORParams where
  k : ℕ
  hk : 2 ≤ k
  h : ℤ
  h' : ℤ
  hhk : Int.gcd h k = 1
  hhh' : (k : ℤ) ∣ (h * h' + 1)
  b : ℕ
  hb : 2 ≤ b
  hbk : b ∣ k
  a : ℤ
  hab : Int.gcd a b = 1

/-- The modular matrix `γ = !![h, -(hh' + 1)/k; k, -h'] ∈ SL(2, ℤ)` of FOR (§7.9). -/
def FORParams.gamma (P : FORParams) : SL(2, ℤ) :=
  ⟨!![P.h, -((P.h * P.h' + 1) / (P.k : ℤ)); (P.k : ℤ), -P.h'], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    have hmul : (P.k : ℤ) * ((P.h * P.h' + 1) / (P.k : ℤ)) = P.h * P.h' + 1 :=
      Int.mul_ediv_cancel' P.hhh'
    linarith⟩

/-- Rational shift `u = a / b`. -/
noncomputable def FORParams.u (P : FORParams) : ℝ :=
  (P.a : ℝ) / (P.b : ℝ)

/-- Root of unity `w = e(a / b)`. -/
noncomputable def FORParams.w (P : FORParams) : ℂ :=
  ee ((P.u : ℂ))

/-- Integer `s = k u = (k / b) a`. -/
def FORParams.s (P : FORParams) : ℤ :=
  ((P.k / P.b : ℕ) : ℤ) * P.a

/-- Sign `ε = (-1)^s`. -/
noncomputable def FORParams.eps (P : FORParams) : ℂ :=
  (-1 : ℂ) ^ P.s

/-- Cusp root of unity `ζ = e(h / k)`. -/
noncomputable def FORParams.zeta (P : FORParams) : ℂ :=
  ee ((P.h : ℂ) / (P.k : ℂ))

/-- Upper half-plane point `Z(z) = (h + i z) / k` for `z > 0`. -/
noncomputable def FORParams.Z (P : FORParams) {z : ℝ} (hz : 0 < z) : ℍ :=
  ⟨((P.h : ℂ) + (z : ℂ) * I) / (P.k : ℂ), by
    have hkpos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) P.hk)
    have him : ((((P.h : ℂ) + (z : ℂ) * I) / (P.k : ℂ))).im = z / (P.k : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp
    rw [him]; exact div_pos hz hkpos⟩

/-- Transformed point `Z'(z) = (h' + i / z) / k` for `z > 0`. -/
noncomputable def FORParams.Z' (P : FORParams) {z : ℝ} (hz : 0 < z) : ℍ :=
  ⟨((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ), by
    have hkpos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) P.hk)
    have him : ((((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ))).im = z⁻¹ / (P.k : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp
    rw [him]; exact div_pos (inv_pos.mpr hz) hkpos⟩

/-- Completed `μ`-function `μ̂(x, y; τ) = ϑ(y; τ) μ̃(x, y; τ)` (Proposition `7.9.27`). -/
noncomputable def muHat (x y τ : ℂ) : ℂ :=
  jacobiTheta y τ * muTilde x y τ

/-- Dyson's rank generating function `ℛ(w; q) = ∑_{n ≥ 0} q^{n²} / ((wq; q)_n (q/w; q)_n)`. -/
noncomputable def rankR (w q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (w * q) q n * qPochhammer (q / w) q n)

/-- Andrews–Garvan crank generating function `𝒞(w; q) = (q; q)_∞ / ((wq; q)_∞ (q/w; q)_∞)`. -/
noncomputable def crankC (w q : ℂ) : ℂ :=
  qPochhammerInf q q / (qPochhammerInf (w * q) q * qPochhammerInf (q / w) q)

/-- The `𝒰`-series `𝒰(w; q) = ∑_{n ≥ 0} (wq; q)_n (q/w; q)_n q^{n+1}`. -/
noncomputable def forU (w q : ℂ) : ℂ :=
  ∑' n : ℕ, qPochhammer (w * q) q n * qPochhammer (q / w) q n * q ^ (n + 1)

/-- Finite sum `𝒰(w; ζ) = ∑_{n=0}^{k-1} (w ζ; ζ)_n (ζ / w; ζ)_n ζ^{n+1}` (Theorem `7.9.28`). -/
noncomputable def forUFinite (k : ℕ) (w ζ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range k, qPochhammer (w * ζ) ζ n * qPochhammer (ζ / w) ζ n * ζ ^ (n + 1)

/-- Helper for `gamma_transform` part (5): rewriting `crankC P.w q` in terms of `η(Z)^2 / ϑ(u; Z)`. -/
private lemma crankC_eq_eta_sq_div_theta (P : FORParams) {z : ℝ} (hz : 0 < z) :
    let Z : ℂ := (P.Z hz : ℂ)
    let q : ℂ := ee Z
    let u : ℂ := (P.u : ℂ)
    crankC P.w q =
      -I * (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) * LerchSums.eta Z ^ 2 / jacobiTheta u Z := by
  intro Z q u
  have hZ_im : 0 < Z.im := (P.Z hz).im_pos
  have hq_norm : ‖q‖ < 1 := by
    simp only [q, ee, Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * (π : ℂ) * I * Z).re = -2 * π * Z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; nlinarith [Real.pi_pos]
  have hP_ne1 : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq_norm
  have hPw : ∀ k : ℕ, P.w * q ^ k ≠ 1 := by
    intro k hk
    rcases k with _ | k
    · simp only [pow_zero, mul_one] at hk
      have hmem : u ∈ MockTheta.LerchSums.lattice Z := by
        have : cexp (2 * π * I * u) = 1 := hk
        rw [Complex.exp_eq_one_iff] at this
        obtain ⟨n, hn⟩ := this
        refine ⟨0, n, ?_⟩
        simp only [Int.cast_zero, zero_mul, zero_add]
        have h2pi : (2 * π * I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            I_ne_zero
        exact mul_left_cancel₀ h2pi (by linear_combination hn)
      obtain ⟨m, n, hmn⟩ := hmem
      have him := congrArg Complex.im hmn
      simp only [u, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero] at him
      have hm0 : m = 0 := by
        rcases mul_eq_zero.mp him.symm with h | h
        · exact Int.cast_eq_zero.mp h
        · linarith
      subst hm0
      have hre := congrArg Complex.re hmn
      simp only [u, Complex.ofReal_re, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re,
        FORParams.u] at hre
      have hb_r : (P.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hb; omega)
      have hmul_r : (P.a : ℝ) = (P.b : ℝ) * (n : ℝ) := by
        linarith [(div_eq_iff hb_r).mp hre]
      have hdvd : (P.b : ℤ) ∣ P.a := ⟨n, by exact_mod_cast hmul_r⟩
      have hcop : IsCoprime (P.b : ℤ) P.a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact P.hab
      have h1 : (P.b : ℤ).natAbs = 1 :=
        Int.isUnit_iff_natAbs_eq.mp (hcop.isUnit_of_dvd' dvd_rfl hdvd)
      simp only [Int.natAbs_natCast] at h1
      have := P.hb; omega
    · have hnorm : ‖P.w * q ^ (k + 1)‖ = 1 := by rw [hk, norm_one]
      have hw_norm : ‖P.w‖ = 1 := by
        simp only [FORParams.w, ee, Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_mul, hw_norm, one_mul, norm_pow] at hnorm
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq_norm (Nat.succ_ne_zero k)
      linarith
  have hP_ne2 : qPochhammerInf (P.w * q) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq_norm fun k ↦ by
      rw [mul_assoc, ← pow_succ']; exact hPw (k + 1)
  have hP_ne3 : qPochhammerInf (q / P.w) q ≠ 0 :=
    MockTheta.BaileyChain.qPochhammerInf_ne_zero hq_norm fun k hk ↦ by
      have hw_norm : ‖P.w‖ = 1 := by
        simp only [FORParams.w, ee, Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      have hnorm : ‖q / P.w * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_div, hw_norm, div_one, norm_pow, ← pow_succ'] at hnorm
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq_norm (Nat.succ_ne_zero k)
      linarith
  have hth_jtp := MockTheta.LerchSums.jacobiTheta_triple_product u Z hZ_im
  have hm1 : Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1)) :=
    (MockTheta.BaileyChain.multipliable_qPochhammerInf q hq_norm).congr fun n ↦ by rw [pow_succ']
  have hm2 : Multipliable (fun n : ℕ ↦ 1 - P.w * q ^ n) :=
    MockTheta.BaileyChain.multipliable_qPochhammerInf P.w hq_norm
  have hm3 : Multipliable (fun n : ℕ ↦ 1 - P.w⁻¹ * q ^ (n + 1)) :=
    (MockTheta.BaileyChain.multipliable_qPochhammerInf (q / P.w) hq_norm).congr fun n ↦ by
      rw [div_eq_mul_inv, mul_comm q P.w⁻¹, mul_assoc, ← pow_succ']
  have hm12 : Multipliable (fun n : ℕ ↦ (1 - q ^ (n + 1)) * (1 - P.w * q ^ n)) := hm1.mul hm2
  have hprod_split : (∏' n : ℕ, ((1 - q ^ (n + 1)) * (1 - P.w * q ^ n) *
        (1 - P.w⁻¹ * q ^ (n + 1)))) =
      qPochhammerInf q q * qPochhammerInf P.w q * qPochhammerInf (q / P.w) q := by
    rw [hm12.tprod_mul hm3, hm1.tprod_mul hm2]
    have h1 : (∏' n : ℕ, (1 - q ^ (n + 1))) = qPochhammerInf q q := by
      unfold qPochhammerInf; refine tprod_congr fun n ↦ ?_; rw [pow_succ']
    have h3 : (∏' n : ℕ, (1 - P.w⁻¹ * q ^ (n + 1))) = qPochhammerInf (q / P.w) q := by
      unfold qPochhammerInf; refine tprod_congr fun n ↦ ?_
      rw [div_eq_mul_inv, mul_comm q P.w⁻¹, mul_assoc, ← pow_succ']
    rw [h1, h3]; rfl
  have hth_eq : jacobiTheta u Z =
      -I * cexp (π * I * Z / 4) * cexp (-π * I * u) *
        (qPochhammerInf q q * ((1 - P.w) * qPochhammerInf (P.w * q) q) *
          qPochhammerInf (q / P.w) q) := by
    have hw_def : cexp (2 * π * I * u) = P.w := rfl
    have hq_def : cexp (2 * π * I * Z) = q := rfl
    have hsh := MockTheta.BaileyChain.qPochhammerInf_shift P.w hq_norm
    rw [hth_jtp, hw_def, hq_def, hprod_split, hsh]
  have hth_ne : jacobiTheta u Z ≠ 0 := by
    rw [hth_eq]
    have h1w : 1 - P.w ≠ 0 := fun h ↦ hPw 0 (by simp; linear_combination -h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (mul_ne_zero (mul_ne_zero hP_ne1 (mul_ne_zero h1w hP_ne2)) hP_ne3)
  have heta_eq : LerchSums.eta Z = cexp (2 * π * I * Z / 24) * qPochhammerInf q q := by
    unfold LerchSums.eta qPochhammerInf
    congr 1; refine tprod_congr fun n ↦ ?_; simp only [q, ee]; rw [pow_succ']
  unfold crankC
  rw [eq_div_iff hth_ne, heta_eq, hth_eq]
  have hexp_eq : cexp (π * I * Z / 4) = ee (Z / 24) * cexp (2 * π * I * Z / 24) ^ 2 := by
    unfold ee
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_eq, mul_pow]
  field_simp [hP_ne2, hP_ne3]

set_option maxHeartbeats 800000 in
-- Combines six modular/lattice transformation laws (η, ϑ, μ̃, μ̂, C) with algebraic exponent identities.
/-- **Proposition 7.9.27** (`p6:prop:gammatransform`). Transformation of `ϑ`, `η`, `μ̃`, `μ̂`, and
the crank generating function `𝒞` under `γ = P.gamma`. -/
theorem gamma_transform (P : FORParams) {z : ℝ} (hz : 0 < z) :
    let Z : ℂ := (P.Z hz : ℂ)
    let Z' : ℂ := (P.Z' hz : ℂ)
    let q : ℂ := ee Z
    let v : ℂ := etaMultiplier P.gamma Z'
    let u : ℂ := (P.u : ℂ)
    let uh' : ℂ := u * (P.h' : ℂ)
    jacobiTheta (-u) Z =
      v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
        cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta uh' Z' ∧
    LerchSums.eta Z = v * sqrtBranch (I / (z : ℂ)) * LerchSums.eta Z' ∧
    muTilde u (-u) Z =
      v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
        cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * muTilde (-uh') uh' Z' ∧
    muHat u (-u) Z =
      -(I / (z : ℂ)) * P.eps * cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
        muHat uh' (-uh') Z' ∧
    crankC P.w q =
      -I * (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) * LerchSums.eta Z ^ 2 / jacobiTheta u Z ∧
    jacobiTheta u Z =
      v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
        cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta (-uh') Z' := by
  intro Z Z' q v u uh'
  have hk_ne : (P.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hk; omega)
  have hb_ne : (P.b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hb; omega)
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hIz_ne : I / (z : ℂ) ≠ 0 := div_ne_zero I_ne_zero hz_ne
  have hZ_im : 0 < Z.im := (P.Z hz).im_pos
  have hZ'_im : 0 < Z'.im := (P.Z' hz).im_pos
  -- Matrix entries of P.gamma
  have hg00 : P.gamma 0 0 = P.h := rfl
  have hg01 : P.gamma 0 1 = -((P.h * P.h' + 1) / (P.k : ℤ)) := rfl
  have hg10 : P.gamma 1 0 = (P.k : ℤ) := rfl
  have hg11 : P.gamma 1 1 = -P.h' := rfl
  have hdiv_k : (P.k : ℂ) * (((P.h * P.h' + 1) / (P.k : ℤ) : ℤ) : ℂ) =
      (P.h : ℂ) * (P.h' : ℂ) + 1 := by
    exact_mod_cast Int.mul_ediv_cancel' P.hhh'
  have hdenom : (P.gamma 1 0 : ℂ) * Z' + (P.gamma 1 1 : ℂ) = I / (z : ℂ) := by
    rw [hg10, hg11]
    change ((P.k : ℤ) : ℂ) * (((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ)) + ((-P.h' : ℤ) : ℂ) =
      I / (z : ℂ)
    push_cast
    field_simp [hk_ne, hz_ne]
    ring
  have hnum : (P.gamma 0 0 : ℂ) * Z' + (P.gamma 0 1 : ℂ) = (I / (z : ℂ)) * Z := by
    rw [hg00, hg01]
    change (P.h : ℂ) * (((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ)) +
      ((-((P.h * P.h' + 1) / (P.k : ℤ)) : ℤ) : ℂ) =
      (I / (z : ℂ)) * (((P.h : ℂ) + (z : ℂ) * I) / (P.k : ℂ))
    push_cast
    field_simp [hk_ne, hz_ne]
    linear_combination -(z : ℂ) * hdiv_k - (z : ℂ) * I_sq
  have hact_c : ((P.gamma 0 0 : ℂ) * Z' + (P.gamma 0 1 : ℂ)) /
      ((P.gamma 1 0 : ℂ) * Z' + (P.gamma 1 1 : ℂ)) = Z := by
    rw [hnum, hdenom, mul_div_cancel_left₀ _ hIz_ne]
  have hact : ((P.gamma • P.Z' hz : ℍ) : ℂ) = Z := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simpa [UpperHalfPlane.num, UpperHalfPlane.denom, Z'] using hact_c
  -- Key relation `s = k * u` and `I * u / z = s * Z' - u * h'`
  have hsu : (P.s : ℂ) = (P.k : ℂ) * u := by
    simp only [FORParams.s, u, FORParams.u]
    push_cast
    have hkb : (((P.k : ℤ) / (P.b : ℤ) : ℤ) : ℂ) * (P.b : ℂ) = (P.k : ℂ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.ofNat_dvd.mpr P.hbk)
    field_simp [hb_ne]
    linear_combination (P.a : ℂ) * hkb
  have hIu_z : I * u / (z : ℂ) = -uh' + (P.s : ℂ) * Z' := by
    have h1 : (P.s : ℂ) * Z' = u * ((P.h' : ℂ) + I / (z : ℂ)) := by
      rw [hsu]
      change (P.k : ℂ) * u * (((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ)) = _
      push_cast; field_simp [hk_ne, hz_ne]
    rw [h1]; simp only [uh']; ring
  have hnegIu_z : -(I * u / (z : ℂ)) = uh' + (-(P.s) : ℤ) * Z' := by
    push_cast; linear_combination -hIu_z
  -- (2) eta law
  have heta_law : LerchSums.eta Z = v * sqrtBranch (I / (z : ℂ)) * LerchSums.eta Z' := by
    have hne1 : sqrtBranch (I / (z : ℂ)) ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero hIz_ne
    have hne2 : LerchSums.eta Z' ≠ 0 := MockTheta.LerchSums.eta_ne_zero Z' hZ'_im
    simp only [v, etaMultiplier]
    rw [hact_c, hdenom]
    field_simp [hne1, hne2]
  -- (1) theta(-u; Z)
  have htheta_neg : jacobiTheta (-u) Z =
      v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
        cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta uh' Z' := by
    have h1 := (theta_gamma_law P.gamma (P.Z' hz) (-(I * u / (z : ℂ)))).1
    have hdiv_u : -(I * u / (z : ℂ)) / (I / (z : ℂ)) = -u := by
      field_simp [hz_ne, I_ne_zero]
    rw [hdenom, hact, hdiv_u, hg10] at h1
    have h2 := (theta_gamma_law P.gamma (P.Z' hz) uh').2 (-P.s)
    rw [← hnegIu_z] at h2
    rw [h1, h2]
    have hsign : (-1 : ℂ) ^ (-P.s) = P.eps := by
      rw [FORParams.eps, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
    have hexp : cexp (π * I * ((P.k : ℤ) : ℂ) * (-(I * u / (z : ℂ))) ^ 2 / (I / (z : ℂ))) *
        cexp (-π * I * ((-P.s : ℤ) : ℂ) ^ 2 * Z' - 2 * π * I * ((-P.s : ℤ) : ℂ) * uh') =
        cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hZ'_eq : Z' = ((P.h' : ℂ) + I / (z : ℂ)) / (P.k : ℂ) := by
        change (((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ)) = _
        push_cast; field_simp [hk_ne, hz_ne]
      push_cast
      rw [hsu, hZ'_eq]
      simp only [uh']
      field_simp [hk_ne, hz_ne, I_ne_zero]
      ring_nf
    rw [hsign]
    calc v ^ 3 * sqrtBranch (I / (z : ℂ)) *
          cexp (π * I * ((P.k : ℤ) : ℂ) * (-(I * u / (z : ℂ))) ^ 2 / (I / (z : ℂ))) *
          (P.eps * cexp (-π * I * ((-P.s : ℤ) : ℂ) ^ 2 * Z' - 2 * π * I * ((-P.s : ℤ) : ℂ) * uh') *
            jacobiTheta uh' Z')
        = v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
            (cexp (π * I * ((P.k : ℤ) : ℂ) * (-(I * u / (z : ℂ))) ^ 2 / (I / (z : ℂ))) *
              cexp (-π * I * ((-P.s : ℤ) : ℂ) ^ 2 * Z' - 2 * π * I * ((-P.s : ℤ) : ℂ) * uh')) *
            jacobiTheta uh' Z' := by ring
      _ = v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
            cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta uh' Z' := by rw [hexp]
  -- (6) theta(u; Z) from (1) by oddness of theta
  have htheta_pos : jacobiTheta u Z =
      v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
        cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta (-uh') Z' := by
    have h1 := MockTheta.LerchSums.jacobiTheta_neg u Z hZ_im
    have h2 := MockTheta.LerchSums.jacobiTheta_neg uh' Z' hZ'_im
    rw [htheta_neg] at h1
    rw [h2]
    linear_combination h1
  -- Non-lattice membership of ±uh' and ±I*u/z for Z'
  have huh'_not_int : ∀ n : ℤ, (P.u * (P.h' : ℝ)) ≠ (n : ℝ) := by
    intro n hn
    have hdiv_b : (P.b : ℤ) ∣ P.a * P.h' := by
      refine ⟨n, ?_⟩
      have hb_r : (P.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hb; omega)
      have h1 : (P.a : ℝ) * (P.h' : ℝ) = (P.b : ℝ) * (n : ℝ) := by
        simp only [FORParams.u] at hn
        rw [div_mul_eq_mul_div, div_eq_iff hb_r] at hn
        linarith
      exact_mod_cast h1
    have hcop_bh' : IsCoprime (P.b : ℤ) P.h' := by
      have hbdvd : (P.b : ℤ) ∣ P.h * P.h' + 1 := dvd_trans (Int.ofNat_dvd.mpr P.hbk) P.hhh'
      obtain ⟨q0, hq0⟩ := hbdvd
      exact ⟨q0, -P.h, by linarith⟩
    have hcop_ba : IsCoprime (P.b : ℤ) P.a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact P.hab
    have hcop_prod : IsCoprime (P.b : ℤ) (P.a * P.h') := hcop_ba.mul_right hcop_bh'
    have hunit : IsUnit (P.b : ℤ) := hcop_prod.isUnit_of_dvd' dvd_rfl hdiv_b
    have h1 : (P.b : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    simp only [Int.natAbs_natCast] at h1
    have := P.hb; omega
  have hreal_not_lat : ∀ x : ℝ, (∀ n : ℤ, x ≠ (n : ℝ)) → (x : ℂ) ∉ MockTheta.LerchSums.lattice Z' := by
    intro x hx hmem
    obtain ⟨m, n, hmn⟩ := hmem
    have him := congrArg Complex.im hmn
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero] at him
    have hm0 : m = 0 := by
      rcases mul_eq_zero.mp him.symm with h | h
      · exact Int.cast_eq_zero.mp h
      · linarith
    subst hm0
    have hre := congrArg Complex.re hmn
    simp only [Complex.ofReal_re, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
    exact hx n hre
  have huh'_not_lat : uh' ∉ MockTheta.LerchSums.lattice Z' := by
    have : uh' = ((P.u * (P.h' : ℝ) : ℝ) : ℂ) := by simp [uh', u]
    rw [this]
    exact hreal_not_lat _ huh'_not_int
  have hneguh'_not_lat : -uh' ∉ MockTheta.LerchSums.lattice Z' := by
    have : -uh' = ((-(P.u * (P.h' : ℝ)) : ℝ) : ℂ) := by simp [uh', u]
    rw [this]
    exact hreal_not_lat _ fun n hn ↦ huh'_not_int (-n) (by push_cast; linarith)
  have hIu_not_lat : I * u / (z : ℂ) ∉ MockTheta.LerchSums.lattice Z' := by
    rw [hIu_z]
    intro ⟨m, n, hmn⟩
    exact hneguh'_not_lat ⟨m - P.s, n, by push_cast; linear_combination hmn⟩
  have hnegIu_not_lat : -(I * u / (z : ℂ)) ∉ MockTheta.LerchSums.lattice Z' := by
    rw [hnegIu_z]
    intro ⟨m, n, hmn⟩
    push_cast at hmn
    exact huh'_not_lat ⟨m + P.s, n, by push_cast; linear_combination hmn⟩
  -- (3) muTilde(u, -u; Z)
  have hmu_law : muTilde u (-u) Z =
      v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
        cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * muTilde (-uh') uh' Z' := by
    have h1 := MockTheta.LerchSums.muTilde_SL2Z P.gamma hZ'_im hIu_not_lat hnegIu_not_lat
    have hdiv1 : I * u / (z : ℂ) / (I / (z : ℂ)) = u := by field_simp [hz_ne, I_ne_zero]
    have hdiv2 : -(I * u / (z : ℂ)) / (I / (z : ℂ)) = -u := by field_simp [hz_ne, I_ne_zero]
    rw [hact_c, hdenom, hdiv1, hdiv2, hg10] at h1
    have h2 := MockTheta.LerchSums.muTilde_add_lattice hZ'_im hneguh'_not_lat huh'_not_lat P.s 0 (-P.s) 0
    simp only [Int.cast_zero, add_zero] at h2
    rw [← hIu_z, ← hnegIu_z] at h2
    rw [h1, h2]
    have hsign : (-1 : ℂ) ^ (P.s + -P.s) = 1 := by
      rw [add_neg_cancel, zpow_zero]
    have hvpow : (etaMultiplier P.gamma Z' ^ 3)⁻¹ = v ^ (-3 : ℤ) := by
      change (v ^ 3)⁻¹ = v ^ (-3 : ℤ); rw [_root_.zpow_neg]; norm_cast
    have hexp : cexp (-π * I * ((P.k : ℤ) : ℂ) * (I * u / (z : ℂ) - -(I * u / (z : ℂ))) ^ 2 /
            (I / (z : ℂ))) *
        cexp (π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) ^ 2 * Z' +
            2 * π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) * (-uh' - uh')) =
        cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hZ'_eq : Z' = ((P.h' : ℂ) + I / (z : ℂ)) / (P.k : ℂ) := by
        change (((P.h' : ℂ) + ((z⁻¹ : ℝ) : ℂ) * I) / (P.k : ℂ)) = _
        push_cast; field_simp [hk_ne, hz_ne]
      push_cast
      rw [hsu, hZ'_eq]
      simp only [uh']
      field_simp [hk_ne, hz_ne, I_ne_zero]
      ring_nf
    rw [hsign, one_mul, hvpow]
    calc v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
          cexp (-π * I * ((P.k : ℤ) : ℂ) * (I * u / (z : ℂ) - -(I * u / (z : ℂ))) ^ 2 /
            (I / (z : ℂ))) *
          (cexp (π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) ^ 2 * Z' +
              2 * π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) * (-uh' - uh')) *
            muTilde (-uh') uh' Z')
        = v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
            (cexp (-π * I * ((P.k : ℤ) : ℂ) * (I * u / (z : ℂ) - -(I * u / (z : ℂ))) ^ 2 /
                (I / (z : ℂ))) *
              cexp (π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) ^ 2 * Z' +
                2 * π * I * ((P.s : ℂ) - ((-P.s : ℤ) : ℂ)) * (-uh' - uh'))) *
            muTilde (-uh') uh' Z' := by ring
      _ = v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
            cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * muTilde (-uh') uh' Z' := by
          rw [hexp]
  -- (4) muHat(u, -u; Z)
  have hmuHat_law : muHat u (-u) Z =
      -(I / (z : ℂ)) * P.eps * cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
        muHat uh' (-uh') Z' := by
    unfold muHat
    rw [htheta_neg, hmu_law]
    have hv_ne : v ≠ 0 := by
      have hne1 : LerchSums.eta Z ≠ 0 := MockTheta.LerchSums.eta_ne_zero Z hZ_im
      intro hv0
      rw [hv0, zero_mul, zero_mul] at heta_law
      exact hne1 heta_law
    have hv_cancel : v ^ 3 * v ^ (-3 : ℤ) = 1 := by
      rw [_root_.zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 3 hv_ne)]
    have hsq_Iz : sqrtBranch (I / (z : ℂ)) * sqrtBranch (I / (z : ℂ)) = I / (z : ℂ) := by
      rw [← sq, MockTheta.LerchSums.sqrtBranch_sq]
    have hexp : cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
        cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) =
        cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hmu_sym : muTilde (-uh') uh' Z' = muTilde uh' (-uh') Z' := by
      have h := MockTheta.LerchSums.muTilde_neg_neg hZ'_im huh'_not_lat hneguh'_not_lat
      simpa using h
    have hth_odd : jacobiTheta uh' Z' = -jacobiTheta (-uh') Z' := by
      have h := MockTheta.LerchSums.jacobiTheta_neg uh' Z' hZ'_im
      linear_combination h
    rw [hmu_sym, hth_odd]
    calc v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
          cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * -jacobiTheta (-uh') Z' *
          (v ^ (-3 : ℤ) * sqrtBranch (I / (z : ℂ)) *
            cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * muTilde uh' (-uh') Z')
        = -(v ^ 3 * v ^ (-3 : ℤ)) * (sqrtBranch (I / (z : ℂ)) * sqrtBranch (I / (z : ℂ))) * P.eps *
            (cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
              cexp (-4 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ))) *
            (jacobiTheta (-uh') Z' * muTilde uh' (-uh') Z') := by ring
      _ = -(I / (z : ℂ)) * P.eps * cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
            (jacobiTheta (-uh') Z' * muTilde uh' (-uh') Z') := by
          rw [hv_cancel, hsq_Iz, hexp]; ring
  -- (5) crankC(P.w; q)
  have hcrank : crankC P.w q =
      -I * (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) * LerchSums.eta Z ^ 2 / jacobiTheta u Z :=
    crankC_eq_eta_sq_div_theta P hz
  exact ⟨htheta_neg, heta_law, hmu_law, hmuHat_law, hcrank, htheta_pos⟩

private lemma tendsto_rpow_neg_half_mul_exp_neg_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ)) * Real.exp (-c / z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ z : ℝ, 0 < z → z ≤ 1 →
      ‖z ^ (-(1 / 2 : ℝ)) * Real.exp (-c / z)‖ ≤ (2 / c ^ 2) * z := by
    intro z hz hz1
    have hpos : 0 ≤ z ^ (-(1 / 2 : ℝ)) * Real.exp (-c / z) := by positivity
    rw [Real.norm_of_nonneg hpos]
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hc.le hz.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
    have hquad : (c / z) ^ 2 / 2 ≤ Real.exp (c / z) := by
      have : 0 ≤ c / z := div_nonneg hc.le hz.le
      linarith
    have hexp_le : Real.exp (-c / z) ≤ 2 * z ^ 2 / c ^ 2 := by
      rw [neg_div, Real.exp_neg]
      have hpos2 : 0 < (c / z) ^ 2 / 2 := by positivity
      have h1 : (Real.exp (c / z))⁻¹ ≤ ((c / z) ^ 2 / 2)⁻¹ :=
        inv_anti₀ hpos2 hquad
      calc (Real.exp (c / z))⁻¹ ≤ ((c / z) ^ 2 / 2)⁻¹ := h1
        _ = 2 * z ^ 2 / c ^ 2 := by field_simp [hc.ne', hz.ne']
    have hz_half : z ^ (-(1 / 2 : ℝ)) * z ^ 2 ≤ z := by
      have hsq : z ^ 2 = z ^ (2 : ℝ) := by norm_cast
      rw [hsq, ← Real.rpow_add hz]
      have h1 : z ^ (-(1 / 2 : ℝ) + 2) ≤ z ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hz hz1 (by norm_num)
      simpa using h1
    calc z ^ (-(1 / 2 : ℝ)) * Real.exp (-c / z)
        ≤ z ^ (-(1 / 2 : ℝ)) * (2 * z ^ 2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 / c ^ 2) * (z ^ (-(1 / 2 : ℝ)) * z ^ 2) := by ring
      _ ≤ (2 / c ^ 2) * z := mul_le_mul_of_nonneg_left hz_half (by positivity)
  have hzero : Tendsto (fun z : ℝ ↦ (2 / c ^ 2) * z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc1 : Continuous (fun z : ℝ ↦ (2 / c ^ 2) * z) := by continuity
    simpa using hc1.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
  exact hbound z hz.1 hz.2.le

private lemma norm_etaMultiplier_eq_one (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖etaMultiplier γ τ‖ = 1 := by
  have h24 := MockTheta.LerchSums.etaMultiplier_pow_24 γ hτ
  have hnorm24 : ‖etaMultiplier γ τ‖ ^ 24 = 1 := by
    rw [← norm_pow, h24, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖etaMultiplier γ τ‖ ^ 24 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
    linarith
  · have : 1 < ‖etaMultiplier γ τ‖ ^ 24 := one_lt_pow₀ hgt (by norm_num)
    linarith

private lemma lerchTerm_eq_qform (u τ : ℂ) (n : ℤ) :
    MockTheta.LerchSums.lerchTerm n u (-u) τ =
      (-1 : ℂ) ^ n * (ee τ) ^ (n * (n + 1) / 2) * (ee u) ^ (-n) / (1 - ee u * (ee τ) ^ n) := by
  unfold MockTheta.LerchSums.lerchTerm ee
  have h2 : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hcast : ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * π * I * τ) =
      π * I * ((n : ℂ) ^ 2 + (n : ℂ)) * τ := by
    have hmul : (2 : ℂ) * ((n * (n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
      exact_mod_cast Int.mul_ediv_cancel' h2
    linear_combination π * I * τ * hmul
  have hnum : cexp (π * I * ((n : ℂ) ^ 2 + (n : ℂ)) * τ + 2 * π * I * (n : ℂ) * -u) =
      cexp (2 * π * I * τ) ^ (n * (n + 1) / 2) * cexp (2 * π * I * u) ^ (-n) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, hcast]
    congr 1; push_cast; ring
  have hden : cexp (2 * π * I * (n : ℂ) * τ + 2 * π * I * u) =
      cexp (2 * π * I * u) * cexp (2 * π * I * τ) ^ n := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; ring
  rw [hnum, hden, ← mul_assoc ((-1 : ℂ) ^ n)]

private lemma lerchSeries_tail_bound {x : ℝ} {τ : ℂ} (hY : 1 ≤ τ.im) (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    ‖MockTheta.LerchSums.lerchSeries (x : ℂ) (-(x : ℂ)) τ - 1 / (1 - ee (x : ℂ))‖ ≤ 8 * ‖ee τ‖ := by
  let q1 : ℂ := ee τ
  let r : ℝ := ‖q1‖
  let f : ℤ → ℂ := fun n ↦ MockTheta.LerchSums.lerchTerm n (x : ℂ) (-(x : ℂ)) τ
  have hY_pos : 0 < τ.im := lt_of_lt_of_le one_pos hY
  have hr_eq : r = Real.exp (-2 * π * τ.im) := by
    change ‖ee τ‖ = Real.exp (-2 * π * τ.im)
    simp only [ee, Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hr_pos : 0 < r := by rw [hr_eq]; exact Real.exp_pos _
  have hr_small : r ≤ 1 / 100 := by
    rw [hr_eq]
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have h1 : Real.exp (-2 * π * τ.im) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-6 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]; linarith
    exact h1.trans h2
  have hr_lt1 : r < 1 := by linarith
  have hee_x_norm : ‖ee (x : ℂ)‖ = 1 := by
    simp only [ee, Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  have hterm_pos : ∀ m : ℕ, ‖f ((m + 1 : ℕ) : ℤ)‖ ≤ r ^ (m + 1) / (1 - r) := by
    intro m
    change ‖MockTheta.LerchSums.lerchTerm ((m + 1 : ℕ) : ℤ) (x : ℂ) (-(x : ℂ)) τ‖ ≤ _
    rw [lerchTerm_eq_qform, norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
      _root_.one_zpow, one_mul, norm_zpow, norm_zpow, hee_x_norm, _root_.one_zpow, mul_one]
    have hexp_eq : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) = (((m + 1) * (m + 2) : ℕ) : ℤ) := by
      push_cast; ring
    have hexp_ge : m + 1 ≤ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2).toNat := by
      rw [hexp_eq]
      have hdiv_cast : (((m + 1) * (m + 2) : ℕ) : ℤ) / (2 : ℤ) =
          (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by norm_cast
      rw [hdiv_cast, Int.toNat_natCast]
      have hdiv : 2 ∣ (m + 1) * (m + 2) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
      have := Nat.div_mul_cancel hdiv
      nlinarith
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2 := by positivity
    have hnum_le : r ^ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2) ≤ r ^ (m + 1) := by
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le hexp_ge
    have hden_ge : 1 - r ≤ ‖(1 : ℂ) - ee (x : ℂ) * q1 ^ ((m + 1 : ℕ) : ℤ)‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖ee (x : ℂ) * q1 ^ ((m + 1 : ℕ) : ℤ)‖ ≤
          ‖(1 : ℂ) - ee (x : ℂ) * q1 ^ ((m + 1 : ℕ) : ℤ)‖ := norm_sub_norm_le _ _
      rw [norm_one, norm_mul, hee_x_norm, one_mul, norm_zpow, zpow_natCast] at h1
      have hrp : r ^ (m + 1) ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
      linarith
    exact div_le_div₀ (by positivity) hnum_le (by linarith) hden_ge
  have hterm_neg : ∀ m : ℕ, ‖f (-((m + 1 : ℕ) : ℤ))‖ ≤ r ^ (m + 1) / (1 - r) := by
    intro m
    change ‖MockTheta.LerchSums.lerchTerm (-((m + 1 : ℕ) : ℤ)) (x : ℂ) (-(x : ℂ)) τ‖ ≤ _
    rw [lerchTerm_eq_qform, norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
      _root_.one_zpow, one_mul, norm_zpow, norm_zpow, hee_x_norm, _root_.one_zpow, mul_one]
    have hrm_pos : 0 < r ^ (m + 1) := pow_pos hr_pos _
    have hden_ge : (1 - r) / r ^ (m + 1) ≤
        ‖(1 : ℂ) - ee (x : ℂ) * q1 ^ (-((m + 1 : ℕ) : ℤ))‖ := by
      have h1 : ‖ee (x : ℂ) * q1 ^ (-((m + 1 : ℕ) : ℤ))‖ - ‖(1 : ℂ)‖ ≤
          ‖ee (x : ℂ) * q1 ^ (-((m + 1 : ℕ) : ℤ)) - 1‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, norm_one, norm_mul, hee_x_norm, one_mul, norm_zpow, _root_.zpow_neg,
        zpow_natCast] at h1
      have h2 : (1 - r) / r ^ (m + 1) ≤ (r ^ (m + 1))⁻¹ - 1 := by
        rw [div_eq_mul_inv, sub_mul, one_mul]
        have hrp : r ^ (m + 1) ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
        have h3 : 1 ≤ r * (r ^ (m + 1))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hrm_pos]; exact hrp
        linarith
      linarith
    have hnum_le : r ^ (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + 1) / 2) ≤ 1 := by
      have hprod_eq : -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + 1) = (((m + 1) * m : ℕ) : ℤ) := by
        push_cast; ring
      have hnn : 0 ≤ -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + 1) / 2 := by
        rw [hprod_eq]; exact Int.ediv_nonneg (Int.natCast_nonneg _) (by norm_num)
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      exact pow_le_one₀ hr_pos.le hr_lt1.le
    have hdiv_ge : 0 < (1 - r) / r ^ (m + 1) := div_pos (by linarith) hrm_pos
    calc r ^ (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + 1) / 2) /
          ‖(1 : ℂ) - ee (x : ℂ) * q1 ^ (-((m + 1 : ℕ) : ℤ))‖
        ≤ 1 / ((1 - r) / r ^ (m + 1)) :=
          div_le_div₀ (by norm_num) hnum_le hdiv_ge hden_ge
      _ = r ^ (m + 1) / (1 - r) := by field_simp [hrm_pos.ne', (show 1 - r ≠ 0 by linarith)]
  have hgeom : Summable (fun m : ℕ ↦ r ^ (m + 1) / (1 - r)) := by
    have h := ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r).div_const (1 - r)
    exact h.congr fun m ↦ by rw [pow_succ']
  have hgeom_sum : ∑' m : ℕ, r ^ (m + 1) / (1 - r) = r / (1 - r) ^ 2 := by
    have h1 : (fun m : ℕ ↦ r ^ (m + 1) / (1 - r)) = fun m : ℕ ↦ (r / (1 - r)) * r ^ m := by
      funext m; rw [pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv,
      mul_assoc, ← sq, inv_pow, ← div_eq_mul_inv]
  have hs_pos : Summable (fun m : ℕ ↦ f ((m + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded hgeom hterm_pos
  have hs_neg : Summable (fun m : ℕ ↦ f (-((m + 1 : ℕ) : ℤ))) :=
    Summable.of_norm_bounded hgeom hterm_neg
  have hterm0 : f 0 = 1 / (1 - ee (x : ℂ)) := by
    change MockTheta.LerchSums.lerchTerm 0 (x : ℂ) (-(x : ℂ)) τ = _
    rw [lerchTerm_eq_qform]; simp
  have hs_nat : Summable (fun n : ℕ ↦ f (n : ℤ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ f (n : ℤ)) 1).mp hs_pos
  have hs_neg' : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hs_neg.congr fun m ↦ by push_cast; rfl
  have hsplit : ∑' n : ℤ, f n =
      f 0 + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))) := by
    have h1 := tsum_of_nat_of_neg_add_one hs_nat hs_neg'
    have h2 : ∑' m : ℕ, f (-((m : ℤ) + 1)) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) :=
      tsum_congr fun m ↦ by push_cast; rfl
    rw [h1, hs_nat.tsum_eq_zero_add, Nat.cast_zero, h2]
  change ‖(∑' n : ℤ, f n) - 1 / (1 - ee (x : ℂ))‖ ≤ 8 * r
  rw [hsplit, hterm0, show 1 / (1 - ee (x : ℂ)) + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) +
      (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))) - 1 / (1 - ee (x : ℂ)) =
      (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))) by ring]
  have hb1 : ‖∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)‖ ≤ r / (1 - r) ^ 2 :=
    (norm_tsum_le_tsum_norm hs_pos.norm).trans
      ((Summable.tsum_le_tsum hterm_pos hs_pos.norm hgeom).trans hgeom_sum.le)
  have hb2 : ‖∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))‖ ≤ r / (1 - r) ^ 2 :=
    (norm_tsum_le_tsum_norm hs_neg.norm).trans
      ((Summable.tsum_le_tsum hterm_neg hs_neg.norm hgeom).trans hgeom_sum.le)
  have h1mr : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
  have h2r : 2 * (r / (1 - r) ^ 2) ≤ 8 * r := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  calc ‖(∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)))‖
      ≤ ‖∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)‖ + ‖∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
    _ ≤ r / (1 - r) ^ 2 + r / (1 - r) ^ 2 := add_le_add hb1 hb2
    _ = 2 * (r / (1 - r) ^ 2) := by ring
    _ ≤ 8 * r := h2r

set_option maxHeartbeats 600000 in
private lemma theorem12_part1 (P : FORParams) :
    let qf : ℝ → ℂ := fun z ↦ if hz : 0 < z then ee (P.Z hz : ℂ) else 0
    Tendsto (fun z : ℝ ↦ forU P.w (qf z)) (𝓝[>] (0 : ℝ)) (𝓝 (forUFinite P.k P.w P.zeta)) := by
  intro qf
  have hk_pos : 0 < P.k := by have := P.hk; omega
  have hk_ne : (P.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hk_posR : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hb_pos : 0 < P.b := by have := P.hb; omega
  have hb_ne : (P.b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hzeta_k : P.zeta ^ P.k = 1 := by
    simp only [FORParams.zeta, ee, ← Complex.exp_nat_mul]
    rw [show (P.k : ℂ) * (2 * π * I * ((P.h : ℂ) / (P.k : ℂ))) = (P.h : ℂ) * (2 * π * I) by
      field_simp [hk_ne]]
    exact Complex.exp_int_mul_two_pi_mul_I P.h
  have hw_k : P.w ^ P.k = 1 := by
    simp only [FORParams.w, FORParams.u, ee, ← Complex.exp_nat_mul]
    obtain ⟨m, hm⟩ := P.hbk
    have hmul : (P.k : ℂ) * (2 * π * I * (((P.a : ℝ) / (P.b : ℝ) : ℝ) : ℂ)) =
        (((P.a * (m : ℤ)) : ℤ) : ℂ) * (2 * π * I) := by
      have hkm : (P.k : ℂ) = (P.b : ℂ) * (m : ℂ) := by exact_mod_cast hm
      push_cast; rw [hkm]; field_simp [hb_ne]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I (P.a * (m : ℤ))
  have hw_ne0 : P.w ≠ 0 := Complex.exp_ne_zero _
  have hzeta_norm : ‖P.zeta‖ = 1 := by
    simp only [FORParams.zeta, ee, Complex.norm_exp]
    have hre : (2 * (π : ℂ) * I * ((P.h : ℂ) / (P.k : ℂ))).re = 0 := by
      rw [show (2 * (π : ℂ) * I * ((P.h : ℂ) / (P.k : ℂ))) =
        ((2 * π * (P.h : ℝ) / (P.k : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
      simp
    rw [hre, Real.exp_zero]
  have hqf_eq : ∀ {z : ℝ} (hz : 0 < z),
      qf z = P.zeta * cexp (-((2 * π * z / (P.k : ℝ) : ℝ) : ℂ)) := by
    intro z hz
    simp only [qf, dif_pos hz, FORParams.Z, FORParams.zeta, ee, ← Complex.exp_add]
    congr 1; push_cast
    have h1 : 2 * (π : ℂ) * I * (((P.h : ℂ) + (z : ℂ) * I) / (P.k : ℂ)) =
        2 * (π : ℂ) * I * ((P.h : ℂ) / (P.k : ℂ)) +
          I ^ 2 * (2 * (π : ℂ) * (z : ℂ) / (P.k : ℂ)) := by ring
    rw [h1, I_sq]; ring
  have hzeta_inj : Set.InjOn (fun j : ℕ ↦ P.zeta ^ j) (Finset.Icc 1 P.k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
    have hexp : cexp (2 * π * I * (((P.h : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) : ℤ) : ℂ) / (P.k : ℂ)) = 1 := by
      have h1 : P.zeta ^ j₁ / P.zeta ^ j₂ = 1 :=
        div_eq_one_iff_eq (pow_ne_zero j₂ (Complex.exp_ne_zero _)) |>.mpr heq
      simp only [FORParams.zeta, ee, ← Complex.exp_nat_mul, ← Complex.exp_sub] at h1
      convert h1 using 2; push_cast; ring
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hdiv : (P.k : ℤ) ∣ P.h * ((j₁ : ℤ) - (j₂ : ℤ)) := by
      refine ⟨n, ?_⟩
      have hc : (((P.h * ((j₁ : ℤ) - (j₂ : ℤ)) : ℤ) : ℂ)) = (P.k : ℂ) * (n : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        have := congrArg (fun w : ℂ ↦ w * (P.k : ℂ)) hn
        rw [div_mul_cancel₀ _ hk_ne] at this
        linear_combination this
      exact_mod_cast hc
    have hcop : IsCoprime (P.k : ℤ) P.h := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact P.hhk
    have hdvd : (P.k : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := hcop.dvd_of_dvd_mul_left hdiv
    obtain ⟨q0, hq0⟩ := hdvd
    have hlt1 : -(P.k : ℤ) < (j₁ : ℤ) - (j₂ : ℤ) := by omega
    have hlt2 : (j₁ : ℤ) - (j₂ : ℤ) < (P.k : ℤ) := by omega
    have hq0_zero : q0 = 0 := by nlinarith
    subst hq0_zero
    simp only [mul_zero] at hq0
    omega
  let y₁ : ℕ → ℂ := fun j ↦ -P.w * P.zeta ^ j
  let y₂ : ℕ → ℂ := fun j ↦ -P.w⁻¹ * P.zeta ^ j
  have hy₁_per : ∀ j : ℕ, y₁ (j + P.k) = y₁ j := fun j ↦ by
    simp only [y₁, pow_add, hzeta_k, mul_one]
  have hy₂_per : ∀ j : ℕ, y₂ (j + P.k) = y₂ j := fun j ↦ by
    simp only [y₂, pow_add, hzeta_k, mul_one]
  have hy₁_inj : Set.InjOn y₁ (Finset.Icc 1 P.k : Set ℕ) := fun j₁ hj₁ j₂ hj₂ h ↦
    hzeta_inj hj₁ hj₂ (mul_left_cancel₀ (neg_ne_zero.mpr hw_ne0) h)
  have hy₂_inj : Set.InjOn y₂ (Finset.Icc 1 P.k : Set ℕ) := fun j₁ hj₁ j₂ hj₂ h ↦
    hzeta_inj hj₁ hj₂ (mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hw_ne0)) h)
  have hy₁_root : ∀ j ∈ Finset.Icc 1 P.k, y₁ j ^ P.k = (-1 : ℂ) ^ P.k := fun j _ ↦ by
    simp only [y₁]
    rw [show -P.w * P.zeta ^ j = (-1 : ℂ) * P.w * P.zeta ^ j by ring, mul_pow, mul_pow,
      hw_k, ← pow_mul, mul_comm j P.k, pow_mul, hzeta_k, one_pow, mul_one, mul_one]
  have hy₂_root : ∀ j ∈ Finset.Icc 1 P.k, y₂ j ^ P.k = (-1 : ℂ) ^ P.k := fun j _ ↦ by
    simp only [y₂]
    rw [show -P.w⁻¹ * P.zeta ^ j = (-1 : ℂ) * P.w⁻¹ * P.zeta ^ j by ring, mul_pow, mul_pow,
      inv_pow, hw_k, inv_one, ← pow_mul, mul_comm j P.k, pow_mul, hzeta_k, one_pow, mul_one, mul_one]
  obtain ⟨C₁, t₁, hC₁, ht₁, hb₁⟩ := pochhammer_block_bound (N := P.k) (κ := 1) (κ' := 0)
    (by have := P.hk; omega) (Or.inl rfl) (Or.inl rfl) (by norm_num) y₁ hy₁_per hy₁_inj hy₁_root
  obtain ⟨C₂, t₂, hC₂, ht₂, hb₂⟩ := pochhammer_block_bound (N := P.k) (κ := 1) (κ' := 0)
    (by have := P.hk; omega) (Or.inl rfl) (Or.inl rfl) (by norm_num) y₂ hy₂_per hy₂_inj hy₂_root
  set C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  set t₀ : ℝ := min (min t₁ t₂) 1
  have ht₀_pos : 0 < t₀ := lt_min (lt_min ht₁ ht₂) one_pos
  have hpoch_block : ∀ {z : ℝ} (hz : 0 < z) (n : ℕ),
      let t : ℝ := 2 * π * z / (P.k : ℝ)
      qPochhammer (P.w * qf z) (qf z) n = blockProd y₁ 1 0 n t ∧
      qPochhammer (qf z / P.w) (qf z) n = blockProd y₂ 1 0 n t := by
    intro z hz n t
    have hq : qf z = P.zeta * cexp (-(t : ℂ)) := hqf_eq hz
    constructor
    · induction n with
      | zero => simp [qPochhammer, blockProd]
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [MockTheta.BaileyChain.qPochhammer_succ_right, ih]
        unfold blockProd
        rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
        congr 1
        rw [hq, mul_pow, ← Complex.exp_nat_mul]
        have hexp : cexp (-(t : ℂ)) * cexp ((n : ℂ) * -(t : ℂ)) =
            cexp (-((((1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        simp only [y₁]
        rw [← hexp, pow_succ']
        ring
    · induction n with
      | zero => simp [qPochhammer, blockProd]
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [MockTheta.BaileyChain.qPochhammer_succ_right, ih]
        unfold blockProd
        rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
        congr 1
        rw [hq, mul_pow, ← Complex.exp_nat_mul]
        have hexp : cexp (-(t : ℂ)) * cexp ((n : ℂ) * -(t : ℂ)) =
            cexp (-((((1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        simp only [y₂]
        rw [← hexp, pow_succ', div_eq_mul_inv]
        ring
  have htail_bound : ∀ {z : ℝ} (hz : 0 < z), 2 * π * z / (P.k : ℝ) ≤ t₀ →
      Summable (fun n : ℕ ↦
        qPochhammer (P.w * qf z) (qf z) n * qPochhammer (qf z / P.w) (qf z) n * qf z ^ (n + 1)) ∧
      ‖∑' m : ℕ,
        qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
          qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1)‖ ≤
        2 * C ^ 2 * (2 * π * z / (P.k : ℝ)) ^ 3 := by
    intro z hz ht_le
    set t : ℝ := 2 * π * z / (P.k : ℝ)
    have ht_pos : 0 < t := by positivity
    have ht1 : t ≤ t₁ := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : t ≤ t₂ := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht_one : t ≤ 1 := ht_le.trans (min_le_right _ _)
    have hq_norm : ‖qf z‖ = Real.exp (-t) := by
      rw [hqf_eq hz, norm_mul, hzeta_norm, one_mul, Complex.norm_exp]
      simp [t]
    have hall_bdd : ∀ n : ℕ,
        ‖qPochhammer (P.w * qf z) (qf z) n * qPochhammer (qf z / P.w) (qf z) n * qf z ^ (n + 1)‖ ≤
          C ^ 2 * (Real.exp (-t)) ^ n := by
      intro n
      rw [norm_mul, norm_mul, norm_pow, hq_norm, (hpoch_block hz n).1, (hpoch_block hz n).2]
      have h1 : ‖blockProd y₁ 1 0 n t‖ ≤ C := ((hb₁ t ht_pos ht1).1 n).trans (le_max_left _ _)
      have h2 : ‖blockProd y₂ 1 0 n t‖ ≤ C := ((hb₂ t ht_pos ht2).1 n).trans (le_max_right _ _)
      have h3 : Real.exp (-t) ^ (n + 1) ≤ Real.exp (-t) ^ n := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
      calc ‖blockProd y₁ 1 0 n t‖ * ‖blockProd y₂ 1 0 n t‖ * Real.exp (-t) ^ (n + 1)
          ≤ C * C * Real.exp (-t) ^ n := by gcongr
        _ = C ^ 2 * Real.exp (-t) ^ n := by ring
    have hsum_all : Summable (fun n : ℕ ↦
        qPochhammer (P.w * qf z) (qf z) n * qPochhammer (qf z / P.w) (qf z) n * qf z ^ (n + 1)) :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (C ^ 2))
        hall_bdd
    refine ⟨hsum_all, ?_⟩
    have htail_term : ∀ m : ℕ,
        ‖qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
          qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1)‖ ≤
          (C ^ 2 * t ^ 4) * (Real.exp (-t)) ^ m := by
      intro m
      rw [norm_mul, norm_mul, norm_pow, hq_norm,
        (hpoch_block hz (m + 2 * P.k)).1, (hpoch_block hz (m + 2 * P.k)).2]
      have h1 : ‖blockProd y₁ 1 0 (m + 2 * P.k) t‖ ≤ C * t ^ 2 :=
        ((hb₁ t ht_pos ht1).2.2 _ (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
      have h2 : ‖blockProd y₂ 1 0 (m + 2 * P.k) t‖ ≤ C * t ^ 2 :=
        ((hb₂ t ht_pos ht2).2.2 _ (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
      have h3 : Real.exp (-t) ^ (m + 2 * P.k + 1) ≤ Real.exp (-t) ^ m :=
        pow_le_pow_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)) (by omega)
      calc ‖blockProd y₁ 1 0 (m + 2 * P.k) t‖ * ‖blockProd y₂ 1 0 (m + 2 * P.k) t‖ *
            Real.exp (-t) ^ (m + 2 * P.k + 1)
          ≤ (C * t ^ 2) * (C * t ^ 2) * Real.exp (-t) ^ m := by gcongr
        _ = (C ^ 2 * t ^ 4) * Real.exp (-t) ^ m := by ring
    have hgeom : Summable (fun m : ℕ ↦ (C ^ 2 * t ^ 4) * (Real.exp (-t)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hsum_tail : Summable (fun m : ℕ ↦
        qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
          qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1)) :=
      (summable_nat_add_iff (2 * P.k)).mpr hsum_all
    have h1mexp : t / 2 ≤ 1 - Real.exp (-t) := by
      have hadd := Real.add_one_le_exp t
      have hinv : Real.exp (-t) ≤ (t + 1)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) hadd
      have h2 : t / 2 ≤ 1 - (t + 1)⁻¹ := by
        rw [← sub_nonneg]
        have hsub : 1 - (t + 1)⁻¹ - t / 2 = t * (1 - t) / (2 * (t + 1)) := by
          field_simp [(show t + 1 ≠ 0 by linarith)]; ring
        rw [hsub]; exact div_nonneg (mul_nonneg ht_pos.le (by linarith)) (by linarith)
      linarith
    calc ‖∑' m : ℕ,
          qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
            qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1)‖
        ≤ ∑' m : ℕ, ‖qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
            qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' m : ℕ, (C ^ 2 * t ^ 4) * (Real.exp (-t)) ^ m :=
          Summable.tsum_le_tsum htail_term hsum_tail.norm hgeom
      _ = (C ^ 2 * t ^ 4) / (1 - Real.exp (-t)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by linarith)), div_eq_mul_inv]
      _ ≤ (C ^ 2 * t ^ 4) / (t / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h1mexp
      _ = 2 * C ^ 2 * t ^ 3 := by field_simp [ht_pos.ne']
  have hvanish : ∀ n : ℕ, P.k ≤ n → qPochhammer (P.w * P.zeta) P.zeta n = 0 := by
    intro n hn
    let m : ℤ := (P.a * ((P.k / P.b : ℕ) : ℤ) * P.h' - 1) % (P.k : ℤ)
    have hm_nn : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast hk_pos.ne')
    have hm_lt : m < (P.k : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hk_pos)
    let j0 : ℕ := m.toNat
    have hj0_lt : j0 < P.k := by omega
    have hj0_cast : (j0 : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have hfactor0 : P.w * P.zeta * P.zeta ^ j0 = 1 := by
      simp only [FORParams.w, FORParams.u, FORParams.zeta, ee, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      have hkb : ((P.k / P.b : ℕ) : ℤ) * (P.b : ℤ) = (P.k : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel P.hbk
      have hcong : (P.k : ℤ) ∣ (P.a * ((P.k / P.b : ℕ) : ℤ) + P.h * ((j0 : ℤ) + 1)) := by
        have hm_mod : (P.k : ℤ) ∣ (m - (P.a * ((P.k / P.b : ℕ) : ℤ) * P.h' - 1)) := by
          have := Int.emod_add_mul_ediv (P.a * ((P.k / P.b : ℕ) : ℤ) * P.h' - 1) (P.k : ℤ)
          exact ⟨-((P.a * ((P.k / P.b : ℕ) : ℤ) * P.h' - 1) / (P.k : ℤ)), by linarith⟩
        obtain ⟨q1, hq1⟩ := hm_mod
        obtain ⟨q2, hq2⟩ := P.hhh'
        refine ⟨P.h * q1 + P.a * ((P.k / P.b : ℕ) : ℤ) * q2, ?_⟩
        rw [hj0_cast]
        linear_combination P.h * hq1 + P.a * ((P.k / P.b : ℕ) : ℤ) * hq2
      obtain ⟨r, hr⟩ := hcong
      have hexp_eq : 2 * π * I * (((P.a : ℝ) / (P.b : ℝ) : ℝ) : ℂ) +
          2 * π * I * ((P.h : ℂ) / (P.k : ℂ)) +
          (j0 : ℂ) * (2 * π * I * ((P.h : ℂ) / (P.k : ℂ))) = (r : ℂ) * (2 * π * I) := by
        have hkbC : ((P.k / P.b : ℕ) : ℂ) * (P.b : ℂ) = (P.k : ℂ) := by exact_mod_cast hkb
        have hrC : (P.a : ℂ) * ((P.k / P.b : ℕ) : ℂ) + (P.h : ℂ) * ((j0 : ℂ) + 1) =
            (P.k : ℂ) * (r : ℂ) := by
          have h1 := congrArg (Int.cast (R := ℂ)) hr
          push_cast at h1
          exact h1
        push_cast
        have hfrac : (P.a : ℂ) / (P.b : ℂ) + ((P.h : ℂ) / (P.k : ℂ)) * ((j0 : ℂ) + 1) = (r : ℂ) := by
          field_simp [hb_ne, hk_ne]
          linear_combination (P.b : ℂ) * hrC - (P.a : ℂ) * hkbC
        linear_combination (2 * π * I : ℂ) * hfrac
      rw [hexp_eq]
      exact Complex.exp_int_mul_two_pi_mul_I r
    rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
    exact ⟨j0, lt_of_lt_of_le hj0_lt hn, hfactor0⟩
  have hhead_eq : ∑ n ∈ Finset.range (2 * P.k),
      qPochhammer (P.w * P.zeta) P.zeta n * qPochhammer (P.zeta / P.w) P.zeta n *
        P.zeta ^ (n + 1) = forUFinite P.k P.w P.zeta := by
    unfold forUFinite
    rw [← Finset.sum_subset (Finset.range_mono (by omega : P.k ≤ 2 * P.k))]
    intro n hn hnot
    simp only [Finset.mem_range, not_lt] at hn hnot
    rw [hvanish n hnot, zero_mul, zero_mul]
  have hqf_lim : Tendsto qf (𝓝[>] (0 : ℝ)) (𝓝 P.zeta) := by
    have hcont : Tendsto (fun z : ℝ ↦ P.zeta * cexp (-((2 * π * z / (P.k : ℝ) : ℝ) : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 P.zeta) := by
      have h1 : Continuous (fun z : ℝ ↦ P.zeta * cexp (-((2 * π * z / (P.k : ℝ) : ℝ) : ℂ))) := by
        continuity
      simpa using h1.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hqf_eq hz).symm
  have hhead_lim : Tendsto (fun z : ℝ ↦
      ∑ n ∈ Finset.range (2 * P.k),
        qPochhammer (P.w * qf z) (qf z) n * qPochhammer (qf z / P.w) (qf z) n * qf z ^ (n + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (forUFinite P.k P.w P.zeta)) := by
    rw [← hhead_eq]
    have hsum_cont : Continuous (fun q : ℂ ↦ ∑ n ∈ Finset.range (2 * P.k),
        qPochhammer (P.w * q) q n * qPochhammer (q / P.w) q n * q ^ (n + 1)) := by
      unfold qPochhammer
      fun_prop
    exact (hsum_cont.continuousAt.tendsto).comp hqf_lim
  have htail_lim : Tendsto (fun z : ℝ ↦
      ∑' m : ℕ,
        qPochhammer (P.w * qf z) (qf z) (m + 2 * P.k) *
          qPochhammer (qf z / P.w) (qf z) (m + 2 * P.k) * qf z ^ (m + 2 * P.k + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hzero : Tendsto (fun z : ℝ ↦ 2 * C ^ 2 * (2 * π * z / (P.k : ℝ)) ^ 3)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Continuous (fun z : ℝ ↦ 2 * C ^ 2 * (2 * π * z / (P.k : ℝ)) ^ 3) := by continuity
      simpa using h1.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hzero
    have hz0_pos : 0 < t₀ * (P.k : ℝ) / (2 * π) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hz0_pos] with z hz
    have ht_le : 2 * π * z / (P.k : ℝ) ≤ t₀ := by
      rw [div_le_iff₀ hk_posR]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hz.2
      linarith
    exact (htail_bound hz.1 ht_le).2
  have hcomb := hhead_lim.add htail_lim
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  have hz0_pos : 0 < t₀ * (P.k : ℝ) / (2 * π) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hz0_pos] with z hz
  have ht_le : 2 * π * z / (P.k : ℝ) ≤ t₀ := by
    rw [div_le_iff₀ hk_posR]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hz.2
    linarith
  unfold forU
  exact (htail_bound hz.1 ht_le).1.sum_add_tsum_nat_add (2 * P.k)

private lemma real_not_lattice {x : ℝ} (τ : ℍ) (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    (x : ℂ) ∉ MockTheta.LerchSums.lattice (τ : ℂ) := by
  rintro ⟨m, n, hmn⟩
  have him := congrArg Complex.im hmn
  simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero] at him
  have hm0 : m = 0 := by
    rcases mul_eq_zero.mp him.symm with h | h
    · exact Int.cast_eq_zero.mp h
    · have hpos : (0 : ℝ) < (τ : ℂ).im := τ.im_pos
      linarith
  subst hm0
  have hre := congrArg Complex.re hmn
  simp only [Complex.ofReal_re, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
  exact hx n hre

set_option maxHeartbeats 800000 in
private lemma theorem12_part2_pointwise (P : FORParams) {z : ℝ} (hz : 0 < z)
    (hz_le : z ≤ 1 / (P.k : ℝ))
    (hu_not_int : ∀ n : ℤ, P.u ≠ (n : ℝ))
    (huh'_not_int : ∀ n : ℤ, P.u * (P.h' : ℝ) ≠ (n : ℝ)) :
    let q : ℂ := ee (P.Z hz : ℂ)
    let phase : ℂ := cexp (-2 * π * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2)
    let x_uh' : ℝ := -(P.u * (P.h' : ℝ))
    let K_G : ℝ := 20 + 8 * ‖1 - ee (x_uh' : ℂ)‖ * 21 + 192
    let K_tot : ℝ := (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * K_G +
      4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ))
    ‖rankR P.w q - phase * crankC P.w q + (1 - P.w) * (1 - P.w⁻¹) * forU P.w q‖ ≤
      K_tot * (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := by
  intro q phase x_uh' K_G K_tot
  have hk_pos : 0 < P.k := by have := P.hk; omega
  have hk_posR : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr hk_pos
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hw_ne0 : P.w ≠ 0 := Complex.exp_ne_zero _
  have hw_norm : ‖P.w‖ = 1 := by
    simp only [FORParams.w, ee, Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  have hx_not_int : ∀ n : ℤ, x_uh' ≠ (n : ℝ) := fun n hn ↦
    huh'_not_int (-n) (by push_cast; simp only [x_uh'] at hn; linarith)
  have h1_sub_ee_x_ne : 1 - ee (x_uh' : ℂ) ≠ 0 := by
    intro h0
    unfold ee at h0
    have h1 : cexp (2 * π * I * (x_uh' : ℂ)) = 1 := by linear_combination -h0
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hxC : (x_uh' : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi_ne (by linear_combination hn)
    exact hx_not_int n (by exact_mod_cast hxC)
  have h1_sub_ee_uh'_ne : 1 - ee ((P.u * (P.h' : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    unfold ee at h0
    have h1 : cexp (2 * π * I * ((P.u * (P.h' : ℝ) : ℝ) : ℂ)) = 1 := by linear_combination -h0
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hxC : ((P.u * (P.h' : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ h2pi_ne (by linear_combination hn)
    exact huh'_not_int n (by exact_mod_cast hxC)
  have hphase_norm : ‖phase‖ = 1 := by
    simp only [phase, Complex.norm_exp]
    have hmul : -2 * (π : ℂ) * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2 =
        ((-2 * π * (P.k : ℝ) * (P.a : ℝ) ^ 2 * (P.h' : ℝ) / (P.b : ℝ) ^ 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  set Z : ℂ := (P.Z hz : ℂ)
  set Z' : ℂ := (P.Z' hz : ℂ)
  set q1 : ℂ := ee Z'
  set v : ℂ := etaMultiplier P.gamma Z'
  set u : ℂ := (P.u : ℂ)
  set uh' : ℂ := u * (P.h' : ℂ)
  set Y : ℝ := Z'.im
  have hZ_im : Z.im = z / (P.k : ℝ) := by
    simp only [Z, FORParams.Z]
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp
  have hY_eq : Y = 1 / ((P.k : ℝ) * z) := by
    simp only [Y, Z', FORParams.Z']
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    field_simp [hk_posR.ne', hz.ne']
  have hY_ge1 : 1 ≤ Y := by
    rw [hY_eq, one_le_div (by positivity)]
    have := (le_div_iff₀ hk_posR).mp hz_le
    linarith
  have hZ_im_pos : 0 < Z.im := (P.Z hz).im_pos
  have hZ'_im_pos : 0 < Z'.im := (P.Z' hz).im_pos
  have hq_norm_eq : ‖q‖ = Real.exp (-2 * π * Z.im) := by
    simp only [q, Z, ee, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hq_pos : 0 < ‖q‖ := by rw [hq_norm_eq]; exact Real.exp_pos _
  have hq_lt1 : ‖q‖ < 1 := by
    rw [hq_norm_eq, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hq1_norm_eq : ‖q1‖ = Real.exp (-2 * π * Y) := by
    simp only [q1, ee, Complex.norm_exp]; congr 1; simp [Y, Complex.mul_re, Complex.mul_im]
  have hq1_le : ‖q1‖ ≤ Real.exp (-π * Y / 4) := by
    rw [hq1_norm_eq]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hY_ge1])
  have hq1_small : ‖q1‖ ≤ 1 / 100 := by
    rw [hq1_norm_eq]
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have h1 : Real.exp (-2 * π * Y) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-6 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]; linarith
    exact h1.trans h2
  have hP_ne : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq_lt1
  have hw_not_qpow : ∀ m : ℤ, P.w ≠ q ^ m := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [zpow_zero] at hm
      have h1 : cexp (2 * π * I * (P.u : ℂ)) = 1 := hm
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have huC : (P.u : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi_ne (by linear_combination hn)
      exact hu_not_int n (by exact_mod_cast huC)
    · have hnorm : (1 : ℝ) = ‖q‖ ^ m := by rw [← hw_norm, hm, norm_zpow]
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hm' : 0 < (-m).toNat := by omega
        have hlt1 : ‖q‖ ^ (-m).toNat < 1 := pow_lt_one₀ hq_pos.le hq_lt1 hm'.ne'
        have hinv : ‖q‖ ^ m = (‖q‖ ^ (-m).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), _root_.zpow_neg, inv_inv]
        rw [hinv] at hnorm
        have : ‖q‖ ^ (-m).toNat = 1 := inv_eq_one.mp hnorm.symm
        linarith
      · have hm' : 0 < m.toNat := by omega
        have hlt1 : ‖q‖ ^ m.toNat < 1 := pow_lt_one₀ hq_pos.le hq_lt1 hm'.ne'
        have hcast : ‖q‖ ^ m = ‖q‖ ^ m.toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hcast] at hnorm; linarith
  -- Step 1: Choi's identity gives `rankR + (1-w)(1-w⁻¹) forU = M - N`
  have hchoi := (choi_alphabeta_one_proved hq_pos hq_lt1 hw_ne0 hw_not_qpow).1
  have hU_rel : (∑' n : ℕ, q ^ (n + 1) * qPochhammer P.w⁻¹ q (n + 1) * qPochhammer P.w q (n + 1)) =
      (1 - P.w) * (1 - P.w⁻¹) * forU P.w q := by
    unfold forU
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [MockTheta.BaileyChain.qPochhammer_succ_left P.w⁻¹ q n,
      MockTheta.BaileyChain.qPochhammer_succ_left P.w q n, show P.w⁻¹ * q = q / P.w by
        rw [div_eq_inv_mul]]
    ring
  have hneg_u_not_lat : (-u) ∉ MockTheta.LerchSums.lattice Z := by
    have : -u = ((-P.u : ℝ) : ℂ) := by simp [u]
    rw [this]
    exact real_not_lattice (P.Z hz) fun n hn ↦ hu_not_int (-n) (by push_cast; linarith)
  have hth_neZ : jacobiTheta (-u) Z ≠ 0 := fun h ↦
    hneg_u_not_lat ((MockTheta.LerchSums.jacobiTheta_eq_zero_iff (-u) Z hZ_im_pos).mp h)
  have hlerch_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * P.w ^ (-n) / (1 - P.w * q ^ n)) =
      cexp (-π * I * u) * (jacobiTheta (-u) Z * MockTheta.LerchSums.lerchMu u (-u) Z) := by
    have h1 : MockTheta.LerchSums.lerchSeries u (-u) Z =
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * P.w ^ (-n) / (1 - P.w * q ^ n) := by
      unfold MockTheta.LerchSums.lerchSeries
      refine tsum_congr fun n ↦ ?_
      exact lerchTerm_eq_qform u Z n
    rw [← h1]
    unfold MockTheta.LerchSums.lerchMu
    have hexp_cancel : cexp (-π * I * u) * cexp (π * I * u) = 1 := by
      rw [← Complex.exp_add, show -π * I * u + π * I * u = 0 by ring, Complex.exp_zero]
    rw [← mul_assoc (jacobiTheta (-u) Z), mul_comm (jacobiTheta (-u) Z),
      div_mul_cancel₀ _ hth_neZ, ← mul_assoc, hexp_cancel, one_mul]
  have hsplit_MN : rankR P.w q + (1 - P.w) * (1 - P.w⁻¹) * forU P.w q =
      (1 - P.w) * cexp (-π * I * u) / qPochhammerInf q q * muHat u (-u) Z -
      (1 - P.w) * cexp (-π * I * u) / qPochhammerInf q q * (I / 2) *
        jacobiTheta (-u) Z * correctionR (2 * u) Z := by
    have hrank_eq : rankR P.w q =
        ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (P.w * q) q n * qPochhammer (q / P.w) q n) := rfl
    rw [← hrank_eq, hU_rel, hlerch_eq] at hchoi
    have hdiv_P : rankR P.w q + (1 - P.w) * (1 - P.w⁻¹) * forU P.w q =
        ((1 - P.w) * (cexp (-π * I * u) * (jacobiTheta (-u) Z * MockTheta.LerchSums.lerchMu u (-u) Z))) /
          qPochhammerInf q q :=
      (eq_div_iff hP_ne).mpr (by rw [mul_comm]; exact hchoi)
    have hmu_eq : jacobiTheta (-u) Z * MockTheta.LerchSums.lerchMu u (-u) Z =
        muHat u (-u) Z - (I / 2) * jacobiTheta (-u) Z * correctionR (2 * u) Z := by
      unfold muHat MockTheta.LerchSums.muTilde
      rw [show u - (-u) = 2 * u by ring]
      ring
    rw [hdiv_P, hmu_eq]; ring
  -- Step 2: `gamma_transform` and cusp bounds at `Z'`
  have hgt := gamma_transform P hz
  have hgt1 := hgt.1
  have hgt2 := hgt.2.1
  have hgt4 := hgt.2.2.2.1
  have hgt5 := hgt.2.2.2.2.1
  have hgt6 := hgt.2.2.2.2.2
  have hcb := theta_eta_cusp_bounds (τ := P.Z' hz) hY_ge1 x_uh'
  have hcb_pos := theta_eta_cusp_bounds (τ := P.Z' hz) hY_ge1 (P.u * (P.h' : ℝ))
  obtain ⟨δ, hδ_le, hth_eta_eq, hth_lower⟩ := hcb.2.2 hx_not_int
  have hv_norm : ‖v‖ = 1 := norm_etaMultiplier_eq_one P.gamma hZ'_im_pos
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hIz_ne : I / (z : ℂ) ≠ 0 := div_ne_zero I_ne_zero hz_ne
  have hsqIz_ne : sqrtBranch (I / (z : ℂ)) ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero hIz_ne
  have hsqIz_norm : ‖sqrtBranch (I / (z : ℂ))‖ = z ^ (-(1 / 2 : ℝ)) := by
    have hsq : ‖sqrtBranch (I / (z : ℂ))‖ ^ 2 = z⁻¹ := by
      rw [← norm_pow, MockTheta.LerchSums.sqrtBranch_sq, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg hz.le, one_div]
    have h1 : ‖sqrtBranch (I / (z : ℂ))‖ = Real.sqrt (z⁻¹) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [h1, Real.sqrt_eq_rpow, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
  have heps_norm : ‖P.eps‖ = 1 := by
    simp only [FORParams.eps, norm_zpow, norm_neg, norm_one, _root_.one_zpow]
  have heps_sq : P.eps ^ 2 = 1 := by
    simp only [FORParams.eps]
    rw [← zpow_natCast ((-1 : ℂ) ^ P.s) 2, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
    norm_num
  have hexp_im_norm : ∀ r0 : ℝ, ‖cexp ((r0 : ℂ) * I)‖ = 1 := fun r0 ↦ by
    rw [Complex.norm_exp]; simp
  have hP_eta_eq : qPochhammerInf q q = ee (-Z / 24) * LerchSums.eta Z := by
    have heta_eq : LerchSums.eta Z = cexp (2 * π * I * Z / 24) * qPochhammerInf q q := by
      unfold LerchSums.eta qPochhammerInf
      congr 1; refine tprod_congr fun n ↦ ?_; simp only [q, Z, ee]; rw [pow_succ']
    rw [heta_eq, ← mul_assoc]
    unfold ee
    rw [← Complex.exp_add, show 2 * π * I * (-Z / 24) + 2 * π * I * Z / 24 = 0 by ring,
      Complex.exp_zero, one_mul]
  have hee_negZ_ge1 : 1 ≤ ‖ee (-Z / 24)‖ := by
    simp only [ee, Complex.norm_exp]
    have hre : (2 * (π : ℂ) * I * (-Z / 24)).re = π * Z.im / 12 := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]; exact Real.one_le_exp (by positivity)
  have hee_posZ_le1 : ‖ee (Z / 24)‖ ≤ 1 := by
    simp only [ee, Complex.norm_exp]
    have hre : (2 * (π : ℂ) * I * (Z / 24)).re = -(π * Z.im / 12) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hZ_im_pos])
  have hP_lower : (1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 12) ≤ ‖qPochhammerInf q q‖ := by
    rw [hP_eta_eq, norm_mul, hgt2, norm_mul, norm_mul, hv_norm, one_mul, hsqIz_norm]
    have h1 : (1 / 2 : ℝ) * Real.exp (-π * Y / 12) ≤ ‖LerchSums.eta Z'‖ := hcb.2.1.1
    calc (1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 12)
        = 1 * (z ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * Real.exp (-π * Y / 12))) := by ring
      _ ≤ ‖ee (-Z / 24)‖ * (z ^ (-(1 / 2 : ℝ)) * ‖LerchSums.eta Z'‖) := by gcongr
  have hth_Z_upper : ‖jacobiTheta (-u) Z‖ ≤ 4 * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 4) := by
    rw [hgt1, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hv_norm, one_pow, one_mul,
      hsqIz_norm, heps_norm, mul_one]
    have hexp_n : ‖cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ))‖ = 1 := by
      have : π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ) =
          ((π * (P.k : ℝ) * P.u ^ 2 * (P.h' : ℝ) : ℝ) : ℂ) * I := by
        simp only [u]; push_cast; ring
      rw [this]; exact hexp_im_norm _
    rw [hexp_n, mul_one]
    have h1 : ‖jacobiTheta uh' Z'‖ ≤ 4 * Real.exp (-π * Y / 4) := by
      have : uh' = ((P.u * (P.h' : ℝ) : ℝ) : ℂ) := by simp [uh', u]
      rw [this]; exact hcb_pos.1
    calc z ^ (-(1 / 2 : ℝ)) * ‖jacobiTheta uh' Z'‖
        ≤ z ^ (-(1 / 2 : ℝ)) * (4 * Real.exp (-π * Y / 4)) := by gcongr
      _ = 4 * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 4) := by ring
  -- Step 3: Bound `‖N‖`
  set M : ℂ := (1 - P.w) * cexp (-π * I * u) / qPochhammerInf q q * muHat u (-u) Z
  set N : ℂ := (1 - P.w) * cexp (-π * I * u) / qPochhammerInf q q * (I / 2) *
      jacobiTheta (-u) Z * correctionR (2 * u) Z
  have hN_bound : ‖N‖ ≤ 4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ)) *
      (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := by
    have hexp_u : ‖cexp (-π * I * u)‖ = 1 := by
      have : -π * I * u = ((-π * P.u : ℝ) : ℂ) * I := by simp only [u]; push_cast; ring
      rw [this]; exact hexp_im_norm _
    have hR_le : ‖correctionR (2 * u) Z‖ ≤ (2 + Real.sqrt (P.k : ℝ)) * z ^ (-(1 / 2 : ℝ)) := by
      have h1 := correctionR_real_bound (2 * P.u) (P.Z hz)
      have h2u : ((2 * P.u : ℝ) : ℂ) = 2 * u := by simp [u]
      rw [h2u] at h1
      have hz_le1 : z ≤ 1 :=
        hz_le.trans (div_le_one_of_le₀ (by exact_mod_cast (by have := P.hk; omega : 1 ≤ P.k)) hk_posR.le)
      have hz_rpow_ge1 : (1 : ℝ) ≤ z ^ (-(1 / 2 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_ge hz hz_le1 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
        simpa using this
      have hZ_rpow : Z.im ^ (-(1 / 2 : ℝ)) = Real.sqrt (P.k : ℝ) * z ^ (-(1 / 2 : ℝ)) := by
        rw [hZ_im, Real.div_rpow hz.le hk_posR.le, Real.rpow_neg hk_posR.le,
          div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_comm]
      rw [hZ_rpow] at h1
      nlinarith
    have hden_pos : 0 < (1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 12) := by positivity
    have hexp_diff : Real.exp (-π * Y / 4) / Real.exp (-π * Y / 12) =
        Real.exp (-(π / (6 * (P.k : ℝ))) / z) := by
      rw [← Real.exp_sub, hY_eq]; congr 1; field_simp [hk_posR.ne', hz.ne']; ring
    calc ‖N‖ = ‖1 - P.w‖ * 1 / ‖qPochhammerInf q q‖ * (1 / 2) *
          ‖jacobiTheta (-u) Z‖ * ‖correctionR (2 * u) Z‖ := by
            simp only [N, norm_mul, norm_div, hexp_u, Complex.norm_I, Complex.norm_ofNat]
      _ ≤ ‖1 - P.w‖ * 1 / ((1 / 2 : ℝ) * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 12)) * (1 / 2) *
          (4 * z ^ (-(1 / 2 : ℝ)) * Real.exp (-π * Y / 4)) *
          ((2 + Real.sqrt (P.k : ℝ)) * z ^ (-(1 / 2 : ℝ))) := by
            gcongr
      _ = 4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ)) *
          (z ^ (-(1 / 2 : ℝ)) * (Real.exp (-π * Y / 4) / Real.exp (-π * Y / 12))) := by
            have hz_rpow_ne : z ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
            field_simp [hz_rpow_ne, (Real.exp_pos _).ne']
      _ = 4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ)) *
          (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := by rw [hexp_diff]
  -- Step 4: `M = phase * crankC P.w q * G`
  set G : ℂ := -I * muHat uh' (-uh') Z' * jacobiTheta (-uh') Z' / LerchSums.eta Z' ^ 3
  have hphase_eq : phase = cexp (-2 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) := by
    simp only [phase, u, FORParams.u]; congr 1; push_cast; ring
  have hetaZ'_ne : LerchSums.eta Z' ≠ 0 := MockTheta.LerchSums.eta_ne_zero Z' hZ'_im_pos
  have hth_uh'_ne : jacobiTheta (-uh') Z' ≠ 0 := by
    have hnot : (-uh') ∉ MockTheta.LerchSums.lattice Z' := by
      have : -uh' = (x_uh' : ℂ) := by simp [x_uh', uh', u]
      rw [this]; exact real_not_lattice (P.Z' hz) hx_not_int
    exact fun h ↦ hnot ((MockTheta.LerchSums.jacobiTheta_eq_zero_iff (-uh') Z' hZ'_im_pos).mp h)
  have hM_eq : M = phase * crankC P.w q * G := by
    have h1_P : (qPochhammerInf q q)⁻¹ = ee (Z / 24) / LerchSums.eta Z := by
      have h1 : ee (-Z / 24) * ee (Z / 24) = 1 := by
        simp only [ee, ← Complex.exp_add]
        rw [show 2 * π * I * (-Z / 24) + 2 * π * I * (Z / 24) = 0 by ring, Complex.exp_zero]
      rw [hP_eta_eq, mul_inv, inv_eq_of_mul_eq_one_right h1, ← div_eq_mul_inv]
    have hM1 : M = (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) *
        (-(I / (z : ℂ)) * P.eps * cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) *
          muHat uh' (-uh') Z') / (v * sqrtBranch (I / (z : ℂ)) * LerchSums.eta Z') := by
      dsimp only [M]
      rw [div_eq_mul_inv ((1 - P.w) * cexp (-π * I * u)), h1_P, hgt4, hgt2]
      ring
    have hC1 : crankC P.w q = -I * (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) *
        (v * sqrtBranch (I / (z : ℂ)) * LerchSums.eta Z') ^ 2 /
        (v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
          cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta (-uh') Z') := by
      rw [hgt5, hgt2, hgt6]
    have hsq2 : sqrtBranch (I / (z : ℂ)) ^ 2 = I / (z : ℂ) := MockTheta.LerchSums.sqrtBranch_sq _
    have hexp_comb : cexp (-3 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) =
        cexp (-2 * π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) /
          cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hexp_ne : cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have heps_ne : P.eps ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at heps_sq; norm_num at heps_sq
    have hIz_sq : -(I / (z : ℂ)) = -(sqrtBranch (I / (z : ℂ)) ^ 2) := congrArg Neg.neg hsq2.symm
    rw [hM1, hIz_sq, hexp_comb, hC1, hphase_eq]
    dsimp only [G]
    field_simp [hv_ne, hsqIz_ne, hetaZ'_ne, heps_ne, hexp_ne, hth_uh'_ne]
    rw [heps_sq, I_sq]
    ring
  -- Step 5: Bound `‖G - 1‖ ≤ K_G * exp (-π * Y / 4)`
  have hx_cast : (x_uh' : ℂ) = -uh' := by simp [x_uh', uh', u]
  have hG_bound : ‖G - 1‖ ≤ K_G * Real.exp (-π * Y / 4) := by
    set A' : ℂ := cexp (π * I * uh') * MockTheta.LerchSums.lerchSeries uh' (-uh') Z'
    have hmuHat_split : muHat uh' (-uh') Z' =
        A' + (I / 2) * jacobiTheta (-uh') Z' * correctionR (2 * uh') Z' := by
      unfold muHat MockTheta.LerchSums.muTilde MockTheta.LerchSums.lerchMu
      dsimp only [A']
      rw [show uh' - (-uh') = 2 * uh' by ring]
      field_simp [hth_uh'_ne]
    have hG_split : G = -I * A' * (jacobiTheta (-uh') Z' / LerchSums.eta Z' ^ 3) +
        (1 / 2 : ℂ) * (jacobiTheta (-uh') Z' ^ 2 / LerchSums.eta Z' ^ 3) * correctionR (2 * uh') Z' := by
      dsimp only [G]
      rw [hmuHat_split]
      have hI2 : (-I) * (I / 2) = 1 / 2 := by linear_combination -((1 / 2 : ℂ) * I_sq)
      linear_combination
        (jacobiTheta (-uh') Z' ^ 2 / LerchSums.eta Z' ^ 3 * correctionR (2 * uh') Z') * hI2
    rw [hx_cast, show -π * I * (-uh') = π * I * uh' by ring] at hth_eta_eq
    set E_A : ℂ := A' - cexp (π * I * uh') / (1 - ee uh')
    have hEA_le : ‖E_A‖ ≤ 8 * ‖q1‖ := by
      have huh'_cast : ((P.u * (P.h' : ℝ) : ℝ) : ℂ) = uh' := by simp [uh', u]
      have htl := lerchSeries_tail_bound (x := P.u * (P.h' : ℝ)) (τ := Z') hY_ge1 huh'_not_int
      rw [huh'_cast] at htl
      have hEA_eq : E_A = cexp (π * I * uh') *
          (MockTheta.LerchSums.lerchSeries uh' (-uh') Z' - 1 / (1 - ee uh')) := by
        dsimp only [E_A, A']; ring
      have hexp_uh' : ‖cexp (π * I * uh')‖ = 1 := by
        have : π * I * uh' = ((π * P.u * (P.h' : ℝ) : ℝ) : ℂ) * I := by
          simp only [uh', u]; push_cast; ring
        rw [this]; exact hexp_im_norm _
      rw [hEA_eq, norm_mul, hexp_uh', one_mul]
      exact htl
    have hlead_one : -I * (cexp (π * I * uh') / (1 - ee uh')) *
        (-I * cexp (π * I * uh') * (1 - ee (-uh'))) = 1 := by
      have hprod_e : cexp (π * I * uh') * cexp (π * I * uh') = ee uh' := by
        rw [ee, ← Complex.exp_add]; congr 1; ring
      have hprod_ee : ee uh' * ee (-uh') = 1 := by
        simp only [ee, ← Complex.exp_add]
        rw [show 2 * π * I * uh' + 2 * π * I * -uh' = 0 by ring, Complex.exp_zero]
      have h1ne : 1 - ee uh' ≠ 0 := by
        have : ((P.u * (P.h' : ℝ) : ℝ) : ℂ) = uh' := by simp [uh', u]
        rwa [← this]
      have hI2 : (-I) * (-I) = -1 := by linear_combination I_sq
      have hnum : -I * cexp (π * I * uh') * (-I * cexp (π * I * uh') * (1 - ee (-uh'))) =
          1 - ee uh' := by
        calc -I * cexp (π * I * uh') * (-I * cexp (π * I * uh') * (1 - ee (-uh')))
            = ((-I) * (-I)) * (cexp (π * I * uh') * cexp (π * I * uh')) * (1 - ee (-uh')) := by ring
          _ = -1 * ee uh' * (1 - ee (-uh')) := by rw [hI2, hprod_e]
          _ = -ee uh' + ee uh' * ee (-uh') := by ring
          _ = 1 - ee uh' := by rw [hprod_ee]; ring
      rw [mul_div_assoc', div_mul_eq_mul_div, hnum, div_self h1ne]
    have hA_term : -I * A' * (jacobiTheta (-uh') Z' / LerchSums.eta Z' ^ 3) - 1 =
        δ + (-I * E_A) * (-I * cexp (π * I * uh') * (1 - ee (-uh')) * (1 + δ)) := by
      have hA_eq : A' = cexp (π * I * uh') / (1 - ee uh') + E_A := by dsimp only [E_A]; ring
      rw [hA_eq, hth_eta_eq]
      linear_combination (1 + δ) * hlead_one
    have hEA_term_le : ‖(-I * E_A) * (-I * cexp (π * I * uh') * (1 - ee (-uh')) * (1 + δ))‖ ≤
        (8 * ‖1 - ee (x_uh' : ℂ)‖ * 21) * Real.exp (-π * Y / 4) := by
      have hexp_uh' : ‖cexp (π * I * uh')‖ = 1 := by
        have : π * I * uh' = ((π * P.u * (P.h' : ℝ) : ℝ) : ℂ) * I := by
          simp only [uh', u]; push_cast; ring
        rw [this]; exact hexp_im_norm _
      have h1d : ‖1 + δ‖ ≤ 21 := by
        have h1 : ‖1 + δ‖ ≤ ‖(1 : ℂ)‖ + ‖δ‖ := norm_add_le _ _
        rw [norm_one] at h1
        linarith [hδ_le, hq1_small]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        one_mul, one_mul, hexp_uh', one_mul, ← hx_cast]
      calc ‖E_A‖ * (‖1 - ee (x_uh' : ℂ)‖ * ‖1 + δ‖)
          ≤ (8 * ‖q1‖) * (‖1 - ee (x_uh' : ℂ)‖ * 21) := by gcongr
        _ = (8 * ‖1 - ee (x_uh' : ℂ)‖ * 21) * ‖q1‖ := by ring
        _ ≤ (8 * ‖1 - ee (x_uh' : ℂ)‖ * 21) * Real.exp (-π * Y / 4) := by gcongr
    have hR_term_le : ‖(1 / 2 : ℂ) * (jacobiTheta (-uh') Z' ^ 2 / LerchSums.eta Z' ^ 3) *
        correctionR (2 * uh') Z'‖ ≤ 192 * Real.exp (-π * Y / 4) := by
      have hR_Z' : ‖correctionR (2 * uh') Z'‖ ≤ 3 := by
        have h1 := correctionR_real_bound (2 * (P.u * (P.h' : ℝ))) (P.Z' hz)
        have h2u : ((2 * (P.u * (P.h' : ℝ)) : ℝ) : ℂ) = 2 * uh' := by
          simp [uh', u]
        rw [h2u] at h1
        have hY_rpow : Y ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (lt_of_lt_of_le one_pos hY_ge1).le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hY_ge1 (by norm_num))
        linarith
      have hth_u : ‖jacobiTheta (-uh') Z'‖ ≤ 4 * Real.exp (-π * Y / 4) := by
        rw [← hx_cast]; exact hcb.1
      have heta_l : (1 / 2 : ℝ) * Real.exp (-π * Y / 12) ≤ ‖LerchSums.eta Z'‖ := hcb.2.1.1
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      simp only [norm_mul, norm_div, norm_pow, hhalf]
      calc (1 / 2 : ℝ) * (‖jacobiTheta (-uh') Z'‖ ^ 2 / ‖LerchSums.eta Z'‖ ^ 3) *
            ‖correctionR (2 * uh') Z'‖
          ≤ (1 / 2 : ℝ) * ((4 * Real.exp (-π * Y / 4)) ^ 2 /
              ((1 / 2 : ℝ) * Real.exp (-π * Y / 12)) ^ 3) * 3 := by
            gcongr
        _ = 192 * Real.exp (-π * Y / 4) := by
            have hexp2 : Real.exp (-π * Y / 4) ^ 2 / Real.exp (-π * Y / 12) ^ 3 =
                Real.exp (-π * Y / 4) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
              congr 1; push_cast; ring
            calc (1 / 2 : ℝ) * ((4 * Real.exp (-π * Y / 4)) ^ 2 /
                  ((1 / 2 : ℝ) * Real.exp (-π * Y / 12)) ^ 3) * 3
                = 192 * (Real.exp (-π * Y / 4) ^ 2 / Real.exp (-π * Y / 12) ^ 3) := by ring
              _ = 192 * Real.exp (-π * Y / 4) := by rw [hexp2]
    rw [hG_split, add_sub_right_comm, hA_term]
    have htri1 := norm_add_le
      (δ + (-I * E_A) * (-I * cexp (π * I * uh') * (1 - ee (-uh')) * (1 + δ)))
      ((1 / 2 : ℂ) * (jacobiTheta (-uh') Z' ^ 2 / LerchSums.eta Z' ^ 3) * correctionR (2 * uh') Z')
    have htri2 := norm_add_le δ ((-I * E_A) * (-I * cexp (π * I * uh') * (1 - ee (-uh')) * (1 + δ)))
    have hδ_exp : ‖δ‖ ≤ 20 * Real.exp (-π * Y / 4) :=
      hδ_le.trans (mul_le_mul_of_nonneg_left hq1_le (by norm_num))
    have hKG_eq : 20 * Real.exp (-π * Y / 4) +
        (8 * ‖1 - ee (x_uh' : ℂ)‖ * 21) * Real.exp (-π * Y / 4) +
        192 * Real.exp (-π * Y / 4) = K_G * Real.exp (-π * Y / 4) := by
      simp only [K_G]; ring
    linarith
  -- Step 6: Bound `‖crankC P.w q‖`
  have hC_bound : ‖crankC P.w q‖ ≤
      (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * z ^ (-(1 / 2 : ℝ)) * Real.exp (π * Y / 12) := by
    rw [hgt5, hgt2, hgt6]
    have hexp_u : ‖cexp (-π * I * u)‖ = 1 := by
      have : -π * I * u = ((-π * P.u : ℝ) : ℂ) * I := by simp only [u]; push_cast; ring
      rw [this]; exact hexp_im_norm _
    have hexp_kh : ‖cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ))‖ = 1 := by
      have : π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ) =
          ((π * (P.k : ℝ) * P.u ^ 2 * (P.h' : ℝ) : ℝ) : ℂ) * I := by
        simp only [u]; push_cast; ring
      rw [this]; exact hexp_im_norm _
    have hth_low : (1 / 8 : ℝ) * ‖1 - ee (x_uh' : ℂ)‖ * Real.exp (-π * Y / 4) ≤
        ‖jacobiTheta (-uh') Z'‖ := by
      rw [← hx_cast]; exact hth_lower
    have heta_up : ‖LerchSums.eta Z'‖ ≤ 2 * Real.exp (-π * Y / 12) := hcb.2.1.2
    have h1ex_pos : 0 < ‖1 - ee (x_uh' : ℂ)‖ := norm_pos_iff.mpr h1_sub_ee_x_ne
    have hnorm_C : ‖-I * (1 - P.w) * cexp (-π * I * u) * ee (Z / 24) *
          (v * sqrtBranch (I / (z : ℂ)) * LerchSums.eta Z') ^ 2 /
          (v ^ 3 * sqrtBranch (I / (z : ℂ)) * P.eps *
            cexp (π * I * (P.k : ℂ) * u ^ 2 * (P.h' : ℂ)) * jacobiTheta (-uh') Z')‖ =
        ‖1 - P.w‖ * ‖ee (Z / 24)‖ * z ^ (-(1 / 2 : ℝ)) * ‖LerchSums.eta Z'‖ ^ 2 /
          ‖jacobiTheta (-uh') Z'‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        hexp_u, mul_one, norm_pow, norm_mul, norm_mul, hv_norm, one_mul, hsqIz_norm,
        norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hv_norm, one_pow, one_mul,
        hsqIz_norm, heps_norm, mul_one, hexp_kh, mul_one]
      have hz_rpow_ne : z ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
      field_simp [hz_rpow_ne]
    rw [hnorm_C]
    calc ‖1 - P.w‖ * ‖ee (Z / 24)‖ * z ^ (-(1 / 2 : ℝ)) * ‖LerchSums.eta Z'‖ ^ 2 /
          ‖jacobiTheta (-uh') Z'‖
        ≤ ‖1 - P.w‖ * 1 * z ^ (-(1 / 2 : ℝ)) * (2 * Real.exp (-π * Y / 12)) ^ 2 /
          ((1 / 8 : ℝ) * ‖1 - ee (x_uh' : ℂ)‖ * Real.exp (-π * Y / 4)) := by
          gcongr
      _ = (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * z ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-π * Y / 12) ^ 2 / Real.exp (-π * Y / 4)) := by
          field_simp [h1ex_pos.ne', (Real.exp_pos _).ne']; ring
      _ = (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * z ^ (-(1 / 2 : ℝ)) *
          Real.exp (π * Y / 12) := by
          congr 1
          rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
  -- Step 7: Combine `phase * crankC * (G - 1) - N`
  have hcomb_eq : rankR P.w q - phase * crankC P.w q + (1 - P.w) * (1 - P.w⁻¹) * forU P.w q =
      phase * crankC P.w q * (G - 1) - N := by
    linear_combination hsplit_MN + hM_eq
  rw [hcomb_eq]
  have hexp_final : Real.exp (π * Y / 12) * Real.exp (-π * Y / 4) =
      Real.exp (-(π / (6 * (P.k : ℝ))) / z) := by
    rw [← Real.exp_add, hY_eq]; congr 1; field_simp [hk_posR.ne', hz.ne']; ring
  have h1 : ‖phase * crankC P.w q * (G - 1)‖ ≤
      (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * K_G *
        (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := by
    rw [norm_mul, norm_mul, hphase_norm, one_mul]
    calc ‖crankC P.w q‖ * ‖G - 1‖
        ≤ ((32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * z ^ (-(1 / 2 : ℝ)) *
            Real.exp (π * Y / 12)) * (K_G * Real.exp (-π * Y / 4)) := by gcongr
      _ = (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * K_G *
          (z ^ (-(1 / 2 : ℝ)) * (Real.exp (π * Y / 12) * Real.exp (-π * Y / 4))) := by ring
      _ = _ := by rw [hexp_final]
  calc ‖phase * crankC P.w q * (G - 1) - N‖
      ≤ ‖phase * crankC P.w q * (G - 1)‖ + ‖N‖ := norm_sub_le _ _
    _ ≤ (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * K_G *
          (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) +
        4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ)) *
          (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := add_le_add h1 hN_bound
    _ = K_tot * (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)) := by
        simp only [K_tot]; ring

private lemma theorem12_part2 (P : FORParams) :
    let qf : ℝ → ℂ := fun z ↦ if hz : 0 < z then ee (P.Z hz : ℂ) else 0
    let phase : ℂ := cexp (-2 * π * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2)
    Tendsto (fun z : ℝ ↦
        rankR P.w (qf z) - phase * crankC P.w (qf z) + (1 - P.w) * (1 - P.w⁻¹) * forU P.w (qf z))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro qf phase
  have hk_pos : 0 < P.k := by have := P.hk; omega
  have hk_posR : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hb_pos : 0 < P.b := by have := P.hb; omega
  have hb_posR : (0 : ℝ) < (P.b : ℝ) := Nat.cast_pos.mpr hb_pos
  have huh'_not_int : ∀ n : ℤ, (P.u * (P.h' : ℝ)) ≠ (n : ℝ) := by
    intro n hn
    have hdiv_b : (P.b : ℤ) ∣ P.a * P.h' := by
      refine ⟨n, ?_⟩
      have h1 : (P.a : ℝ) * (P.h' : ℝ) = (P.b : ℝ) * (n : ℝ) := by
        simp only [FORParams.u] at hn
        rw [div_mul_eq_mul_div, div_eq_iff hb_posR.ne'] at hn
        linarith
      exact_mod_cast h1
    have hcop_bh' : IsCoprime (P.b : ℤ) P.h' := by
      have hbdvd : (P.b : ℤ) ∣ P.h * P.h' + 1 := dvd_trans (Int.ofNat_dvd.mpr P.hbk) P.hhh'
      obtain ⟨q0, hq0⟩ := hbdvd
      exact ⟨q0, -P.h, by linarith⟩
    have hcop_ba : IsCoprime (P.b : ℤ) P.a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact P.hab
    have hunit : IsUnit (P.b : ℤ) := (hcop_ba.mul_right hcop_bh').isUnit_of_dvd' dvd_rfl hdiv_b
    have h1 : (P.b : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    simp only [Int.natAbs_natCast] at h1
    have := P.hb; omega
  have hu_not_int : ∀ n : ℤ, P.u ≠ (n : ℝ) := by
    intro n hn
    have hdiv_b : (P.b : ℤ) ∣ P.a := by
      refine ⟨n, ?_⟩
      have h1 : (P.a : ℝ) = (P.b : ℝ) * (n : ℝ) := by
        simp only [FORParams.u] at hn
        linarith [(div_eq_iff hb_posR.ne').mp hn]
      exact_mod_cast h1
    have hcop_ba : IsCoprime (P.b : ℤ) P.a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact P.hab
    have hunit : IsUnit (P.b : ℤ) := hcop_ba.isUnit_of_dvd' dvd_rfl hdiv_b
    have h1 : (P.b : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    simp only [Int.natAbs_natCast] at h1
    have := P.hb; omega
  let x_uh' : ℝ := -(P.u * (P.h' : ℝ))
  let K_G : ℝ := 20 + 8 * ‖1 - ee (x_uh' : ℂ)‖ * 21 + 192
  let K_tot : ℝ := (32 * ‖1 - P.w‖ / ‖1 - ee (x_uh' : ℂ)‖) * K_G +
    4 * ‖1 - P.w‖ * (2 + Real.sqrt (P.k : ℝ))
  have hlim_rhs : Tendsto (fun z : ℝ ↦
      K_tot * (z ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / (6 * (P.k : ℝ))) / z)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_rpow_neg_half_mul_exp_neg_div
      (show 0 < π / (6 * (P.k : ℝ)) by positivity)).const_mul K_tot
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (P.k : ℝ) by positivity)] with z hz
  simp only [qf, dif_pos hz.1]
  exact theorem12_part2_pointwise P hz.1 hz.2.le hu_not_int huh'_not_int

/-- **Theorem 7.9.28** (`p6:thm:forproved`). Folsom–Ono–Rhoades Theorem 1.2 at `w = ζ_b^a`,
`b ∣ k`, as `z → 0⁺`. -/
theorem theorem12 (P : FORParams) :
    let qf : ℝ → ℂ := fun z ↦ if hz : 0 < z then ee (P.Z hz : ℂ) else 0
    let phase : ℂ := cexp (-2 * π * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2)
    Tendsto (fun z : ℝ ↦ forU P.w (qf z)) (𝓝[>] (0 : ℝ)) (𝓝 (forUFinite P.k P.w P.zeta)) ∧
    Tendsto (fun z : ℝ ↦
        rankR P.w (qf z) - phase * crankC P.w (qf z) + (1 - P.w) * (1 - P.w⁻¹) * forU P.w (qf z))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ rankR P.w (qf z) - phase * crankC P.w (qf z))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 - P.w) * (1 - P.w⁻¹) * forUFinite P.k P.w P.zeta)) := by
  intro qf phase
  have hpart1 := theorem12_part1 P
  have hpart2 := theorem12_part2 P
  have hpart3 : Tendsto (fun z : ℝ ↦ rankR P.w (qf z) - phase * crankC P.w (qf z))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 - P.w) * (1 - P.w⁻¹) * forUFinite P.k P.w P.zeta)) := by
    have hsub := hpart2.sub (hpart1.const_mul ((1 - P.w) * (1 - P.w⁻¹)))
    have hsimp : (0 : ℂ) - (1 - P.w) * (1 - P.w⁻¹) * forUFinite P.k P.w P.zeta =
        -(1 - P.w) * (1 - P.w⁻¹) * forUFinite P.k P.w P.zeta := by ring
    rw [hsimp] at hsub
    exact hsub.congr fun z ↦ by ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Corollary 7.9.29** (`p6:cor:for11`). Folsom–Ono–Rhoades Theorem 1.1: for a primitive
`2k₀`-th root of unity `ζ`, `lim_{t → 0⁺} (f - (-1)^{k₀} b)(ζ e^{-t}) = -4 U₁(ζ)`. -/
theorem theorem11 {k0 : ℕ} (hk0 : 1 ≤ k0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * k0)) :
    Tendsto (fun t : ℝ ↦
        thirdF (ζ * cexp (-(t : ℂ))) - (-1 : ℂ) ^ k0 * b (ζ * cexp (-(t : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-4 * U1Finite k0 ζ)) := by
  have h2k0_pos : 0 < 2 * k0 := by omega
  -- Write `ζ = e(h / (2 k0))` with `gcd(h, 2 k0) = 1`
  obtain ⟨h, hlt, hcop_nat, hζ_eq⟩ :
      ∃ h : ℕ, h < 2 * k0 ∧ Nat.Coprime h (2 * k0) ∧ ζ = ee ((h : ℂ) / ((2 * k0 : ℕ) : ℂ)) := by
    have hmem : ζ ^ (2 * k0) = 1 := hζ.pow_eq_one
    have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one h2k0_pos.ne'
    have hζ_ne0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
    have hpolar : cexp ((Complex.arg ζ : ℂ) * I) = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_norm, Complex.ofReal_one, one_mul] at this
      exact this
    have hpow1 : cexp (((2 * k0 : ℕ) : ℂ) * ((Complex.arg ζ : ℂ) * I)) = 1 := by
      rw [Complex.exp_nat_mul, hpolar]; exact hmem
    rw [Complex.exp_eq_one_iff] at hpow1
    obtain ⟨m, hm⟩ := hpow1
    let h0 : ℕ := (m % ((2 * k0 : ℕ) : ℤ)).toNat
    have hm_nn : 0 ≤ m % ((2 * k0 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
    have hm_lt : m % ((2 * k0 : ℕ) : ℤ) < ((2 * k0 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hh0_lt : h0 < 2 * k0 := by omega
    have hh0_cast : (h0 : ℤ) = m % ((2 * k0 : ℕ) : ℤ) := Int.toNat_of_nonneg hm_nn
    have hζ_ee : ζ = ee ((h0 : ℂ) / ((2 * k0 : ℕ) : ℂ)) := by
      rw [← hpolar]
      unfold ee
      have h2piI_ne : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have h2k_ne : ((2 * k0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2k0_pos.ne'
      have harg : (Complex.arg ζ : ℂ) * I = (m : ℂ) * (2 * π * I) / ((2 * k0 : ℕ) : ℂ) := by
        rw [eq_div_iff h2k_ne]; linear_combination hm
      rw [harg]
      have hdiv_mod : (m : ℤ) = (h0 : ℤ) + ((2 * k0 : ℕ) : ℤ) * (m / ((2 * k0 : ℕ) : ℤ)) := by
        rw [hh0_cast]; exact (Int.emod_add_mul_ediv m (2 * k0 : ℕ)).symm
      have hdiv_modC : (m : ℂ) = (h0 : ℂ) + ((2 * k0 : ℕ) : ℂ) * ((m / ((2 * k0 : ℕ) : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hdiv_mod
      have harg_split : (m : ℂ) * (2 * π * I) / ((2 * k0 : ℕ) : ℂ) =
          2 * π * I * ((h0 : ℂ) / ((2 * k0 : ℕ) : ℂ)) +
            ((m / ((2 * k0 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
        rw [hdiv_modC]; field_simp [h2k_ne]
      rw [harg_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hcop : Nat.Coprime h0 (2 * k0) := by
      set d : ℕ := Nat.gcd h0 (2 * k0)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right h0 h2k0_pos
      have hd1 : d ∣ h0 := Nat.gcd_dvd_left h0 (2 * k0)
      have hd2 : d ∣ 2 * k0 := Nat.gcd_dvd_right h0 (2 * k0)
      have hpow_d : ζ ^ ((2 * k0) / d) = 1 := by
        rw [hζ_ee]
        unfold ee
        rw [← Complex.exp_nat_mul]
        have hmul : (((2 * k0) / d : ℕ) : ℂ) * (2 * π * I * ((h0 : ℂ) / ((2 * k0 : ℕ) : ℂ))) =
            (((h0 / d : ℕ) : ℤ) : ℂ) * (2 * π * I) := by
          have h1 : (((2 * k0) / d : ℕ) : ℂ) * (d : ℂ) = ((2 * k0 : ℕ) : ℂ) := by
            exact_mod_cast Nat.div_mul_cancel hd2
          have h2 : ((h0 / d : ℕ) : ℂ) * (d : ℂ) = (h0 : ℂ) := by
            exact_mod_cast Nat.div_mul_cancel hd1
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have h2k_ne : ((2 * k0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2k0_pos.ne'
          have hfrac : (((2 * k0) / d : ℕ) : ℂ) * ((h0 : ℂ) / ((2 * k0 : ℕ) : ℂ)) = ((h0 / d : ℕ) : ℂ) := by
            rw [mul_div_assoc', div_eq_iff h2k_ne]
            apply mul_right_cancel₀ hd_ne
            calc (((2 * k0) / d : ℕ) : ℂ) * (h0 : ℂ) * (d : ℂ)
                = ((((2 * k0) / d : ℕ) : ℂ) * (d : ℂ)) * (h0 : ℂ) := by ring
              _ = ((2 * k0 : ℕ) : ℂ) * (((h0 / d : ℕ) : ℂ) * (d : ℂ)) := by rw [h1, h2]
              _ = ((h0 / d : ℕ) : ℂ) * ((2 * k0 : ℕ) : ℂ) * (d : ℂ) := by ring
          rw [Int.cast_natCast]
          linear_combination (2 * π * I : ℂ) * hfrac
        rw [hmul]
        exact Complex.exp_int_mul_two_pi_mul_I (h0 / d : ℕ)
      have h2k_dvd : 2 * k0 ∣ (2 * k0) / d := hζ.dvd_of_pow_eq_one ((2 * k0) / d) hpow_d
      have hle : 2 * k0 ≤ (2 * k0) / d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd h2k0_pos hd2) hd_pos) h2k_dvd
      have hmul_d : ((2 * k0) / d) * d = 2 * k0 := Nat.div_mul_cancel hd2
      have hd_eq1 : d = 1 := by nlinarith
      exact hd_eq1
    exact ⟨h0, hh0_lt, hcop, hζ_ee⟩
  -- Bézout inverse `h'` with `(2 * k0 : ℤ) ∣ h * h' + 1`
  have hgcd_int : Int.gcd (h : ℤ) ((2 * k0 : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop_nat
  have hbez := Int.gcd_eq_gcd_ab (h : ℤ) ((2 * k0 : ℕ) : ℤ)
  rw [hgcd_int, Nat.cast_one] at hbez
  let h' : ℤ := -Int.gcdA (h : ℤ) ((2 * k0 : ℕ) : ℤ)
  have hhh' : ((2 * k0 : ℕ) : ℤ) ∣ (h : ℤ) * h' + 1 :=
    ⟨Int.gcdB (h : ℤ) ((2 * k0 : ℕ) : ℤ), by simp only [h']; linarith⟩
  let P : FORParams :=
    { k := 2 * k0
      hk := by omega
      h := (h : ℤ)
      h' := h'
      hhk := hgcd_int
      hhh' := hhh'
      b := 2
      hb := le_refl 2
      hbk := ⟨k0, rfl⟩
      a := 1
      hab := by norm_num }
  have hP_zeta : P.zeta = ζ := hζ_eq.symm
  have hP_w : P.w = -1 := by
    simp only [FORParams.w, FORParams.u, P, ee]
    have : 2 * (π : ℂ) * I * (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) = π * I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hP_phase : cexp (-2 * π * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2) =
      (-1 : ℂ) ^ k0 := by
    have hodd_h' : Odd h' := by
      obtain ⟨m, hm⟩ := hhh'
      by_contra hev
      rw [Int.not_odd_iff_even] at hev
      obtain ⟨r, hr⟩ := hev
      have h2dvd1 : (2 : ℤ) ∣ 1 := ⟨(k0 : ℤ) * m - (h : ℤ) * r, by
        rw [hr] at hm; push_cast at hm; linear_combination hm⟩
      omega
    obtain ⟨r, hr⟩ := hodd_h'
    have hexp : -2 * π * I * (P.k : ℂ) * (P.a : ℂ) ^ 2 * (P.h' : ℂ) / (P.b : ℂ) ^ 2 =
        (k0 : ℂ) * (π * I) + (-(k0 : ℤ) * (r + 1) : ℤ) * (2 * π * I) := by
      simp only [P, hr]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hU_eq : forUFinite P.k P.w P.zeta = U1Finite k0 ζ := by
    unfold forUFinite U1Finite
    rw [hP_zeta, hP_w]
    have hterm_eq : ∀ n : ℕ,
        qPochhammer (-1 * ζ) ζ n * qPochhammer (ζ / -1) ζ n * ζ ^ (n + 1) =
          qPochhammer (-ζ) ζ n ^ 2 * ζ ^ (n + 1) := fun n ↦ by
      rw [neg_one_mul, div_neg, div_one, sq]
    simp only [hterm_eq, P]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k0 ≤ 2 * k0))]
    intro n hn hnot
    simp only [Finset.mem_range, not_lt] at hn hnot
    have hζk0 : ζ ^ k0 = -1 := by
      have hsq : (ζ ^ k0) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm]; exact hζ.pow_eq_one
      have hne1 : ζ ^ k0 ≠ 1 := by
        intro h1
        have hdvd := hζ.dvd_of_pow_eq_one k0 h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hne1
      · exact h
    have hpoch0 : qPochhammer (-ζ) ζ n = 0 := by
      rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
      refine ⟨k0 - 1, by omega, ?_⟩
      have h1 : (-ζ) * ζ ^ (k0 - 1) = -(ζ ^ k0) := by
        rw [neg_mul, ← pow_succ', Nat.sub_add_cancel hk0]
      rw [h1, hζk0, neg_neg]
    rw [hpoch0, zero_pow two_ne_zero, zero_mul]
  have hrank_eq : ∀ q : ℂ, rankR (-1) q = thirdF q := fun q ↦ by
    unfold rankR thirdF
    refine tsum_congr fun n ↦ ?_
    rw [neg_one_mul, div_neg, div_one, ← sq]
  have hcrank_eq : ∀ q : ℂ, ‖q‖ < 1 → crankC (-1) q = b q := fun q hq ↦ by
    unfold crankC b
    rw [neg_one_mul, div_neg, div_one]
    have hmul_neg := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := q) (p := q) hq
    have hP1 : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq
    have hP2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_self_ne_zero
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero)
    have hPn : qPochhammerInf (-q) q = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q q := by
      rw [eq_div_iff hP1, mul_comm]; exact hmul_neg
    rw [hPn]
    field_simp [hP1, hP2]
  -- Apply `theorem12 P` and reparametrise `t ↦ z = k0 * t / π`
  have ht12 := (theorem12 P).2.2
  rw [hP_phase, hU_eq, hP_w] at ht12
  have hcoef : -((1 : ℂ) - -1) * (1 - (-1 : ℂ)⁻¹) * U1Finite k0 ζ = -4 * U1Finite k0 ζ := by
    norm_num
  rw [hcoef] at ht12
  have hreparam : Tendsto (fun t : ℝ ↦ (k0 : ℝ) * t / π) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (k0 : ℝ) * t / π) := by continuity
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hk0R : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_pos (mul_pos hk0R ht) Real.pi_pos
  have hcomp := ht12.comp hreparam
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hk0R : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz : 0 < (k0 : ℝ) * t / π := div_pos (mul_pos hk0R ht) Real.pi_pos
  simp only [Function.comp_def, dif_pos hz]
  have hq_eq : ee (P.Z hz : ℂ) = ζ * cexp (-(t : ℂ)) := by
    rw [← hP_zeta]
    simp only [FORParams.Z, FORParams.zeta, ee, ← Complex.exp_add, P]
    congr 1; push_cast
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk0_ne : (k0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : 2 * (π : ℂ) * I * (((h : ℂ) + (k0 : ℂ) * (t : ℂ) / (π : ℂ) * I) / (2 * (k0 : ℂ))) =
        2 * (π : ℂ) * I * ((h : ℂ) / (2 * (k0 : ℂ))) + I ^ 2 * (t : ℂ) := by
      field_simp [hpi_ne, hk0_ne]
    rw [h1, I_sq]; ring
  have hq_lt1 : ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
    have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one h2k0_pos.ne'
    rw [norm_mul, hζn, one_mul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff, neg_lt_zero]
    exact ht
  rw [hq_eq, hrank_eq, hcrank_eq _ hq_lt1]

end FOR

/-! ### Rows 7.9.32–7.9.34: Ramanujan's asymptotic, lower block bound, and two limit principles -/

private lemma qPochhammerInf_sub_one_bound {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    ‖qPochhammerInf (r : ℂ) (r : ℂ) - 1‖ ≤ 4 * r := by
  have hr_lt : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; linarith
  have hP_le1 : ∀ N : ℕ, ∏ n ∈ Finset.range N, (1 - r ^ (n + 1)) ≤ 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ]
      have hrm : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
      have hrm1 : r ^ (N + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
      have hprod_nn : 0 ≤ ∏ n ∈ Finset.range N, (1 - r ^ (n + 1)) :=
        Finset.prod_nonneg fun n _ ↦ by linarith [pow_le_one₀ hr0 (by linarith : r ≤ 1) (n := n + 1)]
      nlinarith
  have hP_pos : ∀ N : ℕ, (1 - 2 * r) ≤ ∏ n ∈ Finset.range N, (1 - r ^ (n + 1)) := by
    intro N
    have h1 : ∀ M : ℕ, 1 - ∑ n ∈ Finset.range M, r ^ (n + 1) ≤
        ∏ n ∈ Finset.range M, (1 - r ^ (n + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hrm : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 _
        have hrm1 : r ^ (M + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
        have hprod_le1 : ∏ n ∈ Finset.range M, (1 - r ^ (n + 1)) ≤ 1 := hP_le1 M
        nlinarith
    have hsum_le : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ 2 * r := by
      have hgeom := summable_geometric_of_lt_one hr0 (by linarith : r < 1)
      have hle : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ ∑' n : ℕ, r * r ^ n := by
        calc ∑ n ∈ Finset.range N, r ^ (n + 1)
            = ∑ n ∈ Finset.range N, r * r ^ n := Finset.sum_congr rfl fun n _ ↦ pow_succ' r n
          _ ≤ ∑' n : ℕ, r * r ^ n :=
              (hgeom.mul_left r).sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith : r < 1)] at hle
      have : r * (1 - r)⁻¹ ≤ 2 * r := by
        have : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith
      linarith
    linarith [h1 N]
  have htend_C := MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (r : ℂ) hr_lt
  have hcast_eq : ∀ N : ℕ, qPochhammer (r : ℂ) (r : ℂ) N =
      ((∏ n ∈ Finset.range N, (1 - r ^ (n + 1)) : ℝ) : ℂ) := fun N ↦ by
    unfold qPochhammer
    push_cast
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [pow_succ']
  have hnorm_le : ∀ N : ℕ, ‖qPochhammer (r : ℂ) (r : ℂ) N - 1‖ ≤ 4 * r := fun N ↦ by
    rw [hcast_eq N, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [hP_pos N, hP_le1 N]
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖qPochhammer (r : ℂ) (r : ℂ) N - 1‖) atTop
      (𝓝 ‖qPochhammerInf (r : ℂ) (r : ℂ) - 1‖) :=
    (htend_C.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend_norm (Eventually.of_forall hnorm_le)

private lemma qPochhammerInf_modular_asymp {s : ℝ} (hs : 0 < s) :
    qPochhammerInf (cexp (-(s : ℂ))) (cexp (-(s : ℂ))) =
      (Real.sqrt (2 * π / s) : ℂ) *
        cexp (((-π ^ 2 / (6 * s) + s / 24 : ℝ) : ℂ)) *
        qPochhammerInf (cexp (-(4 * π ^ 2 / s : ℝ))) (cexp (-(4 * π ^ 2 / s : ℝ))) := by
  set τs : ℂ := I * (s : ℂ) / (2 * π)
  have hτs_im : 0 < τs.im := by
    have h1 : τs = ((s / (2 * π) : ℝ) : ℂ) * I := by simp only [τs]; push_cast; ring
    rw [h1]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact div_pos hs (by positivity)
  have hneg_inv : -1 / τs = ((2 * π / s : ℝ) : ℂ) * I := by
    simp only [τs]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h1 : (-1 : ℂ) / (I * (s : ℂ) / (2 * (π : ℂ))) = -(2 * (π : ℂ) / (s : ℂ)) * I⁻¹ := by
      field_simp [hpi_ne, hs_ne, I_ne_zero]
    rw [h1, Complex.inv_I]; push_cast; ring
  have hsqrt : sqrtBranch (-I * τs) = (Real.sqrt (s / (2 * π)) : ℂ) := by
    have harg : -I * τs = ((s / (2 * π) : ℝ) : ℂ) := by
      simp only [τs]
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]; linear_combination -(s : ℂ) * I_sq
    rw [harg]
    unfold sqrtBranch Complex.sqrt
    have hnn : 0 ≤ s / (2 * π) := by positivity
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hnn]
    norm_num
  have heta_S := (MockTheta.LerchSums.eta_T_and_S τs hτs_im).2
  rw [hneg_inv, hsqrt] at heta_S
  have hsq_ne : (Real.sqrt (s / (2 * π)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have heta_τs_eq : LerchSums.eta τs =
      cexp (-(s : ℂ) / 24) * qPochhammerInf (cexp (-(s : ℂ))) (cexp (-(s : ℂ))) := by
    unfold LerchSums.eta qPochhammerInf
    have hexp1 : 2 * π * I * τs = -(s : ℂ) := by
      simp only [τs]; have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]; linear_combination (s : ℂ) * I_sq
    rw [hexp1]
    congr 1; exact tprod_congr fun n ↦ by rw [pow_succ']
  have heta_dual_eq : LerchSums.eta (((2 * π / s : ℝ) : ℂ) * I) =
      cexp (((-π ^ 2 / (6 * s) : ℝ) : ℂ)) *
        qPochhammerInf (cexp (-(4 * π ^ 2 / s : ℝ))) (cexp (-(4 * π ^ 2 / s : ℝ))) := by
    unfold LerchSums.eta qPochhammerInf
    have hexp1 : 2 * π * I * (((2 * π / s : ℝ) : ℂ) * I) = (-(4 * π ^ 2 / s : ℝ) : ℂ) := by
      push_cast
      have h1 : 2 * (π : ℂ) * I * (2 * (π : ℂ) / (s : ℂ) * I) =
          I ^ 2 * (4 * (π : ℂ) ^ 2 / (s : ℂ)) := by ring
      rw [h1, I_sq]; ring
    have hexp2 : 2 * π * I * (((2 * π / s : ℝ) : ℂ) * I) / 24 = ((-π ^ 2 / (6 * s) : ℝ) : ℂ) := by
      rw [hexp1]; push_cast; ring
    rw [hexp2, hexp1]
    congr 1; exact tprod_congr fun n ↦ by rw [pow_succ']
  rw [heta_dual_eq, heta_τs_eq] at heta_S
  have hsq_inv : (Real.sqrt (s / (2 * π)) : ℂ)⁻¹ = (Real.sqrt (2 * π / s) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]
  have hexp_s24 : (cexp (-(s : ℂ) / 24))⁻¹ = cexp ((s / 24 : ℝ) : ℂ) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hne_e : cexp (-(s : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have h1 : qPochhammerInf (cexp (-(s : ℂ))) (cexp (-(s : ℂ))) =
      (Real.sqrt (s / (2 * π)) : ℂ)⁻¹ * (cexp (-(s : ℂ) / 24))⁻¹ *
        (cexp (((-π ^ 2 / (6 * s) : ℝ) : ℂ)) *
          qPochhammerInf (cexp (-(4 * π ^ 2 / s : ℝ))) (cexp (-(4 * π ^ 2 / s : ℝ)))) := by
    have hmul := congrArg
      (fun w : ℂ ↦ (Real.sqrt (s / (2 * π)) : ℂ)⁻¹ * (cexp (-(s : ℂ) / 24))⁻¹ * w) heta_S
    rw [hmul]
    have hcancel : (Real.sqrt (s / (2 * π)) : ℂ)⁻¹ * (cexp (-(s : ℂ) / 24))⁻¹ *
        ((Real.sqrt (s / (2 * π)) : ℂ) * (cexp (-(s : ℂ) / 24) *
          qPochhammerInf (cexp (-(s : ℂ))) (cexp (-(s : ℂ))))) =
        ((Real.sqrt (s / (2 * π)) : ℂ)⁻¹ * (Real.sqrt (s / (2 * π)) : ℂ)) *
        ((cexp (-(s : ℂ) / 24))⁻¹ * cexp (-(s : ℂ) / 24)) *
          qPochhammerInf (cexp (-(s : ℂ))) (cexp (-(s : ℂ))) := by ring
    rw [hcancel, inv_mul_cancel₀ hsq_ne, inv_mul_cancel₀ hne_e, one_mul, one_mul]
  rw [h1, hsq_inv, hexp_s24]
  have hexp_comb : cexp (((s / 24 : ℝ) : ℂ)) * cexp (((-π ^ 2 / (6 * s) : ℝ) : ℂ)) =
      cexp (((-π ^ 2 / (6 * s) + s / 24 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (Real.sqrt (2 * π / s) : ℂ) * cexp (((s / 24 : ℝ) : ℂ)) *
        (cexp (((-π ^ 2 / (6 * s) : ℝ) : ℂ)) *
          qPochhammerInf (cexp (-(4 * π ^ 2 / s : ℝ))) (cexp (-(4 * π ^ 2 / s : ℝ))))
      = (Real.sqrt (2 * π / s) : ℂ) *
          (cexp (((s / 24 : ℝ) : ℂ)) * cexp (((-π ^ 2 / (6 * s) : ℝ) : ℂ))) *
          qPochhammerInf (cexp (-(4 * π ^ 2 / s : ℝ))) (cexp (-(4 * π ^ 2 / s : ℝ))) := by ring
    _ = _ := by rw [hexp_comb]

private lemma b_neg_exp_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖b (-cexp (-(t : ℂ))) -
      (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ))‖ ≤
      2000 * Real.sqrt π * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(23 * π ^ 2 / 24) / t)) := by
  let q0 : ℂ := cexp (-(t : ℂ))
  have hq0_lt1 : ‖q0‖ < 1 := by
    change ‖cexp (-(t : ℂ))‖ < 1
    simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
    linarith
  have hq02_lt1 : ‖q0 ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq0_lt1 two_ne_zero
  have hq04_lt1 : ‖q0 ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq0_lt1 (by norm_num)
  have hb_prod : b (-q0) =
      qPochhammerInf (q0 ^ 2) (q0 ^ 2) ^ 7 /
        (qPochhammerInf q0 q0 ^ 3 * qPochhammerInf (q0 ^ 4) (q0 ^ 4) ^ 3) := by
    unfold b
    rw [neg_sq]
    have heo1 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := -q0) (p := -q0)
      (by rwa [norm_neg])
    rw [neg_sq, show (-q0) * (-q0) = q0 ^ 2 by ring] at heo1
    have heo2 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q0) (p := q0) hq0_lt1
    rw [show q0 * q0 = q0 ^ 2 by ring] at heo2
    have heo3 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q0 ^ 2) (p := q0 ^ 2) hq02_lt1
    rw [show (q0 ^ 2) ^ 2 = q0 ^ 4 by ring, show q0 ^ 2 * q0 ^ 2 = q0 ^ 4 by ring] at heo3
    have hmn := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := q0) (p := q0 ^ 2) hq02_lt1
    rw [show (q0 ^ 2) ^ 2 = q0 ^ 4 by ring] at hmn
    have hP1 : qPochhammerInf q0 q0 ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq0_lt1
    have hP2 : qPochhammerInf (q0 ^ 2) (q0 ^ 2) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq02_lt1
    have hP4 : qPochhammerInf (q0 ^ 4) (q0 ^ 4) ≠ 0 :=
      MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq04_lt1
    have h12 : qPochhammerInf q0 (q0 ^ 2) = qPochhammerInf q0 q0 / qPochhammerInf (q0 ^ 2) (q0 ^ 2) := by
      rw [eq_div_iff hP2]; exact heo2.symm
    have h24 : qPochhammerInf (q0 ^ 2) (q0 ^ 4) =
        qPochhammerInf (q0 ^ 2) (q0 ^ 2) / qPochhammerInf (q0 ^ 4) (q0 ^ 4) := by
      rw [eq_div_iff hP4]; exact heo3.symm
    have h12_ne : qPochhammerInf q0 (q0 ^ 2) ≠ 0 := by rw [h12]; exact div_ne_zero hP1 hP2
    have hneg12 : qPochhammerInf (-q0) (q0 ^ 2) =
        qPochhammerInf (q0 ^ 2) (q0 ^ 2) ^ 2 / (qPochhammerInf q0 q0 * qPochhammerInf (q0 ^ 4) (q0 ^ 4)) := by
      have h1 : qPochhammerInf (-q0) (q0 ^ 2) =
          qPochhammerInf (q0 ^ 2) (q0 ^ 4) / qPochhammerInf q0 (q0 ^ 2) := by
        rw [eq_div_iff h12_ne, mul_comm]; exact hmn
      rw [h1, h24, h12]; field_simp [hP1, hP2, hP4]
    rw [heo1, hneg12]
    field_simp [hP1, hP2, hP4]
  have hq02_eq : q0 ^ 2 = cexp (-((2 * t : ℝ) : ℂ)) := by
    change cexp (-(t : ℂ)) ^ 2 = _
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq04_eq : q0 ^ 4 = cexp (-((4 * t : ℝ) : ℂ)) := by
    change cexp (-(t : ℂ)) ^ 4 = _
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let r1 : ℝ := Real.exp (-(4 * π ^ 2 / t))
  let r2 : ℝ := Real.exp (-(2 * π ^ 2 / t))
  let r4 : ℝ := Real.exp (-(π ^ 2 / t))
  let Q1 : ℂ := qPochhammerInf (r1 : ℂ) (r1 : ℂ)
  let Q2 : ℂ := qPochhammerInf (r2 : ℂ) (r2 : ℂ)
  let Q4 : ℂ := qPochhammerInf (r4 : ℂ) (r4 : ℂ)
  have hP1_a : qPochhammerInf q0 q0 =
      (Real.sqrt (2 * π / t) : ℂ) * cexp (((-π ^ 2 / (6 * t) + t / 24 : ℝ) : ℂ)) * Q1 := by
    have h := qPochhammerInf_modular_asymp ht
    have hr1c : cexp (-(4 * π ^ 2 / t : ℝ)) = (r1 : ℂ) := by
      change cexp (-(4 * π ^ 2 / t : ℝ)) = ((Real.exp (-(4 * π ^ 2 / t)) : ℝ) : ℂ)
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hr1c] at h; exact h
  have hP2_a : qPochhammerInf (q0 ^ 2) (q0 ^ 2) =
      (Real.sqrt (π / t) : ℂ) * cexp (((-π ^ 2 / (12 * t) + t / 12 : ℝ) : ℂ)) * Q2 := by
    rw [hq02_eq]
    have h := qPochhammerInf_modular_asymp (by linarith : 0 < 2 * t)
    have h1 : 2 * π / (2 * t) = π / t := by field_simp [ht.ne']
    have h2 : -π ^ 2 / (6 * (2 * t)) + 2 * t / 24 = -π ^ 2 / (12 * t) + t / 12 := by ring
    have hr2c : cexp (-(4 * π ^ 2 / (2 * t) : ℝ)) = (r2 : ℂ) := by
      change cexp (-(4 * π ^ 2 / (2 * t) : ℝ)) = ((Real.exp (-(2 * π ^ 2 / t)) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [ht.ne']; ring
    rw [h1, h2, hr2c] at h; exact h
  have hP4_a : qPochhammerInf (q0 ^ 4) (q0 ^ 4) =
      (Real.sqrt (π / (2 * t)) : ℂ) * cexp (((-π ^ 2 / (24 * t) + t / 6 : ℝ) : ℂ)) * Q4 := by
    rw [hq04_eq]
    have h := qPochhammerInf_modular_asymp (by linarith : 0 < 4 * t)
    have h1 : 2 * π / (4 * t) = π / (2 * t) := by field_simp [ht.ne']; ring
    have h2 : -π ^ 2 / (6 * (4 * t)) + 4 * t / 24 = -π ^ 2 / (24 * t) + t / 6 := by ring
    have hr4c : cexp (-(4 * π ^ 2 / (4 * t) : ℝ)) = (r4 : ℂ) := by
      change cexp (-(4 * π ^ 2 / (4 * t) : ℝ)) = ((Real.exp (-(π ^ 2 / t)) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [ht.ne']
    rw [h1, h2, hr4c] at h; exact h
  have hr4_le : r4 ≤ 1 / 16 := by
    change Real.exp (-(π ^ 2 / t)) ≤ 1 / 16
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have h9 : 9 ≤ π ^ 2 / t := by rw [le_div_iff₀ ht]; nlinarith
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have h1 : Real.exp (-(π ^ 2 / t)) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-9 : ℝ) ≤ 1 / 16 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 9) (by norm_num)]; linarith
    exact h1.trans h2
  have hr2_le : r2 ≤ r4 := Real.exp_le_exp.mpr (by
    have : 0 ≤ π ^ 2 / t := by positivity
    linarith [show 2 * π ^ 2 / t = 2 * (π ^ 2 / t) by ring])
  have hr1_le : r1 ≤ r4 := Real.exp_le_exp.mpr (by
    have : 0 ≤ π ^ 2 / t := by positivity
    linarith [show 4 * π ^ 2 / t = 4 * (π ^ 2 / t) by ring])
  have hQ1_b : ‖Q1 - 1‖ ≤ 4 * r4 :=
    (qPochhammerInf_sub_one_bound (Real.exp_nonneg _) (hr1_le.trans (by linarith))).trans (by linarith)
  have hQ2_b : ‖Q2 - 1‖ ≤ 4 * r4 :=
    (qPochhammerInf_sub_one_bound (Real.exp_nonneg _) (hr2_le.trans (by linarith))).trans (by linarith)
  have hQ4_b : ‖Q4 - 1‖ ≤ 4 * r4 :=
    qPochhammerInf_sub_one_bound (Real.exp_nonneg _) (by linarith)
  have hQ1_lo3 : (3 / 4 : ℝ) ≤ ‖Q1‖ := by
    have := norm_sub_norm_le 1 Q1; rw [norm_sub_rev, norm_one] at this; linarith
  have hQ4_lo3 : (3 / 4 : ℝ) ≤ ‖Q4‖ := by
    have := norm_sub_norm_le 1 Q4; rw [norm_sub_rev, norm_one] at this; linarith
  have hQ2_le : ‖Q2‖ ≤ 5 / 4 := by
    have := norm_add_le (Q2 - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hQ1_le : ‖Q1‖ ≤ 5 / 4 := by
    have := norm_add_le (Q1 - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hQ4_le : ‖Q4‖ ≤ 5 / 4 := by
    have := norm_add_le (Q4 - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hQ1_ne : Q1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hQ1_lo3; norm_num at hQ1_lo3
  have hQ4_ne : Q4 ≠ 0 := by intro h0; rw [h0, norm_zero] at hQ4_lo3; norm_num at hQ4_lo3
  have hb_factor : b (-q0) =
      (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)) *
        (Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3)) := by
    rw [hb_prod, hP1_a, hP2_a, hP4_a]
    have hsq_prod : Real.sqrt (2 * π / t) * Real.sqrt (π / (2 * t)) = π / t := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (2 * π / t) * (π / (2 * t)) = (π / t) ^ 2 := by field_simp [ht.ne']
      rw [this, Real.sqrt_sq (by positivity)]
    have hsq_ratio : (Real.sqrt (π / t) : ℂ) ^ 7 /
        ((Real.sqrt (2 * π / t) : ℂ) ^ 3 * (Real.sqrt (π / (2 * t)) : ℂ) ^ 3) =
        (Real.sqrt (π / t) : ℂ) := by
      have h1 : (Real.sqrt (2 * π / t) : ℂ) * (Real.sqrt (π / (2 * t)) : ℂ) = ((π / t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq_prod]
      have h2 : (Real.sqrt (π / t) : ℂ) ^ 2 = ((π / t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      have hpit_ne : ((π / t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [← mul_pow, h1, show (Real.sqrt (π / t) : ℂ) ^ 7 =
        ((Real.sqrt (π / t) : ℂ) ^ 2) ^ 3 * (Real.sqrt (π / t) : ℂ) by ring, h2]
      field_simp [hpit_ne]
    have hexp_ratio : cexp (((-π ^ 2 / (12 * t) + t / 12 : ℝ) : ℂ)) ^ 7 /
        (cexp (((-π ^ 2 / (6 * t) + t / 24 : ℝ) : ℂ)) ^ 3 *
          cexp (((-π ^ 2 / (24 * t) + t / 6 : ℝ) : ℂ)) ^ 3) =
        cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; push_cast; ring
    have hne1 : (Real.sqrt (2 * π / t) : ℂ) ^ 3 * (Real.sqrt (π / (2 * t)) : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'))
        (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'))
    have hne2 : cexp (((-π ^ 2 / (6 * t) + t / 24 : ℝ) : ℂ)) ^ 3 *
        cexp (((-π ^ 2 / (24 * t) + t / 6 : ℝ) : ℂ)) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (Complex.exp_ne_zero _)) (pow_ne_zero 3 (Complex.exp_ne_zero _))
    calc ((Real.sqrt (π / t) : ℂ) * cexp (((-π ^ 2 / (12 * t) + t / 12 : ℝ) : ℂ)) * Q2) ^ 7 /
          (((Real.sqrt (2 * π / t) : ℂ) * cexp (((-π ^ 2 / (6 * t) + t / 24 : ℝ) : ℂ)) * Q1) ^ 3 *
            ((Real.sqrt (π / (2 * t)) : ℂ) * cexp (((-π ^ 2 / (24 * t) + t / 6 : ℝ) : ℂ)) * Q4) ^ 3)
        = ((Real.sqrt (π / t) : ℂ) ^ 7 /
            ((Real.sqrt (2 * π / t) : ℂ) ^ 3 * (Real.sqrt (π / (2 * t)) : ℂ) ^ 3)) *
          (cexp (((-π ^ 2 / (12 * t) + t / 12 : ℝ) : ℂ)) ^ 7 /
            (cexp (((-π ^ 2 / (6 * t) + t / 24 : ℝ) : ℂ)) ^ 3 *
              cexp (((-π ^ 2 / (24 * t) + t / 6 : ℝ) : ℂ)) ^ 3)) *
          (Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3)) := by
          field_simp [hne1, hne2, hQ1_ne, hQ4_ne]
      _ = _ := by rw [hsq_ratio, hexp_ratio]
  have hR_diff : ‖Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3) - 1‖ ≤ 2000 * r4 := by
    have hpow_tight : ∀ (w : ℂ) (k : ℕ), ‖w‖ ≤ 5 / 4 → ‖w - 1‖ ≤ 4 * r4 →
        ‖w ^ k - 1‖ ≤ (k : ℝ) * (5 / 4 : ℝ) ^ k * (4 * r4) := by
      intro w k hw hwm
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : w ^ (k + 1) - 1 = w * (w ^ k - 1) + (w - 1) := by ring
        rw [h1]
        have h2 := norm_add_le (w * (w ^ k - 1)) (w - 1)
        rw [norm_mul] at h2
        have h3 : ‖w‖ * ‖w ^ k - 1‖ ≤ (5 / 4) * ((k : ℝ) * (5 / 4 : ℝ) ^ k * (4 * r4)) := by gcongr
        have h4 : (5 / 4 : ℝ) ^ k ≥ 1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 4)
        push_cast; rw [pow_succ']
        nlinarith [Real.exp_nonneg (-(π ^ 2 / t))]
    have h2t : ‖Q2 ^ 7 - 1‖ ≤ 7 * (5 / 4 : ℝ) ^ 7 * (4 * r4) := by
      simpa using hpow_tight Q2 7 hQ2_le hQ2_b
    have h1t : ‖Q1 ^ 3 - 1‖ ≤ 3 * (5 / 4 : ℝ) ^ 3 * (4 * r4) := by
      simpa using hpow_tight Q1 3 hQ1_le hQ1_b
    have h4t : ‖Q4 ^ 3 - 1‖ ≤ 3 * (5 / 4 : ℝ) ^ 3 * (4 * r4) := by
      simpa using hpow_tight Q4 3 hQ4_le hQ4_b
    have hden_lo2 : (1 / 6 : ℝ) ≤ ‖Q1 ^ 3 * Q4 ^ 3‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      have h1 : (27 / 64 : ℝ) ≤ ‖Q1‖ ^ 3 :=
        calc (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3 := by norm_num
          _ ≤ ‖Q1‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hQ1_lo3 3
      have h4 : (27 / 64 : ℝ) ≤ ‖Q4‖ ^ 3 :=
        calc (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3 := by norm_num
          _ ≤ ‖Q4‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hQ4_lo3 3
      nlinarith
    have hnum_eq : Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3) - 1 =
        ((Q2 ^ 7 - 1) - (Q1 ^ 3 - 1) * Q4 ^ 3 - (Q4 ^ 3 - 1)) / (Q1 ^ 3 * Q4 ^ 3) := by
      field_simp [hQ1_ne, hQ4_ne]; ring
    rw [hnum_eq, norm_div]
    have hnum_le : ‖(Q2 ^ 7 - 1) - (Q1 ^ 3 - 1) * Q4 ^ 3 - (Q4 ^ 3 - 1)‖ ≤ 300 * r4 := by
      have h1 := norm_sub_le ((Q2 ^ 7 - 1) - (Q1 ^ 3 - 1) * Q4 ^ 3) (Q4 ^ 3 - 1)
      have h2 := norm_sub_le (Q2 ^ 7 - 1) ((Q1 ^ 3 - 1) * Q4 ^ 3)
      rw [norm_mul, norm_pow] at h2
      have hQ4_3_le : ‖Q4‖ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hQ4_le 3
      have h3 : ‖Q1 ^ 3 - 1‖ * ‖Q4‖ ^ 3 ≤ (3 * (5 / 4 : ℝ) ^ 3 * (4 * r4)) * (5 / 4 : ℝ) ^ 3 := by
        gcongr
      have hr4_nn : 0 ≤ r4 := Real.exp_nonneg _
      norm_num at h2t h4t h3
      linarith
    calc ‖(Q2 ^ 7 - 1) - (Q1 ^ 3 - 1) * Q4 ^ 3 - (Q4 ^ 3 - 1)‖ / ‖Q1 ^ 3 * Q4 ^ 3‖
        ≤ (300 * r4) / (1 / 6) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_lo2
      _ ≤ 2000 * r4 := by have : 0 ≤ r4 := Real.exp_nonneg _; linarith
  change ‖b (-q0) - (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ))‖ ≤ _
  rw [hb_factor]
  have hfac_sub : (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)) *
        (Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3)) -
      (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)) =
      (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)) *
        (Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3) - 1) := by ring
  rw [hfac_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, Complex.ofReal_re]
  have hsq_split : Real.sqrt (π / t) = Real.sqrt π * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  have hexp_le : Real.exp (π ^ 2 / (24 * t) - t / 24) * r4 ≤
      Real.exp (-(23 * π ^ 2 / 24) / t) := by
    change Real.exp (π ^ 2 / (24 * t) - t / 24) * Real.exp (-(π ^ 2 / t)) ≤ _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have : π ^ 2 / (24 * t) - t / 24 + -(π ^ 2 / t) = -(23 * π ^ 2 / 24) / t - t / 24 := by
        field_simp [ht.ne']; ring
      linarith)
  rw [hsq_split]
  calc Real.sqrt π * t ^ (-(1 / 2 : ℝ)) * Real.exp (π ^ 2 / (24 * t) - t / 24) *
        ‖Q2 ^ 7 / (Q1 ^ 3 * Q4 ^ 3) - 1‖
      ≤ Real.sqrt π * t ^ (-(1 / 2 : ℝ)) * Real.exp (π ^ 2 / (24 * t) - t / 24) * (2000 * r4) := by
        gcongr
    _ = 2000 * Real.sqrt π * (t ^ (-(1 / 2 : ℝ)) * (Real.exp (π ^ 2 / (24 * t) - t / 24) * r4)) := by ring
    _ ≤ 2000 * Real.sqrt π * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(23 * π ^ 2 / 24) / t)) := by gcongr

/-- **Corollary 7.9.32** (`p6:cor:ramasym`). Ramanujan's asymptotic form:
`lim_{t → 0⁺} (f(-e^{-t}) + √(π / t) exp(π² / (24 t) - t / 24)) = 4`. -/
theorem ramanujan_asymptotic :
    Tendsto (fun t : ℝ ↦
        thirdF (-cexp (-(t : ℂ))) +
          (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 4) := by
  have hprim : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
    rw [mul_one, IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : Odd l := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at hl
    norm_num at hl
  have hfor11 := FOR.theorem11 (k0 := 1) (le_refl 1) hprim
  have hU1 : -4 * U1Finite 1 (-1 : ℂ) = 4 := by
    unfold U1Finite; simp [qPochhammer]
  rw [hU1] at hfor11
  have hfor11' : Tendsto (fun t : ℝ ↦ thirdF (-cexp (-(t : ℂ))) + b (-cexp (-(t : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    refine hfor11.congr fun t ↦ ?_
    simp only [pow_one, neg_mul, one_mul, sub_neg_eq_add]
  have hdiff_lim : Tendsto (fun t : ℝ ↦
      b (-cexp (-(t : ℂ))) -
        (Real.sqrt (π / t) : ℂ) * cexp (((π ^ 2 / (24 * t) - t / 24 : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦
        2000 * Real.sqrt π * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(23 * π ^ 2 / 24) / t)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (FOR.tendsto_rpow_neg_half_mul_exp_neg_div
        (show 0 < 23 * π ^ 2 / 24 by positivity)).const_mul (2000 * Real.sqrt π)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact b_neg_exp_bound ht.1 ht.2.le
  have hfinal := hfor11'.sub hdiff_lim
  rw [sub_zero] at hfinal
  exact hfinal.congr fun t ↦ by ring

/-- **Lemma 7.9.33** (`p6:lem:blocklower`). Products without a vanishing factor grow geometrically
when `y₁, …, y_N` are the `N` distinct roots of `y^N = (-1)^{N+1}` extended `N`-periodically. -/
theorem pochhammer_block_lower {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    (y : ℕ → ℂ)
    (hy_per : ∀ j : ℕ, y (j + N) = y j)
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (hy_root : ∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ (N + 1)) :
    (∃ c₀ ε₀ t₀ : ℝ, 0 < c₀ ∧ 0 < ε₀ ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (∀ n : ℕ, c₀ ≤ ‖blockProd y κ κ' n t‖) ∧
        (∀ n : ℕ, (n : ℝ) ≤ ε₀ / t →
          c₀ * ((5 / 4 : ℝ) ^ (n / N)) ≤ ‖blockProd y κ κ' n t‖)) ∧
    (∀ n : ℕ, blockProd y κ κ' n 0 ≠ 0) ∧
    (∀ n : ℕ, blockProd y κ κ' (n + N) 0 = 2 * blockProd y κ κ' n 0) := by
  have hκ_pos : 0 < κ := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_posR : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ_pos
  have hy_ne_neg1 : ∀ r ∈ Finset.Icc 1 N, y r ≠ -1 := by
    intro r hr heq
    have h1 := hy_root r hr
    rw [heq, pow_succ] at h1
    have hne : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have h2 : (-1 : ℂ) ^ N * 2 = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact hne h
    · norm_num at h
  -- Uniform lower bound `0 < δ ≤ 1` for `‖1 + y r * u‖` on `r ∈ Icc 1 N`, `u ∈ [0, 1]`
  have hex_δ : ∀ s : Finset ℕ, (∀ r ∈ s, r ∈ Finset.Icc 1 N) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r ∈ s, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → δ ≤ ‖1 + y r * (u : ℂ)‖ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert r s hr ih =>
      intro hsub
      obtain ⟨δs, hδs_pos, hδs_le1, hδs⟩ := ih fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)
      have hrIcc : r ∈ Finset.Icc 1 N := hsub r (Finset.mem_insert_self r s)
      have hy1 : ‖y r‖ = 1 := norm_eq_one_of_pow_eq_neg_one_pow hN (hy_root r hrIcc)
      have hcont : Continuous (fun u : ℝ ↦ ‖1 + y r * (u : ℂ)‖) := by fun_prop
      obtain ⟨u0, hu0_mem, hu0_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont.continuousOn
      have hpos_r : 0 < ‖1 + y r * (u0 : ℂ)‖ := by
        rw [norm_pos_iff]
        intro h0
        have heq : y r * (u0 : ℂ) = -1 := by linear_combination h0
        have hn := congrArg norm heq
        rw [norm_mul, hy1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0_mem.1,
          norm_neg, norm_one] at hn
        rw [hn, Complex.ofReal_one, mul_one] at heq
        exact hy_ne_neg1 r hrIcc heq
      refine ⟨min δs ‖1 + y r * (u0 : ℂ)‖, lt_min hδs_pos hpos_r,
        le_trans (min_le_left _ _) hδs_le1, fun x hx u hu0 hu1 ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_trans (min_le_right _ _) (hu0_min ⟨hu0, hu1⟩)
      · exact le_trans (min_le_left _ _) (hδs x hxs u hu0 hu1)
  obtain ⟨δ, hδ_pos, hδ_le1, hδ⟩ := hex_δ (Finset.Icc 1 N) fun _ h ↦ h
  -- Full block value at `t = 0` is `2`
  have hB_zero : ∏ r ∈ Finset.Icc 1 N, (1 + y r) = 2 := by
    have h := prod_one_add_roots hN hy_inj hy_root (1 : ℂ)
    have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    simp only [mul_one, one_pow, hsign] at h
    rw [h]; ring
  -- Part (2): `P_n(0) ≠ 0`
  have hP0_ne : ∀ n : ℕ, blockProd y κ κ' n 0 ≠ 0 := by
    intro n
    unfold blockProd
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let r : ℕ := (j - 1) % N + 1
    let m : ℕ := (j - 1) / N
    have hj_eq : j = m * N + r := by
      have hdm := Nat.div_add_mod (j - 1) N
      dsimp only [m, r]
      rw [Nat.mul_comm]
      omega
    have hrIcc : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ (by omega)⟩
    have hyj : y j = y r := by rw [hj_eq, per_mul_add hy_per]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hyj]
    intro h0
    exact hy_ne_neg1 r hrIcc (by linear_combination h0)
  -- Part (3): `P_{n + N}(0) = 2 * P_n(0)`
  have hP0_double : ∀ n : ℕ, blockProd y κ κ' (n + N) 0 = 2 * blockProd y κ κ' n 0 := by
    intro n
    rw [blockProd_split hN y hy_per (n + N) 0, blockProd_split hN y hy_per n 0]
    have hdiv : (n + N) / N = n / N + 1 := Nat.add_div_right n (by omega)
    have hmod : (n + N) % N = n % N := Nat.add_mod_right n N
    rw [hdiv, hmod, Finset.prod_range_succ]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hB_zero]
    ring
  -- Part (1): lower bounds
  let CN : ℝ := (κ : ℝ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (N - 1)
  have hCN_pos : 0 < CN := by positivity
  let a : ℝ := (κ : ℝ) * (N : ℝ)
  have ha_pos : 0 < a := by positivity
  let c₀ : ℝ := Real.exp (-4 * CN / a) * δ ^ (N - 1)
  have hc₀_pos : 0 < c₀ := by positivity
  let ε₀ : ℝ := Real.log 2 / a
  have hε₀_pos : 0 < ε₀ := div_pos (Real.log_pos one_lt_two) ha_pos
  let t₀ : ℝ := min (1 / (2 * a)) (1 / (4 * CN))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have hc₀_le_rem : c₀ ≤ δ ^ (N - 1) := by
    have hexp1 : Real.exp (-4 * CN / a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) ha_pos.le)
    calc c₀ = Real.exp (-4 * CN / a) * δ ^ (N - 1) := rfl
      _ ≤ 1 * δ ^ (N - 1) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
      _ = δ ^ (N - 1) := one_mul _
  refine ⟨⟨c₀, ε₀, t₀, hc₀_pos, hε₀_pos, ht₀_pos, fun t ht ht0 ↦ ?_⟩, hP0_ne, hP0_double⟩
  have hat : a * t ≤ 1 / 2 := by
    have hle : t ≤ 1 / (2 * a) := ht0.trans (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hle ha_pos.le
    have h2 : a * (1 / (2 * a)) = 1 / 2 := by field_simp [ha_pos.ne']
    linarith
  have hCNt : CN * t ≤ 1 / 4 := by
    have hle : t ≤ 1 / (4 * CN) := ht0.trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hle hCN_pos.le
    have h2 : CN * (1 / (4 * CN)) = 1 / 4 := by field_simp [hCN_pos.ne']
    linarith
  let B : ℕ → ℂ := fun m ↦ ∏ r ∈ Finset.Icc 1 N,
    (1 + y r * cexp (-((κ * m * N : ℕ) : ℂ) * (t : ℂ)) *
      cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))
  have hB_pert : ∀ m : ℕ,
      ‖B m - (1 + (Real.exp (-((κ * m * N : ℕ) : ℝ) * t) : ℂ) ^ N)‖ ≤
        CN * t * Real.exp (-((κ * m * N : ℕ) : ℝ) * t) := by
    intro m
    have h := block_perturbation_bound hN hκ hκ' hκle hy_inj hy_root ⟨N + 1, rfl⟩ m ht
    have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have heq : 1 - (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N + 1) *
        (Real.exp (-((κ * m * N : ℕ) : ℝ) * t) : ℂ) ^ N =
        1 + (Real.exp (-((κ * m * N : ℕ) : ℝ) * t) : ℂ) ^ N := by rw [hsign]; ring
    simpa only [B, CN, heq] using h
  have hB_ge : ∀ m : ℕ,
      1 + Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ^ N -
        CN * t * Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ≤ ‖B m‖ := by
    intro m
    set σm : ℝ := Real.exp (-((κ * m * N : ℕ) : ℝ) * t)
    have hp := hB_pert m
    have htri := norm_sub_norm_le ((1 : ℂ) + (σm : ℂ) ^ N) (B m)
    rw [norm_sub_rev] at htri
    have h1p : ‖(1 : ℂ) + (σm : ℂ) ^ N‖ = 1 + σm ^ N := by
      rw [← Complex.ofReal_pow, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h1p] at htri
    linarith
  have hrem_ge : ∀ n : ℕ, δ ^ (N - 1) ≤
      ‖∏ r ∈ Finset.Icc 1 (n % N),
        (1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)))‖ := by
    intro n
    rw [norm_prod]
    have hfac : ∀ r ∈ Finset.Icc 1 (n % N),
        δ ≤ ‖1 + y r * cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ))‖ := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrN : r ≤ N := le_of_lt ((Finset.mem_Icc.mp hr).2.trans_lt (Nat.mod_lt n (by omega)))
      have hs_nn : (0 : ℝ) ≤ ((κ * r - κ' : ℤ) : ℝ) := by
        have : κ' ≤ κ * r := hκle.trans (Nat.le_mul_of_pos_right κ hr1)
        exact_mod_cast (by omega : (0 : ℤ) ≤ (κ * r : ℤ) - (κ' : ℤ))
      let u : ℝ := Real.exp (-(((κ * (n / N) * N : ℕ) : ℝ) + ((κ * r - κ' : ℤ) : ℝ)) * t)
      have hu_eq : cexp (-((κ * (n / N) * N : ℕ) : ℂ) * (t : ℂ)) *
          cexp (-((κ * r - κ' : ℤ) : ℂ) * (t : ℂ)) = (u : ℂ) := by
        rw [← Complex.exp_add]; simp only [u, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [mul_assoc, hu_eq]
      refine hδ r (Finset.mem_Icc.mpr ⟨hr1, hrN⟩) u (Real.exp_pos _).le ?_
      simp only [u, Real.exp_le_one_iff]
      have : 0 ≤ (((κ * (n / N) * N : ℕ) : ℝ) + ((κ * r - κ' : ℤ) : ℝ)) * t := by positivity
      linarith
    have hmod_le : n % N ≤ N - 1 := by have := Nat.mod_lt n (by omega : 0 < N); omega
    calc δ ^ (N - 1) ≤ δ ^ (n % N) := pow_le_pow_of_le_one hδ_pos.le hδ_le1 hmod_le
      _ = ∏ _r ∈ Finset.Icc 1 (n % N), δ := by simp
      _ ≤ ∏ r ∈ Finset.Icc 1 (n % N), _ := by gcongr with r hr; exact hfac r hr
  constructor
  · -- First bound: `c₀ ≤ ‖P_n(t)‖`
    intro n
    rw [blockProd_split hN y hy_per n t, norm_mul, norm_prod]
    have hB_exp : ∀ m : ℕ, Real.exp (-2 * CN * t * Real.exp (-(a * (m : ℝ) * t))) ≤ ‖B m‖ := by
      intro m
      set σm : ℝ := Real.exp (-(a * (m : ℝ) * t))
      have hσ_eq : -((κ * m * N : ℕ) : ℝ) * t = -(a * (m : ℝ) * t) := by
        simp only [a]; push_cast; ring
      have hσ_le1 : σm ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hx_le : CN * t * σm ≤ 1 / 2 := by
        calc CN * t * σm ≤ CN * t * 1 := by gcongr
          _ ≤ 1 / 2 := by linarith
      have hx_nn : 0 ≤ CN * t * σm := by positivity
      have h1m : Real.exp (-2 * (CN * t * σm)) ≤ 1 - CN * t * σm := by
        rw [show -2 * (CN * t * σm) = -(2 * (CN * t * σm)) by ring, Real.exp_neg]
        have he : 1 + 2 * (CN * t * σm) ≤ Real.exp (2 * (CN * t * σm)) := by
          linarith [Real.add_one_le_exp (2 * (CN * t * σm))]
        have hinv : (Real.exp (2 * (CN * t * σm)))⁻¹ ≤ (1 + 2 * (CN * t * σm))⁻¹ :=
          inv_anti₀ (by positivity) he
        have hlin : (1 + 2 * (CN * t * σm))⁻¹ ≤ 1 - CN * t * σm := by
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          have hmul : (1 - CN * t * σm) * (1 + 2 * (CN * t * σm)) =
              1 + (CN * t * σm) * (1 - 2 * (CN * t * σm)) := by ring
          have hnn : 0 ≤ (CN * t * σm) * (1 - 2 * (CN * t * σm)) :=
            mul_nonneg hx_nn (by linarith)
          linarith
        linarith
      have hge := hB_ge m
      rw [hσ_eq] at hge
      have hpow_nn : 0 ≤ σm ^ N := pow_nonneg (Real.exp_pos _).le N
      have hring : -2 * CN * t * σm = -2 * (CN * t * σm) := by ring
      rw [hring]; linarith
    have hprod_ge : Real.exp (-4 * CN / a) ≤ ∏ m ∈ Finset.range (n / N), ‖B m‖ := by
      calc Real.exp (-4 * CN / a)
          = Real.exp (-2 * CN * (2 / a)) := by congr 1; ring
        _ ≤ Real.exp (-2 * CN * ∑ m ∈ Finset.range (n / N), t * Real.exp (-(a * (m : ℝ) * t))) := by
            apply Real.exp_le_exp.mpr
            have hs := sum_t_exp_le ha_pos ht hat (n / N)
            nlinarith
        _ = Real.exp (∑ m ∈ Finset.range (n / N), (-2 * CN * t * Real.exp (-(a * (m : ℝ) * t)))) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∏ m ∈ Finset.range (n / N), Real.exp (-2 * CN * t * Real.exp (-(a * (m : ℝ) * t))) :=
            Real.exp_sum ..
        _ ≤ ∏ m ∈ Finset.range (n / N), ‖B m‖ := by gcongr with m _; exact hB_exp m
    calc c₀ = Real.exp (-4 * CN / a) * δ ^ (N - 1) := rfl
      _ ≤ (∏ m ∈ Finset.range (n / N), ‖B m‖) * _ := by gcongr; exact hrem_ge n
  · -- Second bound: `c₀ * (5/4)^(n/N) ≤ ‖P_n(t)‖` for `n ≤ ε₀ / t`
    intro n hn
    rw [blockProd_split hN y hy_per n t, norm_mul, norm_prod]
    have hB_54 : ∀ m ∈ Finset.range (n / N), (5 / 4 : ℝ) ≤ ‖B m‖ := by
      intro m hm
      have hm_lt : m < n / N := Finset.mem_range.mp hm
      have hmN : (m : ℝ) * (N : ℝ) ≤ (n : ℝ) := by
        have h1 : m * N ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hm_lt.le
        exact_mod_cast h1
      have hmN_le : (m : ℝ) * (N : ℝ) * t ≤ ε₀ := by
        have h1 : (n : ℝ) * t ≤ ε₀ := (le_div_iff₀ ht).mp hn
        nlinarith
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ^ N := by
        rw [← Real.exp_nat_mul]
        have hlog : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
        rw [← hlog]
        apply Real.exp_le_exp.mpr
        have harg : (N : ℝ) * (-((κ * m * N : ℕ) : ℝ) * t) = -(a * ((m : ℝ) * (N : ℝ) * t)) := by
          simp only [a]; push_cast; ring
        have hae : a * ε₀ = Real.log 2 := by simp only [ε₀]; field_simp [ha_pos.ne']
        rw [harg]; nlinarith
      have hσ_le1 : Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ht.le)
      have hpert_le : CN * t * Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ≤ 1 / 4 := by
        calc CN * t * Real.exp (-((κ * m * N : ℕ) : ℝ) * t) ≤ CN * t * 1 := by gcongr
          _ ≤ 1 / 4 := by linarith
      linarith [hB_ge m]
    have hprod_54 : (5 / 4 : ℝ) ^ (n / N) ≤ ∏ m ∈ Finset.range (n / N), ‖B m‖ := by
      calc (5 / 4 : ℝ) ^ (n / N) = ∏ _m ∈ Finset.range (n / N), (5 / 4 : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ m ∈ Finset.range (n / N), ‖B m‖ := by gcongr with m hm; exact hB_54 m hm
    calc c₀ * (5 / 4 : ℝ) ^ (n / N)
        = (5 / 4 : ℝ) ^ (n / N) * c₀ := by ring
      _ ≤ (∏ m ∈ Finset.range (n / N), ‖B m‖) * δ ^ (N - 1) := by gcongr
      _ ≤ (∏ m ∈ Finset.range (n / N), ‖B m‖) * _ := by gcongr; exact hrem_ge n

/-- Helper for `7.9.34`: `t ↦ blockProd y κ κ' n t` is continuous. -/
private lemma continuous_blockProd (y : ℕ → ℂ) (κ κ' n : ℕ) :
    Continuous (fun t : ℝ ↦ blockProd y κ κ' n t) := by
  unfold blockProd
  fun_prop

set_option maxHeartbeats 400000 in
-- Dominated convergence with two-regime summable majorant and N-periodic doubling reindexing.
/-- Helper for `7.9.34`(B): doubling-denominator limit for `P_{n + shift}` (`shift ∈ {0, 1}`). -/
private lemma two_limit_principles_B_shift {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    {y : ℕ → ℂ} (hy_per : ∀ j : ℕ, y (j + N) = y j)
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (hy_root : ∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ (N + 1))
    {w : ℕ → ℝ → ℂ} {w0 : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw_bd : ∀ (n : ℕ) (t : ℝ), 0 < t → ‖w n t‖ ≤ Real.exp (-c * t * (n : ℝ) ^ 2))
    (hw_lim : ∀ n : ℕ, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)))
    (hw0_per : ∀ n : ℕ, w0 (n + N) = w0 n)
    (shift : ℕ) (hshift : shift = 0 ∨ shift = 1) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t / blockProd y κ κ' (n + shift) t) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' (n + shift) 0)) := by
  obtain ⟨⟨c₀, ε₀, t₀, hc₀_pos, hε₀_pos, ht₀_pos, hlo⟩, hP0_ne, hP0_double⟩ :=
    pochhammer_block_lower hN hκ hκ' hκle y hy_per hy_inj hy_root
  -- Summable majorant `bound n = c₀⁻¹ * (4/5)^(n/N) + c₀⁻¹ * exp(-(c ε₀ / 2) * n)`
  let bound1 : ℕ → ℝ := fun n ↦ c₀⁻¹ * (4 / 5 : ℝ) ^ (n / N)
  let bound2 : ℕ → ℝ := fun n ↦ c₀⁻¹ * (Real.exp (-(c * ε₀ / 2))) ^ n
  let bound : ℕ → ℝ := fun n ↦ bound1 n + bound2 n
  have hsum1 : Summable bound1 := by
    refine summable_of_sum_le (fun n ↦ by positivity) (c := c₀⁻¹ * ((N : ℝ) * 5)) fun s ↦ ?_
    let M : ℕ := s.sup id / N + 1
    have hsub : s ⊆ Finset.range (M * N) := by
      intro n hn
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      have hdiv : n / N ≤ s.sup id / N := Nat.div_le_div_right hle
      have hlt : n < (n / N + 1) * N := by
        have := Nat.div_add_mod n N; have := Nat.mod_lt n (by omega : 0 < N); nlinarith
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt (Nat.mul_le_mul_right N (by omega)))
    have h1 : ∑ n ∈ s, bound1 n ≤ ∑ n ∈ Finset.range (M * N), bound1 n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hblock : ∀ K : ℕ, ∑ n ∈ Finset.range (K * N), (4 / 5 : ℝ) ^ (n / N) =
        (N : ℝ) * ∑ j ∈ Finset.range K, (4 / 5 : ℝ) ^ j := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [show (K + 1) * N = K * N + N by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
        have htail : ∑ r ∈ Finset.range N, (4 / 5 : ℝ) ^ ((K * N + r) / N) =
            (N : ℝ) * (4 / 5 : ℝ) ^ K := by
          have hconst : ∀ r ∈ Finset.range N, (4 / 5 : ℝ) ^ ((K * N + r) / N) = (4 / 5 : ℝ) ^ K := by
            intro r hr
            have hrN : r < N := Finset.mem_range.mp hr
            have hdiv : (K * N + r) / N = K := by
              rw [add_comm, Nat.add_mul_div_right r K (by omega), Nat.div_eq_of_lt hrN, zero_add]
            rw [hdiv]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [htail]; ring
    have h2 : ∑ n ∈ Finset.range (M * N), bound1 n =
        c₀⁻¹ * ((N : ℝ) * ∑ j ∈ Finset.range M, (4 / 5 : ℝ) ^ j) := by
      simp only [bound1, ← Finset.mul_sum, hblock M]
    have hgeom : ∑ j ∈ Finset.range M, (4 / 5 : ℝ) ^ j ≤ 5 := by
      rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
      rw [show ((4 / 5 : ℝ) ^ M - 1) / (4 / 5 - 1) = 5 * (1 - (4 / 5 : ℝ) ^ M) by ring]
      have : 0 ≤ (4 / 5 : ℝ) ^ M := by positivity
      linarith
    have h3 : c₀⁻¹ * ((N : ℝ) * ∑ j ∈ Finset.range M, (4 / 5 : ℝ) ^ j) ≤ c₀⁻¹ * ((N : ℝ) * 5) := by
      gcongr
    linarith
  have hsum2 : Summable bound2 := by
    have hlt1 : Real.exp (-(c * ε₀ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left c₀⁻¹
  have hsum_bound : Summable bound := hsum1.add hsum2
  -- Pointwise convergence
  have hpt : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ w n t / blockProd y κ κ' (n + shift) t) (𝓝[>] (0 : ℝ))
      (𝓝 (w0 n / blockProd y κ κ' (n + shift) 0)) := fun n ↦
    (hw_lim n).div ((continuous_blockProd y κ κ' (n + shift)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (hP0_ne (n + shift))
  -- Eventually dominated by `bound` on `0 < t ≤ min t₀ (ε₀ / 2)`
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, ‖w n t / blockProd y κ κ' (n + shift) t‖ ≤ bound n := by
    let δt : ℝ := min t₀ (ε₀ / 2)
    have hδt_pos : 0 < δt := lt_min ht₀_pos (half_pos hε₀_pos)
    filter_upwards [Ioo_mem_nhdsGT hδt_pos] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
    have ht_eps : t ≤ ε₀ / 2 := ht.2.le.trans (min_le_right _ _)
    obtain ⟨hlo1, hlo2⟩ := hlo t ht_pos ht_le
    intro n
    rw [norm_div]
    by_cases hle : ((n + shift : ℕ) : ℝ) ≤ ε₀ / t
    · -- Case 1: `n + shift ≤ ε₀ / t`
      have hwn : ‖w n t‖ ≤ 1 :=
        (hw_bd n t ht_pos).trans (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ c * t * (n : ℝ) ^ 2 := by positivity
          linarith))
      have hdiv_le : n / N ≤ (n + shift) / N := Nat.div_le_div_right (Nat.le_add_right n shift)
      have hP_ge : c₀ * (5 / 4 : ℝ) ^ (n / N) ≤ ‖blockProd y κ κ' (n + shift) t‖ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hdiv_le) hc₀_pos.le).trans
          (hlo2 (n + shift) hle)
      have h1 : ‖w n t‖ / ‖blockProd y κ κ' (n + shift) t‖ ≤ bound1 n := by
        calc ‖w n t‖ / ‖blockProd y κ κ' (n + shift) t‖
            ≤ 1 / (c₀ * (5 / 4 : ℝ) ^ (n / N)) := by gcongr
          _ = c₀⁻¹ * (4 / 5 : ℝ) ^ (n / N) := by
              rw [one_div, mul_inv, ← inv_pow]; norm_num
      have h2 : 0 ≤ bound2 n := by positivity
      simp only [bound]; linarith
    · -- Case 2: `n + shift > ε₀ / t`
      push Not at hle
      have hnt : ε₀ / 2 ≤ (n : ℝ) * t := by
        have h1 : ε₀ < ((n : ℝ) + (shift : ℝ)) * t := by
          have := (div_lt_iff₀ ht_pos).mp hle; push_cast at this; linarith
        have hsh : (shift : ℝ) ≤ 1 := by rcases hshift with rfl | rfl <;> norm_num
        nlinarith
      have hwn : ‖w n t‖ ≤ (Real.exp (-(c * ε₀ / 2))) ^ n := by
        rw [← Real.exp_nat_mul]
        refine (hw_bd n t ht_pos).trans (Real.exp_le_exp.mpr ?_)
        have hmul : (n : ℝ) * (-(c * ε₀ / 2)) = -(c * (ε₀ / 2) * (n : ℝ)) := by ring
        rw [hmul]
        have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have : c * (ε₀ / 2) * (n : ℝ) ≤ c * ((n : ℝ) * t) * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnt hc.le) hn_nn
        nlinarith
      have h2 : ‖w n t‖ / ‖blockProd y κ κ' (n + shift) t‖ ≤ bound2 n := by
        calc ‖w n t‖ / ‖blockProd y κ κ' (n + shift) t‖
            ≤ (Real.exp (-(c * ε₀ / 2))) ^ n / c₀ := by gcongr; exact hlo1 (n + shift)
          _ = bound2 n := by simp only [bound2, div_eq_mul_inv, mul_comm]
      have h1 : 0 ≤ bound1 n := by positivity
      simp only [bound]; linarith
  have hlim := tendsto_tsum_of_dominated_convergence hsum_bound hpt hdom
  -- Evaluate `∑' n : ℕ, w0 n / P_{n + shift}(0) = 2 * ∑ r < N, w0 r / P_{r + shift}(0)`
  have hsum_val : (∑' n : ℕ, w0 n / blockProd y κ κ' (n + shift) 0) =
      2 * ∑ r ∈ Finset.range N, w0 r / blockProd y κ κ' (r + shift) 0 := by
    have hw0_mul : ∀ j r : ℕ, w0 (j * N + r) = w0 r := by
      intro j r; induction j with
      | zero => simp
      | succ j ih => rw [show (j + 1) * N + r = (j * N + r) + N by ring, hw0_per, ih]
    have hP0_mul : ∀ j r : ℕ,
        blockProd y κ κ' (j * N + r + shift) 0 = (2 : ℂ) ^ j * blockProd y κ κ' (r + shift) 0 := by
      intro j r; induction j with
      | zero => simp
      | succ j ih =>
        rw [show (j + 1) * N + r + shift = (j * N + r + shift) + N by ring, hP0_double, ih,
          pow_succ']; ring
    have hfull_sum : Summable (fun n : ℕ ↦ w0 n / blockProd y κ κ' (n + shift) 0) := by
      refine Summable.of_norm_bounded (g := bound) hsum_bound fun n ↦ ?_
      have hle : ‖w0 n / blockProd y κ κ' (n + shift) 0‖ ≤ bound n :=
        le_of_tendsto (hpt n).norm (hdom.mono fun t ht ↦ ht n)
      exact hle
    let e : (Σ _ : Fin N, ℕ) ≃ ℕ :=
      { toFun := fun p ↦ p.2 * N + p.1.1
        invFun := fun n ↦ ⟨⟨n % N, Nat.mod_lt n (by omega)⟩, n / N⟩
        left_inv := fun ⟨⟨r, hr⟩, j⟩ ↦ by
          apply Sigma.ext
          · apply Fin.ext; simp [Nat.mod_eq_of_lt hr]
          · simp only [heq_eq_eq]
            rw [add_comm, Nat.add_mul_div_right r j (by omega), Nat.div_eq_of_lt hr, zero_add]
        right_inv := fun n ↦ by
          dsimp only; rw [mul_comm]; exact Nat.div_add_mod n N }
    let term0 : ℕ → ℂ := fun n ↦ w0 n / blockProd y κ κ' (n + shift) 0
    have hsig : HasSum (fun p : Σ _ : Fin N, ℕ ↦ term0 (e p)) (∑' n : ℕ, term0 n) :=
      (e.hasSum_iff (f := term0)).mpr hfull_sum.hasSum
    have hinner : ∀ r : Fin N, HasSum (fun j : ℕ ↦ term0 (e ⟨r, j⟩))
        (2 * (w0 r.1 / blockProd y κ κ' (r.1 + shift) 0)) := by
      intro r
      have hgeom : HasSum (fun j : ℕ ↦ ((1 / 2 : ℂ) ^ j)) 2 := by
        have h := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
        rw [show (1 - (1 / 2 : ℂ))⁻¹ = 2 by norm_num] at h
        exact h
      have hm := hgeom.mul_right (w0 r.1 / blockProd y κ κ' (r.1 + shift) 0)
      refine hm.congr_fun fun j ↦ ?_
      change w0 (j * N + r.1) / blockProd y κ κ' (j * N + r.1 + shift) 0 = _
      rw [hw0_mul, hP0_mul]
      have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
      field_simp [hP0_ne (r.1 + shift), h2j]
      rw [mul_assoc, ← mul_pow]
      norm_num
    have hfin := hsig.sigma hinner
    rw [show (∑' n : ℕ, w0 n / blockProd y κ κ' (n + shift) 0) = ∑' n : ℕ, term0 n from rfl,
      hfin.unique (hasSum_fintype _), ← Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ w0 r / blockProd y κ κ' (r + shift) 0) N
  simpa only [hsum_val] using hlim

/-- **Proposition 7.9.34** (`p6:prop:twolimit`). The two limit principles (A) vanishing products
and (B) doubling denominators (both for `P_n` and for `P_{n+1}`). -/
theorem two_limit_principles {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    (y : ℕ → ℂ) (hy_per : ∀ j : ℕ, y (j + N) = y j)
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (w : ℕ → ℝ → ℂ) (w0 : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (hw_bd : ∀ (n : ℕ) (t : ℝ), 0 < t → ‖w n t‖ ≤ Real.exp (-c * t * (n : ℝ) ^ 2))
    (hw_lim : ∀ n : ℕ, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n))) :
    ((∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ N) →
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t * blockProd y κ κ' n t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0))) ∧
    ((∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ (N + 1)) →
      (∀ n : ℕ, w0 (n + N) = w0 n) →
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t / blockProd y κ κ' n t) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' n 0)) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t / blockProd y κ κ' (n + 1) t) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' (n + 1) 0))) := by
  constructor
  · -- Part (A): vanishing products
    intro hy_root
    obtain ⟨C, t₀, hC_pos, ht₀_pos, hbd⟩ :=
      pochhammer_block_bound hN hκ hκ' hκle y hy_per hy_inj hy_root
    -- `P_n(0) = 0` for `n ≥ N`
    have hP_zero : ∀ n : ℕ, N ≤ n → blockProd y κ κ' n 0 = 0 := by
      intro n hn
      rw [blockProd_split hN y hy_per n 0]
      have h0mem : 0 ∈ Finset.range (n / N) :=
        Finset.mem_range.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith))
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have hB0 : ∏ r ∈ Finset.Icc 1 N,
          (1 + y r * cexp (-((κ * 0 * N : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) *
            cexp (-((κ * r - κ' : ℤ) : ℂ) * ((0 : ℝ) : ℂ))) = 0 := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        have h := prod_one_add_roots hN hy_inj hy_root (1 : ℂ)
        have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by rw [← mul_pow]; norm_num
        simp only [mul_one, one_pow, hsign, sub_self] at h
        exact h
      rw [hB0, zero_mul, zero_mul]
    have hfin_eq : ∑ n ∈ Finset.range (2 * N), w0 n * blockProd y κ κ' n 0 =
        ∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0 := by
      rw [show 2 * N = N + N by ring, Finset.sum_range_add]
      have h0 : ∑ n ∈ Finset.range N, w0 (N + n) * blockProd y κ κ' (N + n) 0 = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by rw [hP_zero (N + n) (Nat.le_add_right N n), mul_zero]
      rw [h0, add_zero]
    -- Finite prefix converges
    have hprefix : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range (2 * N), w n t * blockProd y κ κ' n t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0)) := by
      rw [← hfin_eq]
      have hsum_tend : ∀ s : Finset ℕ,
          Tendsto (fun t : ℝ ↦ ∑ n ∈ s, w n t * blockProd y κ κ' n t)
            (𝓝[>] (0 : ℝ)) (𝓝 (∑ n ∈ s, w0 n * blockProd y κ κ' n 0)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp [tendsto_const_nhds]
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((hw_lim a).mul ((continuous_blockProd y κ κ' a).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds)).add ih
      exact hsum_tend (Finset.range (2 * N))
    -- Tail converges to 0 (`‖tail‖ ≤ (2 C / c) * t → 0`)
    have htail : Tendsto
        (fun t : ℝ ↦ ∑' k : ℕ, w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let δt : ℝ := min t₀ (1 / (2 * c))
      have hδt_pos : 0 < δt := lt_min ht₀_pos (by positivity)
      have hzero : Tendsto (fun t : ℝ ↦ (2 * C / c) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto (fun t : ℝ ↦ (2 * C / c) * t) (𝓝 (0 : ℝ)) (𝓝 ((2 * C / c) * 0)) :=
          (continuous_id.const_mul (2 * C / c)).continuousAt.tendsto
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
      filter_upwards [Ioo_mem_nhdsGT hδt_pos] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
      have hct : c * t ≤ 1 / 2 := by
        have h1 : t ≤ 1 / (2 * c) := ht.2.le.trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hc.le
        have h3 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc.ne']
        linarith
      obtain ⟨_, _, hbd2⟩ := hbd t ht_pos ht_le
      have hr_lt1 : Real.exp (-(c * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hgeom_sum : Summable (fun k : ℕ ↦ (C * t ^ 2) * (Real.exp (-(c * t))) ^ k) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left (C * t ^ 2)
      have hterm_bd : ∀ k : ℕ, ‖w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t‖ ≤
          (C * t ^ 2) * (Real.exp (-(c * t))) ^ k := by
        intro k
        rw [norm_mul, ← Real.exp_nat_mul]
        have h1 := hw_bd (k + 2 * N) t ht_pos
        have h2 := hbd2 (k + 2 * N) (Nat.le_add_left (2 * N) k)
        have h3 : Real.exp (-c * t * ((k + 2 * N : ℕ) : ℝ) ^ 2) ≤ Real.exp ((k : ℝ) * -(c * t)) := by
          apply Real.exp_le_exp.mpr
          have hk_le : (k : ℝ) ≤ ((k + 2 * N : ℕ) : ℝ) ^ 2 := by
            have hkn : k ≤ (k + 2 * N) ^ 2 := by nlinarith
            exact_mod_cast hkn
          have hct_pos : 0 ≤ c * t := by positivity
          nlinarith
        calc ‖w (k + 2 * N) t‖ * ‖blockProd y κ κ' (k + 2 * N) t‖
            ≤ Real.exp ((k : ℝ) * -(c * t)) * (C * t ^ 2) :=
              mul_le_mul (h1.trans h3) h2 (norm_nonneg _) (Real.exp_pos _).le
          _ = (C * t ^ 2) * Real.exp ((k : ℝ) * -(c * t)) := by ring
      have hsumm : Summable (fun k : ℕ ↦ ‖w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom_sum
      have h1m_ge : c * t / 2 ≤ 1 - Real.exp (-(c * t)) := by
        have h1 : 1 + c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
        rw [Real.exp_neg]
        have h2 : (Real.exp (c * t))⁻¹ ≤ (1 + c * t)⁻¹ := inv_anti₀ (by positivity) h1
        have h3 : (1 + c * t)⁻¹ ≤ 1 - c * t / 2 := by
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          have h4 : (1 - c * t / 2) * (1 + c * t) = 1 + c * t / 2 * (1 - c * t) := by ring
          have h5 : 0 ≤ c * t / 2 * (1 - c * t) := mul_nonneg (by positivity) (by linarith)
          linarith
        linarith
      calc ‖∑' k : ℕ, w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t‖
          ≤ ∑' k : ℕ, ‖w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t‖ :=
            norm_tsum_le_tsum_norm hsumm
        _ ≤ ∑' k : ℕ, (C * t ^ 2) * (Real.exp (-(c * t))) ^ k :=
            hsumm.tsum_le_tsum hterm_bd hgeom_sum
        _ = (C * t ^ 2) * (1 - Real.exp (-(c * t)))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1]
        _ ≤ (C * t ^ 2) * (c * t / 2)⁻¹ := by
            gcongr
        _ = (2 * C / c) * t := by field_simp [hc.ne', ht_pos.ne']
    have hsum_lim : Tendsto (fun t : ℝ ↦
        (∑ n ∈ Finset.range (2 * N), w n t * blockProd y κ κ' n t) +
          ∑' k : ℕ, w (k + 2 * N) t * blockProd y κ κ' (k + 2 * N) t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0)) := by
      simpa using hprefix.add htail
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    obtain ⟨hbd0, _, _⟩ := hbd t ht.1 ht.2.le
    have hr_lt1 : Real.exp (-(c * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [ht.1])
    have hsumm : Summable (fun n : ℕ ↦ w n t * blockProd y κ κ' n t) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ ↦ C * (Real.exp (-(c * t))) ^ n)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left C) fun n ↦ ?_
      rw [norm_mul, ← Real.exp_nat_mul]
      have h1 : Real.exp (-c * t * (n : ℝ) ^ 2) ≤ Real.exp ((n : ℝ) * -(c * t)) := by
        apply Real.exp_le_exp.mpr
        have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
        have hct_nn : 0 ≤ c * t := mul_nonneg hc.le ht.1.le
        nlinarith
      calc ‖w n t‖ * ‖blockProd y κ κ' n t‖
          ≤ Real.exp ((n : ℝ) * -(c * t)) * C :=
            mul_le_mul ((hw_bd n t ht.1).trans h1) (hbd0 n) (norm_nonneg _) (Real.exp_pos _).le
        _ = C * Real.exp ((n : ℝ) * -(c * t)) := by ring
    exact hsumm.sum_add_tsum_nat_add (2 * N)
  · -- Part (B): doubling denominators for `P_n` and `P_{n + 1}`
    intro hy_root hw0_per
    constructor
    · simpa only [add_zero] using
        two_limit_principles_B_shift hN hκ hκ' hκle hy_per hy_inj hy_root hc hw_bd hw_lim
          hw0_per 0 (Or.inl rfl)
    · exact two_limit_principles_B_shift hN hκ hκ' hκle hy_per hy_inj hy_root hc hw_bd hw_lim
        hw0_per 1 (Or.inr rfl)

end MockTheta.SeventeenFunctions
