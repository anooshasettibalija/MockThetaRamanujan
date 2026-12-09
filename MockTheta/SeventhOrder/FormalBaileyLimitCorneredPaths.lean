import Mathlib
import MockTheta.Counterparts.FullClausesLerchToFifthOrder
import MockTheta.Counterparts.WellDefinedAndFormal

/-!
# Formal limiting Bailey lemma over `ℤ[[q]]`; primitives along cornered paths

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.2 Bailey machinery (Theorem `p4:thm:bailey`, l. 10885–10899); §5.8 The period
integral (Zwegers 4.6) (Lemma `p4:lem:Hprimitive`, l. 12434–12438).

Two additions, for rows 5.2.6 and 5.8.6.

1. The limiting Bailey lemma as an exact identity of formal power series with **integer**
   coefficients, `ℤ[[q]]` (`PowerSeries ℤ`), with **no** analytic growth hypothesis on `α` or `β`:
   for a formal Bailey pair `Guarded2.BaileyPairFPS a α β` over `ℤ[[q]]` (declared in
   `MockTheta.Counterparts.WellDefinedAndFormal`),
   `∑_{n ≥ 0} a^n q^{n^2} β_n = (a q; q)_∞⁻¹ ∑_{n ≥ 0} a^n q^{n^2} α_n` in `ℤ[[q]]`, for any
   `a : PowerSeries ℤ` and in particular for `a = q^j`, `j : ℕ`. The proof goes through the formal
   Cauchy / Durfee-square identity `(a q; q)_∞ ∑_{m ≥ 0} a^m q^{m^2} / ((q)_m (a q)_m) = 1`.
2. Holomorphic primitives on `ℍ` and path independence for piecewise `C¹` paths **including paths
   with genuine corners**, formulated with one-sided (within) derivatives
   `derivWithin γ (Icc (t i.castSucc) (t i.succ))` on each closed subinterval, with the explicit
   cornered path `γ(s) = |s| + i` as a witness.

## Main declarations
* `MockTheta.SeventhOrder.qPochhammerInfMulXFPS` — `(a q; q)_∞ ∈ ℤ[[q]]`, proved to be a unit.
* `MockTheta.SeventhOrder.baileySumFPS` — the formal sum `∑_{n ≥ 0} a^n q^{n^2} s_n ∈ ℤ[[q]]`.
* `MockTheta.SeventhOrder.cauchySumFPS`, `MockTheta.SeventhOrder.cauchy_durfee_FPS` — the formal Cauchy /
  Durfee-square identity, for arbitrary `a : PowerSeries ℤ`.
* `MockTheta.SeventhOrder.bailey_limit_FPS`, `MockTheta.SeventhOrder.bailey_limit_FPS_cleared`,
  `MockTheta.SeventhOrder.bailey_limit_FPS_pow` — the formal limiting Bailey lemma over `ℤ[[q]]` (general
  `a`, cleared denominators, and `a = q^j`).
* `MockTheta.SeventhOrder.bailey_limit_FPS_unit_one` — instantiation on the unit Bailey pair
  `Guarded2.unitBaileyPairFPS_one`, so the hypothesis is satisfiable.
* `MockTheta.SeventhOrder.continuousOn_of_piecewise_differentiableOn` — continuity of a piecewise
  differentiable path.
* `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners` — primitives and path
  independence along cornered piecewise `C¹` paths in `ℍ`.
* `MockTheta.SeventhOrder.abs_add_I_satisfies_piecewiseC1_corners`, `MockTheta.SeventhOrder.abs_add_I_integral_corners`
  — the path `γ(s) = |s| + i` on `[0, 1]` (endpoint corner) and on `[-1, 1]` with partition
  `[-1, 0, 1]` (interior corner) satisfies every hypothesis, with the resulting integral evaluations.

## Numbered statements
None; the rows 5.2.6 and 5.8.6 are closed by `MockTheta.SeventhOrder.bailey_limit`
(`MockTheta.SeventhOrder.Bailey`) and `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive`
(`MockTheta.Kernel.UHPPrimitive`); this file adds variants of them. No existing declaration is
modified.

Coefficient ring. `bailey_limit_FPS`, `bailey_limit_FPS_cleared` and
`bailey_limit_FPS_pow` are proved over `ℤ[[q]]` (`PowerSeries ℤ`) only. The TeX (l. 10885–10899)
speaks of formal power series in `q` without naming the coefficient ring, so these theorems do not
cover Bailey pairs whose `α_n` or `β_n` have rational or complex coefficients (for example a factor
`1/2` or a root of unity). They are therefore a formal version of the TeX statement for integer
coefficients, not the TeX statement in full generality.
-/

open Complex Real Filter Topology Set

namespace MockTheta.SeventhOrder

/-! ============================================================================
    SECTION 1 — Row 5.2.6 (TeX l. 10885–10899):
    Limiting Bailey Lemma in `PowerSeries ℤ` (integer coefficients only) with NO analytic
    growth hypothesis
    ============================================================================ -/

section LimitingBaileyFPS

open MockTheta.Extras.Guarded2 (qPochhammerFPS qPochhammerFPS_mul_X_isUnit
  qPochhammerFPS_self_isUnit BaileyPairFPS unitAlphaOnePoly unitBetaPoly unitBaileyPairFPS_one)

private lemma coeff_X_pow_mul_zero_of_lt (n k : ℕ) (f : PSQ) (h : k < n) :
    PowerSeries.coeff k (PowerSeries.X ^ n * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr h hle).elim

private lemma coeff_mul_X_pow_zero_of_lt (n k : ℕ) (a f : PSQ) (h : k < n) :
    PowerSeries.coeff k (a * PowerSeries.X ^ n * f) = 0 := by
  rw [show a * PowerSeries.X ^ n * f = PowerSeries.X ^ n * (a * f) by ring]
  exact coeff_X_pow_mul_zero_of_lt n k (a * f) h

private lemma qPochhammerFPS_add (x q : PSQ) (m n : ℕ) :
    qPochhammerFPS x q (m + n) = qPochhammerFPS x q m * qPochhammerFPS (x * q ^ m) q n := by
  unfold qPochhammerFPS
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_add, mul_assoc]

private lemma qPochhammerFPS_mul_X_coeff_stable (a : PSQ) (N M : ℕ) (hNM : N < M) :
    PowerSeries.coeff N (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X M) =
      PowerSeries.coeff N (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (N + 1)) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hEq : M = N
    · subst hEq; rfl
    · have hlt : N < M := by omega
      have hstep : qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (M + 1) =
          qPochhammerFPS (a * PowerSeries.X) PowerSeries.X M -
            PowerSeries.X ^ (M + 1) * (a * qPochhammerFPS (a * PowerSeries.X) PowerSeries.X M) := by
        unfold qPochhammerFPS
        rw [Finset.prod_range_succ, pow_succ']
        ring
      rw [hstep, map_sub, coeff_X_pow_mul_zero_of_lt (M + 1) N _ (by omega), sub_zero]
      exact ih hlt

/-- Infinite `q`-Pochhammer symbol `(a q; q)_∞ = ∏_{k ≥ 0} (1 - a q^{k+1})` in `PowerSeries ℤ`
(`ℤ[[q]]`), well-defined for every `a : PowerSeries ℤ` since the `k`-th factor agrees with `1`
modulo `q^{k+1}`. -/
noncomputable def qPochhammerInfMulXFPS (a : PSQ) : PSQ :=
  PowerSeries.mk fun N ↦
    PowerSeries.coeff N (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (N + 1))

/-- Stabilization of the partial products `(a q; q)_M` to `(a q; q)_∞` in `ℤ[[q]]`. -/
theorem coeff_qPochhammerInfMulXFPS_eq (a : PSQ) (N M : ℕ) (hNM : N < M) :
    PowerSeries.coeff N (qPochhammerInfMulXFPS a) =
      PowerSeries.coeff N (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X M) := by
  rw [qPochhammerInfMulXFPS, PowerSeries.coeff_mk,
    qPochhammerFPS_mul_X_coeff_stable a N M hNM]

/-- Constant term of `(a q; q)_∞ ∈ ℤ[[q]]` is `1`. -/
theorem constantCoeff_qPochhammerInfMulXFPS (a : PSQ) :
    PowerSeries.constantCoeff (qPochhammerInfMulXFPS a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochhammerInfMulXFPS, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff]
  unfold qPochhammerFPS
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp [PowerSeries.constantCoeff_X]

/-- `(a q; q)_∞` is a unit in `ℤ[[q]]` for every `a : PowerSeries ℤ`. -/
theorem qPochhammerInfMulXFPS_isUnit (a : PSQ) : IsUnit (qPochhammerInfMulXFPS a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammerInfMulXFPS]
  exact isUnit_one

/-- Splitting identity `(a q; q)_∞ = (a q; q)_m · (a q^{m+1}; q)_∞` in `ℤ[[q]]`. -/
theorem qPochhammerInfMulXFPS_split (a : PSQ) (m : ℕ) :
    qPochhammerInfMulXFPS a =
      qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m *
        qPochhammerInfMulXFPS (a * PowerSeries.X ^ m) := by
  apply PowerSeries.ext; intro N
  rw [coeff_qPochhammerInfMulXFPS_eq a N (m + (N + 1)) (by omega),
    qPochhammerFPS_add (a * PowerSeries.X) PowerSeries.X m (N + 1)]
  have harg : a * PowerSeries.X * PowerSeries.X ^ m = (a * PowerSeries.X ^ m) * PowerSeries.X := by
    ring
  rw [harg, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  congr 1
  exact (coeff_qPochhammerInfMulXFPS_eq (a * PowerSeries.X ^ m) p.2 (N + 1) (by omega)).symm

/-- Formal power series sum `∑_{n ≥ 0} a^n q^{n^2} s_n ∈ ℤ[[q]]` for any `a : ℤ[[q]]` and any
sequence `s : ℕ → ℤ[[q]]` (with **no** growth condition on `s`). Since `n ≤ n^2` for all `n : ℕ`,
only indices `n ≤ N` (in fact `n^2 ≤ N`) can contribute to the coefficient of `q^N`. -/
noncomputable def baileySumFPS (a : PSQ) (s : ℕ → PSQ) : PSQ :=
  PowerSeries.mk fun N ↦
    ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (a ^ n * PowerSeries.X ^ (n ^ 2) * s n)

/-- Stabilization of the partial sums of `baileySumFPS a s`: for every degree `N` and truncation
`M` with `N < (M + 1)^2`, the `q^N`-coefficient equals that of the finite sum `∑_{n ≤ M}`. -/
theorem coeff_baileySumFPS_eq (a : PSQ) (s : ℕ → PSQ) (N M : ℕ) (hNM : N < (M + 1) ^ 2) :
    PowerSeries.coeff N (baileySumFPS a s) =
      PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), a ^ n * PowerSeries.X ^ (n ^ 2) * s n) := by
  rw [baileySumFPS, PowerSeries.coeff_mk, map_sum]
  have hzero : ∀ n : ℕ, N < n ^ 2 →
      PowerSeries.coeff N (a ^ n * PowerSeries.X ^ (n ^ 2) * s n) = 0 := fun n hn ↦
    coeff_mul_X_pow_zero_of_lt (n ^ 2) N (a ^ n) (s n) hn
  refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min N M + 1))
    (Finset.range_mono (by omega)) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm.trans
    (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min N M + 1))
      (Finset.range_mono (by omega)) (fun n hn ↦ ?_) (fun _ _ ↦ rfl))
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    have hgt : min N M + 1 ≤ n := by omega
    have hsq : N < n ^ 2 := by
      rcases le_total N M with h | h
      · rw [min_eq_left h] at hgt; nlinarith
      · rw [min_eq_right h] at hgt; nlinarith
    exact hzero n hsq
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    have hgt : min N M + 1 ≤ n := by omega
    have hsq : N < n ^ 2 := by
      rcases le_total N M with h | h
      · rw [min_eq_left h] at hgt; nlinarith
      · rw [min_eq_right h] at hgt; nlinarith
    exact hzero n hsq

/-! #### Substitution `z ↦ a * q` from `ℤ[[q]][[z]]` into `ℤ[[q]]` -/

/-- Ring homomorphism `substZMulX a : ℤ[[q]][[z]] →+* ℤ[[q]]` substituting `z ↦ a * q`.
Well-defined because `(a * q)^k` has `q`-order `≥ k`. -/
private noncomputable def substZMulXFun (a : PSQ) (g : PSQZ) : PSQ :=
  PowerSeries.mk fun N ↦
    ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff N ((a * PowerSeries.X) ^ k * PowerSeries.coeff k g)

private lemma coeff_substZMulXFun_eq (a : PSQ) (g : PSQZ) (N M : ℕ) (hNM : N ≤ M) :
    PowerSeries.coeff N (substZMulXFun a g) =
      ∑ k ∈ Finset.range (M + 1),
        PowerSeries.coeff N ((a * PowerSeries.X) ^ k * PowerSeries.coeff k g) := by
  rw [substZMulXFun, PowerSeries.coeff_mk]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
  rw [mul_pow]
  exact coeff_mul_X_pow_zero_of_lt k N (a ^ k) (PowerSeries.coeff k g) (by omega)

private lemma substZMulXFun_one (a : PSQ) : substZMulXFun a 1 = 1 := by
  apply PowerSeries.ext; intro N
  rw [substZMulXFun, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro k _ hk0
    simp [PowerSeries.coeff_one, hk0]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos N))

private lemma substZMulXFun_add (a : PSQ) (f g : PSQZ) :
    substZMulXFun a (f + g) = substZMulXFun a f + substZMulXFun a g := by
  apply PowerSeries.ext; intro N
  simp only [substZMulXFun, map_add, PowerSeries.coeff_mk, mul_add, Finset.sum_add_distrib]

private lemma substZMulXFun_mul (a : PSQ) (f g : PSQZ) :
    substZMulXFun a (f * g) = substZMulXFun a f * substZMulXFun a g := by
  apply PowerSeries.ext; intro N
  rw [PowerSeries.coeff_mul]
  have hRHS :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        PowerSeries.coeff p.1 (substZMulXFun a f) * PowerSeries.coeff p.2 (substZMulXFun a g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
          PowerSeries.coeff p.1 ((a * PowerSeries.X) ^ k₁ * PowerSeries.coeff k₁ f) *
            PowerSeries.coeff p.2 ((a * PowerSeries.X) ^ k₂ * PowerSeries.coeff k₂ g) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_substZMulXFun_eq a f p.1 N (by omega),
      coeff_substZMulXFun_eq a g p.2 N (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hRHS, Finset.sum_comm]
  have hswap :
      ∑ k₁ ∈ Finset.range (N + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ k₂ ∈ Finset.range (N + 1),
            PowerSeries.coeff p.1 ((a * PowerSeries.X) ^ k₁ * PowerSeries.coeff k₁ f) *
              PowerSeries.coeff p.2 ((a * PowerSeries.X) ^ k₂ * PowerSeries.coeff k₂ g) =
      ∑ k₁ ∈ Finset.range (N + 1), ∑ k₂ ∈ Finset.range (N + 1),
        PowerSeries.coeff N
          ((a * PowerSeries.X) ^ (k₁ + k₂) *
            (PowerSeries.coeff k₁ f * PowerSeries.coeff k₂ g)) := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [← PowerSeries.coeff_mul]
    congr 1; rw [pow_add]; ring
  rw [hswap]
  -- Group `(k₁, k₂)` by `k = k₁ + k₂`; terms with `k₁ + k₂ > N` vanish at `coeff N`.
  rw [substZMulXFun, PowerSeries.coeff_mk]
  have hLHS :
      ∑ k ∈ Finset.range (N + 1),
        PowerSeries.coeff N ((a * PowerSeries.X) ^ k * PowerSeries.coeff k (f * g)) =
      ∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        PowerSeries.coeff N
          ((a * PowerSeries.X) ^ (p.1 + p.2) *
            (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul k f g, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [hLHS]
  let F : ℕ × ℕ → ℤ := fun p ↦
    PowerSeries.coeff N
      ((a * PowerSeries.X) ^ (p.1 + p.2) * (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g))
  have hF_zero : ∀ p : ℕ × ℕ, N < p.1 + p.2 → F p = 0 := fun p hp ↦ by
    dsimp only [F]
    rw [mul_pow]
    exact coeff_mul_X_pow_zero_of_lt (p.1 + p.2) N (a ^ (p.1 + p.2)) _ hp
  rw [← Finset.sum_product']
  let S₁ : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1)).biUnion (fun k ↦ Finset.HasAntidiagonal.antidiagonal k)
  let S₂ : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ)
      (fun k ↦ Finset.HasAntidiagonal.antidiagonal k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp2
    exact hne (h1.symm.trans h2)
  have hbiU : (∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, F p) =
      ∑ p ∈ S₁, F p := (Finset.sum_biUnion hdisj).symm
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_biUnion, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hp ⊢
    obtain ⟨k, hk, hadd⟩ := hp
    omega
  rw [hbiU]
  refine Finset.sum_subset_zero_on_sdiff hsub (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_sdiff] at hp
  apply hF_zero p
  by_contra hle
  push Not at hle
  exact hp.2 (Finset.mem_biUnion.mpr
    ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)

private noncomputable def substZMulX (a : PSQ) : PSQZ →+* PSQ where
  toFun := substZMulXFun a
  map_one' := substZMulXFun_one a
  map_mul' := substZMulXFun_mul a
  map_zero' := by
    apply PowerSeries.ext; intro N
    simp [substZMulXFun]
  map_add' := substZMulXFun_add a

private lemma substZMulX_X (a : PSQ) : substZMulX a PowerSeries.X = a * PowerSeries.X := by
  apply PowerSeries.ext; intro N
  change PowerSeries.coeff N (substZMulXFun a PowerSeries.X) = _
  rw [substZMulXFun, PowerSeries.coeff_mk]
  cases N with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X]
  | succ N =>
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk1
      simp [PowerSeries.coeff_X, hk1]
    · intro h1; exfalso; exact h1 (Finset.mem_range.mpr (by omega))

private lemma substZMulX_C (a c : PSQ) : substZMulX a (PowerSeries.C c) = c := by
  apply PowerSeries.ext; intro N
  change PowerSeries.coeff N (substZMulXFun a (PowerSeries.C c)) = _
  rw [substZMulXFun, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [PowerSeries.coeff_C, hk0]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos N))

private lemma substZMulX_qPochZFin (a : PSQ) (m : ℕ) :
    substZMulX a (qPochZFin m) = qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m := by
  unfold qPochZFin qPochhammerFPS
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_one, map_mul, substZMulX_X, substZMulX_C]
  rfl

private lemma coeff_qPochZFin_stable' (k m N : ℕ) (hN : m < N) :
    PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin N)) =
      PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin (m + 1))) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hEq : N = m
    · subst hEq; rfl
    · have hmN : m < N := by omega
      have hstep : qPochZFin (N + 1) =
          qPochZFin N - PowerSeries.X * PowerSeries.C (PowerSeries.X ^ N) * qPochZFin N := by
        have hprod : qPochZFin (N + 1) =
            qPochZFin N * (1 - PowerSeries.X * PowerSeries.C (PowerSeries.X ^ N)) := by
          unfold qPochZFin
          rw [Finset.prod_range_succ]
          rfl
        rw [hprod]; ring
      rw [hstep, map_sub, map_sub]
      have hzero : PowerSeries.coeff m (PowerSeries.coeff k
          (PowerSeries.X * PowerSeries.C (PowerSeries.X ^ N) * qPochZFin N)) = 0 := by
        cases k with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ k =>
          rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
          exact coeff_X_pow_mul_zero_of_lt N m _ hmN
      rw [hzero, sub_zero]
      exact ih hmN

private lemma substZMulX_qPochZInf (a : PSQ) :
    substZMulX a qPochZInf = qPochhammerInfMulXFPS a := by
  apply PowerSeries.ext; intro N
  rw [coeff_qPochhammerInfMulXFPS_eq a N (N + 1) (Nat.lt_succ_self N),
    ← substZMulX_qPochZFin a (N + 1)]
  change PowerSeries.coeff N (substZMulXFun a qPochZInf) =
    PowerSeries.coeff N (substZMulXFun a (qPochZFin (N + 1)))
  rw [substZMulXFun, substZMulXFun, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  congr 1
  rw [qPochZInf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact (coeff_qPochZFin_stable' k p.2 (N + 1) (by omega)).symm

private lemma qPochPS_one_eq_qPochhammerFPS (m : ℕ) :
    qPochPS 1 m = qPochhammerFPS PowerSeries.X PowerSeries.X m := by
  unfold qPochPS qPochhammerFPS
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_add, pow_one]

private lemma invQPochPS_one_eq_inverse (m : ℕ) :
    invQPochPS 1 one_pos m = Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m) := by
  have hu : IsUnit (qPochhammerFPS PowerSeries.X PowerSeries.X m) := qPochhammerFPS_self_isUnit m
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu, ← qPochPS_one_eq_qPochhammerFPS, qPochPS_mul_invQPochPS]

private lemma isUnit_qPochZFin (m : ℕ) : IsUnit (qPochZFin m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hc : PowerSeries.constantCoeff (qPochZFin m) = 1 := by
    unfold qPochZFin
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  rw [hc]
  exact isUnit_one

private noncomputable def invQPochZFin (m : ℕ) : PSQZ :=
  ↑((isUnit_qPochZFin m).unit⁻¹)

private lemma scaleZ_invQPochZFin (m : ℕ) :
    scaleZ PowerSeries.X (invQPochZFin m) = invQPochZFinShift 1 m := by
  have h1 : qPochZFinShift 1 m * scaleZ PowerSeries.X (invQPochZFin m) = 1 := by
    have hq : qPochZFinShift 1 m = scaleZ PowerSeries.X (qPochZFin m) := by
      unfold qPochZFinShift; rw [pow_one]; rfl
    rw [hq, ← scaleZ_mul, invQPochZFin, (isUnit_qPochZFin m).mul_val_inv, scaleZ_one]
  exact (isUnit_qPochZFinShift 1 m).mul_left_cancel
    (h1.trans (isUnit_qPochZFinShift 1 m).mul_val_inv.symm)

private lemma substZMulX_invQPochZFin (a : PSQ) (m : ℕ) :
    substZMulX a (invQPochZFin m) =
      Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m) := by
  have hu := qPochhammerFPS_mul_X_isUnit a m
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu, ← substZMulX_qPochZFin a m, ← map_mul,
    invQPochZFin, (isUnit_qPochZFin m).mul_val_inv, map_one]

private noncomputable def cauchyTermUnshifted (m : ℕ) : PSQZ :=
  PowerSeries.X ^ m * PowerSeries.C (PowerSeries.X ^ (m ^ 2 - m) * invQPochPS 1 one_pos m) *
    invQPochZFin m

private lemma scaleZ_X_cauchyTermUnshifted (m : ℕ) :
    scaleZ PowerSeries.X (cauchyTermUnshifted m) = cauchyTermPS m := by
  have hscale_Xpow : ∀ n : ℕ, scaleZ PowerSeries.X (PowerSeries.X ^ n : PSQZ) =
      PowerSeries.X ^ n * PowerSeries.C (PowerSeries.X ^ n) := by
    intro n
    apply PowerSeries.ext; intro k
    rw [coeff_scaleZ, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · subst h1; simp
    · omega
    · have hlt : 0 < k - n := by omega
      rw [mul_zero, PowerSeries.coeff_C]
      exact (ite_eq_right_iff.mpr fun h0 ↦ (hlt.ne' h0).elim).symm
    · simp
  have hscale_C : ∀ c : PSQ, scaleZ PowerSeries.X (PowerSeries.C c) = PowerSeries.C c := by
    intro c
    apply PowerSeries.ext; intro k
    cases k <;> simp [coeff_scaleZ, PowerSeries.coeff_C]
  have hpow :
      PowerSeries.X ^ m * PowerSeries.X ^ (m ^ 2 - m) = (PowerSeries.X ^ (m ^ 2) : PSQ) := by
    rw [← pow_add]
    have hle : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    rw [Nat.add_sub_of_le hle]
  unfold cauchyTermUnshifted cauchyTermPS
  rw [scaleZ_mul, scaleZ_mul, hscale_Xpow m, hscale_C, scaleZ_invQPochZFin m]
  have hC : PowerSeries.C (PowerSeries.X ^ m) *
      PowerSeries.C (PowerSeries.X ^ (m ^ 2 - m) * invQPochPS 1 one_pos m) =
      PowerSeries.C (PowerSeries.X ^ (m ^ 2) * invQPochPS 1 one_pos m) := by
    rw [← map_mul, ← mul_assoc, hpow]
  calc PowerSeries.X ^ m * PowerSeries.C (PowerSeries.X ^ m) *
        PowerSeries.C (PowerSeries.X ^ (m ^ 2 - m) * invQPochPS 1 one_pos m) *
        invQPochZFinShift 1 m
      = PowerSeries.X ^ m *
          (PowerSeries.C (PowerSeries.X ^ m) *
            PowerSeries.C (PowerSeries.X ^ (m ^ 2 - m) * invQPochPS 1 one_pos m)) *
          invQPochZFinShift 1 m := by ring
    _ = PowerSeries.X ^ m * PowerSeries.C (PowerSeries.X ^ (m ^ 2) * invQPochPS 1 one_pos m) *
          invQPochZFinShift 1 m := by rw [hC]

private noncomputable def cauchyLHSUnshifted : PSQZ :=
  PowerSeries.mk fun N ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff N (cauchyTermUnshifted m)

private lemma scaleZ_X_injective : Function.Injective (scaleZ (PowerSeries.X : PSQ)) := by
  intro f g hfg
  apply PowerSeries.ext; intro k
  have hk := congrArg (PowerSeries.coeff k) hfg
  rw [coeff_scaleZ, coeff_scaleZ] at hk
  exact mul_left_cancel₀ (pow_ne_zero k PowerSeries.X_ne_zero) hk

private lemma cauchy_durfee_unshifted : qPochZInf * cauchyLHSUnshifted = 1 := by
  apply scaleZ_X_injective
  rw [scaleZ_mul, scaleZ_one]
  have h1 : scaleZ PowerSeries.X qPochZInf = qPochZInfShift 1 := by
    unfold qPochZInfShift; rw [pow_one]; rfl
  have h2 : scaleZ PowerSeries.X cauchyLHSUnshifted = cauchyLHSPS := by
    apply PowerSeries.ext; intro N
    rw [coeff_scaleZ, cauchyLHSUnshifted, cauchyLHSPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← coeff_scaleZ, scaleZ_X_cauchyTermUnshifted m]
  rw [h1, h2]
  exact cauchy_durfee_PS

/-- Formal power series LHS of Cauchy's Durfee-square identity at `z = a`:
`∑_{m ≥ 0} a^m q^{m^2} ((q)_m (a q)_m)⁻¹ ∈ ℤ[[q]]`. -/
noncomputable def cauchySumFPS (a : PSQ) : PSQ :=
  baileySumFPS a fun m ↦
    Ring.inverse
      (qPochhammerFPS PowerSeries.X PowerSeries.X m *
        qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m)

/-- Formal Cauchy / Durfee-square identity in `ℤ[[q]]` for arbitrary `a : PowerSeries ℤ`:
`(a q; q)_∞ · ∑_{m ≥ 0} a^m q^{m^2} / ((q)_m (a q)_m) = 1`. -/
theorem cauchy_durfee_FPS (a : PSQ) :
    qPochhammerInfMulXFPS a * cauchySumFPS a = 1 := by
  have hsub := congrArg (substZMulX a) cauchy_durfee_unshifted
  rw [map_mul, map_one, substZMulX_qPochZInf a] at hsub
  have hcauchy : substZMulX a cauchyLHSUnshifted = cauchySumFPS a := by
    apply PowerSeries.ext; intro N
    change PowerSeries.coeff N (substZMulXFun a cauchyLHSUnshifted) = _
    rw [substZMulXFun, PowerSeries.coeff_mk, cauchySumFPS, baileySumFPS, PowerSeries.coeff_mk]
    have hterm_z : ∀ m k : ℕ, k < m → PowerSeries.coeff k (cauchyTermUnshifted m) = 0 := by
      intro m k hkm
      unfold cauchyTermUnshifted
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hkm hle).elim
    have hswap :
        ∑ k ∈ Finset.range (N + 1),
          PowerSeries.coeff N ((a * PowerSeries.X) ^ k * PowerSeries.coeff k cauchyLHSUnshifted) =
        ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N (substZMulX a (cauchyTermUnshifted m)) := by
      have h1 :
          ∑ k ∈ Finset.range (N + 1),
            PowerSeries.coeff N ((a * PowerSeries.X) ^ k * PowerSeries.coeff k cauchyLHSUnshifted) =
          ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
            PowerSeries.coeff N
              ((a * PowerSeries.X) ^ k * PowerSeries.coeff k (cauchyTermUnshifted m)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [cauchyLHSUnshifted, PowerSeries.coeff_mk, Finset.mul_sum, map_sum]
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun m hm ↦ ?_)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
        rw [hterm_z m k (by omega), mul_zero, map_zero]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change _ = PowerSeries.coeff N (substZMulXFun a (cauchyTermUnshifted m))
      rw [substZMulXFun, PowerSeries.coeff_mk]
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    unfold cauchyTermUnshifted
    rw [map_mul, map_mul, map_pow, substZMulX_X, substZMulX_C, substZMulX_invQPochZFin a m,
      invQPochPS_one_eq_inverse m, mul_pow]
    have hle : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    have hpow :
        PowerSeries.X ^ m * PowerSeries.X ^ (m ^ 2 - m) = (PowerSeries.X ^ (m ^ 2) : PSQ) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hinv_mul :
        Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m) *
          Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m) =
        Ring.inverse
          (qPochhammerFPS PowerSeries.X PowerSeries.X m *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m) := by
      have hu1 := qPochhammerFPS_self_isUnit m
      have hu2 := qPochhammerFPS_mul_X_isUnit a m
      apply (hu1.mul hu2).mul_left_cancel
      rw [Ring.mul_inverse_cancel _ (hu1.mul hu2)]
      calc qPochhammerFPS PowerSeries.X PowerSeries.X m *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m *
            (Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m) *
              Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m))
          = (qPochhammerFPS PowerSeries.X PowerSeries.X m *
              Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m)) *
            (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m *
              Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m)) := by ring
        _ = 1 := by rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu2, mul_one]
    calc a ^ m * PowerSeries.X ^ m *
          (PowerSeries.X ^ (m ^ 2 - m) *
            Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m)) *
          Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m)
        = a ^ m * (PowerSeries.X ^ m * PowerSeries.X ^ (m ^ 2 - m)) *
            (Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m) *
              Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m)) := by ring
      _ = a ^ m * PowerSeries.X ^ (m ^ 2) *
            Ring.inverse
              (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                qPochhammerFPS (a * PowerSeries.X) PowerSeries.X m) := by rw [hpow, hinv_mul]
  rw [← hcauchy]
  exact hsub

/-- **Formal version of row 5.2.6 (`p4:thm:bailey`) over `ℤ[[q]]`, no growth hypothesis.**
For any `a : PowerSeries ℤ` and any formal Bailey pair `Guarded2.BaileyPairFPS a α β` over
`ℤ[[q]]`:
`∑_{n ≥ 0} a^n q^{n^2} β_n = (a q; q)_∞⁻¹ · ∑_{n ≥ 0} a^n q^{n^2} α_n` in `ℤ[[q]]`.
Only integer coefficients are covered: the TeX (l. 10885–10899) does not name the coefficient ring,
and Bailey pairs with rational or complex coefficients are not covered by this theorem. -/
theorem bailey_limit_FPS (a : PSQ) {α β : ℕ → PSQ}
    (hbp : BaileyPairFPS a α β) :
    baileySumFPS a β = Ring.inverse (qPochhammerInfMulXFPS a) * baileySumFPS a α := by
  apply PowerSeries.ext; intro N
  rw [baileySumFPS, PowerSeries.coeff_mk]
  -- Expand `β n` using `BaileyPairFPS`
  have hLHS1 :
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (a ^ n * PowerSeries.X ^ (n ^ 2) * β n) =
      ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
        PowerSeries.coeff N
          (a ^ n * PowerSeries.X ^ (n ^ 2) * α r *
            Ring.inverse
              (qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
                qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hbp n, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ring
  rw [hLHS1]
  -- Reindex `{(n, r) | r ≤ n ≤ N}` to `{(r, m) | r + m ≤ N}` and pad to `[0, N] × [0, N]`
  let G : ℕ → ℕ → ℤ := fun r m ↦
    PowerSeries.coeff N
      (a ^ (r + m) * PowerSeries.X ^ ((r + m) ^ 2) * α r *
        Ring.inverse
          (qPochhammerFPS PowerSeries.X PowerSeries.X m *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m)))
  have hG_zero : ∀ r m : ℕ, N < r + m → G r m = 0 := fun r m hrm ↦ by
    dsimp only [G]
    have hle : r + m ≤ (r + m) ^ 2 := Nat.le_self_pow (by norm_num) (r + m)
    rw [show a ^ (r + m) * PowerSeries.X ^ ((r + m) ^ 2) * α r *
          Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m)) =
        PowerSeries.X ^ ((r + m) ^ 2) *
          (a ^ (r + m) * α r *
            Ring.inverse (qPochhammerFPS PowerSeries.X PowerSeries.X m *
              qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m))) by ring]
    exact coeff_X_pow_mul_zero_of_lt ((r + m) ^ 2) N _ (by omega)
  have hreindex :
      ∑ n ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (n + 1),
        PowerSeries.coeff N
          (a ^ n * PowerSeries.X ^ (n ^ 2) * α r *
            Ring.inverse
              (qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
                qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r))) =
      ∑ r ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), G r m := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.range (n + 1),
          PowerSeries.coeff N
            (a ^ n * PowerSeries.X ^ (n ^ 2) * α r *
              Ring.inverse
                (qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
                  qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p.1 p.2 := by
      intro n _
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r m ↦ G r m) n]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrn
      have h2 : 2 * r + (n - r) = n + r := by omega
      dsimp only [G]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hinner]
    let S₁ : Finset (ℕ × ℕ) :=
      (Finset.range (N + 1)).biUnion (fun n ↦ Finset.HasAntidiagonal.antidiagonal n)
    let S₂ : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ)
        (fun n ↦ Finset.HasAntidiagonal.antidiagonal n) := by
      intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp2
      exact hne (h1.symm.trans h2)
    have hsub : S₁ ⊆ S₂ := by
      intro p hp
      simp only [S₁, S₂, Finset.mem_biUnion, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hp ⊢
      obtain ⟨n, hn, hadd⟩ := hp
      omega
    rw [← Finset.sum_biUnion hdisj, ← Finset.sum_product']
    refine Finset.sum_subset_zero_on_sdiff hsub (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_sdiff] at hp
    apply hG_zero p.1 p.2
    by_contra hle
    push Not at hle
    exact hp.2 (Finset.mem_biUnion.mpr
      ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)
  rw [hreindex]
  -- Evaluate each inner `m`-sum via `cauchy_durfee_FPS (a * X^{2r})`
  have hinner_eval : ∀ r : ℕ,
      ∑ m ∈ Finset.range (N + 1), G r m =
        PowerSeries.coeff N
          (Ring.inverse (qPochhammerInfMulXFPS a) * (a ^ r * PowerSeries.X ^ (r ^ 2) * α r)) := by
    intro r
    set A : PSQ := a * PowerSeries.X ^ (2 * r)
    have hterm : ∀ m : ℕ,
        a ^ (r + m) * PowerSeries.X ^ ((r + m) ^ 2) * α r *
          Ring.inverse
            (qPochhammerFPS PowerSeries.X PowerSeries.X m *
              qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m)) =
        (a ^ r * PowerSeries.X ^ (r ^ 2) * α r *
          Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r))) *
          (A ^ m * PowerSeries.X ^ (m ^ 2) *
            Ring.inverse
              (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m)) := by
      intro m
      have hpow : a ^ (r + m) * PowerSeries.X ^ ((r + m) ^ 2) =
          (a ^ r * PowerSeries.X ^ (r ^ 2)) * (A ^ m * PowerSeries.X ^ (m ^ 2)) := by
        simp only [A, mul_pow, ← pow_mul]
        rw [show (r + m) ^ 2 = r ^ 2 + 2 * r * m + m ^ 2 by ring, pow_add, pow_add, pow_add]
        ring
      have hsplit : qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m) =
          qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) *
            qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m := by
        rw [qPochhammerFPS_add]
        have harg : a * PowerSeries.X * PowerSeries.X ^ (2 * r) = A * PowerSeries.X := by
          simp only [A]; ring
        rw [harg]
      have hinv :
          Ring.inverse
            (qPochhammerFPS PowerSeries.X PowerSeries.X m *
              qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m)) =
          Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
            Ring.inverse
              (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m) := by
        have hu0 := qPochhammerFPS_mul_X_isUnit a (2 * r)
        have hu1 := (qPochhammerFPS_self_isUnit m).mul (qPochhammerFPS_mul_X_isUnit A m)
        have hd_eq :
            qPochhammerFPS PowerSeries.X PowerSeries.X m *
              qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r + m) =
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) *
              (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m) := by
          rw [hsplit]; ring
        rw [hd_eq]
        apply (hu0.mul hu1).mul_left_cancel
        rw [Ring.mul_inverse_cancel _ (hu0.mul hu1)]
        symm
        calc qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) *
              (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m) *
              (Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
                Ring.inverse
                  (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                    qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m))
            = (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) *
                Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r))) *
              ((qPochhammerFPS PowerSeries.X PowerSeries.X m *
                  qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m) *
                Ring.inverse
                  (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                    qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m)) := by ring
          _ = 1 := by rw [Ring.mul_inverse_cancel _ hu0, Ring.mul_inverse_cancel _ hu1, mul_one]
      rw [hpow, hinv]; ring
    have hsum_m :
        ∑ m ∈ Finset.range (N + 1), G r m =
          PowerSeries.coeff N
            ((a ^ r * PowerSeries.X ^ (r ^ 2) * α r *
              Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r))) *
              cauchySumFPS A) := by
      have h1 :
          ∑ m ∈ Finset.range (N + 1), G r m =
            PowerSeries.coeff N
              ((a ^ r * PowerSeries.X ^ (r ^ 2) * α r *
                Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r))) *
                ∑ m ∈ Finset.range (N + 1),
                  A ^ m * PowerSeries.X ^ (m ^ 2) *
                    Ring.inverse
                      (qPochhammerFPS PowerSeries.X PowerSeries.X m *
                        qPochhammerFPS (A * PowerSeries.X) PowerSeries.X m)) := by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [G]
        rw [hterm m]
      rw [h1, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      congr 1
      have hlt : p.2 < (N + 1) ^ 2 := by nlinarith
      exact (coeff_baileySumFPS_eq A _ p.2 N hlt).symm
    rw [hsum_m]
    -- Use `cauchySumFPS A = (A q; q)_∞⁻¹` and `(a q)_{2r}⁻¹ · (A q; q)_∞⁻¹ = (a q; q)_∞⁻¹`
    have hcauchyA : cauchySumFPS A = Ring.inverse (qPochhammerInfMulXFPS A) := by
      have hu := qPochhammerInfMulXFPS_isUnit A
      apply hu.mul_left_cancel
      rw [cauchy_durfee_FPS A, Ring.mul_inverse_cancel _ hu]
    have hprod_inv :
        Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
          Ring.inverse (qPochhammerInfMulXFPS A) =
        Ring.inverse (qPochhammerInfMulXFPS a) := by
      have hu := qPochhammerInfMulXFPS_isUnit a
      have hu1 := qPochhammerFPS_mul_X_isUnit a (2 * r)
      have hu2 := qPochhammerInfMulXFPS_isUnit A
      apply hu.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ hu, qPochhammerInfMulXFPS_split a (2 * r)]
      change qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) * qPochhammerInfMulXFPS A *
          (Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
            Ring.inverse (qPochhammerInfMulXFPS A)) = 1
      calc qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) * qPochhammerInfMulXFPS A *
            (Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
              Ring.inverse (qPochhammerInfMulXFPS A))
          = (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r) *
              Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r))) *
            (qPochhammerInfMulXFPS A * Ring.inverse (qPochhammerInfMulXFPS A)) := by ring
        _ = 1 := by rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu2, mul_one]
    congr 1
    rw [hcauchyA]
    calc a ^ r * PowerSeries.X ^ (r ^ 2) * α r *
          Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
          Ring.inverse (qPochhammerInfMulXFPS A)
        = (Ring.inverse (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * r)) *
            Ring.inverse (qPochhammerInfMulXFPS A)) *
          (a ^ r * PowerSeries.X ^ (r ^ 2) * α r) := by ring
      _ = Ring.inverse (qPochhammerInfMulXFPS a) * (a ^ r * PowerSeries.X ^ (r ^ 2) * α r) := by
          rw [hprod_inv]
  simp_rw [hinner_eval]
  rw [← map_sum, ← Finset.mul_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  congr 1
  have hlt : p.2 < (N + 1) ^ 2 := by nlinarith
  exact (coeff_baileySumFPS_eq a α p.2 N hlt).symm

/-- **Formal version of row 5.2.6 (`p4:thm:bailey`), cleared denominators, over `ℤ[[q]]`.**
`(a q; q)_∞ · ∑_{n ≥ 0} a^n q^{n^2} β_n = ∑_{n ≥ 0} a^n q^{n^2} α_n` in `ℤ[[q]]` (integer
coefficients only; Bailey pairs with rational or complex coefficients are not covered). -/
theorem bailey_limit_FPS_cleared (a : PSQ) {α β : ℕ → PSQ}
    (hbp : BaileyPairFPS a α β) :
    qPochhammerInfMulXFPS a * baileySumFPS a β = baileySumFPS a α := by
  rw [bailey_limit_FPS a hbp, ← mul_assoc,
    Ring.mul_inverse_cancel _ (qPochhammerInfMulXFPS_isUnit a), one_mul]

/-- **Formal version of row 5.2.6 (`p4:thm:bailey`) at `a = q^j`, over `ℤ[[q]]`.**
For any `j : ℕ` (covering `j ∈ {0, 1, 2}` of TeX l. 10894 and all `j : ℕ`) and any formal Bailey
pair `Guarded2.BaileyPairFPS (q^j) α β` in `ℤ[[q]]`, with no analytic growth hypothesis:
`∑_{n ≥ 0} (q^j)^n q^{n^2} β_n = (q^{j+1}; q)_∞⁻¹ · ∑_{n ≥ 0} (q^j)^n q^{n^2} α_n`.
This is the TeX specialisation `a = q^j` for integer coefficients only: the TeX (l. 10885–10899)
does not name the coefficient ring, and Bailey pairs with rational or complex coefficients are not
covered. -/
theorem bailey_limit_FPS_pow (j : ℕ) {α β : ℕ → PSQ}
    (hbp : BaileyPairFPS (PowerSeries.X ^ j) α β) :
    baileySumFPS (PowerSeries.X ^ j) β =
      Ring.inverse (qPochhammerInfMulXFPS (PowerSeries.X ^ j)) *
        baileySumFPS (PowerSeries.X ^ j) α :=
  bailey_limit_FPS (PowerSeries.X ^ j) hbp

/-- Non-vacuity witness: instantiating `bailey_limit_FPS` on the `a = 1` (`j = 0`) unit Bailey pair
`Guarded2.unitBaileyPairFPS_one` yields `(q; q)_∞ = ∑_{n ≥ 0} q^{n^2} α_n^{unit}` in `ℤ[[q]]`. -/
theorem bailey_limit_FPS_unit_one :
    qPochhammerInfMulXFPS 1 =
      baileySumFPS 1 (fun r ↦ (unitAlphaOnePoly r : PowerSeries ℤ)) := by
  have h := bailey_limit_FPS_cleared 1 unitBaileyPairFPS_one
  have hβ : baileySumFPS 1 (fun n ↦ (unitBetaPoly n : PowerSeries ℤ)) = 1 := by
    apply PowerSeries.ext; intro N
    rw [baileySumFPS, PowerSeries.coeff_mk]
    rw [Finset.sum_eq_single 0]
    · simp [unitBetaPoly, PowerSeries.coeff_one]
    · intro n _ hn0
      cases n with
      | zero => exact absurd rfl hn0
      | succ k => simp [unitBetaPoly]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos N))
  rw [hβ, mul_one] at h
  exact h

end LimitingBaileyFPS

/-! ============================================================================
    SECTION 2 — Row 5.8.6 (TeX l. 12434–12438):
    Piecewise `C¹` Path Integral on `ℍ` Holding at Corners (`derivWithin`)
    ============================================================================ -/

section PiecewiseC1Corners

/-- A function `γ : ℝ → ℂ` that is differentiable within each closed subinterval
`[t_i, t_{i+1}]` of a monotone partition `t₀ ≤ t₁ ≤ ... ≤ t_m` is automatically continuous on the
entire closed interval `[t₀, t_m]`. -/
theorem continuousOn_of_piecewise_differentiableOn {m : ℕ} {t : Fin (m + 1) → ℝ} {γ : ℝ → ℂ}
    (ht : Monotone t)
    (hdiff : ∀ i : Fin m, DifferentiableOn ℝ γ (Icc (t i.castSucc) (t i.succ))) :
    ContinuousOn γ (Icc (t 0) (t (Fin.last m))) := by
  induction m with
  | zero =>
    have h0 : Fin.last 0 = 0 := rfl
    rw [h0, Icc_self]
    exact continuousOn_singleton γ (t 0)
  | succ m ih =>
    let t' : Fin (m + 1) → ℝ := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun j₁ j₂ hle ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hle)
    have hdiff' : ∀ i : Fin m, DifferentiableOn ℝ γ (Icc (t' i.castSucc) (t' i.succ)) := fun i ↦ by
      have h1 : t' i.castSucc = t i.castSucc.castSucc := rfl
      have h2 : t' i.succ = t i.castSucc.succ := by
        simp only [t', Fin.castSucc_succ]
      rw [h1, h2]
      exact hdiff i.castSucc
    have hprev : ContinuousOn γ (Icc (t 0) (t (Fin.last m).castSucc)) := ih ht' hdiff'
    have hlast : ContinuousOn γ (Icc (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) := by
      simpa only [Fin.succ_last] using (hdiff (Fin.last m)).continuousOn
    have hunion : Icc (t 0) (t (Fin.last (m + 1))) =
        Icc (t 0) (t (Fin.last m).castSucc) ∪
          Icc (t (Fin.last m).castSucc) (t (Fin.last (m + 1))) := by
      have h1 : t 0 ≤ t (Fin.last m).castSucc := ht (Fin.zero_le _)
      have h2 : t (Fin.last m).castSucc ≤ t (Fin.last (m + 1)) := ht (Fin.le_last _)
      exact (Icc_union_Icc_eq_Icc h1 h2).symm
    rw [hunion]
    exact hprev.union_of_isClosed hlast isClosed_Icc isClosed_Icc

/-- **Row 5.8.6 (`p4:lem:Hprimitive`, piecewise `C¹` paths with corners).**
Every holomorphic function `f : ℍ → ℂ` has a holomorphic primitive `F : ℍ → ℂ` with `deriv F = f`
on `ℍ` such that, for any monotone partition `t₀ ≤ t₁ ≤ ... ≤ t_m` (in particular any strictly
increasing partition `a = t₀ < t₁ < ... < t_m = b`) and any path `γ : ℝ → ℂ` mapping
`[t₀, t_m]` into `ℍ` that is differentiable within each closed piece `I_i = [t_i, t_{i+1}]`
(hence automatically continuous on `[t₀, t_m]`) with continuous one-sided / within derivative
`derivWithin γ I_i` on `I_i`:
`∑ i : Fin m, ∫ s in t_i..t_{i+1}, f (γ s) * derivWithin γ [t_i, t_{i+1}] s =`
`  F (γ (t_m)) - F (γ (t_0))`.

Unlike conjunct 4 of `upperHalfPlane_hasPrimitive_piecewiseC1` (which used two-sided `deriv γ`
and therefore excluded genuine corners), using `derivWithin γ (Icc (t i.castSucc) (t i.succ))`
covers polygonal and cornered paths such as `γ(s) = |s| + i` (see
`abs_add_I_satisfies_piecewiseC1_corners`). -/
theorem upperHalfPlane_hasPrimitive_piecewiseC1_corners {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → deriv F z = f z) ∧
      (∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (γ : ℝ → ℂ),
        Monotone t →
        (∀ s ∈ Icc (t 0) (t (Fin.last m)), 0 < (γ s).im) →
        (∀ i : Fin m, DifferentiableOn ℝ γ (Icc (t i.castSucc) (t i.succ))) →
        (∀ i : Fin m, ContinuousOn (derivWithin γ (Icc (t i.castSucc) (t i.succ)))
          (Icc (t i.castSucc) (t i.succ))) →
        (∑ i : Fin m,
          ∫ s in (t i.castSucc)..(t i.succ),
            f (γ s) * derivWithin γ (Icc (t i.castSucc) (t i.succ)) s) =
          F (γ (t (Fin.last m))) - F (γ (t 0))) := by
  obtain ⟨F, hF, hderiv, _⟩ := upperHalfPlane_hasPrimitive hf
  have huhp_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hderF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z := fun z hz ↦ by
    rw [← hderiv z hz]
    exact (hF.differentiableAt (huhp_open.mem_nhds hz)).hasDerivAt
  refine ⟨F, hF, hderiv, ?_⟩
  intro m t γ ht huhp hdiff hderiv_cont
  have hseg : ∀ i : Fin m,
      (∫ s in (t i.castSucc)..(t i.succ),
        f (γ s) * derivWithin γ (Icc (t i.castSucc) (t i.succ)) s) =
        F (γ (t i.succ)) - F (γ (t i.castSucc)) := by
    intro i
    have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
    have hsub_Icc : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
      Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
    have hcont_i : ContinuousOn γ (Icc (t i.castSucc) (t i.succ)) := (hdiff i).continuousOn
    have hcomp : ContinuousOn (fun s ↦ F (γ s)) (Icc (t i.castSucc) (t i.succ)) := fun s hs ↦
      (hderF _ (huhp s (hsub_Icc hs))).continuousAt.comp_continuousWithinAt (hcont_i s hs)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcomp ?_ ?_
    · intro s hs
      have hmem_nhds : Icc (t i.castSucc) (t i.succ) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hγ_diff : DifferentiableAt ℝ γ s := (hdiff i).differentiableAt hmem_nhds
      have hdw : derivWithin γ (Icc (t i.castSucc) (t i.succ)) s = deriv γ s :=
        derivWithin_of_mem_nhds hmem_nhds
      have hγs : HasDerivAt γ (derivWithin γ (Icc (t i.castSucc) (t i.succ)) s) s := by
        rw [hdw]; exact hγ_diff.hasDerivAt
      exact (hderF _ (huhp s (hsub_Icc (Ioo_subset_Icc_self hs)))).comp s hγs
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hle]
      exact (hf.continuousOn.comp hcont_i fun s hs ↦ huhp s (hsub_Icc hs)).mul (hderiv_cont i)
  simp_rw [hseg]
  have hfin_tele : ∀ (n : ℕ) (g : Fin (n + 1) → ℂ),
      (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hcongr : (∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc)) =
          ∑ i : Fin n, ((fun j : Fin (n + 1) ↦ g j.castSucc) i.succ -
            (fun j : Fin (n + 1) ↦ g j.castSucc) i.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Fin.castSucc_succ]
      rw [hcongr, ih (fun j ↦ g j.castSucc)]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      rw [hlast, h0]; ring
  exact hfin_tele m (fun j ↦ F (γ (t j)))

/-- **Witness lemma for row 5.8.6:** the cornered path `γ(s) = |s| + i` (whose two-sided
derivative `deriv γ` fails `ContinuousOn (deriv γ) (Icc 0 1)` at the corner `0`) satisfies every
hypothesis of `upperHalfPlane_hasPrimitive_piecewiseC1_corners`:
1. On `[0, 1]` with strictly increasing partition `t₁ = ![0, 1]` (endpoint corner at `0`), with
   `derivWithin γ (Icc 0 1) s = 1` for all `s ∈ Icc 0 1`;
2. On `[-1, 1]` with strictly increasing partition `t₂ = ![-1, 0, 1]` (interior corner at `0`),
   with `derivWithin γ (Icc (-1) 0) s = -1` on `[-1, 0]` and `derivWithin γ (Icc 0 1) s = 1` on
   `[0, 1]`. -/
theorem abs_add_I_satisfies_piecewiseC1_corners :
    let γ : ℝ → ℂ := fun s ↦ ((|s| : ℝ) : ℂ) + Complex.I
    let t₁ : Fin 2 → ℝ := ![0, 1]
    let t₂ : Fin 3 → ℝ := ![-1, 0, 1]
    -- Step 1: `[0, 1]` with endpoint corner at `0`
    (StrictMono t₁ ∧
     Monotone t₁ ∧
     ContinuousOn γ (Icc (t₁ 0) (t₁ (Fin.last 1))) ∧
     (∀ s ∈ Icc (t₁ 0) (t₁ (Fin.last 1)), 0 < (γ s).im) ∧
     (∀ i : Fin 1, DifferentiableOn ℝ γ (Icc (t₁ i.castSucc) (t₁ i.succ))) ∧
     (∀ i : Fin 1, ContinuousOn (derivWithin γ (Icc (t₁ i.castSucc) (t₁ i.succ)))
       (Icc (t₁ i.castSucc) (t₁ i.succ))) ∧
     (∀ s ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) s = 1)) ∧
    -- Step 2: `[-1, 1]` with interior corner at `0`
    (StrictMono t₂ ∧
     Monotone t₂ ∧
     ContinuousOn γ (Icc (t₂ 0) (t₂ (Fin.last 2))) ∧
     (∀ s ∈ Icc (t₂ 0) (t₂ (Fin.last 2)), 0 < (γ s).im) ∧
     (∀ i : Fin 2, DifferentiableOn ℝ γ (Icc (t₂ i.castSucc) (t₂ i.succ))) ∧
     (∀ i : Fin 2, ContinuousOn (derivWithin γ (Icc (t₂ i.castSucc) (t₂ i.succ)))
       (Icc (t₂ i.castSucc) (t₂ i.succ))) ∧
     (∀ s ∈ Icc (-1 : ℝ) 0, derivWithin γ (Icc (-1) 0) s = -1)) := by
  dsimp only
  set γ : ℝ → ℂ := fun s ↦ ((|s| : ℝ) : ℂ) + Complex.I
  set t₁ : Fin 2 → ℝ := ![0, 1]
  set t₂ : Fin 3 → ℝ := ![-1, 0, 1]
  have hpos_piece : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ 1 (Icc 0 1) s := by
    intro s hs
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ (x : ℂ) + Complex.I) 1 (Icc 0 1) s :=
      (((hasDerivAt_id s).ofReal_comp).add_const Complex.I).hasDerivWithinAt
    refine hlin.congr (fun x hx ↦ ?_) ?_
    · simp [γ, abs_of_nonneg hx.1]
    · simp [γ, abs_of_nonneg hs.1]
  have hpos_dw : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) s = 1 := fun s hs ↦
    (hpos_piece s hs).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
  have hpos_diff : DifferentiableOn ℝ γ (Icc (0 : ℝ) 1) := fun s hs ↦
    (hpos_piece s hs).differentiableWithinAt
  have hpos_cont_dw : ContinuousOn (derivWithin γ (Icc (0 : ℝ) 1)) (Icc 0 1) :=
    continuousOn_const.congr fun s hs ↦ hpos_dw s hs
  have hneg_piece : ∀ s ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt γ (-1) (Icc (-1) 0) s := by
    intro s hs
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ ((-x : ℝ) : ℂ) + Complex.I) (-1) (Icc (-1) 0) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
      simpa using (h1.ofReal_comp).add_const Complex.I |>.hasDerivWithinAt
    refine hlin.congr (fun x hx ↦ ?_) ?_
    · simp [γ, abs_of_nonpos hx.2]
    · simp [γ, abs_of_nonpos hs.2]
  have hneg_dw : ∀ s ∈ Icc (-1 : ℝ) 0, derivWithin γ (Icc (-1) 0) s = -1 := fun s hs ↦
    (hneg_piece s hs).derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)
  have hneg_diff : DifferentiableOn ℝ γ (Icc (-1 : ℝ) 0) := fun s hs ↦
    (hneg_piece s hs).differentiableWithinAt
  have hneg_cont_dw : ContinuousOn (derivWithin γ (Icc (-1 : ℝ) 0)) (Icc (-1) 0) :=
    continuousOn_const.congr fun s hs ↦ hneg_dw s hs
  have hsm₁ : StrictMono t₁ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t₁]
  have hsm₂ : StrictMono t₂ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [t₂]
  have hγ_cont : Continuous γ :=
    (Complex.continuous_ofReal.comp continuous_abs).add continuous_const
  have hγ_im : ∀ s : ℝ, 0 < (γ s).im := fun s ↦ by simp [γ]
  refine ⟨⟨hsm₁, hsm₁.monotone, hγ_cont.continuousOn, fun s _ ↦ hγ_im s, ?_, ?_, hpos_dw⟩,
    ⟨hsm₂, hsm₂.monotone, hγ_cont.continuousOn, fun s _ ↦ hγ_im s, ?_, ?_, hneg_dw⟩⟩
  · intro i; fin_cases i; simpa [t₁] using hpos_diff
  · intro i; fin_cases i; simpa [t₁] using hpos_cont_dw
  · intro i; fin_cases i
    · simpa [t₂] using hneg_diff
    · simpa [t₂] using hpos_diff
  · intro i; fin_cases i
    · simpa [t₂] using hneg_cont_dw
    · simpa [t₂] using hpos_cont_dw

/-- Direct application of `upperHalfPlane_hasPrimitive_piecewiseC1_corners` to the cornered path
`γ(s) = |s| + i` on both `[0, 1]` (endpoint corner at `0`) and `[-1, 1]` (interior corner at `0`,
where the closed-endpoint integral vanishes because `γ(-1) = 1 + i = γ(1)`). -/
theorem abs_add_I_integral_corners {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    let γ : ℝ → ℂ := fun s ↦ ((|s| : ℝ) : ℂ) + Complex.I
    let t₁ : Fin 2 → ℝ := ![0, 1]
    let t₂ : Fin 3 → ℝ := ![-1, 0, 1]
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → deriv F z = f z) ∧
      (∑ i : Fin 1,
        ∫ s in (t₁ i.castSucc)..(t₁ i.succ),
          f (γ s) * derivWithin γ (Icc (t₁ i.castSucc) (t₁ i.succ)) s) =
        F (1 + Complex.I) - F Complex.I ∧
      (∑ i : Fin 2,
        ∫ s in (t₂ i.castSucc)..(t₂ i.succ),
          f (γ s) * derivWithin γ (Icc (t₂ i.castSucc) (t₂ i.succ)) s) = 0 := by
  dsimp only
  obtain ⟨F, hF, hderiv, hint⟩ := upperHalfPlane_hasPrimitive_piecewiseC1_corners hf
  obtain ⟨⟨_, hmono₁, _, huhp₁, hdiff₁, hcdw₁, _⟩,
    ⟨_, hmono₂, _, huhp₂, hdiff₂, hcdw₂, _⟩⟩ := abs_add_I_satisfies_piecewiseC1_corners
  refine ⟨F, hF, hderiv, ?_, ?_⟩
  · have h1 := hint 1 ![0, 1] (fun s ↦ ((|s| : ℝ) : ℂ) + Complex.I) hmono₁ huhp₁ hdiff₁ hcdw₁
    simpa using h1
  · have h2 := hint 2 ![-1, 0, 1] (fun s ↦ ((|s| : ℝ) : ℂ) + Complex.I) hmono₂ huhp₂ hdiff₂ hcdw₂
    simpa using h2

end PiecewiseC1Corners

end MockTheta.SeventhOrder
