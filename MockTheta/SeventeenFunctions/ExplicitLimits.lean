import Mathlib
import MockTheta.Kernel.FifthOrder
import MockTheta.LerchSums.Rab
import MockTheta.SeventhOrder.Vector
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.FOR
import MockTheta.SeventeenFunctions.R2Cutter
import MockTheta.BaileyChain.ChiRelations
import MockTheta.FifthOrderVector.Basic

/-!
# Explicit radial limits of the fifth and seventh order functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (`p6:def:BM`, `p6:thm:fifthradial`,
`p6:lem:Rrational`, `p6:thm:seventhradial`).

Defines the modular companions `B(M)` of the ten fifth order functions and proves their explicit
radial limits, the radial limits of `R_{a, b}` at rational points, and the explicit form of
condition (R2) for the three seventh order functions.

## Main declarations
* `MockTheta.SeventeenFunctions.Fifth.FifthFn` — the ten fifth order functions, with `series`.
* `MockTheta.SeventeenFunctions.Fifth.companion` — the companions `B(M)` (`p6:def:BM`).
* `MockTheta.SeventeenFunctions.Fifth.radial_limits` — explicit radial limits (`p6:thm:fifthradial`).
* `MockTheta.SeventeenFunctions.Rab_radial_limit_rational` — radial limits of `R_{a, b}` at rational points
  (`p6:lem:Rrational`).
* `MockTheta.SeventeenFunctions.seventh_R2_explicit` — explicit (R2) for the seventh order functions
  (`p6:thm:seventhradial`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.9.35`, `7.9.36`,
`7.9.39`, `7.9.40`.

For `F₁` and `χ₁` the companion contains `q⁻¹`, so at `q = 0` it takes the value given by
Lean's `0⁻¹ = 0`; see `MockTheta.SeventeenFunctions.CompanionZero` and
`MockTheta.SeventeenFunctions.CompanionHol`.
-/

open Complex Real Filter Topology Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch Rab)
open MockTheta.SeventhOrder (zeta F0 F1 F2 F7 H7)
open MockTheta.SeventeenFunctions (radialTau WeaklyHolomorphicCutter)
open MockTheta.SeventeenFunctions.R2 (jN)
open MockTheta.BaileyChain (qPochhammer)
open MockTheta.FifthOrderVector.Theta (ee thetaZero)

namespace MockTheta.SeventeenFunctions.Fifth

/-! ### Row 7.9.35: Modular companions `B(M)` and differences `E(M)` (`p6:def:BM`) -/

/-- Enumeration of the ten fifth-order mock theta functions. -/
inductive FifthFn where
  | f0 | f1 | F0 | F1 | phi0 | phi1 | psi0 | psi1 | chi0 | chi1
  deriving DecidableEq

/-- The Eulerian series `M(q)` for each fifth-order mock theta function. -/
noncomputable def FifthFn.series : FifthFn → ℂ → ℂ
  | .f0 => MockTheta.SeventeenFunctions.Fifth.f0
  | .f1 => MockTheta.SeventeenFunctions.Fifth.f1
  | .F0 => MockTheta.SeventeenFunctions.Fifth.F0
  | .F1 => MockTheta.SeventeenFunctions.Fifth.F1
  | .phi0 => MockTheta.SeventeenFunctions.Fifth.phi0
  | .phi1 => MockTheta.SeventeenFunctions.Fifth.phi1
  | .psi0 => MockTheta.SeventeenFunctions.Fifth.psi0
  | .psi1 => MockTheta.SeventeenFunctions.Fifth.psi1
  | .chi0 => MockTheta.SeventeenFunctions.Fifth.chi0
  | .chi1 => MockTheta.SeventeenFunctions.Fifth.chi1

/-- **Definition 7.9.35** (`p6:def:BM`). The modular companion `B(M)` of each fifth-order mock
theta function `M`. -/
noncomputable def companion : FifthFn → ℂ → ℂ
  | .f0, q => f0 q + 2 * psi0 q
  | .f1, q => f1 q + 2 * psi1 q
  | .psi0, q => (1 / 2 : ℂ) * (f0 q + 2 * psi0 q)
  | .psi1, q => (1 / 2 : ℂ) * (f1 q + 2 * psi1 q)
  | .F0, q => F0 q + phi0 (-q) - 1
  | .F1, q => F1 q - q⁻¹ * phi1 (-q)
  | .phi0, q => F0 (-q) + phi0 q - 1
  | .phi1, q => phi1 q + q * F1 (-q)
  | .chi0, q => F0 q + phi0 (-q) - 1
  | .chi1, q => F1 q - q⁻¹ * phi1 (-q)

/-- The difference `E(M) = M - B(M)` of Definition `7.9.35` (`p6:def:BM`). -/
noncomputable def diffE (M : FifthFn) (q : ℂ) : ℂ :=
  M.series q - companion M q

/-! ### Row 7.9.36: Explicit radial limits, fifth order (`p6:thm:fifthradial`) -/

/-- Helper: `(-q; q)_n = blockProd (fun j ↦ ζ ^ j) 1 0 n t` for `q = ζ e^{-t}`. -/
private lemma qPochhammer_neg_eq_blockProd (ζ : ℂ) (n : ℕ) (t : ℝ) :
    qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) n =
      MockTheta.SeventeenFunctions.blockProd (fun j ↦ ζ ^ j) 1 0 n t := by
  unfold qPochhammer MockTheta.SeventeenFunctions.blockProd
  refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by
      have := Finset.mem_Icc.mp hj; omega⟩) (fun j _ ↦ ?_)
  · exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  · rw [neg_mul, sub_neg_eq_add, mul_pow, ← Complex.exp_nat_mul]
    have h1 : cexp (-(t : ℂ)) * cexp ((j : ℂ) * -(t : ℂ)) =
        cexp (-((1 * ((j + 1 : ℕ) : ℤ) - 0 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc 1 + ζ * cexp (-(t : ℂ)) * (ζ ^ j * cexp ((j : ℂ) * -(t : ℂ)))
        = 1 + (ζ * ζ ^ j) * (cexp (-(t : ℂ)) * cexp ((j : ℂ) * -(t : ℂ))) := by ring
      _ = 1 + ζ ^ (j + 1) * cexp (-((1 * ((j + 1 : ℕ) : ℤ) - 0 : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← pow_succ', h1]

/-- Helper: `(-sign * x; x^2)_n = blockProd (fun j ↦ sign * ξ ^ (2 * j) * ξ⁻¹) 2 1 n t`
for `x = ξ e^{-t}` and `ξ ≠ 0`. -/
private lemma qPochhammer_odd_eq_blockProd {ξ : ℂ} (hξ : ξ ≠ 0) (sign : ℂ) (n : ℕ) (t : ℝ) :
    qPochhammer (-(sign * (ξ * cexp (-(t : ℂ))))) ((ξ * cexp (-(t : ℂ))) ^ 2) n =
      MockTheta.SeventeenFunctions.blockProd (fun j ↦ sign * ξ ^ (2 * j) * ξ⁻¹) 2 1 n t := by
  unfold qPochhammer MockTheta.SeventeenFunctions.blockProd
  refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by
      have := Finset.mem_Icc.mp hj; omega⟩) (fun j _ ↦ ?_)
  · exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  · rw [neg_mul, sub_neg_eq_add, mul_pow, mul_pow, ← pow_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    have hξp : ξ ^ (2 * (j + 1)) * ξ⁻¹ = ξ * ξ ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ, mul_assoc, mul_inv_cancel₀ hξ,
        mul_one, pow_succ']
    have hexp : cexp (-(t : ℂ)) * cexp ((j : ℂ) * ((2 : ℂ) * -(t : ℂ))) =
        cexp (-((2 * ((j + 1 : ℕ) : ℤ) - 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc 1 + sign * (ξ * cexp (-(t : ℂ))) * (ξ ^ (2 * j) * cexp ((j : ℂ) * ((2 : ℂ) * -(t : ℂ))))
        = 1 + sign * (ξ * ξ ^ (2 * j)) *
            (cexp (-(t : ℂ)) * cexp ((j : ℂ) * ((2 : ℂ) * -(t : ℂ)))) := by ring
      _ = 1 + sign * (ξ ^ (2 * (j + 1)) * ξ⁻¹) *
            cexp (-((2 * ((j + 1 : ℕ) : ℤ) - 1 : ℤ) : ℂ) * (t : ℂ)) := by rw [hξp, hexp]
      _ = _ := by push_cast; ring

/-- Helper: if `ξ` is a primitive `2 M`-th root of unity (`M ≥ 1`), then `ξ ^ M = -1`. -/
private lemma isPrimitiveRoot_half_eq_neg_one {M : ℕ} (hM : 1 ≤ M) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (2 * M)) : ξ ^ M = -1 := by
  have hsq : (ξ ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hξ.pow_eq_one
  have hne : ξ ^ M ≠ 1 := fun h1 ↦ by
    have hdvd := hξ.dvd_of_pow_eq_one M h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

/-- Helper: if `ζ` is a primitive `m`-th root of unity (`m > 0`) and `Odd m ∨ 4 ∣ m`, then `-ζ` is
a primitive `2 * M`-th root of unity where `M = if Odd m then m else m / 2`. -/
private lemma neg_isPrimitiveRoot_two_mul {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hcase : Odd m ∨ 4 ∣ m) :
    let M : ℕ := if Odd m then m else m / 2
    1 ≤ M ∧ IsPrimitiveRoot (-ζ) (2 * M) := by
  intro M
  rcases hcase with hodd | h4
  · have hM_eq : M = m := if_pos hodd
    rw [hM_eq]
    refine ⟨hm, ?_⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [neg_pow, even_two_mul m |>.neg_one_pow, one_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · have h2l : ζ ^ (2 * l) = 1 := by
        have hsq : ((-ζ) ^ l) ^ 2 = 1 := by rw [hl, one_pow]
        rw [← pow_mul, mul_comm l 2, neg_pow, even_two_mul l |>.neg_one_pow, one_mul] at hsq
        exact hsq
      have hm_dvd_2l : m ∣ 2 * l := hζ.dvd_of_pow_eq_one (2 * l) h2l
      have hcop : Nat.Coprime m 2 := by
        obtain ⟨r, rfl⟩ := hodd
        rw [Nat.coprime_comm]
        exact (Nat.coprime_two_left).mpr (by exact ⟨r, rfl⟩)
      have hm_dvd_l : m ∣ l := hcop.dvd_of_dvd_mul_left hm_dvd_2l
      obtain ⟨r, rfl⟩ := hm_dvd_l
      rw [pow_mul, neg_pow, hodd.neg_one_pow, hζ.pow_eq_one, mul_one] at hl
      have heven_r : Even r := by
        by_contra hro
        rw [Nat.not_even_iff_odd] at hro
        rw [hro.neg_one_pow] at hl
        norm_num at hl
      obtain ⟨s, rfl⟩ := heven_r
      exact ⟨s, by ring⟩
  · have hnot_odd : ¬ Odd m := by
      obtain ⟨r, rfl⟩ := h4
      rw [Nat.not_odd_iff_even]
      exact ⟨2 * r, by ring⟩
    have hM_eq : M = m / 2 := if_neg hnot_odd
    obtain ⟨r, rfl⟩ := h4
    have hr_pos : 1 ≤ r := by omega
    have hM_val : M = 2 * r := by simp only [hM_eq]; omega
    have h2M_val : 2 * M = 4 * r := by omega
    rw [hM_val, show 2 * (2 * r) = 4 * r by ring]
    refine ⟨by omega, ?_⟩
    have hζ_half : ζ ^ (2 * r) = -1 :=
      isPrimitiveRoot_half_eq_neg_one (by omega) (by simpa [show 2 * (2 * r) = 4 * r by ring] using hζ)
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [neg_pow, Even.neg_one_pow ⟨2 * r, by ring⟩, one_mul, hζ.pow_eq_one]
    · have h2l : ζ ^ (2 * l) = 1 := by
        have hsq : ((-ζ) ^ l) ^ 2 = 1 := by rw [hl, one_pow]
        rw [← pow_mul, mul_comm l 2, neg_pow, even_two_mul l |>.neg_one_pow, one_mul] at hsq
        exact hsq
      have hdvd2 : 4 * r ∣ 2 * l := hζ.dvd_of_pow_eq_one (2 * l) h2l
      have hdvd : 2 * r ∣ l := by
        obtain ⟨u, hu⟩ := hdvd2
        exact ⟨u, by linarith⟩
      obtain ⟨s, rfl⟩ := hdvd
      rw [pow_mul, neg_pow, Even.neg_one_pow ⟨r, by ring⟩, one_mul, hζ_half] at hl
      have heven_s : Even s := by
        by_contra hso
        rw [Nat.not_even_iff_odd] at hso
        rw [hso.neg_one_pow] at hl
        norm_num at hl
      obtain ⟨u, rfl⟩ := heven_s
      exact ⟨u, by ring⟩

set_option maxHeartbeats 400000 in
-- Applies two_limit_principles (B) to F0 and F1 at a primitive 2M-th root of unity.
/-- Helper: radial limits of `F₀(ξ e^{-t})` and `F₁(ξ e^{-t})` when `ξ` is a primitive `2 M`-th
root of unity (`M ≥ 1`). -/
private lemma F0_F1_radial_limit {M : ℕ} (hM : 1 ≤ M) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (2 * M)) :
    Tendsto (fun t : ℝ ↦ F0 (ξ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n ^ 2) / qPochhammer ξ (ξ ^ 2) n)) ∧
    Tendsto (fun t : ℝ ↦ F1 (ξ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n * (n + 1)) / qPochhammer ξ (ξ ^ 2) (n + 1))) := by
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  have hξ_norm : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hξ_half : ξ ^ M = -1 := isPrimitiveRoot_half_eq_neg_one hM hξ
  let y : ℕ → ℂ := fun j ↦ -1 * ξ ^ (2 * j) * ξ⁻¹
  have hy_per : ∀ j : ℕ, y (j + M) = y j := by
    intro j
    simp only [y, mul_add, pow_add, hξ.pow_eq_one, mul_one]
  have hy_inj : Set.InjOn y (Finset.Icc 1 M : Set ℕ) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a ∧ a ≤ M := Finset.mem_Icc.mp ha
    have hb' : 1 ≤ b ∧ b ≤ M := Finset.mem_Icc.mp hb
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm hb' ha' (le_of_not_ge hle)).symm
    simp only [y] at hab
    have h1 : ξ ^ (2 * a) = ξ ^ (2 * b) :=
      mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) (mul_right_cancel₀ (inv_ne_zero hξ_ne) hab)
    have hpow : ξ ^ (2 * (b - a)) = 1 := by
      have h2 : ξ ^ (2 * a) * ξ ^ (2 * (b - a)) = ξ ^ (2 * a) * 1 := by
        rw [← pow_add, show 2 * a + 2 * (b - a) = 2 * b by omega, mul_one, h1]
      exact mul_left_cancel₀ (pow_ne_zero _ hξ_ne) h2
    obtain ⟨u, hu⟩ := hξ.dvd_of_pow_eq_one _ hpow
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · omega
    · have : 2 * M * 1 ≤ 2 * M * u := Nat.mul_le_mul_left (2 * M) hu_pos
      omega
  have hy_root : ∀ j ∈ Finset.Icc 1 M, y j ^ M = (-1 : ℂ) ^ (M + 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hyj : y j = -1 * ξ ^ (2 * j - 1) := by
      simp only [y]
      rw [mul_assoc]
      conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hξ_ne, mul_one]
    have hodd : (-1 : ℂ) ^ (2 * j - 1) = -1 := Odd.neg_one_pow ⟨j - 1, by omega⟩
    rw [hyj, mul_pow, ← pow_mul, mul_comm (2 * j - 1) M, pow_mul, hξ_half, hodd, pow_succ]
  have hP_eq : ∀ (n : ℕ) (t : ℝ), qPochhammer (ξ * cexp (-(t : ℂ))) ((ξ * cexp (-(t : ℂ))) ^ 2) n =
      MockTheta.SeventeenFunctions.blockProd y 2 1 n t := fun n t ↦ by
    simpa [y] using qPochhammer_odd_eq_blockProd hξ_ne (-1) n t
  have hP0_eq : ∀ n : ℕ, MockTheta.SeventeenFunctions.blockProd y 2 1 n 0 = qPochhammer ξ (ξ ^ 2) n := fun n ↦ by
    have := hP_eq n 0
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at this
    exact this.symm
  -- Apply `two_limit_principles` Part (B) for `F₀`
  have hF0 : Tendsto (fun t : ℝ ↦ F0 (ξ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n ^ 2) / qPochhammer ξ (ξ ^ 2) n)) := by
    let w : ℕ → ℝ → ℂ := fun n t ↦ (ξ * cexp (-(t : ℂ))) ^ (2 * n ^ 2)
    let w0 : ℕ → ℂ := fun n ↦ ξ ^ (2 * n ^ 2)
    have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-2 * t * (n : ℝ) ^ 2) := by
      intro n t _
      simp only [w, norm_pow, norm_mul, hξ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, ← Real.exp_nat_mul]
      exact le_of_eq (congrArg Real.exp (by push_cast; ring))
    have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
      have hc : Continuous (w n) := by simp only [w]; fun_prop
      have h0 : w n 0 = w0 n := by simp [w, w0]
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hw0_per : ∀ n, w0 (n + M) = w0 n := fun n ↦ by
      dsimp only [w0]
      have h1 : ξ ^ (2 * M * (2 * n + M)) = 1 := by rw [pow_mul, hξ.pow_eq_one, one_pow]
      rw [show 2 * (n + M) ^ 2 = 2 * n ^ 2 + 2 * M * (2 * n + M) by ring, pow_add, h1, mul_one]
    have hlim := ((MockTheta.SeventeenFunctions.two_limit_principles hM (Or.inr rfl) (Or.inr rfl) (by omega)
      y hy_per hy_inj w w0 2 two_pos hw_bd hw_lim).2 hy_root hw0_per).1
    have hfun : (fun t : ℝ ↦ ∑' n : ℕ, w n t / MockTheta.SeventeenFunctions.blockProd y 2 1 n t) =
        fun t : ℝ ↦ F0 (ξ * cexp (-(t : ℂ))) := by
      funext t; unfold F0; refine tsum_congr fun n ↦ ?_; rw [hP_eq]
    have hval : (2 * ∑ n ∈ Finset.range M, w0 n / MockTheta.SeventeenFunctions.blockProd y 2 1 n 0) =
        2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n ^ 2) / qPochhammer ξ (ξ ^ 2) n := by
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hP0_eq]
    rw [hfun, hval] at hlim; exact hlim
  -- Apply `two_limit_principles` Part (B) for `F₁`
  have hF1 : Tendsto (fun t : ℝ ↦ F1 (ξ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n * (n + 1)) / qPochhammer ξ (ξ ^ 2) (n + 1))) := by
    let w : ℕ → ℝ → ℂ := fun n t ↦ (ξ * cexp (-(t : ℂ))) ^ (2 * n ^ 2 + 2 * n)
    let w0 : ℕ → ℂ := fun n ↦ ξ ^ (2 * n * (n + 1))
    have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-2 * t * (n : ℝ) ^ 2) := by
      intro n t ht
      simp only [w, norm_pow, norm_mul, hξ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
      have hc : Continuous (w n) := by simp only [w]; fun_prop
      have h0 : w n 0 = w0 n := by simp [w, w0]; congr 1; ring
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hw0_per : ∀ n, w0 (n + M) = w0 n := fun n ↦ by
      dsimp only [w0]
      have h1 : ξ ^ (2 * M * (2 * n + M + 1)) = 1 := by rw [pow_mul, hξ.pow_eq_one, one_pow]
      rw [show 2 * (n + M) * (n + M + 1) = 2 * n * (n + 1) + 2 * M * (2 * n + M + 1) by ring,
        pow_add, h1, mul_one]
    have hlim := ((MockTheta.SeventeenFunctions.two_limit_principles hM (Or.inr rfl) (Or.inr rfl) (by omega)
      y hy_per hy_inj w w0 2 two_pos hw_bd hw_lim).2 hy_root hw0_per).2
    have hfun : (fun t : ℝ ↦ ∑' n : ℕ, w n t / MockTheta.SeventeenFunctions.blockProd y 2 1 (n + 1) t) =
        fun t : ℝ ↦ F1 (ξ * cexp (-(t : ℂ))) := by
      funext t; unfold F1; refine tsum_congr fun n ↦ ?_; dsimp only [w]; rw [hP_eq]
    have hval : (2 * ∑ n ∈ Finset.range M, w0 n / MockTheta.SeventeenFunctions.blockProd y 2 1 (n + 1) 0) =
        2 * ∑ n ∈ Finset.range M, ξ ^ (2 * n * (n + 1)) / qPochhammer ξ (ξ ^ 2) (n + 1) := by
      refine congrArg (2 * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
      dsimp only [w0]; rw [hP0_eq]
    rw [hfun, hval] at hlim; exact hlim
  exact ⟨hF0, hF1⟩

/-- Helper: radial limits of `φ₀(-ζ e^{-t})` and `φ₁(-ζ e^{-t})` when `ζ` is a primitive
`(2 k - 1)`-th root of unity (`1 ≤ k`). -/
private lemma phi0_phi1_neg_radial_limit {k m : ℕ} (hk : 1 ≤ k) (hm : m = 2 * k - 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t : ℝ ↦ phi0 (-(ζ * cexp (-(t : ℂ))))) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.range k, (-ζ) ^ (n ^ 2) * qPochhammer ζ (ζ ^ 2) n)) ∧
    Tendsto (fun t : ℝ ↦ phi1 (-(ζ * cexp (-(t : ℂ))))) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.range k, (-ζ) ^ ((n + 1) ^ 2) * qPochhammer ζ (ζ ^ 2) n)) := by
  have hm_pos : 0 < m := by omega
  have hm_odd : Odd m := ⟨k - 1, by omega⟩
  have hξ_prim : IsPrimitiveRoot (-ζ) (2 * m) := by
    have h := (neg_isPrimitiveRoot_two_mul hm_pos hζ (Or.inl hm_odd)).2
    simpa [hm_odd] using h
  set ξ : ℂ := -ζ
  have hξ_ne : ξ ≠ 0 := hξ_prim.ne_zero (by omega)
  have hξ_norm : ‖ξ‖ = 1 := hξ_prim.norm'_eq_one (by omega)
  have hξ_half : ξ ^ m = -1 := isPrimitiveRoot_half_eq_neg_one hm_pos hξ_prim
  let y : ℕ → ℂ := fun j ↦ 1 * ξ ^ (2 * j) * ξ⁻¹
  have hy_per : ∀ j : ℕ, y (j + m) = y j := fun j ↦ by
    simp only [y, mul_add, pow_add, hξ_prim.pow_eq_one, mul_one]
  have hy_inj : Set.InjOn y (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a ∧ a ≤ m := Finset.mem_Icc.mp ha
    have hb' : 1 ≤ b ∧ b ≤ m := Finset.mem_Icc.mp hb
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm hb' ha' (le_of_not_ge hle)).symm
    simp only [y, one_mul] at hab
    have h1 : ξ ^ (2 * a) = ξ ^ (2 * b) := mul_right_cancel₀ (inv_ne_zero hξ_ne) hab
    have hpow : ξ ^ (2 * (b - a)) = 1 := by
      have h2 : ξ ^ (2 * a) * ξ ^ (2 * (b - a)) = ξ ^ (2 * a) * 1 := by
        rw [← pow_add, show 2 * a + 2 * (b - a) = 2 * b by omega, mul_one, h1]
      exact mul_left_cancel₀ (pow_ne_zero _ hξ_ne) h2
    obtain ⟨u, hu⟩ := hξ_prim.dvd_of_pow_eq_one _ hpow
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · omega
    · have : 2 * m * 1 ≤ 2 * m * u := Nat.mul_le_mul_left (2 * m) hu_pos
      omega
  have hy_root : ∀ j ∈ Finset.Icc 1 m, y j ^ m = (-1 : ℂ) ^ m := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hyj : y j = ξ ^ (2 * j - 1) := by
      simp only [y, one_mul]
      conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hξ_ne, mul_one]
    rw [hyj, ← pow_mul, mul_comm (2 * j - 1) m, pow_mul, hξ_half,
      Odd.neg_one_pow ⟨j - 1, by omega⟩, hm_odd.neg_one_pow]
  have hP_eq : ∀ (n : ℕ) (t : ℝ), qPochhammer (-(ξ * cexp (-(t : ℂ)))) ((ξ * cexp (-(t : ℂ))) ^ 2) n =
      MockTheta.SeventeenFunctions.blockProd y 2 1 n t := fun n t ↦ by
    simpa [y] using qPochhammer_odd_eq_blockProd hξ_ne 1 n t
  have hP0_eq : ∀ n : ℕ, MockTheta.SeventeenFunctions.blockProd y 2 1 n 0 = qPochhammer ζ (ζ ^ 2) n := fun n ↦ by
    have := hP_eq n 0
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, ξ, neg_neg, neg_sq] at this
    exact this.symm
  have hP0_zero : ∀ n, k ≤ n → qPochhammer ζ (ζ ^ 2) n = 0 := fun n hn ↦ by
    unfold qPochhammer
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - 1 < n)) ?_
    rw [← pow_mul, ← pow_succ', show 2 * (k - 1) + 1 = m by omega, hζ.pow_eq_one, sub_self]
  have htrunc : ∀ f : ℕ → ℂ,
      ∑ n ∈ Finset.range m, f n * qPochhammer ζ (ζ ^ 2) n =
        ∑ n ∈ Finset.range k, f n * qPochhammer ζ (ζ ^ 2) n := fun f ↦ by
    rw [show m = k + (k - 1) by omega, Finset.sum_range_add]
    have h0 : ∑ n ∈ Finset.range (k - 1), f (k + n) * qPochhammer ζ (ζ ^ 2) (k + n) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hP0_zero (k + n) (Nat.le_add_right k n), mul_zero]
    rw [h0, add_zero]
  have hneg_q : ∀ t : ℝ, -(ζ * cexp (-(t : ℂ))) = ξ * cexp (-(t : ℂ)) := fun t ↦ by
    simp only [ξ]; ring
  constructor
  · let w : ℕ → ℝ → ℂ := fun n t ↦ (ξ * cexp (-(t : ℂ))) ^ (n ^ 2)
    let w0 : ℕ → ℂ := fun n ↦ ξ ^ (n ^ 2)
    have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-1 * t * (n : ℝ) ^ 2) := fun n t _ ↦ by
      simp only [w, norm_pow, norm_mul, hξ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, ← Real.exp_nat_mul]
      exact le_of_eq (congrArg Real.exp (by push_cast; ring))
    have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
      have hc : Continuous (w n) := by simp only [w]; fun_prop
      have h0 : w n 0 = w0 n := by simp [w, w0]
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (MockTheta.SeventeenFunctions.two_limit_principles hm_pos (Or.inr rfl) (Or.inr rfl) (by omega)
      y hy_per hy_inj w w0 1 one_pos hw_bd hw_lim).1 hy_root
    have hfun : (fun t : ℝ ↦ ∑' n : ℕ, w n t * MockTheta.SeventeenFunctions.blockProd y 2 1 n t) =
        fun t : ℝ ↦ phi0 (-(ζ * cexp (-(t : ℂ)))) := by
      funext t; unfold phi0; rw [hneg_q]; refine tsum_congr fun n ↦ ?_; rw [hP_eq]
    have hval : (∑ n ∈ Finset.range m, w0 n * MockTheta.SeventeenFunctions.blockProd y 2 1 n 0) =
        ∑ n ∈ Finset.range k, (-ζ) ^ (n ^ 2) * qPochhammer ζ (ζ ^ 2) n := by
      rw [← htrunc (fun n ↦ (-ζ) ^ (n ^ 2))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hP0_eq]
    rw [hfun, hval] at hlim; exact hlim
  · let w : ℕ → ℝ → ℂ := fun n t ↦ (ξ * cexp (-(t : ℂ))) ^ ((n + 1) ^ 2)
    let w0 : ℕ → ℂ := fun n ↦ ξ ^ ((n + 1) ^ 2)
    have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-1 * t * (n : ℝ) ^ 2) := fun n t ht ↦ by
      simp only [w, norm_pow, norm_mul, hξ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
      have hc : Continuous (w n) := by simp only [w]; fun_prop
      have h0 : w n 0 = w0 n := by simp [w, w0]
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (MockTheta.SeventeenFunctions.two_limit_principles hm_pos (Or.inr rfl) (Or.inr rfl) (by omega)
      y hy_per hy_inj w w0 1 one_pos hw_bd hw_lim).1 hy_root
    have hfun : (fun t : ℝ ↦ ∑' n : ℕ, w n t * MockTheta.SeventeenFunctions.blockProd y 2 1 n t) =
        fun t : ℝ ↦ phi1 (-(ζ * cexp (-(t : ℂ)))) := by
      funext t; unfold phi1; rw [hneg_q]; refine tsum_congr fun n ↦ ?_; rw [hP_eq]
    have hval : (∑ n ∈ Finset.range m, w0 n * MockTheta.SeventeenFunctions.blockProd y 2 1 n 0) =
        ∑ n ∈ Finset.range k, (-ζ) ^ ((n + 1) ^ 2) * qPochhammer ζ (ζ ^ 2) n := by
      rw [← htrunc (fun n ↦ (-ζ) ^ ((n + 1) ^ 2))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hP0_eq]
    rw [hfun, hval] at hlim; exact hlim

set_option maxHeartbeats 600000 in
-- Combines all six cases of explicit fifth-order radial limits via two_limit_principles and chi_rel.
/-- **Theorem 7.9.36** (`p6:thm:fifthradial`). Explicit radial limits of `E(M)` (and of
`χ_i - 2 B(χ_i)` / `χ_i + B(χ_i)`) along `q = ζ e^{-t}`, `t → 0⁺`, at a primitive `m`-th root of
unity `ζ` (`m > 0`). -/
theorem radial_limits {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (∀ k : ℕ, 1 ≤ k → m = 2 * k →
      Tendsto (fun t : ℝ ↦ diffE .f0 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (-2 * ∑ n ∈ Finset.range k,
          ζ ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-ζ) ζ n)) ∧
      Tendsto (fun t : ℝ ↦ diffE .f1 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (-2 * ∑ n ∈ Finset.range k,
          ζ ^ (n * (n + 1) / 2) * qPochhammer (-ζ) ζ n))) ∧
    (Odd m →
      Tendsto (fun t : ℝ ↦ diffE .psi0 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (-∑ n ∈ Finset.range m, ζ ^ (n ^ 2) / qPochhammer (-ζ) ζ n)) ∧
      Tendsto (fun t : ℝ ↦ diffE .psi1 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (-∑ n ∈ Finset.range m, ζ ^ (n * (n + 1)) / qPochhammer (-ζ) ζ n))) ∧
    (∀ k : ℕ, 1 ≤ k → m = 2 * k - 1 →
      let S0 : ℂ := ∑ n ∈ Finset.range k, (-ζ) ^ (n ^ 2) * qPochhammer ζ (ζ ^ 2) n
      let S1 : ℂ := ∑ n ∈ Finset.range k, (-ζ) ^ ((n + 1) ^ 2) * qPochhammer ζ (ζ ^ 2) n
      Tendsto (fun t : ℝ ↦ diffE .F0 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 (1 - S0)) ∧
      Tendsto (fun t : ℝ ↦ diffE .F1 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 (ζ⁻¹ * S1))) ∧
    ((Odd m ∨ 4 ∣ m) →
      let M : ℕ := if Odd m then m else m / 2
      Tendsto (fun t : ℝ ↦ diffE .phi0 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (1 - 2 * ∑ n ∈ Finset.range M, ζ ^ (2 * n ^ 2) / qPochhammer (-ζ) (ζ ^ 2) n)) ∧
      Tendsto (fun t : ℝ ↦ diffE .phi1 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
        (𝓝 (-2 * ζ * ∑ n ∈ Finset.range M,
          ζ ^ (2 * n * (n + 1)) / qPochhammer (-ζ) (ζ ^ 2) (n + 1)))) ∧
    (∀ k : ℕ, 1 ≤ k → m = 2 * k - 1 →
      let S0 : ℂ := ∑ n ∈ Finset.range k, (-ζ) ^ (n ^ 2) * qPochhammer ζ (ζ ^ 2) n
      let S1 : ℂ := ∑ n ∈ Finset.range k, (-ζ) ^ ((n + 1) ^ 2) * qPochhammer ζ (ζ ^ 2) n
      Tendsto (fun t : ℝ ↦ chi0 (ζ * cexp (-(t : ℂ))) - 2 * companion .chi0 (ζ * cexp (-(t : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 - 3 * S0)) ∧
      Tendsto (fun t : ℝ ↦ chi1 (ζ * cexp (-(t : ℂ))) - 2 * companion .chi1 (ζ * cexp (-(t : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * ζ⁻¹ * S1))) ∧
    (∀ k : ℕ, 1 ≤ k → m = 2 * k →
      let L0 : ℂ := 2 * ∑ n ∈ Finset.range k, ζ ^ (2 * n ^ 2) / qPochhammer ζ (ζ ^ 2) n
      let L1 : ℂ := 2 * ∑ n ∈ Finset.range k,
        ζ ^ (2 * n * (n + 1)) / qPochhammer ζ (ζ ^ 2) (n + 1)
      Tendsto (fun t : ℝ ↦ chi0 (ζ * cexp (-(t : ℂ))) + companion .chi0 (ζ * cexp (-(t : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * L0 - 1)) ∧
      Tendsto (fun t : ℝ ↦ chi1 (ζ * cexp (-(t : ℂ))) + companion .chi1 (ζ * cexp (-(t : ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * L1))) := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hq_lim : Tendsto (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
    have hc : Continuous (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) := by fun_prop
    have hlim := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim
  have hqinv_lim : Tendsto (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ)))⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 ζ⁻¹) :=
    hq_lim.inv₀ hζ_ne
  -- Shared properties of `y j = ζ ^ j`
  let y1 : ℕ → ℂ := fun j ↦ ζ ^ j
  have hy1_per : ∀ j, y1 (j + m) = y1 j := fun j ↦ by
    simp only [y1, pow_add, hζ.pow_eq_one, mul_one]
  have hy1_inj : Set.InjOn y1 (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm hb' ha' (le_of_not_ge hle)).symm
    have hpow : ζ ^ (b - a) = 1 := by
      have h2 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
        rw [← pow_add, show a + (b - a) = b by omega, mul_one]; exact hab.symm
      exact mul_left_cancel₀ (pow_ne_zero _ hζ_ne) h2
    obtain ⟨u, hu⟩ := hζ.dvd_of_pow_eq_one _ hpow
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · omega
    · have : m * 1 ≤ m * u := Nat.mul_le_mul_left m hu_pos
      omega
  have hP1_eq : ∀ (n : ℕ) (t : ℝ), qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) n =
      MockTheta.SeventeenFunctions.blockProd y1 1 0 n t := qPochhammer_neg_eq_blockProd ζ
  have hP1_zero : ∀ n : ℕ, MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0 = qPochhammer (-ζ) ζ n := fun n ↦ by
    have := hP1_eq n 0
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at this
    exact this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `m = 2 * k`: `E(f₀) = -2 ψ₀`, `E(f₁) = -2 ψ₁`
    intro k hk hm_eq
    have hy1_root : ∀ j ∈ Finset.Icc 1 m, y1 j ^ m = (-1 : ℂ) ^ m := fun j _ ↦ by
      dsimp only [y1]
      rw [← pow_mul, mul_comm j m, pow_mul, hζ.pow_eq_one, one_pow, hm_eq,
        (even_two_mul k).neg_one_pow]
    have hζk : ζ ^ k = -1 := isPrimitiveRoot_half_eq_neg_one hk (hm_eq ▸ hζ)
    have hP0_vanish : ∀ n, k ≤ n → qPochhammer (-ζ) ζ n = 0 := fun n hn ↦ by
      unfold qPochhammer
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - 1 < n)) ?_
      rw [neg_mul, sub_neg_eq_add, ← pow_succ', show k - 1 + 1 = k by omega, hζk]; ring
    have htrunc : ∀ f : ℕ → ℂ, ∑ n ∈ Finset.range m, f n * qPochhammer (-ζ) ζ n =
        ∑ n ∈ Finset.range k, f n * qPochhammer (-ζ) ζ n := fun f ↦ by
      rw [hm_eq, show 2 * k = k + k by ring, Finset.sum_range_add]
      have h0 : ∑ n ∈ Finset.range k, f (k + n) * qPochhammer (-ζ) ζ (k + n) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by rw [hP0_vanish (k + n) (Nat.le_add_right k n), mul_zero]
      rw [h0, add_zero]
    constructor
    · have hE : ∀ q, diffE .f0 q = -2 * psi0 q := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      let w : ℕ → ℝ → ℂ := fun n t ↦ (ζ * cexp (-(t : ℂ))) ^ ((n + 1) * (n + 2) / 2)
      let w0 : ℕ → ℂ := fun n ↦ ζ ^ ((n + 1) * (n + 2) / 2)
      have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-(1 / 2) * t * (n : ℝ) ^ 2) := fun n t ht ↦ by
        simp only [w, norm_pow, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnat : n ^ 2 ≤ 2 * ((n + 1) * (n + 2) / 2) := by
          have hev : 2 ∣ (n + 1) * (n + 2) := Nat.even_mul_succ_self (n + 1) |>.two_dvd
          rw [Nat.mul_div_cancel' hev]; nlinarith
        have hr : (n : ℝ) ^ 2 ≤ 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        nlinarith
      have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
        have hc : Continuous (w n) := by simp only [w]; fun_prop
        have h0 : w n 0 = w0 n := by simp [w, w0]
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim := ((MockTheta.SeventeenFunctions.two_limit_principles hm (Or.inl rfl) (Or.inl rfl) (by omega)
        y1 hy1_per hy1_inj w w0 (1 / 2) (by norm_num) hw_bd hw_lim).1 hy1_root).const_mul (-2)
      have hfun : (fun t : ℝ ↦ -2 * ∑' n : ℕ, w n t * MockTheta.SeventeenFunctions.blockProd y1 1 0 n t) =
          fun t : ℝ ↦ diffE .f0 (ζ * cexp (-(t : ℂ))) := by
        funext t; rw [hE]; unfold psi0; congr 1; refine tsum_congr fun n ↦ ?_; rw [hP1_eq]
      have hval : (-2 * ∑ n ∈ Finset.range m, w0 n * MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0) =
          -2 * ∑ n ∈ Finset.range k, ζ ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-ζ) ζ n := by
        congr 1; rw [← htrunc w0]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hP1_zero]
      rw [hfun, hval] at hlim; exact hlim
    · have hE : ∀ q, diffE .f1 q = -2 * psi1 q := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      let w : ℕ → ℝ → ℂ := fun n t ↦ (ζ * cexp (-(t : ℂ))) ^ (n * (n + 1) / 2)
      let w0 : ℕ → ℂ := fun n ↦ ζ ^ (n * (n + 1) / 2)
      have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-(1 / 2) * t * (n : ℝ) ^ 2) := fun n t ht ↦ by
        simp only [w, norm_pow, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnat : n ^ 2 ≤ 2 * (n * (n + 1) / 2) := by
          have hev : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
          rw [Nat.mul_div_cancel' hev]; nlinarith
        have hr : (n : ℝ) ^ 2 ≤ 2 * ((n * (n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        nlinarith
      have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
        have hc : Continuous (w n) := by simp only [w]; fun_prop
        have h0 : w n 0 = w0 n := by simp [w, w0]
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim := ((MockTheta.SeventeenFunctions.two_limit_principles hm (Or.inl rfl) (Or.inl rfl) (by omega)
        y1 hy1_per hy1_inj w w0 (1 / 2) (by norm_num) hw_bd hw_lim).1 hy1_root).const_mul (-2)
      have hfun : (fun t : ℝ ↦ -2 * ∑' n : ℕ, w n t * MockTheta.SeventeenFunctions.blockProd y1 1 0 n t) =
          fun t : ℝ ↦ diffE .f1 (ζ * cexp (-(t : ℂ))) := by
        funext t; rw [hE]; unfold psi1; congr 1; refine tsum_congr fun n ↦ ?_; rw [hP1_eq]
      have hval : (-2 * ∑ n ∈ Finset.range m, w0 n * MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0) =
          -2 * ∑ n ∈ Finset.range k, ζ ^ (n * (n + 1) / 2) * qPochhammer (-ζ) ζ n := by
        congr 1; rw [← htrunc w0]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hP1_zero]
      rw [hfun, hval] at hlim; exact hlim
  · -- (2) `Odd m`: `E(ψ₀) = -(1/2) f₀`, `E(ψ₁) = -(1/2) f₁`
    intro hodd
    have hy1_root : ∀ j ∈ Finset.Icc 1 m, y1 j ^ m = (-1 : ℂ) ^ (m + 1) := fun j _ ↦ by
      dsimp only [y1]
      rw [← pow_mul, mul_comm j m, pow_mul, hζ.pow_eq_one, one_pow,
        (Odd.add_one hodd).neg_one_pow]
    constructor
    · have hE : ∀ q, diffE .psi0 q = -(1 / 2 : ℂ) * f0 q := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      let w : ℕ → ℝ → ℂ := fun n t ↦ (ζ * cexp (-(t : ℂ))) ^ (n ^ 2)
      let w0 : ℕ → ℂ := fun n ↦ ζ ^ (n ^ 2)
      have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-1 * t * (n : ℝ) ^ 2) := fun n t _ ↦ by
        simp only [w, norm_pow, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, ← Real.exp_nat_mul]
        exact le_of_eq (congrArg Real.exp (by push_cast; ring))
      have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
        have hc : Continuous (w n) := by simp only [w]; fun_prop
        have h0 : w n 0 = w0 n := by simp [w, w0]
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hw0_per : ∀ n, w0 (n + m) = w0 n := fun n ↦ by
        dsimp only [w0]
        rw [show (n + m) ^ 2 = n ^ 2 + m * (2 * n + m) by ring, pow_add, pow_mul,
          hζ.pow_eq_one, one_pow, mul_one]
      have hlim := (((MockTheta.SeventeenFunctions.two_limit_principles hm (Or.inl rfl) (Or.inl rfl) (by omega)
        y1 hy1_per hy1_inj w w0 1 one_pos hw_bd hw_lim).2 hy1_root hw0_per).1).const_mul (-(1 / 2 : ℂ))
      have hfun : (fun t : ℝ ↦ -(1 / 2 : ℂ) * ∑' n : ℕ, w n t / MockTheta.SeventeenFunctions.blockProd y1 1 0 n t) =
          fun t : ℝ ↦ diffE .psi0 (ζ * cexp (-(t : ℂ))) := by
        funext t; rw [hE]; unfold f0; congr 1; refine tsum_congr fun n ↦ ?_; rw [hP1_eq]
      have hval : (-(1 / 2 : ℂ) * (2 * ∑ n ∈ Finset.range m, w0 n / MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0)) =
          -∑ n ∈ Finset.range m, ζ ^ (n ^ 2) / qPochhammer (-ζ) ζ n := by
        have hsum : ∑ n ∈ Finset.range m, w0 n / MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0 =
            ∑ n ∈ Finset.range m, ζ ^ (n ^ 2) / qPochhammer (-ζ) ζ n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hP1_zero]
        rw [hsum]; ring
      rw [hfun, hval] at hlim; exact hlim
    · have hE : ∀ q, diffE .psi1 q = -(1 / 2 : ℂ) * f1 q := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      let w : ℕ → ℝ → ℂ := fun n t ↦ (ζ * cexp (-(t : ℂ))) ^ (n ^ 2 + n)
      let w0 : ℕ → ℂ := fun n ↦ ζ ^ (n * (n + 1))
      have hw_bd : ∀ n t, 0 < t → ‖w n t‖ ≤ Real.exp (-1 * t * (n : ℝ) ^ 2) := fun n t ht ↦ by
        simp only [w, norm_pow, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hw_lim : ∀ n, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n)) := fun n ↦ by
        have hc : Continuous (w n) := by simp only [w]; fun_prop
        have h0 : w n 0 = w0 n := by simp [w, w0]; congr 1; ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hw0_per : ∀ n, w0 (n + m) = w0 n := fun n ↦ by
        dsimp only [w0]
        have h1 : ζ ^ (m * (2 * n + m + 1)) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
        rw [show (n + m) * (n + m + 1) = n * (n + 1) + m * (2 * n + m + 1) by ring,
          pow_add, h1, mul_one]
      have hlim := (((MockTheta.SeventeenFunctions.two_limit_principles hm (Or.inl rfl) (Or.inl rfl) (by omega)
        y1 hy1_per hy1_inj w w0 1 one_pos hw_bd hw_lim).2 hy1_root hw0_per).1).const_mul (-(1 / 2 : ℂ))
      have hfun : (fun t : ℝ ↦ -(1 / 2 : ℂ) * ∑' n : ℕ, w n t / MockTheta.SeventeenFunctions.blockProd y1 1 0 n t) =
          fun t : ℝ ↦ diffE .psi1 (ζ * cexp (-(t : ℂ))) := by
        funext t; rw [hE]; unfold f1
        refine congrArg (-(1 / 2 : ℂ) * ·) (tsum_congr fun n ↦ ?_)
        dsimp only [w]; rw [hP1_eq]
      have hval : (-(1 / 2 : ℂ) * (2 * ∑ n ∈ Finset.range m, w0 n / MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0)) =
          -∑ n ∈ Finset.range m, ζ ^ (n * (n + 1)) / qPochhammer (-ζ) ζ n := by
        have hsum : ∑ n ∈ Finset.range m, w0 n / MockTheta.SeventeenFunctions.blockProd y1 1 0 n 0 =
            ∑ n ∈ Finset.range m, ζ ^ (n * (n + 1)) / qPochhammer (-ζ) ζ n :=
          Finset.sum_congr rfl fun n _ ↦ by dsimp only [w0]; rw [hP1_zero]
        rw [hsum]; ring
      rw [hfun, hval] at hlim; exact hlim
  · -- (3) `m = 2 * k - 1`: `E(F₀) = 1 - φ₀(-q)`, `E(F₁) = q⁻¹ φ₁(-q)`
    intro k hk hm_eq
    obtain ⟨hφ0, hφ1⟩ := phi0_phi1_neg_radial_limit hk hm_eq hζ
    constructor
    · have hE : ∀ q, diffE .F0 q = 1 - phi0 (-q) := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      simpa only [hE] using tendsto_const_nhds.sub hφ0
    · have hE : ∀ q, diffE .F1 q = q⁻¹ * phi1 (-q) := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      simpa only [hE] using hqinv_lim.mul hφ1
  · -- (4) `Odd m ∨ 4 ∣ m`: `E(φ₀) = 1 - F₀(-q)`, `E(φ₁) = -q F₁(-q)`
    intro hcase
    obtain ⟨hM_pos, hξ_prim⟩ := neg_isPrimitiveRoot_two_mul hm hζ hcase
    obtain ⟨hF0, hF1⟩ := F0_F1_radial_limit hM_pos hξ_prim
    have hneg_q : ∀ t : ℝ, -(ζ * cexp (-(t : ℂ))) = -ζ * cexp (-(t : ℂ)) := fun t ↦ by ring
    have hpow_even0 : ∀ n : ℕ, (-ζ) ^ (2 * n ^ 2) = ζ ^ (2 * n ^ 2) := fun n ↦ by
      rw [neg_pow, (even_two_mul _).neg_one_pow, one_mul]
    have hpow_even1 : ∀ n : ℕ, (-ζ) ^ (2 * n * (n + 1)) = ζ ^ (2 * n * (n + 1)) := fun n ↦ by
      rw [neg_pow, (show Even (2 * n * (n + 1)) from ⟨n * (n + 1), by ring⟩).neg_one_pow, one_mul]
    simp only [hpow_even0, hpow_even1, neg_sq] at hF0 hF1
    constructor
    · have hE : ∀ q, diffE .phi0 q = 1 - F0 (-q) := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      simpa only [hE, hneg_q] using tendsto_const_nhds.sub hF0
    · have hE : ∀ q, diffE .phi1 q = -q * F1 (-q) := fun q ↦ by
        simp only [diffE, FifthFn.series, companion]; ring
      have hmul := (hq_lim.neg).mul hF1
      have hrhs : -ζ * (2 * ∑ n ∈ Finset.range (if Odd m then m else m / 2),
          ζ ^ (2 * n * (n + 1)) / qPochhammer (-ζ) (ζ ^ 2) (n + 1)) =
          -2 * ζ * ∑ n ∈ Finset.range (if Odd m then m else m / 2),
          ζ ^ (2 * n * (n + 1)) / qPochhammer (-ζ) (ζ ^ 2) (n + 1) := by ring
      simpa only [hE, hneg_q, hrhs] using hmul
  · -- (5a) `m = 2 * k - 1`: `χ₀ - 2 B(χ₀) = 2 - 3 φ₀(-q)`, `χ₁ - 2 B(χ₁) = 3 q⁻¹ φ₁(-q)`
    intro k hk hm_eq
    obtain ⟨hφ0, hφ1⟩ := phi0_phi1_neg_radial_limit hk hm_eq hζ
    constructor
    · have hlim : Tendsto (fun t : ℝ ↦ 2 - 3 * phi0 (-(ζ * cexp (-(t : ℂ))))) (𝓝[>] (0 : ℝ))
          (𝓝 (2 - 3 * ∑ n ∈ Finset.range k, (-ζ) ^ (n ^ 2) * qPochhammer ζ (ζ ^ 2) n)) :=
        tendsto_const_nhds.sub (hφ0.const_mul 3)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hq1 : ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
        rw [norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
      have hrel := MockTheta.FifthOrder.Fifth.chi0_rel hq1
      simp only [companion, hrel]; ring
    · have hlim : Tendsto (fun t : ℝ ↦ 3 * ((ζ * cexp (-(t : ℂ)))⁻¹ *
          phi1 (-(ζ * cexp (-(t : ℂ)))))) (𝓝[>] (0 : ℝ))
          (𝓝 (3 * ζ⁻¹ * ∑ n ∈ Finset.range k, (-ζ) ^ ((n + 1) ^ 2) * qPochhammer ζ (ζ ^ 2) n)) := by
        simpa only [mul_assoc] using (hqinv_lim.mul hφ1).const_mul 3
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hq0 : 0 < ‖ζ * cexp (-(t : ℂ))‖ :=
        norm_pos_iff.mpr (mul_ne_zero hζ_ne (Complex.exp_ne_zero _))
      have hq1 : ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
        rw [norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
      have hrel := MockTheta.FifthOrder.Fifth.chi1_rel hq0 hq1
      simp only [companion, hrel]; ring
  · -- (5b) `m = 2 * k`: `χ₀ + B(χ₀) = 3 F₀(q) - 1`, `χ₁ + B(χ₁) = 3 F₁(q)`
    intro k hk hm_eq
    obtain ⟨hF0, hF1⟩ := F0_F1_radial_limit hk (hm_eq ▸ hζ)
    constructor
    · have hlim : Tendsto (fun t : ℝ ↦ 3 * F0 (ζ * cexp (-(t : ℂ))) - 1) (𝓝[>] (0 : ℝ))
          (𝓝 (3 * (2 * ∑ n ∈ Finset.range k, ζ ^ (2 * n ^ 2) / qPochhammer ζ (ζ ^ 2) n) - 1)) :=
        (hF0.const_mul 3).sub tendsto_const_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hq1 : ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
        rw [norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
      have hrel := MockTheta.FifthOrder.Fifth.chi0_rel hq1
      simp only [companion, hrel]; ring
    · have hlim : Tendsto (fun t : ℝ ↦ 3 * F1 (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ))
          (𝓝 (3 * (2 * ∑ n ∈ Finset.range k,
            ζ ^ (2 * n * (n + 1)) / qPochhammer ζ (ζ ^ 2) (n + 1)))) :=
        hF1.const_mul 3
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hq0 : 0 < ‖ζ * cexp (-(t : ℂ))‖ :=
        norm_pos_iff.mpr (mul_ne_zero hζ_ne (Complex.exp_ne_zero _))
      have hq1 : ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
        rw [norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
      have hrel := MockTheta.FifthOrder.Fifth.chi1_rel hq0 hq1
      simp only [companion, hrel]; ring

end MockTheta.SeventeenFunctions.Fifth

namespace MockTheta.SeventeenFunctions

/-! ### Row 7.9.39: Radial limit of `R_{a, b}` at a rational point (`p6:lem:Rrational`) -/

/-- Explicit finite sum `L_{a, b}(h' / k'; D)` giving the radial limit of `R_{a, b}(h'/k' + iy)`
as `y → 0⁺` (Lemma `7.9.39`). -/
noncomputable def L_Rab (a b : ℚ) (h' : ℤ) (k' D : ℕ) : ℂ :=
  let P : ℕ := 2 * k' * D
  let ξ : ℝ := (h' : ℝ) / (k' : ℝ)
  ∑ n ∈ Finset.range P,
    let μ : ℝ := (a : ℝ) + (n : ℝ)
    cexp (-π * I * (μ : ℂ) ^ 2 * (ξ : ℂ) - 2 * π * I * (μ : ℂ) * (b : ℂ)) *
      (1 - 2 * (μ : ℂ) / (P : ℂ))

/-- Helper for `7.9.39`: the smooth profile `φ(x) = (1 - Re E(√2 x)) e^{π x²}`. -/
private noncomputable def rabPhi (x : ℝ) : ℝ :=
  (1 - (MockTheta.LerchSums.errE ((Real.sqrt 2 * x : ℝ) : ℂ)).re) * Real.exp (π * x ^ 2)

/-- First derivative of `rabPhi`. -/
private noncomputable def rabPhi' (x : ℝ) : ℝ :=
  -2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * x * rabPhi x

/-- Second derivative of `rabPhi`. -/
private noncomputable def rabPhi'' (x : ℝ) : ℝ :=
  4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2) + 2 * π * rabPhi x + 2 * π * x * rabPhi' x

private lemma rabPhi_eq_betaFn {x : ℝ} (hx : 0 ≤ x) :
    rabPhi x = MockTheta.LerchSums.betaFn (2 * x ^ 2) * Real.exp (π * x ^ 2) := by
  unfold rabPhi
  congr 1
  rcases hx.eq_or_lt with rfl | hpos
  · have h0 : MockTheta.LerchSums.errE 0 = 0 := by simp [MockTheta.LerchSums.errE]
    have hb0 : MockTheta.LerchSums.betaFn 0 = 1 := MockTheta.LerchSums.betaFn_zero
    simp [h0, hb0]
  · have hrt : 0 < Real.sqrt 2 * x := mul_pos (Real.sqrt_pos.mpr two_pos) hpos
    have hE := MockTheta.LerchSums.errE_eq_sgn_beta (Real.sqrt 2 * x)
    rw [Real.sign_of_pos hrt, one_mul, mul_pow, Real.sq_sqrt two_pos.le] at hE
    rw [hE, Complex.ofReal_re]
    ring

private lemma rabPhi_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rabPhi x ∧ rabPhi x ≤ Real.exp (-π * x ^ 2) := by
  rw [rabPhi_eq_betaFn hx]
  have h2x : 0 ≤ 2 * x ^ 2 := by positivity
  refine ⟨mul_nonneg (MockTheta.LerchSums.betaFn_nonneg h2x) (Real.exp_pos _).le, ?_⟩
  calc MockTheta.LerchSums.betaFn (2 * x ^ 2) * Real.exp (π * x ^ 2)
      ≤ Real.exp (-π * (2 * x ^ 2)) * Real.exp (π * x ^ 2) :=
        mul_le_mul_of_nonneg_right (MockTheta.LerchSums.betaFn_le_exp h2x) (Real.exp_pos _).le
    _ = Real.exp (-π * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma hasDerivAt_rabPhi (x : ℝ) : HasDerivAt rabPhi (rabPhi' x) x := by
  have hE : HasDerivAt (fun t : ℝ ↦ MockTheta.LerchSums.errE ((Real.sqrt 2 * t : ℝ) : ℂ))
      (2 * cexp (-π * ((Real.sqrt 2 * x : ℝ) : ℂ) ^ 2) * (Real.sqrt 2 : ℂ)) x := by
    have hEd : HasDerivAt MockTheta.LerchSums.errE
        (2 * cexp (-π * ((Real.sqrt 2 * x : ℝ) : ℂ) ^ 2)) ((Real.sqrt 2 * x : ℝ) : ℂ) := by
      rw [← MockTheta.LerchSums.deriv_errE]
      exact (MockTheta.LerchSums.errE_differentiable _).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * t) (Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)
    have hcomp := hEd.comp_ofReal.scomp x hlin
    exact hcomp.congr_deriv (by rw [Complex.real_smul]; ring)
  have hEre : HasDerivAt (fun t : ℝ ↦ (MockTheta.LerchSums.errE ((Real.sqrt 2 * t : ℝ) : ℂ)).re)
      (2 * Real.sqrt 2 * Real.exp (-2 * π * x ^ 2)) x := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hE
    refine h1.congr_deriv ?_
    have harg : -π * ((Real.sqrt 2 * x : ℝ) : ℂ) ^ 2 = ((-2 * π * x ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, show (Real.sqrt 2 : ℂ) ^ 2 = ((Real.sqrt 2 ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Real.sq_sqrt two_pos.le]; push_cast; ring
    rw [Complex.reCLM_apply, harg, ← Complex.ofReal_exp]
    have hreal : (2 : ℂ) * ((Real.exp (-2 * π * x ^ 2) : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) =
        ((2 * Real.sqrt 2 * Real.exp (-2 * π * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.ofReal_re]
  have h1m : HasDerivAt (fun t : ℝ ↦ 1 - (MockTheta.LerchSums.errE ((Real.sqrt 2 * t : ℝ) : ℂ)).re)
      (-(2 * Real.sqrt 2 * Real.exp (-2 * π * x ^ 2))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hEre).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (π * t ^ 2)) (Real.exp (π * x ^ 2) * (2 * π * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ π * t ^ 2) (2 * π * x) x := by
      have := ((hasDerivAt_id x).pow 2).const_mul π
      exact this.congr_deriv (by simp only [id_eq]; ring)
    exact hsq.exp
  refine (h1m.mul hexp).congr_deriv ?_
  unfold rabPhi' rabPhi
  have hexp_mul : Real.exp (-2 * π * x ^ 2) * Real.exp (π * x ^ 2) = Real.exp (-π * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -(2 * Real.sqrt 2 * Real.exp (-2 * π * x ^ 2)) * Real.exp (π * x ^ 2) +
        (1 - (MockTheta.LerchSums.errE ((Real.sqrt 2 * x : ℝ) : ℂ)).re) *
          (Real.exp (π * x ^ 2) * (2 * π * x))
      = -2 * Real.sqrt 2 * (Real.exp (-2 * π * x ^ 2) * Real.exp (π * x ^ 2)) +
          2 * π * x * ((1 - (MockTheta.LerchSums.errE ((Real.sqrt 2 * x : ℝ) : ℂ)).re) *
            Real.exp (π * x ^ 2)) := by ring
    _ = _ := by rw [hexp_mul]

private lemma hasDerivAt_rabPhi' (x : ℝ) : HasDerivAt rabPhi' (rabPhi'' x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.sqrt 2 * Real.exp (-π * t ^ 2))
      (4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -π * t ^ 2) (-2 * π * x) x := by
      have := ((hasDerivAt_id x).pow 2).const_mul (-π)
      exact this.congr_deriv (by simp only [id_eq]; ring)
    exact (hsq.exp.const_mul (-2 * Real.sqrt 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * π * t * rabPhi t) (2 * π * rabPhi x + 2 * π * x * rabPhi' x) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    exact (hl.mul (hasDerivAt_rabPhi x)).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by unfold rabPhi''; ring)

/-- Helper: one-step trapezoid identity via FTC on `[m, m + 1]`. -/
private lemma trapezoid_step {G G' G'' : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hG''_cont : Continuous G'') (m : ℕ) :
    (1 / 2 : ℝ) * (G m + G (m + 1 : ℕ)) - ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), G x =
      (1 / 2 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ),
        (x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) * G'' x := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hG'_cont : Continuous G' := continuous_iff_continuousAt.mpr fun x ↦ (hG' x).continuousAt
  let F : ℝ → ℝ := fun x ↦
    (x - (m : ℝ) - 1 / 2) * G x +
      (1 / 2 : ℝ) * ((x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x)) * G' x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F
      (G x + (1 / 2 : ℝ) * ((x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x)) * G'' x) x := by
    intro x
    have hl1 : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ) - 1 / 2) 1 x :=
      ((hasDerivAt_id x).sub_const _).sub_const _
    have hsub2 : HasDerivAt (fun t : ℝ ↦ (((m + 1 : ℕ) : ℝ) - t)) (-1) x :=
      ((hasDerivAt_const x (((m + 1 : ℕ) : ℝ))).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ (t - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - t))
        (1 * (((m + 1 : ℕ) : ℝ) - x) + (x - (m : ℝ)) * (-1)) x :=
      ((hasDerivAt_id x).sub_const _).mul hsub2
    have ht1 := hl1.mul (hG x)
    have ht2 := (hq.const_mul (1 / 2 : ℝ)).mul (hG' x)
    refine (ht1.add ht2).congr_deriv ?_
    push_cast; ring
  have hcont_int : Continuous (fun x : ℝ ↦
      G x + (1 / 2 : ℝ) * ((x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x)) * G'' x) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hF_deriv x) (hcont_int.intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))
  have hF_sub : F ((m + 1 : ℕ) : ℝ) - F (m : ℝ) = (1 / 2 : ℝ) * (G m + G (m + 1 : ℕ)) := by
    simp only [F]; push_cast; ring
  rw [hF_sub] at hftc
  have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
    (hG_cont.intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))
    ((show Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * ((x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x)) * G'' x) by
      fun_prop).intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))
  have hcmul : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ),
      (1 / 2 : ℝ) * ((x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x)) * G'' x =
      (1 / 2 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ),
        (x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) * G'' x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hadd, hcmul] at hftc
  linarith

/-- Helper: infinite trapezoid rule on `[0, ∞)` for `C²` decaying functions. -/
private lemma trapezoid_infinite {G G' G'' : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hG''_cont : Continuous G'')
    (hG_int : MeasureTheory.IntegrableOn G (Set.Ioi (0 : ℝ)))
    (hG''_int : MeasureTheory.IntegrableOn (fun x ↦ |G'' x|) (Set.Ioi (0 : ℝ)))
    (hG_sum : Summable (fun m : ℕ ↦ G m))
    (hG_zero : Tendsto (fun m : ℕ ↦ G m) atTop (𝓝 0)) :
    |(∑' m : ℕ, G m) - (∫ x in Set.Ioi (0 : ℝ), G x) - (1 / 2 : ℝ) * G 0| ≤
      (1 / 8 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |G'' x| := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hstep_bd : ∀ m : ℕ,
      |(1 / 2 : ℝ) * (G m + G (m + 1 : ℕ)) - ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), G x| ≤
        (1 / 8 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), |G'' x| := by
    intro m
    rw [trapezoid_step hG hG' hG''_cont m, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (1 / 2 : ℝ) * |∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            (x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) * G'' x|
        ≤ (1 / 2 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            |(x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) * G'' x| := by
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs hm_le
      _ ≤ (1 / 2 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (1 / 4 : ℝ) * |G'' x| := by
          gcongr
          refine intervalIntegral.integral_mono_on hm_le
            ((show Continuous (fun x : ℝ ↦ |(x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) * G'' x|) by
              fun_prop).intervalIntegrable _ _)
            ((show Continuous (fun x : ℝ ↦ (1 / 4 : ℝ) * |G'' x|) by
              fun_prop).intervalIntegrable _ _) fun x hx ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))]
          have hquad : (x - (m : ℝ)) * (((m + 1 : ℕ) : ℝ) - x) ≤ 1 / 4 := by
            push_cast; nlinarith [sq_nonneg (x - (m : ℝ) - 1 / 2)]
          exact mul_le_mul_of_nonneg_right hquad (abs_nonneg _)
      _ = (1 / 8 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), |G'' x| := by
          rw [intervalIntegral.integral_const_mul]; ring
  have hint_sum : ∀ (f : ℝ → ℝ) (_hf : Continuous f) (M : ℕ),
      ∑ m ∈ Finset.range M, (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), f x) =
        ∫ x in (0 : ℝ)..(M : ℝ), f x := by
    intro f hf M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hfin_bd : ∀ M : ℕ,
      |(∑ m ∈ Finset.range M, G m) - (1 / 2 : ℝ) * G 0 + (1 / 2 : ℝ) * G M -
          ∫ x in (0 : ℝ)..(M : ℝ), G x| ≤
        (1 / 8 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |G'' x| := by
    intro M
    have htele_sum : (∑ m ∈ Finset.range M, (1 / 2 : ℝ) * (G m + G (m + 1 : ℕ))) =
        (∑ m ∈ Finset.range M, G m) - (1 / 2 : ℝ) * G 0 + (1 / 2 : ℝ) * G M := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [← htele_sum, ← hint_sum G hG_cont M, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.range M, ((1 / 2 : ℝ) * (G m + G (m + 1 : ℕ)) -
            ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), G x)|
        ≤ ∑ m ∈ Finset.range M, |(1 / 2 : ℝ) * (G m + G (m + 1 : ℕ)) -
            ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), G x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, (1 / 8 : ℝ) * ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), |G'' x| :=
          Finset.sum_le_sum fun m _ ↦ hstep_bd m
      _ = (1 / 8 : ℝ) * ∫ x in (0 : ℝ)..(M : ℝ), |G'' x| := by
          rw [← Finset.mul_sum, hint_sum (fun x ↦ |G'' x|) hG''_cont.abs M]
      _ ≤ (1 / 8 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |G'' x| := by
          gcongr
          rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M)]
          exact MeasureTheory.setIntegral_mono_set hG''_int
            (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)
            (MeasureTheory.ae_of_all _ fun _ hx ↦ hx.1)
  have hlim_sum : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, G m) atTop (𝓝 (∑' m : ℕ, G m)) :=
    hG_sum.hasSum.tendsto_sum_nat
  have hlim_int : Tendsto (fun M : ℕ ↦ ∫ x in (0 : ℝ)..(M : ℝ), G x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), G x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hG_int tendsto_natCast_atTop_atTop
  have hlim_all : Tendsto (fun M : ℕ ↦
      |(∑ m ∈ Finset.range M, G m) - (1 / 2 : ℝ) * G 0 + (1 / 2 : ℝ) * G M -
        ∫ x in (0 : ℝ)..(M : ℝ), G x|) atTop
      (𝓝 |(∑' m : ℕ, G m) - (∫ x in Set.Ioi (0 : ℝ), G x) - (1 / 2 : ℝ) * G 0|) := by
    have h := (((hlim_sum.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * G 0))).add
      (hG_zero.const_mul (1 / 2 : ℝ))).sub hlim_int).abs
    simpa [sub_add_eq_add_sub, add_zero, sub_right_comm] using h
  exact le_of_tendsto' hlim_all hfin_bd

set_option maxHeartbeats 600000 in
-- Smooth profile φ = (1 - Re E(√2 x)) e^{π x²}, P-periodicity of χ, trapezoid rule, and limit uniqueness.
/-- **Lemma 7.9.39** (`p6:lem:Rrational`). For `a, b ∈ ℚ` with `0 < a < 1`, `ξ = h' / k'` in
lowest terms (`k' ≥ 1`), and `D ≥ 1` with `D a, D b ∈ ℤ`,
`R_{a, b}(ξ + iy) = L_{a, b}(ξ) + O(√y)` as `y → 0⁺`, independent of `D`. -/
theorem Rab_radial_limit_rational {a b : ℚ} (ha0 : 0 < a) (ha1 : a < 1)
    {h' : ℤ} {k' : ℕ} (hk' : 0 < k') (hcop : Int.gcd h' k' = 1)
    {D : ℕ} (hD : 0 < D)
    (hDa : ∃ m : ℤ, (D : ℚ) * a = (m : ℚ)) (hDb : ∃ m : ℤ, (D : ℚ) * b = (m : ℚ)) :
    (∃ C y₀ : ℝ, 0 < C ∧ 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y < y₀ →
      ‖Rab (a : ℝ) (b : ℝ) ((((h' : ℝ) / (k' : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) -
        L_Rab a b h' k' D‖ ≤ C * Real.sqrt y) ∧
    (∀ D' : ℕ, 0 < D' →
      (∃ m : ℤ, (D' : ℚ) * a = (m : ℚ)) → (∃ m : ℤ, (D' : ℚ) * b = (m : ℚ)) →
      L_Rab a b h' k' D' = L_Rab a b h' k' D) := by
  have hmain : ∀ (D0 : ℕ), 0 < D0 →
      (∃ m : ℤ, (D0 : ℚ) * a = (m : ℚ)) → (∃ m : ℤ, (D0 : ℚ) * b = (m : ℚ)) →
      ∃ C y₀ : ℝ, 0 < C ∧ 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y < y₀ →
        ‖Rab (a : ℝ) (b : ℝ) ((((h' : ℝ) / (k' : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) -
          L_Rab a b h' k' D0‖ ≤ C * Real.sqrt y := by
    intro D0 hD0 hD0a hD0b
    obtain ⟨ma, hma⟩ := hD0a
    obtain ⟨mb, hmb⟩ := hD0b
    have ha0R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    have ha1R : (a : ℝ) < 1 := by exact_mod_cast ha1
    let P : ℕ := 2 * k' * D0
    have hP_pos : 0 < P := by positivity
    have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
    have hP_neC : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
    let ξ : ℝ := (h' : ℝ) / (k' : ℝ)
    let χ : ℝ → ℂ := fun ν ↦ cexp (-π * I * (ν : ℂ) ^ 2 * (ξ : ℂ) - 2 * π * I * (ν : ℂ) * (b : ℂ))
    have hχ_norm : ∀ ν : ℝ, ‖χ ν‖ = 1 := fun ν ↦ by
      simp only [χ, Complex.norm_exp]
      have hre : (-π * I * (ν : ℂ) ^ 2 * (ξ : ℂ) - 2 * π * I * (ν : ℂ) * (b : ℂ)).re = 0 := by
        simp [sq]
      rw [hre, Real.exp_zero]
    -- Periodicity of `χ` by `P` on `a + ℤ`
    have hχ_per : ∀ (n : ℤ), χ ((n : ℝ) + (a : ℝ) + (P : ℝ)) = χ ((n : ℝ) + (a : ℝ)) := by
      intro n
      have hDaR : (D0 : ℝ) * (a : ℝ) = (ma : ℝ) := by exact_mod_cast hma
      have hDbR : (D0 : ℝ) * (b : ℝ) = (mb : ℝ) := by exact_mod_cast hmb
      have hk'_neR : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk'.ne'
      have hdiff : (-π * I * (((n : ℝ) + (a : ℝ) + (P : ℝ) : ℝ) : ℂ) ^ 2 * (ξ : ℂ) -
            2 * π * I * (((n : ℝ) + (a : ℝ) + (P : ℝ) : ℝ) : ℂ) * (b : ℂ)) =
          (-π * I * (((n : ℝ) + (a : ℝ) : ℝ) : ℂ) ^ 2 * (ξ : ℂ) -
            2 * π * I * (((n : ℝ) + (a : ℝ) : ℝ) : ℂ) * (b : ℂ)) +
          ((-(2 * (n * (D0 : ℤ) + ma) * h' + 2 * (k' : ℤ) * (D0 : ℤ) ^ 2 * h' +
              2 * (k' : ℤ) * mb) : ℤ) : ℂ) * (2 * π * I) := by
        have hPR : (P : ℝ) = 2 * (k' : ℝ) * (D0 : ℝ) := by simp only [P]; push_cast; ring
        have hDaC : (D0 : ℂ) * (a : ℂ) = (ma : ℂ) := by exact_mod_cast hDaR
        have hDbC : (D0 : ℂ) * (b : ℂ) = (mb : ℂ) := by exact_mod_cast hDbR
        have hξC : (ξ : ℂ) = (h' : ℂ) / (k' : ℂ) := by simp only [ξ]; push_cast; rfl
        have hk'_neC : (k' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk'.ne'
        push_cast [hPR, hξC]
        rw [← hDaC, ← hDbC]
        field_simp [hk'_neC]
        ring
      simp only [χ]
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hχ_per_int : ∀ (n : ℕ) (m : ℤ),
        χ (((m * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ)) = χ ((a : ℝ) + (n : ℝ)) := by
      intro n m
      induction m using Int.induction_on with
      | zero => simp [add_comm]
      | succ k ih =>
        have h1 : (((((k : ℤ) + 1) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ)) =
            (((k : ℤ) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ) + (P : ℝ) := by push_cast; ring
        rw [h1, hχ_per, ih]
      | pred k ih =>
        have h1 : ((((-(k : ℤ) - 1) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ)) + (P : ℝ) =
            (((-(k : ℤ)) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ) := by push_cast; ring
        rw [← hχ_per ((-(k : ℤ) - 1) * (P : ℤ) + (n : ℤ)), h1, ih]
    -- Global bounds on `rabPhi`, `rabPhi'`, `rabPhi''` on `[0, ∞)`
    have hφ_cont : Continuous rabPhi := continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rabPhi x).continuousAt
    have hφ'_cont : Continuous rabPhi' := continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rabPhi' x).continuousAt
    have hφ''_cont : Continuous rabPhi'' := by unfold rabPhi''; fun_prop
    have hM1 : ∀ x : ℝ, 0 ≤ x → |rabPhi' x| ≤ 2 * Real.sqrt 2 + 2 * π := by
      intro x hx
      have ⟨hφ0, hφ1⟩ := rabPhi_bounds hx
      have hx_le : x * Real.exp (-π * x ^ 2) ≤ 1 := by
        have h1 : 1 + π * x ^ 2 ≤ Real.exp (π * x ^ 2) := by linarith [Real.add_one_le_exp (π * x ^ 2)]
        have h2 : x ≤ 1 + π * x ^ 2 := by
          have hpi : (3 : ℝ) < π := Real.pi_gt_three
          nlinarith [sq_nonneg (x - 1)]
        rw [show -π * x ^ 2 = -(π * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_one (Real.exp_pos _)]
        linarith
      have he1 : Real.exp (-π * x ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg x))
      unfold rabPhi'
      calc |-2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * x * rabPhi x|
          ≤ |-2 * Real.sqrt 2 * Real.exp (-π * x ^ 2)| + |2 * π * x * rabPhi x| := abs_add_le _ _
        _ = 2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * (x * rabPhi x) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr two_pos),
              abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 2 * π * x * rabPhi x)]; ring
        _ ≤ 2 * Real.sqrt 2 * 1 + 2 * π * (x * Real.exp (-π * x ^ 2)) := by gcongr
        _ ≤ 2 * Real.sqrt 2 + 2 * π := by nlinarith [Real.pi_pos]
    let M1 : ℝ := 2 * Real.sqrt 2 + 2 * π
    have hM1_pos : 0 < M1 := by positivity
    have hφ_sub1 : ∀ x : ℝ, 0 ≤ x → |rabPhi x - 1| ≤ M1 * x := by
      intro x hx
      have h0 : rabPhi 0 = 1 := by rw [rabPhi_eq_betaFn le_rfl]; simp [MockTheta.LerchSums.betaFn_zero]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_rabPhi t) (hφ'_cont.intervalIntegrable 0 x)
      rw [h0] at hftc
      rw [← hftc]
      calc |∫ t in (0 : ℝ)..x, rabPhi' t|
          ≤ ∫ t in (0 : ℝ)..x, |rabPhi' t| := intervalIntegral.abs_integral_le_integral_abs hx
        _ ≤ ∫ _t in (0 : ℝ)..x, M1 :=
            intervalIntegral.integral_mono_on hx (hφ'_cont.abs.intervalIntegrable 0 x)
              intervalIntegrable_const fun t ht ↦ hM1 t ht.1
        _ = M1 * x := by simp [mul_comm]
    -- Integrability of `rabPhi` and `|rabPhi''|` on `Ioi 0`
    have hφ_int : MeasureTheory.IntegrableOn rabPhi (Set.Ioi (0 : ℝ)) := by
      refine (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn.mono' hφ_cont.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (rabPhi_bounds (le_of_lt hx)).1]
      exact (rabPhi_bounds (le_of_lt hx)).2
    let K : ℝ := 4 * Real.sqrt 2 * π + 2 * π + 2 * π * (2 * Real.sqrt 2 + 2 * π)
    have hK_pos : 0 < K := by positivity
    have hφ''_pt : ∀ x : ℝ, 0 ≤ x → |rabPhi'' x| ≤ K * Real.exp (-(π / 2) * x ^ 2) := by
      intro x hx0
      have ⟨hφ0, hφ1⟩ := rabPhi_bounds hx0
      have hpi2 : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
      have h1x2 : 1 + x ^ 2 ≤ Real.exp ((π / 2) * x ^ 2) := by
        have h1 := Real.add_one_le_exp ((π / 2) * x ^ 2)
        nlinarith [sq_nonneg x]
      have hx_exp : x * Real.exp (-π * x ^ 2) ≤ Real.exp (-(π / 2) * x ^ 2) := by
        have hle : x ≤ Real.exp ((π / 2) * x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
        calc x * Real.exp (-π * x ^ 2)
            ≤ Real.exp ((π / 2) * x ^ 2) * Real.exp (-π * x ^ 2) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = Real.exp (-(π / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      have hx2_exp : x ^ 2 * Real.exp (-π * x ^ 2) ≤ Real.exp (-(π / 2) * x ^ 2) := by
        have hle : x ^ 2 ≤ Real.exp ((π / 2) * x ^ 2) := by linarith
        calc x ^ 2 * Real.exp (-π * x ^ 2)
            ≤ Real.exp ((π / 2) * x ^ 2) * Real.exp (-π * x ^ 2) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = Real.exp (-(π / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      have h1_exp : Real.exp (-π * x ^ 2) ≤ Real.exp (-(π / 2) * x ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
      have hφ'_bd : |rabPhi' x| ≤ (2 * Real.sqrt 2 + 2 * π * x) * Real.exp (-π * x ^ 2) := by
        unfold rabPhi'
        calc |-2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * x * rabPhi x|
            ≤ 2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * x * rabPhi x := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr two_pos),
                abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 2 * π * x * rabPhi x)]
          _ ≤ 2 * Real.sqrt 2 * Real.exp (-π * x ^ 2) + 2 * π * x * Real.exp (-π * x ^ 2) := by gcongr
          _ = _ := by ring
      unfold rabPhi''
      calc |4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2) + 2 * π * rabPhi x + 2 * π * x * rabPhi' x|
          ≤ |4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2) + 2 * π * rabPhi x| + |2 * π * x * rabPhi' x| :=
            abs_add_le _ _
        _ ≤ |4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2)| + |2 * π * rabPhi x| +
              |2 * π * x * rabPhi' x| := by gcongr; exact abs_add_le _ _
        _ = 4 * Real.sqrt 2 * π * (x * Real.exp (-π * x ^ 2)) + 2 * π * rabPhi x +
              2 * π * x * |rabPhi' x| := by
            rw [abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt 2 * π * x * Real.exp (-π * x ^ 2)),
              abs_of_nonneg (by positivity : 0 ≤ 2 * π * rabPhi x),
              abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * x)]; ring
        _ ≤ 4 * Real.sqrt 2 * π * Real.exp (-(π / 2) * x ^ 2) + 2 * π * Real.exp (-(π / 2) * x ^ 2) +
              2 * π * x * ((2 * Real.sqrt 2 + 2 * π * x) * Real.exp (-π * x ^ 2)) := by
            gcongr; exact hφ1.trans h1_exp
        _ = (4 * Real.sqrt 2 * π + 2 * π) * Real.exp (-(π / 2) * x ^ 2) +
              4 * Real.sqrt 2 * π * (x * Real.exp (-π * x ^ 2)) +
              4 * π ^ 2 * (x ^ 2 * Real.exp (-π * x ^ 2)) := by ring
        _ ≤ (4 * Real.sqrt 2 * π + 2 * π) * Real.exp (-(π / 2) * x ^ 2) +
              4 * Real.sqrt 2 * π * Real.exp (-(π / 2) * x ^ 2) +
              4 * π ^ 2 * Real.exp (-(π / 2) * x ^ 2) := by gcongr
        _ = K * Real.exp (-(π / 2) * x ^ 2) := by simp only [K]; ring
    have hφ''_int : MeasureTheory.IntegrableOn (fun x ↦ |rabPhi'' x|) (Set.Ioi (0 : ℝ)) := by
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < π / 2)).const_mul K).integrableOn.mono'
        hφ''_cont.abs.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      exact hφ''_pt x (le_of_lt hx)
    let L2 : ℝ := ∫ x in Set.Ioi (0 : ℝ), |rabPhi'' x|
    have hL2_nn : 0 ≤ L2 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
    let C : ℝ := (P : ℝ) * (M1 * (P : ℝ) + M1 * (P : ℝ) / 2 + (P : ℝ) * L2 / 4)
    refine ⟨C, 1, by positivity, one_pos, fun y hy _ ↦ ?_⟩
    set ε : ℝ := Real.sqrt y
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr hy
    have hε_sq : ε ^ 2 = y := Real.sq_sqrt hy.le
    set τ : ℂ := (ξ : ℂ) + (y : ℂ) * I
    have hτ_im : τ.im = y := by simp [τ]
    have hτ_pos : 0 < τ.im := by rw [hτ_im]; exact hy
    -- Express `RabTerm (a : ℝ) (b : ℝ) m τ` using `rabPhi` and `χ`
    have hterm_eq : ∀ m : ℤ,
        MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) m τ =
          ((Real.sign ((m : ℝ) + (a : ℝ)) * rabPhi (|(m : ℝ) + (a : ℝ)| * ε) : ℝ) : ℂ) *
            χ ((m : ℝ) + (a : ℝ)) := by
      intro m
      unfold MockTheta.LerchSums.RabTerm
      rw [hτ_im, rabPhi_eq_betaFn (by positivity), mul_pow, sq_abs, hε_sq]
      have hexp : cexp (-π * I * (((m : ℝ) + (a : ℝ) : ℝ) : ℂ) ^ 2 * τ -
            2 * π * I * (((m : ℝ) + (a : ℝ) : ℝ) : ℂ) * ((b : ℝ) : ℂ)) =
          ((Real.exp (π * (((m : ℝ) + (a : ℝ)) ^ 2 * y)) : ℝ) : ℂ) * χ ((m : ℝ) + (a : ℝ)) := by
        simp only [χ, τ, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring_nf; rw [I_sq]; ring
      rw [hexp, show 2 * ((m : ℝ) + (a : ℝ)) ^ 2 * y = 2 * (((m : ℝ) + (a : ℝ)) ^ 2 * y) by ring]
      push_cast; ring
    -- Group `Rab (a : ℝ) (b : ℝ) τ` into `P` residue classes `m = j * P + n`
    have hRab_sum : Summable (fun m : ℤ ↦ MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) m τ) :=
      (MockTheta.LerchSums.Rab_summable (a : ℝ) (b : ℝ) hτ_pos).of_norm
    let eZ : (Σ _ : Fin P, ℤ) ≃ ℤ :=
      { toFun := fun p ↦ p.2 * (P : ℤ) + (p.1.1 : ℤ)
        invFun := fun m ↦ ⟨⟨(m % (P : ℤ)).toNat, by
          have h1 := Int.emod_nonneg m (by omega : (P : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (P : ℤ))
          omega⟩, m / (P : ℤ)⟩
        left_inv := fun ⟨⟨r, hr⟩, j⟩ ↦ by
          apply Sigma.ext
          · apply Fin.ext
            simp only [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg r)
              (Int.ofNat_lt.mpr hr), Int.toNat_natCast]
          · simp only [heq_eq_eq]
            rw [Int.mul_add_ediv_right _ _ (by omega : (P : ℤ) ≠ 0),
              Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr), add_zero]
        right_inv := fun m ↦ by
          dsimp only
          have h1 := Int.emod_nonneg m (by omega : (P : ℤ) ≠ 0)
          rw [Int.toNat_of_nonneg h1, mul_comm]
          exact Int.mul_ediv_add_emod m (P : ℤ) }
    have hSn_bound : ∀ n ∈ Finset.range P,
        let μ : ℝ := (a : ℝ) + (n : ℝ)
        let Sn : ℝ := (∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ)))) -
          ∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ)))
        HasSum (fun j : ℤ ↦ MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) (j * (P : ℤ) + (n : ℤ)) τ)
          (χ μ * (Sn : ℂ)) ∧
        |Sn - (1 - 2 * μ / (P : ℝ))| ≤ M1 * (P : ℝ) * ε + M1 * (P : ℝ) * ε / 2 + (P : ℝ) * L2 * ε / 4 := by
      intro n hn
      have hnP : n < P := Finset.mem_range.mp hn
      set μ : ℝ := (a : ℝ) + (n : ℝ)
      have hμ_pos : 0 < μ := by positivity
      have hμ_ltP : μ < (P : ℝ) := by
        have : (n : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hnP
        linarith
      -- Estimate both halves via `trapezoid_infinite`
      have hhalf : ∀ c : ℝ, 0 < c → c < (P : ℝ) →
          Summable (fun j : ℕ ↦ rabPhi (ε * (c + (P : ℝ) * (j : ℝ)))) ∧
          |(∑' j : ℕ, rabPhi (ε * (c + (P : ℝ) * (j : ℝ)))) -
              (ε * (P : ℝ))⁻¹ * (∫ x in Set.Ioi (ε * c), rabPhi x) -
              (1 / 2 : ℝ) * rabPhi (ε * c)| ≤ (1 / 8 : ℝ) * (ε * (P : ℝ)) * L2 := by
        intro c hc0 hcP
        let α : ℝ := ε * (P : ℝ)
        let β : ℝ := ε * c
        have hα_pos : 0 < α := mul_pos hε_pos hP_posR
        have hβ_pos : 0 < β := mul_pos hε_pos hc0
        let G : ℝ → ℝ := fun t ↦ rabPhi (α * t + β)
        let G' : ℝ → ℝ := fun t ↦ α * rabPhi' (α * t + β)
        let G'' : ℝ → ℝ := fun t ↦ α ^ 2 * rabPhi'' (α * t + β)
        have hG_arg : ∀ t : ℝ, ε * (c + (P : ℝ) * t) = α * t + β := fun t ↦ by simp only [α, β]; ring
        have hG_d : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
          have hl : HasDerivAt (fun s : ℝ ↦ α * s + β) α t :=
            (((hasDerivAt_id t).const_mul α).add_const β).congr_deriv (by ring)
          refine ((hasDerivAt_rabPhi (α * t + β)).comp t hl).congr_deriv ?_
          dsimp only [G']; ring
        have hG'_d : ∀ t : ℝ, HasDerivAt G' (G'' t) t := fun t ↦ by
          have hl : HasDerivAt (fun s : ℝ ↦ α * s + β) α t :=
            (((hasDerivAt_id t).const_mul α).add_const β).congr_deriv (by ring)
          refine (((hasDerivAt_rabPhi' (α * t + β)).comp t hl).const_mul α).congr_deriv ?_
          dsimp only [G'']; ring
        have hG''_cont : Continuous G'' := by simp only [G'']; fun_prop
        have hG_int : MeasureTheory.IntegrableOn G (Set.Ioi (0 : ℝ)) := by
          refine (integrable_exp_neg_mul_sq (by positivity : 0 < π * α ^ 2)).integrableOn.mono'
            (continuous_iff_continuousAt.mpr fun t ↦ (hG_d t).continuousAt).aestronglyMeasurable ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 ≤ t := le_of_lt ht
          have harg0 : 0 ≤ α * t + β := by positivity
          rw [Real.norm_eq_abs, abs_of_nonneg (rabPhi_bounds harg0).1]
          refine (rabPhi_bounds harg0).2.trans (Real.exp_le_exp.mpr ?_)
          have hsq : α ^ 2 * t ^ 2 ≤ (α * t + β) ^ 2 := by
            have : 0 ≤ α * t * β := by positivity
            nlinarith [sq_nonneg β]
          nlinarith [Real.pi_pos]
        have hG_int_eq : ∫ t in Set.Ioi (0 : ℝ), G t = α⁻¹ * ∫ x in Set.Ioi β, rabPhi x := by
          have h1 : ∀ M : ℕ, ∫ t in (0 : ℝ)..(M : ℝ), G t =
              α⁻¹ * ∫ x in β..(α * (M : ℝ) + β), rabPhi x := fun M ↦ by
            have := intervalIntegral.integral_comp_mul_add (f := rabPhi) (a := (0 : ℝ)) (b := (M : ℝ))
              hα_pos.ne' β
            simpa [G, smul_eq_mul] using this
          have hl1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hG_int
            tendsto_natCast_atTop_atTop
          have hφ_int_β : MeasureTheory.IntegrableOn rabPhi (Set.Ioi β) :=
            hφ_int.mono_set (Set.Ioi_subset_Ioi hβ_pos.le)
          have htop : Tendsto (fun M : ℕ ↦ α * (M : ℝ) + β) atTop atTop :=
            (tendsto_natCast_atTop_atTop.const_mul_atTop hα_pos).atTop_add tendsto_const_nhds
          have hl2 := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi β hφ_int_β htop).const_mul α⁻¹
          have hl1' : Tendsto (fun M : ℕ ↦ α⁻¹ * ∫ x in β..(α * (M : ℝ) + β), rabPhi x) atTop
              (𝓝 (∫ t in Set.Ioi (0 : ℝ), G t)) := by simpa only [← h1] using hl1
          exact tendsto_nhds_unique hl1' hl2
        have hG''_int : MeasureTheory.IntegrableOn (fun t ↦ |G'' t|) (Set.Ioi (0 : ℝ)) := by
          refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (π / 2) * α ^ 2)).const_mul
            (α ^ 2 * K)).integrableOn.mono' hG''_cont.abs.aestronglyMeasurable ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 ≤ t := le_of_lt ht
          have harg0 : 0 ≤ α * t + β := by positivity
          rw [Real.norm_eq_abs, abs_abs]
          simp only [G'', abs_mul, abs_of_pos (sq_pos_of_pos hα_pos)]
          have h1 := hφ''_pt (α * t + β) harg0
          have hsq : α ^ 2 * t ^ 2 ≤ (α * t + β) ^ 2 := by
            have : 0 ≤ α * t * β := by positivity
            nlinarith [sq_nonneg β]
          have h2 : Real.exp (-(π / 2) * (α * t + β) ^ 2) ≤ Real.exp (-((π / 2) * α ^ 2) * t ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          calc α ^ 2 * |rabPhi'' (α * t + β)|
              ≤ α ^ 2 * (K * Real.exp (-(π / 2) * (α * t + β) ^ 2)) := by gcongr
            _ ≤ α ^ 2 * (K * Real.exp (-((π / 2) * α ^ 2) * t ^ 2)) := by gcongr
            _ = α ^ 2 * K * Real.exp (-((π / 2) * α ^ 2) * t ^ 2) := by ring
        have hG''_int_le : ∫ t in Set.Ioi (0 : ℝ), |G'' t| ≤ α * L2 := by
          have h1 : ∀ M : ℕ, ∫ t in (0 : ℝ)..(M : ℝ), |G'' t| =
              α * ∫ x in β..(α * (M : ℝ) + β), |rabPhi'' x| := fun M ↦ by
            have h2 : ∀ t : ℝ, |G'' t| = α ^ 2 * |rabPhi'' (α * t + β)| := fun t ↦ by
              simp only [G'', abs_mul, abs_of_pos (sq_pos_of_pos hα_pos)]
            simp_rw [h2]
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_mul_add (f := fun x ↦ |rabPhi'' x|) hα_pos.ne' β]
            simp only [mul_zero, zero_add, smul_eq_mul]
            field_simp [hα_pos.ne']
          have hl1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hG''_int
            tendsto_natCast_atTop_atTop
          refine le_of_tendsto' hl1 fun M ↦ ?_
          rw [h1 M]
          gcongr
          rw [intervalIntegral.integral_of_le (by nlinarith : β ≤ α * (M : ℝ) + β)]
          exact MeasureTheory.setIntegral_mono_set hφ''_int
            (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)
            (MeasureTheory.ae_of_all _ fun x hx ↦ lt_trans hβ_pos hx.1)
        have hG_sum : Summable (fun j : ℕ ↦ G j) := by
          have hpi_α_pos : 0 < π * α ^ 2 := by positivity
          have hr : Real.exp (-(π * α ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          refine Summable.of_nonneg_of_le (fun j ↦ (rabPhi_bounds (by positivity)).1) (fun j ↦ ?_)
            (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
          rw [← Real.exp_nat_mul]
          refine (rabPhi_bounds (by positivity)).2.trans (Real.exp_le_exp.mpr ?_)
          have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) j
          have hsq : α ^ 2 * (j : ℝ) ^ 2 ≤ (α * (j : ℝ) + β) ^ 2 := by
            have : 0 ≤ α * (j : ℝ) * β := by positivity
            nlinarith [sq_nonneg β]
          have hstep1 : (j : ℝ) * (π * α ^ 2) ≤ (j : ℝ) ^ 2 * (π * α ^ 2) :=
            mul_le_mul_of_nonneg_right hj2 hpi_α_pos.le
          have hstep2 : (j : ℝ) ^ 2 * (π * α ^ 2) ≤ π * (α * (j : ℝ) + β) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
            linarith
          linarith
        have hG_zero : Tendsto (fun j : ℕ ↦ G j) atTop (𝓝 0) := hG_sum.tendsto_atTop_zero
        have htrap := trapezoid_infinite hG_d hG'_d hG''_cont hG_int hG''_int hG_sum hG_zero
        have hG0 : G 0 = rabPhi β := by simp [G]
        rw [hG_int_eq, hG0] at htrap
        refine ⟨by simpa only [G, hG_arg] using hG_sum, ?_⟩
        calc |(∑' j : ℕ, rabPhi (ε * (c + (P : ℝ) * (j : ℝ)))) -
                (ε * (P : ℝ))⁻¹ * (∫ x in Set.Ioi (ε * c), rabPhi x) -
                (1 / 2 : ℝ) * rabPhi (ε * c)|
            = |(∑' j : ℕ, G j) - α⁻¹ * (∫ x in Set.Ioi β, rabPhi x) - (1 / 2 : ℝ) * rabPhi β| := by
              simp only [G, α, β, hG_arg]
          _ ≤ (1 / 8 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), |G'' t| := htrap
          _ ≤ (1 / 8 : ℝ) * (α * L2) := by gcongr
          _ = (1 / 8 : ℝ) * (ε * (P : ℝ)) * L2 := by simp only [α]; ring
      obtain ⟨hsum_pos, hbd_pos⟩ := hhalf μ hμ_pos hμ_ltP
      obtain ⟨hsum_neg, hbd_neg⟩ := hhalf ((P : ℝ) - μ) (by linarith) (by linarith)
      refine ⟨?_, ?_⟩
      · -- `HasSum` over `j : ℤ` equals `χ μ * (Sn : ℂ)`
        have hpos_has : HasSum (fun j : ℕ ↦
            MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) ((j : ℤ) * (P : ℤ) + (n : ℤ)) τ)
            (χ μ * ((∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ)) := by
          have h1 := ((Complex.ofRealCLM.hasSum hsum_pos.hasSum).mul_left (χ μ))
          refine h1.congr_fun fun j ↦ ?_
          rw [hterm_eq, hχ_per_int n (j : ℤ)]
          have hval : (((j : ℤ) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ) = μ + (P : ℝ) * (j : ℝ) := by
            simp only [μ]; push_cast; ring
          have hpos_val : 0 < μ + (P : ℝ) * (j : ℝ) := by positivity
          rw [hval, Real.sign_of_pos hpos_val, one_mul, abs_of_pos hpos_val, mul_comm (μ + _)]
          simp only [Complex.ofRealCLM_apply]; ring
        have hneg_has : HasSum (fun j : ℕ ↦
            MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) ((-((j + 1 : ℕ) : ℤ)) * (P : ℤ) + (n : ℤ)) τ)
            (-(χ μ * ((∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ))) := by
          have h1 := ((Complex.ofRealCLM.hasSum hsum_neg.hasSum).mul_left (-(χ μ)))
          simp only [Complex.ofRealCLM_apply] at h1
          have hneg_eq : -(χ μ) * ((∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ) =
              -(χ μ * ((∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ)) := by ring
          rw [hneg_eq] at h1
          refine h1.congr_fun fun j ↦ ?_
          rw [hterm_eq, hχ_per_int n (-((j + 1 : ℕ) : ℤ))]
          have hval : (((-((j + 1 : ℕ) : ℤ)) * (P : ℤ) + (n : ℤ) : ℤ) : ℝ) + (a : ℝ) =
              -((P : ℝ) - μ + (P : ℝ) * (j : ℝ)) := by simp only [μ]; push_cast; ring
          have hpos_val : 0 < (P : ℝ) - μ + (P : ℝ) * (j : ℝ) := by
            have : 0 ≤ (P : ℝ) * (j : ℝ) := by positivity
            linarith
          rw [hval, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos hpos_val,
            mul_comm ((P : ℝ) - μ + (P : ℝ) * (j : ℝ)) ε]
          push_cast; ring
        have hcomb := hpos_has.int_rec hneg_has
        have heq_sum : χ μ * ((∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ) +
            -(χ μ * ((∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ)) =
            χ μ * (((∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ)))) -
              ∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ))) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq_sum] at hcomb
        refine hcomb.congr_fun fun j ↦ ?_
        cases j with
        | ofNat m => rfl
        | negSucc m =>
          have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
          rw [hneg]; rfl
      · -- Error bound on `Sn - (1 - 2 * μ / P)`
        set I1 := ∫ x in Set.Ioi (ε * μ), rabPhi x
        set I2 := ∫ x in Set.Ioi (ε * ((P : ℝ) - μ)), rabPhi x
        have hint_diff : I1 - I2 = ∫ x in (ε * μ)..(ε * ((P : ℝ) - μ)), rabPhi x := by
          have hsub1 : MeasureTheory.IntegrableOn rabPhi (Set.Ioi (ε * μ)) :=
            hφ_int.mono_set (Set.Ioi_subset_Ioi (by positivity))
          have hsub2 : MeasureTheory.IntegrableOn rabPhi (Set.Ioi (ε * ((P : ℝ) - μ))) :=
            hφ_int.mono_set (Set.Ioi_subset_Ioi (by nlinarith))
          rcases le_total (ε * μ) (ε * ((P : ℝ) - μ)) with hle | hle
          · rw [intervalIntegral.integral_of_le hle]
            have hunion := MeasureTheory.setIntegral_union
              (Set.Ioc_disjoint_Ioi (a := ε * μ) le_rfl)
              measurableSet_Ioi (hφ_cont.integrableOn_Ioc) hsub2
            rw [Set.Ioc_union_Ioi_eq_Ioi hle] at hunion
            linarith
          · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle]
            have hunion := MeasureTheory.setIntegral_union
              (Set.Ioc_disjoint_Ioi (a := ε * ((P : ℝ) - μ)) le_rfl)
              measurableSet_Ioi (hφ_cont.integrableOn_Ioc) hsub1
            rw [Set.Ioc_union_Ioi_eq_Ioi hle] at hunion
            linarith
        have hI_err : |(ε * (P : ℝ))⁻¹ * (I1 - I2) - (1 - 2 * μ / (P : ℝ))| ≤ M1 * (P : ℝ) * ε := by
          rw [hint_diff]
          have h1eq : (1 - 2 * μ / (P : ℝ)) =
              (ε * (P : ℝ))⁻¹ * ∫ _x in (ε * μ)..(ε * ((P : ℝ) - μ)), (1 : ℝ) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
            field_simp [hε_pos.ne', hP_posR.ne']; ring
          rw [h1eq, ← mul_sub, ← intervalIntegral.integral_sub (hφ_cont.intervalIntegrable _ _)
            intervalIntegrable_const, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hε_pos hP_posR))]
          have hle_int : |∫ x in (ε * μ)..(ε * ((P : ℝ) - μ)), (rabPhi x - 1)| ≤
              M1 * (P : ℝ) ^ 2 * ε ^ 2 := by
            have hbound_pt : ∀ x ∈ Set.uIcc (ε * μ) (ε * ((P : ℝ) - μ)),
                |rabPhi x - 1| ≤ M1 * (ε * (P : ℝ)) := by
              intro x hx
              have hx0 : 0 ≤ x := le_trans (le_min (by positivity) (by nlinarith)) hx.1
              have hxP : x ≤ ε * (P : ℝ) :=
                le_trans hx.2 (max_le (by nlinarith) (by nlinarith))
              exact (hφ_sub1 x hx0).trans (mul_le_mul_of_nonneg_left hxP hM1_pos.le)
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M1 * (ε * (P : ℝ)))
              fun x hx ↦ by rw [Real.norm_eq_abs]; exact hbound_pt x (Set.uIoc_subset_uIcc hx)
            rw [Real.norm_eq_abs] at h1
            have hlen : |ε * ((P : ℝ) - μ) - ε * μ| ≤ ε * (P : ℝ) := by
              rw [abs_le]; constructor <;> nlinarith
            calc |∫ x in (ε * μ)..(ε * ((P : ℝ) - μ)), (rabPhi x - 1)|
                ≤ M1 * (ε * (P : ℝ)) * |ε * ((P : ℝ) - μ) - ε * μ| := h1
              _ ≤ M1 * (ε * (P : ℝ)) * (ε * (P : ℝ)) := by gcongr
              _ = M1 * (P : ℝ) ^ 2 * ε ^ 2 := by ring
          calc (ε * (P : ℝ))⁻¹ * |∫ x in (ε * μ)..(ε * ((P : ℝ) - μ)), (rabPhi x - 1)|
              ≤ (ε * (P : ℝ))⁻¹ * (M1 * (P : ℝ) ^ 2 * ε ^ 2) := by gcongr
            _ = M1 * (P : ℝ) * ε := by field_simp [hε_pos.ne', hP_posR.ne']
        have hbrack : |(1 / 2 : ℝ) * (rabPhi (ε * μ) - rabPhi (ε * ((P : ℝ) - μ)))| ≤
            M1 * (P : ℝ) * ε / 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have h1 : rabPhi (ε * μ) - rabPhi (ε * ((P : ℝ) - μ)) =
              (rabPhi (ε * μ) - 1) - (rabPhi (ε * ((P : ℝ) - μ)) - 1) := by ring
          rw [h1]
          calc (1 / 2 : ℝ) * |(rabPhi (ε * μ) - 1) - (rabPhi (ε * ((P : ℝ) - μ)) - 1)|
              ≤ (1 / 2 : ℝ) * (|rabPhi (ε * μ) - 1| + |rabPhi (ε * ((P : ℝ) - μ)) - 1|) := by
                gcongr; exact abs_sub _ _
            _ ≤ (1 / 2 : ℝ) * (M1 * (ε * μ) + M1 * (ε * ((P : ℝ) - μ))) := by
                gcongr
                · exact hφ_sub1 _ (by positivity)
                · exact hφ_sub1 _ (by nlinarith)
            _ = M1 * (P : ℝ) * ε / 2 := by ring
        set S1 := ∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ)))
        set S2 := ∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ)))
        have hsplit : (S1 - S2) - (1 - 2 * μ / (P : ℝ)) =
            ((S1 - (ε * (P : ℝ))⁻¹ * I1 - (1 / 2 : ℝ) * rabPhi (ε * μ)) -
              (S2 - (ε * (P : ℝ))⁻¹ * I2 - (1 / 2 : ℝ) * rabPhi (ε * ((P : ℝ) - μ)))) +
            (((ε * (P : ℝ))⁻¹ * (I1 - I2) - (1 - 2 * μ / (P : ℝ))) +
              (1 / 2 : ℝ) * (rabPhi (ε * μ) - rabPhi (ε * ((P : ℝ) - μ)))) := by ring
        rw [hsplit]
        calc _ ≤ |(S1 - (ε * (P : ℝ))⁻¹ * I1 - (1 / 2 : ℝ) * rabPhi (ε * μ)) -
                    (S2 - (ε * (P : ℝ))⁻¹ * I2 - (1 / 2 : ℝ) * rabPhi (ε * ((P : ℝ) - μ)))| +
                  |((ε * (P : ℝ))⁻¹ * (I1 - I2) - (1 - 2 * μ / (P : ℝ))) +
                    (1 / 2 : ℝ) * (rabPhi (ε * μ) - rabPhi (ε * ((P : ℝ) - μ)))| := abs_add_le _ _
          _ ≤ (|S1 - (ε * (P : ℝ))⁻¹ * I1 - (1 / 2 : ℝ) * rabPhi (ε * μ)| +
                |S2 - (ε * (P : ℝ))⁻¹ * I2 - (1 / 2 : ℝ) * rabPhi (ε * ((P : ℝ) - μ))|) +
              (|(ε * (P : ℝ))⁻¹ * (I1 - I2) - (1 - 2 * μ / (P : ℝ))| +
                |(1 / 2 : ℝ) * (rabPhi (ε * μ) - rabPhi (ε * ((P : ℝ) - μ)))|) := by
              gcongr
              · exact abs_sub _ _
              · exact abs_add_le _ _
          _ ≤ ((1 / 8 : ℝ) * (ε * (P : ℝ)) * L2 + (1 / 8 : ℝ) * (ε * (P : ℝ)) * L2) +
              (M1 * (P : ℝ) * ε + M1 * (P : ℝ) * ε / 2) := by
              gcongr
          _ = M1 * (P : ℝ) * ε + M1 * (P : ℝ) * ε / 2 + (P : ℝ) * L2 * ε / 4 := by ring
    -- Fold the `P` residue classes into `Rab (a : ℝ) (b : ℝ) τ`
    let SnFun : ℕ → ℝ := fun n ↦
      let μ : ℝ := (a : ℝ) + (n : ℝ)
      (∑' j : ℕ, rabPhi (ε * (μ + (P : ℝ) * (j : ℝ)))) -
        ∑' j : ℕ, rabPhi (ε * ((P : ℝ) - μ + (P : ℝ) * (j : ℝ)))
    have hsig : HasSum (fun p : Σ _ : Fin P, ℤ ↦
        MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) (eZ p) τ) (Rab (a : ℝ) (b : ℝ) τ) :=
      (eZ.hasSum_iff (f := fun m ↦ MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) m τ)).mpr hRab_sum.hasSum
    have hinner : ∀ r : Fin P, HasSum (fun j : ℤ ↦
        MockTheta.LerchSums.RabTerm (a : ℝ) (b : ℝ) (eZ ⟨r, j⟩) τ)
        (χ ((a : ℝ) + (r.1 : ℝ)) * (SnFun r.1 : ℂ)) := fun r ↦
      (hSn_bound r.1 (Finset.mem_range.mpr r.2)).1
    have hRab_eq : Rab (a : ℝ) (b : ℝ) τ =
        ∑ n ∈ Finset.range P, χ ((a : ℝ) + (n : ℝ)) * (SnFun n : ℂ) := by
      rw [(hsig.sigma hinner).unique (hasSum_fintype _)]
      exact Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ χ ((a : ℝ) + (n : ℝ)) * (SnFun n : ℂ)) P
    have hLRab_eq : L_Rab a b h' k' D0 =
        ∑ n ∈ Finset.range P, χ ((a : ℝ) + (n : ℝ)) * (((1 - 2 * ((a : ℝ) + (n : ℝ)) / (P : ℝ)) : ℝ) : ℂ) := by
      unfold L_Rab
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [χ, ξ, P]; push_cast; rfl
    rw [hRab_eq, hLRab_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.range P,
            (χ ((a : ℝ) + (n : ℝ)) * (SnFun n : ℂ) -
              χ ((a : ℝ) + (n : ℝ)) * (((1 - 2 * ((a : ℝ) + (n : ℝ)) / (P : ℝ)) : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.range P,
            ‖χ ((a : ℝ) + (n : ℝ)) * (SnFun n : ℂ) -
              χ ((a : ℝ) + (n : ℝ)) * (((1 - 2 * ((a : ℝ) + (n : ℝ)) / (P : ℝ)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range P,
            (M1 * (P : ℝ) * ε + M1 * (P : ℝ) * ε / 2 + (P : ℝ) * L2 * ε / 4) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [← mul_sub, norm_mul, hχ_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact (hSn_bound n hn).2
      _ = C * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [C]; ring
  refine ⟨hmain D hD hDa hDb, fun D' hD' hD'a hD'b ↦ ?_⟩
  -- Uniqueness of radial limit as `y → 0⁺` gives `L_Rab ... D' = L_Rab ... D`
  have htend : ∀ (D0 : ℕ), 0 < D0 →
      (∃ m : ℤ, (D0 : ℚ) * a = (m : ℚ)) → (∃ m : ℤ, (D0 : ℚ) * b = (m : ℚ)) →
      Tendsto (fun y : ℝ ↦ Rab (a : ℝ) (b : ℝ) ((((h' : ℝ) / (k' : ℝ) : ℝ) : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (L_Rab a b h' k' D0)) := by
    intro D0 hD0 hD0a hD0b
    obtain ⟨C, y₀, _, hy₀, hbd⟩ := hmain D0 hD0 hD0a hD0b
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun y : ℝ ↦ C * Real.sqrt y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ C * Real.sqrt y) := by fun_prop
      have hlim := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using hlim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
    exact hbd y hy.1 hy.2
  exact tendsto_nhds_unique (htend D' hD' hD'a hD'b) (htend D hD hDa hDb)

/-! ### Row 7.9.40: Seventh order explicit `(R2)` limits (`p6:thm:seventhradial`) -/

/-- Explicit seventh-order radial limit vector `G₇(h / k)` of Theorem `7.9.40`
(`p6:thm:seventhradial`), with `ξ₀ = 21 h / k = h₀ / k₀` in lowest terms and `D = 42`. -/
noncomputable def G7Limit (h : ℤ) (k : ℕ) : Fin 3 → ℂ :=
  let q0 : ℚ := (21 * h : ℚ) / (k : ℚ)
  let h0 : ℤ := q0.num
  let k0 : ℕ := q0.den
  (-(![zeta 84 ^ (-13 : ℤ) * L_Rab (13 / 42) (-(1 / 2)) h0 k0 42 +
         zeta 84 * L_Rab (41 / 42) (-(1 / 2)) h0 k0 42,
       zeta 84 ^ (29 : ℤ) * L_Rab (11 / 42) (-(5 / 2)) h0 k0 42 +
         zeta 84 ^ (-41 : ℤ) * L_Rab (25 / 42) (-(5 / 2)) h0 k0 42,
       zeta 28 ^ (5 : ℤ) * L_Rab (23 / 42) (-(3 / 2)) h0 k0 42 +
         zeta 28 ^ (-9 : ℤ) * L_Rab (37 / 42) (-(3 / 2)) h0 k0 42] : Fin 3 → ℂ))

private lemma sqrtBranch_neg_I_mul_uhp (w : ℍ) :
    sqrtBranch (-I * (w : ℂ)) = cexp (-π * I / 4) * sqrtBranch (w : ℂ) := by
  have hw_im : 0 < (w : ℂ).im := w.im_pos
  have hw_ne : (w : ℂ) ≠ 0 := w.ne_zero
  set s : ℂ := sqrtBranch (w : ℂ)
  have hs_def : s = cexp (Complex.log (w : ℂ) / 2) := by
    dsimp only [s]; rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt, Complex.cpow_def_of_ne_zero hw_ne,
      div_eq_mul_inv]
  have hsin_pos : 0 < Real.sin (w : ℂ).arg := by
    rw [Complex.sin_arg]; exact div_pos hw_im (norm_pos_iff.mpr hw_ne)
  have harg_pos : 0 < (w : ℂ).arg := by
    by_contra hle
    have hle' : (w : ℂ).arg ≤ 0 := le_of_not_gt hle
    have hneg : -π ≤ (w : ℂ).arg := (Complex.neg_pi_lt_arg _).le
    have hsin_np := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle' hneg
    linarith
  have harg_lt_pi : (w : ℂ).arg < π := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ ?_
    rw [heq, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have hs_re : 0 < s.re := by
    rw [hs_def, Complex.exp_re]
    have hre : (Complex.log (w : ℂ) / 2).im = (w : ℂ).arg / 2 := by
      simp [Complex.div_im, Complex.log_im]
    rw [hre]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hs_im : 0 < s.im := by
    rw [hs_def, Complex.exp_im]
    have him : (Complex.log (w : ℂ) / 2).im = (w : ℂ).arg / 2 := by
      simp [Complex.div_im, Complex.log_im]
    rw [him]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hsq : (cexp (-π * I / 4) * s) ^ 2 = -I * (w : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, MockTheta.LerchSums.sqrtBranch_sq]
    have h1 : cexp ((2 : ℕ) * (-π * I / 4)) = -I := by
      have harg : ((2 : ℕ) : ℂ) * (-π * I / 4) = (-(π / 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Real.cos_neg, Real.sin_neg]
    rw [h1]
  have hv_re : 0 < (cexp (-π * I / 4) * s).re := by
    have hce : cexp (-π * I / 4) = (Real.cos (π / 4) : ℂ) - (Real.sin (π / 4) : ℂ) * I := by
      have harg : -π * I / 4 = (-(π / 4 : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [hce, Complex.mul_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_sub, zero_add]
    have hcos : 0 < Real.cos (π / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin : 0 < Real.sin (π / 4) := by rw [Real.sin_pi_div_four]; positivity
    nlinarith
  exact MockTheta.LerchSums.sqrtBranch_eq_of_sq hv_re hsq

private lemma T7Diag_unitary :
    MockTheta.SeventhOrder.T7Diagᴴ * MockTheta.SeventhOrder.T7Diag = 1 := by
  have h1 : ∀ z : ℂ, ‖z‖ = 1 → (starRingEnd ℂ) z * z = 1 := fun z hz ↦ by
    have hmc := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at hmc
    rw [mul_comm]; exact hmc
  have hz : ‖zeta 168‖ = 1 := by
    unfold zeta; rw [Complex.norm_exp]; simp [Complex.div_re]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MockTheta.SeventhOrder.T7Diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · rw [← map_inv₀]; exact h1 _ (by rw [norm_inv, hz, inv_one])
  · rw [← map_pow]; exact h1 _ (by rw [norm_pow, hz, one_pow])
  · rw [← map_pow, ← map_inv₀]; exact h1 _ (by rw [norm_inv, norm_pow, hz, one_pow, inv_one])

private lemma M7C_unitary :
    (cexp (-π * I / 4) • MockTheta.SeventhOrder.M7C)ᴴ * (cexp (-π * I / 4) • MockTheta.SeventhOrder.M7C) = 1 := by
  have hM7 := MockTheta.SeventhOrder.M7_sq
  have hM7C_ct : MockTheta.SeventhOrder.M7Cᴴ = MockTheta.SeventhOrder.M7C := by
    ext i j
    simp only [Matrix.conjTranspose_apply, MockTheta.SeventhOrder.M7C, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
    have htr : MockTheta.SeventhOrder.M7 j i = MockTheta.SeventhOrder.M7 i j := by
      have := congrFun (congrFun hM7.1 i) j; exact this
    rw [htr]
  have hM7C_sq : MockTheta.SeventhOrder.M7C * MockTheta.SeventhOrder.M7C = 1 := by
    ext i j
    have hmul := congrFun (congrFun hM7.2 i) j
    have hC := congrArg (Complex.ofReal) hmul
    simp only [Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul] at hC ⊢
    convert hC using 1
    · rfl
    · split_ifs <;> simp
  have hc_mul : star (cexp (-π * I / 4)) * cexp (-π * I / 4) = 1 := by
    have hnorm : ‖cexp (-π * I / 4)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-π * I / 4 : ℂ).re = 0 := by simp [Complex.div_re]
      rw [hre, Real.exp_zero]
    have hmc := Complex.mul_conj (cexp (-π * I / 4))
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one] at hmc
    rw [mul_comm]; exact hmc
  rw [Matrix.conjTranspose_smul, hM7C_ct, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_mul,
    one_smul, hM7C_sq]

private lemma H7_sl2_slash (σ : SL(2, ℤ)) :
    ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ,
      Aσᴴ * Aσ = 1 ∧
      ∀ (w : ℍ) (j : Fin 3),
        MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) σ w =
          (Aσ *ᵥ H7 (w : ℂ)) j := by
  have hT : ∀ (w : ℍ) (j : Fin 3),
      MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) ModularGroup.T w =
        (MockTheta.SeventhOrder.T7Diag *ᵥ H7 (w : ℂ)) j := by
    intro w j
    unfold MockTheta.FifthOrderVector.Theta.slashHalf
    have hTw : ((ModularGroup.T • w : ℍ) : ℂ) = (w : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul]; simp [add_comm]
    have h10 : ((ModularGroup.T : SL(2, ℤ)) 1 0 : ℂ) = 0 := by
      change ((0 : ℤ) : ℂ) = 0; simp
    have h11 : ((ModularGroup.T : SL(2, ℤ)) 1 1 : ℂ) = 1 := by
      change ((1 : ℤ) : ℂ) = 1; simp
    have hsb1 : sqrtBranch (1 : ℂ) = 1 :=
      MockTheta.LerchSums.sqrtBranch_eq_of_sq (by norm_num) (by norm_num)
    dsimp only
    rw [hTw, h10, h11, zero_mul, zero_add, hsb1, inv_one, one_mul,
      congrFun (MockTheta.SeventhOrder.H7_T w.im_pos) j]
  have hS : ∀ (w : ℍ) (j : Fin 3),
      MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) ModularGroup.S w =
        ((cexp (-π * I / 4) • MockTheta.SeventhOrder.M7C) *ᵥ H7 (w : ℂ)) j := by
    intro w j
    unfold MockTheta.FifthOrderVector.Theta.slashHalf
    have hSw : ((ModularGroup.S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; simp [div_eq_mul_inv]
    have h10 : ((ModularGroup.S : SL(2, ℤ)) 1 0 : ℂ) = 1 := by
      change ((1 : ℤ) : ℂ) = 1; simp
    have h11 : ((ModularGroup.S : SL(2, ℤ)) 1 1 : ℂ) = 0 := by
      change ((0 : ℤ) : ℂ) = 0; simp
    have hsb_ne : sqrtBranch (w : ℂ) ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero w.ne_zero
    dsimp only
    rw [hSw, h10, h11, one_mul, add_zero, congrFun (MockTheta.SeventhOrder.H7_S w.im_pos) j,
      Pi.smul_apply, smul_eq_mul, sqrtBranch_neg_I_mul_uhp w, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hsb_ne]
  have hprod : ∀ (γ₁ γ₂ : SL(2, ℤ)) (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℂ),
      A₁ᴴ * A₁ = 1 → A₂ᴴ * A₂ = 1 →
      (∀ (w : ℍ) (j : Fin 3), MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) γ₁ w =
        (A₁ *ᵥ H7 (w : ℂ)) j) →
      (∀ (w : ℍ) (j : Fin 3), MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) γ₂ w =
        (A₂ *ᵥ H7 (w : ℂ)) j) →
      ∃ A : Matrix (Fin 3) (Fin 3) ℂ, Aᴴ * A = 1 ∧
        ∀ (w : ℍ) (j : Fin 3),
          MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) (γ₁ * γ₂) w =
            (A *ᵥ H7 (w : ℂ)) j := by
    intro γ₁ γ₂ A₁ A₂ hU₁ hU₂ h₁ h₂
    obtain ⟨hkap, hcoc⟩ := MockTheta.FifthOrderVector.Theta.slash_cocycle γ₁ γ₂
    let κ : ℂ := MockTheta.FifthOrderVector.Theta.kappa γ₁ γ₂
    have hκ2 : κ * κ = 1 := by rcases hkap with h | h <;> simp [κ, h]
    have hκ_star : star κ * κ = 1 := by rcases hkap with h | h <;> simp [κ, h]
    refine ⟨κ • (A₁ * A₂), ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hκ_star, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc A₁ᴴ A₁ A₂, hU₁,
        Matrix.one_mul, hU₂]
    · intro w j
      have hc := hcoc (fun τ ↦ H7 (τ : ℂ) j) w
      have h1_fun : MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) γ₁ =
          fun τ : ℍ ↦ ∑ l : Fin 3, A₁ j l * H7 (τ : ℂ) l := by
        funext τ; exact h₁ τ j
      have hlin : MockTheta.FifthOrderVector.Theta.slashHalf (fun τ : ℍ ↦ ∑ l : Fin 3, A₁ j l * H7 (τ : ℂ) l) γ₂ w =
          ∑ l : Fin 3, A₁ j l * MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) l) γ₂ w := by
        unfold MockTheta.FifthOrderVector.Theta.slashHalf
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hstep : MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) (γ₁ * γ₂) w =
          κ * MockTheta.FifthOrderVector.Theta.slashHalf
            (MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) γ₁) γ₂ w := by
        rw [hc, ← mul_assoc, hκ2, one_mul]
      rw [hstep, h1_fun, hlin]
      simp_rw [h₂ w]
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
      rfl
  have hword : ∀ (L : List (SL(2, ℤ))),
      (∀ g ∈ L, g = ModularGroup.S ∨ g = ModularGroup.T) →
      ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ, Aσᴴ * Aσ = 1 ∧
        ∀ (w : ℍ) (j : Fin 3),
          MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) L.prod w =
            (Aσ *ᵥ H7 (w : ℂ)) j := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨1, by simp, fun w j ↦ ?_⟩
      unfold MockTheta.FifthOrderVector.Theta.slashHalf
      have h10 : ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by simp
      have h11 : ((1 : SL(2, ℤ)) 1 1 : ℂ) = 1 := by simp
      have hsb1 : sqrtBranch (1 : ℂ) = 1 :=
        MockTheta.LerchSums.sqrtBranch_eq_of_sq (by norm_num) (by norm_num)
      simp [h10, h11, hsb1]
    | cons g gs ih =>
      intro hLgen
      obtain ⟨A₂, hU₂, h₂⟩ := ih (fun x hx ↦ hLgen x (List.mem_cons_of_mem g hx))
      rcases hLgen g List.mem_cons_self with rfl | rfl
      · exact hprod ModularGroup.S gs.prod _ A₂ M7C_unitary hU₂ hS h₂
      · exact hprod ModularGroup.T gs.prod _ A₂ T7Diag_unitary hU₂ hT h₂
  obtain ⟨L, _, hLgen, hLprod⟩ := MockTheta.FifthOrderVector.Theta.SL2Z_positive_word σ
  rw [← hLprod]
  exact hword L hLgen

private lemma holomorphic_lip_origin {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | ‖z‖ < 1}) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ Real.exp (-2 * π) → ‖Φ z - Φ 0‖ ≤ D * ‖z‖ := by
  set ρ : ℝ := Real.exp (-2 * π)
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ {z : ℂ | ‖z‖ < 1} := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hρ_lt
  have hderiv_cont : ContinuousOn (deriv Φ) (Metric.closedBall (0 : ℂ) ρ) :=
    (hΦ.deriv hopen).continuousOn.mono hsub
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hderiv_cont
  refine ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_self]; exact (Real.exp_pos _).le
  have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, DifferentiableAt ℂ Φ w := fun w hw ↦
    hΦ.differentiableAt (hopen.mem_nhds (hsub hw))
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv Φ w‖ ≤ max B 0 := fun w hw ↦
    (hB w hw).trans (le_max_left _ _)
  simpa only [sub_zero] using (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound h0_mem hz_mem

private lemma F0_zero_val : F0 0 = 1 := by
  unfold F0
  rw [tsum_eq_single (0 : ℕ)]
  · simp [qPochhammer]
  · intro n hn
    rw [zero_pow (pow_ne_zero 2 hn), zero_div]

private lemma F1_zero_val : F1 0 = 0 := by
  unfold F1
  have hzero : ∀ n : ℕ, (0 : ℂ) ^ ((n + 1) ^ 2) / qPochhammer ((0 : ℂ) ^ (n + 1)) 0 (n + 1) = 0 := by
    intro n
    rw [zero_pow (pow_ne_zero 2 (Nat.succ_ne_zero n)), zero_div]
  simp [hzero]

private lemma H7_principal_part_decay :
    ∃ K' ε : ℝ, 0 < K' ∧ 0 < ε ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
      ‖H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))‖ ≤ K' * Real.exp (-ε * (w : ℂ).im) ∧
      ‖H7 (w : ℂ) 1‖ ≤ K' * Real.exp (-ε * (w : ℂ).im) ∧
      ‖H7 (w : ℂ) 2‖ ≤ K' * Real.exp (-ε * (w : ℂ).im) := by
  have hser := MockTheta.SeventeenFunctions.all_converge.2
  have hF0_diff : DifferentiableOn ℂ F0 {z : ℂ | ‖z‖ < 1} :=
    hser F0 (by simp [MockTheta.SeventeenFunctions.allTwentySeries])
  have hF1_diff : DifferentiableOn ℂ F1 {z : ℂ | ‖z‖ < 1} :=
    hser F1 (by simp [MockTheta.SeventeenFunctions.allTwentySeries])
  have hF2_diff : DifferentiableOn ℂ F2 {z : ℂ | ‖z‖ < 1} :=
    hser F2 (by simp [MockTheta.SeventeenFunctions.allTwentySeries])
  obtain ⟨D₀, hD₀_nn, hD₀⟩ := holomorphic_lip_origin hF0_diff
  obtain ⟨D₁, hD₁_nn, hD₁⟩ := holomorphic_lip_origin hF1_diff
  set ρ : ℝ := Real.exp (-2 * π)
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hF2_diff.continuousOn.mono fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz; exact lt_of_le_of_lt hz hρ_lt)
  -- Uniform Rab decay helper for `m = 21`, `r = 0`
  have hrab : ∀ (a b : ℝ) (c : ℂ), 0 < a → a < 1 →
      ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
        ‖c * Rab a b (21 * (w : ℂ))‖ ≤ C * Real.exp (-ε * (w : ℂ).im) := by
    intro a b c ha0 ha1
    have hbd := (MockTheta.SeventeenFunctions.Rab_scaled_decay (b := b) (r := 0) ha0 ha1
      (by norm_num : (0 : ℝ) < 21) c).2
    set δ : ℝ := min a (1 - a)
    have hδ : 0 < δ := lt_min ha0 (sub_pos.mpr ha1)
    refine ⟨‖c‖ * ∑' n : ℤ, Real.exp (-π * (((n : ℝ) + a) ^ 2 - δ ^ 2)),
      π * δ ^ 2 * 21,
      mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le),
      by positivity, fun w hw ↦ ?_⟩
    have h1 := hbd w (by linarith)
    simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_ofNat] at h1
    have hexp : Real.exp (-π * δ ^ 2 * 21 * (w : ℂ).im) = Real.exp (-(π * δ ^ 2 * 21) * (w : ℂ).im) := by
      congr 1; ring
    rw [hexp] at h1
    exact h1
  obtain ⟨C01, ε01, hC01, hε01, hb01⟩ := hrab (13 / 42) (-(1 / 2)) (zeta 84 ^ (-13 : ℤ))
    (by norm_num) (by norm_num)
  obtain ⟨C02, ε02, hC02, hε02, hb02⟩ := hrab (41 / 42) (-(1 / 2)) (zeta 84)
    (by norm_num) (by norm_num)
  obtain ⟨C11, ε11, hC11, hε11, hb11⟩ := hrab (11 / 42) (-(5 / 2)) (zeta 84 ^ (29 : ℤ))
    (by norm_num) (by norm_num)
  obtain ⟨C12, ε12, hC12, hε12, hb12⟩ := hrab (25 / 42) (-(5 / 2)) (zeta 84 ^ (-41 : ℤ))
    (by norm_num) (by norm_num)
  obtain ⟨C21, ε21, hC21, hε21, hb21⟩ := hrab (23 / 42) (-(3 / 2)) (zeta 28 ^ (5 : ℤ))
    (by norm_num) (by norm_num)
  obtain ⟨C22, ε22, hC22, hε22, hb22⟩ := hrab (37 / 42) (-(3 / 2)) (zeta 28 ^ (-9 : ℤ))
    (by norm_num) (by norm_num)
  let ε : ℝ := min (2 * π * 47 / 168)
    (min (min ε01 ε02) (min (min ε11 ε12) (min ε21 ε22)))
  have hε : 0 < ε := lt_min (by positivity)
    (lt_min (lt_min hε01 hε02) (lt_min (lt_min hε11 hε12) (lt_min hε21 hε22)))
  let K' : ℝ := max (D₀ + C01 + C02) (max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22)) + 1
  have hK' : 0 < K' := by
    have : 0 ≤ D₀ + C01 + C02 := by linarith
    have : D₀ + C01 + C02 ≤ max (D₀ + C01 + C02) (max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22)) :=
      le_max_left _ _
    linarith
  refine ⟨K', ε, hK', hε, fun w hw ↦ ?_⟩
  have hnorm_ee : ∀ (r : ℝ), ‖ee ((r : ℂ) * (w : ℂ))‖ = Real.exp (-2 * π * r * (w : ℂ).im) := by
    intro r; unfold ee; rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re]; ring
  have hq_norm : ‖ee (w : ℂ)‖ = Real.exp (-2 * π * (w : ℂ).im) := by
    simpa using hnorm_ee 1
  have hq_le : ‖ee (w : ℂ)‖ ≤ ρ := by
    rw [hq_norm]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hw])
  have hF7_eq : ∀ j : Fin 3, H7 (w : ℂ) j = F7 (w : ℂ) j - MockTheta.SeventhOrder.G7 (w : ℂ) j := fun j ↦ by
    have h := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 w.im_pos) j
    simp only [Pi.add_apply] at h; linear_combination -h
  have hexp_mono : ∀ {a : ℝ}, ε ≤ a → Real.exp (-a * (w : ℂ).im) ≤ Real.exp (-ε * (w : ℂ).im) :=
    fun ha ↦ Real.exp_le_exp.mpr (by nlinarith [w.im_pos])
  refine ⟨?_, ?_, ?_⟩
  · -- Component 0
    rw [hF7_eq 0]
    have hF0_eq : F7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ)) =
        ee (-(1 / 168 : ℂ) * (w : ℂ)) * (F0 (ee (w : ℂ)) - F0 0) := by
      rw [F0_zero_val]
      change cexp (2 * π * I * (-1 / 168 : ℂ) * (w : ℂ)) * F0 (cexp (2 * π * I * (w : ℂ))) -
          ee (-(1 / 168 : ℂ) * (w : ℂ)) = _
      have he : cexp (2 * π * I * (-1 / 168 : ℂ) * (w : ℂ)) = ee (-(1 / 168 : ℂ) * (w : ℂ)) := by
        unfold ee; exact congrArg cexp (by ring)
      rw [he]; unfold ee; ring
    have hF0_bd : ‖F7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))‖ ≤
        D₀ * Real.exp (-ε * (w : ℂ).im) := by
      rw [hF0_eq, norm_mul]
      have h1 : ‖ee (-(1 / 168 : ℂ) * (w : ℂ))‖ = Real.exp (2 * π / 168 * (w : ℂ).im) := by
        have h := hnorm_ee (-(1 / 168))
        convert h using 2
        · push_cast; ring
        · ring
      rw [h1]
      calc Real.exp (2 * π / 168 * (w : ℂ).im) * ‖F0 (ee (w : ℂ)) - F0 0‖
          ≤ Real.exp (2 * π / 168 * (w : ℂ).im) * (D₀ * Real.exp (-2 * π * (w : ℂ).im)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [← hq_norm]; exact hD₀ (ee (w : ℂ)) hq_le
        _ = D₀ * Real.exp (-(2 * π * 167 / 168) * (w : ℂ).im) := by
            rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ D₀ * Real.exp (-ε * (w : ℂ).im) :=
            mul_le_mul_of_nonneg_left (hexp_mono (le_trans (min_le_left _ _) (by linarith [Real.pi_pos]))) hD₀_nn
    have hG0_bd : ‖MockTheta.SeventhOrder.G7 (w : ℂ) 0‖ ≤ (C01 + C02) * Real.exp (-ε * (w : ℂ).im) := by
      change ‖-(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * (w : ℂ)) +
          zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * (w : ℂ)))‖ ≤ _
      rw [norm_neg]
      have h1 := (hb01 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) hC01)
      have h2 := (hb02 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))) hC02)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C01 * Real.exp (-ε * (w : ℂ).im) + C02 * Real.exp (-ε * (w : ℂ).im) := add_le_add h1 h2
        _ = (C01 + C02) * Real.exp (-ε * (w : ℂ).im) := by ring
    have hsplit : F7 (w : ℂ) 0 - MockTheta.SeventhOrder.G7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ)) =
        (F7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))) - MockTheta.SeventhOrder.G7 (w : ℂ) 0 := by ring
    rw [hsplit]
    calc ‖(F7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))) - MockTheta.SeventhOrder.G7 (w : ℂ) 0‖
        ≤ ‖F7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))‖ + ‖MockTheta.SeventhOrder.G7 (w : ℂ) 0‖ := norm_sub_le _ _
      _ ≤ D₀ * Real.exp (-ε * (w : ℂ).im) + (C01 + C02) * Real.exp (-ε * (w : ℂ).im) :=
          add_le_add hF0_bd hG0_bd
      _ = (D₀ + C01 + C02) * Real.exp (-ε * (w : ℂ).im) := by ring
      _ ≤ K' * Real.exp (-ε * (w : ℂ).im) :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [K']
            have hle1 : D₀ + C01 + C02 ≤
                max (D₀ + C01 + C02) (max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22)) :=
              le_max_left _ _
            linarith) (Real.exp_pos _).le
  · -- Component 1
    rw [hF7_eq 1]
    have hF1_bd : ‖F7 (w : ℂ) 1‖ ≤ max B₂ 0 * Real.exp (-ε * (w : ℂ).im) := by
      change ‖cexp (2 * π * I * (47 / 168 : ℂ) * (w : ℂ)) * F2 (cexp (2 * π * I * (w : ℂ)))‖ ≤ _
      have he : cexp (2 * π * I * (47 / 168 : ℂ) * (w : ℂ)) = ee ((47 / 168 : ℝ) * (w : ℂ)) := by
        unfold ee; exact congrArg cexp (by push_cast; ring)
      rw [he, norm_mul, hnorm_ee (47 / 168)]
      have hB2' : ‖F2 (cexp (2 * π * I * (w : ℂ)))‖ ≤ max B₂ 0 :=
        (hB₂ (ee (w : ℂ)) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hq_le)).trans
          (le_max_left _ _)
      calc Real.exp (-2 * π * (47 / 168) * (w : ℂ).im) * ‖F2 (cexp (2 * π * I * (w : ℂ)))‖
          ≤ Real.exp (-2 * π * (47 / 168) * (w : ℂ).im) * max B₂ 0 :=
            mul_le_mul_of_nonneg_left hB2' (Real.exp_pos _).le
        _ = max B₂ 0 * Real.exp (-(2 * π * 47 / 168) * (w : ℂ).im) := by
            rw [mul_comm]; congr 2; ring
        _ ≤ max B₂ 0 * Real.exp (-ε * (w : ℂ).im) :=
            mul_le_mul_of_nonneg_left (hexp_mono (min_le_left _ _)) (le_max_right _ _)
    have hG1_bd : ‖MockTheta.SeventhOrder.G7 (w : ℂ) 1‖ ≤ (C11 + C12) * Real.exp (-ε * (w : ℂ).im) := by
      change ‖-(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * (w : ℂ)) +
          zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * (w : ℂ)))‖ ≤ _
      rw [norm_neg]
      have h1 := (hb11 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_left _ _) (min_le_left _ _))))) hC11)
      have h2 := (hb12 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_left _ _) (min_le_right _ _))))) hC12)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C11 * Real.exp (-ε * (w : ℂ).im) + C12 * Real.exp (-ε * (w : ℂ).im) := add_le_add h1 h2
        _ = (C11 + C12) * Real.exp (-ε * (w : ℂ).im) := by ring
    calc ‖F7 (w : ℂ) 1 - MockTheta.SeventhOrder.G7 (w : ℂ) 1‖
        ≤ ‖F7 (w : ℂ) 1‖ + ‖MockTheta.SeventhOrder.G7 (w : ℂ) 1‖ := norm_sub_le _ _
      _ ≤ max B₂ 0 * Real.exp (-ε * (w : ℂ).im) + (C11 + C12) * Real.exp (-ε * (w : ℂ).im) :=
          add_le_add hF1_bd hG1_bd
      _ = (max B₂ 0 + C11 + C12) * Real.exp (-ε * (w : ℂ).im) := by ring
      _ ≤ K' * Real.exp (-ε * (w : ℂ).im) :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [K']
            have hle1 : max B₂ 0 + C11 + C12 ≤ max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22) :=
              le_max_left _ _
            have hle2 : max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22) ≤
                max (D₀ + C01 + C02) (max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22)) :=
              le_max_right _ _
            linarith) (Real.exp_pos _).le
  · -- Component 2
    rw [hF7_eq 2]
    have hF2_bd : ‖F7 (w : ℂ) 2‖ ≤ D₁ * Real.exp (-ε * (w : ℂ).im) := by
      change ‖cexp (2 * π * I * (-25 / 168 : ℂ) * (w : ℂ)) * F1 (cexp (2 * π * I * (w : ℂ)))‖ ≤ _
      have he : cexp (2 * π * I * (-25 / 168 : ℂ) * (w : ℂ)) = ee ((-(25 / 168) : ℝ) * (w : ℂ)) := by
        unfold ee; exact congrArg cexp (by push_cast; ring)
      rw [he, norm_mul, hnorm_ee (-(25 / 168))]
      have hF1_lip : ‖F1 (ee (w : ℂ))‖ ≤ D₁ * Real.exp (-2 * π * (w : ℂ).im) := by
        rw [← sub_zero (F1 (ee (w : ℂ))), ← F1_zero_val, ← hq_norm]
        exact hD₁ (ee (w : ℂ)) hq_le
      calc Real.exp (-2 * π * -(25 / 168) * (w : ℂ).im) * ‖F1 (cexp (2 * π * I * (w : ℂ)))‖
          ≤ Real.exp (-2 * π * -(25 / 168) * (w : ℂ).im) * (D₁ * Real.exp (-2 * π * (w : ℂ).im)) :=
            mul_le_mul_of_nonneg_left hF1_lip (Real.exp_pos _).le
        _ = D₁ * Real.exp (-(2 * π * 143 / 168) * (w : ℂ).im) := by
            rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ D₁ * Real.exp (-ε * (w : ℂ).im) :=
            mul_le_mul_of_nonneg_left (hexp_mono (le_trans (min_le_left _ _) (by linarith [Real.pi_pos]))) hD₁_nn
    have hG2_bd : ‖MockTheta.SeventhOrder.G7 (w : ℂ) 2‖ ≤ (C21 + C22) * Real.exp (-ε * (w : ℂ).im) := by
      change ‖-(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * (w : ℂ)) +
          zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * (w : ℂ)))‖ ≤ _
      rw [norm_neg]
      have h1 := (hb21 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))))) hC21)
      have h2 := (hb22 w hw).trans (mul_le_mul_of_nonneg_left
        (hexp_mono (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _))))) hC22)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C21 * Real.exp (-ε * (w : ℂ).im) + C22 * Real.exp (-ε * (w : ℂ).im) := add_le_add h1 h2
        _ = (C21 + C22) * Real.exp (-ε * (w : ℂ).im) := by ring
    calc ‖F7 (w : ℂ) 2 - MockTheta.SeventhOrder.G7 (w : ℂ) 2‖
        ≤ ‖F7 (w : ℂ) 2‖ + ‖MockTheta.SeventhOrder.G7 (w : ℂ) 2‖ := norm_sub_le _ _
      _ ≤ D₁ * Real.exp (-ε * (w : ℂ).im) + (C21 + C22) * Real.exp (-ε * (w : ℂ).im) :=
          add_le_add hF2_bd hG2_bd
      _ = (D₁ + C21 + C22) * Real.exp (-ε * (w : ℂ).im) := by ring
      _ ≤ K' * Real.exp (-ε * (w : ℂ).im) :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [K']
            have hle1 : D₁ + C21 + C22 ≤ max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22) :=
              le_max_right _ _
            have hle2 : max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22) ≤
                max (D₀ + C01 + C02) (max (max B₂ 0 + C11 + C12) (D₁ + C21 + C22)) :=
              le_max_right _ _
            linarith) (Real.exp_pos _).le

private lemma G7_radial_tendsto (h : ℤ) (k : ℕ) (hk : 0 < k) (j : Fin 3) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        MockTheta.SeventhOrder.G7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j)) := by
  let q0 : ℚ := (21 * h : ℚ) / (k : ℚ)
  let h0 : ℤ := q0.num
  let k0 : ℕ := q0.den
  have h21_eq : ∀ (t : ℝ),
      21 * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) =
        (((h0 : ℝ) / (k0 : ℝ) : ℝ) : ℂ) + ((21 * t / (2 * π) : ℝ) : ℂ) * I := by
    intro t
    have hqR : (h0 : ℝ) / (k0 : ℝ) = (q0 : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) q0.num_div_den
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using this
    rw [hqR]; dsimp only [q0]; push_cast; ring
  have hscale_tend : Tendsto (fun t : ℝ ↦ 21 * t / (2 * π)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ 21 * t / (2 * π)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos (mul_pos (by norm_num : (0 : ℝ) < 21) ht) (mul_pos two_pos Real.pi_pos)
  have hrab_lim : ∀ (a b : ℚ), 0 < a → a < 1 →
      (∃ m : ℤ, (42 : ℚ) * a = (m : ℚ)) → (∃ m : ℤ, (42 : ℚ) * b = (m : ℚ)) →
      Tendsto (fun t : ℝ ↦
        Rab (a : ℝ) (b : ℝ) (21 * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (L_Rab a b h0 k0 42)) := by
    intro a b ha0 ha1 hDa hDb
    obtain ⟨C, y₀, _, hy₀, hbd⟩ :=
      (Rab_radial_limit_rational ha0 ha1 q0.pos q0.reduced (by norm_num : 0 < 42) hDa hDb).1
    have hbase : Tendsto (fun y : ℝ ↦ Rab (a : ℝ) (b : ℝ)
        ((((h0 : ℝ) / (k0 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (L_Rab a b h0 k0 42)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun y : ℝ ↦ C * Real.sqrt y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun y : ℝ ↦ C * Real.sqrt y) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
      filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
      exact hbd y hy.1 hy.2
    have hcomp := hbase.comp hscale_tend
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [h21_eq t]
  have hmain : Tendsto (fun t : ℝ ↦
      MockTheta.SeventhOrder.G7 ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) j)
      (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j)) := by
    fin_cases j
    · have h1 := hrab_lim (13 / 42) (-(1 / 2)) (by norm_num) (by norm_num)
        ⟨13, by norm_num⟩ ⟨-21, by norm_num⟩
      have h2 := hrab_lim (41 / 42) (-(1 / 2)) (by norm_num) (by norm_num)
        ⟨41, by norm_num⟩ ⟨-21, by norm_num⟩
      refine (((h1.const_mul (zeta 84 ^ (-13 : ℤ))).add (h2.const_mul (zeta 84))).neg).congr fun t ↦ ?_
      change -(zeta 84 ^ (-13 : ℤ) * Rab ((13 / 42 : ℚ) : ℝ) ((-(1 / 2) : ℚ) : ℝ) _ +
          zeta 84 * Rab ((41 / 42 : ℚ) : ℝ) ((-(1 / 2) : ℚ) : ℝ) _) =
        -(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) _ +
          zeta 84 * Rab (41 / 42) (-(1 / 2)) _)
      push_cast; rfl
    · have h1 := hrab_lim (11 / 42) (-(5 / 2)) (by norm_num) (by norm_num)
        ⟨11, by norm_num⟩ ⟨-105, by norm_num⟩
      have h2 := hrab_lim (25 / 42) (-(5 / 2)) (by norm_num) (by norm_num)
        ⟨25, by norm_num⟩ ⟨-105, by norm_num⟩
      refine (((h1.const_mul (zeta 84 ^ (29 : ℤ))).add (h2.const_mul (zeta 84 ^ (-41 : ℤ)))).neg).congr fun t ↦ ?_
      change -(zeta 84 ^ (29 : ℤ) * Rab ((11 / 42 : ℚ) : ℝ) ((-(5 / 2) : ℚ) : ℝ) _ +
          zeta 84 ^ (-41 : ℤ) * Rab ((25 / 42 : ℚ) : ℝ) ((-(5 / 2) : ℚ) : ℝ) _) =
        -(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) _ +
          zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) _)
      push_cast; rfl
    · have h1 := hrab_lim (23 / 42) (-(3 / 2)) (by norm_num) (by norm_num)
        ⟨23, by norm_num⟩ ⟨-63, by norm_num⟩
      have h2 := hrab_lim (37 / 42) (-(3 / 2)) (by norm_num) (by norm_num)
        ⟨37, by norm_num⟩ ⟨-63, by norm_num⟩
      refine (((h1.const_mul (zeta 28 ^ (5 : ℤ))).add (h2.const_mul (zeta 28 ^ (-9 : ℤ)))).neg).congr fun t ↦ ?_
      change -(zeta 28 ^ (5 : ℤ) * Rab ((23 / 42 : ℚ) : ℝ) ((-(3 / 2) : ℚ) : ℝ) _ +
          zeta 28 ^ (-9 : ℤ) * Rab ((37 / 42 : ℚ) : ℝ) ((-(3 / 2) : ℚ) : ℝ) _) =
        -(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) _ +
          zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) _)
      push_cast; rfl
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [dif_pos ht]
  rfl

/-- **Theorem 7.9.40** (`p6:thm:seventhradial`). Explicit `(R2)` radial limits for the three
seventh-order mock theta functions `ℱ₀, ℱ₂, ℱ₁`:
(1) for every `σ ∈ SL(2, ℤ)` with `c ≥ 1`, a constant unitary matrix `A_σ` with
`H₇(σ • w) = √(cw + d) A_σ H₇(w)`;
(2) for `σ(i∞) = h / k`, explicit weight-`1/2` cutters `θ_{ζ, j}(τ) = θ(τ) p_j(j(168 k² τ))` on
`Γ₀(168 k²)` with `F₇(τ_t) - θ_ζ(τ_t) → G₇(h / k)` as `t → 0⁺`;
(3) equivalently for `(ℱ₀, ℱ₂, ℱ₁)` themselves with `e(-α_j τ_t) θ_{ζ, j}(τ_t)`. -/
theorem seventh_R2_explicit :
    (∀ σ : SL(2, ℤ), 0 < σ 1 0 →
      ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ,
        Aσᴴ * Aσ = 1 ∧
        ∀ w : ℍ,
          H7 ((σ • w : ℍ) : ℂ) =
            sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ))) ∧
    (∀ (h : ℤ) (k : ℕ) (hk : 0 < k) (hcop : Int.gcd h k = 1) (σ : SL(2, ℤ)),
      σ 0 0 = h → σ 1 0 = (k : ℤ) →
      have hN : 0 < 168 * k ^ 2 := mul_pos (by norm_num) (pow_pos hk 2)
      let α : Fin 3 → ℚ := ![-(1 / 168), 47 / 168, -(25 / 168)]
      let ser : Fin 3 → (ℂ → ℂ) := ![F0, F2, F1]
      ∃ p : Fin 3 → Polynomial ℂ,
        let θζ : Fin 3 → ℍ → ℂ := fun j τ ↦ thetaZero (τ : ℂ) * (p j).eval (jN (168 * k ^ 2) hN τ)
        (∀ j : Fin 3, WeaklyHolomorphicCutter 1 (θζ j)) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
              θζ j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j))) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            ser j (ee (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) -
              ee (-(α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
                θζ j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ))
            (𝓝 (ee (-(α j : ℂ) * ((h : ℂ) / (k : ℂ))) * G7Limit h k j)))) := by
  have hpart1 : ∀ σ : SL(2, ℤ), 0 < σ 1 0 →
      ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ,
        Aσᴴ * Aσ = 1 ∧
        ∀ w : ℍ,
          H7 ((σ • w : ℍ) : ℂ) =
            sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ)) := by
    intro σ _
    obtain ⟨Aσ, hU, hsl⟩ := H7_sl2_slash σ
    refine ⟨Aσ, hU, fun w ↦ ?_⟩
    funext j
    have h1 := hsl w j
    unfold MockTheta.FifthOrderVector.Theta.slashHalf at h1
    have hsb : sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ w)
    rw [Pi.smul_apply, smul_eq_mul]
    calc H7 ((σ • w : ℍ) : ℂ) j
        = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) *
            ((sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)))⁻¹ * H7 ((σ • w : ℍ) : ℂ) j) := by
          field_simp [hsb]
      _ = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) * (Aσ *ᵥ H7 (w : ℂ)) j := by rw [h1]
  refine ⟨hpart1, ?_⟩
  intro h k hk _ σ hσ0 hσ1
  have hN : 0 < 168 * k ^ 2 := mul_pos (by norm_num) (pow_pos hk 2)
  have hσ1_pos : (0 : ℤ) < σ 1 0 := by rw [hσ1]; exact_mod_cast hk
  have hk_nat : (σ 1 0).natAbs = k := by rw [hσ1]; exact Int.natAbs_natCast k
  have hN' : 0 < (σ 1 0).natAbs ^ 2 * 168 := by rw [hk_nat]; positivity
  have hjN_eq : ∀ τ : ℍ, jN ((σ 1 0).natAbs ^ 2 * 168) hN' τ = jN (168 * k ^ 2) hN τ := by
    intro τ
    unfold jN
    congr 1; apply UpperHalfPlane.ext
    change ((((σ 1 0).natAbs ^ 2 * 168 : ℕ) : ℂ) * (τ : ℂ)) =
      (((168 * k ^ 2 : ℕ) : ℂ) * (τ : ℂ))
    rw [hk_nat]; push_cast; ring
  obtain ⟨Aσ, _, hsl⟩ := H7_sl2_slash σ
  obtain ⟨K', ε, hK', hε, hdec⟩ := H7_principal_part_decay
  have hcut_j : ∀ j : Fin 3, ∃ pj : Polynomial ℂ,
      let θj : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * pj.eval (jN (168 * k ^ 2) hN τ)
      WeaklyHolomorphicCutter 1 θj ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        H7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
          θj (radialTau ((h : ℚ) / (k : ℚ)) ht)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro j
    have hE : ∀ ν ∈ ({-(1 / 168)} : Finset ℚ), ν ≤ 0 := by intro ν hν; simp at hν; linarith
    have hN0_int : ∀ ν ∈ ({-(1 / 168)} : Finset ℚ), ∃ m : ℤ, (168 : ℚ) * ν = (m : ℚ) := by
      intro ν hν; simp at hν; rw [hν]; exact ⟨-1, by norm_num⟩
    obtain ⟨pj, _, hcut, _, hlim⟩ := MockTheta.SeventeenFunctions.R2.exists_cutter_with_principal_part
      σ hσ1_pos {-(1 / 168)} hE (fun _ ↦ Aσ j 0) 168 (by norm_num) (by norm_num) hN0_int
    have hθ_eq : (fun τ : ℍ ↦ thetaZero (τ : ℂ) * pj.eval (jN ((σ 1 0).natAbs ^ 2 * 168) hN' τ)) =
        fun τ : ℍ ↦ thetaZero (τ : ℂ) * pj.eval (jN (168 * k ^ 2) hN τ) := by
      funext τ; rw [hjN_eq τ]
    refine ⟨pj, hθ_eq ▸ hcut, ?_⟩
    have hbd_j : ∃ K'' : ℝ, 0 < K'' ∧ ∀ (y : ℝ) (hy : 1 ≤ y),
        let wy : ℍ := ⟨-((σ 1 1 : ℂ) / ((σ 1 0).natAbs : ℂ)) + (y : ℂ) * I, by
          have hy0 : (0 : ℝ) < y := by linarith
          simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
            Complex.ofReal_im, zero_div, neg_zero, zero_add]
          exact hy0⟩
        ‖MockTheta.FifthOrderVector.Theta.slashHalf (fun τ ↦ H7 (τ : ℂ) j) σ wy -
          ∑ ν ∈ ({-(1 / 168)} : Finset ℚ), Aσ j 0 * ee ((ν : ℂ) * (wy : ℂ))‖ ≤
          K'' * Real.exp (-ε * y) := by
      refine ⟨(‖Aσ j 0‖ + ‖Aσ j 1‖ + ‖Aσ j 2‖ + 1) * K', by positivity, fun y hy ↦ ?_⟩
      dsimp only
      set wy : ℍ := ⟨-((σ 1 1 : ℂ) / ((σ 1 0).natAbs : ℂ)) + (y : ℂ) * I, by
        have hy0 : (0 : ℝ) < y := by linarith
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
        exact hy0⟩
      have hwy_im : (wy : ℂ).im = y := by
        change (-((σ 1 1 : ℂ) / ((σ 1 0).natAbs : ℂ)) + (y : ℂ) * I).im = y
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
          Complex.ofReal_im, zero_div, neg_zero, zero_add]
      have hwy1 : 1 ≤ (wy : ℂ).im := by rw [hwy_im]; exact hy
      obtain ⟨hd0, hd1, hd2⟩ := hdec wy hwy1
      rw [hwy_im] at hd0 hd1 hd2
      rw [hsl wy j, Finset.sum_singleton, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hcast_nu : (((-(1 / 168) : ℚ) : ℂ) * (wy : ℂ)) = -(1 / 168 : ℂ) * (wy : ℂ) := by
        push_cast; ring
      rw [hcast_nu]
      have hrearr : Aσ j 0 * H7 (wy : ℂ) 0 + Aσ j 1 * H7 (wy : ℂ) 1 + Aσ j 2 * H7 (wy : ℂ) 2 -
            Aσ j 0 * ee (-(1 / 168 : ℂ) * (wy : ℂ)) =
          Aσ j 0 * (H7 (wy : ℂ) 0 - ee (-(1 / 168 : ℂ) * (wy : ℂ))) +
            Aσ j 1 * H7 (wy : ℂ) 1 + Aσ j 2 * H7 (wy : ℂ) 2 := by ring
      rw [hrearr]
      calc ‖Aσ j 0 * (H7 (wy : ℂ) 0 - ee (-(1 / 168 : ℂ) * (wy : ℂ))) +
              Aσ j 1 * H7 (wy : ℂ) 1 + Aσ j 2 * H7 (wy : ℂ) 2‖
          ≤ ‖Aσ j 0 * (H7 (wy : ℂ) 0 - ee (-(1 / 168 : ℂ) * (wy : ℂ)))‖ +
              ‖Aσ j 1 * H7 (wy : ℂ) 1‖ + ‖Aσ j 2 * H7 (wy : ℂ) 2‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖Aσ j 0‖ * ‖H7 (wy : ℂ) 0 - ee (-(1 / 168 : ℂ) * (wy : ℂ))‖ +
              ‖Aσ j 1‖ * ‖H7 (wy : ℂ) 1‖ + ‖Aσ j 2‖ * ‖H7 (wy : ℂ) 2‖ := by
            simp only [norm_mul]
        _ ≤ ‖Aσ j 0‖ * (K' * Real.exp (-ε * y)) + ‖Aσ j 1‖ * (K' * Real.exp (-ε * y)) +
              ‖Aσ j 2‖ * (K' * Real.exp (-ε * y)) := by
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hd0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _)))
              (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _))
        _ ≤ (‖Aσ j 0‖ + ‖Aσ j 1‖ + ‖Aσ j 2‖ + 1) * K' * Real.exp (-ε * y) := by
            have h0 : 0 < K' * Real.exp (-ε * y) := mul_pos hK' (Real.exp_pos _)
            nlinarith
    have hlim' := hlim (fun τ ↦ H7 (τ : ℂ) j) ε hε hbd_j
    have hq_eq : (σ 0 0 : ℚ) / ((σ 1 0).natAbs : ℚ) = (h : ℚ) / (k : ℚ) := by
      rw [hσ0, hk_nat]
    refine hlim'.congr fun t ↦ ?_
    split_ifs with ht
    · dsimp only
      rw [hjN_eq]
      exact congrArg (fun q : ℚ ↦ H7 (radialTau q ht : ℂ) j -
        thetaZero (radialTau q ht : ℂ) * pj.eval (jN (168 * k ^ 2) hN (radialTau q ht))) hq_eq
    · rfl
  choose p hp_cut hp_lim using hcut_j
  refine ⟨p, hp_cut, ?_, ?_⟩
  · intro j
    have hsum := (hp_lim j).add (G7_radial_tendsto h k hk j)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht]
    have hF := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 (radialTau ((h : ℚ) / (k : ℚ)) ht).im_pos) j
    simp only [Pi.add_apply] at hF
    rw [hF]; ring
  · intro j
    let α : Fin 3 → ℚ := ![-(1 / 168), 47 / 168, -(25 / 168)]
    let ser : Fin 3 → (ℂ → ℂ) := ![F0, F2, F1]
    have hF_lim : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
          thetaZero (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) *
            (p j).eval (jN (168 * k ^ 2) hN (radialTau ((h : ℚ) / (k : ℚ)) ht))
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j)) := by
      have hsum := (hp_lim j).add (G7_radial_tendsto h k hk j)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dif_pos ht]
      have hF := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 (radialTau ((h : ℚ) / (k : ℚ)) ht).im_pos) j
      simp only [Pi.add_apply] at hF
      rw [hF]; ring
    have hee_lim : Tendsto (fun t : ℝ ↦
        ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(α j : ℂ) * ((h : ℂ) / (k : ℂ))))) := by
      have hc : Continuous (fun t : ℝ ↦
          ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
        unfold ee; fun_prop
      have hlim0 : Tendsto (fun t : ℝ ↦
          ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((0 / (2 * π) : ℝ) : ℂ) * I)))) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      convert hlim0 using 2
      push_cast; ring
    refine (hee_lim.mul hF_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht]
    have hrad : (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) =
        (((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    rw [← hrad]
    have hF7_j : F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j =
        ee ((α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
          ser j (ee (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) := by
      fin_cases j
      · change cexp (2 * π * I * (-1 / 168 : ℂ) * _) * F0 (cexp (2 * π * I * _)) =
          ee (((-(1 / 168 : ℚ) : ℚ) : ℂ) * _) * F0 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      · change cexp (2 * π * I * (47 / 168 : ℂ) * _) * F2 (cexp (2 * π * I * _)) =
          ee ((((47 / 168 : ℚ) : ℚ) : ℂ) * _) * F2 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      · change cexp (2 * π * I * (-25 / 168 : ℂ) * _) * F1 (cexp (2 * π * I * _)) =
          ee (((-(25 / 168 : ℚ) : ℚ) : ℂ) * _) * F1 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
    have hmul1 : ee (-(α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
        ee ((α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) = 1 := by
      unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    rw [hF7_j, mul_sub, ← mul_assoc, hmul1, one_mul]

end MockTheta.SeventeenFunctions
