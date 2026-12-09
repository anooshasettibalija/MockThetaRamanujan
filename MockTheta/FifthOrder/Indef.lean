import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder
import MockTheta.LerchSums.Ambient
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Convergence
import MockTheta.SeventhOrder.Defs
import MockTheta.FifthOrder.Hecke
import MockTheta.BaileyChain.FifthHecke
import MockTheta.MockThetaConjectures.BFunction
import MockTheta.ThirdOrder.Appell

/-!
# The two indefinite quadratic forms of the fifth order functions

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.4 The two indefinite quadratic forms.

The two indefinite quadratic forms `A₁ = diag(5, -2)` and `A₂ = diag(5, -3)`, the holomorphic and
completed indefinite theta functions `Θ^{(i)}_{a, b}` and `ϑ^{(i)}_{a, b}`, their convergence, the strict
cone indicator, Zwegers' Lemma 4.8 (`f₀, f₁, F₀, F₁` as indefinite theta functions), the eta-quotient
identities, and Zwegers' Lemma 4.11 (`ψ₀, ψ₁, φ₀, φ₁`).

## Main declarations
* `MockTheta.FifthOrder.Fifth.ThetaSgn` — Definition `p5:def:theta-sgn`, `Θ^{(i)}_{a, b}`.
* `MockTheta.FifthOrder.Fifth.vth5` — the completed theta functions `ϑ^{(i)}_{a, b}`.
* `MockTheta.FifthOrder.Fifth.ThetaSgn_summable` — Lemma `p5:lem:theta-converges`.
* `MockTheta.FifthOrder.Fifth.cone_indicator` — Lemma `p5:lem:cone-strictness`.
* `MockTheta.FifthOrder.Fifth.lemma48` — Proposition `p5:prop:lemma48` (Zwegers Lemma 4.8).
* `MockTheta.FifthOrder.Fifth.eta_quotients` — Lemma `p5:lem:eta-quotients`.
* `MockTheta.FifthOrder.Fifth.lemma411` — Proposition `p5:prop:lemma411` (Zwegers Lemma 4.11).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.4.5`, `6.4.7`, `6.4.8`,
`6.4.9`, `6.4.10`.
-/

namespace MockTheta.FifthOrder.Fifth

open Complex Real Filter Topology Matrix
open MockTheta.IndefiniteTheta (quadForm bilinForm indefTheta)
open MockTheta.SeventhOrder (zeta)
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1)

/-! ### Indefinite quadratic form data (`p5:def:AB-fifth`, `p5:def:theta-sgn`) -/

/-- First rank-2 indefinite matrix `A₁ = diag(5, -2)` (`p5:def:AB-fifth`). -/
def A1 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![5, 0; 0, -2]

/-- Second rank-2 indefinite matrix `A₂ = diag(5, -3)` (`p5:def:AB-fifth`). -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![5, 0; 0, -3]

/-- Cone vector `c^{(1)}_1 = (2, 5)ᵀ` for `A₁`. -/
def c1_1 : Fin 2 → ℝ := ![2, 5]

/-- Cone vector `c^{(1)}_2 = (-2, 5)ᵀ` for `A₁`. -/
def c1_2 : Fin 2 → ℝ := ![-2, 5]

/-- Cone vector `c^{(2)}_1 = (3, 5)ᵀ` for `A₂`. -/
def c2_1 : Fin 2 → ℝ := ![3, 5]

/-- Cone vector `c^{(2)}_2 = (-3, 5)ᵀ` for `A₂`. -/
def c2_2 : Fin 2 → ℝ := ![-3, 5]

/-- Family matrix indexed by `i : Fin 2` (`0 ↦ A₁`, `1 ↦ A₂`). -/
def matOf : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => A1
  | 1 => A2

/-- First cone vector `c^{(i)}_1` (`0 ↦ (2, 5)`, `1 ↦ (3, 5)`). -/
def cVec1 : Fin 2 → (Fin 2 → ℝ)
  | 0 => c1_1
  | 1 => c2_1

/-- Second cone vector `c^{(i)}_2` (`0 ↦ (-2, 5)`, `1 ↦ (-3, 5)`). -/
def cVec2 : Fin 2 → (Fin 2 → ℝ)
  | 0 => c1_2
  | 1 => c2_2

/-- Quadratic form `Q_i(x) = ½ ⟨x, A_i x⟩`. -/
noncomputable def Q5 (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  quadForm (matOf i) x

/-- Bilinear form `B_i(x, y) = ⟨x, A_i y⟩`. -/
noncomputable def B5 (i : Fin 2) (x y : Fin 2 → ℝ) : ℝ :=
  bilinForm (matOf i) x y

/-- Summand of the holomorphic indefinite theta series `Θ^{(i)}_{a, b}(τ)` (`p5:def:theta-sgn`). -/
noncomputable def ThetaSgnTerm (i : Fin 2) (a b : Fin 2 → ℝ) (n : Fin 2 → ℤ) (τ : ℂ) : ℂ :=
  let ν : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ)
  (((Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i))) : ℝ) : ℂ) *
    cexp (2 * π * I * (Q5 i ν : ℂ) * τ + 2 * π * I * (B5 i ν b : ℂ))

/-- **Definition `p5:def:theta-sgn`** (row `6.4.7` name in `docs/STATEMENTS.md`). The holomorphic
indefinite theta series `Θ^{(i)}_{a, b}(τ)` (`i = 0` for `A₁`, `i = 1` for `A₂`). -/
noncomputable def ThetaSgn (i : Fin 2) (a b : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  ∑' n : Fin 2 → ℤ, ThetaSgnTerm i a b n τ

/-- The completed indefinite theta function `ϑ^{(i)}_{a, b}(τ)` (`p5:def:theta-sgn`),
using `IndefiniteTheta`'s `MockTheta.IndefiniteTheta.indefTheta`. -/
noncomputable def vth5 (i : Fin 2) (a b : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  indefTheta (matOf i) (cVec1 i) (cVec2 i) a b τ

private lemma sign_diff_eq (i : Fin 2) (ν : Fin 2 → ℝ) :
    Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i)) =
      Real.sign (ν 0 - ν 1) + Real.sign (ν 0 + ν 1) := by
  have key : ∀ t : ℝ, 0 < t → ∀ x : ℝ, Real.sign (t * x) = Real.sign x := by
    intro t ht x
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg ht h)]
    · simp [h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos ht h)]
  have hneg : ∀ x : ℝ, Real.sign (-x) = -Real.sign x := fun x ↦ Real.sign_neg
  fin_cases i
  · have h1 : B5 0 ν (cVec1 0) = 10 * (ν 0 - ν 1) := by
      simp [B5, bilinForm, matOf, A1, cVec1, c1_1, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h2 : B5 0 ν (cVec2 0) = -(10 * (ν 0 + ν 1)) := by
      simp [B5, bilinForm, matOf, A1, cVec2, c1_2, mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [Fin.zero_eta] at h1 h2 ⊢
    rw [h1, h2, hneg, key 10 (by norm_num), key 10 (by norm_num)]; ring
  · have h1 : B5 1 ν (cVec1 1) = 15 * (ν 0 - ν 1) := by
      simp [B5, bilinForm, matOf, A2, cVec1, c2_1, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h2 : B5 1 ν (cVec2 1) = -(15 * (ν 0 + ν 1)) := by
      simp [B5, bilinForm, matOf, A2, cVec2, c2_2, mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [Fin.mk_one] at h1 h2 ⊢
    rw [h1, h2, hneg, key 15 (by norm_num), key 15 (by norm_num)]; ring

/-! ### Row 6.4.5: Convergence of `Θ^{(i)}_{a, b}` (`p5:lem:theta-converges`) -/

private lemma Q5_ge_norm_sq (i : Fin 2) (ν : Fin 2 → ℝ)
    (h : Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i)) ≠ 0) :
    ‖ν‖ ^ 2 ≤ Q5 i ν := by
  rw [sign_diff_eq] at h
  have h01 : ν 1 ^ 2 ≤ ν 0 ^ 2 := by
    by_contra hlt; push Not at hlt
    apply h
    have : (ν 0 - ν 1) * (ν 0 + ν 1) < 0 := by nlinarith
    rcases mul_neg_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Real.sign_of_pos h1, Real.sign_of_neg h2]; norm_num
    · rw [Real.sign_of_neg h1, Real.sign_of_pos h2]; norm_num
  have hn : ‖ν‖ ≤ |ν 0| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k ↦ ?_
    fin_cases k
    · simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using sq_le_sq.1 h01
  have hn2 : ‖ν‖ ^ 2 ≤ ν 0 ^ 2 := by
    rw [← sq_abs (ν 0)]; exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hQ : Q5 i ν = (5 * ν 0 ^ 2 - (if i = 0 then 2 else 3) * ν 1 ^ 2) / 2 := by
    fin_cases i <;> simp [Q5, quadForm, matOf, A1, A2, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hQ]
  have h3 : (if i = 0 then (2 : ℝ) else 3) ≤ 3 := by split_ifs <;> norm_num
  have h0 : (0 : ℝ) ≤ (if i = 0 then (2 : ℝ) else 3) := by split_ifs <;> norm_num
  nlinarith [sq_nonneg (ν 1), mul_le_mul_of_nonneg_right h3 (sq_nonneg (ν 1)),
    mul_le_mul_of_nonneg_left h01 h0]

private lemma norm_ThetaSgnTerm_le (i : Fin 2) (a b : Fin 2 → ℝ) (n : Fin 2 → ℤ) {τ : ℂ}
    {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ τ.im) :
    ‖ThetaSgnTerm i a b n τ‖ ≤ 2 * Real.exp (-((2 * π * T) * ‖a + fun k ↦ (n k : ℝ)‖ ^ 2)) := by
  set ν : Fin 2 → ℝ := a + fun k ↦ (n k : ℝ) with hν
  unfold ThetaSgnTerm
  simp only [← hν]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (2 * π * I * (Q5 i ν : ℂ) * τ + 2 * π * I * (B5 i ν b : ℂ)).re =
      -(2 * π * Q5 i ν * τ.im) := by simp [Complex.mul_re]
  rw [hre]
  by_cases hw : Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i)) = 0
  · rw [hw, abs_zero, zero_mul]; positivity
  · have hQ := Q5_ge_norm_sq i ν hw
    have hw2 : |Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i))| ≤ 2 := by
      have s1 := Real.sign_apply_eq (B5 i ν (cVec1 i))
      have s2 := Real.sign_apply_eq (B5 i ν (cVec2 i))
      rcases s1 with h1 | h1 | h1 <;> rcases s2 with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
    have : T * ‖ν‖ ^ 2 ≤ τ.im * Q5 i ν :=
      mul_le_mul hT hQ (sq_nonneg _) (hT0.trans hT)
    refine mul_le_mul hw2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
    nlinarith [Real.pi_pos]

private lemma summable_gauss_lattice5 (a : Fin 2 → ℝ) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : Fin 2 → ℤ ↦ Real.exp (-(s * ‖a + fun i ↦ (n i : ℝ)‖ ^ 2))) := by
  have h := (MockTheta.IndefiniteTheta.lattice_sum_exp_linear a Set.univ (fun v ↦ s * ‖v‖ ^ 2) (m := 1)
    (C := 1 / (4 * s)) one_pos (by positivity) fun n _ ↦ by
      have : 0 ≤ s * (‖a + fun i ↦ (n i : ℝ)‖ - 1 / (2 * s)) ^ 2 := by positivity
      have e : s * (‖a + fun i ↦ (n i : ℝ)‖ - 1 / (2 * s)) ^ 2 =
          s * ‖a + fun i ↦ (n i : ℝ)‖ ^ 2 - ‖a + fun i ↦ (n i : ℝ)‖ + 1 / (4 * s) := by
        field_simp; ring
      linarith).2.1
  exact (Equiv.Set.univ (Fin 2 → ℤ)).symm.summable_iff.2 h

/-- **Lemma 6.4.5** (`p5:lem:theta-converges`). For both `i ∈ {0, 1}` (`A₁, A₂`) and all
`a, b ∈ ℝ²`, the series `Θ^{(i)}_{a, b}(τ)` converges absolutely and locally uniformly on `ℍ`. -/
theorem ThetaSgn_summable (i : Fin 2) (a b : Fin 2 → ℝ) :
    (∀ τ : ℂ, 0 < τ.im → Summable (fun n : Fin 2 → ℤ ↦ ‖ThetaSgnTerm i a b n τ‖)) ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin 2 → ℤ)) (τ : ℂ) ↦ ∑ n ∈ s, ThetaSgnTerm i a b n τ)
      (ThetaSgn i a b) atTop {τ : ℂ | 0 < τ.im} := by
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_ThetaSgnTerm_le i a b n hτ.le le_rfl)
      ((summable_gauss_lattice5 a (by positivity : 0 < 2 * π * τ.im)).mul_left 2)
  · refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun τ₀ hτ₀ ↦ ?_
    have hτ₀' : (0 : ℝ) < τ₀.im := hτ₀
    refine ⟨{τ : ℂ | τ₀.im / 2 < τ.im}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp; linarith)), ?_⟩
    exact tendstoUniformlyOn_tsum (f := fun n τ ↦ ThetaSgnTerm i a b n τ)
      ((summable_gauss_lattice5 a (by positivity : 0 < 2 * π * (τ₀.im / 2))).mul_left 2)
      fun n τ hτ ↦ norm_ThetaSgnTerm_le i a b n (by linarith) (le_of_lt hτ)

/-! ### Row 6.4.7: Strict cone indicator (`p5:lem:cone-strictness`) -/

private lemma sign_frac_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℤ) :
    Real.sign (α + n) = if 0 ≤ n then 1 else -1 := by
  split_ifs with h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    exact Real.sign_of_pos (by linarith)
  · have : n ≤ -1 := by omega
    have : (n : ℝ) ≤ -1 := by exact_mod_cast this
    exact Real.sign_of_neg (by linarith)

private lemma sign_frac_neg {α : ℝ} (h0 : -1 < α) (h1 : α < 0) (n : ℤ) :
    Real.sign (α + n) = if 0 < n then 1 else -1 := by
  split_ifs with h
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact Real.sign_of_pos (by linarith)
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 h)
    exact Real.sign_of_neg (by linarith)

private lemma sign_ne_zero_of_not_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) : Real.sign x ≠ 0 := by
  intro h
  have : x = 0 := by
    rcases lt_trichotomy x 0 with h' | h' | h'
    · rw [Real.sign_of_neg h'] at h; norm_num at h
    · exact h'
    · rw [Real.sign_of_pos h'] at h; norm_num at h
  exact hx 0 (by simp [this])

private lemma sign_eq_one_iff_ceil {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (n : ℤ) :
    Real.sign (n - x) = 1 ↔ ⌈x⌉ ≤ n := by
  rw [Int.ceil_le]
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    rw [Real.sign_of_neg (by linarith)] at h; norm_num at h
  · intro h
    exact Real.sign_of_pos (by have := hx n; exact sub_pos.2 (lt_of_le_of_ne h this))

/-- **Lemma 6.4.7** (`p5:lem:cone-strictness`). For `a = (a₀, a₁) ∈ ℝ²` with `a₀ ± a₁ ∉ ℤ` and
`ν = (a₀ + m, a₁ + k)` (`m, k ∈ ℤ`), the signs `sgn(ν₀ - ν₁)` and `sgn(ν₀ + ν₁)` are never `0`
and equal `+1` iff `m - k ≥ ⌈a₁ - a₀⌉` resp. `m + k ≥ ⌈-a₀ - a₁⌉`. For the characteristic vectors
`a` appearing in Lemmas 6.4.8 and 6.4.10, `sgn B_i(ν, c^{(i)}_1) - sgn B_i(ν, c^{(i)}_2)` equals
`2 (1_{m + k ≥ 0, m - k □ 0} - 1_{m + k < 0, m - k □̄ 0})`, with `□ = (>)` for
`a ∈ {(1/5, 1/4), (1/10, 1/6)}` and `□ = (≥)` for the other six choices. -/
theorem cone_indicator :
    (∀ (a : Fin 2 → ℝ), (∀ z : ℤ, a 0 - a 1 ≠ z) → (∀ z : ℤ, a 0 + a 1 ≠ z) →
      ∀ m k : ℤ,
        let ν₀ : ℝ := a 0 + m
        let ν₁ : ℝ := a 1 + k
        Real.sign (ν₀ - ν₁) ≠ 0 ∧ Real.sign (ν₀ + ν₁) ≠ 0 ∧
        (Real.sign (ν₀ - ν₁) = 1 ↔ ⌈a 1 - a 0⌉ ≤ m - k) ∧
        (Real.sign (ν₀ + ν₁) = 1 ↔ ⌈-a 0 - a 1⌉ ≤ m + k)) ∧
    (∀ (i : Fin 2) (a : Fin 2 → ℝ),
      a ∈ ({![(1 / 10 : ℝ), 0], ![3 / 10, 0], ![2 / 5, 1 / 4],
            ![3 / 10, 1 / 6], ![1 / 5, 1 / 6], ![2 / 5, 1 / 6]} : Set (Fin 2 → ℝ)) →
      ∀ m k : ℤ,
        let ν : Fin 2 → ℝ := a + fun r ↦ ((![m, k] r : ℤ) : ℝ)
        Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i)) =
          if 0 ≤ m + k ∧ 0 ≤ m - k then 2
          else if m + k < 0 ∧ m - k < 0 then -2
          else 0) ∧
    (∀ (i : Fin 2) (a : Fin 2 → ℝ),
      a ∈ ({![(1 / 5 : ℝ), 1 / 4], ![1 / 10, 1 / 6]} : Set (Fin 2 → ℝ)) →
      ∀ m k : ℤ,
        let ν : Fin 2 → ℝ := a + fun r ↦ ((![m, k] r : ℤ) : ℝ)
        Real.sign (B5 i ν (cVec1 i)) - Real.sign (B5 i ν (cVec2 i)) =
          if 0 ≤ m + k ∧ 0 < m - k then 2
          else if m + k < 0 ∧ m - k ≤ 0 then -2
          else 0) := by
  refine ⟨fun a h1 h2 m k ↦ ?_, fun i a ha m k ↦ ?_, fun i a ha m k ↦ ?_⟩
  · simp only
    have e1 : a 0 + m - (a 1 + k) = ((m - k : ℤ) : ℝ) - (a 1 - a 0) := by push_cast; ring
    have e2 : a 0 + m + (a 1 + k) = ((m + k : ℤ) : ℝ) - (-a 0 - a 1) := by push_cast; ring
    have n1 : ∀ z : ℤ, a 1 - a 0 ≠ z := fun z h ↦ h1 (-z) (by push_cast; linarith)
    have n2 : ∀ z : ℤ, -a 0 - a 1 ≠ z := fun z h ↦ h2 (-z) (by push_cast; linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact sign_ne_zero_of_not_int fun z h ↦ n1 (m - k - z) (by push_cast at h ⊢; linarith)
    · rw [e2]; exact sign_ne_zero_of_not_int fun z h ↦ n2 (m + k - z) (by push_cast at h ⊢; linarith)
    · rw [e1]; exact sign_eq_one_iff_ceil n1 _
    · rw [e2]; exact sign_eq_one_iff_ceil n2 _
  · simp only
    rw [sign_diff_eq]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e1 : ∀ x y : ℝ, x + m - (y + k) = (x - y) + ((m - k : ℤ) : ℝ) := by intros; push_cast; ring
    have e2 : ∀ x y : ℝ, x + m + (y + k) = (x + y) + ((m + k : ℤ) : ℝ) := by intros; push_cast; ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      rw [e1, e2, sign_frac_pos (by norm_num) (by norm_num), sign_frac_pos (by norm_num) (by norm_num)] <;>
      split_ifs <;> norm_num <;> omega
  · simp only
    rw [sign_diff_eq]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e1 : ∀ x y : ℝ, x + m - (y + k) = (x - y) + ((m - k : ℤ) : ℝ) := by intros; push_cast; ring
    have e2 : ∀ x y : ℝ, x + m + (y + k) = (x + y) + ((m + k : ℤ) : ℝ) := by intros; push_cast; ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      rw [e1, e2, sign_frac_neg (by norm_num) (by norm_num), sign_frac_pos (by norm_num) (by norm_num)] <;>
      split_ifs <;> norm_num <;> omega

/-! ### Proof of row 6.4.8 (`p5:prop:lemma48`) and shared helpers for 6.4.8 / 6.4.10 -/

private lemma norm_lt_one_of_re_neg {z : ℂ} (hz : z.re < 0) : ‖cexp z‖ < 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 hz

private lemma zeta_zpow5 (n : ℕ) (k : ℤ) : zeta n ^ k = cexp (2 * π * I * k / n) := by
  unfold zeta; rw [← Complex.exp_int_mul]; ring_nf

private lemma norm_q_lt {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ)‖ < 1 :=
  norm_lt_one_of_re_neg (by
    have : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [Complex.mul_re]
    rw [this]; have := Real.pi_pos; nlinarith)

private lemma norm_p_lt {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 :=
  norm_lt_one_of_re_neg (by
    have : (π * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re]
    rw [this]; have := Real.pi_pos; nlinarith)

private lemma p_sq (τ : ℂ) : cexp (π * I * τ) ^ 2 = cexp (2 * π * I * τ) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma eta_poch (τ : ℂ) :
    LerchSums.eta τ = cexp (2 * π * I * τ / 24) *
      qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) := by
  unfold LerchSums.eta qPochhammerInf
  congr 1
  exact tprod_congr fun n ↦ by rw [pow_succ']

/-- Splitting a lattice sum weighted by `±2` on two disjoint cones. -/
private lemma tsum_cone_split (f T : ℤ × ℤ → ℂ) (P1 P2 : ℤ × ℤ → Prop)
    [DecidablePred P1] [DecidablePred P2] (hdisj : ∀ p, P1 p → ¬ P2 p)
    (hf : ∀ p, f p = (if P1 p then (2 : ℂ) else if P2 p then -2 else 0) * T p)
    (hs : Summable f) :
    ∑' p, f p = 2 * ((∑' p : {p // P1 p}, T p) - ∑' p : {p // P2 p}, T p) := by
  have hf' : f = fun p ↦ 2 * {p | P1 p}.indicator T p - 2 * {p | P2 p}.indicator T p := by
    funext p
    rw [hf p]
    by_cases h1 : P1 p
    · have h2 := hdisj p h1
      simp [Set.indicator, h1, h2]
    · by_cases h2 : P2 p
      · simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1, h2]
  have e1 : {p | P1 p}.indicator T = fun p ↦ (1 / 2 : ℂ) * {p | P1 p}.indicator f p := by
    funext p
    by_cases h1 : P1 p
    · simp [Set.indicator, h1, hf p]
    · simp [Set.indicator, h1]
  have e2 : {p | P2 p}.indicator T = fun p ↦ (-1 / 2 : ℂ) * {p | P2 p}.indicator f p := by
    funext p
    by_cases h2 : P2 p
    · have h1 : ¬ P1 p := fun h ↦ hdisj p h h2
      simp only [Set.indicator, Set.mem_ofPred_eq, h2, ite_true, hf p, h1, ite_false]
      ring
    · simp [Set.indicator, h2]
  have s1 : Summable ({p | P1 p}.indicator T) := by
    rw [e1]; exact (hs.indicator _).mul_left _
  have s2 : Summable ({p | P2 p}.indicator T) := by
    rw [e2]; exact (hs.indicator _).mul_left _
  rw [hf', (s1.mul_left 2).tsum_sub (s2.mul_left 2), tsum_mul_left, tsum_mul_left,
    ← tsum_subtype, ← tsum_subtype, mul_sub]
  rfl

/-- `Θ^{(i)}_{a, b}` as `2K` times a difference of two cone sums, given the sign weight on the
lattice and the shape `K g(m, k)` of each exponential. -/
private lemma ThetaSgn_eq_cone (i : Fin 2) (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (P1 P2 : ℤ × ℤ → Prop) [DecidablePred P1] [DecidablePred P2]
    (hdisj : ∀ p, P1 p → ¬ P2 p) (K : ℂ) (g : ℤ × ℤ → ℂ)
    (hsign : ∀ m k : ℤ,
      Real.sign (B5 i (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) (cVec1 i)) -
          Real.sign (B5 i (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) (cVec2 i)) =
        if P1 (m, k) then 2 else if P2 (m, k) then -2 else 0)
    (hterm : ∀ m k : ℤ,
      cexp (2 * π * I * (Q5 i (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
          2 * π * I * (B5 i (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) b : ℂ)) = K * g (m, k)) :
    ThetaSgn i a b τ = 2 * K * ((∑' p : {p // P1 p}, g p) - ∑' p : {p // P2 p}, g p) := by
  let e := finTwoArrowEquiv ℤ
  have hs : Summable (fun p : ℤ × ℤ ↦ ThetaSgnTerm i a b (e.symm p) τ) :=
    (e.symm.summable_iff).2 (((ThetaSgn_summable i a b).1 τ hτ).of_norm)
  rw [ThetaSgn, ← e.symm.tsum_eq]
  rw [tsum_cone_split _ (fun p ↦ K * g p) P1 P2 hdisj ?_ hs]
  · rw [tsum_mul_left, tsum_mul_left]; ring
  · rintro ⟨m, k⟩
    have hsg := hsign m k
    have htm := hterm m k
    simp only [ThetaSgnTerm, e, finTwoArrowEquiv_symm_apply]
    rw [hsg, htm]
    split_ifs <;> push_cast <;> ring

private lemma Q5_one_eq (ν : Fin 2 → ℝ) : Q5 1 ν = (5 * ν 0 ^ 2 - 3 * ν 1 ^ 2) / 2 := by
  simp [Q5, quadForm, matOf, A2, dotProduct, mulVec, Fin.sum_univ_two]; ring

private lemma B5_one_eq (x y : Fin 2 → ℝ) : B5 1 x y = 5 * x 0 * y 0 - 3 * x 1 * y 1 := by
  simp [B5, bilinForm, matOf, A2, dotProduct, mulVec, Fin.sum_univ_two]; ring

private lemma cexp_eq_of_sub {X Y : ℂ} (N : ℤ) (h : X = Y + N * (2 * π * I)) :
    cexp X = cexp Y := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma neg_one_zpow_eq (k : ℤ) : (-1 : ℂ) ^ k = cexp (k * (π * I)) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma two_dvd_mul_lin (m a c : ℤ) (h : Even (a + c)) : 2 ∣ m * (a * m + c) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
  exact ⟨a * r + (v - a) * m, by linear_combination a * hr + m * hv⟩

private lemma nu_apply (a : Fin 2 → ℝ) (m k : ℤ) :
    (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) 0 = a 0 + m ∧
    (a + fun r ↦ ((![m, k] r : ℤ) : ℝ)) 1 = a 1 + k := by
  simp

private lemma neg_cexp_pi (τ : ℂ) : -cexp (π * I * τ) = cexp (π * I * τ + π * I) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma zeta_eq_cexp (n : ℕ) : zeta n = cexp (2 * π * I / n) := rfl

private lemma norm_pos_cexp (z : ℂ) : 0 < ‖cexp z‖ := by
  rw [Complex.norm_exp]; exact Real.exp_pos _

/-- `±c`-weighted split of a lattice sum over two disjoint cones. -/
private lemma tsum_cone_split_c (c : ℂ) (f T : ℤ × ℤ → ℂ) (P1 P2 : ℤ × ℤ → Prop)
    [DecidablePred P1] [DecidablePred P2] (hdisj : ∀ p, P1 p → ¬ P2 p)
    (hf : ∀ p, f p = (if P1 p then c else if P2 p then -c else 0) * T p)
    (hs : Summable f) :
    ∑' p, f p = c * ((∑' p : {p // P1 p}, T p) - ∑' p : {p // P2 p}, T p) := by
  rw [tsum_cone_split f (fun p ↦ c / 2 * T p) P1 P2 hdisj ?_ hs, tsum_mul_left, tsum_mul_left]
  · ring
  · intro p; rw [hf p]; split_ifs <;> ring

/-- Hickerson's sign-function form (`hecke_sg`) of a Hecke-type sum, rewritten in the cone
variables `(n, j) = ((r + s)/2, (r - s)/2)`. -/
private lemma sg_sum_cone (q : ℂ) (c d : ℤ) (hc : Odd c) (hd : d = 2 * c)
    (hS : Summable (fun p : ℤ × ℤ ↦
      ‖if MockTheta.MockThetaConjectures.Hickerson.sg p.1 = MockTheta.MockThetaConjectures.Hickerson.sg p.2 ∧ p.1 % 2 = p.2 % 2 then
          MockTheta.MockThetaConjectures.Hickerson.sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
            q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + d * (p.1 + p.2)) / 8) else 0‖)) :
    (∑' p : ℤ × ℤ,
      if MockTheta.MockThetaConjectures.Hickerson.sg p.1 = MockTheta.MockThetaConjectures.Hickerson.sg p.2 ∧ p.1 % 2 = p.2 % 2 then
        MockTheta.MockThetaConjectures.Hickerson.sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
          q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + d * (p.1 + p.2)) / 8) else 0) =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + c) / 2 - p.1.2 ^ 2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + c) / 2 - p.1.2 ^ 2)) := by
  set F : ℤ × ℤ → ℂ := fun p ↦
    if MockTheta.MockThetaConjectures.Hickerson.sg p.1 = MockTheta.MockThetaConjectures.Hickerson.sg p.2 ∧ p.1 % 2 = p.2 % 2 then
      MockTheta.MockThetaConjectures.Hickerson.sg p.1 * (-1 : ℂ) ^ ((p.1 - p.2) / 2) *
        q ^ (p.1 * p.2 + (3 * (p.1 + p.2) ^ 2 + d * (p.1 + p.2)) / 8) else 0 with hF
  let φ : ℤ × ℤ → ℤ × ℤ := fun x ↦ (x.1 + x.2, x.1 - x.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    ext <;> simp <;> omega
  have hsupp : Function.support F ⊆ Set.range φ := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases h : MockTheta.MockThetaConjectures.Hickerson.sg p.1 = MockTheta.MockThetaConjectures.Hickerson.sg p.2 ∧
        p.1 % 2 = p.2 % 2
    · refine ⟨((p.1 + p.2) / 2, (p.1 - p.2) / 2), ?_⟩
      have h2 := h.2
      ext <;> simp only [φ] <;> omega
    · exact absurd (if_neg h) hp
  rw [← hφ.tsum_eq hsupp]
  have hSF : Summable (fun x ↦ F (φ x)) := (show Summable F from hS.of_norm).comp_injective hφ
  rw [tsum_cone_split_c 1 (fun x ↦ F (φ x))
    (fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + c) / 2 - p.2 ^ 2))
    (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2) (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0)
    (by rintro ⟨n, j⟩ ⟨h1, _⟩ ⟨h2, _⟩; omega) ?_ hSF, one_mul]
  rintro ⟨n, j⟩
  obtain ⟨t, ht⟩ := two_dvd_mul_lin n 5 c (by
    obtain ⟨u, hu⟩ := hc; exact ⟨u + 3, by omega⟩)
  have h8 : 3 * (n + j + (n - j)) ^ 2 + d * (n + j + (n - j)) = 8 * (t - n ^ 2) := by
    rw [hd]; linear_combination 4 * ht
  have hj : (n + j - (n - j)) / 2 = j := by omega
  have hpar : (n + j) % 2 = (n - j) % 2 := by omega
  have hexp : (n + j) * (n - j) + (3 * (n + j + (n - j)) ^ 2 + d * (n + j + (n - j))) / 8 =
      n * (5 * n + c) / 2 - j ^ 2 := by
    rw [h8, Int.mul_ediv_cancel_left _ (by norm_num), ht, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  simp only [F, φ, hj, hpar, hexp, and_true]
  have sgp : ∀ x : ℤ, 0 ≤ x → MockTheta.MockThetaConjectures.Hickerson.sg x = 1 := fun x hx ↦ if_pos hx
  have sgn : ∀ x : ℤ, ¬ 0 ≤ x → MockTheta.MockThetaConjectures.Hickerson.sg x = -1 := fun x hx ↦ if_neg hx
  by_cases h1 : 0 ≤ n + j <;> by_cases h2 : 0 ≤ n - j
  · rw [sgp _ h1, sgp _ h2, if_pos rfl, if_pos ⟨h1, h2⟩]; ring
  · rw [sgp _ h1, sgn _ h2, if_neg (by norm_num), if_neg (by omega), if_neg (by omega)]; ring
  · rw [sgn _ h1, sgp _ h2, if_neg (by norm_num), if_neg (by omega), if_neg (by omega)]; ring
  · rw [sgn _ h1, sgn _ h2, if_pos rfl, if_neg (by omega), if_pos (by omega)]; ring

/-- Cone form of Andrews' Hecke-type identity for `f₀` (`p5:thm:hecke-f0`). -/
private lemma cone_f0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf q q * f0 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + 1) / 2 - p.1.2 ^ 2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + 1) / 2 - p.1.2 ^ 2)) := by
  obtain ⟨hs, he, -, -⟩ := MockTheta.MockThetaConjectures.Hickerson.hecke_sg hq0 hq1
  have hJ : MockTheta.MockThetaConjectures.Hickerson.Jprod 1 q = qPochhammerInf q q := by
    simp [MockTheta.MockThetaConjectures.Hickerson.Jprod]
  rw [← hJ, he, sg_sum_cone q 1 2 odd_one rfl hs]

/-- Cone form of Andrews' Hecke-type identity for `f₁` (`p5:thm:hecke-f1`). -/
private lemma cone_f1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf q q * f1 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + 3) / 2 - p.1.2 ^ 2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.2 * q ^ (p.1.1 * (5 * p.1.1 + 3) / 2 - p.1.2 ^ 2)) := by
  obtain ⟨-, -, hs, he⟩ := MockTheta.MockThetaConjectures.Hickerson.hecke_sg hq0 hq1
  have hJ : MockTheta.MockThetaConjectures.Hickerson.Jprod 1 q = qPochhammerInf q q := by
    simp [MockTheta.MockThetaConjectures.Hickerson.Jprod]
  rw [← hJ, he, sg_sum_cone q 3 6 (by decide) rfl hs]

private lemma cone_sub_summable {P : ℤ × ℤ → Prop} (hP : ∀ p : ℤ × ℤ, P p → |p.2| ≤ |p.1|)
    {g : ℤ × ℤ → ℂ} (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    Summable (fun p : {p : ℤ × ℤ // P p} ↦ g p.1) := by
  let incl : {p : ℤ × ℤ // P p} → {p : ℤ × ℤ // |p.2| ≤ |p.1|} := fun p ↦ ⟨p.1, hP p.1 p.2⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ x.1) h)
  exact hg.comp_injective hinj

private lemma icc_cone_data {g : ℤ × ℤ → ℂ}
    (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j)) ∧
    Summable (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j)) ∧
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
    cone_sub_summable (by
      rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *
      rw [abs_le, abs_of_nonneg (by omega)]; constructor <;> omega) hg
  have hsumM : Summable (fun p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0} ↦ g p.1) :=
    cone_sub_summable (by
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
  refine ⟨hsum1, hsum2, ?_⟩
  simp_rw [Finset.sum_sub_distrib]
  rw [hsum1.tsum_sub hsum2, hEq1, hEq2]



private lemma cone_zpow_summable {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {α β γ δ : ℝ} (hγ : 0 ≤ γ) (hαγ : 1 ≤ α - γ) (s E : ℤ × ℤ → ℤ)
    (hE : ∀ p : ℤ × ℤ,
      (E p : ℝ) = α * (p.1 : ℝ) ^ 2 + β * (p.1 : ℝ) - γ * (p.2 : ℝ) ^ 2 - δ * (p.2 : ℝ)) :
    Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ (-1 : ℂ) ^ s p.1 * q ^ E p.1) := by
  refine Summable.of_norm ?_
  refine (cone_summable (α := α) (β := β) (γ := γ) (δ := δ) hγ hαγ hq0 hq1).congr fun p ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, norm_zpow,
    ← Real.rpow_intCast ‖q‖ (E p.1), hE p.1]

private lemma tsum_subtype_ind (P : ℤ × ℤ → Prop) (g : ℤ × ℤ → ℂ) :
    ∑' p : {p // P p}, g p = ∑' p, {p | P p}.indicator g p :=
  tsum_subtype {p | P p} g

/-- Moving the diagonal `j = n` from the non-strict cone pair to the strict one. -/
private lemma cone_diag {g : ℤ × ℤ → ℂ}
    (hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1)) :
    (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2}, g p) -
        (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p) =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2}, g p) -
        (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0}, g p) +
      ∑' n : ℤ, g (n, n) := by
  have hsub : ∀ P : ℤ × ℤ → Prop, (∀ p, P p → |p.2| ≤ |p.1|) →
      Summable ({p | P p}.indicator g) := fun P hP ↦
    summable_subtype_iff_indicator.1 (cone_sub_summable hP hg)
  have s1 := hsub (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2) (by
    rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *; rw [abs_le, abs_of_nonneg (by omega)]
    constructor <;> omega)
  have s2 := hsub (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by
    rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *; rw [abs_le, abs_of_neg (by omega)]
    constructor <;> omega)
  have s3 := hsub (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2) (by
    rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *; rw [abs_le, abs_of_nonneg (by omega)]
    constructor <;> omega)
  have s4 := hsub (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0) (by
    rintro ⟨n, j⟩ ⟨h1, h2⟩; dsimp only at *; rw [abs_le, abs_of_neg (by omega)]
    constructor <;> omega)
  have s5 := hsub (fun p ↦ p.2 = p.1) (by rintro ⟨n, j⟩ h; dsimp only at *; rw [h])
  have hdiag : ∑' n : ℤ, g (n, n) = ∑' p, {p : ℤ × ℤ | p.2 = p.1}.indicator g p := by
    have hψ : Function.Injective (fun n : ℤ ↦ (n, n)) := fun a b h ↦ (Prod.mk.inj h).1
    have hsupp : Function.support ({p : ℤ × ℤ | p.2 = p.1}.indicator g) ⊆
        Set.range (fun n : ℤ ↦ (n, n)) := by
      rintro ⟨n, j⟩ hp
      by_cases h : j = n
      · exact ⟨n, by rw [h]⟩
      · exact absurd (Set.indicator_of_notMem (s := {p : ℤ × ℤ | p.2 = p.1}) h g) hp
    rw [← hψ.tsum_eq hsupp]
    exact tsum_congr fun n ↦ (Set.indicator_of_mem (s := {p : ℤ × ℤ | p.2 = p.1}) rfl g).symm
  rw [tsum_subtype_ind, tsum_subtype_ind, tsum_subtype_ind, tsum_subtype_ind, hdiag,
    ← s1.tsum_sub s2, ← s3.tsum_sub s4, ← (s3.sub s4).tsum_add s5]
  refine tsum_congr fun p ↦ ?_
  obtain ⟨n, j⟩ := p
  simp only [Set.indicator, Set.mem_setOf_eq]
  split_ifs <;> first | (exfalso; omega) | simp_all

private lemma neg_one_zpow_neg_sub (n : ℕ) : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -(-1 : ℂ) ^ n := by
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast,
    ← inv_pow, inv_neg_one, pow_succ]
  ring

/-- `q^c e_n(q) = ∑_{|j| ≤ n} q^{c + 2n² + n - 2j² - j}` (with `e_n` = `BaileyChain`'s `ePoly`). -/
private lemma ePoly_mul {q : ℂ} (hq : q ≠ 0) (n c : ℕ) :
    q ^ c * MockTheta.BaileyChain.Fifth.ePoly q n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), q ^ ((c : ℤ) + (2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j)) := by
  simp only [MockTheta.BaileyChain.Fifth.ePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have h0 : 0 ≤ 2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j := by nlinarith
  rw [← zpow_natCast q c, ← zpow_natCast q (Int.toNat _), Int.toNat_of_nonneg h0,
    ← zpow_add₀ hq]

/-- Cone form of Andrews' Hecke-type identity for `F₀` (`p5:thm:hecke-F0`), strict cone. -/
private lemma cone_F0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * (F0 q - 1) =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2},
        (-1 : ℂ) ^ p.1.1 * q ^ (5 * p.1.1 ^ 2 + 2 * p.1.1 - 2 * p.1.2 ^ 2 - p.1.2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0},
        (-1 : ℂ) ^ p.1.1 * q ^ (5 * p.1.1 ^ 2 + 2 * p.1.1 - 2 * p.1.2 ^ 2 - p.1.2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  let g : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * q ^ (5 * p.1 ^ 2 + 2 * p.1 - 2 * p.2 ^ 2 - p.2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) :=
    cone_zpow_summable hq0 hq1 (α := 5) (β := 2) (γ := 2) (δ := 1) (by norm_num) (by norm_num)
      (fun p ↦ p.1) (fun p ↦ 5 * p.1 ^ 2 + 2 * p.1 - 2 * p.2 ^ 2 - p.2)
      (fun p ↦ by push_cast; ring)
  obtain ⟨sA, sB, hcone⟩ := icc_cone_data hg
  set A : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (n, j) with hAdef
  set B : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (-(n : ℤ) - 1, j) with hBdef
  have hA : ∀ n : ℕ, (-1 : ℂ) ^ n * (q ^ (3 * n ^ 2 + n) * MockTheta.BaileyChain.Fifth.ePoly q n) = A n := by
    intro n
    rw [ePoly_mul hqne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g]
    rw [← zpow_natCast (-1 : ℂ) n]
    congr 2; push_cast; ring
  have hB : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (q ^ (3 * (n + 1) ^ 2 + n) * MockTheta.BaileyChain.Fifth.ePoly q n) = -B n := by
    intro n
    rw [ePoly_mul hqne, Finset.mul_sum, hBdef, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g]
    rw [neg_one_zpow_neg_sub]
    have : q ^ (((3 * (n + 1) ^ 2 + n : ℕ) : ℤ) + (2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j)) =
        q ^ (5 * (-(n : ℤ) - 1) ^ 2 + 2 * (-(n : ℤ) - 1) - 2 * j ^ 2 - j) := by
      congr 1; push_cast; ring
    rw [this]; ring
  let a : ℕ → ℂ := fun r ↦ q ^ (2 * r ^ 2) * MockTheta.BaileyChain.Fifth.alpha_F0 q r
  have ha0 : a 0 = A 0 := by
    rw [← hA 0]; simp [a, MockTheta.BaileyChain.Fifth.alpha_F0]
  have has : ∀ n : ℕ, a (n + 1) = A (n + 1) - B n := by
    intro n
    rw [← hA (n + 1), sub_eq_add_neg, ← hB n]
    simp only [a, MockTheta.BaileyChain.Fifth.alpha_F0]
    ring
  have sA1 : Summable (fun n : ℕ ↦ A (n + 1)) := (summable_nat_add_iff 1).2 sA
  have sa1 : Summable (fun n : ℕ ↦ a (n + 1)) := (sA1.sub sB).congr fun n ↦ (has n).symm
  have sa : Summable a := (summable_nat_add_iff 1).1 sa1
  have hsum : ∑' r : ℕ, a r = ∑' n : ℕ, (A n - B n) := by
    rw [sa.tsum_eq_zero_add, ha0, tsum_congr has, sA1.tsum_sub sB, sA.tsum_sub sB,
      sA.tsum_eq_zero_add]
    ring
  have hdiag : ∑' n : ℤ, g (n, n) = qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [← (MockTheta.ThirdOrder.pentagonal.1 (q ^ 2) hq2).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨t, ht⟩ := two_dvd_mul_lin n 3 1 ⟨2, by norm_num⟩
    simp only [g]
    rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero, ← zpow_natCast q 2, ← _root_.zpow_mul]
    congr 2; push_cast; linear_combination ht
  have hF := MockTheta.BaileyChain.Fifth.F0_hecke hq1
  have hc := cone_diag hg
  have hcone' : ∑' n : ℕ, (A n - B n) =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2}, g p) -
        (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0}, g p) := by
    rw [← hcone]; exact tsum_congr fun n ↦ (Finset.sum_sub_distrib _ _).symm
  rw [hdiag] at hc
  rw [mul_sub, mul_one, hF]
  change ∑' r : ℕ, a r - _ = _
  rw [hsum, hcone', hc]
  ring

/-- Cone form of Andrews' Hecke-type identity for `F₁` (`p5:thm:hecke-F1`). -/
private lemma cone_F1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * F1 q =
      (∑' p : {p : ℤ × ℤ // 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2},
        (-1 : ℂ) ^ p.1.1 * q ^ (5 * p.1.1 ^ 2 + 4 * p.1.1 - 2 * p.1.2 ^ 2 - p.1.2)) -
      (∑' p : {p : ℤ × ℤ // p.1 + p.2 < 0 ∧ p.1 - p.2 < 0},
        (-1 : ℂ) ^ p.1.1 * q ^ (5 * p.1.1 ^ 2 + 4 * p.1.1 - 2 * p.1.2 ^ 2 - p.1.2)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h; have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have h1q' : (1 : ℂ) + q ≠ 0 := by
    intro h; have : ‖q‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  let g : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * q ^ (5 * p.1 ^ 2 + 4 * p.1 - 2 * p.2 ^ 2 - p.2)
  have hg : Summable (fun p : {p : ℤ × ℤ // |p.2| ≤ |p.1|} ↦ g p.1) :=
    cone_zpow_summable hq0 hq1 (α := 5) (β := 4) (γ := 2) (δ := 1) (by norm_num) (by norm_num)
      (fun p ↦ p.1) (fun p ↦ 5 * p.1 ^ 2 + 4 * p.1 - 2 * p.2 ^ 2 - p.2)
      (fun p ↦ by push_cast; ring)
  obtain ⟨-, -, hcone⟩ := icc_cone_data hg
  have hF1 : F1 q = (1 - q)⁻¹ *
      ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / MockTheta.BaileyChain.qPochhammer (q ^ 3) (q ^ 2) n := by
    rw [F1, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [MockTheta.BaileyChain.qPochhammer_succ_left, show q * q ^ 2 = q ^ 3 by ring]
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul (_ / _)]
  have hPi : qPochhammerInf (q ^ 2) (q ^ 2) = (1 - q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2) := by
    rw [MockTheta.BaileyChain.qPochhammerInf_shift _ hq2, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
  have hH := MockTheta.BaileyChain.Fifth.F1_hecke hq1
  have hstep : qPochhammerInf (q ^ 2) (q ^ 2) * F1 q =
      (1 + q) * ∑' r : ℕ, q ^ (2 * r ^ 2 + 2 * r) * MockTheta.BaileyChain.Fifth.alpha_F1 q r := by
    rw [hPi, hF1, ← hH]
    have : (1 : ℂ) - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [this]; field_simp
  rw [hstep, ← tsum_mul_left, ← hcone]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_sub_distrib]
  simp only [MockTheta.BaileyChain.Fifth.alpha_F1, g]
  have e1 := ePoly_mul hqne n (3 * n ^ 2 + 3 * n)
  have e2 := ePoly_mul hqne n (3 * n ^ 2 + 5 * n + 1)
  have hsplit : (1 + q) * (q ^ (2 * n ^ 2 + 2 * n) *
      ((-1 : ℂ) ^ n * q ^ (n ^ 2 + n) * ((1 + q ^ (2 * n + 1)) / (1 + q)) *
        MockTheta.BaileyChain.Fifth.ePoly q n)) =
      (-1 : ℂ) ^ n * (q ^ (3 * n ^ 2 + 3 * n) * MockTheta.BaileyChain.Fifth.ePoly q n) +
        (-1 : ℂ) ^ n * (q ^ (3 * n ^ 2 + 5 * n + 1) * MockTheta.BaileyChain.Fifth.ePoly q n) := by
    rw [show 3 * n ^ 2 + 3 * n = (2 * n ^ 2 + 2 * n) + (n ^ 2 + n) by ring,
      show 3 * n ^ 2 + 5 * n + 1 = (2 * n ^ 2 + 2 * n) + (n ^ 2 + n) + (2 * n + 1) by ring,
      pow_add, pow_add, pow_add]
    field_simp
    ring
  rw [hsplit, e1, e2, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast (-1 : ℂ) n]
    congr 2; push_cast; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_zpow_neg_sub]
    have : q ^ (((3 * n ^ 2 + 5 * n + 1 : ℕ) : ℤ) + (2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j)) =
        q ^ (5 * (-(n : ℤ) - 1) ^ 2 + 4 * (-(n : ℤ) - 1) - 2 * j ^ 2 - j) := by
      congr 1; push_cast; ring
    rw [this]; ring

private lemma Q5_zero_eq (ν : Fin 2 → ℝ) : Q5 0 ν = (5 * ν 0 ^ 2 - 2 * ν 1 ^ 2) / 2 := by
  simp [Q5, quadForm, matOf, A1, dotProduct, mulVec, Fin.sum_univ_two]; ring

private lemma B5_zero_eq (x y : Fin 2 → ℝ) : B5 0 x y = 5 * x 0 * y 0 - 2 * x 1 * y 1 := by
  simp [B5, bilinForm, matOf, A1, dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- Term identity for Lemma 4.8 `(i)` (`f₀`). -/
private lemma term48_i (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![1 / 10, 0] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![1 / 10, 0] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 4] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (-1 / 60 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ) ^ (m * (5 * m + 1) / 2 - k ^ 2)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 1 ⟨3, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 1) = 2 * r := by exact_mod_cast hr
  rw [hr, Int.mul_ediv_cancel_left _ two_ne_zero, neg_one_zpow_eq, ← Complex.exp_int_mul,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (π * I * τ) * hrC

/-- Term identity for Lemma 4.8 `(ii)` (`f₁`). -/
private lemma term48_ii (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![3 / 10, 0] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![3 / 10, 0] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 4] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (11 / 60 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ) ^ (m * (5 * m + 3) / 2 - k ^ 2)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 3 ⟨4, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 3) = 2 * r := by exact_mod_cast hr
  rw [hr, Int.mul_ediv_cancel_left _ two_ne_zero, neg_one_zpow_eq, ← Complex.exp_int_mul,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (π * I * τ) * hrC

/-- Term identity for Lemma 4.8 `(iii)` (`F₀(q^{1/2})`). -/
private lemma term48_iii (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![1 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![1 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![1 / 2, 1] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ m * cexp (π * I * τ) ^ (5 * m ^ 2 + 2 * m - 2 * k ^ 2 - k)) := by
  rw [neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  apply cexp_eq_of_sub (2 * m - 2 * k)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Term identity for Lemma 4.8 `(iv)` (`F₁(q^{1/2})`). -/
private lemma term48_iv (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![2 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![2 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![1 / 2, 2] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (71 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ m * cexp (π * I * τ) ^ (5 * m ^ 2 + 4 * m - 2 * k ^ 2 - k)) := by
  rw [neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  apply cexp_eq_of_sub (2 * m - 4 * k)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Term identity for Lemma 4.8 `(v)` (`F₀(-q^{1/2})`). -/
private lemma term48_v (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![1 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![1 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 4] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * zeta 8 ^ (-1 : ℤ) * cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ m * (-cexp (π * I * τ)) ^ (5 * m ^ 2 + 2 * m - 2 * k ^ 2 - k)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 3 ⟨4, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 3) = 2 * r := by exact_mod_cast hr
  rw [zeta_zpow5, neg_cexp_pi, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (k ^ 2 - r)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-(π * I)) * hrC

/-- Term identity for Lemma 4.8 `(vi)` (`F₁(-q^{1/2})`). -/
private lemma term48_vi (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 0 (![2 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 0 (![2 / 5, 1 / 4] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 4] : ℂ)) =
      (cexp (2 * π * I * τ / 24) * zeta 8 ^ (-1 : ℤ) * cexp (2 * π * I * (71 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ m * (-cexp (π * I * τ)) ^ (5 * m ^ 2 + 4 * m - 2 * k ^ 2 - k)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 5 ⟨5, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 5) = 2 * r := by exact_mod_cast hr
  rw [zeta_zpow5, neg_cexp_pi, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (k ^ 2 - r)
  simp only [Q5_zero_eq, B5_zero_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-(π * I)) * hrC

/-! ### Row 6.4.8: Zwegers Lemma 4.8 (`p5:prop:lemma48`) -/

/-- **Proposition 6.4.8** (`p5:prop:lemma48`, Zwegers Lemma 4.8). For `τ ∈ ℍ`, `q = e^{2πiτ}`,
`q^{1/2} = e^{πiτ}`, the six fifth-order series `f₀(q), f₁(q), -1 + F₀(±q^{1/2}), F₁(±q^{1/2})`
expressed as `Θ^{(1)}_{a, b}(τ)` divided by `2 η(τ)` (with `ζ₈⁻¹` on the last two). -/
theorem lemma48 {τ : ℂ} (hτ : 0 < τ.im) :
    let q : ℂ := cexp (2 * π * I * τ)
    let p : ℂ := cexp (π * I * τ)
    2 * LerchSums.eta τ * cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * f0 q =
      ThetaSgn 0 ![1 / 10, 0] ![0, 1 / 4] τ ∧
    2 * LerchSums.eta τ * cexp (2 * π * I * (11 / 60 : ℂ) * τ) * f1 q =
      ThetaSgn 0 ![3 / 10, 0] ![0, 1 / 4] τ ∧
    2 * LerchSums.eta τ * cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 p) =
      ThetaSgn 0 ![1 / 5, 1 / 4] ![1 / 2, 1] τ ∧
    2 * LerchSums.eta τ * cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 p =
      ThetaSgn 0 ![2 / 5, 1 / 4] ![1 / 2, 2] τ ∧
    2 * LerchSums.eta τ * zeta 8 ^ (-1 : ℤ) * cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 (-p)) =
      ThetaSgn 0 ![1 / 5, 1 / 4] ![0, 1 / 4] τ ∧
    2 * LerchSums.eta τ * zeta 8 ^ (-1 : ℤ) * cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 (-p) =
      ThetaSgn 0 ![2 / 5, 1 / 4] ![0, 1 / 4] τ := by
  dsimp only
  have hη : LerchSums.eta τ = cexp (2 * π * I * τ / 24) * qPochhammerInf (cexp (2 * π * I * τ))
      (cexp (2 * π * I * τ)) := eta_poch τ
  have hη' : LerchSums.eta τ = cexp (2 * π * I * τ / 24) *
      qPochhammerInf (cexp (π * I * τ) ^ 2) (cexp (π * I * τ) ^ 2) := by rw [p_sq]; exact hη
  set q := cexp (2 * π * I * τ) with hqdef
  set p := cexp (π * I * τ) with hpdef
  have hq0 : 0 < ‖q‖ := norm_pos_cexp _
  have hq1 : ‖q‖ < 1 := norm_q_lt hτ
  have hp0 : 0 < ‖p‖ := norm_pos_cexp _
  have hp1 : ‖p‖ < 1 := norm_p_lt hτ
  have hnp0 : 0 < ‖-p‖ := by rwa [norm_neg]
  have hnp1 : ‖-p‖ < 1 := by rwa [norm_neg]
  have hS := (cone_indicator).2.2 0
  have hN := (cone_indicator).2.1 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 1) / 2 - p.2 ^ 2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term48_i τ m k), hη]
    linear_combination (2 * cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (-1 / 60 : ℂ) * τ)) *
      cone_f0 hq0 hq1
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 3) / 2 - p.2 ^ 2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term48_ii τ m k), hη]
    linear_combination (2 * cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (11 / 60 : ℂ) * τ)) *
      cone_f1 hq0 hq1
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.1 * cexp (π * I * τ) ^ (5 * p.1 ^ 2 + 2 * p.1 - 2 * p.2 ^ 2 - p.2))
      (fun m k ↦ hS _ (by simp) m k) (fun m k ↦ term48_iii τ m k), hη']
    linear_combination (2 * cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) *
      cone_F0 hp0 hp1
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.1 * cexp (π * I * τ) ^ (5 * p.1 ^ 2 + 4 * p.1 - 2 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term48_iv τ m k), hη']
    linear_combination (2 * cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (71 / 240 : ℂ) * τ)) *
      cone_F1 hp0 hp1
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.1 * (-cexp (π * I * τ)) ^ (5 * p.1 ^ 2 + 2 * p.1 - 2 * p.2 ^ 2 - p.2))
      (fun m k ↦ hS _ (by simp) m k) (fun m k ↦ term48_v τ m k), hη']
    have h := cone_F0 hnp0 hnp1
    rw [neg_sq] at h
    linear_combination (2 * cexp (2 * π * I * τ / 24) * zeta 8 ^ (-1 : ℤ) *
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) * h
  · rw [ThetaSgn_eq_cone 0 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.1 * (-cexp (π * I * τ)) ^ (5 * p.1 ^ 2 + 4 * p.1 - 2 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term48_vi τ m k), hη']
    have h := cone_F1 hnp0 hnp1
    rw [neg_sq] at h
    linear_combination (2 * cexp (2 * π * I * τ / 24) * zeta 8 ^ (-1 : ℤ) *
      cexp (2 * π * I * (71 / 240 : ℂ) * τ)) * h

/-! ### Row 6.4.9: Eta quotients (`p5:lem:eta-quotients`) -/

private lemma poch_even_odd {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p = qPochhammerInf a (p ^ 2) * qPochhammerInf (p * a) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ,
      MockTheta.BaileyChain.qPochhammer a p (2 * N) = MockTheta.BaileyChain.qPochhammer a (p ^ 2) N * MockTheta.BaileyChain.qPochhammer (p * a) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp [MockTheta.BaileyChain.qPochhammer]
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right, ih,
        MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right]
      have h1 : a * (p ^ 2) ^ N = a * p ^ (2 * N) := by rw [← pow_mul]
      have h2 : p * a * (p ^ 2) ^ N = a * p ^ (2 * N + 1) := by
        rw [← pow_mul, pow_succ']; ring
      rw [h1, h2]; ring
  have hL : Filter.Tendsto (fun N : ℕ ↦ MockTheta.BaileyChain.qPochhammer a p (2 * N))
      Filter.atTop (nhds (qPochhammerInf a p)) :=
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hR := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp2).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (p * a) hp2)
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private lemma poch_mul_neg {a p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf a p * qPochhammerInf (-a) p = qPochhammerInf (a ^ 2) (p ^ 2) := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hfin : ∀ N : ℕ,
      MockTheta.BaileyChain.qPochhammer a p N * MockTheta.BaileyChain.qPochhammer (-a) p N = MockTheta.BaileyChain.qPochhammer (a ^ 2) (p ^ 2) N := by
    intro N
    induction N with
    | zero => simp [MockTheta.BaileyChain.qPochhammer]
    | succ N ih =>
      rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
        MockTheta.BaileyChain.qPochhammer_succ_right, ← ih, ← pow_mul, mul_comm 2 N, pow_mul]; ring
  have hL := (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf a hp).mul
    (MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (-a) hp)
  have hR := MockTheta.BaileyChain.tendsto_qPochhammer_qPochhammerInf (a ^ 2) hp2
  simp_rw [hfin] at hL
  exact tendsto_nhds_unique hL hR

private lemma poch_ne_zero_of_norm {x q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    qPochhammerInf x q ≠ 0 :=
  MockTheta.BaileyChain.qPochhammerInf_ne_zero hq fun k h ↦ by
    have : ‖x * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖x‖ * ‖q‖ ^ k ≤ ‖x‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ < 1 := by rw [mul_one]; exact hx
    rw [h, norm_one] at this; exact lt_irrefl _ this

private lemma eta_quot_one {τ : ℂ} (hτ : 0 < τ.im) :
    LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ) =
      qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) /
        qPochhammerInf (-cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) := by
  have hq := norm_q_lt hτ
  set q := cexp (2 * π * I * τ) with hqdef
  have hqq : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq
  have hmq : qPochhammerInf (-q) q ≠ 0 := poch_ne_zero_of_norm hq (by rw [norm_neg]; exact hq)
  have e2 : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    rw [hqdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I * (2 * τ) / 24) = cexp (2 * π * I * τ / 24) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [eta_poch, eta_poch (2 * τ), e2, e3, ← poch_mul_neg hq, ← hqdef]
  have hE : cexp (2 * π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  field_simp

private lemma eta_quot_two {τ : ℂ} (hτ : 0 < τ.im) :
    LerchSums.eta τ ^ 2 / LerchSums.eta (τ / 2) =
      cexp (π * I * τ / 8) * (qPochhammerInf (cexp (π * I * τ) ^ 2) (cexp (π * I * τ) ^ 2) ^ 2 /
        qPochhammerInf (cexp (π * I * τ)) (cexp (π * I * τ))) := by
  have hp := norm_p_lt hτ
  have e1 : cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := (p_sq τ).symm
  have e2 : cexp (2 * π * I * (τ / 2)) = cexp (π * I * τ) := by congr 1; ring
  rw [eta_poch, eta_poch (τ / 2), e1, e2]
  set p := cexp (π * I * τ)
  have hpp : qPochhammerInf p p ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp
  have hE : cexp (2 * π * I * (τ / 2) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hX : (cexp (2 * π * I * τ / 24)) ^ 2 =
      cexp (π * I * τ / 8) * cexp (2 * π * I * (τ / 2) / 24) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, hX]
  field_simp

private lemma eta_quot_three {τ : ℂ} (hτ : 0 < τ.im) :
    LerchSums.eta τ ^ 2 / LerchSums.eta ((τ + 1) / 2) =
      zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
        (qPochhammerInf (cexp (π * I * τ) ^ 2) (cexp (π * I * τ) ^ 2) /
          qPochhammerInf (-cexp (π * I * τ)) (cexp (π * I * τ) ^ 2)) := by
  have hp := norm_p_lt hτ
  have e1 : cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 := (p_sq τ).symm
  have e2 : cexp (2 * π * I * ((τ + 1) / 2)) = -cexp (π * I * τ) := by
    rw [show 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have hX : (cexp (2 * π * I * τ / 24)) ^ 2 =
      zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) * cexp (2 * π * I * ((τ + 1) / 2) / 24) := by
    rw [zeta_zpow5, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hE : cexp (2 * π * I * ((τ + 1) / 2) / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [eta_poch, eta_poch ((τ + 1) / 2), e1, e2, mul_pow, hX]
  set p := cexp (π * I * τ)
  have hnp : ‖-p‖ < 1 := by rw [norm_neg]; exact hp
  have hp2 : ‖p ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  rw [poch_even_odd hnp, neg_sq, show -p * -p = p ^ 2 by ring]
  have hmp2 : qPochhammerInf (-p) (p ^ 2) ≠ 0 := poch_ne_zero_of_norm hp2 hnp
  have hP2 : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp2
  have hz : zeta 48 ^ (-1 : ℤ) ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)
  field_simp

/-- **Lemma 6.4.9** (`p5:lem:eta-quotients`). For `τ ∈ ℍ`, `q = e^{2πiτ}`, `p = e^{πiτ}`,
the three eta-quotient product identities and `ζ₁₆⁻¹ ζ₄₈⁻¹ = ζ₁₂⁻¹`. -/
theorem eta_quotients {τ : ℂ} (hτ : 0 < τ.im) :
    let q : ℂ := cexp (2 * π * I * τ)
    let p : ℂ := cexp (π * I * τ)
    LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ) = qPochhammerInf q q / qPochhammerInf (-q) q ∧
    LerchSums.eta τ ^ 2 / LerchSums.eta (τ / 2) =
      cexp (π * I * τ / 8) * (qPochhammerInf (p ^ 2) (p ^ 2) ^ 2 / qPochhammerInf p p) ∧
    LerchSums.eta τ ^ 2 / LerchSums.eta ((τ + 1) / 2) =
      zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
        (qPochhammerInf (p ^ 2) (p ^ 2) / qPochhammerInf (-p) (p ^ 2)) ∧
    zeta 16 ^ (-1 : ℤ) * zeta 48 ^ (-1 : ℤ) = zeta 12 ^ (-1 : ℤ) := by
  refine ⟨eta_quot_one hτ, eta_quot_two hτ, eta_quot_three hτ, ?_⟩
  rw [zeta_zpow5, zeta_zpow5, zeta_zpow5, ← Complex.exp_add]; congr 1; push_cast; ring

/-! ### Proof of row 6.4.10 (`p5:prop:lemma411`) -/

/-- Term identity for `(i)` (`ψ₀`). -/
private lemma term411_i (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![1 / 10, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![1 / 10, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 6] : ℂ)) =
      (zeta 12 ^ (-1 : ℤ) * cexp (2 * π * I * (-1 / 60 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ) ^ (m * (5 * m + 1) / 2 - k * (3 * k + 1) / 2)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 1 ⟨3, by norm_num⟩
  obtain ⟨s, hs⟩ := two_dvd_mul_lin k 3 1 ⟨2, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 1) = 2 * r := by exact_mod_cast hr
  have hsC : (k : ℂ) * (3 * k + 1) = 2 * s := by exact_mod_cast hs
  rw [hr, hs, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    zeta_zpow5, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  linear_combination (π * I * τ) * hrC - (π * I * τ) * hsC

/-- Term identity for `(ii)` (`ψ₁`). -/
private lemma term411_ii (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![3 / 10, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![3 / 10, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 6] : ℂ)) =
      (zeta 12 ^ (-1 : ℤ) * cexp (2 * π * I * (11 / 60 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ) ^ (m * (5 * m + 3) / 2 - k * (3 * k + 1) / 2)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 3 ⟨4, by norm_num⟩
  obtain ⟨s, hs⟩ := two_dvd_mul_lin k 3 1 ⟨2, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 3) = 2 * r := by exact_mod_cast hr
  have hsC : (k : ℂ) * (3 * k + 1) = 2 * s := by exact_mod_cast hs
  rw [hr, hs, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    zeta_zpow5, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  linear_combination (π * I * τ) * hrC - (π * I * τ) * hsC

/-- Term identity for `(iii)` (`φ₀(-q^{1/2})`). -/
private lemma term411_iii (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![1 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![1 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![1 / 10, 1 / 6] : ℂ)) =
      (zeta 60 * cexp (π * I * τ / 8) * cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * (-cexp (π * I * τ)) ^ (5 * m ^ 2 + 2 * m - 3 * k ^ 2 - k)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 1 ⟨3, by norm_num⟩
  obtain ⟨s, hs⟩ := two_dvd_mul_lin k 3 (-1) ⟨1, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 1) = 2 * r := by exact_mod_cast hr
  have hsC : (k : ℂ) * (3 * k + -1) = 2 * s := by exact_mod_cast hs
  rw [zeta_eq_cexp, neg_cexp_pi, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (s - r)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  linear_combination (-(π * I)) * hrC + (π * I) * hsC

/-- Term identity for `(iv)` (`φ₁(-q^{1/2})`). -/
private lemma term411_iv (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![2 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![2 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![1 / 10, 1 / 6] : ℂ)) =
      (zeta 60 ^ (7 : ℤ) * cexp (π * I * τ / 8) * cexp (2 * π * I * (-49 / 240 : ℂ) * τ) *
          cexp (π * I * τ)) *
        ((-1 : ℂ) ^ k * (-cexp (π * I * τ)) ^ (5 * m ^ 2 + 4 * m - 3 * k ^ 2 - k)) := by
  obtain ⟨r, hr⟩ := two_dvd_mul_lin m 5 3 ⟨4, by norm_num⟩
  obtain ⟨s, hs⟩ := two_dvd_mul_lin k 3 (-1) ⟨1, by norm_num⟩
  have hrC : (m : ℂ) * (5 * m + 3) = 2 * r := by exact_mod_cast hr
  have hsC : (k : ℂ) * (3 * k + -1) = 2 * s := by exact_mod_cast hs
  rw [zeta_zpow5, neg_cexp_pi, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (s - r)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  linear_combination (-(π * I)) * hrC + (π * I) * hsC

/-- Term identity for `(v)` (`φ₀(q^{1/2})`). -/
private lemma term411_v (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![1 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![1 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 6] : ℂ)) =
      (zeta 16 ^ (-1 : ℤ) * zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
          cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) *
        ((-1 : ℂ) ^ k * cexp (π * I * τ) ^ (5 * m ^ 2 + 2 * m - 3 * k ^ 2 - k)) := by
  rw [zeta_zpow5, zeta_zpow5, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  ring

/-- Term identity for `(vi)` (`φ₁(q^{1/2})`). -/
private lemma term411_vi (τ : ℂ) (m k : ℤ) :
    cexp (2 * π * I * (Q5 1 (![2 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) : ℂ) * τ +
        2 * π * I * (B5 1 (![2 / 5, 1 / 6] + fun r ↦ ((![m, k] r : ℤ) : ℝ)) ![0, 1 / 6] : ℂ)) =
      (zeta 16 ^ (-1 : ℤ) * zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
          cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * cexp (π * I * τ)) *
        ((-1 : ℂ) ^ k * cexp (π * I * τ) ^ (5 * m ^ 2 + 4 * m - 3 * k ^ 2 - k)) := by
  rw [zeta_zpow5, zeta_zpow5, neg_one_zpow_eq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  apply cexp_eq_of_sub (-k)
  simp only [Q5_one_eq, B5_one_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
]
  push_cast
  ring

/-- `Π(-p) = (p²; p²)²_∞ / (p; p)_∞`. -/
private lemma Pi_neg_eq {p : ℂ} (hp : ‖p‖ < 1) :
    qPochhammerInf ((-p) ^ 2) ((-p) ^ 2) / qPochhammerInf (-(-p)) ((-p) ^ 2) =
      qPochhammerInf (p ^ 2) (p ^ 2) ^ 2 / qPochhammerInf p p := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  have h1 : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hp2
  have h2 : qPochhammerInf p (p ^ 2) ≠ 0 := poch_ne_zero_of_norm hp2 hp
  rw [neg_sq, neg_neg, poch_even_odd hp, show p * p = p ^ 2 by ring]
  field_simp

/-! ### Row 6.4.10: Zwegers Lemma 4.11 (`p5:prop:lemma411`) -/

/-- **Proposition 6.4.10** (`p5:prop:lemma411`, Zwegers Lemma 4.11). For `τ ∈ ℍ`, `q = e^{2πiτ}`,
`p = e^{πiτ}`, the six fifth-order series `ψ₀(q), ψ₁(q), φ₀(±q^{1/2}), φ₁(±q^{1/2})` expressed
via `Θ^{(2)}_{a, b}(τ)` and eta quotients. -/
theorem lemma411 {τ : ℂ} (hτ : 0 < τ.im) :
    let q : ℂ := cexp (2 * π * I * τ)
    let p : ℂ := cexp (π * I * τ)
    2 * zeta 12 ^ (-1 : ℤ) * (LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ)) *
        cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * psi0 q =
      ThetaSgn 1 ![1 / 10, 1 / 6] ![0, 1 / 6] τ ∧
    2 * zeta 12 ^ (-1 : ℤ) * (LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ)) *
        cexp (2 * π * I * (11 / 60 : ℂ) * τ) * psi1 q =
      ThetaSgn 1 ![3 / 10, 1 / 6] ![0, 1 / 6] τ ∧
    2 * zeta 60 * (LerchSums.eta τ ^ 2 / LerchSums.eta (τ / 2)) *
        cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 (-p) =
      ThetaSgn 1 ![1 / 5, 1 / 6] ![1 / 10, 1 / 6] τ ∧
    -2 * zeta 60 ^ (7 : ℤ) * (LerchSums.eta τ ^ 2 / LerchSums.eta (τ / 2)) *
        cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 (-p) =
      ThetaSgn 1 ![2 / 5, 1 / 6] ![1 / 10, 1 / 6] τ ∧
    2 * zeta 16 ^ (-1 : ℤ) * (LerchSums.eta τ ^ 2 / LerchSums.eta ((τ + 1) / 2)) *
        cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 p =
      ThetaSgn 1 ![1 / 5, 1 / 6] ![0, 1 / 6] τ ∧
    2 * zeta 16 ^ (-1 : ℤ) * (LerchSums.eta τ ^ 2 / LerchSums.eta ((τ + 1) / 2)) *
        cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 p =
      ThetaSgn 1 ![2 / 5, 1 / 6] ![0, 1 / 6] τ := by
  have hE := eta_quotients hτ
  dsimp only at hE ⊢
  set q := cexp (2 * π * I * τ) with hqdef
  set p := cexp (π * I * τ) with hpdef
  have hq0 : 0 < ‖q‖ := norm_pos_cexp _
  have hq1 : ‖q‖ < 1 := norm_q_lt hτ
  have hp0 : 0 < ‖p‖ := norm_pos_cexp _
  have hp1 : ‖p‖ < 1 := norm_p_lt hτ
  have hnp0 : 0 < ‖-p‖ := by rwa [norm_neg]
  have hnp1 : ‖-p‖ < 1 := by rwa [norm_neg]
  have hpne : p ≠ 0 := Complex.exp_ne_zero _
  have hS := (cone_indicator).2.2 1
  have hN := (cone_indicator).2.1 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 < p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 ≤ 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 1) / 2 - p.2 * (3 * p.2 + 1) / 2))
      (fun m k ↦ hS _ (by simp) m k) (fun m k ↦ term411_i τ m k)]
    rw [hE.1]
    linear_combination (2 * zeta 12 ^ (-1 : ℤ) * cexp (2 * π * I * (-1 / 60 : ℂ) * τ)) *
      cone_psi0 hq0 hq1
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (5 * p.1 + 3) / 2 - p.2 * (3 * p.2 + 1) / 2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term411_ii τ m k)]
    rw [hE.1]
    linear_combination (2 * zeta 12 ^ (-1 : ℤ) * cexp (2 * π * I * (11 / 60 : ℂ) * τ)) *
      cone_psi1 hq0 hq1
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * (-cexp (π * I * τ)) ^ (5 * p.1 ^ 2 + 2 * p.1 - 3 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term411_iii τ m k)]
    rw [hE.2.1, ← Pi_neg_eq hp1]
    linear_combination (2 * zeta 60 * cexp (π * I * τ / 8) *
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) * cone_phi0 hnp0 hnp1
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * (-cexp (π * I * τ)) ^ (5 * p.1 ^ 2 + 4 * p.1 - 3 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term411_iv τ m k)]
    rw [hE.2.1, ← Pi_neg_eq hp1]
    have h := cone_phi1 hnp0 hnp1
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.2 hpne)] at h
    linear_combination (-2 * zeta 60 ^ (7 : ℤ) * cexp (π * I * τ / 8) *
      cexp (2 * π * I * (-49 / 240 : ℂ) * τ)) * h
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * cexp (π * I * τ) ^ (5 * p.1 ^ 2 + 2 * p.1 - 3 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term411_v τ m k)]
    rw [hE.2.2.1]
    linear_combination (2 * zeta 16 ^ (-1 : ℤ) * zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
      cexp (2 * π * I * (-1 / 240 : ℂ) * τ)) * cone_phi0 hp0 hp1
  · rw [ThetaSgn_eq_cone 1 _ _ hτ (fun p ↦ 0 ≤ p.1 + p.2 ∧ 0 ≤ p.1 - p.2)
      (fun p ↦ p.1 + p.2 < 0 ∧ p.1 - p.2 < 0) (by rintro ⟨m, k⟩ ⟨_, h1⟩ ⟨_, h2⟩; omega) _
      (fun p ↦ (-1 : ℂ) ^ p.2 * cexp (π * I * τ) ^ (5 * p.1 ^ 2 + 4 * p.1 - 3 * p.2 ^ 2 - p.2))
      (fun m k ↦ hN _ (by simp) m k) (fun m k ↦ term411_vi τ m k)]
    rw [hE.2.2.1]
    have h := cone_phi1 hp0 hp1
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ hpne] at h
    linear_combination (2 * zeta 16 ^ (-1 : ℤ) * zeta 48 ^ (-1 : ℤ) * cexp (π * I * τ / 8) *
      cexp (2 * π * I * (-49 / 240 : ℂ) * τ)) * h

end MockTheta.FifthOrder.Fifth
