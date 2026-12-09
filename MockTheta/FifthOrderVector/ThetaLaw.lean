import Mathlib
import MockTheta.FifthOrderVector.Theta

/-!
# The classical theta law on `Γ₀(4)`

Chapter 11 of the TeX: The Fifth Order Vector Is Congruence-Modular.
TeX sections: §11.6 The classical `θ` law on `Γ₀(4)`, proved.

Proves the facts on Jacobi symbols and their supplements, quadratic Gauss sums and their sign,
quadratic reciprocity, defines the extended symbol and the theta multiplier `ν_θ`, and proves the
transformation law of `θ(τ) = Θ_{0,0}(2τ)` on `Γ₀(4)` (`p13:thm:thetalaw`).

## Main declarations
* `MockTheta.FifthOrderVector.Theta.jacobi_basic` — Jacobi symbols and supplements (`p13:lem:jacobi`).
* `MockTheta.FifthOrderVector.Theta.gauss_sum`, `gauss_sum_sign` — Gauss sums and their sign.
* `MockTheta.FifthOrderVector.Theta.jacobi_reciprocity` — quadratic reciprocity.
* `MockTheta.FifthOrderVector.Theta.extJacobiSym`, `nuTheta` — the extended symbol and `ν_θ`.
* `MockTheta.FifthOrderVector.Theta.theta_gamma0_four` — the theta law on `Γ₀(4)`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `11.6.1`, `11.6.2`,
`11.6.3`, `11.6.4`, `11.6.5`, `11.6.6`, `11.6.7`, `11.6.8`, `11.6.9`, `11.6.10`.
-/

namespace MockTheta.FifthOrderVector.Theta

open Complex Real Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch)

/-! ### Private helpers for Section 11.6 -/

private lemma ee_mul_int_sq (n : ℤ) : ee ((n : ℂ) ^ 2) = 1 := by
  have h : (n : ℂ) ^ 2 = ((n ^ 2 : ℤ) : ℂ) := by push_cast; rfl
  rw [h]; simp only [ee]; rw [mul_comm (2 * π * I)]
  exact Complex.exp_int_mul_two_pi_mul_I (n ^ 2)

private lemma thetaZero_add_one_aux (τ : ℂ) :
    thetaChar 0 0 (2 * (τ + 1)) = thetaChar 0 0 (2 * τ) := by
  unfold thetaChar
  refine tsum_congr fun n ↦ ?_
  have h1 : (((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * (τ + 1)) / 2 + (((n : ℝ) + 0 : ℝ) : ℂ) * 0 =
      ((n : ℂ) ^ 2) + (((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * τ) / 2 := by
    push_cast; ring
  have h2 : (((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * τ) / 2 + (((n : ℝ) + 0 : ℝ) : ℂ) * 0 =
      (((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * τ) / 2 := by ring
  rw [h1, h2]
  simp only [ee, mul_add, Complex.exp_add]
  have hsq : cexp (2 * π * I * (n : ℂ) ^ 2) = 1 := by simpa [ee] using ee_mul_int_sq n
  rw [hsq, one_mul]

private lemma thetaZero_W_aux (z : ℍ) :
    thetaChar 0 0 (2 * (-1 / (4 * (z : ℂ)))) =
      sqrtBranch (-2 * I * (z : ℂ)) * thetaChar 0 0 (2 * (z : ℂ)) := by
  let σ : ℍ := ⟨2 * (z : ℂ), by
    have : (2 * (z : ℂ)).im = 2 * z.im := by simp
    rw [this]; linarith [z.im_pos]⟩
  have hS := Slaw 0 0 σ
  have harg : 2 * (-1 / (4 * (z : ℂ))) = -1 / (σ : ℂ) := by
    change 2 * (-1 / (4 * (z : ℂ))) = -1 / (2 * (z : ℂ))
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hz]; ring
  rw [harg]
  have he0 : ee ((0 * 0 : ℝ) : ℂ) = 1 := by simp [ee]
  have hneg : (-I * (σ : ℂ)) = -2 * I * (z : ℂ) := by
    change -I * (2 * (z : ℂ)) = -2 * I * (z : ℂ); ring
  simpa [he0, hneg, σ, show ee 0 = 1 by simp [ee]] using hS

private lemma sqrtBranch_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (sqrtBranch w).re ∧ |(sqrtBranch w).im| < (sqrtBranch w).re := by
  have hne : w ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have harg_gt : -(π / 2) < w.arg := by
    have h := Complex.arg_mem_Ioc w
    by_contra hle
    push Not at hle
    have hcos : Real.cos w.arg ≤ 0 := by
      have : w.arg ∈ Set.Icc (-π) (-(π / 2)) := ⟨h.1.le, hle⟩
      have hneg : -w.arg ∈ Set.Icc (π / 2) π := ⟨by linarith [this.2], by linarith [this.1]⟩
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hneg.1 (by linarith [hneg.2, Real.pi_pos])
    have hre : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
    have : w.re ≤ 0 := by
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg w) hcos
    linarith
  have harg_lt : w.arg < π / 2 := by
    have h := Complex.arg_mem_Ioc w
    by_contra hle
    push Not at hle
    have hcos : Real.cos w.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [h.2, Real.pi_pos])
    have hre : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
    have : w.re ≤ 0 := by
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg w) hcos
    linarith
  have hre_pos : 0 < (sqrtBranch w).re := by
    rw [MockTheta.LerchSums.sqrtBranch_eq_exp hne, Complex.exp_re]
    have h1 : (Complex.log w / 2).im = w.arg / 2 := by simp [Complex.log_im]
    rw [h1]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨hre_pos, ?_⟩
  have hsq : sqrtBranch w * sqrtBranch w = w := by rw [← sq]; exact MockTheta.LerchSums.sqrtBranch_sq w
  have hre_sq : (sqrtBranch w).re ^ 2 - (sqrtBranch w).im ^ 2 = w.re := by
    have := congrArg Complex.re hsq
    simp only [Complex.mul_re] at this
    linarith [sq (sqrtBranch w).re, sq (sqrtBranch w).im]
  have hlt : (sqrtBranch w).im ^ 2 < (sqrtBranch w).re ^ 2 := by linarith
  have habs := sq_lt_sq.mp hlt
  rwa [abs_of_pos hre_pos] at habs

private lemma sqrtBranch_mul_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) :
    sqrtBranch w₁ * sqrtBranch w₂ = sqrtBranch (w₁ * w₂) := by
  have ⟨hr₁, ha₁⟩ := sqrtBranch_re_pos_of_re_pos h₁
  have ⟨hr₂, ha₂⟩ := sqrtBranch_re_pos_of_re_pos h₂
  symm
  apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
  · rw [Complex.mul_re]
    have hle : (sqrtBranch w₁).im * (sqrtBranch w₂).im ≤
        |(sqrtBranch w₁).im| * |(sqrtBranch w₂).im| := by
      rw [← abs_mul]; exact le_abs_self _
    have hlt : |(sqrtBranch w₁).im| * |(sqrtBranch w₂).im| <
        (sqrtBranch w₁).re * (sqrtBranch w₂).re :=
      mul_lt_mul'' ha₁ ha₂ (abs_nonneg _) (abs_nonneg _)
    linarith
  · calc
      (sqrtBranch w₁ * sqrtBranch w₂) ^ 2
          = sqrtBranch w₁ ^ 2 * sqrtBranch w₂ ^ 2 := by ring
      _ = w₁ * w₂ := by rw [MockTheta.LerchSums.sqrtBranch_sq, MockTheta.LerchSums.sqrtBranch_sq]

private lemma thetaZero_V_pow_aux (m : ℤ) (τ : ℍ) :
    thetaChar 0 0 (2 * ((τ : ℂ) / (4 * (m : ℂ) * (τ : ℂ) + 1))) =
      sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1) * thetaChar 0 0 (2 * (τ : ℂ)) := by
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hu_im : 0 < (-1 / (4 * (τ : ℂ)) - (m : ℂ)).im := by
    have hdiv : (-1 / (4 * (τ : ℂ))).im = τ.im / (4 * Complex.normSq (τ : ℂ)) := by
      rw [div_eq_mul_inv, show (-1 : ℂ) * (4 * (τ : ℂ))⁻¹ = -(1 / 4 : ℂ) * (τ : ℂ)⁻¹ by ring]
      simp [Complex.inv_im]
      ring
    have hns : 0 < Complex.normSq (τ : ℂ) := Complex.normSq_pos.mpr hτ0
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, hdiv]
    positivity
  let u : ℍ := ⟨-1 / (4 * (τ : ℂ)) - (m : ℂ), hu_im⟩
  have h4mt : 4 * (m : ℂ) * (τ : ℂ) + 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_im,
      Complex.intCast_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_im, zero_mul, mul_zero, sub_zero, add_zero] at him
    have hm0 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.mp him with h1 | h2
      · linarith
      · exact absurd h2 τ.im_pos.ne'
    have hmZ : m = 0 := by exact_mod_cast hm0
    rw [hmZ] at h0; norm_num at h0
  have harg : (τ : ℂ) / (4 * (m : ℂ) * (τ : ℂ) + 1) = -1 / (4 * (u : ℂ)) := by
    change (τ : ℂ) / (4 * (m : ℂ) * (τ : ℂ) + 1) = -1 / (4 * (-1 / (4 * (τ : ℂ)) - (m : ℂ)))
    have hu0 : (u : ℂ) ≠ 0 := u.ne_zero
    change -1 / (4 * (τ : ℂ)) - (m : ℂ) ≠ 0 at hu0
    have h4u : 4 * (-1 / (4 * (τ : ℂ)) - (m : ℂ)) = -(4 * (m : ℂ) * (τ : ℂ) + 1) / (τ : ℂ) := by
      field_simp [hτ0]; ring
    rw [h4u]; field_simp [hτ0, h4mt]
  rw [harg, thetaZero_W_aux u]
  have hshift : ∀ k : ℤ, ∀ w : ℂ,
      thetaChar 0 0 (2 * (w + (k : ℂ))) = thetaChar 0 0 (2 * w) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have h : w + (((n : ℤ) + 1 : ℤ) : ℂ) = (w + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
      rw [h, thetaZero_add_one_aux, ih]
    | pred n ih =>
      intro w
      have h1 := thetaZero_add_one_aux (w - (n : ℂ) - 1)
      have h2 : w - (n : ℂ) - 1 + 1 = w - (n : ℂ) := by ring
      rw [h2] at h1
      have h3 : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) = w - (n : ℂ) - 1 := by push_cast; ring
      have h4 : w + ((-(n : ℤ) : ℤ) : ℂ) = w - (n : ℂ) := by push_cast; ring
      rw [h3, ← h1, ← h4, ih]
  have hu_eq : (u : ℂ) = -1 / (4 * (τ : ℂ)) + ((-m : ℤ) : ℂ) := by
    change -1 / (4 * (τ : ℂ)) - (m : ℂ) = _; push_cast; ring
  have hθu : thetaChar 0 0 (2 * (u : ℂ)) = thetaChar 0 0 (2 * (-1 / (4 * (τ : ℂ)))) := by
    rw [hu_eq, hshift (-m)]
  rw [hθu, thetaZero_W_aux τ, ← mul_assoc]
  have hw1 : 0 < (-2 * I * (u : ℂ)).re := by
    have : (-2 * I * (u : ℂ)).re = 2 * u.im := by simp
    rw [this]; linarith [u.im_pos]
  have hw2 : 0 < (-2 * I * (τ : ℂ)).re := by
    have : (-2 * I * (τ : ℂ)).re = 2 * τ.im := by simp
    rw [this]; linarith [τ.im_pos]
  rw [sqrtBranch_mul_of_re_pos hw1 hw2]
  have hprod : (-2 * I * (u : ℂ)) * (-2 * I * (τ : ℂ)) = 4 * (m : ℂ) * (τ : ℂ) + 1 := by
    change (-2 * I * (-1 / (4 * (τ : ℂ)) - (m : ℂ))) * (-2 * I * (τ : ℂ)) = _
    have hI2 : I ^ 2 = -1 := I_sq
    have h1 : (-2 * I * (-1 / (4 * (τ : ℂ)) - (m : ℂ))) * (-2 * I * (τ : ℂ)) =
        -(I ^ 2) * (4 * (m : ℂ) * (τ : ℂ) + 1) := by field_simp [hτ0]; ring
    rw [h1, hI2]; ring
  rw [hprod]

/-! ### Rows 11.6.1–11.6.4: Jacobi symbols, Gauss sums, and quadratic reciprocity -/

/-- **Lemma 11.6.1** (`p13:lem:jacobi`). Basic properties and the two supplements of the Jacobi
symbol for odd positive integers. -/
theorem jacobi_basic :
    (∀ (a b : ℤ) (n : ℕ), Odd n →
      jacobiSym (a * b) n = jacobiSym a n * jacobiSym b n) ∧
    (∀ (a : ℤ) (m n : ℕ), Odd m → Odd n →
      jacobiSym a (m * n) = jacobiSym a m * jacobiSym a n) ∧
    (∀ (a b : ℤ) (n : ℕ), Odd n → a ≡ b [ZMOD n] →
      jacobiSym a n = jacobiSym b n) ∧
    (∀ (a : ℤ) (n : ℕ), Odd n →
      ((jacobiSym a n = 1 ∨ jacobiSym a n = -1) ↔ Int.gcd a n = 1)) ∧
    (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ a : ℤ,
      ((jacobiSym a p : ℤ) : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2)) ∧
    (∀ (n : ℕ), Odd n →
      jacobiSym (-1) n = (-1 : ℤ) ^ ((n - 1) / 2) ∧
      jacobiSym 2 n = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b n _
    exact jacobiSym.mul_left a b n
  · intro a m n hm hn
    have : NeZero m := ⟨hm.pos.ne'⟩
    have : NeZero n := ⟨hn.pos.ne'⟩
    exact jacobiSym.mul_right a m n
  · intro a b n _ hmod
    rw [jacobiSym.mod_left a n, jacobiSym.mod_left b n]
    change jacobiSym (a % n) n = jacobiSym (b % n) n
    rw [hmod]
  · intro a n hn
    constructor
    · intro h
      by_contra hne
      have h0 : jacobiSym a n = 0 := jacobiSym.eq_zero_iff.mpr ⟨hn.pos.ne', hne⟩
      rcases h with h1 | h2 <;> omega
    · exact jacobiSym.eq_one_or_neg_one
  · intro p hp hp2 a
    have : Fact p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym p a, legendreSym.eq_pow]
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hdiv : p / 2 = (p - 1) / 2 := by obtain ⟨k, rfl⟩ := hodd; omega
    rw [hdiv]
  · intro n hn
    constructor
    · rw [jacobiSym.at_neg_one hn, ← Int.cast_natCast, ZMod.χ₄_int_eq_if_mod_four]
      obtain ⟨k, rfl⟩ := hn
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : ((2 * (m + m) + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ((2 * (m + m) + 1 : ℕ) : ℤ) % 4 = 1 := by omega
        have h3 : (2 * (m + m) + 1 - 1) / 2 = 2 * m := by omega
        rw [if_neg h1, if_pos h2, h3, pow_mul]; norm_num
      · have h1 : ((2 * (2 * m + 1) + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ((2 * (2 * m + 1) + 1 : ℕ) : ℤ) % 4 ≠ 1 := by omega
        have h3 : (2 * (2 * m + 1) + 1 - 1) / 2 = 2 * m + 1 := by omega
        rw [if_neg h1, if_neg h2, h3, pow_succ, pow_mul]; norm_num
    · rw [jacobiSym.at_two hn, ← Int.cast_natCast, ZMod.χ₈_int_eq_if_mod_eight]
      obtain ⟨k, hk⟩ : ∃ k, n = 8 * k + n % 8 := ⟨n / 8, (Nat.div_add_mod n 8).symm⟩
      have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hn
      have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases hcases with h | h | h | h <;> rw [h] at hk <;> subst hk
      · have h1 : ((8 * k + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ((8 * k + 1 : ℕ) : ℤ) % 8 = 1 ∨ ((8 * k + 1 : ℕ) : ℤ) % 8 = 7 := Or.inl (by omega)
        have h3 : ((8 * k + 1) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + k) := by
          have : (8 * k + 1) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + k)) := Nat.sub_eq_of_eq_add (by ring)
          omega
        rw [if_neg h1, if_pos h2, h3, pow_mul]; norm_num
      · have h1 : ((8 * k + 3 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ¬(((8 * k + 3 : ℕ) : ℤ) % 8 = 1 ∨ ((8 * k + 3 : ℕ) : ℤ) % 8 = 7) := by omega
        have h3 : ((8 * k + 3) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + 3 * k) + 1 := by
          have : (8 * k + 3) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + 3 * k) + 1) :=
            Nat.sub_eq_of_eq_add (by ring)
          omega
        rw [if_neg h1, if_neg h2, h3, pow_succ, pow_mul]; norm_num
      · have h1 : ((8 * k + 5 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ¬(((8 * k + 5 : ℕ) : ℤ) % 8 = 1 ∨ ((8 * k + 5 : ℕ) : ℤ) % 8 = 7) := by omega
        have h3 : ((8 * k + 5) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + 5 * k + 1) + 1 := by
          have : (8 * k + 5) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) :=
            Nat.sub_eq_of_eq_add (by ring)
          omega
        rw [if_neg h1, if_neg h2, h3, pow_succ, pow_mul]; norm_num
      · have h1 : ((8 * k + 7 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        have h2 : ((8 * k + 7 : ℕ) : ℤ) % 8 = 1 ∨ ((8 * k + 7 : ℕ) : ℤ) % 8 = 7 := Or.inr (by omega)
        have h3 : ((8 * k + 7) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + 7 * k + 3) := by
          have : (8 * k + 7) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + 7 * k + 3)) :=
            Nat.sub_eq_of_eq_add (by ring)
          omega
        rw [if_neg h1, if_pos h2, h3, pow_mul]; norm_num

/-- The quadratic Gauss sum `g_p = ∑_{j=1}^{p-1} (j/p) e^{2πij/p}` (Lemma `p13:lem:gausssum`). -/
noncomputable def gaussSum (p : ℕ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 p, (jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (j : ℂ) / (p : ℂ))

private lemma jacobiSym_sum_Ico_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ j ∈ Finset.Ico 1 p, (jacobiSym (j : ℤ) p : ℂ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hring : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hring
  have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h]; exact IsSquare.zero)
  have hja : jacobiSym (a.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p (a.val : ℤ)]
    have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    rw [legendreSym.eq_neg_one_iff]
    rwa [hcast]
  have ha_cop : Nat.Coprime a.val p :=
    ((hp.coprime_iff_not_dvd).mpr fun hdvd ↦ ha0 <| by
      have hlt : a.val < p := ZMod.val_lt a
      have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero a).mp hval0).symm
  -- Reindex `j ↦ (a.val * j) % p` on `Ico 1 p`
  let S : ℂ := ∑ j ∈ Finset.Ico 1 p, (jacobiSym (j : ℤ) p : ℂ)
  have hS : -S = S := by
    have h1 : -S = ∑ j ∈ Finset.Ico 1 p, (jacobiSym ((a.val * j : ℕ) : ℤ) p : ℂ) := by
      dsimp only [S]
      rw [← neg_one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul, jacobiSym.mul_left, hja]; push_cast; ring
    rw [h1]
    refine Finset.sum_bij (fun j _ ↦ (a.val * j) % p) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      refine ⟨?_, Nat.mod_lt _ hp.pos⟩
      by_contra h0
      have hdvd : p ∣ a.val * j := Nat.dvd_of_mod_eq_zero (by omega)
      have hj_dvd : p ∣ j := (ha_cop.symm.dvd_of_dvd_mul_left hdvd)
      exact absurd (Nat.le_of_dvd (by omega) hj_dvd) (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ico] at hj₁ hj₂
      have hmod : ((a.val * j₁ : ℕ) : ZMod p) = ((a.val * j₂ : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod (a.val * j₁) p, heq, ZMod.natCast_mod]
      push_cast at hmod
      rw [ZMod.natCast_zmod_val] at hmod
      have hjeq : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_left_cancel₀ ha0 hmod
      have hv := congrArg ZMod.val hjeq
      rw [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hv
      exact hv
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      let x : ZMod p := a⁻¹ * (y : ZMod p)
      have hx0 : x ≠ 0 := mul_ne_zero (inv_ne_zero ha0) (by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hy.2, ZMod.val_zero] at hv
        omega)
      refine ⟨x.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)),
        ZMod.val_lt x⟩, ?_⟩
      have hcast : (((a.val * x.val) % p : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        simp [x, mul_inv_cancel_left₀ ha0]
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hy.2] at hv
      exact hv
    · intro j _
      rw [jacobiSym.mod_left ((a.val * j : ℕ) : ℤ) p]
      congr 2
  have h2S : (2 : ℂ) * S = 0 := by linear_combination -hS
  exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

private lemma cexp_sum_Ico_eq_neg_one {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∑ j ∈ Finset.Ico 1 p, cexp (2 * π * I * (a : ℂ) * (j : ℂ) / (p : ℂ)) = -1 := by
  let w : ℂ := cexp (2 * π * I * (a : ℂ) / (p : ℂ))
  have hw_ne : w ≠ 1 := by
    intro hw1
    rw [Complex.exp_eq_one_iff] at hw1
    obtain ⟨k, hk⟩ := hw1
    have h2pi : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hak : (a : ℂ) = (k : ℂ) * (p : ℂ) := by
      have h1 : (2 * π * I : ℂ) * ((a : ℂ) / (p : ℂ)) = (2 * π * I : ℂ) * (k : ℂ) := by
        linear_combination hk
      have h2 := mul_left_cancel₀ h2pi h1
      exact (div_eq_iff hpc).mp h2
    have hakZ : a = k * (p : ℤ) := by exact_mod_cast hak
    exact ha ⟨k, by linarith⟩
  have hwp : w ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : (p : ℂ) * (2 * π * I * (a : ℂ) / (p : ℂ)) = (a : ℂ) * (2 * π * I) := by
      field_simp [hpc]
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I a
  have hgeom : ∑ j ∈ Finset.range p, w ^ j = 0 := by
    have h := geom_sum_mul w p
    rw [hwp, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw_ne)
  have hsplit : ∑ j ∈ Finset.range p, w ^ j = 1 + ∑ j ∈ Finset.Ico 1 p, w ^ j := by
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    rw [← Finset.add_sum_erase _ _ h0, pow_zero]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have hsum : ∑ j ∈ Finset.Ico 1 p, w ^ j = -1 := by linear_combination hgeom - hsplit
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [w, ← Complex.exp_nat_mul]
  congr 1; ring

/-- **Lemma 11.6.2** (`p13:lem:gausssum`). For an odd prime `p`,
`∑_{j=1}^{p-1} (j/p) e^{2πinj/p} = (n/p) g_p` for all `n ∈ ℤ`, and `g_p² = (-1/p) p`. -/
theorem gauss_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ n : ℤ,
      ∑ j ∈ Finset.Ico 1 p,
          (jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (n : ℂ) * (j : ℂ) / (p : ℂ)) =
        (jacobiSym n p : ℂ) * gaussSum p) ∧
    gaussSum p ^ 2 = (jacobiSym (-1) p : ℂ) * (p : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htwist : ∀ n : ℤ,
      ∑ j ∈ Finset.Ico 1 p,
          (jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (n : ℂ) * (j : ℂ) / (p : ℂ)) =
        (jacobiSym n p : ℂ) * gaussSum p := by
    intro n
    by_cases hdvd : (p : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hjac0 : jacobiSym ((p : ℤ) * k) p = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨hp.ne_zero, fun h1 ↦ ?_⟩
        have hpd : (p : ℤ) ∣ (Int.gcd ((p : ℤ) * k) p : ℤ) :=
          Int.dvd_coe_gcd (dvd_mul_right _ _) dvd_rfl
        have : p ∣ 1 := by exact_mod_cast (h1 ▸ hpd)
        exact hp.not_dvd_one this
      rw [hjac0, Int.cast_zero, zero_mul]
      have hterm : ∀ j ∈ Finset.Ico 1 p,
          cexp (2 * π * I * (((p : ℤ) * k : ℤ) : ℂ) * (j : ℂ) / (p : ℂ)) = 1 := fun j _ ↦ by
        have harg : 2 * π * I * (((p : ℤ) * k : ℤ) : ℂ) * (j : ℂ) / (p : ℂ) =
            ((k * (j : ℤ) : ℤ) : ℂ) * (2 * π * I) := by push_cast; field_simp [hpc]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
      calc
        ∑ j ∈ Finset.Ico 1 p,
            (jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (((p : ℤ) * k : ℤ) : ℂ) * (j : ℂ) / (p : ℂ))
            = ∑ j ∈ Finset.Ico 1 p, (jacobiSym (j : ℤ) p : ℂ) :=
              Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj, mul_one]
        _ = 0 := jacobiSym_sum_Ico_eq_zero hp hp2
    · have hn_zmod : (n : ZMod p) ≠ 0 := by
        intro h0
        exact hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
      have hgcd : Int.gcd n p = 1 := by
        have hcop : Nat.Coprime n.natAbs p :=
          ((hp.coprime_iff_not_dvd).mpr fun h ↦ hdvd (Int.natCast_dvd.mpr h)).symm
        exact hcop
      have hjn_sq : (jacobiSym n p : ℂ) * (jacobiSym n p : ℂ) = 1 := by
        rcases jacobiSym.eq_one_or_neg_one hgcd with h | h <;> rw [h] <;> norm_num
      have hn_pos : 0 < (n : ZMod p).val ∧ (n : ZMod p).val < p :=
        ⟨Nat.pos_of_ne_zero fun h ↦ hn_zmod ((ZMod.val_eq_zero _).mp h), ZMod.val_lt _⟩
      have hn_cop : Nat.Coprime (n : ZMod p).val p :=
        ((hp.coprime_iff_not_dvd).mpr fun h ↦ by
          have := Nat.le_of_dvd hn_pos.1 h; omega).symm
      -- Multiply by `(n/p)` and reindex `j ↦ (n.val * j) % p`
      unfold gaussSum
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ ((n : ZMod p).val * j) % p) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        refine ⟨?_, Nat.mod_lt _ hp.pos⟩
        by_contra h0
        have hpd : p ∣ (n : ZMod p).val * j := Nat.dvd_of_mod_eq_zero (by omega)
        have hjd : p ∣ j := hn_cop.symm.dvd_of_dvd_mul_left hpd
        exact absurd (Nat.le_of_dvd (by omega) hjd) (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_Ico] at hj₁ hj₂
        have hmod : (((n : ZMod p).val * j₁ : ℕ) : ZMod p) = (((n : ZMod p).val * j₂ : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_mod ((n : ZMod p).val * j₁) p, heq, ZMod.natCast_mod]
        push_cast at hmod
        rw [ZMod.natCast_zmod_val] at hmod
        have hjeq := mul_left_cancel₀ hn_zmod hmod
        have hv := congrArg ZMod.val hjeq
        rw [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hv
        exact hv
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        let x : ZMod p := (n : ZMod p)⁻¹ * (y : ZMod p)
        have hx0 : x ≠ 0 := mul_ne_zero (inv_ne_zero hn_zmod) (by
          intro h0; have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hy.2, ZMod.val_zero] at hv; omega)
        refine ⟨x.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h),
          ZMod.val_lt x⟩, ?_⟩
        have hcast : ((((n : ZMod p).val * x.val) % p : ℕ) : ZMod p) = (y : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          simp [x, mul_inv_cancel_left₀ hn_zmod]
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hy.2] at hv
        exact hv
      · intro j _
        set r := ((n : ZMod p).val * j) % p
        have hcongZ : (p : ℤ) ∣ (n * (j : ℤ) - (r : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp only [r, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hcongZ
        have hexp : cexp (2 * π * I * (n : ℂ) * (j : ℂ) / (p : ℂ)) =
            cexp (2 * π * I * (r : ℂ) / (p : ℂ)) := by
          have hnj : (n : ℂ) * (j : ℂ) = (r : ℂ) + (p : ℂ) * (q : ℂ) := by
            exact_mod_cast (by linarith : n * (j : ℤ) = (r : ℤ) + (p : ℤ) * q)
          rw [show 2 * π * I * (n : ℂ) * (j : ℂ) / (p : ℂ) =
              2 * π * I * ((n : ℂ) * (j : ℂ)) / (p : ℂ) by ring, hnj]
          have hsplit : 2 * π * I * ((r : ℂ) + (p : ℂ) * (q : ℂ)) / (p : ℂ) =
              2 * π * I * (r : ℂ) / (p : ℂ) + (q : ℂ) * (2 * π * I) := by
            field_simp [hpc]
          rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hjac : jacobiSym (r : ℤ) p = jacobiSym n p * jacobiSym (j : ℤ) p := by
          have hmod : (r : ℤ) ≡ n * (j : ℤ) [ZMOD (p : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨q, by linarith⟩
          rw [jacobi_basic.2.2.1 (r : ℤ) (n * (j : ℤ)) p hodd hmod, jacobiSym.mul_left]
        rw [hexp, hjac]
        push_cast
        calc
          (jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (r : ℂ) / (p : ℂ))
              = ((jacobiSym n p : ℂ) * (jacobiSym n p : ℂ)) *
                  ((jacobiSym (j : ℤ) p : ℂ) * cexp (2 * π * I * (r : ℂ) / (p : ℂ))) := by
                rw [hjn_sq, one_mul]
          _ = _ := by ring
  refine ⟨htwist, ?_⟩
  -- `g_p ^ 2 = (-1 / p) * p` via `∑_{j=1}^{p-1} (j/p) * ∑_{k=1}^{p-1} (k/p) e^{2πi(j+k)/p}`
  have hsum_sq : gaussSum p ^ 2 =
      ∑ j ∈ Finset.Ico 1 p, ∑ u ∈ Finset.Ico 1 p,
        (jacobiSym (u : ℤ) p : ℂ) * cexp (2 * π * I * ((1 + u : ℕ) : ℂ) * (j : ℂ) / (p : ℂ)) := by
    rw [sq]
    conv_lhs => arg 1; unfold gaussSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 1 ≤ j ∧ j < p := Finset.mem_Ico.mp hj
    have hj_cop : Int.gcd (j : ℤ) p = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact ((hp.coprime_iff_not_dvd).mpr fun h ↦ by
        have := Nat.le_of_dvd (by omega) h; omega).symm
    have hjj : (jacobiSym (j : ℤ) p : ℂ) * (jacobiSym (j : ℤ) p : ℂ) = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hj_cop with h | h <;> rw [h] <;> norm_num
    have h1 := htwist (j : ℤ)
    simp only [Int.cast_natCast] at h1
    have h2 : gaussSum p = (jacobiSym (j : ℤ) p : ℂ) *
        ∑ u ∈ Finset.Ico 1 p,
          (jacobiSym (u : ℤ) p : ℂ) * cexp (2 * π * I * (j : ℂ) * (u : ℂ) / (p : ℂ)) := by
      rw [h1, ← mul_assoc, hjj, one_mul]
    rw [h2, ← mul_assoc, mul_comm ((jacobiSym (j : ℤ) p : ℂ) * _), ← mul_assoc,
      hjj, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hpc]
  rw [hsum_sq, Finset.sum_comm]
  have hp1_mem : p - 1 ∈ Finset.Ico 1 p := by
    have : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ hp1_mem]
  have hmain : ∑ j ∈ Finset.Ico 1 p,
      (jacobiSym ((p - 1 : ℕ) : ℤ) p : ℂ) *
        cexp (2 * π * I * ((1 + (p - 1) : ℕ) : ℂ) * (j : ℂ) / (p : ℂ)) =
      (jacobiSym (-1) p : ℂ) * ((p : ℂ) - 1) := by
    have h1p : 1 + (p - 1) = p := by have := hp.pos; omega
    have hmod : ((p - 1 : ℕ) : ℤ) ≡ (-1 : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; have := hp.pos; omega
    have hjac : jacobiSym ((p - 1 : ℕ) : ℤ) p = jacobiSym (-1) p :=
      jacobi_basic.2.2.1 _ _ p hodd hmod
    have hterm : ∀ j ∈ Finset.Ico 1 p,
        cexp (2 * π * I * ((1 + (p - 1) : ℕ) : ℂ) * (j : ℂ) / (p : ℂ)) = 1 := fun j _ ↦ by
      rw [h1p]
      have harg : 2 * π * I * (p : ℂ) * (j : ℂ) / (p : ℂ) = ((j : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; field_simp [hpc]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
    calc
      ∑ j ∈ Finset.Ico 1 p,
          (jacobiSym ((p - 1 : ℕ) : ℤ) p : ℂ) *
            cexp (2 * π * I * ((1 + (p - 1) : ℕ) : ℂ) * (j : ℂ) / (p : ℂ))
          = ∑ _j ∈ Finset.Ico 1 p, (jacobiSym (-1) p : ℂ) :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hjac, hterm j hj, mul_one]
      _ = ((Finset.Ico 1 p).card : ℂ) * (jacobiSym (-1) p : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (jacobiSym (-1) p : ℂ) * ((p : ℂ) - 1) := by
            rw [Nat.card_Ico, Nat.cast_sub hp.one_le, Nat.cast_one, mul_comm]
  have hrest : ∑ u ∈ (Finset.Ico 1 p).erase (p - 1),
      ∑ j ∈ Finset.Ico 1 p,
        (jacobiSym (u : ℤ) p : ℂ) *
          cexp (2 * π * I * ((1 + u : ℕ) : ℂ) * (j : ℂ) / (p : ℂ)) =
      (jacobiSym (-1) p : ℂ) := by
    have hinner : ∀ u ∈ (Finset.Ico 1 p).erase (p - 1),
        ∑ j ∈ Finset.Ico 1 p,
          (jacobiSym (u : ℤ) p : ℂ) *
            cexp (2 * π * I * ((1 + u : ℕ) : ℂ) * (j : ℂ) / (p : ℂ)) =
        -(jacobiSym (u : ℤ) p : ℂ) := fun u hu ↦ by
      rw [← Finset.mul_sum]
      simp only [Finset.mem_erase, Finset.mem_Ico] at hu
      have hndvd : ¬ (p : ℤ) ∣ ((1 + u : ℕ) : ℤ) := by
        intro hd
        have hdN : p ∣ 1 + u := Int.natCast_dvd_natCast.mp hd
        have hle := Nat.le_of_dvd (by omega) hdN
        omega
      have hsum := cexp_sum_Ico_eq_neg_one hp hndvd
      have hcast : ((1 + u : ℕ) : ℂ) = (((1 + u : ℕ) : ℤ) : ℂ) := by push_cast; rfl
      rw [hcast, hsum, mul_neg_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib]
    have htot := jacobiSym_sum_Ico_eq_zero hp hp2
    rw [← Finset.add_sum_erase _ _ hp1_mem] at htot
    have hmod : ((p - 1 : ℕ) : ℤ) ≡ (-1 : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; have := hp.pos; omega
    have hjac : jacobiSym ((p - 1 : ℕ) : ℤ) p = jacobiSym (-1) p :=
      jacobi_basic.2.2.1 _ _ p hodd hmod
    rw [hjac] at htot
    linear_combination -htot
  rw [hmain, hrest]; ring

/-- `ε_d = 1` if `d ≡ 1 (mod 4)` and `ε_d = i` if `d ≡ 3 (mod 4)`
(Definition `p13:def:extsymbol`). -/
noncomputable def epsD (d : ℤ) : ℂ :=
  if d % 4 = 1 then 1 else I

private lemma quadratic_gaussSum_eq_sq_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ r ∈ Finset.range p, ee (((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) = gaussSum p := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Group `r ∈ range p` by `a = r^2 % p`: each `a ∈ Ico 1 p` has `1 + (a/p)` square roots, `a = 0` has `1`
  have hfiber : ∑ r ∈ Finset.range p, ee (((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) =
      ∑ a ∈ Finset.range p,
        (((Finset.range p).filter fun r ↦ r ^ 2 % p = a).card : ℂ) *
          ee ((a : ℂ) / (p : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r ↦ r ^ 2 % p) (t := Finset.range p)
      (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      ∑ r ∈ (Finset.range p).filter (fun r ↦ r ^ 2 % p = a), ee (((r ^ 2 : ℕ) : ℂ) / (p : ℂ))
          = ∑ _r ∈ (Finset.range p).filter (fun r ↦ r ^ 2 % p = a), ee ((a : ℂ) / (p : ℂ)) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hmod : r ^ 2 % p = a := (Finset.mem_filter.mp hr).2
            have hdiv : r ^ 2 = p * (r ^ 2 / p) + a := by
              rw [← hmod]; exact (Nat.div_add_mod (r ^ 2) p).symm
            have harg : ((r ^ 2 : ℕ) : ℂ) / (p : ℂ) =
                (a : ℂ) / (p : ℂ) + (((r ^ 2 / p : ℕ) : ℤ) : ℂ) := by
              have hcast : ((r ^ 2 : ℕ) : ℂ) = (p : ℂ) * ((r ^ 2 / p : ℕ) : ℂ) + (a : ℂ) := by
                exact_mod_cast hdiv
              rw [hcast, Int.cast_natCast]; field_simp [hpc]; ring
            rw [harg]
            simp only [ee, mul_add, Complex.exp_add]
            have h1 : cexp (2 * π * I * (((r ^ 2 / p : ℕ) : ℤ) : ℂ)) = 1 := by
              rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
            rw [h1, mul_one]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hcard0 : ((Finset.range p).filter fun r ↦ r ^ 2 % p = 0).card = 1 := by
    have hset : (Finset.range p).filter (fun r ↦ r ^ 2 % p = 0) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hmod⟩
        have hdvd : p ∣ r * r := by rw [← sq]; exact Nat.dvd_of_mod_eq_zero hmod
        have hr0 : p ∣ r := (hp.dvd_mul.mp hdvd).elim id id
        exact Nat.eq_zero_of_dvd_of_lt hr0 hr
      · rintro rfl; exact ⟨hp.pos, by simp⟩
    rw [hset, Finset.card_singleton]
  have hcard_pos : ∀ a ∈ (Finset.range p).erase 0,
      (((Finset.range p).filter fun r ↦ r ^ 2 % p = a).card : ℂ) =
        1 + (jacobiSym (a : ℤ) p : ℂ) := by
    intro a ha
    simp only [Finset.mem_erase, Finset.mem_range] at ha
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_zero] at hv
      exact ha.1 hv
    rw [← jacobiSym.legendreSym.to_jacobiSym p (a : ℤ)]
    by_cases hsq : IsSquare (a : ZMod p)
    · obtain ⟨x, hx⟩ := hsq
      have hx_ne : x ≠ 0 := fun h0 ↦ ha_ne (by rw [hx, h0, mul_zero])
      have hleg : legendreSym p (a : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]
        · exact ⟨x, by simpa using hx⟩
        · simpa using ha_ne
      rw [hleg, Int.cast_one]
      have h2ne : x ≠ -x := by
        intro heq
        have h2x : (2 : ZMod p) * x = 0 := by linear_combination heq
        have h2 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have := Nat.le_of_dvd (by norm_num) this
          have := hp.two_le; omega
        exact hx_ne ((mul_eq_zero.mp h2x).resolve_left h2)
      have hset : (Finset.range p).filter (fun r ↦ r ^ 2 % p = a) = {x.val, (-x).val} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hmod⟩
          have hrz : (r : ZMod p) ^ 2 = x ^ 2 := by
            have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
            rw [ZMod.natCast_mod, Nat.cast_pow] at h1
            rw [h1, hx, sq]
          have hmul : ((r : ZMod p) - x) * ((r : ZMod p) + x) = 0 := by linear_combination hrz
          rcases mul_eq_zero.mp hmul with h1 | h2
          · left
            have hrz' : (r : ZMod p) = x := sub_eq_zero.mp h1
            have := congrArg ZMod.val hrz'
            rwa [ZMod.val_natCast_of_lt hr] at this
          · right
            have hrz' : (r : ZMod p) = -x := eq_neg_of_add_eq_zero_left h2
            have := congrArg ZMod.val hrz'
            rwa [ZMod.val_natCast_of_lt hr] at this
        · rintro (rfl | rfl)
          · refine ⟨ZMod.val_lt x, ?_⟩
            have h1 : ((x.val ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by
              rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, sq, ← hx]
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt ha.2] at hv
          · refine ⟨ZMod.val_lt (-x), ?_⟩
            have h1 : (((-x).val ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by
              rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, neg_sq, sq, ← hx]
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt ha.2] at hv
      have hv_ne : x.val ≠ (-x).val := fun h ↦ h2ne (ZMod.val_injective p h)
      rw [hset, Finset.card_pair hv_ne]; norm_num
    · have hleg : legendreSym p (a : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa using hsq
      rw [hleg, Int.cast_neg, Int.cast_one]
      have hset : (Finset.range p).filter (fun r ↦ r ^ 2 % p = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hmod
        apply hsq
        refine ⟨(r : ZMod p), ?_⟩
        have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
        rw [ZMod.natCast_mod, Nat.cast_pow, sq] at h1
        exact h1.symm
      rw [hset, Finset.card_empty]; norm_num
  have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
    ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hcard0, Nat.cast_one, one_mul, show ee ((0 : ℕ) / (p : ℂ)) = 1 by simp [ee]]
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [hcard_pos a ha, add_mul, one_mul]]
  rw [Finset.sum_add_distrib, herase]
  have h1sum : ∑ a ∈ Finset.Ico 1 p, ee ((a : ℂ) / (p : ℂ)) = -1 := by
    have h := cexp_sum_Ico_eq_neg_one hp (a := 1) (by
      intro hd; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd))
    simpa [ee, mul_div_assoc] using h
  rw [h1sum, add_neg_cancel_left]
  unfold gaussSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ee]; congr 2; ring

private lemma thetaChar_zero_tail_bound (x β : ℝ) {Y : ℝ} (hY : 2 ≤ Y) :
    ‖thetaChar 0 (β : ℂ) ((x : ℂ) + I * (Y : ℂ)) - 1‖ ≤ 4 / (π * Y) := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hr_pos : 0 < Real.exp (-(π * Y)) := Real.exp_pos _
  have hr_le : Real.exp (-(π * Y)) ≤ 1 / (π * Y) := by
    have h1 : π * Y ≤ Real.exp (π * Y) := by linarith [Real.add_one_le_exp (π * Y)]
    have h2 : 0 < π * Y := by positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h2 h1
  have hr_lt_half : Real.exp (-(π * Y)) < 1 / 2 := by
    have : (1 : ℝ) / (π * Y) < 1 / 2 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]; nlinarith
    linarith
  have hterm_norm : ∀ n : ℤ,
      ‖ee ((((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((n : ℝ) + 0 : ℝ) : ℂ) * (β : ℂ))‖ =
        Real.exp (-(π * Y) * (n : ℝ) ^ 2) := fun n ↦ by
    simp only [ee, Complex.norm_exp]
    congr 1
    have : (2 * π * I * ((((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((n : ℝ) + 0 : ℝ) : ℂ) * (β : ℂ))).re = -(π * Y) * (n : ℝ) ^ 2 := by
      simp [sq]; ring
    exact this
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-(π * Y))) ^ k) :=
    summable_geometric_of_lt_one hr_pos.le (by linarith)
  have hsumm : Summable (fun n : ℤ ↦
      ee ((((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((n : ℝ) + 0 : ℝ) : ℂ) * (β : ℂ))) := by
    refine Summable.of_norm ?_
    simp_rw [hterm_norm]
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith
      have hpos : 0 < π * Y := by positivity
      simp only [Int.cast_natCast]; nlinarith
    · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith
      have hpos : 0 < π * Y := by positivity
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq]; nlinarith
  have hsub : thetaChar 0 (β : ℂ) ((x : ℂ) + I * (Y : ℂ)) - 1 =
      (∑' k : ℕ, ee ((((k + 1 : ℕ) : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((k + 1 : ℕ) : ℝ) : ℂ) * (β : ℂ))) +
      (∑' k : ℕ, ee (((-((k + 1 : ℕ) : ℝ)) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        ((-((k + 1 : ℕ) : ℝ)) : ℂ) * (β : ℂ))) := by
    unfold thetaChar
    rw [tsum_int_eq_zero_add_tsum_pnat hsumm]
    have h0 : ee ((((0 : ℤ) : ℝ) + 0 : ℝ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((0 : ℤ) : ℝ) + 0 : ℝ) * (β : ℂ)) = 1 := by
      simp [ee]
    rw [h0, add_assoc, add_sub_cancel_left]
    congr 1
    · rw [← (Equiv.pnatEquivNat.symm).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp [Equiv.pnatEquivNat]
    · rw [← (Equiv.pnatEquivNat.symm).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp [Equiv.pnatEquivNat]
  rw [hsub]
  have hgeom_sum : ∑' k : ℕ, Real.exp (-(π * Y)) ^ (k + 1) =
      Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y))) := by
    have h := tsum_geometric_of_lt_one hr_pos.le (by linarith : Real.exp (-(π * Y)) < 1)
    calc
      ∑' k : ℕ, Real.exp (-(π * Y)) ^ (k + 1)
          = ∑' k : ℕ, Real.exp (-(π * Y)) * Real.exp (-(π * Y)) ^ k :=
            tsum_congr fun k ↦ by rw [pow_succ']
      _ = Real.exp (-(π * Y)) * ∑' k : ℕ, Real.exp (-(π * Y)) ^ k := tsum_mul_left
      _ = Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y))) := by rw [h, div_eq_mul_inv]
  have hgeom_summ : Summable (fun k : ℕ ↦ Real.exp (-(π * Y)) ^ (k + 1)) := by
    simp_rw [pow_succ']
    exact hgeom.mul_left _
  have hnorm_pos : ∀ k : ℕ,
      ‖ee ((((k + 1 : ℕ) : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((k + 1 : ℕ) : ℝ) : ℂ) * (β : ℂ))‖ ≤ Real.exp (-(π * Y)) ^ (k + 1) := fun k ↦ by
    have h1 := hterm_norm ((k + 1 : ℕ) : ℤ)
    simp only [Int.cast_natCast, add_zero] at h1
    rw [h1, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < π * Y := by positivity
    nlinarith
  have hnorm_neg : ∀ k : ℕ,
      ‖ee (((-((k + 1 : ℕ) : ℝ)) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        ((-((k + 1 : ℕ) : ℝ)) : ℂ) * (β : ℂ))‖ ≤ Real.exp (-(π * Y)) ^ (k + 1) := fun k ↦ by
    have h1 := hterm_norm (-((k + 1 : ℕ) : ℤ))
    simp only [Int.cast_neg, Int.cast_natCast, add_zero, Complex.ofReal_neg,
      Complex.ofReal_natCast, neg_sq] at h1 ⊢
    rw [h1, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < π * Y := by positivity
    nlinarith
  have hb1 : ‖∑' k : ℕ, ee ((((k + 1 : ℕ) : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((k + 1 : ℕ) : ℝ) : ℂ) * (β : ℂ))‖ ≤
      Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y))) := by
    rw [← hgeom_sum]
    have hs1 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_pos hgeom_summ
    exact (norm_tsum_le_tsum_norm hs1).trans (Summable.tsum_le_tsum hnorm_pos hs1 hgeom_summ)
  have hb2 : ‖∑' k : ℕ, ee (((-((k + 1 : ℕ) : ℝ)) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        ((-((k + 1 : ℕ) : ℝ)) : ℂ) * (β : ℂ))‖ ≤
      Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y))) := by
    rw [← hgeom_sum]
    have hs2 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_neg hgeom_summ
    exact (norm_tsum_le_tsum_norm hs2).trans (Summable.tsum_le_tsum hnorm_neg hs2 hgeom_summ)
  have htot : ‖(∑' k : ℕ, ee ((((k + 1 : ℕ) : ℝ) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        (((k + 1 : ℕ) : ℝ) : ℂ) * (β : ℂ))) +
      (∑' k : ℕ, ee (((-((k + 1 : ℕ) : ℝ)) : ℂ) ^ 2 * ((x : ℂ) + I * (Y : ℂ)) / 2 +
        ((-((k + 1 : ℕ) : ℝ)) : ℂ) * (β : ℂ)))‖ ≤
      2 * (Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y)))) := by
    calc
      _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  refine htot.trans ?_
  have h1m : (1 : ℝ) / 2 < 1 - Real.exp (-(π * Y)) := by linarith
  have hdiv : Real.exp (-(π * Y)) / (1 - Real.exp (-(π * Y))) ≤ 2 * Real.exp (-(π * Y)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [show 4 / (π * Y) = 4 * (1 / (π * Y)) by ring]
  linarith

/-- **Lemma 11.6.3** (`p13:lem:gausssign`). Sign of the quadratic Gauss sum:
for an odd prime `p`, `g_p = ε_p √p`. -/
theorem gauss_sum_sign {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gaussSum p = epsD (p : ℤ) * (Real.sqrt p : ℂ) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsqp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqp_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqp_pos.ne'
  have heps_sq : epsD (p : ℤ) ^ 2 = (jacobiSym (-1) p : ℂ) := by
    have hsup := (jacobi_basic.2.2.2.2.2 p hodd).1
    rw [hsup]
    unfold epsD
    obtain ⟨k, rfl⟩ := hodd
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : ((2 * (m + m) + 1 : ℕ) : ℤ) % 4 = 1 := by omega
      have h2 : (2 * (m + m) + 1 - 1) / 2 = 2 * m := by omega
      rw [if_pos h1, h2, pow_mul]; norm_num
    · have h1 : ((2 * (2 * m + 1) + 1 : ℕ) : ℤ) % 4 ≠ 1 := by omega
      have h2 : (2 * (2 * m + 1) + 1 - 1) / 2 = 2 * m + 1 := by omega
      rw [if_neg h1, h2, I_sq, pow_succ, pow_mul]; norm_num
  have heps_ne : epsD (p : ℤ) ≠ 0 := by
    unfold epsD; split_ifs <;> [exact one_ne_zero; exact I_ne_zero]
  set z : ℂ := gaussSum p / (epsD (p : ℤ) * (Real.sqrt p : ℂ))
  have hz_sq : z ^ 2 = 1 := by
    simp only [z, div_pow, mul_pow, (gauss_sum hp hp2).2, heps_sq]
    have hsp : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hp_pos.le, Complex.ofReal_natCast]
    rw [hsp]
    have hdenom : (jacobiSym (-1) p : ℂ) * (p : ℂ) ≠ 0 := by
      rw [← heps_sq]; exact mul_ne_zero (pow_ne_zero 2 heps_ne) hpc
    exact div_self hdenom
  have hz_pm : z = 1 ∨ z = -1 := sq_eq_one_iff.mp hz_sq
  suffices hz_ne : z ≠ -1 by
    rcases hz_pm with h1 | h2
    · exact (div_eq_iff (mul_ne_zero heps_ne hsqp_ne)).mp h1 |>.trans (one_mul _)
    · exact absurd h2 hz_ne
  -- Evaluate `thetaZero_V_pow_aux (-p)` at `τ = 1 / (4 * p) + I * t` with `t = 1 / (64 * p^4)`
  set t : ℝ := 1 / (64 * (p : ℝ) ^ 4)
  have ht_pos : 0 < t := by positivity
  let τ : ℍ := ⟨1 / (4 * (p : ℂ)) + I * (t : ℂ), by
    have h1 : (1 / (4 * (p : ℂ)) + I * (t : ℂ)).im = t := by
      have : (1 / (4 * (p : ℂ))).im = 0 := by
        rw [show (1 / (4 * (p : ℂ))) = ((1 / (4 * (p : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _
      simp [this]
    rw [h1]; exact ht_pos⟩
  have hV := thetaZero_V_pow_aux (-(p : ℤ)) τ
  have hden : 4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1 = -(4 * (p : ℂ) * (t : ℂ)) * I := by
    change 4 * ((-(p : ℤ) : ℤ) : ℂ) * (1 / (4 * (p : ℂ)) + I * (t : ℂ)) + 1 = _
    push_cast; field_simp [hpc]; ring
  have hlhs_arg : (τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1) =
      -1 / (4 * (p : ℂ)) + I * ((4 * (p : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hden]
    change (1 / (4 * (p : ℂ)) + I * (t : ℂ)) / (-(4 * (p : ℂ) * (t : ℂ)) * I) = _
    have ht_eq : (t : ℂ) = 1 / (64 * (p : ℂ) ^ 4) := by simp [t]
    rw [ht_eq]
    have hI : I ≠ 0 := I_ne_zero
    have hI2 : I ^ 2 = -1 := I_sq
    field_simp [hpc, hI]
    push_cast
    linear_combination -64 * (p : ℂ) ^ 3 * hI2
  -- Bound `‖LHS - 1‖ ≤ 1 / 4` directly from `thetaChar_zero_tail_bound`
  have hlhs_bound : ‖thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - 1‖ ≤
      1 / 4 := by
    rw [hlhs_arg]
    have h2arg : 2 * (-1 / (4 * (p : ℂ)) + I * ((4 * (p : ℝ) ^ 2 : ℝ) : ℂ)) =
        ((-(1 / (2 * (p : ℝ))) : ℝ) : ℂ) + I * ((8 * (p : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2arg]
    have hY : (2 : ℝ) ≤ 8 * (p : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      nlinarith
    have hb := thetaChar_zero_tail_bound (-(1 / (2 * (p : ℝ)))) 0 hY
    simp only [Complex.ofReal_zero] at hb
    refine hb.trans ?_
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Compute RHS by splitting `n = 4*p*q + r` and applying `Slaw` to each residue class `r`
  have hrhs_decomp : thetaChar 0 0 (2 * (τ : ℂ)) =
      ((Real.sqrt 2 : ℂ) * (p : ℂ)) *
        ∑ r ∈ Finset.range (4 * p),
          ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
            thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) := by
    let f : ℤ → ℂ := fun n ↦ ee ((n : ℂ) ^ 2 * (2 * (τ : ℂ)) / 2)
    have hf_eq : thetaChar 0 0 (2 * (τ : ℂ)) = ∑' n : ℤ, f n := by
      unfold thetaChar; refine tsum_congr fun n ↦ ?_; simp [f]
    have hsumm_f : Summable f := by
      refine Summable.of_norm ?_
      have hgeom : Summable (fun k : ℕ ↦ Real.exp (-(2 * π * t)) ^ k) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (by
          rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith)
      have hfnorm : ∀ n : ℤ, ‖f n‖ = Real.exp (-(2 * π * t) * (n : ℝ) ^ 2) := fun n ↦ by
        simp only [f, ee, Complex.norm_exp]
        congr 1
        have hτim : (τ : ℂ).im = t := by
          change (1 / (4 * (p : ℂ)) + I * (t : ℂ)).im = t
          have : (1 / (4 * (p : ℂ))).im = 0 := by
            rw [show (1 / (4 * (p : ℂ))) = ((1 / (4 * (p : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
            exact Complex.ofReal_im _
          simp [this]
        have h1 : (2 * π * I * ((n : ℂ) ^ 2 * (2 * (τ : ℂ)) / 2)) =
            2 * π * I * ((n : ℂ) ^ 2 * (τ : ℂ)) := by ring
        rw [h1]; simp [sq]; rw [show τ.im = t from hτim]; ring
      simp_rw [hfnorm]
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            nlinarith
        have hpos : 0 < 2 * π * t := by positivity
        simp only [Int.cast_natCast]; nlinarith
      · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            nlinarith
        have hpos : 0 < 2 * π * t := by positivity
        simp only [Int.cast_neg, Int.cast_natCast, neg_sq]; nlinarith
    have h4p_pos : 0 < 4 * p := by omega
    let e : Fin (4 * p) × ℤ ≃ ℤ :=
      { toFun := fun rq ↦ (4 * p : ℤ) * rq.2 + (rq.1.1 : ℤ)
        invFun := fun n ↦ (⟨(n % (4 * p : ℤ)).toNat, by
          have h1 := Int.emod_lt_of_pos n (by positivity : (0 : ℤ) < (4 * p : ℤ))
          have h2 := Int.emod_nonneg n (by positivity : (4 * p : ℤ) ≠ 0)
          omega⟩, n / (4 * p : ℤ))
        left_inv := fun ⟨r, q⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
            exact Int.toNat_natCast r.1
          · dsimp only
            rw [mul_comm, Int.mul_add_ediv_right _ _ (by positivity : (4 * p : ℤ) ≠ 0)]
            have : (r.1 : ℤ) / (4 * p : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.2)
            omega
        right_inv := fun n ↦ by
          dsimp only
          have h2 := Int.emod_nonneg n (by positivity : (4 * p : ℤ) ≠ 0)
          rw [Int.toNat_of_nonneg h2, add_comm]
          exact Int.emod_add_mul_ediv n (4 * p : ℤ) }
    rw [hf_eq, ← e.tsum_eq]
    have hsumm_e : Summable (f ∘ e) := hsumm_f.comp_injective e.injective
    change ∑' c : Fin (4 * p) × ℤ, (f ∘ e) c = _
    rw [hsumm_e.tsum_prod, tsum_fintype]
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ ∑' q : ℤ, f ((4 * p : ℤ) * q + (r : ℤ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let w : ℍ := ⟨I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ), by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num; exact sq_pos_of_pos hp_pos⟩
    have hS := Slaw ((r : ℝ) / (4 * p)) 0 w
    simp only [Complex.ofReal_zero] at hS
    have hneg1w : -1 / (w : ℂ) = 32 * (p : ℂ) ^ 2 * I * (t : ℂ) := by
      change -1 / (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) = _
      have ht_eq : (t : ℂ) = 1 / (64 * (p : ℂ) ^ 4) := by simp [t]
      rw [ht_eq]; push_cast
      have hI : I ≠ 0 := I_ne_zero
      have hI2 : I ^ 2 = -1 := I_sq
      field_simp [hpc, hI]
      ring_nf; rw [hI2]; ring
    have hsqrtw : sqrtBranch (-I * (w : ℂ)) = (Real.sqrt 2 : ℂ) * (p : ℂ) := by
      have h1 : -I * (w : ℂ) = ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ) := by
        change -I * (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) = _
        have hI2 : I ^ 2 = -1 := I_sq
        push_cast; linear_combination -2 * (p : ℂ) ^ 2 * hI2
      rw [h1]
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
      · have : ((Real.sqrt 2 : ℂ) * (p : ℂ)).re = Real.sqrt 2 * (p : ℝ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [this]; positivity
      · have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        calc
          ((Real.sqrt 2 : ℂ) * (p : ℂ)) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 * (p : ℂ) ^ 2 := by ring
          _ = ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ) := by rw [hsq2]; push_cast; ring
    have hinner : ∑' q : ℤ, f ((4 * p : ℤ) * q + (r : ℤ)) =
        ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
          thetaChar ((r : ℝ) / (4 * p)) 0 (32 * (p : ℂ) ^ 2 * I * (t : ℂ)) := by
      unfold thetaChar
      rw [← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      simp only [f]
      have harg : (((4 * p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 * (2 * (τ : ℂ)) / 2 =
          (((4 * (p : ℤ) * q ^ 2 + 2 * q * (r : ℤ) : ℤ) : ℂ)) +
            (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ)) +
              ((((q : ℝ) + (r : ℝ) / (4 * p) : ℝ) : ℂ) ^ 2 * (32 * (p : ℂ) ^ 2 * I * (t : ℂ)) / 2 +
                (((q : ℝ) + (r : ℝ) / (4 * p) : ℝ) : ℂ) * 0)) := by
        change (((4 * p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 * (2 * (1 / (4 * (p : ℂ)) + I * (t : ℂ))) / 2 = _
        push_cast; field_simp [hpc]; ring
      rw [harg]
      simp only [ee, mul_add, Complex.exp_add]
      have h1 : cexp (2 * π * I * (((4 * (p : ℤ) * q ^ 2 + 2 * q * (r : ℤ) : ℤ) : ℂ))) = 1 := by
        rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
      rw [h1, one_mul]
    rw [hinner, ← hneg1w, hS, hsqrtw]
    simp only [mul_zero, Complex.ofReal_zero, neg_zero, show ee 0 = 1 by simp [ee], mul_one, w]
    ring
  -- Factor `∑_{r=0}^{4p-1} ee (r^2 / (4p))` by CRT into `2 * (1 + ee(p/4)) * gaussSum p`
  have hcrt : ∑ r ∈ Finset.range (4 * p), ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) =
      2 * (1 + ee ((p : ℂ) / 4)) * gaussSum p := by
    have hcop4p : Nat.Coprime 4 p := by
      have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        obtain ⟨k, rfl⟩ := hodd; omega)
      simpa using this.pow_left 2
    have hsum_prod : ∑ r ∈ Finset.range (4 * p), ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) =
        ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range 4,
          ee (((((4 * x + p * y) ^ 2 : ℕ) : ℂ)) / (4 * (p : ℂ))) := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun xy _ ↦ (4 * xy.1 + p * xy.2) % (4 * p)) ?_ ?_ ?_ ?_).symm
      · intro xy _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
        have hmod : ((4 * x₁ + p * y₁ : ℕ) : ZMod (4 * p)) = ((4 * x₂ + p * y₂ : ℕ) : ZMod (4 * p)) := by
          rw [← ZMod.natCast_mod (4 * x₁ + p * y₁) (4 * p), heq, ZMod.natCast_mod]
        have hdvd : ((4 * p : ℕ) : ℤ) ∣ (((4 * x₁ + p * y₁ : ℕ) : ℤ) - ((4 * x₂ + p * y₂ : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [sub_eq_zero]; exact_mod_cast hmod
        have h4d : (4 : ℤ) ∣ (p : ℤ) * ((y₁ : ℤ) - (y₂ : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨(p : ℤ) * k - ((x₁ : ℤ) - (x₂ : ℤ)), ?_⟩
          push_cast at hk; linarith
        have hy_dvd : (4 : ℤ) ∣ ((y₁ : ℤ) - (y₂ : ℤ)) := by
          have : IsCoprime (4 : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop4p
          exact this.dvd_of_dvd_mul_left h4d
        have hy_eq : y₁ = y₂ := by obtain ⟨k, hk⟩ := hy_dvd; omega
        have hpd : (p : ℤ) ∣ (4 : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨4 * k, ?_⟩
          push_cast at hk; rw [hy_eq] at hk; linarith
        have hx_dvd : (p : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ)) := by
          have : IsCoprime (p : ℤ) (4 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop4p.symm
          exact this.dvd_of_dvd_mul_left hpd
        have hx_eq : x₁ = x₂ := by
          obtain ⟨k, hk⟩ := hx_dvd
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          rw [hk0, mul_zero] at hk; omega
        exact Prod.ext hx_eq hy_eq
      · intro r hr
        simp only [Finset.mem_range] at hr
        have hbez : ∃ a b : ℤ, 4 * a + (p : ℤ) * b = (r : ℤ) := by
          have h1 : Int.gcd (4 : ℤ) (p : ℤ) = 1 := hcop4p
          refine ⟨Int.gcdA 4 p * r, Int.gcdB 4 p * r, ?_⟩
          have hg := Int.gcd_eq_gcd_ab (4 : ℤ) (p : ℤ)
          rw [h1] at hg
          linear_combination (r : ℤ) * hg.symm
        obtain ⟨a, b, hab⟩ := hbez
        let x : ℕ := (a % (p : ℤ)).toNat
        let y : ℕ := (b % (4 : ℤ)).toNat
        have hx_lt : x < p := by
          have h1 := Int.emod_lt_of_pos a (by positivity : (0 : ℤ) < p)
          have h2 := Int.emod_nonneg a (by positivity : (p : ℤ) ≠ 0)
          omega
        have hy_lt : y < 4 := by
          have h1 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 4)
          have h2 := Int.emod_nonneg b (by norm_num : (4 : ℤ) ≠ 0)
          omega
        refine ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx_lt, Finset.mem_range.mpr hy_lt⟩, ?_⟩
        have hxZ : (x : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
        have hyZ : (y : ℤ) = b % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
        have hcong : (4 * p : ℤ) ∣ (((4 * x + p * y : ℕ) : ℤ) - (r : ℤ)) := by
          have ha := Int.emod_add_mul_ediv a (p : ℤ)
          have hb := Int.emod_add_mul_ediv b (4 : ℤ)
          refine ⟨-(a / (p : ℤ)) - (b / (4 : ℤ)), ?_⟩
          push_cast; rw [hxZ, hyZ]; linear_combination 4 * ha + (p : ℤ) * hb + hab
        obtain ⟨k, hk⟩ := hcong
        have hmod : ((4 * x + p * y : ℕ) : ℤ) % (4 * p : ℤ) = (r : ℤ) % (4 * p : ℤ) := by
          rw [show ((4 * x + p * y : ℕ) : ℤ) = (r : ℤ) + (4 * p : ℤ) * k by linarith,
            Int.add_mul_emod_self_left]
        have hr_mod : (r : ℤ) % (4 * p : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hr_mod] at hmod
        have hcast : (((4 * x + p * y) % (4 * p) : ℕ) : ℤ) = (r : ℤ) := by
          rw [Int.natCast_emod, Nat.cast_mul]; exact_mod_cast hmod
        exact_mod_cast hcast
      · intro ⟨x, y⟩ _
        set r := (4 * x + p * y) % (4 * p)
        have hdiv : 4 * x + p * y = (4 * p) * ((4 * x + p * y) / (4 * p)) + r :=
          (Nat.div_add_mod _ _).symm
        set q := (4 * x + p * y) / (4 * p)
        have harg : ((((4 * x + p * y) ^ 2 : ℕ) : ℂ)) / (4 * (p : ℂ)) =
            ((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ)) +
              ((((4 * p * q ^ 2 + 2 * q * r : ℕ) : ℤ) : ℂ)) := by
          have h1 : ((4 * x + p * y : ℕ) : ℂ) = 4 * (p : ℂ) * (q : ℂ) + (r : ℂ) := by
            exact_mod_cast hdiv
          rw [Nat.cast_pow, h1]; push_cast; field_simp [hpc]; ring
        rw [harg]
        simp only [ee, mul_add, Complex.exp_add]
        have h1 : cexp (2 * π * I * (((4 * p * q ^ 2 + 2 * q * r : ℕ) : ℤ) : ℂ)) = 1 := by
          rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
        rw [h1, mul_one]
    rw [hsum_prod]
    have hsplit : ∀ (x y : ℕ),
        ee (((((4 * x + p * y) ^ 2 : ℕ) : ℂ)) / (4 * (p : ℂ))) =
          ee ((((2 * x) ^ 2 : ℕ) : ℂ) / (p : ℂ)) * ee ((p : ℂ) * ((y ^ 2 : ℕ) : ℂ) / 4) := fun x y ↦ by
      have harg : ((((4 * x + p * y) ^ 2 : ℕ) : ℂ)) / (4 * (p : ℂ)) =
          (((2 * x * y : ℕ) : ℤ) : ℂ) +
            ((((2 * x) ^ 2 : ℕ) : ℂ) / (p : ℂ) + (p : ℂ) * ((y ^ 2 : ℕ) : ℂ) / 4) := by
        push_cast; field_simp [hpc]; ring
      rw [harg]
      simp only [ee, mul_add, Complex.exp_add]
      have h1 : cexp (2 * π * I * (((2 * x * y : ℕ) : ℤ) : ℂ)) = 1 := by
        rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
      rw [h1, one_mul]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hy_sum : ∑ y ∈ Finset.range 4, ee ((p : ℂ) * ((y ^ 2 : ℕ) : ℂ) / 4) =
        2 * (1 + ee ((p : ℂ) / 4)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : ee ((p : ℂ) * ((0 ^ 2 : ℕ) : ℂ) / 4) = 1 := by simp [ee]
      have h1 : ee ((p : ℂ) * ((1 ^ 2 : ℕ) : ℂ) / 4) = ee ((p : ℂ) / 4) := by simp
      have h2 : ee ((p : ℂ) * ((2 ^ 2 : ℕ) : ℂ) / 4) = 1 := by
        have : (p : ℂ) * ((2 ^ 2 : ℕ) : ℂ) / 4 = ((p : ℤ) : ℂ) := by push_cast; ring
        rw [this]; simp only [ee]; rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
      have h3 : ee ((p : ℂ) * ((3 ^ 2 : ℕ) : ℂ) / 4) = ee ((p : ℂ) / 4) := by
        have : (p : ℂ) * ((3 ^ 2 : ℕ) : ℂ) / 4 = ((2 * (p : ℤ) : ℤ) : ℂ) + (p : ℂ) / 4 := by
          push_cast; ring
        rw [this]; simp only [ee, mul_add, Complex.exp_add]
        have h2p : cexp (2 * π * I * ((2 * (p : ℤ) : ℤ) : ℂ)) = 1 := by
          rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
        rw [h2p, one_mul]
      rw [h0, h1, h2, h3]; ring
    have hx_sum : ∑ x ∈ Finset.range p, ee ((((2 * x) ^ 2 : ℕ) : ℂ) / (p : ℂ)) = gaussSum p := by
      rw [← quadratic_gaussSum_eq_sq_sum hp hp2]
      have : Fact p.Prime := ⟨hp⟩
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have := Nat.le_of_dvd (by norm_num) this; omega
      refine Finset.sum_bij (fun x _ ↦ (2 * x) % p) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_range] at hx₁ hx₂
        have hmod : ((2 * x₁ : ℕ) : ZMod p) = ((2 * x₂ : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_mod (2 * x₁) p, heq, ZMod.natCast_mod]
        push_cast at hmod
        have hx := mul_left_cancel₀ h2ne hmod
        have hv := congrArg ZMod.val hx
        rwa [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₂] at hv
      · intro u hu
        simp only [Finset.mem_range] at hu
        let x : ZMod p := (2 : ZMod p)⁻¹ * (u : ZMod p)
        refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
        have hcast : (((2 * x.val) % p : ℕ) : ZMod p) = (u : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; simp [x, mul_inv_cancel_left₀ h2ne]
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt hu] at hv
      · intro x _
        set u := (2 * x) % p
        have hdiv : 2 * x = p * ((2 * x) / p) + u := (Nat.div_add_mod _ _).symm
        set q := (2 * x) / p
        have harg : ((((2 * x) ^ 2 : ℕ) : ℂ)) / (p : ℂ) =
            ((u ^ 2 : ℕ) : ℂ) / (p : ℂ) + (((p * q ^ 2 + 2 * q * u : ℕ) : ℤ) : ℂ) := by
          have h1 : ((2 * x : ℕ) : ℂ) = (p : ℂ) * (q : ℂ) + (u : ℂ) := by exact_mod_cast hdiv
          rw [Nat.cast_pow, h1]; push_cast; field_simp [hpc]; ring
        rw [harg]; simp only [ee, mul_add, Complex.exp_add]
        have h1 : cexp (2 * π * I * (((p * q ^ 2 + 2 * q * u : ℕ) : ℤ) : ℂ)) = 1 := by
          rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _
        rw [h1, mul_one]
    rw [hy_sum, hx_sum, mul_comm]
  -- Evaluate `sqrtBranch (-(4 * p * t) * I) * (√2 * p) = (1 - I) / (4 * √p)`
  have hpref : sqrtBranch (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1) * ((Real.sqrt 2 : ℂ) * (p : ℂ)) =
      (1 - I) / (4 * (Real.sqrt p : ℂ)) := by
    rw [hden]
    have hs_eq : sqrtBranch (-(4 * (p : ℂ) * (t : ℂ)) * I) =
        (1 - I) / (4 * (p : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt p : ℂ)) := by
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
      · have hpos : (0 : ℝ) < 4 * (p : ℝ) * Real.sqrt 2 * Real.sqrt p := by positivity
        have hdenR : (4 * (p : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt p : ℂ)) =
            ((4 * (p : ℝ) * Real.sqrt 2 * Real.sqrt p : ℝ) : ℂ) := by push_cast; rfl
        rw [hdenR, Complex.div_ofReal_re]
        simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero]
        exact div_pos one_pos hpos
      · have ht_eq : (t : ℂ) = 1 / (64 * (p : ℂ) ^ 4) := by simp [t]
        have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hsqp : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hp_pos.le, Complex.ofReal_natCast]
        have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [ht_eq, div_pow, mul_pow, mul_pow, mul_pow, hsq2, hsqp]
        have h1mI : (1 - I) ^ 2 = -2 * I := by linear_combination I_sq
        rw [h1mI]
        field_simp [hpc, h2ne, hsqp_ne]; ring
    rw [hs_eq]
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpc, h2ne, hsqp_ne]
  -- Evaluate the main term `((1 - I) / (4 * √p)) * (2 * (1 + ee(p/4)) * gaussSum p) = z`
  have hmain_eq : ((1 - I) / (4 * (Real.sqrt p : ℂ))) * (2 * (1 + ee ((p : ℂ) / 4)) * gaussSum p) = z := by
    simp only [z]
    have hee_p4 : (1 - I) * (2 * (1 + ee ((p : ℂ) / 4))) = 4 * (epsD (p : ℤ))⁻¹ := by
      obtain ⟨k, hk⟩ := hodd
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hp1 : p = 4 * m + 1 := by omega
        have heps : epsD (p : ℤ) = 1 := by unfold epsD; rw [if_pos (by omega)]
        have hee1 : ee ((p : ℂ) / 4) = I := by
          have harg : (p : ℂ) / 4 = ((m : ℤ) : ℂ) + 1 / 4 := by rw [hp1]; push_cast; ring
          rw [harg]; simp only [ee, mul_add, Complex.exp_add]
          have hm1 : cexp (2 * π * I * ((m : ℤ) : ℂ)) = 1 := by
            rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
          rw [hm1, one_mul, show 2 * π * I * (1 / 4 : ℂ) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
        rw [heps, hee1, inv_one]; linear_combination -2 * I_sq
      · have hp3 : p = 4 * m + 3 := by omega
        have heps : epsD (p : ℤ) = I := by unfold epsD; rw [if_neg (by omega)]
        have hee3 : ee ((p : ℂ) / 4) = -I := by
          have harg : (p : ℂ) / 4 = ((m : ℤ) : ℂ) + 3 / 4 := by rw [hp3]; push_cast; ring
          rw [harg]; simp only [ee, mul_add, Complex.exp_add]
          have hm1 : cexp (2 * π * I * ((m : ℤ) : ℂ)) = 1 := by
            rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
          rw [hm1, one_mul]
          have h34 : 2 * π * I * (3 / 4 : ℂ) = π * I + π / 2 * I := by ring
          rw [h34, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
        rw [heps, hee3, inv_I]; linear_combination 2 * I_sq
    calc
      ((1 - I) / (4 * (Real.sqrt p : ℂ))) * (2 * (1 + ee ((p : ℂ) / 4)) * gaussSum p)
          = ((1 - I) * (2 * (1 + ee ((p : ℂ) / 4)))) * gaussSum p / (4 * (Real.sqrt p : ℂ)) := by ring
      _ = (4 * (epsD (p : ℤ))⁻¹) * gaussSum p / (4 * (Real.sqrt p : ℂ)) := by rw [hee_p4]
      _ = gaussSum p / (epsD (p : ℤ) * (Real.sqrt p : ℂ)) := by field_simp [heps_ne, hsqp_ne]
  -- Bound `‖RHS - z‖ ≤ 1`
  have hrhs_bound : ‖thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - z‖ ≤ 1 := by
    rw [hV, hrhs_decomp, ← mul_assoc, hpref, ← hmain_eq, ← hcrt, ← mul_sub]
    have hdiff : ∑ r ∈ Finset.range (4 * p),
        ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
          thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) -
        ∑ r ∈ Finset.range (4 * p), ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) =
        ∑ r ∈ Finset.range (4 * p),
          ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
            (thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdiff, norm_mul]
    have h1mI_norm : ‖(1 - I) / (4 * (Real.sqrt p : ℂ))‖ ≤ 2 / (4 * Real.sqrt p) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqp_pos.le]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        ‖(1 : ℂ) - I‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_sub_le _ _
        _ = 2 := by simp; norm_num
    have hsum_norm : ‖∑ r ∈ Finset.range (4 * p),
        ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
          (thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) - 1)‖ ≤
        (4 * (p : ℝ)) * (4 / (π * (2 * (p : ℝ) ^ 2))) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range (4 * p),
          ‖ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
            (thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) - 1)‖ ≤
          4 / (π * (2 * (p : ℝ) ^ 2)) := fun r _ ↦ by
        rw [norm_mul]
        have hee1 : ‖ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ)))‖ = 1 := by
          simp only [ee, Complex.norm_exp]
          have hre : (2 * π * I * (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ)))).re = 0 := by
            have hreal : (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) =
                ((((r ^ 2 : ℕ) : ℝ) / (4 * (p : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
            rw [hreal]
            simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [hre, Real.exp_zero]
        rw [hee1, one_mul]
        have hY : (2 : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          nlinarith
        have hb := thetaChar_zero_tail_bound 0 ((r : ℝ) / (4 * p)) hY
        simpa using hb
      calc
        ∑ r ∈ Finset.range (4 * p),
            ‖ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
              (thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) - 1)‖
            ≤ ∑ _r ∈ Finset.range (4 * p), (4 / (π * (2 * (p : ℝ) ^ 2))) := Finset.sum_le_sum hterm
        _ = (4 * (p : ℝ)) * (4 / (π * (2 * (p : ℝ) ^ 2))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hprod_le : ‖(1 - I) / (4 * (Real.sqrt p : ℂ))‖ *
        ‖∑ r ∈ Finset.range (4 * p),
          ee (((r ^ 2 : ℕ) : ℂ) / (4 * (p : ℂ))) *
            (thetaChar 0 (((r : ℝ) / (4 * p) : ℝ) : ℂ) (I * ((2 * (p : ℝ) ^ 2 : ℝ) : ℂ)) - 1)‖ ≤
        (2 / (4 * Real.sqrt p)) * ((4 * (p : ℝ)) * (4 / (π * (2 * (p : ℝ) ^ 2)))) :=
      mul_le_mul h1mI_norm hsum_norm (norm_nonneg _) (by positivity)
    refine hprod_le.trans ?_
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hsqp1 : 1 ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) hp_pos.le]; linarith
    have hsimp : (2 / (4 * Real.sqrt p)) * ((4 * (p : ℝ)) * (4 / (π * (2 * (p : ℝ) ^ 2)))) =
        4 / (π * (p : ℝ) * Real.sqrt p) := by
      field_simp [hsqp_pos.ne', hp_pos.ne', Real.pi_pos.ne']
    rw [hsimp, div_le_one (by positivity)]
    have h9 : 9 ≤ π * (p : ℝ) := by nlinarith
    nlinarith
  -- Combine `‖LHS - 1‖ ≤ 1/4` and `‖LHS - z‖ ≤ 1` to contradict `z = -1`
  intro hzm1
  rw [hzm1] at hrhs_bound
  have htri : ‖z - 1‖ ≤
      ‖thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - z‖ +
      ‖thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - 1‖ := by
    have h1 : z - 1 =
        (thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - 1) -
        (thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - z) := by ring
    rw [h1]
    have := norm_sub_le
      (thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - 1)
      (thetaChar 0 0 (2 * ((τ : ℂ) / (4 * ((-(p : ℤ) : ℤ) : ℂ) * (τ : ℂ) + 1))) - z)
    linarith
  rw [hzm1] at htri
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
  have hle : (2 : ℝ) ≤ 1 + 1 / 4 := by
    calc
      (2 : ℝ) = ‖(-1 : ℂ) - 1‖ := h2.symm
      _ ≤ _ := htri
      _ ≤ 1 + 1 / 4 := add_le_add hrhs_bound hlhs_bound
  norm_num at hle

/-- **Lemma 11.6.4** (`p13:lem:reciprocity`). Quadratic reciprocity for odd positive coprime
`m, n`: `(m/n) = (n/m) (-1)^{((m-1)/2)((n-1)/2)}`. -/
theorem jacobi_reciprocity {m n : ℕ} (hm : Odd m) (hn : Odd n) (hcop : Nat.Coprime m n) :
    jacobiSym (m : ℤ) n =
      jacobiSym (n : ℤ) m * (-1 : ℤ) ^ (((m - 1) / 2) * ((n - 1) / 2)) := by
  have h := jacobiSym.quadratic_reciprocity hm hn
  have hm' : m / 2 = (m - 1) / 2 := by obtain ⟨k, rfl⟩ := hm; omega
  have hn' : n / 2 = (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [hm', hn', mul_comm] at h
  exact h

/-! ### Rows 11.6.5–11.6.10: The extended symbol, `ν_θ`, and the `θ` law on `Γ₀(4)` -/

/-- The extended Kronecker–Shimura symbol `(c / d)` for odd `d` (Definition `p13:def:extsymbol`):
`(c / |d|)` if `c ≥ 0` or `d > 0`, and `-(c / |d|)` if `c < 0` and `d < 0`. -/
def extJacobiSym (c d : ℤ) : ℤ :=
  if c < 0 ∧ d < 0 then -jacobiSym c d.natAbs else jacobiSym c d.natAbs

/-- **Definition 11.6.5** (`p13:def:extsymbol`). The standard theta multiplier
`ν_θ(γ) = ε_d⁻¹ (c / d)` for `γ = !![a, b; c, d] ∈ Γ₀(4)`. -/
noncomputable def nuTheta (γ : SL(2, ℤ)) : ℂ :=
  (epsD (γ 1 1))⁻¹ * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)

/-- Classical theta function `θ(τ) = ∑_{n ∈ ℤ} e^{2πi n² τ} = Θ_{0, 0}(2τ)` (§11.6). -/
noncomputable def thetaZero (τ : ℂ) : ℂ :=
  thetaChar 0 0 (2 * τ)

/-- The property `P(γ)` of §11.6: `θ(γ • τ) = ν_θ(γ) √(c τ + d) θ(τ)` for all `τ ∈ ℍ`. -/
def thetaLawProp (γ : SL(2, ℤ)) : Prop :=
  ∀ τ : ℍ,
    thetaZero ((γ • τ : ℍ) : ℂ) =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * thetaZero (τ : ℂ)

/-- The matrix `V = !![1, 0; 4, 1] ∈ Γ₀(4)` of Lemma `p13:lem:WV`. -/
def matV : SL(2, ℤ) :=
  ⟨!![1, 0; 4, 1], by decide⟩

private lemma matV_zpow (m : ℤ) :
    (matV ^ m).1 = !![1, 0; 4 * m, 1] := by
  induction m using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matV] <;> ring
  | pred n ih =>
    have hinv : (matV⁻¹).1 = !![1, 0; -4, 1] := by
      have h : matV * ⟨!![1, 0; -4, 1], by decide⟩ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      have heq : matV⁻¹ = ⟨!![1, 0; -4, 1], by decide⟩ := inv_eq_of_mul_eq_one_right h
      rw [heq]
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma matT_zpow (n : ℤ) :
    (ModularGroup.T ^ n).1 = !![1, n; 0, 1] := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [_root_.zpow_add, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T] <;> ring
  | pred k ih =>
    have hinv : (ModularGroup.T⁻¹).1 = !![1, -1; 0, 1] := by
      have h : ModularGroup.T * ⟨!![1, -1; 0, 1], by decide⟩ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      have heq : ModularGroup.T⁻¹ = ⟨!![1, -1; 0, 1], by decide⟩ := inv_eq_of_mul_eq_one_right h
      rw [heq]
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Lemma 11.6.6** (`p13:lem:WV`). Laws of `θ` for `T`, `W : z ↦ -1/(4z)`, and `V^m`, and in
particular `P(T^n)` and `P(V^m)`. -/
theorem theta_T_W_V :
    (∀ τ : ℍ, thetaZero ((τ : ℂ) + 1) = thetaZero (τ : ℂ)) ∧
    (∀ z : ℍ, thetaZero (-1 / (4 * (z : ℂ))) = sqrtBranch (-2 * I * (z : ℂ)) * thetaZero (z : ℂ)) ∧
    (∀ (m : ℤ) (τ : ℍ),
      thetaZero (((matV ^ m) • τ : ℍ) : ℂ) =
        sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1) * thetaZero (τ : ℂ)) ∧
    (∀ n : ℤ, thetaLawProp (ModularGroup.T ^ n)) ∧
    (∀ m : ℤ, thetaLawProp (matV ^ m)) := by
  have h1 : ∀ τ : ℍ, thetaZero ((τ : ℂ) + 1) = thetaZero (τ : ℂ) :=
    fun τ ↦ thetaZero_add_one_aux (τ : ℂ)
  have h2 : ∀ z : ℍ, thetaZero (-1 / (4 * (z : ℂ))) = sqrtBranch (-2 * I * (z : ℂ)) * thetaZero (z : ℂ) :=
    fun z ↦ thetaZero_W_aux z
  have h3 : ∀ (m : ℤ) (τ : ℍ),
      thetaZero (((matV ^ m) • τ : ℍ) : ℂ) =
        sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1) * thetaZero (τ : ℂ) := fun m τ ↦ by
    have hact : (((matV ^ m) • τ : ℍ) : ℂ) = (τ : ℂ) / (4 * (m : ℂ) * (τ : ℂ) + 1) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have hm := matV_zpow m
      have h00 : (matV ^ m) 0 0 = 1 := by rw [show (matV ^ m) 0 0 = (matV ^ m).1 0 0 from rfl, hm]; rfl
      have h01 : (matV ^ m) 0 1 = 0 := by rw [show (matV ^ m) 0 1 = (matV ^ m).1 0 1 from rfl, hm]; rfl
      have h10 : (matV ^ m) 1 0 = 4 * m := by rw [show (matV ^ m) 1 0 = (matV ^ m).1 1 0 from rfl, hm]; rfl
      have h11 : (matV ^ m) 1 1 = 1 := by rw [show (matV ^ m) 1 1 = (matV ^ m).1 1 1 from rfl, hm]; rfl
      rw [h00, h01, h10, h11]; push_cast; simp
    rw [hact]
    exact thetaZero_V_pow_aux m τ
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro n τ
    have hn := matT_zpow n
    have h00 : (ModularGroup.T ^ n) 0 0 = 1 := by rw [show (ModularGroup.T ^ n) 0 0 = (ModularGroup.T ^ n).1 0 0 from rfl, hn]; rfl
    have h01 : (ModularGroup.T ^ n) 0 1 = n := by rw [show (ModularGroup.T ^ n) 0 1 = (ModularGroup.T ^ n).1 0 1 from rfl, hn]; rfl
    have h10 : (ModularGroup.T ^ n) 1 0 = 0 := by rw [show (ModularGroup.T ^ n) 1 0 = (ModularGroup.T ^ n).1 1 0 from rfl, hn]; rfl
    have h11 : (ModularGroup.T ^ n) 1 1 = 1 := by rw [show (ModularGroup.T ^ n) 1 1 = (ModularGroup.T ^ n).1 1 1 from rfl, hn]; rfl
    have hact : (((ModularGroup.T ^ n) • τ : ℍ) : ℂ) = (τ : ℂ) + (n : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, h00, h01, h10, h11]; push_cast; simp
    have hnu : nuTheta (ModularGroup.T ^ n) = 1 := by
      unfold nuTheta epsD extJacobiSym
      rw [h10, h11]; norm_num
    have hs1 : sqrtBranch (1 : ℂ) = 1 :=
      MockTheta.LerchSums.sqrtBranch_eq_of_sq (by norm_num) (by norm_num)
    rw [hact, hnu, h10, h11]; push_cast; simp only [zero_mul, zero_add, hs1, one_mul]
    clear h00 h01 h10 h11 hact hnu hs1 hn
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h : (τ : ℂ) + (((k : ℤ) + 1 : ℤ) : ℂ) = ((τ : ℂ) + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
      rw [h, thetaZero, thetaZero_add_one_aux]; exact ih
    | pred k ih =>
      have h1 := thetaZero_add_one_aux ((τ : ℂ) - (k : ℂ) - 1)
      have h2 : (τ : ℂ) - (k : ℂ) - 1 + 1 = (τ : ℂ) - (k : ℂ) := by ring
      rw [h2] at h1
      have h3 : (τ : ℂ) + ((-(k : ℤ) - 1 : ℤ) : ℂ) = (τ : ℂ) - (k : ℂ) - 1 := by push_cast; ring
      have h4 : (τ : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) = (τ : ℂ) - (k : ℂ) := by push_cast; ring
      rw [h3, thetaZero, ← h1, ← h4]; exact ih
  · intro m τ
    have hm := matV_zpow m
    have h10 : (matV ^ m) 1 0 = 4 * m := by rw [show (matV ^ m) 1 0 = (matV ^ m).1 1 0 from rfl, hm]; rfl
    have h11 : (matV ^ m) 1 1 = 1 := by rw [show (matV ^ m) 1 1 = (matV ^ m).1 1 1 from rfl, hm]; rfl
    have hnu : nuTheta (matV ^ m) = 1 := by
      unfold nuTheta epsD extJacobiSym
      rw [h10, h11]; norm_num
    rw [hnu, one_mul, h10, h11]; push_cast
    exact h3 m τ

private lemma epsD_neg_pos {δ : ℕ} (hδ : Odd δ) :
    (epsD (-(δ : ℤ)))⁻¹ = -I * epsD (δ : ℤ) := by
  unfold epsD
  obtain ⟨k, rfl⟩ := hδ
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-((2 * (m + m) + 1 : ℕ) : ℤ)) % 4 ≠ 1 := by omega
    have h2 : ((2 * (m + m) + 1 : ℕ) : ℤ) % 4 = 1 := by omega
    rw [if_neg h1, if_pos h2]; simp
  · have h1 : (-((2 * (2 * m + 1) + 1 : ℕ) : ℤ)) % 4 = 1 := by omega
    have h2 : ((2 * (2 * m + 1) + 1 : ℕ) : ℤ) % 4 ≠ 1 := by omega
    rw [if_pos h1, if_neg h2]; simp

private lemma epsD_sq_pos {δ : ℕ} (hδ : Odd δ) :
    epsD (δ : ℤ) ^ 2 = (jacobiSym (-1) δ : ℂ) := by
  rw [(jacobi_basic.2.2.2.2.2 δ hδ).1]
  unfold epsD
  obtain ⟨k, rfl⟩ := hδ
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : ((2 * (m + m) + 1 : ℕ) : ℤ) % 4 = 1 := by omega
    have h2 : (2 * (m + m) + 1 - 1) / 2 = 2 * m := by omega
    rw [if_pos h1, h2, pow_mul]; norm_num
  · have h1 : ((2 * (2 * m + 1) + 1 : ℕ) : ℤ) % 4 ≠ 1 := by omega
    have h2 : (2 * (2 * m + 1) + 1 - 1) / 2 = 2 * m + 1 := by omega
    rw [if_neg h1, h2, I_sq, pow_succ, pow_mul]; norm_num

/-- **Lemma 11.6.7** (`p13:lem:Per`). Periodicity in `d`: if `4 ∣ c`, `c ≠ 0`, `d, d'` are odd
and coprime to `c` with `d ≡ d' (mod |c|)`, then `ε_d⁻¹ (c / d) = ε_{d'}⁻¹ (c / d')`. -/
theorem nu_theta_periodic {c d d' : ℤ} (hc4 : (4 : ℤ) ∣ c) (hc0 : c ≠ 0)
    (hd : Odd d) (hd' : Odd d') (hcd : Int.gcd c d = 1) (hcd' : Int.gcd c d' = 1)
    (hcong : (c.natAbs : ℤ) ∣ (d - d')) :
    (epsD d)⁻¹ * (extJacobiSym c d : ℂ) = (epsD d')⁻¹ * (extJacobiSym c d' : ℂ) := by
  -- Factor `|c| = 4 * 2^s * m` with `m` odd
  have h4abs : 4 ∣ c.natAbs := Int.natCast_dvd.mp hc4
  obtain ⟨c4, hc4_eq⟩ := h4abs
  have hc4_ne : c4 ≠ 0 := fun h0 ↦ hc0 (Int.natAbs_eq_zero.mp (by rw [hc4_eq, h0, mul_zero]))
  let s : ℕ := c4.factorization 2
  let m : ℕ := c4 / 2 ^ s
  have h2s_dvd : 2 ^ s ∣ c4 := Nat.ordProj_dvd c4 2
  have hc4_fac : c4 = 2 ^ s * m := (Nat.mul_div_cancel' h2s_dvd).symm
  have hm_odd : Odd m := by
    refine Nat.odd_iff.mpr ?_
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2s1 : 2 ^ (s + 1) ∣ c4 := by
      obtain ⟨k, hk⟩ := h2m
      refine ⟨k, ?_⟩
      rw [hc4_fac, hk, pow_succ]; ring
    have hle : s + 1 ≤ c4.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hc4_ne).mp h2s1
    omega
  have hcabs_eq : c.natAbs = 4 * 2 ^ s * m := by rw [hc4_eq, hc4_fac]; ring
  let sc : ℤ := if 0 ≤ c then 1 else -1
  have hc_eq : c = sc * 4 * (2 : ℤ) ^ s * (m : ℤ) := by
    have habs : (c.natAbs : ℤ) = 4 * (2 : ℤ) ^ s * (m : ℤ) := by exact_mod_cast hcabs_eq
    by_cases hcp : 0 ≤ c
    · simp only [sc, if_pos hcp, one_mul]
      rw [← Int.natAbs_of_nonneg hcp, habs]
    · simp only [sc, if_neg hcp]
      have hneg : (c.natAbs : ℤ) = -c := by omega
      linarith
  have hcsym : ∀ (δ : ℕ), Odd δ → Nat.Coprime m δ →
      jacobiSym c δ =
        jacobiSym sc δ * jacobiSym 2 δ ^ s *
          jacobiSym (δ : ℤ) m * (-1 : ℤ) ^ (((m - 1) / 2) * ((δ - 1) / 2)) := by
    intro δ hδ hcop
    rw [hc_eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
    have h4 : jacobiSym 4 δ = 1 := by
      rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left]
      have h2cop : Int.gcd (2 : ℤ) δ = 1 := by
        have : Nat.Coprime 2 δ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
          obtain ⟨k, rfl⟩ := hδ; omega)
        exact this
      rcases jacobiSym.eq_one_or_neg_one h2cop with h | h <;> rw [h] <;> norm_num
    have hpow : jacobiSym ((2 : ℤ) ^ s) δ = jacobiSym 2 δ ^ s := by
      induction s with
      | zero => simp
      | succ k ih => rw [pow_succ, jacobiSym.mul_left, ih, pow_succ]
    rw [h4, mul_one, hpow, jacobi_reciprocity hm_odd hδ hcop]
    ring
  -- Claim 1: positive `δ₁ ≡ δ₂ (mod |c|)` ⇒ `jacobiSym c δ₁ = jacobiSym c δ₂` and `epsD δ₁ = epsD δ₂`
  have hclaim1 : ∀ {δ₁ δ₂ : ℕ}, Odd δ₁ → Odd δ₂ → Nat.Coprime m δ₁ → Nat.Coprime m δ₂ →
      (c.natAbs : ℤ) ∣ ((δ₁ : ℤ) - (δ₂ : ℤ)) →
      jacobiSym c δ₁ = jacobiSym c δ₂ ∧ epsD (δ₁ : ℤ) = epsD (δ₂ : ℤ) := by
    intro δ₁ δ₂ hδ₁ hδ₂ hcop₁ hcop₂ hdiv
    have h4div : (4 : ℤ) ∣ ((δ₁ : ℤ) - (δ₂ : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hcabs_eq]; exact ⟨2 ^ s * m, by ring⟩)) hdiv
    have hmod4 : (δ₁ : ℤ) % 4 = (δ₂ : ℤ) % 4 := by
      obtain ⟨k, hk⟩ := h4div; omega
    have heps : epsD (δ₁ : ℤ) = epsD (δ₂ : ℤ) := by unfold epsD; rw [hmod4]
    have hsc : jacobiSym sc δ₁ = jacobiSym sc δ₂ := by
      by_cases hcp : 0 ≤ c
      · simp [sc, hcp]
      · simp only [sc, if_neg hcp]
        rw [(jacobi_basic.2.2.2.2.2 δ₁ hδ₁).1, (jacobi_basic.2.2.2.2.2 δ₂ hδ₂).1]
        obtain ⟨k₁, rfl⟩ := hδ₁; obtain ⟨k₂, rfl⟩ := hδ₂
        have he1 : (2 * k₁ + 1 - 1) / 2 = k₁ := by omega
        have he2 : (2 * k₂ + 1 - 1) / 2 = k₂ := by omega
        rw [he1, he2]
        rcases Nat.even_or_odd k₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · have : Even k₂ := Nat.even_iff.mpr (by omega)
          obtain ⟨b, rfl⟩ := this
          rw [show a + a = 2 * a by ring, show b + b = 2 * b by ring, pow_mul, pow_mul]; norm_num
        · have : Odd k₂ := Nat.odd_iff.mpr (by omega)
          obtain ⟨b, rfl⟩ := this
          rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
    have h2pow : jacobiSym 2 δ₁ ^ s = jacobiSym 2 δ₂ ^ s := by
      rcases eq_or_ne s 0 with hs0 | hs0
      · rw [hs0]; simp
      · have h8dvd : (8 : ℤ) ∣ (c.natAbs : ℤ) := by
          obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs0
          refine ⟨(2 ^ s' * m : ℕ), ?_⟩
          exact_mod_cast (by rw [hcabs_eq, hs', pow_succ]; ring : c.natAbs = 8 * (2 ^ s' * m))
        have h8div : (8 : ℤ) ∣ ((δ₁ : ℤ) - (δ₂ : ℤ)) := dvd_trans h8dvd hdiv
        have hmod8 : (δ₁ : ℤ) % 8 = (δ₂ : ℤ) % 8 := by obtain ⟨k, hk⟩ := h8div; omega
        rw [jacobiSym.at_two hδ₁, jacobiSym.at_two hδ₂,
          ← Int.cast_natCast (R := ZMod 8) δ₁, ← Int.cast_natCast (R := ZMod 8) δ₂,
          ZMod.χ₈_int_eq_if_mod_eight, ZMod.χ₈_int_eq_if_mod_eight]
        have hmod2 : (δ₁ : ℤ) % 2 = (δ₂ : ℤ) % 2 := by omega
        rw [hmod2, hmod8]
    have hmdiv : (m : ℤ) ∣ ((δ₁ : ℤ) - (δ₂ : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hcabs_eq]; exact ⟨4 * 2 ^ s, by ring⟩)) hdiv
    have hdm : jacobiSym (δ₁ : ℤ) m = jacobiSym (δ₂ : ℤ) m :=
      jacobi_basic.2.2.1 (δ₁ : ℤ) (δ₂ : ℤ) m hm_odd (Int.modEq_iff_dvd.mpr (by
        obtain ⟨k, hk⟩ := hmdiv; exact ⟨-k, by linarith⟩))
    have hsign : (-1 : ℤ) ^ (((m - 1) / 2) * ((δ₁ - 1) / 2)) =
        (-1 : ℤ) ^ (((m - 1) / 2) * ((δ₂ - 1) / 2)) := by
      have h1 : (-1 : ℤ) ^ ((δ₁ - 1) / 2) = (-1 : ℤ) ^ ((δ₂ - 1) / 2) := by
        rw [← (jacobi_basic.2.2.2.2.2 δ₁ hδ₁).1, ← (jacobi_basic.2.2.2.2.2 δ₂ hδ₂).1,
          jacobiSym.at_neg_one hδ₁, jacobiSym.at_neg_one hδ₂,
          ← Int.cast_natCast (R := ZMod 4) δ₁, ← Int.cast_natCast (R := ZMod 4) δ₂,
          ZMod.χ₄_int_eq_if_mod_four, ZMod.χ₄_int_eq_if_mod_four]
        have hmod2 : (δ₁ : ℤ) % 2 = (δ₂ : ℤ) % 2 := by omega
        rw [hmod2, hmod4]
      rw [mul_comm ((m - 1) / 2) ((δ₁ - 1) / 2), mul_comm ((m - 1) / 2) ((δ₂ - 1) / 2),
        pow_mul, pow_mul, h1]
    refine ⟨?_, heps⟩
    rw [hcsym δ₁ hδ₁ hcop₁, hcsym δ₂ hδ₂ hcop₂, hsc, h2pow, hdm, hsign]
  -- Claim 2: positive `δ₁, δ₂` with `|c| ∣ δ₁ + δ₂` ⇒ `jacobiSym c δ₂ = sc * jacobiSym c δ₁` and `epsD δ₂⁻¹ = -I * epsD δ₁`
  have hclaim2 : ∀ {δ₁ δ₂ : ℕ}, Odd δ₁ → Odd δ₂ → Nat.Coprime m δ₁ → Nat.Coprime m δ₂ →
      (c.natAbs : ℤ) ∣ ((δ₁ : ℤ) + (δ₂ : ℤ)) →
      jacobiSym c δ₂ = sc * jacobiSym c δ₁ ∧ (epsD (δ₂ : ℤ))⁻¹ = -I * epsD (δ₁ : ℤ) := by
    intro δ₁ δ₂ hδ₁ hδ₂ hcop₁ hcop₂ hdiv
    have h4div : (4 : ℤ) ∣ ((δ₁ : ℤ) + (δ₂ : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hcabs_eq]; exact ⟨2 ^ s * m, by ring⟩)) hdiv
    have heps : (epsD (δ₂ : ℤ))⁻¹ = -I * epsD (δ₁ : ℤ) := by
      have hmod4 : ((δ₂ : ℤ) % 4 = 1 ↔ (δ₁ : ℤ) % 4 = 3) := by
        obtain ⟨k, hk⟩ := h4div
        obtain ⟨a, rfl⟩ := hδ₁; obtain ⟨b, rfl⟩ := hδ₂; omega
      unfold epsD
      obtain ⟨a, ha⟩ := hδ₁
      by_cases h1 : (δ₁ : ℤ) % 4 = 1
      · have h2 : (δ₂ : ℤ) % 4 ≠ 1 := by omega
        rw [if_pos h1, if_neg h2]; simp
      · have h3 : (δ₁ : ℤ) % 4 = 3 := by omega
        have h2 : (δ₂ : ℤ) % 4 = 1 := hmod4.mpr h3
        rw [if_neg h1, if_pos h2]; simp
    have h2pow : jacobiSym 2 δ₂ ^ s = jacobiSym 2 δ₁ ^ s := by
      rcases eq_or_ne s 0 with hs0 | hs0
      · rw [hs0]; simp
      · have h8dvd : (8 : ℤ) ∣ (c.natAbs : ℤ) := by
          obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs0
          refine ⟨(2 ^ s' * m : ℕ), ?_⟩
          exact_mod_cast (by rw [hcabs_eq, hs', pow_succ]; ring : c.natAbs = 8 * (2 ^ s' * m))
        have h8div : (8 : ℤ) ∣ ((δ₁ : ℤ) + (δ₂ : ℤ)) := dvd_trans h8dvd hdiv
        rw [jacobiSym.at_two hδ₂, jacobiSym.at_two hδ₁,
          ← Int.cast_natCast (R := ZMod 8) δ₂, ← Int.cast_natCast (R := ZMod 8) δ₁,
          ZMod.χ₈_int_eq_if_mod_eight, ZMod.χ₈_int_eq_if_mod_eight]
        obtain ⟨k, hk⟩ := h8div
        have h1 : (δ₁ : ℤ) % 2 ≠ 0 := by obtain ⟨a, rfl⟩ := hδ₁; omega
        have h2 : (δ₂ : ℤ) % 2 ≠ 0 := by obtain ⟨a, rfl⟩ := hδ₂; omega
        have h8iff : ((δ₂ : ℤ) % 8 = 1 ∨ (δ₂ : ℤ) % 8 = 7) ↔ ((δ₁ : ℤ) % 8 = 1 ∨ (δ₁ : ℤ) % 8 = 7) := by
          omega
        rw [if_neg h2, if_neg h1]; simp [h8iff]
    have hmdiv : (m : ℤ) ∣ ((δ₁ : ℤ) + (δ₂ : ℤ)) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hcabs_eq]; exact ⟨4 * 2 ^ s, by ring⟩)) hdiv
    have hdm : jacobiSym (δ₂ : ℤ) m = (-1 : ℤ) ^ ((m - 1) / 2) * jacobiSym (δ₁ : ℤ) m := by
      have hmod : (δ₂ : ℤ) ≡ -(δ₁ : ℤ) [ZMOD (m : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by obtain ⟨k, hk⟩ := hmdiv; exact ⟨-k, by linarith⟩)
      rw [jacobi_basic.2.2.1 (δ₂ : ℤ) (-(δ₁ : ℤ)) m hm_odd hmod,
        show -(δ₁ : ℤ) = (-1) * (δ₁ : ℤ) by ring, jacobiSym.mul_left,
        (jacobi_basic.2.2.2.2.2 m hm_odd).1]
    have hpar_neg : (-1 : ℤ) ^ ((δ₂ - 1) / 2) = -((-1 : ℤ) ^ ((δ₁ - 1) / 2)) := by
      obtain ⟨k, hk⟩ := h4div
      obtain ⟨a, rfl⟩ := hδ₁; obtain ⟨b, rfl⟩ := hδ₂
      have he1 : (2 * a + 1 - 1) / 2 = a := by omega
      have he2 : (2 * b + 1 - 1) / 2 = b := by omega
      rw [he1, he2]
      have hodd_ab : Odd (a + b) := by
        refine Nat.odd_iff.mpr ?_; omega
      rcases Nat.even_or_odd a with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have hb : Odd b := Nat.odd_iff.mpr (by obtain ⟨t, ht⟩ := hodd_ab; omega)
        obtain ⟨y, rfl⟩ := hb
        rw [show x + x = 2 * x by ring, pow_succ, pow_mul, pow_mul]; norm_num
      · have hb : Even b := Nat.even_iff.mpr (by obtain ⟨t, ht⟩ := hodd_ab; omega)
        obtain ⟨y, rfl⟩ := hb
        rw [show y + y = 2 * y by ring, pow_succ, pow_mul, pow_mul]; norm_num
    have hsign_prod : jacobiSym (δ₂ : ℤ) m * (-1 : ℤ) ^ (((m - 1) / 2) * ((δ₂ - 1) / 2)) =
        jacobiSym (δ₁ : ℤ) m * (-1 : ℤ) ^ (((m - 1) / 2) * ((δ₁ - 1) / 2)) := by
      rw [hdm, mul_comm ((m - 1) / 2) ((δ₂ - 1) / 2), pow_mul, hpar_neg,
        show -((-1 : ℤ) ^ ((δ₁ - 1) / 2)) = (-1) * ((-1 : ℤ) ^ ((δ₁ - 1) / 2)) by ring,
        mul_pow, mul_comm ((m - 1) / 2) ((δ₁ - 1) / 2), pow_mul]
      have hsq : (-1 : ℤ) ^ ((m - 1) / 2) * (-1 : ℤ) ^ ((m - 1) / 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination (jacobiSym (↑δ₁) m * ((-1 : ℤ) ^ ((δ₁ - 1) / 2)) ^ ((m - 1) / 2)) * hsq
    have hsc : jacobiSym sc δ₂ = sc * jacobiSym sc δ₁ := by
      by_cases hcp : 0 ≤ c
      · simp [sc, hcp]
      · simp only [sc, if_neg hcp]
        rw [(jacobi_basic.2.2.2.2.2 δ₂ hδ₂).1, (jacobi_basic.2.2.2.2.2 δ₁ hδ₁).1, hpar_neg]
        ring
    refine ⟨?_, heps⟩
    rw [hcsym δ₂ hδ₂ hcop₂, hcsym δ₁ hδ₁ hcop₁, hsc, h2pow]
    calc
      sc * jacobiSym sc δ₁ * jacobiSym 2 δ₁ ^ s * jacobiSym (↑δ₂) m *
          (-1) ^ ((m - 1) / 2 * ((δ₂ - 1) / 2))
          = sc * jacobiSym sc δ₁ * jacobiSym 2 δ₁ ^ s *
              (jacobiSym (↑δ₂) m * (-1) ^ ((m - 1) / 2 * ((δ₂ - 1) / 2))) := by ring
      _ = sc * jacobiSym sc δ₁ * jacobiSym 2 δ₁ ^ s *
              (jacobiSym (↑δ₁) m * (-1) ^ ((m - 1) / 2 * ((δ₁ - 1) / 2))) := by rw [hsign_prod]
      _ = _ := by ring
  -- Helper: `m` is coprime to `d.natAbs` and `d'.natAbs`, and `d.natAbs`, `d'.natAbs` are odd
  have hd_odd_nat : Odd d.natAbs := by
    obtain ⟨k, rfl⟩ := hd
    exact Nat.odd_iff.mpr (by omega)
  have hd'_odd_nat : Odd d'.natAbs := by
    obtain ⟨k, rfl⟩ := hd'
    exact Nat.odd_iff.mpr (by omega)
  have hm_dvd_c : m ∣ c.natAbs := by rw [hcabs_eq]; exact ⟨4 * 2 ^ s, by ring⟩
  have hcop_d : Nat.Coprime m d.natAbs :=
    Nat.Coprime.coprime_dvd_left hm_dvd_c hcd
  have hcop_d' : Nat.Coprime m d'.natAbs :=
    Nat.Coprime.coprime_dvd_left hm_dvd_c hcd'
  -- Express `extJacobiSym c x` for `x > 0` and `x < 0`
  have hext_pos : ∀ x : ℤ, 0 < x → extJacobiSym c x = jacobiSym c x.natAbs := fun x hx ↦ by
    unfold extJacobiSym; rw [if_neg (by omega)]
  have hext_neg : ∀ x : ℤ, x < 0 → extJacobiSym c x = sc * jacobiSym c x.natAbs := fun x hx ↦ by
    unfold extJacobiSym
    by_cases hcp : 0 ≤ c
    · simp [sc, hcp, show ¬(c < 0 ∧ x < 0) by omega]
    · simp [sc, hcp, show c < 0 ∧ x < 0 by omega]
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0] at hd; exact (Int.not_odd_zero) hd
  have hd'0 : d' ≠ 0 := fun h0 ↦ by rw [h0] at hd'; exact (Int.not_odd_zero) hd'
  rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos <;> rcases lt_or_gt_of_ne hd'0 with hd'_neg | hd'_pos
  · -- Both negative
    have hdiv : (c.natAbs : ℤ) ∣ ((d.natAbs : ℤ) - (d'.natAbs : ℤ)) := by
      have : (d.natAbs : ℤ) - (d'.natAbs : ℤ) = -(d - d') := by omega
      rw [this]; exact dvd_neg.mpr hcong
    obtain ⟨hj, he⟩ := hclaim1 hd_odd_nat hd'_odd_nat hcop_d hcop_d' hdiv
    have hd_eq : d = -(d.natAbs : ℤ) := by omega
    have hd'_eq : d' = -(d'.natAbs : ℤ) := by omega
    rw [hext_neg d hd_neg, hext_neg d' hd'_neg, hj, hd_eq, hd'_eq,
      epsD_neg_pos hd_odd_nat, epsD_neg_pos hd'_odd_nat, he]
  · -- `d < 0 < d'`
    have hdiv : (c.natAbs : ℤ) ∣ ((d.natAbs : ℤ) + (d'.natAbs : ℤ)) := by
      have : (d.natAbs : ℤ) + (d'.natAbs : ℤ) = -(d - d') := by omega
      rw [this]; exact dvd_neg.mpr hcong
    obtain ⟨hj, he⟩ := hclaim2 hd_odd_nat hd'_odd_nat hcop_d hcop_d' hdiv
    have hd_eq : d = -(d.natAbs : ℤ) := by omega
    have hd'_eq : d' = (d'.natAbs : ℤ) := by omega
    rw [hext_neg d hd_neg, hext_pos d' hd'_pos, hj, hd_eq, hd'_eq,
      epsD_neg_pos hd_odd_nat, he]
  · -- `d' < 0 < d`
    have hdiv : (c.natAbs : ℤ) ∣ ((d'.natAbs : ℤ) + (d.natAbs : ℤ)) := by
      have : (d'.natAbs : ℤ) + (d.natAbs : ℤ) = d - d' := by omega
      rw [this]; exact hcong
    obtain ⟨hj, he⟩ := hclaim2 hd'_odd_nat hd_odd_nat hcop_d' hcop_d hdiv
    have hd_eq : d = (d.natAbs : ℤ) := by omega
    have hd'_eq : d' = -(d'.natAbs : ℤ) := by omega
    rw [hext_pos d hd_pos, hext_neg d' hd'_neg, hj, hd_eq, hd'_eq,
      epsD_neg_pos hd'_odd_nat, he]
  · -- Both positive
    have hdiv : (c.natAbs : ℤ) ∣ ((d.natAbs : ℤ) - (d'.natAbs : ℤ)) := by
      have : (d.natAbs : ℤ) - (d'.natAbs : ℤ) = d - d' := by omega
      rw [this]; exact hcong
    obtain ⟨hj, he⟩ := hclaim1 hd_odd_nat hd'_odd_nat hcop_d hcop_d' hdiv
    have hd_eq : d = (d.natAbs : ℤ) := by omega
    have hd'_eq : d' = (d'.natAbs : ℤ) := by omega
    rw [hext_pos d hd_pos, hext_pos d' hd'_pos, hj, hd_eq, hd'_eq, he]

private lemma gamma0_four_odd_d {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 1 1) := by
  have hc4 : (4 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  refine Int.odd_iff.mpr ?_
  by_contra h
  have h2d : (2 : ℤ) ∣ γ 1 1 := Int.dvd_of_emod_eq_zero (by omega)
  have h2c : (2 : ℤ) ∣ γ 1 0 := dvd_trans ⟨2, rfl⟩ hc4
  have h21 : (2 : ℤ) ∣ (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) :=
    dvd_sub (dvd_mul_of_dvd_right h2d _) (dvd_mul_of_dvd_right h2c _)
  rw [hdet] at h21
  obtain ⟨k, hk⟩ := h21; omega

/-- **Lemma 11.6.8** (`p13:lem:minusI`). For `γ ∈ Γ₀(4)` with `d > 0`, `P(γ) ↔ P(-γ)`. -/
theorem theta_neg_gamma {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (hd : 0 < γ 1 1) :
    thetaLawProp γ ↔ thetaLawProp (-γ) := by
  have hc4 : (4 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have hd_odd : Odd (γ 1 1).natAbs := by
    obtain ⟨k, hk⟩ := gamma0_four_odd_d hγ
    exact Nat.odd_iff.mpr (by omega)
  have hd_eq : (γ 1 1 : ℤ) = ((γ 1 1).natAbs : ℤ) := by omega
  have hneg_act : ∀ τ : ℍ, ((-γ) • τ : ℍ) = γ • τ := fun τ ↦ by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg]
    have hnum : -((algebraMap ℤ ℝ (γ 0 0) : ℝ) : ℂ) * (τ : ℂ) +
        -((algebraMap ℤ ℝ (γ 0 1) : ℝ) : ℂ) =
        -(((algebraMap ℤ ℝ (γ 0 0) : ℝ) : ℂ) * (τ : ℂ) +
          ((algebraMap ℤ ℝ (γ 0 1) : ℝ) : ℂ)) := by ring
    have hden' : -((algebraMap ℤ ℝ (γ 1 0) : ℝ) : ℂ) * (τ : ℂ) +
        -((algebraMap ℤ ℝ (γ 1 1) : ℝ) : ℂ) =
        -(((algebraMap ℤ ℝ (γ 1 0) : ℝ) : ℂ) * (τ : ℂ) +
          ((algebraMap ℤ ℝ (γ 1 1) : ℝ) : ℂ)) := by ring
    rw [hnum, hden', neg_div_neg_eq]
  -- Main identity: `nuTheta (-γ) * sqrtBranch (-(c τ + d)) = nuTheta γ * sqrtBranch (c τ + d)`
  have hfactor : ∀ τ : ℍ,
      nuTheta (-γ) * sqrtBranch (((-γ) 1 0 : ℂ) * (τ : ℂ) + ((-γ) 1 1 : ℂ)) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
    intro τ
    have hw_neg : ((-γ) 1 0 : ℂ) * (τ : ℂ) + ((-γ) 1 1 : ℂ) =
        -((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]; ring
    rw [hw_neg]
    set w : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    have hnu_rel : nuTheta (-γ) =
        (if 0 < γ 1 0 then I else -I) * nuTheta γ := by
      unfold nuTheta extJacobiSym
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.natAbs_neg]
      have hnd : -γ 1 1 < 0 := by omega
      have hnd_not : ¬(γ 1 0 < 0 ∧ γ 1 1 < 0) := by omega
      rw [if_neg hnd_not]
      have hneg_sym : jacobiSym (-γ 1 0) (γ 1 1).natAbs =
          jacobiSym (-1) (γ 1 1).natAbs * jacobiSym (γ 1 0) (γ 1 1).natAbs := by
        rw [show -γ 1 0 = (-1) * γ 1 0 by ring, jacobiSym.mul_left]
      have heps_ne : epsD (γ 1 1) ≠ 0 := by
        unfold epsD; split_ifs <;> [exact one_ne_zero; exact I_ne_zero]
      have heps_neg : (epsD (-γ 1 1))⁻¹ = -I * epsD (γ 1 1) := by
        rw [hd_eq]; exact epsD_neg_pos hd_odd
      have heps_sq : epsD (γ 1 1) ^ 2 = (jacobiSym (-1) (γ 1 1).natAbs : ℂ) := by
        rw [hd_eq]; exact epsD_sq_pos hd_odd
      have hprod : -I * epsD (γ 1 1) * (jacobiSym (-1) (γ 1 1).natAbs : ℂ) =
          -I * (epsD (γ 1 1))⁻¹ := by
        rw [← heps_sq]
        have hsq_eq : (epsD (γ 1 1) : ℂ) ^ 2 * (epsD (γ 1 1) ^ 2) = 1 := by
          rw [heps_sq]
          have : jacobiSym (-1) (γ 1 1).natAbs = 1 ∨ jacobiSym (-1) (γ 1 1).natAbs = -1 := by
            rw [(jacobi_basic.2.2.2.2.2 _ hd_odd).1]
            rcases Nat.even_or_odd (((γ 1 1).natAbs - 1) / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
            · left; rw [hk, show k + k = 2 * k by ring, pow_mul]; norm_num
            · right; rw [hk, pow_succ, pow_mul]; norm_num
          rcases this with h | h <;> rw [h] <;> norm_num
        field_simp [heps_ne]
        calc
          -(epsD (γ 1 1) ^ 4) = -(epsD (γ 1 1) ^ 2 * epsD (γ 1 1) ^ 2) := by ring
          _ = -1 := by rw [hsq_eq]
      rw [heps_neg]
      by_cases hcpos : 0 < γ 1 0
      · rw [if_pos ⟨by omega, hnd⟩, if_pos hcpos, hneg_sym]
        push_cast
        calc
          -I * epsD (γ 1 1) * -((jacobiSym (-1) (γ 1 1).natAbs : ℂ) * (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ))
              = -(-I * epsD (γ 1 1) * (jacobiSym (-1) (γ 1 1).natAbs : ℂ)) *
                  (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ) := by ring
          _ = -(-I * (epsD (γ 1 1))⁻¹) * (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ) := by rw [hprod]
          _ = _ := by ring
      · rw [if_neg (by omega), if_neg hcpos, hneg_sym]
        push_cast
        calc
          -I * epsD (γ 1 1) * ((jacobiSym (-1) (γ 1 1).natAbs : ℂ) * (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ))
              = (-I * epsD (γ 1 1) * (jacobiSym (-1) (γ 1 1).natAbs : ℂ)) *
                  (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ) := by ring
          _ = (-I * (epsD (γ 1 1))⁻¹) * (jacobiSym (γ 1 0) (γ 1 1).natAbs : ℂ) := by rw [hprod]
          _ = _ := by ring
    rw [hnu_rel, mul_comm (if 0 < γ 1 0 then I else -I), mul_assoc]
    congr 1
    by_cases hcpos : 0 < γ 1 0
    · rw [if_pos hcpos]
      have hw_im : 0 < w.im := by
        have : w.im = (γ 1 0 : ℝ) * τ.im := by simp [w]
        rw [this]; exact mul_pos (Int.cast_pos.mpr hcpos) τ.im_pos
      have hs_im : 0 < (sqrtBranch w).im := (MockTheta.LerchSums.sqrtBranch_re_im_pos ⟨w, hw_im⟩).2
      have hsq : sqrtBranch (-w) = -I * sqrtBranch w := by
        apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
        · simp [hs_im]
        · calc
            (-I * sqrtBranch w) ^ 2 = (I ^ 2) * (sqrtBranch w ^ 2) := by ring
            _ = -w := by rw [I_sq, MockTheta.LerchSums.sqrtBranch_sq]; ring
      rw [hsq, ← mul_assoc, show I * -I = 1 by linear_combination -I_sq, one_mul]
    · rw [if_neg hcpos]
      rcases lt_or_eq_of_le (not_lt.mp hcpos) with hcneg | hc0
      · have hnw_im : 0 < (-w).im := by
          have : (-w).im = -(γ 1 0 : ℝ) * τ.im := by simp [w]
          rw [this]; exact mul_pos (by exact_mod_cast (by omega : 0 < -γ 1 0)) τ.im_pos
        have hs_im : (sqrtBranch w).im < 0 := by
          have h1 : (sqrtBranch w).re * (sqrtBranch w).im < 0 := by
            have hsq := congrArg Complex.im (MockTheta.LerchSums.sqrtBranch_sq w)
            rw [sq, Complex.mul_im] at hsq
            have hw_im : w.im < 0 := by
              have : w.im = (γ 1 0 : ℝ) * τ.im := by simp [w]
              rw [this]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcneg) τ.im_pos
            linarith
          have hr_pos : 0 < (sqrtBranch w).re := by
            have hne : w ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
            rw [MockTheta.LerchSums.sqrtBranch_eq_exp hne, Complex.exp_re]
            have harg := Complex.arg_mem_Ioc w
            have hlt : w.arg < 0 := Complex.arg_neg_iff.mpr (by
              have : w.im = (γ 1 0 : ℝ) * τ.im := by simp [w]
              rw [this]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcneg) τ.im_pos)
            have h1 : (Complex.log w / 2).im = w.arg / 2 := by simp [Complex.log_im]
            rw [h1]
            exact mul_pos (Real.exp_pos _)
              (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [hlt, Real.pi_pos]⟩)
          nlinarith
        have hsq : sqrtBranch (-w) = I * sqrtBranch w := by
          apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
          · simp; linarith
          · calc
              (I * sqrtBranch w) ^ 2 = (I ^ 2) * (sqrtBranch w ^ 2) := by ring
              _ = -w := by rw [I_sq, MockTheta.LerchSums.sqrtBranch_sq]; ring
        rw [hsq, ← mul_assoc, show -I * I = 1 by linear_combination -I_sq, one_mul]
      · have hd1 : γ 1 1 = 1 := by
          rw [hc0, mul_zero, sub_zero] at hdet
          have h1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
          rcases h1 with h1 | h1 <;> nlinarith
        have hw1 : w = 1 := by simp [w, hc0, hd1]
        rw [hw1, MockTheta.LerchSums.sqrtBranch_neg_one,
          MockTheta.LerchSums.sqrtBranch_eq_of_sq (v := 1) (w := 1) (by norm_num) (by norm_num)]
        linear_combination -I_sq
  constructor <;> intro hP τ
  · rw [hneg_act τ, hfactor τ]; exact hP τ
  · rw [← hneg_act τ, ← hfactor τ]; exact hP τ

/-- **Lemma 11.6.9** (`p13:lem:moves`). Right moves: if `γ ∈ Γ₀(4)` satisfies `P(γ)`, then
(a) `P(γ T^k)` holds for all `k ∈ ℤ`, and (b) if `d > 0`, `P(γ V^m)` holds for all `m ∈ ℤ`. -/
theorem theta_right_moves {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (hP : thetaLawProp γ) :
    (∀ k : ℤ, thetaLawProp (γ * ModularGroup.T ^ k)) ∧
    (0 < γ 1 1 → ∀ m : ℤ, thetaLawProp (γ * matV ^ m)) := by
  have hc4 : (4 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  constructor
  · intro k τ
    have hk := matT_zpow k
    have hT00 : (ModularGroup.T ^ k) 0 0 = 1 := by rw [show (ModularGroup.T ^ k) 0 0 = (ModularGroup.T ^ k).1 0 0 from rfl, hk]; rfl
    have hT01 : (ModularGroup.T ^ k) 0 1 = k := by rw [show (ModularGroup.T ^ k) 0 1 = (ModularGroup.T ^ k).1 0 1 from rfl, hk]; rfl
    have hT10 : (ModularGroup.T ^ k) 1 0 = 0 := by rw [show (ModularGroup.T ^ k) 1 0 = (ModularGroup.T ^ k).1 1 0 from rfl, hk]; rfl
    have hT11 : (ModularGroup.T ^ k) 1 1 = 1 := by rw [show (ModularGroup.T ^ k) 1 1 = (ModularGroup.T ^ k).1 1 1 from rfl, hk]; rfl
    have hc_eq : (γ * ModularGroup.T ^ k) 1 0 = γ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hT00, hT10]
    have hd_eq : (γ * ModularGroup.T ^ k) 1 1 = γ 1 1 + k * γ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hT01, hT11]; ring
    have hact : ((ModularGroup.T ^ k • τ : ℍ) : ℂ) = (τ : ℂ) + (k : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, hT00, hT01, hT10, hT11]; push_cast; simp
    have hstep := hP (ModularGroup.T ^ k • τ)
    rw [← mul_smul] at hstep
    rw [hstep, hact]
    have hθT : thetaZero ((τ : ℂ) + (k : ℂ)) = thetaZero (τ : ℂ) := by
      have hTk := theta_T_W_V.2.2.2.1 k τ
      rw [hact] at hTk
      have hnu : nuTheta (ModularGroup.T ^ k) = 1 := by
        unfold nuTheta epsD extJacobiSym; rw [hT10, hT11]; norm_num
      have hs1 : sqrtBranch (1 : ℂ) = 1 :=
        MockTheta.LerchSums.sqrtBranch_eq_of_sq (by norm_num) (by norm_num)
      rw [hnu, hT10, hT11] at hTk
      simpa [hs1] using hTk
    have hlin : (γ 1 0 : ℂ) * ((τ : ℂ) + (k : ℂ)) + (γ 1 1 : ℂ) =
        ((γ * ModularGroup.T ^ k) 1 0 : ℂ) * (τ : ℂ) + ((γ * ModularGroup.T ^ k) 1 1 : ℂ) := by
      rw [hc_eq, hd_eq]; push_cast; ring
    have hnu_eq : nuTheta γ = nuTheta (γ * ModularGroup.T ^ k) := by
      unfold nuTheta
      rw [hc_eq, hd_eq]
      by_cases hc0 : γ 1 0 = 0
      · simp [hc0]
      · have hd_odd : Odd (γ 1 1) := gamma0_four_odd_d hγ
        have hd'_odd : Odd (γ 1 1 + k * γ 1 0) := by
          obtain ⟨q, hq⟩ := hc4
          obtain ⟨u, hu⟩ := hd_odd
          exact ⟨u + 2 * k * q, by linear_combination hu + k * hq⟩
        have hcd : Int.gcd (γ 1 0) (γ 1 1) = 1 := by
          have hdvd1 : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) :=
            dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
          rw [hdet] at hdvd1
          have hpos : 0 < Int.gcd (γ 1 0) (γ 1 1) :=
            Nat.pos_of_ne_zero fun h0 ↦ hc0 (Int.gcd_eq_zero_iff.mp h0).1
          have hle : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
          omega
        have hcd' : Int.gcd (γ 1 0) (γ 1 1 + k * γ 1 0) = 1 := by
          rw [Int.gcd_add_mul_right_right]
          exact hcd
        have hcong : ((γ 1 0).natAbs : ℤ) ∣ (γ 1 1 - (γ 1 1 + k * γ 1 0)) := by
          have : γ 1 1 - (γ 1 1 + k * γ 1 0) = -(k * γ 1 0) := by ring
          rw [this]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) k)
        exact nu_theta_periodic hc4 hc0 hd_odd hd'_odd hcd hcd' hcong
    rw [hθT, hlin, hnu_eq]
  · intro hd m τ
    have hm := matV_zpow m
    have hV00 : (matV ^ m) 0 0 = 1 := by rw [show (matV ^ m) 0 0 = (matV ^ m).1 0 0 from rfl, hm]; rfl
    have hV01 : (matV ^ m) 0 1 = 0 := by rw [show (matV ^ m) 0 1 = (matV ^ m).1 0 1 from rfl, hm]; rfl
    have hV10 : (matV ^ m) 1 0 = 4 * m := by rw [show (matV ^ m) 1 0 = (matV ^ m).1 1 0 from rfl, hm]; rfl
    have hV11 : (matV ^ m) 1 1 = 1 := by rw [show (matV ^ m) 1 1 = (matV ^ m).1 1 1 from rfl, hm]; rfl
    have hc_eq : (γ * matV ^ m) 1 0 = γ 1 0 + 4 * m * γ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hV00, hV10]; ring
    have hd_eq : (γ * matV ^ m) 1 1 = γ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hV01, hV11]
    have hstep := hP (matV ^ m • τ)
    rw [← mul_smul] at hstep
    rw [hstep, theta_T_W_V.2.2.1 m τ]
    -- Show the cocycle sign `ε` for `(γ, matV^m)` is `+1` by evaluating at small `I * t`
    obtain ⟨ε, hε, hcoc⟩ := MockTheta.LerchSums.sqrtUHP_cocycle_sign γ (matV ^ m)
    have hε1 : ε = 1 := by
      -- Pick `t > 0` small enough that `A.re > 0` and `B.re > 0` and `C.re > 0`
      set c' : ℤ := γ 1 0 + 4 * m * γ 1 1
      let t : ℝ := 1 / (2 * ((|c'| : ℝ) + 1) * (4 * (|m| : ℝ) + 1) + 1)
      have ht_pos : 0 < t := by positivity
      let τ0 : ℍ := ⟨I * (t : ℂ), by simp [ht_pos]⟩
      have h0 := hcoc τ0
      have hjV : ((matV ^ m) 1 0 : ℂ) * (τ0 : ℂ) + ((matV ^ m) 1 1 : ℂ) =
          1 + (4 * (m : ℂ) * (t : ℂ)) * I := by
        rw [hV10, hV11]; change _ = _; push_cast; ring
      have hjC : ((γ * matV ^ m) 1 0 : ℂ) * (τ0 : ℂ) + ((γ * matV ^ m) 1 1 : ℂ) =
          (γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I := by
        rw [hc_eq, hd_eq]; change _ = _; push_cast; ring
      have hjA_mul : ((γ 1 0 : ℂ) * ((matV ^ m • τ0 : ℍ) : ℂ) + (γ 1 1 : ℂ)) *
          (((matV ^ m) 1 0 : ℂ) * (τ0 : ℂ) + ((matV ^ m) 1 1 : ℂ)) =
          ((γ * matV ^ m) 1 0 : ℂ) * (τ0 : ℂ) + ((γ * matV ^ m) 1 1 : ℂ) :=
        MockTheta.LerchSums.j_cocycle γ (matV ^ m) τ0
      have hBre : 0 < (1 + (4 * (m : ℂ) * (t : ℂ)) * I).re := by simp
      have hCre : 0 < ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I).re := by
        simp; exact_mod_cast hd
      have hBne : (1 + (4 * (m : ℂ) * (t : ℂ)) * I) ≠ 0 := fun h ↦ by rw [h] at hBre; simp at hBre
      have hjA_eq : (γ 1 0 : ℂ) * ((matV ^ m • τ0 : ℍ) : ℂ) + (γ 1 1 : ℂ) =
          ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I) / (1 + (4 * (m : ℂ) * (t : ℂ)) * I) := by
        rw [hjV, hjC] at hjA_mul
        exact eq_div_of_mul_eq hBne hjA_mul
      have hAre : 0 < ((γ 1 0 : ℂ) * ((matV ^ m • τ0 : ℍ) : ℂ) + (γ 1 1 : ℂ)).re := by
        rw [hjA_eq, Complex.div_re]
        have hns : 0 < Complex.normSq (1 + (4 * (m : ℂ) * (t : ℂ)) * I) :=
          Complex.normSq_pos.mpr hBne
        have hnum : 0 < (γ 1 1 : ℝ) * 1 + ((c' : ℝ) * t) * (4 * (m : ℝ) * t) := by
          have hd1 : (1 : ℝ) ≤ (γ 1 1 : ℝ) := by exact_mod_cast hd
          have ht1 : t * (|c'| : ℝ) < 1 / 2 := by
            have hden : 2 * (|c'| : ℝ) < 2 * ((|c'| : ℝ) + 1) * (4 * (|m| : ℝ) + 1) + 1 := by
              nlinarith [abs_nonneg (c' : ℝ), abs_nonneg (m : ℝ)]
            have hdpos : 0 < 2 * ((|c'| : ℝ) + 1) * (4 * (|m| : ℝ) + 1) + 1 := by positivity
            simp only [t]; rw [one_div_mul_eq_div, div_lt_iff₀ hdpos]; linarith
          have ht2 : t * (4 * (|m| : ℝ)) < 1 / 2 := by
            have hden : 2 * (4 * (|m| : ℝ)) < 2 * ((|c'| : ℝ) + 1) * (4 * (|m| : ℝ) + 1) + 1 := by
              nlinarith [abs_nonneg (c' : ℝ), abs_nonneg (m : ℝ)]
            have hdpos : 0 < 2 * ((|c'| : ℝ) + 1) * (4 * (|m| : ℝ) + 1) + 1 := by positivity
            simp only [t]; rw [one_div_mul_eq_div, div_lt_iff₀ hdpos]; linarith
          have habs : |((c' : ℝ) * t) * (4 * (m : ℝ) * t)| < 1 / 4 := by
            have h1 : |((c' : ℝ) * t) * (4 * (m : ℝ) * t)| = (t * |(c' : ℝ)|) * (t * (4 * |(m : ℝ)|)) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht_pos,
                abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              ring
            rw [h1]
            have hnn1 : 0 ≤ t * |(c' : ℝ)| := by positivity
            have hnn2 : 0 ≤ t * (4 * |(m : ℝ)|) := by positivity
            have : (|(c' : ℝ)| : ℝ) = ((|c'| : ℤ) : ℝ) := by exact_mod_cast rfl
            have : (|(m : ℝ)| : ℝ) = ((|m| : ℤ) : ℝ) := by exact_mod_cast rfl
            nlinarith
          linarith [neg_abs_le (((c' : ℝ) * t) * (4 * (m : ℝ) * t))]
        have hre_calc : (((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I).re * (1 + (4 * (m : ℂ) * (t : ℂ)) * I).re /
            Complex.normSq (1 + (4 * (m : ℂ) * (t : ℂ)) * I) +
            ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I).im * (1 + (4 * (m : ℂ) * (t : ℂ)) * I).im /
            Complex.normSq (1 + (4 * (m : ℂ) * (t : ℂ)) * I)) =
            ((γ 1 1 : ℝ) * 1 + ((c' : ℝ) * t) * (4 * (m : ℝ) * t)) /
              Complex.normSq (1 + (4 * (m : ℂ) * (t : ℂ)) * I) := by
          simp; ring
        rw [hre_calc]
        exact div_pos hnum hns
      rw [hjV, hjC] at h0
      have hmul_eq := sqrtBranch_mul_of_re_pos hAre hBre
      rw [← hjV, hjA_mul, hjC] at hmul_eq
      rw [hjV] at hmul_eq
      have hCne : sqrtBranch ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I) ≠ 0 :=
        MockTheta.LerchSums.sqrtBranch_ne_zero (fun h ↦ by rw [h] at hCre; simp at hCre)
      rw [hmul_eq] at h0
      have h1 : (1 : ℂ) * sqrtBranch ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I) =
          ε * sqrtBranch ((γ 1 1 : ℂ) + ((c' : ℂ) * (t : ℂ)) * I) := by
        simpa using h0
      exact (mul_right_cancel₀ hCne h1).symm
    have hsqrt_eq : sqrtBranch ((γ 1 0 : ℂ) * ((matV ^ m • τ : ℍ) : ℂ) + (γ 1 1 : ℂ)) *
        sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1) =
        sqrtBranch (((γ * matV ^ m) 1 0 : ℂ) * (τ : ℂ) + ((γ * matV ^ m) 1 1 : ℂ)) := by
      have h := hcoc τ
      rw [hε1, one_mul, hV10, hV11] at h
      simpa using h
    have hnu_eq : nuTheta γ = nuTheta (γ * matV ^ m) := by
      unfold nuTheta extJacobiSym
      rw [hc_eq, hd_eq]
      have hnd : ¬(γ 1 1 < 0) := by omega
      simp only [hnd, and_false, ite_false]
      congr 2
      have hmod : γ 1 0 ≡ γ 1 0 + 4 * m * γ 1 1 [ZMOD ((γ 1 1).natAbs : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨4 * m, ?_⟩
        have : ((γ 1 1).natAbs : ℤ) = γ 1 1 := by omega
        rw [this]; ring
      have hd_odd : Odd (γ 1 1).natAbs := by
        obtain ⟨u, hu⟩ := gamma0_four_odd_d hγ
        exact Nat.odd_iff.mpr (by omega)
      exact jacobi_basic.2.2.1 _ _ _ hd_odd hmod
    rw [hnu_eq]
    calc
      nuTheta (γ * matV ^ m) * sqrtBranch ((γ 1 0 : ℂ) * ((matV ^ m • τ : ℍ) : ℂ) + (γ 1 1 : ℂ)) *
          (sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1) * thetaZero (τ : ℂ))
          = nuTheta (γ * matV ^ m) *
              (sqrtBranch ((γ 1 0 : ℂ) * ((matV ^ m • τ : ℍ) : ℂ) + (γ 1 1 : ℂ)) *
                sqrtBranch (4 * (m : ℂ) * (τ : ℂ) + 1)) * thetaZero (τ : ℂ) := by ring
      _ = _ := by rw [hsqrt_eq]

/-- **Theorem 11.6.10** (`p13:thm:thetalaw`). For every `γ ∈ Γ₀(4)` and `τ ∈ ℍ`,
`θ(γ • τ) = ν_θ(γ) √(c τ + d) θ(τ)` with the principal branch and extended symbol `ν_θ`. -/
theorem theta_gamma0_four {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaLawProp γ := by
  -- Strong induction on `(γ 1 0).natAbs`
  suffices h : ∀ (C : ℕ) (γ : SL(2, ℤ)),
      γ ∈ CongruenceSubgroup.Gamma0 4 → (γ 1 0).natAbs = C → thetaLawProp γ by
    exact h (γ 1 0).natAbs γ hγ rfl
  intro C
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    intro γ hγ hC
    have hc4 : (4 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    by_cases hC0 : C = 0
    · -- `c = 0`: `γ = ± T^n`
      have hc0 : γ 1 0 = 0 := Int.natAbs_eq_zero.mp (hC.trans hC0)
      rw [hc0, mul_zero, sub_zero] at hdet
      have h1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
      rcases h1 with ha | ha
      · have hd : γ 1 1 = 1 := by rw [ha, one_mul] at hdet; exact hdet
        have hγT : γ = ModularGroup.T ^ (γ 0 1) := by
          ext i j
          have hT := matT_zpow (γ 0 1)
          rw [show (ModularGroup.T ^ (γ 0 1)) i j = (ModularGroup.T ^ (γ 0 1)).1 i j from rfl, hT]
          fin_cases i <;> fin_cases j <;> simp [ha, hc0, hd]
        rw [hγT]; exact theta_T_W_V.2.2.2.1 (γ 0 1)
      · have hd : γ 1 1 = -1 := by rw [ha, neg_one_mul] at hdet; omega
        have hγT : -γ = ModularGroup.T ^ (-γ 0 1) := by
          ext i j
          have hT := matT_zpow (-γ 0 1)
          rw [show (ModularGroup.T ^ (-γ 0 1)) i j = (ModularGroup.T ^ (-γ 0 1)).1 i j from rfl, hT]
          fin_cases i <;> fin_cases j <;> simp [ha, hc0, hd]
        have hPneg : thetaLawProp (-γ) := by rw [hγT]; exact theta_T_W_V.2.2.2.1 (-γ 0 1)
        have hneg_mem : -γ ∈ CongruenceSubgroup.Gamma0 4 := by
          rw [CongruenceSubgroup.Gamma0_mem]
          simp [hc0]
        have hd_pos : 0 < (-γ) 1 1 := by simp [hd]
        have hiff := theta_neg_gamma hneg_mem hd_pos
        rw [neg_neg] at hiff
        exact hiff.mp hPneg
    · -- `c ≠ 0`: descent via `γ₁ = γ * T^k`, `γ₂ = ±γ₁` (`d₂ > 0`), `γ₃ = γ₂ * V^m`
      have hc0 : γ 1 0 ≠ 0 := fun h0 ↦ hC0 (by rw [← hC, h0]; rfl)
      have h4C : 4 ∣ C := by rw [← hC]; exact Int.natCast_dvd.mp hc4
      have hC4 : 4 ≤ C := Nat.le_of_dvd (Nat.pos_of_ne_zero hC0) h4C
      -- Choose `k : ℤ` such that `|γ 1 1 + k * γ 1 0| < C / 2`
      have hk_exists : ∃ k : ℤ, 0 < (γ 1 1 + k * γ 1 0).natAbs ∧
          2 * (γ 1 1 + k * γ 1 0).natAbs < C := by
        let r : ℤ := γ 1 1 % (C : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
        have hrC : r < (C : ℤ) := Int.emod_lt_of_pos _ (by positivity)
        have hodd_shift : ∀ t : ℤ, Odd (γ 1 1 + t * (C : ℤ)) := fun t ↦ by
          obtain ⟨u, hu⟩ := gamma0_four_odd_d hγ
          obtain ⟨v, hv⟩ := h4C
          refine ⟨u + 2 * t * (v : ℤ), ?_⟩
          have hCv : (C : ℤ) = 4 * (v : ℤ) := by exact_mod_cast hv
          linear_combination hu + t * hCv
        have hchoose : ∃ t : ℤ, 0 < (γ 1 1 + t * (C : ℤ)).natAbs ∧
            2 * (γ 1 1 + t * (C : ℤ)).natAbs < C := by
          by_cases hle : 2 * r ≤ (C : ℤ)
          · refine ⟨-(γ 1 1 / (C : ℤ)), ?_, ?_⟩
            · have heq : γ 1 1 + (-(γ 1 1 / (C : ℤ))) * (C : ℤ) = r := by
                have := Int.emod_add_mul_ediv (γ 1 1) (C : ℤ); linarith
              rw [heq]
              have hodd := hodd_shift (-(γ 1 1 / (C : ℤ)))
              rw [heq] at hodd
              obtain ⟨u, hu⟩ := hodd; omega
            · have heq : γ 1 1 + (-(γ 1 1 / (C : ℤ))) * (C : ℤ) = r := by
                have := Int.emod_add_mul_ediv (γ 1 1) (C : ℤ); linarith
              rw [heq]
              have hodd := hodd_shift (-(γ 1 1 / (C : ℤ)))
              rw [heq] at hodd
              obtain ⟨u, hu⟩ := hodd; obtain ⟨v, hv⟩ := h4C
              omega
          · refine ⟨-(γ 1 1 / (C : ℤ)) - 1, ?_, ?_⟩
            · have heq : γ 1 1 + (-(γ 1 1 / (C : ℤ)) - 1) * (C : ℤ) = r - (C : ℤ) := by
                have := Int.emod_add_mul_ediv (γ 1 1) (C : ℤ); linarith
              rw [heq]; omega
            · have heq : γ 1 1 + (-(γ 1 1 / (C : ℤ)) - 1) * (C : ℤ) = r - (C : ℤ) := by
                have := Int.emod_add_mul_ediv (γ 1 1) (C : ℤ); linarith
              rw [heq]
              have hodd := hodd_shift (-(γ 1 1 / (C : ℤ)) - 1)
              rw [heq] at hodd
              obtain ⟨u, hu⟩ := hodd; obtain ⟨v, hv⟩ := h4C
              omega
        obtain ⟨t, ht1, ht2⟩ := hchoose
        rcases Int.natAbs_eq (γ 1 0) with hpos | hneg
        · refine ⟨t, ?_, ?_⟩ <;> rwa [show γ 1 0 = (C : ℤ) by omega]
        · refine ⟨-t, ?_, ?_⟩ <;>
            rwa [show γ 1 1 + -t * γ 1 0 = γ 1 1 + t * (C : ℤ) by
              have : γ 1 0 = -(C : ℤ) := by omega
              rw [this]; ring]
      obtain ⟨k, hd1_pos, hd1_lt⟩ := hk_exists
      let γ₁ : SL(2, ℤ) := γ * ModularGroup.T ^ k
      have hγ₁_mem : γ₁ ∈ CongruenceSubgroup.Gamma0 4 := by
        have hk := matT_zpow k
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hc1 : γ₁ 1 0 = γ 1 0 := by
          have hT00 : (ModularGroup.T ^ k) 0 0 = 1 := by rw [show (ModularGroup.T ^ k) 0 0 = (ModularGroup.T ^ k).1 0 0 from rfl, hk]; rfl
          have hT10 : (ModularGroup.T ^ k) 1 0 = 0 := by rw [show (ModularGroup.T ^ k) 1 0 = (ModularGroup.T ^ k).1 1 0 from rfl, hk]; rfl
          simp [γ₁, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hT00, hT10]
        rw [hc1]; exact hc4
      have hd1_val : γ₁ 1 1 = γ 1 1 + k * γ 1 0 := by
        have hk := matT_zpow k
        have hT01 : (ModularGroup.T ^ k) 0 1 = k := by rw [show (ModularGroup.T ^ k) 0 1 = (ModularGroup.T ^ k).1 0 1 from rfl, hk]; rfl
        have hT11 : (ModularGroup.T ^ k) 1 1 = 1 := by rw [show (ModularGroup.T ^ k) 1 1 = (ModularGroup.T ^ k).1 1 1 from rfl, hk]; rfl
        simp [γ₁, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hT01, hT11]; ring
      let γ₂ : SL(2, ℤ) := if 0 < γ₁ 1 1 then γ₁ else -γ₁
      have hγ₂_mem : γ₂ ∈ CongruenceSubgroup.Gamma0 4 := by
        dsimp only [γ₂]; split_ifs
        · exact hγ₁_mem
        · rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, dvd_neg]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ₁_mem)
      have hd2_pos : 0 < γ₂ 1 1 := by
        dsimp only [γ₂]; split_ifs with h
        · exact h
        · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
          have : γ₁ 1 1 ≠ 0 := by rw [hd1_val]; intro h0; rw [h0] at hd1_pos; simp at hd1_pos
          omega
      have hd2_lt : 2 * (γ₂ 1 1).natAbs < C := by
        dsimp only [γ₂]; split_ifs
        · rwa [hd1_val]
        · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.natAbs_neg]
          rwa [hd1_val]
      -- Choose `m : ℤ` such that `|(γ₂ 1 0) + 4 * m * (γ₂ 1 1)| ≤ 2 * (γ₂ 1 1) < C`
      have hγ₂_c4 : (4 : ℤ) ∣ γ₂ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (γ₂ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ₂_mem)
      obtain ⟨q₂, hq₂⟩ := hγ₂_c4
      let d₂ : ℤ := γ₂ 1 1
      have hm_exists : ∃ m : ℤ, (γ₂ 1 0 + 4 * m * d₂).natAbs ≤ 2 * d₂.natAbs := by
        let r : ℤ := q₂ % d₂
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
        have hrd : r < d₂ := Int.emod_lt_of_pos _ hd2_pos
        by_cases hle : 2 * r ≤ d₂
        · refine ⟨-(q₂ / d₂), ?_⟩
          have heq : γ₂ 1 0 + 4 * (-(q₂ / d₂)) * d₂ = 4 * r := by
            have := Int.emod_add_mul_ediv q₂ d₂; rw [hq₂]; linarith
          rw [heq]; omega
        · refine ⟨-(q₂ / d₂) - 1, ?_⟩
          have heq : γ₂ 1 0 + 4 * (-(q₂ / d₂) - 1) * d₂ = 4 * (r - d₂) := by
            have := Int.emod_add_mul_ediv q₂ d₂; rw [hq₂]; linarith
          rw [heq]; omega
      obtain ⟨m, hm_le⟩ := hm_exists
      let γ₃ : SL(2, ℤ) := γ₂ * matV ^ m
      have hγ₃_mem : γ₃ ∈ CongruenceSubgroup.Gamma0 4 := by
        have hV := matV_zpow m
        have hV00 : (matV ^ m) 0 0 = 1 := by rw [show (matV ^ m) 0 0 = (matV ^ m).1 0 0 from rfl, hV]; rfl
        have hV10 : (matV ^ m) 1 0 = 4 * m := by rw [show (matV ^ m) 1 0 = (matV ^ m).1 1 0 from rfl, hV]; rfl
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hc3 : γ₃ 1 0 = γ₂ 1 0 + 4 * m * γ₂ 1 1 := by
          simp [γ₃, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hV00, hV10]; ring
        rw [hc3, hq₂]; exact ⟨q₂ + m * γ₂ 1 1, by ring⟩
      have hc3_val : γ₃ 1 0 = γ₂ 1 0 + 4 * m * d₂ := by
        have hV := matV_zpow m
        have hV00 : (matV ^ m) 0 0 = 1 := by rw [show (matV ^ m) 0 0 = (matV ^ m).1 0 0 from rfl, hV]; rfl
        have hV10 : (matV ^ m) 1 0 = 4 * m := by rw [show (matV ^ m) 1 0 = (matV ^ m).1 1 0 from rfl, hV]; rfl
        simp [γ₃, d₂, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hV00, hV10]; ring
      have hd3_val : γ₃ 1 1 = γ₂ 1 1 := by
        have hV := matV_zpow m
        have hV01 : (matV ^ m) 0 1 = 0 := by rw [show (matV ^ m) 0 1 = (matV ^ m).1 0 1 from rfl, hV]; rfl
        have hV11 : (matV ^ m) 1 1 = 1 := by rw [show (matV ^ m) 1 1 = (matV ^ m).1 1 1 from rfl, hV]; rfl
        simp [γ₃, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hV01, hV11]
      have hc3_lt : (γ₃ 1 0).natAbs < C := by
        rw [hc3_val]; exact lt_of_le_of_lt hm_le hd2_lt
      have hP₃ : thetaLawProp γ₃ := ih (γ₃ 1 0).natAbs hc3_lt γ₃ hγ₃_mem rfl
      -- Step back: `γ₂ = γ₃ * V^(-m)`
      have hP₂ : thetaLawProp γ₂ := by
        have hback : γ₂ = γ₃ * matV ^ (-m) := by
          simp [γ₃, mul_assoc, ← _root_.zpow_add]
        rw [hback]
        exact (theta_right_moves hγ₃_mem hP₃).2 (by rw [hd3_val]; exact hd2_pos) (-m)
      -- Step back: `γ₁` from `γ₂`
      have hP₁ : thetaLawProp γ₁ := by
        dsimp only [γ₂] at hP₂
        split_ifs at hP₂ with h
        · exact hP₂
        · have hiff := theta_neg_gamma hγ₂_mem hd2_pos
          dsimp only [γ₂] at hiff
          rw [if_neg h, neg_neg] at hiff
          exact hiff.mp hP₂
      -- Step back: `γ = γ₁ * T^(-k)`
      have hback : γ = γ₁ * ModularGroup.T ^ (-k) := by
        simp [γ₁, mul_assoc, ← _root_.zpow_add]
      rw [hback]
      exact (theta_right_moves hγ₁_mem hP₁).1 (-k)

end MockTheta.FifthOrderVector.Theta
