import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Mordell
import MockTheta.LerchSums.CorrectionR

/-!
# Unary theta functions and period integrals

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.7 Unary theta functions and period integrals.

The unary theta functions `g_{a,b}(τ) = ∑_{ν ∈ a + ℤ} ν e^{πiν²τ + 2πiνb}` and their transformation
laws (Zwegers 1.15), the representation of `R` as a period integral of `g_{a,b}` (Zwegers 1.16(1)),
the auxiliary Gaussian integral (Zwegers 1.18), a Mittag-Leffler expansion and the partial-fraction
expansions of hyperbolic functions, and the decay of `g_{a,b}` at the cusps.

## Main declarations
* `MockTheta.LerchSums.unaryTheta` — Definition `p1:def:g` (with `unaryTheta_summable`,
  `unaryTheta_differentiableOn`).
* `MockTheta.LerchSums.unaryTheta_add_one_left` … `MockTheta.LerchSums.unaryTheta_S` — Proposition
  `p1:prop:g`, parts (1)–(5).
* `MockTheta.LerchSums.correctionR_eq_periodIntegral` — Theorem `p1:thm:period`.
* `MockTheta.LerchSums.gaussian_over_linear` — Lemma `p1:lem:mordell-aux`.
* `MockTheta.LerchSums.mittagLeffler_squares` — Lemma `p1:lem:ML`.
* `MockTheta.LerchSums.hyperbolic_partialFractions` (with `_cosh`, `_sech`) — Lemma `p1:lem:hypPF`.
* `MockTheta.LerchSums.hyperbolic_three_expansions` (with `_cosh`, `_sinh`) — Corollary `p1:cor:three`.
* `MockTheta.LerchSums.unaryTheta_cusp_bound`, `MockTheta.LerchSums.unaryTheta_tendsto_zero_at_cusp` —
  Lemma `p1:lem:g-cusp`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.7.1`, `2.7.2`, `2.7.3`,
`2.7.5`, `2.7.6`, `2.7.7`, `2.7.8`, `2.7.9`, `3.6.1`, `3.6.2`, `7.7.1`.

Rows 3.6.1, 3.6.2 and 7.7.1 restate `LerchSums` results and use the declarations
`gaussian_over_linear`, `hyperbolic_three_expansions*` and `unaryTheta` of this file.
`∫_{z₀}^{i∞} f(z) dz` along the vertical ray is `verticalRayIntegral f z₀`. The starred sums `Σ*`
are symmetric partial sums (`HasSymmSum`, `HasSymmSumHalf`). "Off the poles" is stated as
non-vanishing of the denominator on the left-hand side.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set MeasureTheory Asymptotics
open scoped ComplexConjugate MatrixGroups UpperHalfPlane

/-- `∫_{z₀}^{i∞} f(z) dz` along the vertical ray `z = z₀ + it`, `t ≥ 0`. -/
noncomputable def verticalRayIntegral (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  I * ∫ t in Ioi (0 : ℝ), f (z₀ + t * I)

/-- `Σ*_{n ∈ ℤ} f(n) = L`: the symmetric partial sums `Σ_{|n| ≤ M}` tend to `L`. -/
def HasSymmSum (f : ℤ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, f n) atTop (𝓝 L)

/-- `Σ*_{ν ∈ 1/2 + ℤ} f(ν) = L`, with `ν = n + 1/2`: the partial sums over `|ν| ≤ M + 1/2`
(i.e. `-M - 1 ≤ n ≤ M`) tend to `L`. -/
def HasSymmSumHalf (f : ℤ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ) - 1) M, f n) atTop (𝓝 L)

/-! ## Row 2.7.1 (`p1:def:g`) -/

/-- The term of `g_{a,b}` at `ν = n + a`: `ν e^{πiν²τ + 2πiνb}`. -/
noncomputable def unaryThetaTerm (a b : ℝ) (n : ℤ) (τ : ℂ) : ℂ :=
  ((n + a : ℝ) : ℂ) * cexp (π * I * ((n + a : ℝ) : ℂ) ^ 2 * τ + 2 * π * I * ((n + a : ℝ) : ℂ) * b)

/-- **Definition 2.7.1** (`p1:def:g`, Zwegers 1.14). For `a, b ∈ ℝ`, `τ ∈ ℍ`,
`g_{a,b}(τ) = Σ_{ν ∈ a + ℤ} ν e^{πiν²τ + 2πiνb}`. -/
noncomputable def unaryTheta (a b : ℝ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, unaryThetaTerm a b n τ

/-! ### Auxiliary lemmas for rows 2.7.1, 2.7.2 -/

private lemma norm_unaryThetaTerm (a b : ℝ) (n : ℤ) (τ : ℂ) :
    ‖unaryThetaTerm a b n τ‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  rw [unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, pow_two, mul_im, re_ofNat,
    im_ofNat]
  ring

/-- `Σ_n |n + a| e^{-πT(n + a)²} < ∞` for `T > 0`. -/
private lemma summable_unaryTheta_bound (a : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T) := by
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 1
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((h1.add (h0.mul_left |a|)).mul_left (Real.exp (π * T * a ^ 2)))
  simp only [pow_one, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hsq : (n : ℝ) ^ 2 / 2 - a ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 2 * a)]
  have hexp : Real.exp (-π * ((n : ℝ) + a) ^ 2 * T) ≤
      Real.exp (π * T * a ^ 2) * Real.exp (-π * (T / 2 * (n : ℝ) ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le hT.le)
    nlinarith
  have habs : |(n : ℝ) + a| ≤ |(n : ℝ)| + |a| := abs_add_le _ _
  calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T)
      ≤ (|(n : ℝ)| + |a|) * (Real.exp (π * T * a ^ 2) * Real.exp (-π * (T / 2 * (n : ℝ) ^ 2))) := by
        gcongr
    _ = _ := by push_cast; ring

private lemma norm_unaryThetaTerm_le (a b : ℝ) (n : ℤ) {τ : ℂ} {T : ℝ} (hT : T ≤ τ.im) :
    ‖unaryThetaTerm a b n τ‖ ≤ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * T) := by
  rw [norm_unaryThetaTerm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have := mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ((n : ℝ) + a))) (sub_nonneg.2 hT)
  nlinarith

/-- Definition 2.7.1: the series converges absolutely on `ℍ`. -/
theorem unaryTheta_summable (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦ ‖unaryThetaTerm a b n τ‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_unaryThetaTerm_le a b n le_rfl)
    (summable_unaryTheta_bound a hτ)

/-- Definition 2.7.1: the series converges locally uniformly on `ℍ`. -/
theorem unaryTheta_tendstoLocallyUniformlyOn (a b : ℝ) :
    TendstoLocallyUniformlyOn (fun (s : Finset ℤ) (τ : ℂ) ↦ ∑ n ∈ s, unaryThetaTerm a b n τ)
      (unaryTheta a b) atTop {τ : ℂ | 0 < τ.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun τ₀ hτ₀ ↦ ?_
  have hτ₀' : (0 : ℝ) < τ₀.im := hτ₀
  refine ⟨{τ : ℂ | τ₀.im / 2 < τ.im}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp; linarith)), ?_⟩
  exact tendstoUniformlyOn_tsum (f := fun n τ ↦ unaryThetaTerm a b n τ)
    (summable_unaryTheta_bound a (half_pos hτ₀'))
    fun n τ hτ ↦ norm_unaryThetaTerm_le a b n (le_of_lt hτ)

/-- Definition 2.7.1: `g_{a,b}` is holomorphic on `ℍ`. -/
theorem unaryTheta_differentiableOn (a b : ℝ) :
    DifferentiableOn ℂ (unaryTheta a b) {τ : ℂ | 0 < τ.im} := by
  refine (unaryTheta_tendstoLocallyUniformlyOn a b).differentiableOn
    (Eventually.of_forall fun s ↦ ?_) (isOpen_lt continuous_const Complex.continuous_im)
  show DifferentiableOn ℂ (fun τ ↦ ∑ n ∈ s, unaryThetaTerm a b n τ) {τ : ℂ | 0 < τ.im}
  refine DifferentiableOn.fun_sum (𝕜 := ℂ) fun n _ ↦ ?_
  unfold unaryThetaTerm
  fun_prop

/-! ## Row 2.7.2 (`p1:prop:g`) -/

/-! ### Auxiliary lemmas for row 2.7.2 -/

/-- `g_{a,b}` through Mathlib's `jacobiTheta₂` and `jacobiTheta₂'`:
`g_{a,b}(τ) = e^{πia²τ + 2πiab} (θ₂'(aτ + b, τ)/(2πi) + a θ₂(aτ + b, τ))`. -/
private lemma unaryTheta_eq_theta₂ (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a b τ = cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * a * b) *
      (jacobiTheta₂' (a * τ + b) τ / (2 * π * I) + a * jacobiTheta₂ (a * τ + b) τ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (((hasSum_jacobiTheta₂'_term (a * τ + b) hτ).div_const (2 * π * I)).add
    ((hasSum_jacobiTheta₂_term (a * τ + b) hτ).mul_left (a : ℂ))).mul_left
      (cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * a * b))
  rw [← h.tsum_eq, unaryTheta]
  refine tsum_congr fun n ↦ ?_
  rw [unaryThetaTerm, jacobiTheta₂'_term, jacobiTheta₂_term]
  have he : cexp (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * τ + 2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) =
      cexp (π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * a * b) *
        cexp (2 * π * I * n * (a * τ + b) + π * I * n ^ 2 * τ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]
  field_simp
  push_cast
  ring


/-- **Proposition 2.7.2(1)** (`p1:prop:g`, Zwegers 1.15). `g_{a+1,b}(τ) = g_{a,b}(τ)`. -/
theorem unaryTheta_add_one_left (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta (a + 1) b τ = unaryTheta a b τ := by
  unfold unaryTheta
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ unaryThetaTerm a b n τ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, unaryThetaTerm]
  rw [show (n : ℝ) + (a + 1) = ((n + 1 : ℤ) : ℝ) + a by push_cast; ring]

/-- **Proposition 2.7.2(2)**. `g_{a,b+1}(τ) = e^{2πia} g_{a,b}(τ)`. -/
theorem unaryTheta_add_one_right (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a (b + 1) τ = cexp (2 * π * I * a) * unaryTheta a b τ := by
  unfold unaryTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [unaryThetaTerm]
  have he : cexp (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * τ +
      2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * ((b + 1 : ℝ) : ℂ)) =
      cexp (2 * π * I * a) * cexp (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * τ +
        2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) * cexp (n * (2 * π * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]; ring

/-- **Proposition 2.7.2(3)**. `g_{-a,-b}(τ) = -g_{a,b}(τ)`. -/
theorem unaryTheta_neg_neg (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta (-a) (-b) τ = -unaryTheta a b τ := by
  unfold unaryTheta
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq (fun n ↦ -unaryThetaTerm a b n τ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, unaryThetaTerm]
  rw [show (n : ℝ) + -a = -(((-n : ℤ) : ℝ) + a) by push_cast; ring]
  push_cast
  ring_nf

/-- **Proposition 2.7.2(4)**. `g_{a,b}(τ + 1) = e^{-πia(a+1)} g_{a, a+b+1/2}(τ)`. -/
theorem unaryTheta_tau_add_one (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a b (τ + 1) = cexp (-π * I * a * (a + 1)) * unaryTheta a (a + b + 1 / 2) τ := by
  unfold unaryTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [unaryThetaTerm]
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hk' : ((n : ℂ) * (n - 1)) = 2 * (k : ℂ) := by
    rw [← two_mul] at hk; exact_mod_cast hk
  have he : cexp (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * (τ + 1) +
      2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) =
      cexp (-π * I * a * (a + 1)) * cexp (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * τ +
        2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * ((a + b + 1 / 2 : ℝ) : ℂ)) * cexp (k * (2 * π * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast
    linear_combination (π * I) * hk'
  rw [he, Complex.exp_int_mul_two_pi_mul_I]; ring

/-- **Proposition 2.7.2(5)**. `g_{a,b}(-1/τ) = i e^{2πiab} (-iτ)^{3/2} g_{b,-a}(τ)`, with
`(-iτ)^{3/2} = (-iτ) √(-iτ)` (Definition 2.1.2). -/
theorem unaryTheta_S (a b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta a b (-1 / τ) =
      I * cexp (2 * π * I * a * b) * ((-I * τ) * sqrtBranch (-I * τ)) * unaryTheta b (-a) τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hσ : 0 < (-1 / τ).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.2 hτ0)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs0 : sqrtBranch (-I * τ) ≠ 0 := sqrtBranch_ne_zero (by simpa using hτ0)
  rw [unaryTheta_eq_theta₂ a b hσ, unaryTheta_eq_theta₂ b (-a) hτ]
  set w : ℂ := b * τ - a with hw
  have h1 : (a : ℂ) * (-1 / τ) + b = w / τ := by rw [hw]; field_simp; ring
  have h2 : (b : ℂ) * τ + ((-a : ℝ) : ℂ) = w := by rw [hw]; push_cast; ring
  rw [h1, h2]
  have hFE := jacobiTheta₂_functional_equation w τ
  have hFE' := jacobiTheta₂'_functional_equation w τ
  rw [show (-I * τ) ^ (1 / 2 : ℂ) = sqrtBranch (-I * τ) by simp [sqrtBranch, Complex.sqrt]]
    at hFE hFE'
  rw [hFE, hFE']
  set s := sqrtBranch (-I * τ)
  set X := jacobiTheta₂ (w / τ) (-1 / τ)
  set X' := jacobiTheta₂' (w / τ) (-1 / τ)
  have hrel : cexp (π * I * (a : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * a * b) =
      cexp (2 * π * I * a * b) * cexp (π * I * (b : ℂ) ^ 2 * τ + 2 * π * I * b * ((-a : ℝ) : ℂ)) *
        cexp (-π * I * w ^ 2 / τ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; field_simp; ring
  rw [hrel]
  have hwa : w = b * τ - a := hw
  field_simp
  rw [hwa]
  linear_combination (X' + 2 * π * I * a * X) * I_sq

/-! ## Row 2.7.3 (`p1:thm:period`) -/

private lemma sqrtBranch_ofReal {r : ℝ} (hr : 0 ≤ r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [sqrtBranch, Complex.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]; norm_num

/-- `∫_x^∞ f(u) du = ∫_0^∞ f(v + x) dv`. -/
private lemma setIntegral_Ioi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : ∫ u in Ioi x, f u = ∫ v in Ioi 0, f (x + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ x]
  congr 1; funext v
  simp only [indicator, mem_Ioi]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Step 3 of Theorem 2.7.3: `∫_0^∞ e^{-πs(2y+t)} / √(2y+t) dt = β(2sy)/√s`. -/
private lemma integral_exp_div_sqrt {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-π * s * (2 * y + t)) / Real.sqrt (2 * y + t) =
      betaFn (2 * s * y) / Real.sqrt s := by
  rw [← setIntegral_Ioi_shift (fun u ↦ Real.exp (-π * s * u) / Real.sqrt u) (2 * y)]
  have hg : ∀ u ∈ Ioi (2 * y), Real.exp (-π * s * u) / Real.sqrt u =
      Real.sqrt s * ((s * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * (s * u))) := by
    intro u hu
    have hu0 : 0 < u := by have : 2 * y < u := hu; linarith
    rw [Real.mul_rpow hs.le hu0.le, Real.rpow_neg hs.le, Real.rpow_neg hu0.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hg, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v ↦ v ^ (-(1 / 2 : ℝ)) * Real.exp (-π * v)) _ hs, betaFn,
    smul_eq_mul, show s * (2 * y) = 2 * s * y by ring]
  have : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  rw [← Real.sq_sqrt hs.le]
  field_simp
  rw [Real.sqrt_sq this.le]


/-- `Σ_n e^{-πT(n + c)²} < ∞` for `T > 0`. -/
private lemma summable_gauss_shift (c : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + c) ^ 2 * T) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hT) 0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (h0.mul_left (Real.exp (π * T * c ^ 2)))
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hsq : (n : ℝ) ^ 2 / 2 - c ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + 2 * c)]
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le hT.le)
  nlinarith

/-- `cexp(πi(n + 1/2)) = (-1)ⁿ i`. -/
private lemma cexp_pi_I_half (n : ℤ) : cexp (π * I * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n * I := by
  rw [show π * I * ((n : ℂ) + 1 / 2) = n * (π * I) + π / 2 * I by ring, Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]


/-- **Theorem 2.7.3** (`p1:thm:period`, Zwegers 1.16(1)). For `τ ∈ ℍ`, `a ∈ (-1/2, 1/2)`,
`b ∈ ℝ`, along the vertical ray from `-τ̄` upwards,
`∫_{-τ̄}^{i∞} g_{a+1/2, b+1/2}(z) / √(-i(z + τ)) dz = -e^{-πia²τ + 2πia(b+1/2)} R(aτ - b; τ)`. -/
theorem correctionR_eq_periodIntegral {τ : ℂ} (hτ : 0 < τ.im) {a : ℝ}
    (ha : a ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) (b : ℝ) :
    verticalRayIntegral
        (fun z ↦ unaryTheta (a + 1 / 2) (b + 1 / 2) z / sqrtBranch (-I * (z + τ))) (-conj τ) =
      -cexp (-π * I * a ^ 2 * τ + 2 * π * I * a * (b + 1 / 2)) * correctionR (a * τ - b) τ := by
  set y := τ.im with hydef
  -- notation: `ν = n + a + 1/2`, `A_n = e^{-πiν²τ + 2πiν(b + 1/2)}`
  set ν : ℤ → ℝ := fun n ↦ (n : ℝ) + (a + 1 / 2) with hνdef
  set A : ℤ → ℂ := fun n ↦ cexp (-π * I * ((ν n : ℝ) : ℂ) ^ 2 * τ +
    2 * π * I * ((ν n : ℝ) : ℂ) * ((b + 1 / 2 : ℝ) : ℂ)) with hAdef
  set h : ℤ → ℝ → ℝ := fun n t ↦
    Real.exp (-π * (ν n) ^ 2 * (2 * y + t)) / Real.sqrt (2 * y + t) with hhdef
  set G : ℤ → ℝ → ℂ := fun n t ↦ ((ν n : ℝ) : ℂ) * A n * ((h n t : ℝ) : ℂ) with hGdef
  have hν0 : ∀ n, ν n ≠ 0 := by
    intro n hn
    simp only [hνdef] at hn
    have h1 : (n : ℝ) = -(a + 1 / 2) := by linarith
    have h2 : -1 < (n : ℝ) := by rw [h1]; linarith [ha.2]
    have h3 : (n : ℝ) < 0 := by rw [h1]; linarith [ha.1]
    have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 0 := by exact_mod_cast h3
    omega
  -- Step 1: the integrand along the ray
  have hray : ∀ t ∈ Ioi (0 : ℝ),
      unaryTheta (a + 1 / 2) (b + 1 / 2) (-conj τ + t * I) /
        sqrtBranch (-I * ((-conj τ + t * I) + τ)) = ∑' n, G n t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hpos : 0 ≤ 2 * y + t := by linarith
    have hs : sqrtBranch (-I * ((-conj τ + t * I) + τ)) = ((Real.sqrt (2 * y + t) : ℝ) : ℂ) := by
      rw [← sqrtBranch_ofReal hpos]; congr 1
      apply Complex.ext <;> simp [hydef] <;> ring
    rw [hs, unaryTheta, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    simp only [hGdef, hhdef, hAdef, unaryThetaTerm]
    have he : cexp (π * I * (((n : ℝ) + (a + 1 / 2) : ℝ) : ℂ) ^ 2 * (-conj τ + t * I) +
        2 * π * I * (((n : ℝ) + (a + 1 / 2) : ℝ) : ℂ) * ((b + 1 / 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((ν n : ℝ) : ℂ) ^ 2 * τ + 2 * π * I * ((ν n : ℝ) : ℂ) * ((b + 1 / 2 : ℝ) : ℂ)) *
          ((Real.exp (-π * (ν n) ^ 2 * (2 * y + t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      apply Complex.ext <;> simp [hνdef, hydef, pow_two] <;> ring
    rw [he]
    have hq : ((Real.sqrt (2 * y + t) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt (2 * y + t) := Real.sqrt_pos.2 (by linarith)
      exact_mod_cast this.ne'
    push_cast
    field_simp
    simp only [hνdef]; push_cast; ring
  -- the norms of `A_n`
  have hAnorm : ∀ n, ‖A n‖ = Real.exp (π * (ν n) ^ 2 * y) := by
    intro n
    simp only [hAdef]; rw [Complex.norm_exp]; congr 1
    simp [pow_two, hydef]
  -- Step 3: the integral of each term
  have hint_h : ∀ n, ∫ t in Ioi (0 : ℝ), h n t = betaFn (2 * (ν n) ^ 2 * y) / |ν n| := by
    intro n
    have := integral_exp_div_sqrt (s := (ν n) ^ 2) (y := y) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hν0 n)))) hτ
    rw [Real.sqrt_sq_eq_abs] at this
    simpa [hhdef, mul_assoc] using this
  have hh_int : ∀ n, IntegrableOn (h n) (Ioi 0) := by
    intro n
    have hb : 0 < π * (ν n) ^ 2 := by have := hν0 n; positivity
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul (1 / Real.sqrt (2 * y)))
      ?_ ?_
    · exact (by fun_prop : Measurable (h n)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have ht' : (0 : ℝ) < t := ht
      have hq : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.2 (by linarith)
      have hq' : Real.sqrt (2 * y) ≤ Real.sqrt (2 * y + t) := Real.sqrt_le_sqrt (by linarith)
      simp only [hhdef, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      calc Real.exp (-π * ν n ^ 2 * (2 * y + t)) / Real.sqrt (2 * y + t)
          ≤ Real.exp (-(π * ν n ^ 2) * t) / Real.sqrt (2 * y) := by
            refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) hq hq'
            have := mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg (ν n))) hτ.le
            nlinarith
        _ = _ := by ring
  have hG_int : ∀ n, Integrable (G n) (volume.restrict (Ioi 0)) := fun n ↦
    ((hh_int n).ofReal).const_mul _
  have hG_norm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖G n t‖ =
      Real.exp (π * (ν n) ^ 2 * y) * betaFn (2 * (ν n) ^ 2 * y) := by
    intro n
    have hnn : ∀ t ∈ Ioi (0 : ℝ), ‖G n t‖ = |ν n| * Real.exp (π * (ν n) ^ 2 * y) * h n t := by
      intro t ht
      have ht' : (0 : ℝ) < t := ht
      simp only [hGdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, hAnorm]
      rw [abs_of_nonneg (show 0 ≤ h n t by simp only [hhdef]; positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_const_mul, hint_h]
    have := abs_pos.2 (hν0 n)
    field_simp
  have hG_sum : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖G n t‖ := by
    simp_rw [hG_norm]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.exp_pos _).le
      (betaFn_nonneg (by positivity))) (fun n ↦ ?_) (summable_gauss_shift (a + 1 / 2) hτ)
    calc Real.exp (π * ν n ^ 2 * y) * betaFn (2 * ν n ^ 2 * y)
        ≤ Real.exp (π * ν n ^ 2 * y) * Real.exp (-π * (2 * ν n ^ 2 * y)) := by
          gcongr; exact betaFn_le_exp (by positivity)
      _ = Real.exp (-π * ((n : ℝ) + (a + 1 / 2)) ^ 2 * y) := by
          rw [← Real.exp_add]; congr 1; simp only [hνdef]; ring
  have hG_val : ∀ n, ∫ t in Ioi (0 : ℝ), G n t =
      ((ν n : ℝ) : ℂ) * A n * ((betaFn (2 * (ν n) ^ 2 * y) / |ν n| : ℝ) : ℂ) := by
    intro n
    simp only [hGdef]
    rw [integral_const_mul, integral_complex_ofReal, hint_h]
  -- Steps 2–6
  unfold verticalRayIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi hray,
    ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  simp_rw [hG_val]
  unfold correctionR
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  -- termwise identity
  have hcoord : coordA (a * τ - b) τ = a := by
    simp only [coordA, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero]
    rw [mul_div_assoc, div_self hτ.ne', mul_one]
  have hνn : ((n : ℝ) + 1 / 2 + a) = ν n := by simp only [hνdef]; ring
  have hsign : Real.sign ((n : ℝ) + 1 / 2) = Real.sign (ν n) := by
    rcases lt_or_gt_of_ne (hν0 n) with hn | hn
    · have h0 : (n : ℝ) < 0 := by simp only [hνdef] at hn; linarith [ha.1]
      have h0' : n ≤ -1 := by have : n < 0 := by exact_mod_cast h0
                              omega
      have h1 : (n : ℝ) + 1 / 2 < 0 := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast h0'
        linarith
      rw [Real.sign_of_neg hn, Real.sign_of_neg h1]
    · have h0 : (-1 : ℝ) < n := by simp only [hνdef] at hn; linarith [ha.2]
      have h0' : 0 ≤ n := by have : (-1 : ℤ) < n := by exact_mod_cast h0
                             omega
      have h1 : 0 < (n : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ n := by exact_mod_cast h0'
        linarith
      rw [Real.sign_of_pos hn, Real.sign_of_pos h1]
  have hE : errE ((((n : ℝ) + 1 / 2 + coordA (a * τ - b) τ) * Real.sqrt (2 * τ.im) : ℝ) : ℂ) =
      ((Real.sign (ν n) * (1 - betaFn (2 * (ν n) ^ 2 * y)) : ℝ) : ℂ) := by
    rw [hcoord, hνn, errE_eq_sgn_beta]
    have hq : 0 < Real.sqrt (2 * τ.im) := Real.sqrt_pos.2 (by linarith)
    have hs : Real.sign (ν n * Real.sqrt (2 * τ.im)) = Real.sign (ν n) := by
      rcases lt_or_gt_of_ne (hν0 n) with hn | hn
      · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_neg_of_pos hn hq)]
      · rw [Real.sign_of_pos hn, Real.sign_of_pos (mul_pos hn hq)]
    rw [hs, mul_pow, Real.sq_sqrt (by linarith)]
    congr 3; rw [hydef]; ring
  have hsgnabs : (ν n) / |ν n| = Real.sign (ν n) := by
    rcases lt_or_gt_of_ne (hν0 n) with hn | hn
    · rw [abs_of_neg hn, Real.sign_of_neg hn, div_neg, div_self (hν0 n)]
    · rw [abs_of_pos hn, Real.sign_of_pos hn, div_self (hν0 n)]
  have hAn : A n = cexp (-π * I * a ^ 2 * τ + 2 * π * I * a * (b + 1 / 2)) *
      cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * (a * τ - b)) *
      ((-1 : ℂ) ^ n * I) := by
    rw [← cexp_pi_I_half, ← Complex.exp_add, ← Complex.exp_add]
    simp only [hAdef, hνdef]; congr 1; push_cast; ring
  rw [correctionRTerm, hE, hsign, hAn]
  have hβ : ((ν n : ℝ) : ℂ) * ((betaFn (2 * ν n ^ 2 * y) / |ν n| : ℝ) : ℂ) =
      ((Real.sign (ν n) : ℝ) : ℂ) * ((betaFn (2 * ν n ^ 2 * y) : ℝ) : ℂ) := by
    rw [← hsgnabs]; push_cast; ring
  calc I * (((ν n : ℝ) : ℂ) * (cexp (-π * I * a ^ 2 * τ + 2 * π * I * a * (b + 1 / 2)) *
        cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * (a * τ - b)) *
        ((-1 : ℂ) ^ n * I)) * ((betaFn (2 * ν n ^ 2 * y) / |ν n| : ℝ) : ℂ))
      = I * I * (((ν n : ℝ) : ℂ) * ((betaFn (2 * ν n ^ 2 * y) / |ν n| : ℝ) : ℂ)) *
        (cexp (-π * I * a ^ 2 * τ + 2 * π * I * a * (b + 1 / 2)) *
        cexp (-π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * (a * τ - b)) *
        (-1 : ℂ) ^ n) := by ring
    _ = _ := by rw [hβ, I_mul_I]; push_cast; ring

/-! ## Row 2.7.5 (`p1:lem:mordell-aux`) -/

private lemma norm_add_I_mul_ge {r : ℝ} (w : ℝ) : |r| ≤ ‖(w : ℂ) + I * r‖ := by
  have h : ‖(w : ℂ) + I * r‖ = Real.sqrt (w ^ 2 + r ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  rw [h, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma add_I_mul_ne_zero {r : ℝ} (hr : r ≠ 0) (w : ℝ) : (w : ℂ) + I * r ≠ 0 := by
  intro h; have := norm_add_I_mul_ge (r := r) w; rw [h, norm_zero] at this
  exact hr (abs_nonpos_iff.1 this)

private lemma norm_cexp_pi_I_mul_sq (σ : ℂ) (w : ℝ) :
    ‖cexp (π * I * σ * (w : ℂ) ^ 2)‖ = Real.exp (-π * σ.im * w ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [pow_two]

/-- Step A of Lemma 2.7.5: the left-hand side is holomorphic in `τ`, with derivative
`∫ πiw² e^{πiτw²}/(w + ir) dw`. -/
private lemma hasDerivAt_gaussLinear {r : ℝ} (hr : r ≠ 0) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    Integrable (fun w : ℝ ↦ π * I * (w : ℂ) ^ 2 * cexp (π * I * τ₀ * (w : ℂ) ^ 2) / (w + I * r)) ∧
    HasDerivAt (fun τ ↦ ∫ w : ℝ, cexp (π * I * τ * (w : ℂ) ^ 2) / (w + I * r))
      (∫ w : ℝ, π * I * (w : ℂ) ^ 2 * cexp (π * I * τ₀ * (w : ℂ) ^ 2) / (w + I * r)) τ₀ := by
  have hr' : 0 < |r| := abs_pos.2 hr
  set δ := τ₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball : ∀ σ ∈ Metric.ball τ₀ δ, δ < σ.im := by
    intro σ hσ
    have h0 : dist σ τ₀ < δ := hσ
    rw [dist_eq_norm] at h0
    have h1 := (abs_im_le_norm (σ - τ₀)).trans_lt h0
    rw [sub_im, abs_lt] at h1; linarith
  have hb : 0 < π * δ := by positivity
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := fun σ (w : ℝ) ↦ cexp (π * I * σ * (w : ℂ) ^ 2) / (w + I * r))
    (F' := fun σ (w : ℝ) ↦ π * I * (w : ℂ) ^ 2 * cexp (π * I * σ * (w : ℂ) ^ 2) / (w + I * r))
    (bound := fun w : ℝ ↦ π * (w ^ 2 * Real.exp (-(π * δ) * w ^ 2)) / |r|)
    (Metric.ball_mem_nhds τ₀ hδ0) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ ↦ (Continuous.div (by fun_prop) (by fun_prop)
      (add_I_mul_ne_zero hr)).aestronglyMeasurable
  · refine Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : 0 < π * τ₀.im)).div_const
      |r|) ((Continuous.div (by fun_prop) (by fun_prop) (add_I_mul_ne_zero hr)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [norm_div, norm_cexp_pi_I_mul_sq]
    have := norm_add_I_mul_ge (r := r) w
    rw [show -π * τ₀.im * w ^ 2 = -(π * τ₀.im) * w ^ 2 by ring]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hr' this
  · exact (Continuous.div (by fun_prop) (by fun_prop) (add_I_mul_ne_zero hr)).aestronglyMeasurable
  · refine Eventually.of_forall fun w σ hσ ↦ ?_
    have hσ' := hball σ hσ
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_cexp_pi_I_mul_sq, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    rw [show ‖(w : ℂ)‖ ^ 2 = w ^ 2 by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    have h1 : Real.exp (-π * σ.im * w ^ 2) ≤ Real.exp (-(π * δ) * w ^ 2) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hσ'.le (mul_nonneg Real.pi_pos.le (sq_nonneg w))
      nlinarith
    have h2 := norm_add_I_mul_ge (r := r) w
    calc π * w ^ 2 * Real.exp (-π * σ.im * w ^ 2) / ‖(w : ℂ) + I * r‖
        ≤ π * w ^ 2 * Real.exp (-(π * δ) * w ^ 2) / |r| := by
          apply div_le_div₀ (by positivity) (by gcongr) hr' h2
      _ = _ := by ring
  · have hint : Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-(π * δ) * w ^ 2)) := by
      simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
    exact (hint.const_mul π).div_const _
  · refine Eventually.of_forall fun w σ _ ↦ ?_
    have h := ((hasDerivAt_id σ).mul_const (π * I * (w : ℂ) ^ 2)).cexp.div_const ((w : ℂ) + I * r)
    convert h using 1
    · funext σ; simp only [id]; ring_nf
    · simp only [id]; ring


private lemma sqrtBranch_ofReal' {r : ℝ} (hr : 0 ≤ r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [sqrtBranch, Complex.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]; norm_num

private lemma sqrtBranch_eq_cpow' (w : ℂ) : sqrtBranch w = w ^ (1 / 2 : ℂ) := by
  simp [sqrtBranch, Complex.sqrt]

/-- Step B of Lemma 2.7.5: the right-hand side is holomorphic in `τ ∈ ℍ`. -/
private lemma differentiableAt_rayLinear (r : ℝ) (hr : r ≠ 0) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    DifferentiableAt ℂ (fun τ ↦ ∫ t in Ioi (0 : ℝ),
      cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) / sqrtBranch (-I * ((0 + t * I) + τ))) τ₀ := by
  set δ := τ₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball : ∀ σ ∈ Metric.ball τ₀ δ, δ < σ.im := by
    intro σ hσ
    have h0 : dist σ τ₀ < δ := hσ
    rw [dist_eq_norm] at h0
    have h1 := (abs_im_le_norm (σ - τ₀)).trans_lt h0
    rw [sub_im, abs_lt] at h1; linarith
  have hb : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  -- the argument of the square root
  have hre : ∀ (t : ℝ) (σ : ℂ), (-I * ((0 + t * I) + σ)).re = t + σ.im := by intro t σ; simp
  have hslit : ∀ t : ℝ, 0 ≤ t → ∀ σ : ℂ, 0 < σ.im → -I * ((0 + t * I) + σ) ∈ slitPlane := by
    intro t ht σ hσ; rw [mem_slitPlane_iff]; left; rw [hre]; linarith
  have hnormw : ∀ (t : ℝ) (σ : ℂ), t + σ.im ≤ ‖-I * ((0 + t * I) + σ)‖ := by
    intro t σ; rw [← hre]; exact re_le_norm _
  have hc : ∀ t : ℝ, ‖cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I))‖ = Real.exp (-(π * r ^ 2) * t) := by
    intro t; rw [Complex.norm_exp]; congr 1; simp [pow_two]
  -- rewrite the integrand with `cpow`
  have hF : ∀ (t : ℝ) (σ : ℂ), cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) /
      sqrtBranch (-I * ((0 + t * I) + σ)) =
      cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) * (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ)) := by
    intro t σ; rw [sqrtBranch_eq_cpow', Complex.cpow_neg, div_eq_mul_inv]
  simp_rw [hF]
  have hmeas : ∀ σ : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) *
      (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ))) (volume.restrict (Ioi 0)) := fun σ ↦
    (by fun_prop : Measurable fun t : ℝ ↦ cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) *
      (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ))).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi 0))
    (F := fun σ (t : ℝ) ↦ cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) *
      (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ)))
    (F' := fun σ (t : ℝ) ↦ cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) *
      ((-(1 / 2 : ℂ)) * (-I * ((0 + t * I) + σ)) ^ (-(1 / 2 : ℂ) - 1) * (-I)))
    (bound := fun t : ℝ ↦ Real.exp (-(π * r ^ 2) * t) * (δ ^ (-(3 / 2 : ℝ))))
    (Metric.ball_mem_nhds τ₀ hδ0) (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_
  · exact hd.2.differentiableAt
  · -- integrability at `τ₀`
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).mul_const (δ ^ (-(1 / 2 : ℝ))))
      (hmeas τ₀) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, hc, show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_real]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ0
      ((by linarith : δ ≤ t + τ₀.im).trans (hnormw t τ₀)) (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
      (Real.exp_pos _).le
  · exact (by fun_prop : Measurable fun t : ℝ ↦ cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) *
      ((-(1 / 2 : ℂ)) * (-I * ((0 + t * I) + τ₀)) ^ (-(1 / 2 : ℂ) - 1) * (-I))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht σ hσ ↦ ?_)
    have ht' : (0 : ℝ) < t := ht
    have hσ' := hball σ hσ
    rw [show (-(1 / 2 : ℂ)) - 1 = ((-(3 / 2)) : ℝ) by push_cast; ring]
    simp only [norm_mul, norm_neg, norm_I, mul_one, one_mul, hc, norm_cpow_real]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h1]
    have hn : t + σ.im ≤ ‖(0 + t * I) + σ‖ := by simpa using hnormw t σ
    have h2 : ‖(0 + t * I) + σ‖ ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ0 ((by linarith : δ ≤ t + σ.im).trans hn) (by norm_num)
    have h3 : 0 ≤ ‖(0 + t * I) + σ‖ ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith [Real.exp_pos (-(π * r ^ 2) * t)]
  · exact (exp_neg_integrableOn_Ioi 0 hb).mul_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht σ hσ ↦ ?_)
    have ht' : (0 : ℝ) < t := ht
    have hσ' := hball σ hσ
    have hw : HasDerivAt (fun σ : ℂ ↦ -I * ((0 + t * I) + σ)) (-I) σ := by
      simpa using ((hasDerivAt_id σ).const_add (0 + t * I)).const_mul (-I)
    exact (hw.cpow_const (hslit t ht'.le σ (hδ0.trans hσ'))).const_mul _


/-- `∫_x^∞ f(u) du = ∫_0^∞ f(x + v) dv`. -/
private lemma setIntegral_Ioi_shift' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : ∫ u in Ioi x, f u = ∫ v in Ioi 0, f (x + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ x]
  congr 1; funext v
  simp only [indicator, mem_Ioi]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The function `g(x) = e^{-πr²x}/√x` of Step C. -/
private noncomputable def gRay (r x : ℝ) : ℝ := Real.exp (-π * r ^ 2 * x) / Real.sqrt x

private lemma integrableOn_gRay {r : ℝ} (hr : r ≠ 0) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (gRay r) (Ioi c) := by
  have hb : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi c hb).div_const (Real.sqrt c))
    ((by unfold gRay; fun_prop : Measurable (gRay r)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_))
  have hx' : c < x := hx
  have hq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [Real.norm_eq_abs, gRay, abs_of_nonneg (by positivity)]
  refine div_le_div₀ (Real.exp_pos _).le (le_of_eq (by ring_nf)) hq
    (Real.sqrt_le_sqrt hx'.le)

private lemma continuousAt_gRay (r : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (gRay r) x := by
  unfold gRay
  exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-π * r ^ 2 * x)).continuousAt).div
    Real.continuous_sqrt.continuousAt (Real.sqrt_pos.2 hx).ne'

/-- `Φ(s) = ∫_s^∞ g` has derivative `-g(s)`. -/
private lemma hasDerivAt_integral_Ioi_gRay {r : ℝ} (hr : r ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s ↦ ∫ x in Ioi s, gRay r x) (-gRay r s₀) s₀ := by
  set c := s₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcs : c < s₀ := by linarith
  have hint := integrableOn_gRay hr hc0
  have heq : (fun s ↦ ∫ x in Ioi s, gRay r x) =ᶠ[𝓝 s₀]
      fun s ↦ (∫ x in Ioi c, gRay r x) - ∫ x in c..s, gRay r x := by
    filter_upwards [lt_mem_nhds hcs] with s hs
    rw [intervalIntegral.integral_of_le hs.le, ← Ioc_union_Ioi_eq_Ioi hs.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs.le))]
    ring
  have hii : IntervalIntegrable (gRay r) volume c s₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcs.le).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter (gRay r) (𝓝 s₀) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx ↦ (continuousAt_gRay r hx).continuousWithinAt) s₀ (by simpa using hs₀)
  have h := (intervalIntegral.integral_hasDerivAt_right hii hmeas (continuousAt_gRay r hs₀)).const_sub
    (∫ x in Ioi c, gRay r x)
  exact h.congr_of_eventuallyEq heq

/-- The real function `m(s) = ∫_0^∞ e^{-πr²t}/√(t + s) dt` and its derivative. -/
private lemma hasDerivAt_mRay {r : ℝ} (hr : r ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s))
      (π * r ^ 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s₀)) -
        1 / Real.sqrt s₀) s₀ := by
  have hm : ∀ s, 0 < s → ∫ t in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s) =
      Real.exp (π * r ^ 2 * s) * ∫ x in Ioi s, gRay r x := by
    intro s hs
    rw [setIntegral_Ioi_shift' (gRay r) s, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [gRay]
    rw [show s + t = t + s by ring, mul_div_assoc', ← Real.exp_add]; congr 2; ring
  have heq : (fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s)) =ᶠ[𝓝 s₀]
      fun s ↦ Real.exp (π * r ^ 2 * s) * ∫ x in Ioi s, gRay r x := by
    filter_upwards [lt_mem_nhds hs₀] with s hs using hm s hs
  have hd := ((hasDerivAt_id s₀).const_mul (π * r ^ 2)).exp.mul (hasDerivAt_integral_Ioi_gRay hr hs₀)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hm s₀ hs₀]
  simp only [id, mul_one, gRay]
  have hq : 0 < Real.sqrt s₀ := Real.sqrt_pos.2 hs₀
  rw [show Real.exp (π * r ^ 2 * s₀) * -(Real.exp (-π * r ^ 2 * s₀) / Real.sqrt s₀) =
    -(Real.exp (π * r ^ 2 * s₀) * Real.exp (-π * r ^ 2 * s₀)) / Real.sqrt s₀ by ring,
    ← Real.exp_add, show π * r ^ 2 * s₀ + -π * r ^ 2 * s₀ = 0 by ring, Real.exp_zero]
  ring


private lemma integrable_gaussLinear {r : ℝ} (hr : r ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    Integrable (fun w : ℝ ↦ cexp (π * I * τ * (w : ℂ) ^ 2) / (w + I * r)) := by
  have hr' : 0 < |r| := abs_pos.2 hr
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : 0 < π * τ.im)).div_const
    |r|) ((Continuous.div (by fun_prop) (by fun_prop) (add_I_mul_ne_zero hr)).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_div, norm_cexp_pi_I_mul_sq, show -π * τ.im * w ^ 2 = -(π * τ.im) * w ^ 2 by ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hr' (norm_add_I_mul_ge w)

private lemma cexp_pi_I_mul_I_sq (s w : ℝ) :
    cexp (π * I * ((s : ℂ) * I) * (w : ℂ) ^ 2) = ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; linear_combination (π * s * (w : ℂ) ^ 2) * I_sq

private lemma integral_gauss_s {s : ℝ} (hs : 0 < s) :
    ∫ w : ℝ, ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ) = ((1 / Real.sqrt s : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, integral_gaussian]
  congr 1
  rw [show π / (π * s) = 1 / s by field_simp, Real.sqrt_div' _ hs.le, Real.sqrt_one]

private lemma integral_odd_gauss (s : ℝ) :
    ∫ w : ℝ, (w : ℂ) * ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ) = 0 := by
  set f : ℝ → ℂ := fun w ↦ (w : ℂ) * ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ) with hf
  have h := integral_neg_eq_self f volume
  have h2 : ∫ x, f (-x) = -∫ x, f x := by
    rw [← integral_neg]; congr 1; funext x; simp only [hf, neg_sq]; push_cast; ring
  rw [h2] at h
  linear_combination -h / 2


/-- **Lemma 2.7.5** (`p1:lem:mordell-aux`, Zwegers 1.18). For `r ∈ ℝ \ {0}`, `τ ∈ ℍ`,
`∫_ℝ e^{πiτw²} / (w + ir) dw = -πr ∫_0^{i∞} e^{πir²z} / √(-i(z + τ)) dz`. -/
theorem gaussian_over_linear {r : ℝ} (hr : r ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ w : ℝ, cexp (π * I * τ * (w : ℂ) ^ 2) / (w + I * r) =
      -π * r * verticalRayIntegral
        (fun z ↦ cexp (π * I * (r : ℂ) ^ 2 * z) / sqrtBranch (-I * (z + τ))) 0 := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  set Lf : ℂ → ℂ := fun τ ↦ ∫ w : ℝ, cexp (π * I * τ * (w : ℂ) ^ 2) / (w + I * r) with hLf
  set Kf : ℂ → ℂ := fun τ ↦ -π * r * verticalRayIntegral
    (fun z ↦ cexp (π * I * (r : ℂ) ^ 2 * z) / sqrtBranch (-I * (z + τ))) 0 with hKf
  show Lf τ = Kf τ
  have hb : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  have hr' : 0 < |r| := abs_pos.2 hr
  -- the real function `m`
  set m : ℝ → ℝ := fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s)
    with hmdef
  have hKm : ∀ s : ℝ, 0 < s → Kf (s * I) = -π * r * I * ((m s : ℝ) : ℂ) := by
    intro s hs
    simp only [hKf, verticalRayIntegral, hmdef]
    rw [← integral_complex_ofReal]
    have : ∫ t in Ioi (0 : ℝ), cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) /
        sqrtBranch (-I * ((0 + t * I) + s * I)) =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht' : (0 : ℝ) < t := ht
      have h1 : -I * ((0 + t * I) + s * I) = ((t + s : ℝ) : ℂ) := by
        push_cast; linear_combination (-(t : ℂ) - s) * I_sq
      have h2 : cexp (π * I * (r : ℂ) ^ 2 * (0 + t * I)) = ((Real.exp (-π * r ^ 2 * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; linear_combination (π * r ^ 2 * t) * I_sq
      rw [h1, h2, sqrtBranch_ofReal' (by linarith)]
      push_cast; ring
    rw [this]; ring
  -- Step C: the ODE on the imaginary axis
  have hℓ : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ ↦ Lf (s * I))
      (π * r ^ 2 * Lf (s * I) + π * I * r / Real.sqrt s) s := by
    intro s hs
    have hsI : 0 < ((s : ℂ) * I).im := by simpa using hs
    obtain ⟨hIF', hd⟩ := hasDerivAt_gaussLinear hr hsI
    have hin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
    refine (hd.comp s hin).congr_deriv ?_
    have hIF := integrable_gaussLinear hr hsI
    -- pointwise identity
    have hpt : ∀ w : ℝ, π * I * (w : ℂ) ^ 2 * cexp (π * I * ((s : ℂ) * I) * (w : ℂ) ^ 2) /
        (w + I * r) * I - π * r ^ 2 * (cexp (π * I * ((s : ℂ) * I) * (w : ℂ) ^ 2) / (w + I * r)) =
        -π * ((w : ℂ) * ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ)) +
          π * I * r * ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ) := by
      intro w
      rw [cexp_pi_I_mul_I_sq]
      have hne := add_I_mul_ne_zero hr w
      set e : ℂ := ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ)
      have hnum : π * I * (w : ℂ) ^ 2 * I - π * (r : ℂ) ^ 2 =
          -π * (((w : ℂ) + I * r) * ((w : ℂ) - I * r)) := by
        linear_combination (π * ((w : ℂ) ^ 2 - (r : ℂ) ^ 2)) * I_sq
      calc π * I * (w : ℂ) ^ 2 * e / (w + I * r) * I - π * r ^ 2 * (e / (w + I * r))
          = e * ((π * I * (w : ℂ) ^ 2 * I - π * (r : ℂ) ^ 2) / (w + I * r)) := by ring
        _ = e * (-π * ((w : ℂ) - I * r)) := by
            rw [hnum]; congr 1; field_simp
        _ = _ := by ring
    have hodd := integral_odd_gauss s
    have hgauss := integral_gauss_s hs
    have hI1 : Integrable (fun w : ℝ ↦ (w : ℂ) * ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ)) := by
      have := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < π * s)).ofReal (𝕜 := ℂ)
      simpa using this
    have hI2 : Integrable (fun w : ℝ ↦ ((Real.exp (-(π * s) * w ^ 2) : ℝ) : ℂ)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < π * s)).ofReal
    have key : (∫ w : ℝ, π * I * (w : ℂ) ^ 2 * cexp (π * I * ((s : ℂ) * I) * (w : ℂ) ^ 2) /
        (w + I * r)) * I - π * r ^ 2 * Lf (s * I) = π * I * r / Real.sqrt s := by
      simp only [hLf]
      rw [← integral_mul_const, ← integral_const_mul, ← integral_sub (hIF'.mul_const I)
        (hIF.const_mul _)]
      simp_rw [hpt]
      rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
        hodd, hgauss]
      push_cast; ring
    linear_combination key
  have hκ : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ ↦ Kf (s * I))
      (π * r ^ 2 * Kf (s * I) + π * r * I / Real.sqrt s) s := by
    intro s hs
    have hd := ((hasDerivAt_mRay hr hs).ofReal_comp).const_mul (-π * r * I)
    have heq : (fun s : ℝ ↦ Kf (s * I)) =ᶠ[𝓝 s] fun s ↦ -π * r * I * ((m s : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hs] with t ht using hKm t ht
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [hKm s hs]
    simp only [hmdef]
    push_cast; ring
  -- `E(s) = e^{-πr²s} (ℓ(s) - κ(s))` is constant
  set D : ℝ → ℂ := fun s ↦ Lf (s * I) - Kf (s * I) with hDdef
  set E : ℝ → ℂ := fun s ↦ ((Real.exp (-(π * r ^ 2) * s) : ℝ) : ℂ) * D s with hEdef
  have hE' : ∀ s : ℝ, 0 < s → HasDerivAt E 0 s := by
    intro s hs
    have hD : HasDerivAt D (π * r ^ 2 * D s) s := by
      have := (hℓ s hs).sub (hκ s hs)
      refine this.congr_deriv ?_
      simp only [hDdef]; ring
    have hX : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-(π * r ^ 2) * s) : ℝ) : ℂ))
        (((Real.exp (-(π * r ^ 2) * s) * (-(π * r ^ 2) * 1) : ℝ) : ℂ)) s :=
      (((hasDerivAt_id s).const_mul (-(π * r ^ 2))).exp).ofReal_comp
    refine (hX.mul hD).congr_deriv ?_
    push_cast; ring
  have hEconst : ∀ s : ℝ, 0 < s → E s = E 1 := fun s hs ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ (hE' x hx).differentiableAt.differentiableWithinAt)
      (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ (hE' x hx).deriv) (show s ∈ Ioi (0 : ℝ) from hs)
      (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
  -- decay
  have hℓb : ∀ s : ℝ, 0 < s → ‖Lf (s * I)‖ ≤ s ^ (-(1 / 2 : ℝ)) / |r| := by
    intro s hs
    have hint : Integrable (fun w : ℝ ↦ Real.exp (-(π * s) * w ^ 2) / |r|) :=
      (integrable_exp_neg_mul_sq (by positivity)).div_const _
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun w ↦ ?_)).trans (le_of_eq ?_)
    · rw [norm_div, cexp_pi_I_mul_I_sq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hr' (norm_add_I_mul_ge w)
    · rw [integral_div, integral_gaussian, show π / (π * s) = 1 / s by field_simp,
        Real.sqrt_div' _ hs.le, Real.sqrt_one, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, one_div]
  have hκb : ∀ s : ℝ, 0 < s → ‖Kf (s * I)‖ ≤ s ^ (-(1 / 2 : ℝ)) / |r| := by
    intro s hs
    have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have hm0 : 0 ≤ m s := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by positivity
    have hmle : m s ≤ (1 / Real.sqrt s) * (1 / (π * r ^ 2)) := by
      have hexp := integral_exp_mul_Ioi (a := -(π * r ^ 2)) (by linarith) 0
      simp only [mul_zero, Real.exp_zero] at hexp
      have hpt : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s) ≤
          (1 / Real.sqrt s) * Real.exp (-(π * r ^ 2) * t) := by
        intro t ht
        have ht' : (0 : ℝ) < t := ht
        calc Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s)
            ≤ Real.exp (-π * r ^ 2 * t) / Real.sqrt s :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hq (Real.sqrt_le_sqrt (by linarith))
          _ = _ := by ring_nf
      calc m s ≤ ∫ t in Ioi (0 : ℝ), (1 / Real.sqrt s) * Real.exp (-(π * r ^ 2) * t) := by
            refine setIntegral_mono_on ?_ ((exp_neg_integrableOn_Ioi 0 hb).const_mul _)
              measurableSet_Ioi hpt
            refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul (1 / Real.sqrt s))
              ((by fun_prop : Measurable fun t : ℝ ↦
                Real.exp (-π * r ^ 2 * t) / Real.sqrt (t + s)).aestronglyMeasurable)
              ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
            have ht' : (0 : ℝ) < t := ht
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hpt t ht
        _ = _ := by rw [integral_const_mul, hexp]; ring
    rw [hKm s hs, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_nonneg hm0, mul_one, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow]
    calc π * |r| * m s ≤ π * |r| * ((1 / Real.sqrt s) * (1 / (π * r ^ 2))) := by gcongr
      _ = (Real.sqrt s)⁻¹ / |r| := by
          rw [← sq_abs r]; field_simp
  have hElim : Tendsto E atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ 2 * (s ^ (-(1 / 2 : ℝ)) / |r|)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).div_const |r|).const_mul 2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [hEdef, hDdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(π * r ^ 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := norm_sub_le (Lf (s * I)) (Kf (s * I))
    have h3 := hℓb s hs
    have h4 := hκb s hs
    calc Real.exp (-(π * r ^ 2) * s) * ‖Lf (s * I) - Kf (s * I)‖
        ≤ 1 * ‖Lf (s * I) - Kf (s * I)‖ := by gcongr
      _ ≤ _ := by linarith
  have hE1 : E 1 = 0 := by
    have : Tendsto E atTop (𝓝 (E 1)) := tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop 0] with s hs using (hEconst s hs).symm)
    exact tendsto_nhds_unique this hElim
  have hax : ∀ s : ℝ, 0 < s → Lf (s * I) = Kf (s * I) := by
    intro s hs
    have h := hEconst s hs
    rw [hE1] at h
    simp only [hEdef, hDdef, mul_eq_zero, ofReal_eq_zero, (Real.exp_pos _).ne', false_or] at h
    exact sub_eq_zero.1 h
  -- Step D: the identity theorem
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hLd : DifferentiableOn ℂ Lf U := fun σ hσ ↦
    (hasDerivAt_gaussLinear hr hσ).2.differentiableAt.differentiableWithinAt
  have hKd : DifferentiableOn ℂ Kf U := fun σ hσ ↦ by
    simp only [hKf, verticalRayIntegral]
    exact ((differentiableAt_rayLinear r hr hσ).const_mul I).const_mul _ |>.differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] I, Lf z = Kf z := by
    have ht : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝[≠] (1 : ℝ)) (𝓝[≠] I) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * I)) :=
          ((continuous_ofReal.mul continuous_const).tendsto (1 : ℝ))
        rw [ofReal_one, one_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro h
        apply hs
        have := congrArg Complex.im h
        simpa using this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs
      using hax s hs
  exact (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hKd.analyticOnNhd hUo)
    (convex_halfSpace_im_gt 0).isPreconnected (show I ∈ U by simp [hU]) hfreq hτ

/-! ## Row 2.7.6 (`p1:lem:ML`) -/

/-- `J_N = ∮_{∂S_N} |G(w)| |dw|` for the square `S_N` with vertices `±N ± iN` (Lemma 2.7.6). -/
noncomputable def squareBoundaryAbsIntegral (G : ℂ → ℂ) (N : ℝ) : ℝ :=
  (∫ x in -N..N, ‖G (x - N * I)‖) + (∫ y in -N..N, ‖G (N + y * I)‖) +
    (∫ x in -N..N, ‖G (x + N * I)‖) + (∫ y in -N..N, ‖G (-N + y * I)‖)

/-- A set with finitely many points in every ball is closed. -/
private lemma isClosed_of_locFinite {P : Set ℂ} (hPfin : ∀ R : ℝ, (P ∩ Metric.closedBall 0 R).Finite) :
    IsClosed P := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  set F := P ∩ Metric.closedBall 0 (‖x‖ + 1)
  have hFc : IsClosed F := (hPfin _).isClosed
  have hxF : x ∉ F := fun h ↦ hx h.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFc.isOpen_compl x hxF
  refine ⟨min ε 1, lt_min hε one_pos, fun y hy hyP ↦ ?_⟩
  have hy1 : dist y x < ε := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : dist y x < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  apply hball hy1
  refine ⟨hyP, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have := norm_le_norm_add_norm_sub' y x
  rw [dist_eq_norm] at hy2
  linarith [norm_sub_rev y x]

/-- The residue of `G(w)/(w - z)` at a simple pole `p ≠ z` of `G`. -/
private lemma hasSimplePoleResidue_div_sub {G : ℂ → ℂ} {p z r : ℂ} (hpz : p ≠ z) {s : Set ℂ}
    (hs : s ⊆ {p}ᶜ) (h : HasSimplePoleResidueWithin G {p}ᶜ p r) :
    HasSimplePoleResidueWithin (fun w ↦ G w / (w - z)) s p (r / (p - z)) := by
  obtain ⟨L, hL⟩ := h
  have hpz' : p - z ≠ 0 := sub_ne_zero.2 hpz
  refine ⟨L / (p - z) - r / (p - z) ^ 2, ?_⟩
  have hL' := hL.mono_left (nhdsWithin_mono p hs)
  have hcont : Tendsto (fun w ↦ 1 / (w - z)) (𝓝[s] p) (𝓝 (1 / (p - z))) :=
    ((continuousAt_const.div (continuousAt_id.sub continuousAt_const) hpz').tendsto).mono_left
      nhdsWithin_le_nhds
  have hlim := (hcont.mul hL').sub (hcont.const_mul (r / (p - z)))
  have hev : ∀ᶠ w in 𝓝[s] p, 1 / (w - z) * (G w - r / (w - p)) - r / (p - z) * (1 / (w - z)) =
      G w / (w - z) - r / (p - z) / (w - p) := by
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_id.sub continuousAt_const).eventually_ne hpz' |>.filter_mono
        nhdsWithin_le_nhds] with w hw hwz
    have hwp : w - p ≠ 0 := sub_ne_zero.2 (hs hw)
    have hwz' : w - z ≠ 0 := by simpa using hwz
    field_simp
    ring
  have hval : 1 / (p - z) * L - r / (p - z) * (1 / (p - z)) = L / (p - z) - r / (p - z) ^ 2 := by
    field_simp
  rw [hval] at hlim
  exact hlim.congr' hev


/-- The residue of `G(w)/(w - z)` at `z`, for `G` holomorphic at `z`. -/
private lemma hasSimplePoleResidue_div_self {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℂ G z)
    {s : Set ℂ} (hs : s ⊆ {z}ᶜ) :
    HasSimplePoleResidueWithin (fun w ↦ G w / (w - z)) s z (G z) := by
  refine ⟨deriv G z, ?_⟩
  have h := hG.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono z hs)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hwz : w - z ≠ 0 := sub_ne_zero.2 (hs hw)
  rw [slope_def_field]; field_simp

/-- `‖∫_a^b f‖ ≤ (2/N) ∫_a^b ‖g‖` when `‖f‖ ≤ (2/N)‖g‖` on `[a, b]`. -/
private lemma norm_side_le {f g : ℝ → ℂ} {a b N : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, ‖f t‖ ≤ 2 / N * ‖g t‖) :
    ‖∫ t in a..b, f t‖ ≤ 2 / N * ∫ t in a..b, ‖g t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun t ht ↦ h t (Ioc_subset_Icc_self ht)) ?_
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact continuousOn_const.mul hg.norm

/-- **Lemma 2.7.6** (`p1:lem:ML`). Let `P ⊆ iℝ` have finitely many points in every bounded
set, `G` holomorphic on `ℂ \ P` with a simple pole of residue `res p` at each `p ∈ P`
(equation `(eq:simplepole)`). Let `N` range over an unbounded set of positive reals for which
`∂S_N` avoids `P`, and suppose `J_N = o(N)`. Then for every `z ∉ P`,
`G(z) = Σ*_p Res_{w=p} G / (z - p)`, the limit of the sums over the poles inside `S_N`. -/
theorem mittagLeffler_squares {P : Set ℂ} (hPi : ∀ p ∈ P, p.re = 0)
    (hPfin : ∀ R : ℝ, (P ∩ Metric.closedBall 0 R).Finite)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Pᶜ) (res : ℂ → ℂ)
    (hres : ∀ p ∈ P, HasSimplePoleResidueWithin G {p}ᶜ p (res p))
    {Ns : Set ℝ} (hNs : ¬ BddAbove Ns) (hNpos : ∀ N ∈ Ns, 0 < N)
    (hNavoid : ∀ N ∈ Ns, ∀ p ∈ P, |p.im| ≠ N)
    (hJ : (fun N ↦ squareBoundaryAbsIntegral G N) =o[atTop ⊓ 𝓟 Ns] (fun N ↦ N))
    {z : ℂ} (hz : z ∉ P) :
    Tendsto (fun N ↦ ∑ᶠ p ∈ P ∩ {w : ℂ | |w.re| < N ∧ |w.im| < N}, res p / (z - p))
      (atTop ⊓ 𝓟 Ns) (𝓝 (G z)) := by
  have hPc := isClosed_of_locFinite hPfin
  have hGd : ∀ w ∉ P, DifferentiableAt ℂ G w := fun w hw ↦
    hG.differentiableAt (hPc.isOpen_compl.mem_nhds hw)
  -- the key estimate
  have key : ∀ N ∈ Ns, 2 * ‖z‖ + 1 < N →
      ‖G z - ∑ᶠ p ∈ P ∩ {w : ℂ | |w.re| < N ∧ |w.im| < N}, res p / (z - p)‖ ≤
        squareBoundaryAbsIntegral G N / (π * N) := by
    intro N hN hNz
    have hN0 : 0 < N := hNpos N hN
    have hzre : |z.re| < N := (abs_re_le_norm z).trans_lt (by linarith [norm_nonneg z])
    have hzim : |z.im| < N := (abs_im_le_norm z).trans_lt (by linarith [norm_nonneg z])
    classical
    set SN : Finset ℂ := (hPfin (2 * N)).toFinset.filter fun p ↦ |p.re| < N ∧ |p.im| < N
      with hSNdef
    have hSN : ∀ p, p ∈ SN ↔ p ∈ P ∧ |p.re| < N ∧ |p.im| < N := by
      intro p
      simp only [hSNdef, Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨⟨hp, -⟩, h⟩; exact ⟨hp, h⟩
      · rintro ⟨hp, h1, h2⟩
        refine ⟨⟨hp, ?_⟩, h1, h2⟩
        have := Complex.norm_le_abs_re_add_abs_im p
        linarith
    have hfin : ∑ᶠ p ∈ P ∩ {w : ℂ | |w.re| < N ∧ |w.im| < N}, res p / (z - p) =
        ∑ p ∈ SN, res p / (z - p) := by
      rw [← finsum_mem_coe_finset]; congr 1; ext p; simp [hSN]
    rw [hfin]
    have hzSN : z ∉ SN := fun h ↦ hz ((hSN z).1 h).1
    set S : Finset ℂ := insert z SN with hSdef
    set r : ℂ → ℂ := fun w ↦ if w = z then G z else res w / (w - z) with hrdef
    set H : ℂ → ℂ := fun w ↦ G w / (w - z) with hHdef
    -- points of the closed square outside `S` are regular
    have hreg : ∀ w ∈ Icc (-N) N ×ℂ Icc (-N) N \ (S : Set ℂ), w ∉ P ∧ w ≠ z := by
      intro w hw
      obtain ⟨⟨hre, him⟩, hwS⟩ := hw
      have hwS' : w ∉ S := hwS
      refine ⟨fun hwP ↦ hwS' ?_, fun h ↦ hwS' (by rw [h]; exact Finset.mem_insert_self _ _)⟩
      refine Finset.mem_insert_of_mem ((hSN w).2 ⟨hwP, ?_, ?_⟩)
      · rw [hPi w hwP, abs_zero]; exact hN0
      · have h1 : |w.im| ≤ N := abs_le.2 ⟨him.1, him.2⟩
        exact lt_of_le_of_ne h1 (hNavoid N hN w hwP)
    have hrect := rect_residue_simple_poles_interior (a := -N) (b := N) (c := -N) (d := N)
      (by linarith) (by linarith) S
      (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨abs_lt.1 hzre, abs_lt.1 hzim⟩
        · obtain ⟨-, h1, h2⟩ := (hSN p).1 hp
          exact ⟨abs_lt.1 h1, abs_lt.1 h2⟩)
      H
      (by
        intro w hw
        obtain ⟨hwP, hwz⟩ := hreg w hw
        exact ((hGd w hwP).continuousAt.div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.2 hwz)).continuousWithinAt)
      (by
        intro w hw
        have hw' : w ∈ Icc (-N) N ×ℂ Icc (-N) N \ (S : Set ℂ) :=
          ⟨⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩, hw.2⟩
        obtain ⟨hwP, hwz⟩ := hreg w hw'
        exact (hGd w hwP).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.2 hwz))
      r
      (by
        intro p hp
        have hsub : Icc (-N) N ×ℂ Icc (-N) N \ (S : Set ℂ) ⊆ {p}ᶜ := fun w hw hwp ↦
          hw.2 (by rw [mem_singleton_iff.1 hwp]; exact hp)
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · simp only [hrdef, if_pos rfl]
          exact hasSimplePoleResidue_div_self (hGd p hz) hsub
        · have hpz : p ≠ z := fun h ↦ hzSN (h ▸ hp')
          simp only [hrdef, if_neg hpz]
          exact hasSimplePoleResidue_div_sub hpz hsub (hres p ((hSN p).1 hp').1))
    rw [hSdef, Finset.sum_insert hzSN] at hrect
    simp only [hrdef, ite_true] at hrect
    have hsum : ∑ x ∈ SN, (if x = z then G z else res x / (x - z)) = -∑ p ∈ SN, res p / (z - p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpz : p ≠ z := fun h ↦ hzSN (h ▸ hp)
      have hpz' : p - z ≠ 0 := sub_ne_zero.2 hpz
      have hzp' : z - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpz)
      rw [if_neg hpz]; field_simp; ring
    rw [hsum] at hrect
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have heq : G z - ∑ p ∈ SN, res p / (z - p) = rectBoundaryIntegral H (-N) N (-N) N / (2 * π * I) := by
      rw [hrect]; field_simp; ring
    rw [heq, norm_div]
    have hnπ : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [hnπ]
    -- the boundary estimate
    have hbd : ∀ w : ℂ, N ≤ ‖w‖ → w ∉ P → ‖H w‖ ≤ 2 / N * ‖G w‖ := by
      intro w hw _
      have hwz : N / 2 ≤ ‖w - z‖ := by
        have := norm_sub_norm_le w z
        linarith [norm_nonneg z]
      simp only [hHdef, norm_div]
      rw [div_le_iff₀ (by linarith), show 2 / N * ‖G w‖ * ‖w - z‖ = ‖G w‖ * (2 / N * ‖w - z‖) by ring]
      have : 1 ≤ 2 / N * ‖w - z‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hN0]; linarith
      nlinarith [norm_nonneg (G w)]
    have hcontG : ContinuousOn G Pᶜ := hG.continuousOn
    -- the four sides avoid `P`
    have hhor : ∀ (c : ℝ), |c| = N → ∀ x : ℝ, (x : ℂ) + c * I ∉ P := by
      intro c hc x hxP
      have := hNavoid N hN _ hxP
      apply this; simpa using hc
    have hver : ∀ (c : ℝ), |c| = N → ∀ y : ℝ, (c : ℂ) + y * I ∉ P := by
      intro c hc y hyP
      have := hPi _ hyP
      simp at this
      rw [this, abs_zero] at hc; linarith
    have hnorm_hor : ∀ (c : ℝ), |c| = N → ∀ x : ℝ, N ≤ ‖(x : ℂ) + c * I‖ := by
      intro c hc x
      have := abs_im_le_norm ((x : ℂ) + c * I); simp at this; linarith
    have hnorm_ver : ∀ (c : ℝ), |c| = N → ∀ y : ℝ, N ≤ ‖(c : ℂ) + y * I‖ := by
      intro c hc y
      have := abs_re_le_norm ((c : ℂ) + y * I); simp at this; linarith
    have hcont_hor : ∀ (c : ℝ), |c| = N → ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + c * I)) (Icc (-N) N) :=
      fun c hc ↦ (hcontG.comp_continuous (by fun_prop) (hhor c hc)).continuousOn
    have hcont_ver : ∀ (c : ℝ), |c| = N → ContinuousOn (fun y : ℝ ↦ G ((c : ℂ) + y * I)) (Icc (-N) N) :=
      fun c hc ↦ (hcontG.comp_continuous (by fun_prop) (hver c hc)).continuousOn
    have habsN : |N| = N := abs_of_pos hN0
    have habsN' : |-N| = N := by rw [abs_neg, habsN]
    have hle : -N ≤ N := by linarith
    have s1 := norm_side_le hle (hcont_hor (-N) habsN') fun x _ ↦
      hbd _ (hnorm_hor (-N) habsN' x) (hhor (-N) habsN' x)
    have s2 := norm_side_le hle (hcont_ver N habsN) fun y _ ↦
      hbd _ (hnorm_ver N habsN y) (hver N habsN y)
    have s3 := norm_side_le hle (hcont_hor N habsN) fun x _ ↦
      hbd _ (hnorm_hor N habsN x) (hhor N habsN x)
    have s4 := norm_side_le hle (hcont_ver (-N) habsN') fun y _ ↦
      hbd _ (hnorm_ver (-N) habsN' y) (hver (-N) habsN' y)
    have hrb : ‖rectBoundaryIntegral H (-N) N (-N) N‖ ≤ 2 / N * squareBoundaryAbsIntegral G N := by
      unfold rectBoundaryIntegral squareBoundaryAbsIntegral
      have e1 : ∀ x : ℝ, (x : ℂ) + ((-N : ℝ) : ℂ) * I = x - N * I := fun x ↦ by push_cast; ring
      have e2 : ∀ y : ℝ, (((-N : ℝ) : ℂ) + y * I) = -N + y * I := fun y ↦ by push_cast; ring
      simp only [e1, e2] at s1 s4 ⊢
      have h4 : ∀ a b c d : ℂ, ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
        calc ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
          _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      refine (h4 _ _ _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_mul, norm_I, one_mul]
      linarith
    have hJ0 : 0 ≤ squareBoundaryAbsIntegral G N := by
      unfold squareBoundaryAbsIntegral
      have := fun f : ℝ → ℝ ↦ fun (hf : ∀ t, 0 ≤ f t) ↦
        intervalIntegral.integral_nonneg (μ := volume) hle (fun t _ ↦ hf t)
      have a1 := this _ (fun t ↦ norm_nonneg (G (t - N * I)))
      have a2 := this _ (fun t ↦ norm_nonneg (G (N + t * I)))
      have a3 := this _ (fun t ↦ norm_nonneg (G (t + N * I)))
      have a4 := this _ (fun t ↦ norm_nonneg (G (-N + t * I)))
      linarith
    calc ‖rectBoundaryIntegral H (-N) N (-N) N‖ / (2 * π)
        ≤ 2 / N * squareBoundaryAbsIntegral G N / (2 * π) := by gcongr
      _ = squareBoundaryAbsIntegral G N / (π * N) := by field_simp
  -- conclude
  have hlim : Tendsto (fun N ↦ squareBoundaryAbsIntegral G N / (π * N)) (atTop ⊓ 𝓟 Ns) (𝓝 0) := by
    have := (hJ.tendsto_div_nhds_zero).div_const π
    rw [zero_div] at this
    refine this.congr fun N ↦ ?_
    field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ N in atTop ⊓ 𝓟 Ns, N ∈ Ns ∧ 2 * ‖z‖ + 1 < N := by
    refine Filter.eventually_inf_principal.2 ?_
    filter_upwards [eventually_gt_atTop (2 * ‖z‖ + 1)] with N hN hNs using ⟨hNs, hN⟩
  filter_upwards [hev] with N hN
  rw [norm_norm, norm_sub_rev]
  exact key N hN.1 hN.2

/-! ## Row 2.7.7 (`p1:lem:hypPF`) -/

/-- `∫_{-N}^{N} e^{-α|x|} dx ≤ 2/α`. -/
private lemma integral_exp_neg_abs_le {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N) :
    ∫ x in -N..N, Real.exp (-α * |x|) ≤ 2 / α := by
  have hsplit : ∫ x in -N..N, Real.exp (-α * |x|) =
      (∫ x in -N..0, Real.exp (-α * |x|)) + ∫ x in (0 : ℝ)..N, Real.exp (-α * |x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hneg : ∫ x in -N..0, Real.exp (-α * |x|) = ∫ x in (0 : ℝ)..N, Real.exp (-α * |x|) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := N) (fun x ↦ Real.exp (-α * |x|))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have hpos : ∫ x in (0 : ℝ)..N, Real.exp (-α * |x|) = (1 - Real.exp (-α * N)) / α := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ Real.exp (-α * x)) (fun x hx ↦ by
      rw [uIcc_of_le hN] at hx; simp only [abs_of_nonneg hx.1])]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) N, HasDerivAt (fun x ↦ -Real.exp (-α * x) / α)
        (Real.exp (-α * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun x ↦ Real.exp (-α * x)) (Real.exp (-α * x) * (-α)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-α)).exp
      have := h1.neg.div_const α
      refine (this.congr_deriv ?_)
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hsplit, hneg, hpos, ← add_div]
  apply div_le_div_of_nonneg_right _ hα.le
  have : 0 < Real.exp (-α * N) := Real.exp_pos _
  linarith

/-- `N e^{-αN} ≤ 1/α`. -/
private lemma mul_exp_neg_le {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N) :
    N * Real.exp (-α * N) ≤ 1 / α := by
  have h := Real.add_one_le_exp (α * N)
  have h2 : Real.exp (α * N) * Real.exp (-α * N) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have h3 : 0 < Real.exp (-α * N) := Real.exp_pos _
  rw [le_div_iff₀ hα]
  nlinarith

/-- If `G` decays like `A e^{-α|x|}` on the horizontal sides of `S_N` and like `B e^{-αN}` on the
vertical sides, then `J_N ≤ 4(A + B)/α`. -/
private lemma squareBoundaryAbsIntegral_le {G : ℂ → ℂ} {N A B α : ℝ} (hN : 0 ≤ N) (hα : 0 < α)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : ∀ x ∈ Icc (-N) N, ‖G (x - N * I)‖ ≤ A * Real.exp (-α * |x|) ∧
      ‖G (x + N * I)‖ ≤ A * Real.exp (-α * |x|))
    (hv : ∀ y ∈ Icc (-N) N, ‖G (N + y * I)‖ ≤ B * Real.exp (-α * N) ∧
      ‖G (-N + y * I)‖ ≤ B * Real.exp (-α * N)) :
    squareBoundaryAbsIntegral G N ≤ 4 * (A + B) / α := by
  have hle : -N ≤ N := by linarith
  have mono : ∀ (f g : ℝ → ℝ), (∀ x ∈ Icc (-N) N, f x ≤ g x) → (∀ x, 0 ≤ f x) →
      IntervalIntegrable g volume (-N) N → ∫ x in -N..N, f x ≤ ∫ x in -N..N, g x := by
    intro f g hfg hf0 hg
    by_cases hf : IntervalIntegrable f volume (-N) N
    · exact intervalIntegral.integral_mono_on hle hf hg hfg
    · rw [intervalIntegral.integral_undef hf]
      exact intervalIntegral.integral_nonneg hle fun x hx ↦ (hf0 x).trans (hfg x hx)
  have hgi : IntervalIntegrable (fun x : ℝ ↦ A * Real.exp (-α * |x|)) volume (-N) N :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hci : IntervalIntegrable (fun _ : ℝ ↦ B * Real.exp (-α * N)) volume (-N) N :=
    intervalIntegrable_const
  have h1 := mono _ _ (fun x hx ↦ (hh x hx).1) (fun _ ↦ norm_nonneg _) hgi
  have h3 := mono _ _ (fun x hx ↦ (hh x hx).2) (fun _ ↦ norm_nonneg _) hgi
  have h2 := mono _ _ (fun y hy ↦ (hv y hy).1) (fun _ ↦ norm_nonneg _) hci
  have h4 := mono _ _ (fun y hy ↦ (hv y hy).2) (fun _ ↦ norm_nonneg _) hci
  have hI := integral_exp_neg_abs_le hα hN
  have hA' : ∫ x in -N..N, A * Real.exp (-α * |x|) ≤ A * (2 / α) := by
    rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hI hA
  have hB' : ∫ _ in -N..N, B * Real.exp (-α * N) ≤ B * (2 / α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have := mul_exp_neg_le hα hN
    calc (N - -N) * (B * Real.exp (-α * N)) = 2 * B * (N * Real.exp (-α * N)) := by ring
      _ ≤ 2 * B * (1 / α) := by gcongr
      _ = B * (2 / α) := by ring
  unfold squareBoundaryAbsIntegral
  have : 4 * (A + B) / α = A * (2 / α) + B * (2 / α) + A * (2 / α) + B * (2 / α) := by ring
  rw [this]
  linarith


private lemma squareBoundaryAbsIntegral_nonneg (G : ℂ → ℂ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ squareBoundaryAbsIntegral G N := by
  have hle : -N ≤ N := by linarith
  unfold squareBoundaryAbsIntegral
  have a1 := intervalIntegral.integral_nonneg (μ := volume) hle
    (fun t _ ↦ norm_nonneg (G (t - N * I)))
  have a2 := intervalIntegral.integral_nonneg (μ := volume) hle
    (fun t _ ↦ norm_nonneg (G (N + t * I)))
  have a3 := intervalIntegral.integral_nonneg (μ := volume) hle
    (fun t _ ↦ norm_nonneg (G (t + N * I)))
  have a4 := intervalIntegral.integral_nonneg (μ := volume) hle
    (fun t _ ↦ norm_nonneg (G (-N + t * I)))
  linarith

/-- Lemma 2.7.6 for poles at `i(n + κ)/d`, `n ∉ E`, summed over integer intervals. -/
private lemma mittagLeffler_lattice {d κ : ℝ} (hd : 0 < d) {G : ℂ → ℂ} {ρ : ℤ → ℂ}
    (E : Finset ℤ)
    (hG : DifferentiableOn ℂ G {w | ∀ n : ℤ, n ∉ E → w ≠ I * ((((n : ℝ) + κ) / d : ℝ) : ℂ)})
    (hres : ∀ n : ℤ, n ∉ E → HasSimplePoleResidueWithin G
      {I * ((((n : ℝ) + κ) / d : ℝ) : ℂ)}ᶜ (I * ((((n : ℝ) + κ) / d : ℝ) : ℂ)) (ρ n))
    (hE : ∀ n ∈ E, ρ n = 0)
    (Nk : ℕ → ℝ) (hNk : Tendsto Nk atTop atTop) (hNpos : ∀ k, 0 < Nk k)
    (lo hi : ℕ → ℤ) (hrange : ∀ k (n : ℤ), |((n : ℝ) + κ) / d| < Nk k ↔ lo k ≤ n ∧ n ≤ hi k)
    (havoid : ∀ k (n : ℤ), |((n : ℝ) + κ) / d| ≠ Nk k)
    (C : ℝ) (hJ : ∀ k, squareBoundaryAbsIntegral G (Nk k) ≤ C)
    {y : ℂ} (hy : ∀ n : ℤ, n ∉ E → y ≠ I * ((((n : ℝ) + κ) / d : ℝ) : ℂ)) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Icc (lo k) (hi k),
      ρ n / (y - I * ((((n : ℝ) + κ) / d : ℝ) : ℂ))) atTop (𝓝 (G y)) := by
  classical
  set q : ℤ → ℂ := fun n ↦ I * ((((n : ℝ) + κ) / d : ℝ) : ℂ) with hqdef
  have hqim : ∀ n, (q n).im = ((n : ℝ) + κ) / d := fun n ↦ by simp [hqdef]
  have hqre : ∀ n, (q n).re = 0 := fun n ↦ by simp [hqdef]
  have hqinj : Function.Injective q := by
    intro m n h
    have := congrArg Complex.im h
    rw [hqim, hqim] at this
    have : (m : ℝ) = n := by field_simp at this; linarith
    exact_mod_cast this
  set P : Set ℂ := q '' {n | n ∉ E} with hPdef
  have hPc : Pᶜ = {w | ∀ n : ℤ, n ∉ E → w ≠ q n} := by
    ext w; simp only [hPdef, mem_compl_iff, mem_image, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h n hn hw; exact h n hn hw.symm
    · intro h n hn hw; exact h n hn hw.symm
  set res : ℂ → ℂ := fun p ↦ ρ (Function.invFun q p) with hresdef
  have hres_q : ∀ n, res (q n) = ρ n := fun n ↦ by
    simp only [hresdef, Function.leftInverse_invFun hqinj n]
  set Ns : Set ℝ := range Nk with hNsdef
  have hML := mittagLeffler_squares (P := P) (G := G) (res := res) (Ns := Ns) (z := y)
    (by rintro p ⟨n, -, rfl⟩; exact hqre n)
    (by
      intro R
      refine ((Finset.Icc (⌊-(R * d) - κ⌋) (⌈R * d - κ⌉)).finite_toSet.image q).subset ?_
      rintro p ⟨⟨n, -, rfl⟩, hp⟩
      refine ⟨n, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      have h1 : |((n : ℝ) + κ) / d| ≤ R := by
        rw [← hqim]; exact (abs_im_le_norm _).trans hp
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le] at h1
      simp only [Finset.coe_Icc, mem_Icc]
      constructor
      · rw [Int.floor_le_iff]; push_cast; linarith [h1.1]
      · rw [Int.le_ceil_iff]; push_cast; linarith [h1.2])
    (by rw [hPc]; exact hG)
    (by rintro p ⟨n, hn, rfl⟩; rw [hres_q]; exact hres n hn)
    (by
      intro hb
      obtain ⟨B, hB⟩ := hb
      obtain ⟨k, hk⟩ := (hNk.eventually (eventually_gt_atTop B)).exists
      exact absurd (hB ⟨k, rfl⟩) (not_le.2 hk))
    (by rintro N ⟨k, rfl⟩; exact hNpos k)
    (by rintro N ⟨k, rfl⟩ p ⟨n, -, rfl⟩; rw [hqim]; exact havoid k n)
    (by
      rw [isLittleO_iff]
      intro c hc
      refine Filter.eventually_inf_principal.2 ?_
      filter_upwards [eventually_ge_atTop (C / c), eventually_gt_atTop 0] with N hN hN0 hNs
      obtain ⟨k, rfl⟩ := hNs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
        (squareBoundaryAbsIntegral_nonneg G (hNpos k).le), abs_of_pos hN0]
      calc squareBoundaryAbsIntegral G (Nk k) ≤ C := hJ k
        _ ≤ c * Nk k := by rw [div_le_iff₀ hc] at hN; linarith)
    (by rintro ⟨n, hn, h⟩; exact hy n hn h.symm)
  have hNk' : Tendsto Nk atTop (atTop ⊓ 𝓟 Ns) :=
    tendsto_inf.2 ⟨hNk, tendsto_principal.2 (Eventually.of_forall fun k ↦ ⟨k, rfl⟩)⟩
  refine (hML.comp hNk').congr fun k ↦ ?_
  simp only [Function.comp_apply]
  -- identify the finite sum
  have hset : P ∩ {w : ℂ | |w.re| < Nk k ∧ |w.im| < Nk k} =
      q '' ↑((Finset.Icc (lo k) (hi k)).filter fun n ↦ n ∉ E) := by
    ext w
    simp only [hPdef, mem_inter_iff, mem_image, mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, -, him⟩
      rw [hqim] at him
      exact ⟨n, ⟨(hrange k n).1 him, hn⟩, rfl⟩
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      refine ⟨⟨n, hn2, rfl⟩, ?_, ?_⟩
      · rw [hqre, abs_zero]; exact hNpos k
      · rw [hqim]; exact (hrange k n).2 hn1
  rw [hset, finsum_mem_image hqinj.injOn, finsum_mem_coe_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ E
  · simp [hn, hE n hn]
  · rw [if_pos hn, hres_q]


/-! ### Hyperbolic estimates -/

private lemma sq_norm_sinh_add_mul_I (u v : ℝ) :
    ‖Complex.sinh (u + v * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.sin v ^ 2 := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_cos, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  nlinarith [h1, h2]

private lemma sq_norm_cosh_add_mul_I (u v : ℝ) :
    ‖Complex.cosh (u + v * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.cos v ^ 2 := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_sin, ← ofReal_cos, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  nlinarith [h1, h2]

private lemma norm_sinh_add_mul_I_le (u v : ℝ) : ‖Complex.sinh (u + v * I)‖ ≤ Real.cosh u := by
  have h := sq_norm_sinh_add_mul_I u v
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_le_one v
  have hc := Real.cosh_pos u
  nlinarith [norm_nonneg (Complex.sinh (u + v * I))]

private lemma norm_cosh_add_mul_I_le (u v : ℝ) : ‖Complex.cosh (u + v * I)‖ ≤ Real.cosh u := by
  have h := sq_norm_cosh_add_mul_I u v
  have h1 := Real.cosh_sq u
  have h2 := Real.cos_sq_le_one v
  have hc := Real.cosh_pos u
  nlinarith [norm_nonneg (Complex.cosh (u + v * I))]

private lemma abs_sinh_le_norm_sinh_add_mul_I (u v : ℝ) :
    |Real.sinh u| ≤ ‖Complex.sinh (u + v * I)‖ := by
  have h := sq_norm_sinh_add_mul_I u v
  rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin v)])

private lemma abs_sinh_le_norm_cosh_add_mul_I (u v : ℝ) :
    |Real.sinh u| ≤ ‖Complex.cosh (u + v * I)‖ := by
  have h := sq_norm_cosh_add_mul_I u v
  rw [← Real.sqrt_sq (norm_nonneg _), h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.cos v)])

private lemma norm_sinh_add_mul_I_of_cos {u v : ℝ} (hv : Real.cos v = 0) :
    ‖Complex.sinh (u + v * I)‖ = Real.cosh u := by
  have h := sq_norm_sinh_add_mul_I u v
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  rw [hv] at h2
  have : ‖Complex.sinh (u + v * I)‖ ^ 2 = Real.cosh u ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos u).le).1 this

private lemma norm_cosh_add_mul_I_of_sin {u v : ℝ} (hv : Real.sin v = 0) :
    ‖Complex.cosh (u + v * I)‖ = Real.cosh u := by
  have h := sq_norm_cosh_add_mul_I u v
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq v
  rw [hv] at h2
  have : ‖Complex.cosh (u + v * I)‖ ^ 2 = Real.cosh u ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos u).le).1 this

private lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x])
  linarith

private lemma exp_abs_le_two_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

private lemma exp_le_four_sinh {t : ℝ} (ht : 1 ≤ t) : Real.exp t ≤ 4 * Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
  have h3 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  nlinarith

/-- `cosh a / cosh b ≤ 2 e^{-(β - α)|x|}` for `a = αx`, `b = βx`, `0 ≤ α`. -/
private lemma cosh_div_cosh_le {α β : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    Real.cosh (α * x) / Real.cosh (β * x) ≤ 2 * Real.exp (-(|β| - α) * |x|) := by
  have h1 := cosh_le_exp_abs (α * x)
  have h2 := exp_abs_le_two_cosh (β * x)
  have hc := Real.cosh_pos (β * x)
  rw [div_le_iff₀ hc]
  rw [abs_mul, abs_of_nonneg hα] at h1
  rw [abs_mul] at h2
  calc Real.cosh (α * x) ≤ Real.exp (α * |x|) := h1
    _ = Real.exp (-(|β| - α) * |x|) * Real.exp (|β| * |x|) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(|β| - α) * |x|) * (2 * Real.cosh (β * x)) := by gcongr
    _ = _ := by ring


/-! ### Index bookkeeping -/

private lemma half_range (n : ℤ) (k : ℕ) :
    |(n : ℝ) + 1 / 2| < (k : ℝ) + 1 ↔ -(k : ℤ) - 1 ≤ n ∧ n ≤ k := by
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h; push Not at h
      have : (n : ℝ) ≤ -(k : ℝ) - 2 := by exact_mod_cast (show n ≤ -(k : ℤ) - 2 by omega)
      linarith
    · by_contra h; push Not at h
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show (k : ℤ) + 1 ≤ n by omega)
      linarith
  · rintro ⟨h1, h2⟩
    have a : -(k : ℝ) - 1 ≤ n := by exact_mod_cast h1
    have b : (n : ℝ) ≤ k := by exact_mod_cast h2
    constructor <;> linarith

private lemma half_avoid (n : ℤ) (k : ℕ) : |(n : ℝ) + 1 / 2| ≠ (k : ℝ) + 1 := by
  intro h
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) |>.1 h with h | h
  · have : (2 * n + 1 : ℤ) = 2 * k + 2 := by
      have : (2 * n + 1 : ℝ) = 2 * k + 2 := by linarith
      exact_mod_cast this
    omega
  · have : (2 * n + 1 : ℤ) = -2 * k - 2 := by
      have : (2 * n + 1 : ℝ) = -2 * k - 2 := by linarith
      exact_mod_cast this
    omega

/-- `cosh(πw) = 0` exactly at `w ∈ (1/2 + ℤ) i`. -/
private lemma cosh_pi_mul_eq_zero_iff (c : ℝ) (hc : 0 < c) (w : ℂ) :
    Complex.cosh (c * π * w) = 0 ↔ ∃ n : ℤ, w = I * ((((n : ℝ) + 1 / 2) / c : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    have hw' : w * c * I = (2 * k + 1) / 2 := by
      apply mul_right_cancel₀ hπ
      linear_combination hk
    have hw2 : w * c * 2 = -I * (2 * k + 1) := by
      linear_combination (-2 * I) * hw' + (2 * w * c) * I_sq
    rw [show I * (((((-k - 1 : ℤ) : ℝ) + 1 / 2) / c : ℝ) : ℂ) =
      I * ((((-k - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) / c by push_cast; ring, eq_div_iff hc']
    push_cast
    linear_combination (1 / 2 : ℂ) * hw2
  · rintro ⟨n, rfl⟩
    refine ⟨-n - 1, ?_⟩
    rw [show (c : ℂ) * π * (I * ((((n : ℝ) + 1 / 2) / c : ℝ) : ℂ)) * I =
      π * I ^ 2 * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; field_simp, I_sq]
    push_cast
    ring


/-- `cexp(πi(n + 1/2)) = (-1)ⁿ i`. -/
private lemma cexp_pi_I_half' (n : ℤ) : cexp (π * I * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n * I := by
  rw [show π * I * ((n : ℂ) + 1 / 2) = n * (π * I) + π / 2 * I by ring, Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]

private lemma neg_one_zpow_inv (n : ℤ) : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
  rw [← zpow_neg]; rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]



private lemma sin_pi_half_int (n : ℤ) : Complex.sin (π * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n := by
  rw [show (π : ℂ) * ((n : ℂ) + 1 / 2) = ((π / 2 + n * π : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Real.sin_add_int_mul_pi, Real.sin_pi_div_two]
  push_cast; ring

private lemma sq_neg_one_zpow (n : ℤ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow]; norm_num
  · rw [h.neg_one_zpow]; norm_num



private lemma int_range (n : ℤ) (k : ℕ) :
    |(n : ℝ) + 0| < (k : ℝ) + 1 / 2 ↔ -(k : ℤ) ≤ n ∧ n ≤ k := by
  rw [add_zero, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h; push Not at h
      have : (n : ℝ) ≤ -(k : ℝ) - 1 := by exact_mod_cast (show n ≤ -(k : ℤ) - 1 by omega)
      linarith
    · by_contra h; push Not at h
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show (k : ℤ) + 1 ≤ n by omega)
      linarith
  · rintro ⟨h1, h2⟩
    have a : -(k : ℝ) ≤ n := by exact_mod_cast h1
    have b : (n : ℝ) ≤ k := by exact_mod_cast h2
    constructor <;> linarith

private lemma int_avoid (n : ℤ) (k : ℕ) : |(n : ℝ) + 0| ≠ (k : ℝ) + 1 / 2 := by
  rw [add_zero]
  intro h
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2) |>.1 h with h | h
  · have : (2 * n : ℤ) = 2 * k + 1 := by
      have : (2 * n : ℝ) = 2 * k + 1 := by linarith
      exact_mod_cast this
    omega
  · have : (2 * n : ℤ) = -2 * k - 1 := by
      have : (2 * n : ℝ) = -2 * k - 1 := by linarith
      exact_mod_cast this
    omega

/-- `sinh(dπw) = 0` exactly at `w ∈ (i/d)ℤ`. -/
private lemma sinh_pi_mul_eq_zero_iff (d : ℝ) (hd : 0 < d) (w : ℂ) :
    Complex.sinh (d * π * w) = 0 ↔ ∃ n : ℤ, w = I * ((((n : ℝ) + 0) / d : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have key : Complex.sinh (d * π * w) = 0 ↔ Complex.sin (d * π * w * I) = 0 := by
    rw [Complex.sin_mul_I, mul_eq_zero, or_iff_left I_ne_zero]
  rw [key, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hw' : w * d * I = k := by apply mul_right_cancel₀ hπ; linear_combination hk
    have hw2 : w * d = -I * k := by linear_combination (-I) * hw' + (w * d) * I_sq
    rw [show I * (((((-k : ℤ) : ℝ) + 0) / d : ℝ) : ℂ) = I * ((((-k : ℤ) : ℝ) + 0 : ℝ) : ℂ) / d by
      push_cast; ring, eq_div_iff hd']
    push_cast
    linear_combination hw2
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    rw [show (d : ℂ) * π * (I * ((((n : ℝ) + 0) / d : ℝ) : ℂ)) * I = π * I ^ 2 * (n : ℂ) by
      push_cast; simp only [add_zero]; field_simp, I_sq]
    push_cast; ring


/-- **Lemma 2.7.7**, equation `(eq:ss)` (`p1:lem:hypPF`). For `0 < c < d` and `y` off the poles,
`sinh(cπy) / sinh(dπy) = (i/(dπ)) Σ*_{n ∈ ℤ} (-1)ⁿ sin(cnπ/d) / (y - in/d)`. -/
theorem hyperbolic_partialFractions {c d : ℝ} (hc : 0 < c) (hcd : c < d) {y : ℂ}
    (hy : Complex.sinh (d * π * y) ≠ 0) :
    ∃ L : ℂ, HasSymmSum (fun n ↦ (-1 : ℂ) ^ n * Real.sin (c * n * π / d) / (y - I * n / d)) L ∧
      Complex.sinh (c * π * y) / Complex.sinh (d * π * y) = I / (d * π) * L := by
  have hd : 0 < d := hc.trans hcd
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hII : -I * I = 1 := by rw [neg_mul, ← sq, I_sq, neg_neg]
  set Sc : ℂ → ℂ := fun w ↦ Complex.sinh (c * π * w) with hScdef
  set Sd : ℂ → ℂ := fun w ↦ Complex.sinh (d * π * w) with hSddef
  set G : ℂ → ℂ := fun w ↦ dslope Sc 0 w / dslope Sd 0 w with hGdef
  have hGeq : ∀ w, w ≠ 0 → G w = Sc w / Sd w := by
    intro w hw
    simp only [hGdef, dslope_of_ne _ hw, slope_def_field, hScdef, hSddef, mul_zero,
      Complex.sinh_zero, sub_zero]
    rw [div_div_div_cancel_right₀ hw]
  have hSc_d : Differentiable ℂ (dslope Sc 0) := fun w ↦
    ((differentiableOn_dslope (Filter.univ_mem)).2 (by simp only [hScdef]; fun_prop)).differentiableAt
      Filter.univ_mem
  have hSd_d : Differentiable ℂ (dslope Sd 0) := fun w ↦
    ((differentiableOn_dslope (Filter.univ_mem)).2 (by simp only [hSddef]; fun_prop)).differentiableAt
      Filter.univ_mem
  have hsz := sinh_pi_mul_eq_zero_iff d hd
  have hy0 : y ≠ 0 := by rintro rfl; apply hy; simp
  set ρ : ℤ → ℂ := fun n ↦ I * (-1 : ℂ) ^ n * Real.sin (c * n * π / d) / (d * π) with hρdef
  set α : ℝ := (d - c) * π with hαdef
  have hα : 0 < α := by rw [hαdef]; have := Real.pi_pos; nlinarith
  have hT := mittagLeffler_lattice (d := d) (κ := 0) hd (G := G) (ρ := ρ) {0}
    (by
      intro w hw
      have hden : dslope Sd 0 w ≠ 0 := by
        by_cases hw0 : w = 0
        · subst hw0
          rw [dslope_same]
          have := ((hasDerivAt_id (0 : ℂ)).const_mul ((d : ℂ) * π)).csinh
          simp only [id, mul_one, mul_zero, Complex.cosh_zero] at this
          rw [show Sd = fun w ↦ Complex.sinh (d * π * w) from rfl, this.deriv]
          simp [hd', hπ]
        · simp only [dslope_of_ne _ hw0, slope_def_field, hSddef, mul_zero, Complex.sinh_zero,
            sub_zero]
          refine div_ne_zero ?_ hw0
          intro h
          obtain ⟨n, hn⟩ := (hsz w).1 h
          by_cases h0 : n = 0
          · apply hw0; rw [hn, h0]; simp
          · exact hw n (by simpa using h0) hn
      exact ((hSc_d w).div (hSd_d w) hden).differentiableWithinAt)
    (by
      intro n hn0
      have hn0' : n ≠ 0 := by simpa using hn0
      set p := I * ((((n : ℝ) + 0) / d : ℝ) : ℂ)
      have hp0 : p ≠ 0 := by
        simp only [p]; refine mul_ne_zero I_ne_zero ?_
        have : ((n : ℝ) + 0) / d ≠ 0 := by
          rw [add_zero]; exact div_ne_zero (by exact_mod_cast hn0') hd.ne'
        exact_mod_cast this
      have hpd : (d : ℂ) * π * p = ((n * π : ℝ) : ℂ) * I := by
        simp only [p]; push_cast; simp only [add_zero]; field_simp
      have hD : deriv Sd p = d * π * Complex.cosh (d * π * p) := by
        have := ((hasDerivAt_id p).const_mul ((d : ℂ) * π)).csinh
        simp only [id, mul_one] at this
        rw [show Sd = fun w ↦ Complex.sinh (d * π * w) from rfl, this.deriv]; ring
      have hcosh : Complex.cosh (d * π * p) = (-1 : ℂ) ^ n := by
        rw [hpd, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
        push_cast; ring
      have hN : Sc p = Real.sin (c * n * π / d) * I := by
        simp only [hScdef]
        rw [show (c : ℂ) * π * p = ((c * n * π / d : ℝ) : ℂ) * I by
          simp only [p]; push_cast; ring, Complex.sinh_mul_I, ← Complex.ofReal_sin]
      have hne : (d : ℂ) * π * (-1 : ℂ) ^ n ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd' hπ) (zpow_ne_zero _ (by norm_num))
      have hres := hasSimplePoleResidue_div (N := Sc) (D := Sd) (G := G) (p := p)
        (Eventually.of_forall fun w ↦ by simp only [hScdef]; fun_prop)
        (Eventually.of_forall fun w ↦ by simp only [hSddef]; fun_prop)
        ((hsz p).2 ⟨n, rfl⟩) (by rw [hD, hcosh]; exact hne)
        (by
          filter_upwards [nhdsWithin_le_nhds ((continuousAt_id).eventually_ne hp0)] with w hw
          exact hGeq w hw)
      convert hres using 1
      rw [hD, hcosh, hρdef, hN]
      have hs := sq_neg_one_zpow n
      set S : ℂ := ((Real.sin (c * n * π / d) : ℝ) : ℂ)
      rw [div_eq_div_iff (mul_ne_zero hd' hπ) hne]
      linear_combination (I * S * d * π) * hs)
    (by intro n hn; rw [Finset.mem_singleton] at hn; subst hn; simp [hρdef])
    (fun k ↦ ((k : ℝ) + 1 / 2) / d)
    ((tendsto_atTop_add_const_right _ (1 / 2) tendsto_natCast_atTop_atTop).atTop_div_const hd)
    (fun k ↦ by positivity)
    (fun k ↦ -(k : ℤ)) (fun k ↦ k)
    (fun k n ↦ by
      rw [abs_div, abs_of_pos hd, div_lt_div_iff_of_pos_right hd]; simpa using int_range n k)
    (fun k n ↦ by
      rw [abs_div, abs_of_pos hd, Ne, div_left_inj₀ hd.ne']; simpa using int_avoid n k)
    (4 * (2 + 4) / α)
    (by
      intro k
      set N : ℝ := ((k : ℝ) + 1 / 2) / d with hN
      have hN0 : 0 < N := by positivity
      have hdN : d * N = (k : ℝ) + 1 / 2 := by rw [hN]; field_simp
      have hdN1 : 1 ≤ d * π * N := by
        rw [show d * π * N = π * (d * N) by ring, hdN]
        nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      refine squareBoundaryAbsIntegral_le hN0.le hα (by norm_num) (by norm_num) ?_ ?_
      · intro x _
        have hcos : ∀ s : ℝ, s = N ∨ s = -N → Real.cos (d * π * s) = 0 := by
          have h0 : Real.cos (d * π * N) = 0 := by
            have e : d * π * N = π / 2 + (k : ℤ) * π := by
              rw [show d * π * N = π * (d * N) by ring, hdN]; push_cast; ring
            rw [e, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
          rintro s (rfl | rfl)
          · exact h0
          · rw [mul_neg, Real.cos_neg]; exact h0
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((x : ℂ) + s * I)‖ ≤ 2 * Real.exp (-α * |x|) := by
          intro s hs
          have hsabs : |s| = N := by rcases hs with rfl | rfl <;> simp [abs_of_pos hN0]
          have hw0 : (x : ℂ) + s * I ≠ 0 := by
            intro h; have := congrArg Complex.im h; simp at this
            rw [this, abs_zero] at hsabs; linarith
          rw [hGeq _ hw0]
          simp only [hScdef, hSddef, norm_div]
          have hden : ‖Complex.sinh (d * π * ((x : ℂ) + s * I))‖ = Real.cosh (d * π * x) := by
            rw [show (d : ℂ) * π * ((x : ℂ) + s * I) = ((d * π * x : ℝ) : ℂ) +
              ((d * π * s : ℝ) : ℂ) * I by push_cast; ring]
            exact norm_sinh_add_mul_I_of_cos (hcos s hs)
          have hnum : ‖Complex.sinh (c * π * ((x : ℂ) + s * I))‖ ≤ Real.cosh (c * π * x) := by
            rw [show (c : ℂ) * π * ((x : ℂ) + s * I) = ((c * π * x : ℝ) : ℂ) +
              ((c * π * s : ℝ) : ℂ) * I by push_cast; ring]
            exact norm_sinh_add_mul_I_le _ _
          rw [hden]
          have h := cosh_div_cosh_le (α := c * π) (β := d * π) (by positivity) x
          rw [abs_of_pos (by positivity : 0 < d * π)] at h
          calc ‖Complex.sinh (c * π * ((x : ℂ) + s * I))‖ / Real.cosh (d * π * x)
              ≤ Real.cosh (c * π * x) / Real.cosh (d * π * x) := by gcongr
            _ ≤ _ := by convert h using 3; rw [hαdef]; ring
        refine ⟨?_, hbound N (Or.inl rfl)⟩
        have := hbound (-N) (Or.inr rfl)
        rwa [show (x : ℂ) + ((-N : ℝ) : ℂ) * I = x - N * I by push_cast; ring] at this
      · intro y' _
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((s : ℂ) + y' * I)‖ ≤ 4 * Real.exp (-α * N) := by
          intro s hs
          have hsabs : |s| = N := by rcases hs with rfl | rfl <;> simp [abs_of_pos hN0]
          have hw0 : (s : ℂ) + y' * I ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this
            rw [this, abs_zero] at hsabs; linarith
          rw [hGeq _ hw0]
          simp only [hScdef, hSddef, norm_div]
          have hden : Real.sinh (d * π * N) ≤ ‖Complex.sinh (d * π * ((s : ℂ) + y' * I))‖ := by
            rw [show (d : ℂ) * π * ((s : ℂ) + y' * I) = ((d * π * s : ℝ) : ℂ) +
              ((d * π * y' : ℝ) : ℂ) * I by push_cast; ring]
            refine le_trans ?_ (abs_sinh_le_norm_sinh_add_mul_I _ _)
            rw [Real.abs_sinh, abs_mul, abs_of_pos (by positivity : 0 < d * π), hsabs]
          have hnum : ‖Complex.sinh (c * π * ((s : ℂ) + y' * I))‖ ≤ Real.exp (c * π * N) := by
            rw [show (c : ℂ) * π * ((s : ℂ) + y' * I) = ((c * π * s : ℝ) : ℂ) +
              ((c * π * y' : ℝ) : ℂ) * I by push_cast; ring]
            refine (norm_sinh_add_mul_I_le _ _).trans ((cosh_le_exp_abs _).trans ?_)
            rw [abs_mul, abs_of_pos (by positivity : 0 < c * π), hsabs]
          have hs4 := exp_le_four_sinh hdN1
          have hsp : 0 < Real.sinh (d * π * N) := Real.sinh_pos_iff.2 (by positivity)
          calc ‖Complex.sinh (c * π * ((s : ℂ) + y' * I))‖ /
                ‖Complex.sinh (d * π * ((s : ℂ) + y' * I))‖
              ≤ Real.exp (c * π * N) / Real.sinh (d * π * N) :=
                div_le_div₀ (Real.exp_pos _).le hnum hsp hden
            _ ≤ Real.exp (c * π * N) / (Real.exp (d * π * N) / 4) := by gcongr; linarith
            _ = 4 * Real.exp (-α * N) := by
                rw [hαdef, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
                ring_nf
        refine ⟨hbound N (Or.inl rfl), ?_⟩
        have := hbound (-N) (Or.inr rfl)
        rwa [show (((-N : ℝ)) : ℂ) + y' * I = -N + y' * I by push_cast; ring] at this)
    (y := y) (by intro n _ h; exact hy ((hsz y).2 ⟨n, h⟩))
  refine ⟨-I * (d * π) * G y, ?_, ?_⟩
  · unfold HasSymmSum
    have := hT.const_mul (-I * (d * π))
    refine this.congr fun M ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hρdef]
    simp only
    have hq : I * ((((n : ℝ) + 0) / d : ℝ) : ℂ) = I * n / d := by push_cast; ring
    rw [hq]
    have hne : y - I * n / d ≠ 0 := by
      intro h; apply hy; apply (hsz y).2 ⟨n, ?_⟩; push_cast; linear_combination h
    set S : ℂ := ((Real.sin (c * n * π / d) : ℝ) : ℂ)
    calc -I * (d * π) * (I * (-1 : ℂ) ^ n * S / (d * π) / (y - I * n / d))
        = (-I * I) * ((-1 : ℂ) ^ n * S / (y - I * n / d)) := by field_simp
      _ = _ := by rw [hII, one_mul]
  · rw [← hGeq y hy0]
    rw [show I / (d * π) * (-I * (d * π) * G y) = (-I * I) * G y by field_simp, hII, one_mul]

/-- **Lemma 2.7.7**, equation `(eq:cc)`. For `0 < c < d` and `y` off the poles,
`cosh(cπy) / cosh(dπy) = -(i/(dπ)) Σ*_{n ∈ ℤ} (-1)ⁿ cos(cπ(n + 1/2)/d) / (y - i(n + 1/2)/d)`. -/
theorem hyperbolic_partialFractions_cosh {c d : ℝ} (hc : 0 < c) (hcd : c < d) {y : ℂ}
    (hy : Complex.cosh (d * π * y) ≠ 0) :
    ∃ L : ℂ, HasSymmSumHalf (fun n ↦ (-1 : ℂ) ^ n * Real.cos (c * π * (n + 1 / 2) / d) /
        (y - I * ((n : ℂ) + 1 / 2) / d)) L ∧
      Complex.cosh (c * π * y) / Complex.cosh (d * π * y) = -(I / (d * π)) * L := by
  have hd : 0 < d := hc.trans hcd
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set G : ℂ → ℂ := fun w ↦ Complex.cosh (c * π * w) / Complex.cosh (d * π * w) with hGdef
  set ρ : ℤ → ℂ := fun n ↦ -I * (-1 : ℂ) ^ n * Real.cos (c * π * (n + 1 / 2) / d) / (d * π)
    with hρdef
  have hcz := cosh_pi_mul_eq_zero_iff d hd
  set α : ℝ := (d - c) * π with hαdef
  have hα : 0 < α := by rw [hαdef]; have := Real.pi_pos; nlinarith
  have hT := mittagLeffler_lattice (d := d) (κ := 1 / 2) hd (G := G) (ρ := ρ) ∅
    (by
      intro w hw
      have hc0 : Complex.cosh (d * π * w) ≠ 0 := by
        intro h; obtain ⟨n, hn⟩ := (hcz w).1 h; exact hw n (by simp) hn
      exact (by fun_prop : DifferentiableAt ℂ (fun w ↦ Complex.cosh (c * π * w)) w).div
        (by fun_prop) hc0 |>.differentiableWithinAt)
    (by
      intro n _
      set p := I * ((((n : ℝ) + 1 / 2) / d : ℝ) : ℂ)
      have hpq : (d : ℂ) * π * p = (π * ((n : ℂ) + 1 / 2)) * I := by
        simp only [p]; push_cast; field_simp
      have hD : deriv (fun w ↦ Complex.cosh (d * π * w)) p = d * π * Complex.sinh (d * π * p) := by
        have := ((hasDerivAt_id p).const_mul ((d : ℂ) * π)).ccosh
        simp only [id, mul_one] at this
        rw [this.deriv]; ring
      have hsinh : Complex.sinh (d * π * p) = I * (-1 : ℂ) ^ n := by
        rw [hpq, Complex.sinh_mul_I, sin_pi_half_int]; ring
      have hN : Complex.cosh (c * π * p) = Real.cos (c * π * (n + 1 / 2) / d) := by
        rw [show (c : ℂ) * π * p = ((c * π * (n + 1 / 2) / d : ℝ) : ℂ) * I by
          simp only [p]; push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos]
      have hne : (d : ℂ) * π * (I * (-1 : ℂ) ^ n) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd' hπ) (mul_ne_zero I_ne_zero (zpow_ne_zero _ (by norm_num)))
      have hres := hasSimplePoleResidue_div (N := fun w ↦ Complex.cosh (c * π * w))
        (D := fun w ↦ Complex.cosh (d * π * w)) (G := G) (p := p)
        (Eventually.of_forall fun w ↦ by fun_prop) (Eventually.of_forall fun w ↦ by fun_prop)
        ((hcz p).2 ⟨n, rfl⟩) (by rw [hD, hsinh]; exact hne)
        (Eventually.of_forall fun w ↦ rfl)
      convert hres using 1
      rw [hD, hsinh, hρdef, hN]
      have hs := sq_neg_one_zpow n
      set C : ℂ := ((Real.cos (c * π * (n + 1 / 2) / d) : ℝ) : ℂ)
      rw [div_eq_div_iff (mul_ne_zero hd' hπ) hne]
      linear_combination (-(C * d * π) * ((-1 : ℂ) ^ n) ^ 2) * I_sq + (C * d * π) * hs)
    (by simp) (fun k ↦ ((k : ℝ) + 1) / d)
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const hd)
    (fun k ↦ by positivity)
    (fun k ↦ -(k : ℤ) - 1) (fun k ↦ k)
    (fun k n ↦ by
      rw [abs_div, abs_of_pos hd, div_lt_div_iff_of_pos_right hd]; simpa using half_range n k)
    (fun k n ↦ by
      rw [abs_div, abs_of_pos hd, Ne, div_left_inj₀ hd.ne']; simpa using half_avoid n k)
    (4 * (2 + 4) / α)
    (by
      intro k
      set N : ℝ := ((k : ℝ) + 1) / d with hN
      have hN0 : 0 < N := by positivity
      have hdN : d * N = (k : ℝ) + 1 := by rw [hN]; field_simp
      have hdN1 : 1 ≤ d * π * N := by
        rw [show d * π * N = π * (d * N) by ring, hdN]
        nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      refine squareBoundaryAbsIntegral_le hN0.le hα (by norm_num) (by norm_num) ?_ ?_
      · intro x _
        have hsin : ∀ s : ℝ, s = N ∨ s = -N → Real.sin (d * π * s) = 0 := by
          rintro s (rfl | rfl)
          · have e : d * π * N = ((k + 1 : ℕ) : ℝ) * π := by
              rw [show d * π * N = π * (d * N) by ring, hdN]; push_cast; ring
            rw [e]; exact Real.sin_nat_mul_pi _
          · have e : d * π * -N = ((-(k + 1 : ℤ)) : ℝ) * π := by
              rw [show d * π * -N = -(π * (d * N)) by ring, hdN]; push_cast; ring
            rw [e]; exact Real.sin_int_mul_pi _
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((x : ℂ) + s * I)‖ ≤ 2 * Real.exp (-α * |x|) := by
          intro s hs
          simp only [hGdef, norm_div]
          have hden : ‖Complex.cosh (d * π * ((x : ℂ) + s * I))‖ = Real.cosh (d * π * x) := by
            rw [show (d : ℂ) * π * ((x : ℂ) + s * I) = ((d * π * x : ℝ) : ℂ) +
              ((d * π * s : ℝ) : ℂ) * I by push_cast; ring]
            exact norm_cosh_add_mul_I_of_sin (hsin s hs)
          have hnum : ‖Complex.cosh (c * π * ((x : ℂ) + s * I))‖ ≤ Real.cosh (c * π * x) := by
            rw [show (c : ℂ) * π * ((x : ℂ) + s * I) = ((c * π * x : ℝ) : ℂ) +
              ((c * π * s : ℝ) : ℂ) * I by push_cast; ring]
            exact norm_cosh_add_mul_I_le _ _
          rw [hden]
          have h := cosh_div_cosh_le (α := c * π) (β := d * π) (by positivity) x
          rw [abs_of_pos (by positivity : 0 < d * π)] at h
          calc ‖Complex.cosh (c * π * ((x : ℂ) + s * I))‖ / Real.cosh (d * π * x)
              ≤ Real.cosh (c * π * x) / Real.cosh (d * π * x) := by
                gcongr
            _ ≤ _ := by
                convert h using 3; rw [hαdef]; ring
        refine ⟨?_, hbound N (Or.inl rfl)⟩
        have := hbound (-N) (Or.inr rfl)
        rwa [show (x : ℂ) + ((-N : ℝ) : ℂ) * I = x - N * I by push_cast; ring] at this
      · intro y' _
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((s : ℂ) + y' * I)‖ ≤ 4 * Real.exp (-α * N) := by
          intro s hs
          have hsabs : |s| = N := by rcases hs with rfl | rfl <;> simp [abs_of_pos hN0]
          simp only [hGdef, norm_div]
          have hden : Real.sinh (d * π * N) ≤ ‖Complex.cosh (d * π * ((s : ℂ) + y' * I))‖ := by
            rw [show (d : ℂ) * π * ((s : ℂ) + y' * I) = ((d * π * s : ℝ) : ℂ) +
              ((d * π * y' : ℝ) : ℂ) * I by push_cast; ring]
            refine le_trans ?_ (abs_sinh_le_norm_cosh_add_mul_I _ _)
            rw [Real.abs_sinh, abs_mul, abs_of_pos (by positivity : 0 < d * π), hsabs]
          have hnum : ‖Complex.cosh (c * π * ((s : ℂ) + y' * I))‖ ≤ Real.exp (c * π * N) := by
            rw [show (c : ℂ) * π * ((s : ℂ) + y' * I) = ((c * π * s : ℝ) : ℂ) +
              ((c * π * y' : ℝ) : ℂ) * I by push_cast; ring]
            refine (norm_cosh_add_mul_I_le _ _).trans ((cosh_le_exp_abs _).trans ?_)
            rw [abs_mul, abs_of_pos (by positivity : 0 < c * π), hsabs]
          have hs4 := exp_le_four_sinh hdN1
          have hsp : 0 < Real.sinh (d * π * N) := Real.sinh_pos_iff.2 (by positivity)
          calc ‖Complex.cosh (c * π * ((s : ℂ) + y' * I))‖ /
                ‖Complex.cosh (d * π * ((s : ℂ) + y' * I))‖
              ≤ Real.exp (c * π * N) / Real.sinh (d * π * N) :=
                div_le_div₀ (Real.exp_pos _).le hnum hsp hden
            _ ≤ Real.exp (c * π * N) / (Real.exp (d * π * N) / 4) := by
                gcongr; linarith
            _ = 4 * Real.exp (-α * N) := by
                rw [hαdef, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
                ring_nf
        refine ⟨hbound N (Or.inl rfl), ?_⟩
        have := hbound (-N) (Or.inr rfl)
        rwa [show (((-N : ℝ)) : ℂ) + y' * I = -N + y' * I by push_cast; ring] at this)
    (y := y) (by intro n _ h; exact hy ((hcz y).2 ⟨n, h⟩))
  have hII : -I * I = 1 := by rw [neg_mul, ← sq, I_sq, neg_neg]
  refine ⟨I * (d * π) * G y, ?_, ?_⟩
  · unfold HasSymmSumHalf
    have := hT.const_mul (I * (d * π))
    refine this.congr fun M ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hρdef]
    simp only
    have hq : I * ((((n : ℝ) + 1 / 2) / d : ℝ) : ℂ) = I * ((n : ℂ) + 1 / 2) / d := by
      push_cast; ring
    rw [hq]
    have hne : y - I * ((n : ℂ) + 1 / 2) / d ≠ 0 := by
      intro h; apply hy; apply (hcz y).2 ⟨n, ?_⟩; push_cast; linear_combination h
    set C : ℂ := ((Real.cos (c * π * (n + 1 / 2) / d) : ℝ) : ℂ)
    calc I * (d * π) * (-I * (-1 : ℂ) ^ n * C / (d * π) / (y - I * ((n : ℂ) + 1 / 2) / d))
        = (-I * I) * ((-1 : ℂ) ^ n * C / (y - I * ((n : ℂ) + 1 / 2) / d)) := by
          field_simp
      _ = _ := by rw [hII, one_mul]
  · simp only [hGdef]
    rw [show -(I / (d * π)) * (I * (d * π) * (Complex.cosh (c * π * y) / Complex.cosh (d * π * y)))
      = (-I * I) * (Complex.cosh (c * π * y) / Complex.cosh (d * π * y)) by field_simp, hII,
      one_mul]

/-- **Lemma 2.7.7**, equation `(eq:sech)`. For `b ∈ (-1/2, 1/2)` and `z ∉ (1/2 + ℤ)i`,
`-e^{2πbz} / cosh πz = (1/π) Σ*_{ν ∈ 1/2 + ℤ} e^{2πiν(b + 1/2)} / (z - iν)`. -/
theorem hyperbolic_partialFractions_sech {b : ℝ} (hb : b ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ ((n : ℂ) + 1 / 2) * I) :
    ∃ L : ℂ, HasSymmSumHalf (fun n ↦ cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (b + 1 / 2)) /
        (z - I * ((n : ℂ) + 1 / 2))) L ∧
      -cexp (2 * π * b * z) / Complex.cosh (π * z) = 1 / π * L := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set G : ℂ → ℂ := fun w ↦ -cexp (2 * π * b * w) / Complex.cosh (π * w) with hGdef
  set ρ : ℤ → ℂ := fun n ↦ cexp (2 * π * I * ((n : ℂ) + 1 / 2) * (b + 1 / 2)) / π with hρdef
  have hq : ∀ n : ℤ, I * ((((n : ℝ) + 1 / 2) / 1 : ℝ) : ℂ) = I * ((n : ℂ) + 1 / 2) := by
    intro n; push_cast; ring
  have hcz := cosh_pi_mul_eq_zero_iff 1 one_pos
  simp only [ofReal_one, one_mul] at hcz
  have hb' : |b| < 1 / 2 := abs_lt.2 ⟨hb.1, hb.2⟩
  set α : ℝ := π * (1 - 2 * |b|) with hαdef
  have hα : 0 < α := by rw [hαdef]; have := Real.pi_pos; nlinarith
  have hT := mittagLeffler_lattice (d := 1) (κ := 1 / 2) one_pos (G := G) (ρ := ρ) ∅
    (by
      intro w hw
      have hc : Complex.cosh (π * w) ≠ 0 := by
        intro h; obtain ⟨n, hn⟩ := (hcz w).1 h; exact hw n (by simp) hn
      exact (by fun_prop : DifferentiableAt ℂ (fun w ↦ -cexp (2 * π * b * w)) w).div
        (by fun_prop) hc |>.differentiableWithinAt)
    (by
      intro n _
      set p := I * ((((n : ℝ) + 1 / 2) / 1 : ℝ) : ℂ)
      have hpq : p = I * ((n : ℂ) + 1 / 2) := hq n
      have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
        rcases Int.even_or_odd n with h | h
        · rw [h.neg_one_zpow]; norm_num
        · rw [h.neg_one_zpow]; norm_num
      have hD : deriv (fun w ↦ Complex.cosh (π * w)) p = π * Complex.sinh (π * p) := by
        have := ((hasDerivAt_id p).const_mul (π : ℂ)).ccosh
        simp [mul_comm]
      have hsinh : Complex.sinh (π * p) = I * (-1 : ℂ) ^ n := by
        rw [hpq, show (π : ℂ) * (I * ((n : ℂ) + 1 / 2)) = (π * ((n : ℂ) + 1 / 2)) * I by ring,
          Complex.sinh_mul_I]
        have : Complex.sin (π * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n := by
          rw [show (π : ℂ) * ((n : ℂ) + 1 / 2) = ((π / 2 + n * π : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_sin, Real.sin_add_int_mul_pi, Real.sin_pi_div_two]
          push_cast; ring
        rw [this]; ring
      have hres := hasSimplePoleResidue_div (N := fun w ↦ -cexp (2 * π * b * w))
        (D := fun w ↦ Complex.cosh (π * w)) (G := G) (p := p)
        (Eventually.of_forall fun w ↦ by fun_prop) (Eventually.of_forall fun w ↦ by fun_prop)
        ((hcz p).2 ⟨n, rfl⟩)
        (by rw [hD, hsinh]; exact mul_ne_zero hπ (mul_ne_zero I_ne_zero (zpow_ne_zero _ (by norm_num))))
        (Eventually.of_forall fun w ↦ rfl)
      convert hres using 1
      rw [hD, hsinh, hρdef, hpq]
      simp only
      rw [show 2 * π * I * ((n : ℂ) + 1 / 2) * (b + 1 / 2) =
        2 * π * b * (I * ((n : ℂ) + 1 / 2)) + π * I * ((n : ℂ) + 1 / 2) by ring, Complex.exp_add,
        cexp_pi_I_half']
      set E := cexp (2 * π * b * (I * ((n : ℂ) + 1 / 2)))
      rw [div_eq_div_iff hπ (mul_ne_zero hπ (mul_ne_zero I_ne_zero (zpow_ne_zero _ (by norm_num))))]
      linear_combination (E * π * ((-1 : ℂ) ^ n) ^ 2) * I_sq + (-E * π) * hsq)
    (by simp) (fun k ↦ (k : ℝ) + 1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) (fun k ↦ by positivity)
    (fun k ↦ -(k : ℤ) - 1) (fun k ↦ k) (fun k n ↦ by simpa using half_range n k)
    (fun k n ↦ by simpa using half_avoid n k) (4 * (2 + 4) / α)
    (by
      intro k
      set N : ℝ := (k : ℝ) + 1 with hN
      have hN1 : 1 ≤ N := by simp [hN]
      refine squareBoundaryAbsIntegral_le (by linarith) hα (by norm_num) (by norm_num) ?_ ?_
      · -- horizontal sides
        intro x _
        have hsin : ∀ s : ℝ, s = N ∨ s = -N → Real.sin (π * s) = 0 := by
          rintro s (rfl | rfl)
          · rw [hN, show π * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring]
            exact Real.sin_nat_mul_pi _
          · rw [hN, show π * -((k : ℝ) + 1) = ((-(k + 1 : ℤ)) : ℝ) * π by push_cast; ring]
            exact Real.sin_int_mul_pi _
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((x : ℂ) + s * I)‖ ≤ 2 * Real.exp (-α * |x|) := by
          intro s hs
          simp only [hGdef, norm_div, norm_neg]
          have hc : ‖Complex.cosh (π * ((x : ℂ) + s * I))‖ = Real.cosh (π * x) := by
            rw [show (π : ℂ) * ((x : ℂ) + s * I) = ((π * x : ℝ) : ℂ) + ((π * s : ℝ) : ℂ) * I by
              push_cast; ring]
            exact norm_cosh_add_mul_I_of_sin (hsin s hs)
          have he : ‖cexp (2 * π * b * ((x : ℂ) + s * I))‖ = Real.exp (2 * π * b * x) := by
            rw [Complex.norm_exp]; congr 1; simp
          rw [hc, he, div_le_iff₀ (Real.cosh_pos _)]
          have h1 := exp_abs_le_two_cosh (π * x)
          rw [abs_mul, abs_of_pos Real.pi_pos] at h1
          have h2 : Real.exp (2 * π * b * x) ≤ Real.exp (-α * |x|) * Real.exp (π * |x|) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2
            rw [hαdef]
            have := neg_abs_le b
            have := le_abs_self b
            have := abs_mul_abs_self x
            nlinarith [abs_nonneg x, abs_nonneg b, Real.pi_pos, abs_mul b x, le_abs_self (b * x),
              neg_abs_le (b * x)]
          calc Real.exp (2 * π * b * x) ≤ Real.exp (-α * |x|) * Real.exp (π * |x|) := h2
            _ ≤ Real.exp (-α * |x|) * (2 * Real.cosh (π * x)) := by gcongr
            _ = _ := by ring
        refine ⟨?_, ?_⟩
        · have := hbound (-N) (Or.inr rfl)
          rwa [show (x : ℂ) + ((-N : ℝ) : ℂ) * I = x - N * I by push_cast; ring] at this
        · exact hbound N (Or.inl rfl)
      · -- vertical sides
        intro y _
        have hbound : ∀ s : ℝ, s = N ∨ s = -N →
            ‖G ((s : ℂ) + y * I)‖ ≤ 4 * Real.exp (-α * N) := by
          intro s hs
          have hsabs : |s| = N := by rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : (0 : ℝ) < N)]
          simp only [hGdef, norm_div, norm_neg]
          have hc : Real.sinh (π * N) ≤ ‖Complex.cosh (π * ((s : ℂ) + y * I))‖ := by
            rw [show (π : ℂ) * ((s : ℂ) + y * I) = ((π * s : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I by
              push_cast; ring]
            refine le_trans ?_ (abs_sinh_le_norm_cosh_add_mul_I _ _)
            rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, hsabs]
          have he : ‖cexp (2 * π * b * ((s : ℂ) + y * I))‖ ≤ Real.exp (2 * π * |b| * N) := by
            rw [Complex.norm_exp]; apply Real.exp_le_exp.2
            simp only [mul_re, ofReal_re, add_re, ofReal_im, mul_im, I_re, I_im, re_ofNat, im_ofNat]
            rw [← hsabs]
            nlinarith [abs_mul b s, le_abs_self (b * s), Real.pi_pos, abs_nonneg b]
          have hs4 := exp_le_four_sinh (show 1 ≤ π * N by nlinarith [Real.pi_gt_three])
          have hsp : 0 < Real.sinh (π * N) := Real.sinh_pos_iff.2 (by positivity)
          calc ‖cexp (2 * π * b * ((s : ℂ) + y * I))‖ / ‖Complex.cosh (π * ((s : ℂ) + y * I))‖
              ≤ Real.exp (2 * π * |b| * N) / Real.sinh (π * N) :=
                div_le_div₀ (Real.exp_pos _).le he hsp hc
            _ ≤ Real.exp (2 * π * |b| * N) / (Real.exp (π * N) / 4) := by
                gcongr; linarith
            _ = 4 * Real.exp (-α * N) := by
                rw [hαdef, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
                ring_nf
        refine ⟨hbound N (Or.inl rfl), ?_⟩
        have := hbound (-N) (Or.inr rfl)
        rwa [show (((-N : ℝ)) : ℂ) + y * I = -N + y * I by push_cast; ring] at this)
    (y := z) (by intro n _; rw [hq]; intro h; exact hz n (by rw [h]; ring))
  refine ⟨π * G z, ?_, ?_⟩
  · unfold HasSymmSumHalf
    have := hT.const_mul (π : ℂ)
    refine this.congr fun M ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hq, hρdef]; field_simp
  · simp only [hGdef]; field_simp

/-! ## Row 2.7.8 (`p1:cor:three`) -/

private lemma Icc_succ_eq (M : ℕ) :
    Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
      insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega

/-- `Σ_{|n| ≤ M} f(n) = f(0) + Σ_{m < M} (f(m + 1) + f(-(m + 1)))`. -/
private lemma sum_Icc_symm (f : ℤ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, f n =
      f 0 + ∑ m ∈ Finset.range M, (f ((m : ℤ) + 1) + f (-((m : ℤ) + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Icc_succ_eq, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

private lemma hasSymmSum_of_summable_pairs (f : ℤ → ℂ)
    (h : Summable fun m : ℕ ↦ f ((m : ℤ) + 1) + f (-((m : ℤ) + 1))) :
    HasSymmSum f (f 0 + ∑' m : ℕ, (f ((m : ℤ) + 1) + f (-((m : ℤ) + 1)))) := by
  unfold HasSymmSum
  simp_rw [sum_Icc_symm]
  exact tendsto_const_nhds.add h.hasSum.tendsto_sum_nat

/-- `Σ* ε_m/(w - i(m + κ))` converges for symmetric bounded `ε`. -/
private lemma hasSymmSum_inv_lattice (ε : ℤ → ℂ) (hεs : ∀ m, ε (-m) = ε m) (hεb : ∀ m, ‖ε m‖ ≤ 1)
    (w : ℂ) (κ : ℝ) : ∃ L, HasSymmSum (fun m ↦ ε m / (w - I * ((m : ℂ) + κ))) L := by
  refine ⟨_, hasSymmSum_of_summable_pairs _ ?_⟩
  set u : ℂ := w - I * κ with hu
  -- `a_m + a_{-m} = ε_m 2u/(u² + m²)` for large `m`
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖ε ((m : ℤ) + 1) / (w - I * ((((m : ℤ) + 1 : ℤ) : ℂ) + κ)) +
        ε (-((m : ℤ) + 1)) / (w - I * (((-((m : ℤ) + 1) : ℤ) : ℂ) + κ))‖ ≤
        (8 * ‖u‖ + 8) * (1 / ((m : ℝ) + 1) ^ 2) := by
    filter_upwards [eventually_ge_atTop ⌈2 * ‖u‖ + 2⌉₊] with m hm
    have hm' : 2 * ‖u‖ + 2 ≤ (m : ℝ) := (Nat.ceil_le.1 hm)
    set t : ℝ := (m : ℝ) + 1 with ht
    have ht0 : 0 < t := by positivity
    have htu : 2 * ‖u‖ + 2 ≤ t := by linarith
    have e1 : w - I * ((((m : ℤ) + 1 : ℤ) : ℂ) + κ) = u - I * t := by rw [hu, ht]; push_cast; ring
    have e2 : w - I * (((-((m : ℤ) + 1) : ℤ) : ℂ) + κ) = u + I * t := by rw [hu, ht]; push_cast; ring
    rw [e1, e2, hεs]
    have hIt : ‖I * (t : ℂ)‖ = t := by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hn1 : ‖u - I * t‖ ≥ t - ‖u‖ := by
      have := norm_sub_norm_le (I * (t : ℂ)) u
      rw [hIt, norm_sub_rev (I * (t : ℂ)) u] at this
      linarith
    have hn2 : ‖u + I * t‖ ≥ t - ‖u‖ := by
      have := norm_sub_norm_le (I * (t : ℂ)) (-u)
      rw [hIt, norm_neg, sub_neg_eq_add] at this
      have e : ‖I * (t : ℂ) + u‖ = ‖u + I * t‖ := by rw [add_comm]
      linarith
    have hd1 : u - I * t ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn1; linarith [norm_nonneg u]
    have hd2 : u + I * t ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn2; linarith [norm_nonneg u]
    have hsum : ε ((m : ℤ) + 1) / (u - I * t) + ε ((m : ℤ) + 1) / (u + I * t) =
        ε ((m : ℤ) + 1) * (2 * u) / ((u - I * t) * (u + I * t)) := by
      field_simp; ring
    rw [hsum, norm_div]
    have hprod : t ^ 2 / 4 ≤ ‖(u - I * t) * (u + I * t)‖ := by
      rw [norm_mul]
      have h1 : t / 2 ≤ t - ‖u‖ := by linarith [norm_nonneg u]
      have := mul_le_mul (h1.trans hn1) (h1.trans hn2) (by positivity) (norm_nonneg _)
      nlinarith
    have hA : ‖ε ((m : ℤ) + 1) * (2 * u)‖ ≤ 2 * ‖u‖ := by
      rw [norm_mul, norm_mul]
      have hε := hεb ((m : ℤ) + 1)
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; nlinarith [norm_nonneg u]
    calc ‖ε ((m : ℤ) + 1) * (2 * u)‖ / ‖(u - I * t) * (u + I * t)‖
        ≤ (2 * ‖u‖) / (t ^ 2 / 4) := div_le_div₀ (by positivity) hA (by positivity) hprod
      _ = 8 * ‖u‖ * (1 / t ^ 2) := by field_simp; ring
      _ ≤ (8 * ‖u‖ + 8) * (1 / t ^ 2) := by gcongr; linarith
  refine Summable.of_norm_bounded_eventually ?_ (by rw [Nat.cofinite_eq_atTop]; exact hbound)
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this.mul_left (8 * ‖u‖ + 8)


/-! ### Finite bookkeeping for Corollary 2.7.8 -/

private lemma Icc_succ1 (M : ℕ) :
    Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1) =
      insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_succ1 (g : ℤ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) + 1), g n =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n + g ((M : ℤ) + 1) + g (-((M : ℤ) + 1)) := by
  rw [Icc_succ1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

/-- `Σ_{|n| ≤ 3M + 1} g(n)` grouped in threes. -/
private lemma sum_Icc_three (g : ℤ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1), g n =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (g (3 * m - 1) + g (3 * m) + g (3 * m + 1)) := by
  induction M with
  | zero =>
    have e : Finset.Icc (-(3 * ((0 : ℕ) : ℤ) + 1)) (3 * ((0 : ℕ) : ℤ) + 1) = {-1, 0, 1} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; push_cast; omega
    have e' : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; push_cast; omega
    rw [e, e', Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_singleton]
    ring_nf
  | succ M ih =>
    push_cast
    have e : Finset.Icc (-(3 * ((M : ℤ) + 1) + 1)) (3 * ((M : ℤ) + 1) + 1) =
        insert (3 * (M : ℤ) + 2) (insert (3 * (M : ℤ) + 3) (insert (3 * (M : ℤ) + 4)
          (insert (-(3 * (M : ℤ) + 2)) (insert (-(3 * (M : ℤ) + 3)) (insert (-(3 * (M : ℤ) + 4))
            (Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1))))))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, sum_Icc_succ1, ← ih]
    repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
    ring_nf


/-- `Σ_{-3K-1 ≤ n ≤ 3K} g(n)` grouped in pairs, when `g` vanishes on `1 + 3ℤ`. -/
private lemma sum_Icc_half_three (g : ℤ → ℂ) (hg : ∀ m : ℤ, g (3 * m + 1) = 0) (K : ℕ) :
    ∑ n ∈ Finset.Icc (-(3 * (K : ℤ)) - 1) (3 * (K : ℤ)), g n =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (g (3 * m - 1) + g (3 * m)) := by
  induction K with
  | zero =>
    have e : Finset.Icc (-(3 * ((0 : ℕ) : ℤ)) - 1) (3 * ((0 : ℕ) : ℤ)) = {-1, 0} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; push_cast; omega
    have e' : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; push_cast; omega
    rw [e, e', Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
    ring_nf
  | succ K ih =>
    push_cast
    have e : Finset.Icc (-(3 * ((K : ℤ) + 1)) - 1) (3 * ((K : ℤ) + 1)) =
        insert (3 * (K : ℤ) + 1) (insert (3 * (K : ℤ) + 2) (insert (3 * (K : ℤ) + 3)
          (insert (-(3 * (K : ℤ)) - 2) (insert (-(3 * (K : ℤ)) - 3) (insert (-(3 * (K : ℤ)) - 4)
            (Finset.Icc (-(3 * (K : ℤ)) - 1) (3 * (K : ℤ)))))))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, sum_Icc_succ1, ← ih]
    repeat rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
    have h1 := hg K
    have h2 := hg (-(K : ℤ) - 1)
    rw [show 3 * (K : ℤ) + 1 = 3 * (K : ℤ) + 1 from rfl] at h1
    rw [show 3 * (-(K : ℤ) - 1) + 1 = -(3 * (K : ℤ)) - 2 by ring] at h2
    rw [h1, h2]
    ring_nf

private lemma neg_one_zpow_three_mul (m : ℤ) : (-1 : ℂ) ^ (3 * m) = (-1 : ℂ) ^ m := by
  rw [zpow_mul]; norm_num

private lemma sum_Icc_neg (g : ℤ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g (-m) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m := by
  refine Finset.sum_nbij' (fun m ↦ -m) (fun m ↦ -m) ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all <;> omega


/-! ### The three identities -/

private lemma neg_one_zpow_symm (m : ℤ) : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
  rw [zpow_neg]; rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow]; norm_num
  · rw [h.neg_one_zpow]; norm_num

private lemma norm_neg_one_zpow (m : ℤ) : ‖(-1 : ℂ) ^ m‖ ≤ 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]


/-- **Corollary 2.7.8**, first identity (`p1:cor:three`). With `Σ*` the symmetric sum, each
series converging separately,
`sinh 2πy / sinh 3πy =
-(i√3/(6π)) Σ* (-1)ⁿ/(y - i(n + 1/3)) - (i√3/(6π)) Σ* (-1)ⁿ/(-y - i(n + 1/3))`. -/
theorem hyperbolic_three_expansions {y : ℂ} (hy : Complex.sinh (3 * π * y) ≠ 0) :
    ∃ L₁ L₂ : ℂ,
      HasSymmSum (fun n ↦ (-1 : ℂ) ^ n / (y - I * ((n : ℂ) + 1 / 3))) L₁ ∧
      HasSymmSum (fun n ↦ (-1 : ℂ) ^ n / (-y - I * ((n : ℂ) + 1 / 3))) L₂ ∧
      Complex.sinh (2 * π * y) / Complex.sinh (3 * π * y) =
        -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨L, hL, heq⟩ := hyperbolic_partialFractions (c := 2) (d := 3) (by norm_num) (by norm_num)
    (y := y) (by exact_mod_cast hy)
  set A : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (y - I * ((n : ℂ) + 1 / 3)) with hAdef
  set B : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (-y - I * ((n : ℂ) + 1 / 3)) with hBdef
  obtain ⟨L₁, h₁⟩ := hasSymmSum_inv_lattice (fun m ↦ (-1 : ℂ) ^ m) neg_one_zpow_symm
    norm_neg_one_zpow y (1 / 3)
  obtain ⟨L₂, h₂⟩ := hasSymmSum_inv_lattice (fun m ↦ (-1 : ℂ) ^ m) neg_one_zpow_symm
    norm_neg_one_zpow (-y) (1 / 3)
  have hA : HasSymmSum A L₁ := by
    convert h₁ using 2 with n; simp only [hAdef]; push_cast; ring_nf
  have hB : HasSymmSum B L₂ := by
    convert h₂ using 2 with n; simp only [hBdef]; push_cast; ring_nf
  refine ⟨L₁, L₂, hA, hB, ?_⟩
  -- the finite identity
  set f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * Real.sin (2 * n * π / 3) / (y - I * n / ((3 : ℝ) : ℂ))
    with hfdef
  have hs3 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c1 : ∀ m : ℤ, f (3 * m + 1) = -(Real.sqrt 3 / 2 : ℝ) * A m := by
    intro m
    have hsin : Real.sin (2 * ((3 * m + 1 : ℤ) : ℝ) * π / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * ((3 * m + 1 : ℤ) : ℝ) * π / 3 = 2 * π / 3 + (m : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, hs3]
    simp only [hfdef, hAdef, hsin]
    rw [zpow_add₀ (by norm_num), neg_one_zpow_three_mul, zpow_one]
    push_cast; ring_nf
  have c0 : ∀ m : ℤ, f (3 * m) = 0 := by
    intro m
    have hsin : Real.sin (2 * ((3 * m : ℤ) : ℝ) * π / 3) = 0 := by
      rw [show 2 * ((3 * m : ℤ) : ℝ) * π / 3 = 0 + (m : ℝ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp only [hfdef, hsin]; simp
  have cm : ∀ m : ℤ, f (3 * m - 1) = -(Real.sqrt 3 / 2 : ℝ) * B (-m) := by
    intro m
    have hsin : Real.sin (2 * ((3 * m - 1 : ℤ) : ℝ) * π / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * ((3 * m - 1 : ℤ) : ℝ) * π / 3 = -(2 * π / 3) + (m : ℝ) * (2 * π) by
        push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg, hs3]
    simp only [hfdef, hBdef, hsin]
    rw [zpow_sub₀ (by norm_num), neg_one_zpow_three_mul, zpow_one, neg_one_zpow_symm]
    have hd1 : y - I * ((((3 * m - 1 : ℤ) : ℂ))) / ((3 : ℝ) : ℂ) = -(-y - I * (((-m : ℤ) : ℂ) + 1 / 3)) := by
      push_cast; ring
    rw [hd1, div_neg]
    push_cast; ring_nf
  have hfin : ∀ M : ℕ, ∑ n ∈ Finset.Icc (-((3 * M + 1 : ℕ) : ℤ)) ((3 * M + 1 : ℕ) : ℤ), f n =
      -(Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, A m +
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, B m) := by
    intro M
    push_cast
    rw [sum_Icc_three, ← sum_Icc_neg B M, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [c1, c0, cm]; push_cast; ring
  -- pass to the limit
  have hL' : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-((3 * M + 1 : ℕ) : ℤ)) ((3 * M + 1 : ℕ) : ℤ),
      f n) atTop (𝓝 L) := by
    have h3 : Tendsto (fun M : ℕ ↦ 3 * M + 1) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ by simp only [id]; omega) tendsto_id
    have := hL.comp h3
    refine this.congr fun M ↦ ?_
    simp only [Function.comp_apply, hfdef]
  have hR : Tendsto (fun M : ℕ ↦ -(Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, A m +
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, B m)) atTop (𝓝 (-(Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂))) :=
    (hA.add hB).const_mul _
  have hLL : L = -(Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂) :=
    tendsto_nhds_unique hL' (hR.congr fun M ↦ (hfin M).symm)
  rw [show (2 : ℂ) * π * y = ((2 : ℝ) : ℂ) * π * y by norm_num,
    show (3 : ℂ) * π * y = ((3 : ℝ) : ℂ) * π * y by norm_num, heq, hLL]
  push_cast
  field_simp
  ring

/-- **Corollary 2.7.8**, second identity.
`cosh πy / cosh 3πy = -(i√3/(6π)) Σ* 1/(y - i(n + 1/6)) - (i√3/(6π)) Σ* 1/(-y - i(n + 1/6))`. -/
theorem hyperbolic_three_expansions_cosh {y : ℂ} (hy : Complex.cosh (3 * π * y) ≠ 0) :
    ∃ L₁ L₂ : ℂ,
      HasSymmSum (fun n ↦ 1 / (y - I * ((n : ℂ) + 1 / 6))) L₁ ∧
      HasSymmSum (fun n ↦ 1 / (-y - I * ((n : ℂ) + 1 / 6))) L₂ ∧
      Complex.cosh (π * y) / Complex.cosh (3 * π * y) =
        -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨L, hL, heq⟩ := hyperbolic_partialFractions_cosh (c := 1) (d := 3) (by norm_num)
    (by norm_num) (y := y) (by exact_mod_cast hy)
  set A : ℤ → ℂ := fun n ↦ 1 / (y - I * ((n : ℂ) + 1 / 6)) with hAdef
  set B : ℤ → ℂ := fun n ↦ 1 / (-y - I * ((n : ℂ) + 1 / 6)) with hBdef
  obtain ⟨L₁, h₁⟩ := hasSymmSum_inv_lattice (fun _ ↦ (1 : ℂ)) (fun _ ↦ rfl) (fun _ ↦ by simp)
    y (1 / 6)
  obtain ⟨L₂, h₂⟩ := hasSymmSum_inv_lattice (fun _ ↦ (1 : ℂ)) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (-y) (1 / 6)
  have hA : HasSymmSum A L₁ := by
    convert h₁ using 2 with n; simp only [hAdef]; push_cast; ring_nf
  have hB : HasSymmSum B L₂ := by
    convert h₂ using 2 with n; simp only [hBdef]; push_cast; ring_nf
  refine ⟨L₁, L₂, hA, hB, ?_⟩
  set f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * Real.cos (1 * π * (n + 1 / 2) / 3) /
    (y - I * ((n : ℂ) + 1 / 2) / ((3 : ℝ) : ℂ)) with hfdef
  have hsq : ∀ m : ℤ, ((-1 : ℂ) ^ m) ^ 2 = 1 := fun m ↦ by
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  have c0 : ∀ m : ℤ, f (3 * m) = (Real.sqrt 3 / 2 : ℝ) * A m := by
    intro m
    have hcos : Real.cos (1 * π * (((3 * m : ℤ) : ℝ) + 1 / 2) / 3) = (-1) ^ m * (Real.sqrt 3 / 2) := by
      rw [show 1 * π * (((3 * m : ℤ) : ℝ) + 1 / 2) / 3 = π / 6 + (m : ℝ) * π by push_cast; ring,
        Real.cos_add_int_mul_pi, Real.cos_pi_div_six]
    simp only [hfdef, hAdef, hcos]
    rw [neg_one_zpow_three_mul]
    have := hsq m
    push_cast
    field_simp
    linear_combination (6 * (y * 6 - I - I * (m : ℂ) * 6)⁻¹) * this
  have c1 : ∀ m : ℤ, f (3 * m + 1) = 0 := by
    intro m
    have hcos : Real.cos (1 * π * (((3 * m + 1 : ℤ) : ℝ) + 1 / 2) / 3) = 0 := by
      rw [show 1 * π * (((3 * m + 1 : ℤ) : ℝ) + 1 / 2) / 3 = π / 2 + (m : ℝ) * π by push_cast; ring,
        Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    simp only [hfdef, hcos]; simp
  have cm : ∀ m : ℤ, f (3 * m - 1) = (Real.sqrt 3 / 2 : ℝ) * B (-m) := by
    intro m
    have hcos : Real.cos (1 * π * (((3 * m - 1 : ℤ) : ℝ) + 1 / 2) / 3) =
        (-1) ^ m * (Real.sqrt 3 / 2) := by
      rw [show 1 * π * (((3 * m - 1 : ℤ) : ℝ) + 1 / 2) / 3 = -(π / 6) + (m : ℝ) * π by
        push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_pi_div_six]
    simp only [hfdef, hBdef, hcos]
    rw [zpow_sub₀ (by norm_num), neg_one_zpow_three_mul, zpow_one]
    have hd1 : y - I * ((((3 * m - 1 : ℤ) : ℂ)) + 1 / 2) / ((3 : ℝ) : ℂ) =
        -(-y - I * (((-m : ℤ) : ℂ) + 1 / 6)) := by push_cast; ring
    rw [hd1, div_neg]
    have := hsq m
    push_cast
    field_simp
    linear_combination ((-(y * 6) - I + I * (m : ℂ) * 6)⁻¹) * this
  have hfin : ∀ K : ℕ, ∑ n ∈ Finset.Icc (-((3 * K : ℕ) : ℤ) - 1) ((3 * K : ℕ) : ℤ), f n =
      (Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(K : ℤ)) K, A m +
        ∑ m ∈ Finset.Icc (-(K : ℤ)) K, B m) := by
    intro K
    push_cast
    rw [sum_Icc_half_three f c1, ← sum_Icc_neg B K, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [c0, cm]; push_cast; ring
  have hL' : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-((3 * K : ℕ) : ℤ) - 1) ((3 * K : ℕ) : ℤ),
      f n) atTop (𝓝 L) := by
    have h3 : Tendsto (fun K : ℕ ↦ 3 * K) atTop atTop :=
      tendsto_atTop_mono (fun K ↦ by simp only [id]; omega) tendsto_id
    exact (hL.comp h3).congr fun K ↦ by simp only [Function.comp_apply, hfdef]
  have hR : Tendsto (fun K : ℕ ↦ (Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(K : ℤ)) K, A m +
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, B m)) atTop (𝓝 ((Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂))) :=
    (hA.add hB).const_mul _
  have hLL : L = (Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂) :=
    tendsto_nhds_unique hL' (hR.congr fun K ↦ (hfin K).symm)
  rw [show (π : ℂ) * y = ((1 : ℝ) : ℂ) * π * y by norm_num,
    show (3 : ℂ) * π * y = ((3 : ℝ) : ℂ) * π * y by norm_num, heq, hLL]
  push_cast
  field_simp
  ring

/-- **Corollary 2.7.8**, third identity.
`sinh πy / sinh 3πy = -(i√3/(6π)) Σ* 1/(y - i(n + 1/3)) - (i√3/(6π)) Σ* 1/(-y - i(n + 1/3))`. -/
theorem hyperbolic_three_expansions_sinh {y : ℂ} (hy : Complex.sinh (3 * π * y) ≠ 0) :
    ∃ L₁ L₂ : ℂ,
      HasSymmSum (fun n ↦ 1 / (y - I * ((n : ℂ) + 1 / 3))) L₁ ∧
      HasSymmSum (fun n ↦ 1 / (-y - I * ((n : ℂ) + 1 / 3))) L₂ ∧
      Complex.sinh (π * y) / Complex.sinh (3 * π * y) =
        -(I * Real.sqrt 3 / (6 * π)) * L₁ - I * Real.sqrt 3 / (6 * π) * L₂ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨L, hL, heq⟩ := hyperbolic_partialFractions (c := 1) (d := 3) (by norm_num) (by norm_num)
    (y := y) (by exact_mod_cast hy)
  set A : ℤ → ℂ := fun n ↦ 1 / (y - I * ((n : ℂ) + 1 / 3)) with hAdef
  set B : ℤ → ℂ := fun n ↦ 1 / (-y - I * ((n : ℂ) + 1 / 3)) with hBdef
  obtain ⟨L₁, h₁⟩ := hasSymmSum_inv_lattice (fun _ ↦ (1 : ℂ)) (fun _ ↦ rfl) (fun _ ↦ by simp)
    y (1 / 3)
  obtain ⟨L₂, h₂⟩ := hasSymmSum_inv_lattice (fun _ ↦ (1 : ℂ)) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (-y) (1 / 3)
  have hA : HasSymmSum A L₁ := by
    convert h₁ using 2 with n; simp only [hAdef]; push_cast; ring_nf
  have hB : HasSymmSum B L₂ := by
    convert h₂ using 2 with n; simp only [hBdef]; push_cast; ring_nf
  refine ⟨L₁, L₂, hA, hB, ?_⟩
  set f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * Real.sin (1 * n * π / 3) / (y - I * n / ((3 : ℝ) : ℂ))
    with hfdef
  have hsq : ∀ m : ℤ, ((-1 : ℂ) ^ m) ^ 2 = 1 := fun m ↦ by
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow]; norm_num
    · rw [h.neg_one_zpow]; norm_num
  have c1 : ∀ m : ℤ, f (3 * m + 1) = -(Real.sqrt 3 / 2 : ℝ) * A m := by
    intro m
    have hsin : Real.sin (1 * ((3 * m + 1 : ℤ) : ℝ) * π / 3) = (-1) ^ m * (Real.sqrt 3 / 2) := by
      rw [show 1 * ((3 * m + 1 : ℤ) : ℝ) * π / 3 = π / 3 + (m : ℝ) * π by push_cast; ring,
        Real.sin_add_int_mul_pi, Real.sin_pi_div_three]
    simp only [hfdef, hAdef, hsin]
    rw [zpow_add₀ (by norm_num), neg_one_zpow_three_mul, zpow_one]
    have := hsq m
    push_cast
    field_simp
    linear_combination (-(y * 3 - I - I * (m : ℂ) * 3)⁻¹) * this
  have c0 : ∀ m : ℤ, f (3 * m) = 0 := by
    intro m
    have hsin : Real.sin (1 * ((3 * m : ℤ) : ℝ) * π / 3) = 0 := by
      rw [show 1 * ((3 * m : ℤ) : ℝ) * π / 3 = (m : ℝ) * π by push_cast; ring,
        Real.sin_int_mul_pi]
    simp only [hfdef, hsin]; simp
  have cm : ∀ m : ℤ, f (3 * m - 1) = -(Real.sqrt 3 / 2 : ℝ) * B (-m) := by
    intro m
    have hsin : Real.sin (1 * ((3 * m - 1 : ℤ) : ℝ) * π / 3) = -((-1) ^ m * (Real.sqrt 3 / 2)) := by
      rw [show 1 * ((3 * m - 1 : ℤ) : ℝ) * π / 3 = -(π / 3) + (m : ℝ) * π by push_cast; ring,
        Real.sin_add_int_mul_pi, Real.sin_neg, Real.sin_pi_div_three]; ring
    simp only [hfdef, hBdef, hsin]
    rw [zpow_sub₀ (by norm_num), neg_one_zpow_three_mul, zpow_one]
    have hd1 : y - I * ((((3 * m - 1 : ℤ) : ℂ))) / ((3 : ℝ) : ℂ) =
        -(-y - I * (((-m : ℤ) : ℂ) + 1 / 3)) := by push_cast; ring
    rw [hd1, div_neg]
    have := hsq m
    push_cast
    field_simp
    linear_combination (-(-(y * 3) - I + I * (m : ℂ) * 3)⁻¹) * this
  have hfin : ∀ M : ℕ, ∑ n ∈ Finset.Icc (-((3 * M + 1 : ℕ) : ℤ)) ((3 * M + 1 : ℕ) : ℤ), f n =
      -(Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, A m +
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, B m) := by
    intro M
    push_cast
    rw [sum_Icc_three, ← sum_Icc_neg B M, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [c1, c0, cm]; push_cast; ring
  have hL' : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-((3 * M + 1 : ℕ) : ℤ)) ((3 * M + 1 : ℕ) : ℤ),
      f n) atTop (𝓝 L) := by
    have h3 : Tendsto (fun M : ℕ ↦ 3 * M + 1) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ by simp only [id]; omega) tendsto_id
    exact (hL.comp h3).congr fun M ↦ by simp only [Function.comp_apply, hfdef]
  have hR : Tendsto (fun M : ℕ ↦ -(Real.sqrt 3 / 2 : ℝ) * (∑ m ∈ Finset.Icc (-(M : ℤ)) M, A m +
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, B m)) atTop (𝓝 (-(Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂))) :=
    (hA.add hB).const_mul _
  have hLL : L = -(Real.sqrt 3 / 2 : ℝ) * (L₁ + L₂) :=
    tendsto_nhds_unique hL' (hR.congr fun M ↦ (hfin M).symm)
  rw [show (π : ℂ) * y = ((1 : ℝ) : ℂ) * π * y by norm_num,
    show (3 : ℂ) * π * y = ((3 : ℝ) : ℂ) * π * y by norm_num, heq, hLL]
  push_cast
  field_simp
  ring

/-! ## Row 2.7.9 (`p1:lem:g-cusp`) -/

private lemma coe_smul_SL'' (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply γ τ

private lemma norm_cexp_mul_I' (x : ℝ) : ‖cexp ((x : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- `γ` transforms `‖g_{a,b}‖` with weight `3/2` (Step 2 of Lemma 2.7.9, with norms). -/
private def GGood (γ : SL(2, ℤ)) : Prop :=
  ∀ a b : ℝ, ∃ a' b' : ℝ, ∀ τ : ℍ, ‖unaryTheta a b ((γ • τ : ℍ) : ℂ)‖ =
    ‖(γ 1 0 : ℂ) * τ + γ 1 1‖ ^ (3 / 2 : ℝ) * ‖unaryTheta a' b' τ‖

private lemma gGood_one : GGood 1 := fun a b ↦ ⟨a, b, fun τ ↦ by simp⟩

private lemma gGood_T : GGood ModularGroup.T := by
  intro a b
  refine ⟨a, a + b + 1 / 2, fun τ ↦ ?_⟩
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by rw [coe_smul_SL'']; simp [ModularGroup.T]
  have hj : (ModularGroup.T 1 0 : ℂ) * τ + ModularGroup.T 1 1 = 1 := by simp [ModularGroup.T]
  rw [hT, hj, unaryTheta_tau_add_one a b τ.im_pos, norm_mul,
    show -π * I * (a : ℂ) * (a + 1) = ((-π * a * (a + 1) : ℝ) : ℂ) * I by push_cast; ring,
    norm_cexp_mul_I']
  simp

private lemma gGood_T_inv : GGood ModularGroup.T⁻¹ := by
  intro a b
  refine ⟨a, b - a - 1 / 2, fun τ ↦ ?_⟩
  have hT : ((ModularGroup.T⁻¹ • τ : ℍ) : ℂ) = τ - 1 := by
    rw [coe_smul_SL'']; simp [ModularGroup.T, Matrix.SpecialLinearGroup.SL2_inv_expl]; ring
  have hj : ((ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 : ℂ) * τ + (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
    simp [ModularGroup.T, Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hτ' : 0 < ((τ : ℂ) - 1).im := by simpa using τ.im_pos
  have h := unaryTheta_tau_add_one a (b - a - 1 / 2) hτ'
  rw [sub_add_cancel, show a + (b - a - 1 / 2) + 1 / 2 = b by ring] at h
  rw [hT, hj, h, norm_mul,
    show -π * I * (a : ℂ) * (a + 1) = ((-π * a * (a + 1) : ℝ) : ℂ) * I by push_cast; ring,
    norm_cexp_mul_I']
  simp

private lemma norm_S_factor (a b : ℝ) (τ : ℍ) :
    ‖I * cexp (2 * π * I * a * b) * ((-I * τ) * sqrtBranch (-I * τ))‖ = ‖(τ : ℂ)‖ ^ (3 / 2 : ℝ) := by
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [norm_mul, norm_mul, norm_I, one_mul,
    show 2 * π * I * (a : ℂ) * b = ((2 * π * a * b : ℝ) : ℂ) * I by push_cast; ring,
    norm_cexp_mul_I', one_mul, norm_mul, show sqrtBranch (-I * τ) = (-I * τ) ^ ((1 / 2 : ℝ) : ℂ) by
      simp [sqrtBranch, Complex.sqrt], norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul,
    ← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]
  norm_num

private lemma gGood_S : GGood ModularGroup.S := by
  intro a b
  refine ⟨b, -a, fun τ ↦ ?_⟩
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by rw [coe_smul_SL'']; simp [ModularGroup.S]
  have hj : (ModularGroup.S 1 0 : ℂ) * τ + ModularGroup.S 1 1 = τ := by simp [ModularGroup.S]
  rw [hS, hj, unaryTheta_S a b τ.im_pos, norm_mul, norm_S_factor]

private lemma gGood_S_inv : GGood ModularGroup.S⁻¹ := by
  intro a b
  refine ⟨b, -a, fun τ ↦ ?_⟩
  have hS : ((ModularGroup.S⁻¹ • τ : ℍ) : ℂ) = -1 / τ := by
    rw [coe_smul_SL'']; simp [ModularGroup.S, Matrix.SpecialLinearGroup.SL2_inv_expl]
    rw [neg_div, one_div]
  have hj : ((ModularGroup.S⁻¹ : SL(2, ℤ)) 1 0 : ℂ) * τ + (ModularGroup.S⁻¹ : SL(2, ℤ)) 1 1 = -τ := by
    simp [ModularGroup.S, Matrix.SpecialLinearGroup.SL2_inv_expl]
  rw [hS, hj, unaryTheta_S a b τ.im_pos, norm_mul, norm_S_factor, norm_neg]

private lemma gGood_mul {γ₁ γ₂ : SL(2, ℤ)} (h₁ : GGood γ₁) (h₂ : GGood γ₂) : GGood (γ₁ * γ₂) := by
  intro a b
  obtain ⟨a₁, b₁, H₁⟩ := h₁ a b
  obtain ⟨a₂, b₂, H₂⟩ := h₂ a₁ b₁
  refine ⟨a₂, b₂, fun τ ↦ ?_⟩
  rw [mul_smul, H₁, H₂, ← mul_assoc, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul,
    j_cocycle]

private lemma gGood_all (γ : SL(2, ℤ)) : GGood γ := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hmem using Subgroup.closure_induction'' with
  | mem x hx =>
    rcases hx with rfl | rfl
    exacts [gGood_S, gGood_T]
  | inv_mem x hx =>
    rcases hx with rfl | rfl
    exacts [gGood_S_inv, gGood_T_inv]
  | one => exact gGood_one
  | mul x y _ _ hx hy => exact gGood_mul hx hy


private lemma norm_unaryThetaTerm' (a b : ℝ) (n : ℤ) (τ : ℂ) :
    ‖unaryThetaTerm a b n τ‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * τ.im) := by
  rw [unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, pow_two, mul_im, re_ofNat,
    im_ofNat]
  ring

/-- A positive lower bound for `|n + a|` over `n + a ≠ 0`. -/
private lemma exists_gap (a : ℝ) : ∃ δ > 0, ∀ n : ℤ, (n : ℝ) + a ≠ 0 → δ ≤ |(n : ℝ) + a| := by
  by_cases hf : Int.fract a = 0
  · refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    have ha : a = ⌊a⌋ := by have := Int.floor_add_fract a; rw [hf, add_zero] at this; exact this.symm
    rw [ha] at hn ⊢
    have hk : (n + ⌊a⌋ : ℤ) ≠ 0 := by intro h; apply hn; exact_mod_cast h
    have : (1 : ℝ) ≤ |((n + ⌊a⌋ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    simpa using this
  · have hf0 : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg a) (Ne.symm hf)
    have hf1 : Int.fract a < 1 := Int.fract_lt_one a
    refine ⟨min (Int.fract a) (1 - Int.fract a), lt_min hf0 (by linarith), fun n _ ↦ ?_⟩
    have ha : a = ⌊a⌋ + Int.fract a := (Int.floor_add_fract a).symm
    set k : ℤ := n + ⌊a⌋
    have hna : (n : ℝ) + a = k + Int.fract a := by simp only [k]; push_cast; linarith
    rw [hna]
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; exact (min_le_left _ _).trans (by linarith)
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; exact (min_le_right _ _).trans (by linarith)

/-- Step 3 of Lemma 2.7.9: exponential decay of `g_{a,b}` at `i∞`. -/
private lemma unaryTheta_decay (a b : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ w.im → ‖unaryTheta a b w‖ ≤ C * Real.exp (-c * w.im) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap a
  have hsum : Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1) := by
    have := unaryTheta_summable a 0 (τ := I) (by simp)
    refine this.congr fun n ↦ ?_
    rw [norm_unaryThetaTerm']; simp
  refine ⟨Real.exp (π * δ ^ 2) * ∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1),
    π * δ ^ 2, by positivity, fun w hw ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  have hb : ∀ n : ℤ, ‖unaryThetaTerm a b n w‖ ≤ Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
      (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by
    intro n
    rw [norm_unaryThetaTerm']
    by_cases hn : (n : ℝ) + a = 0
    · rw [hn, abs_zero, zero_mul, zero_mul, mul_zero]
    · have hν := hgap n hn
      have hν2 : δ ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
        rw [← sq_abs ((n : ℝ) + a)]; exact pow_le_pow_left₀ hδ.le hν 2
      have : Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) ≤
          Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
            Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1) := by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hν2 (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ w.im - 1))
        nlinarith
      calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im)
          ≤ |(n : ℝ) + a| * (Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
            Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) := by gcongr
        _ = _ := by ring
  calc ‖unaryTheta a b w‖ ≤ ∑' n : ℤ, ‖unaryThetaTerm a b n w‖ :=
        norm_tsum_le_tsum_norm (unaryTheta_summable a b hw0)
    _ ≤ ∑' n : ℤ, Real.exp (π * δ ^ 2) * Real.exp (-(π * δ ^ 2) * w.im) *
          (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 1)) :=
        (unaryTheta_summable a b hw0).tsum_le_tsum hb (hsum.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring


/-- **Lemma 2.7.9** (`p1:lem:g-cusp`), equation `(eq:gcuspquant)`. For `a, b ∈ ℝ` and
`ξ ∈ ℚ` there are `C, c > 0` with `|g_{a,b}(ξ + iv)| ≤ C v^{-3/2} e^{-c/v}` for `0 < v ≤ 1`. -/
theorem unaryTheta_cusp_bound (a b : ℝ) (ξ : ℚ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ Ioc (0 : ℝ) 1,
      ‖unaryTheta a b ((ξ : ℂ) + v * I)‖ ≤ C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) := by
  set p : ℤ := ξ.num with hp
  set q : ℤ := (ξ.den : ℤ) with hq
  have hq0 : 0 < q := by simp [hq, ξ.den_pos]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [hp, hq, Int.gcd] using ξ.reduced
  obtain ⟨u, v₀, huv⟩ := hcop
  have hξ : (ξ : ℂ) = p / q := by
    have := Rat.num_div_den ξ
    rw [← this]; push_cast; simp [hp, hq]
  let γ : SL(2, ℤ) := ⟨!![p, -v₀; q, u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  obtain ⟨a', b', H⟩ := gGood_all γ a b
  obtain ⟨C', c', hc', hdec⟩ := unaryTheta_decay a' b'
  set c : ℝ := c' / (q : ℝ) ^ 2 with hcdef
  have hc : 0 < c := by positivity
  -- the cusp-width computation
  have hnear : ∀ t : ℝ, 0 < t → t ≤ 1 / (q : ℝ) ^ 2 →
      ‖unaryTheta a b ((ξ : ℂ) + t * I)‖ ≤
        (q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / t) := by
    intro t ht htq
    set τH : ℍ := ⟨(ξ : ℂ) + t * I, by simpa using ht⟩
    set w : ℍ := γ⁻¹ • τH
    have hback : γ • w = τH := smul_inv_smul γ τH
    have hw : (w : ℂ) = -u / q + I / ((q : ℂ) ^ 2 * t) := by
      have h1 := coe_smul_SL'' γ⁻¹ τH
      have e00 : (((γ⁻¹ : SL(2, ℤ)) 0 0 : ℤ) : ℂ) = u := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [γ]
      have e01 : (((γ⁻¹ : SL(2, ℤ)) 0 1 : ℤ) : ℂ) = v₀ := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [γ]
      have e10 : (((γ⁻¹ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) = -q := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [γ]
      have e11 : (((γ⁻¹ : SL(2, ℤ)) 1 1 : ℤ) : ℂ) = p := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [γ]
      rw [e00, e01, e10, e11, show ((τH : ℍ) : ℂ) = (ξ : ℂ) + t * I from rfl, hξ] at h1
      show ((γ⁻¹ • τH : ℍ) : ℂ) = _
      rw [h1]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hden : -(q : ℂ) * ((p : ℂ) / q + t * I) + p = -(q * t) * I := by field_simp; ring
      rw [hden]
      field_simp
      linear_combination (-1 : ℂ) * (by exact_mod_cast huv : (u : ℂ) * p + v₀ * q = 1) +
        (-1 : ℂ) * I_sq
    have him : (w : ℂ).im = 1 / ((q : ℝ) ^ 2 * t) := by
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hw, show -(u : ℂ) / q + I / ((q : ℂ) ^ 2 * t) =
        ((-(u : ℝ) / q : ℝ) : ℂ) + ((1 / ((q : ℝ) ^ 2 * t) : ℝ) : ℂ) * I by push_cast; field_simp,
        add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have hj : (γ 1 0 : ℂ) * w + γ 1 1 = I / (q * t) := by
      simp only [γ, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_fin_const]
      rw [hw]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp; ring
    have hjn : ‖(γ 1 0 : ℂ) * w + γ 1 1‖ = 1 / ((q : ℝ) * t) := by
      rw [hj, norm_div, norm_I, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, abs_of_pos hqR]
    have hw1 : 1 ≤ (w : ℂ).im := by
      rw [him, le_div_iff₀ (by positivity), one_mul]
      rwa [le_div_iff₀ (by positivity), mul_comm] at htq
    have := H w
    rw [hback, hjn] at this
    rw [show ((ξ : ℂ) + t * I) = ((τH : ℍ) : ℂ) from rfl, this]
    have hd := hdec w hw1
    rw [him] at hd
    have hexp : Real.exp (-c' * (1 / ((q : ℝ) ^ 2 * t))) = Real.exp (-c / t) := by
      congr 1; rw [hcdef]; field_simp
    rw [hexp] at hd
    have hpow : (1 / ((q : ℝ) * t)) ^ (3 / 2 : ℝ) = (q : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hqR.le ht.le, Real.rpow_neg hqR.le,
        Real.rpow_neg ht.le, mul_inv]
    rw [hpow]
    calc (q : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) * ‖unaryTheta a' b' (w : ℂ)‖
        ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) * (|C'| * Real.exp (-c / t)) := by
          gcongr
          exact hd.trans (by gcongr; exact le_abs_self _)
      _ = _ := by ring
  -- the compact middle range
  have hcont : ContinuousOn (fun t : ℝ ↦ unaryTheta a b ((ξ : ℂ) + t * I))
      (Icc (1 / (q : ℝ) ^ 2) 1) := by
    refine (unaryTheta_differentiableOn a b).continuousOn.comp (by fun_prop) fun t ht ↦ ?_
    have : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    simpa using this
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| + (|M| + 1) * Real.exp (c * (q : ℝ) ^ 2) + 1, c,
    by positivity, hc, fun t ht ↦ ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have hpos : 0 < t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / t) := by positivity
  rcases le_or_gt t (1 / (q : ℝ) ^ 2) with htq | htq
  · refine (hnear t ht0 htq).trans ?_
    have : (q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| ≤
        (q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| + (|M| + 1) * Real.exp (c * (q : ℝ) ^ 2) + 1 := by
      have := Real.exp_pos (c * (q : ℝ) ^ 2)
      nlinarith [abs_nonneg M]
    calc (q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / t)
        = ((q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'|) * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / t)) := by ring
      _ ≤ ((q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| + (|M| + 1) * Real.exp (c * (q : ℝ) ^ 2) + 1) *
            (t ^ (-(3 / 2 : ℝ)) * Real.exp (-c / t)) := by gcongr
      _ = _ := by ring
  · have hM' := hM t ⟨htq.le, ht1⟩
    have h1 : 1 ≤ t ^ (-(3 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1
      (by norm_num)
    have h2 : 1 ≤ Real.exp (c * (q : ℝ) ^ 2) * Real.exp (-c / t) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      have : 1 / t ≤ (q : ℝ) ^ 2 := by
        rw [div_le_iff₀ ht0]; rw [div_lt_iff₀ (by positivity)] at htq; linarith
      have : c / t ≤ c * (q : ℝ) ^ 2 := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left this hc.le
      linarith [show -c / t = -(c / t) by ring]
    calc ‖unaryTheta a b ((ξ : ℂ) + t * I)‖ ≤ |M| + 1 := by linarith [le_abs_self M]
      _ ≤ (|M| + 1) * (Real.exp (c * (q : ℝ) ^ 2) * Real.exp (-c / t)) * t ^ (-(3 / 2 : ℝ)) := by
          have h3 : 1 ≤ (Real.exp (c * (q : ℝ) ^ 2) * Real.exp (-c / t)) * t ^ (-(3 / 2 : ℝ)) :=
            one_le_mul_of_one_le_of_one_le h2 h1
          nlinarith [abs_nonneg M]
      _ ≤ _ := by
          have := hpos
          have h4 : 0 ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) * |C'| := by positivity
          nlinarith [Real.exp_pos (c * (q : ℝ) ^ 2), abs_nonneg M]

/-- Lemma 2.7.9: `g_{a,b}(τ) → 0` as `τ ↓ ξ` vertically within `ℍ`. -/
theorem unaryTheta_tendsto_zero_at_cusp (a b : ℝ) (ξ : ℚ) :
    Tendsto (fun v : ℝ ↦ unaryTheta a b ((ξ : ℂ) + v * I)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hb⟩ := unaryTheta_cusp_bound a b ξ
  have hlim : Tendsto (fun v : ℝ ↦ C * (v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) c hc).comp tendsto_inv_nhdsGT_zero
    have h' : Tendsto (fun v : ℝ ↦ v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v)) (𝓝[>] 0) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      simp only [Function.comp_apply]
      rw [Real.inv_rpow (le_of_lt hv), Real.rpow_neg (le_of_lt hv), div_eq_mul_inv]
      ring_nf
    simpa using h'.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with v hv
  rw [← mul_assoc]; exact hb v hv

end MockTheta.LerchSums
