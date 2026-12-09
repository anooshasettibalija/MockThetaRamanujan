import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Mordell

/-!
# The Jacobi theta function `ϑ`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.3 The Jacobi theta function `ϑ`.

The two-variable theta function `ϑ(z; τ) = ∑_{ν ∈ 1/2 + ℤ} e^{πiν²τ + 2πiν(z + 1/2)}`, its
convergence and holomorphy, Fourier rigidity of quasi-periodic entire functions, zeros of
infinite products, and Zwegers' Proposition 1.3 (elliptic and modular laws, zeros, the Jacobi
triple product, `ϑ'(0) = -2πη³`), together with the `T`- and `S`-laws of `η`.

## Main declarations
* `MockTheta.LerchSums.jacobiTheta` — Definition `p1:def:theta`; `jacobiTheta_summable` is Lemma
  `p1:lem:theta-conv`.
* `MockTheta.LerchSums.quasiPeriodic_fourier_rigidity` — Lemma `p1:lem:qpfourier`(a) (parts (b)–(d)
  follow it).
* `MockTheta.LerchSums.tprod_one_add_eq_zero_iff` — Lemma `p1:lem:prodzero`.
* `MockTheta.LerchSums.jacobiTheta_add_one`, `MockTheta.LerchSums.jacobiTheta_add_tau` — Proposition
  `p1:prop:theta`(1), (2); parts (3)–(10) are the following theorems, one per part.
* `MockTheta.LerchSums.jacobiTheta_eq_zero_iff` — Proposition `p1:prop:theta`(5): the zeros are `ℤτ + ℤ`.
* `MockTheta.LerchSums.jacobiTheta_S` — Proposition `p1:prop:theta`(7).
* `MockTheta.LerchSums.jacobiTheta_triple_product` — Proposition `p1:prop:theta`(8).
* `MockTheta.LerchSums.deriv_jacobiTheta_zero_eq_eta_cube` — Proposition `p1:prop:theta`(10).
* `MockTheta.LerchSums.eta_T_and_S` — Lemma `p1:lem:eta-laws`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.3.1`, `2.3.2`, `2.3.3`,
`2.3.4`, `2.3.5`, `2.3.6`.

`jacobiTheta` here is the TeX's `ϑ(z; τ)`, not Mathlib's one-variable `_root_.jacobiTheta`. The
sum over `ν ∈ 1/2 + ℤ` is indexed by `n : ℤ`, `ν = n + 1/2`.
-/

namespace MockTheta.LerchSums

open Complex Real Filter Topology Set

/-! ## Row 2.3.1 (`p1:def:theta`) -/

/-- The term of `ϑ` at `ν = n + 1/2`: `e^{πiν²τ + 2πiν(z + 1/2)}`. -/
noncomputable def jacobiThetaTerm (n : ℤ) (z τ : ℂ) : ℂ :=
  cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))

/-- **Definition 2.3.1** (`p1:def:theta`). For `z ∈ ℂ`, `τ ∈ ℍ`,
`ϑ(z; τ) = Σ_{ν ∈ 1/2 + ℤ} e^{πiν²τ + 2πiν(z + 1/2)}`. -/
noncomputable def jacobiTheta (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, jacobiThetaTerm n z τ

/-! ## Row 2.3.2 (`p1:lem:theta-conv`) -/

/-- `ϑ`'s term in terms of Mathlib's `jacobiTheta₂_term`. -/
private lemma jacobiThetaTerm_eq (n : ℤ) (z τ : ℂ) :
    jacobiThetaTerm n z τ =
      jacobiTheta₂_term n (z + 1 / 2 + τ / 2) τ * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
  unfold jacobiThetaTerm jacobiTheta₂_term
  rw [← Complex.exp_add]; congr 1; ring

/-- `ϑ(z; τ) = θ₂(z + 1/2 + τ/2, τ) e^{πiτ/4 + πi(z + 1/2)}` with Mathlib's `jacobiTheta₂`. -/
private lemma jacobiTheta_eq_jacobiTheta₂ (z τ : ℂ) :
    jacobiTheta z τ =
      jacobiTheta₂ (z + 1 / 2 + τ / 2) τ * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
  unfold jacobiTheta jacobiTheta₂
  simp_rw [jacobiThetaTerm_eq]
  exact tsum_mul_right

private lemma norm_jacobiThetaTerm_le {c ε : ℝ} {z τ : ℂ} (hz : |z.im| ≤ c) (hτ : ε ≤ τ.im)
    (hε : 0 < ε) (n : ℤ) :
    ‖jacobiThetaTerm n z τ‖ ≤
      Real.exp (π * c) * Real.exp (-π * (ε * n ^ 2 - 2 * (c + ε / 2) * |n|)) := by
  unfold jacobiThetaTerm
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)).re
      = -π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im - 2 * π * ((n : ℝ) + 1 / 2) * z.im := by
    simp [sq]; ring
  rw [hre]
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hc : 0 ≤ c := (abs_nonneg _).trans hz
  have h1 : ν ^ 2 * ε ≤ ν ^ 2 * τ.im := mul_le_mul_of_nonneg_left hτ (sq_nonneg ν)
  have h2 : -(ν * z.im) ≤ |ν| * c := by
    have := neg_abs_le (ν * z.im); rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg ν)]
  have h3 : |ν| ≤ |(n : ℝ)| + 1 / 2 := by
    have := abs_add_le (n : ℝ) (1 / 2); simpa [ν, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hν : ν ^ 2 = (n : ℝ) ^ 2 + n + 1 / 4 := by simp only [ν]; ring
  have h4 : (n : ℝ) ^ 2 - |(n : ℝ)| ≤ ν ^ 2 := by
    have := neg_abs_le (n : ℝ); rw [hν]; linarith
  have hp := Real.pi_pos
  rw [Int.cast_abs]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hc) hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hε.le) hp.le]

/-- **Lemma 2.3.2** (`p1:lem:theta-conv`). For `c > 0`, `ε > 0` the series of `ϑ` converges
absolutely on `{(z, τ) | |Im z| ≤ c, Im τ ≥ ε}`. -/
theorem jacobiTheta_summable {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {z τ : ℂ}
    (hz : |z.im| ≤ c) (hτ : ε ≤ τ.im) :
    Summable (fun n : ℤ ↦ ‖jacobiThetaTerm n z τ‖) := by
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound (c + ε / 2) hε 0).mul_left (Real.exp (π * c))
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hb
  simpa using norm_jacobiThetaTerm_le hz hτ hε n

/-- Lemma 2.3.2: the convergence is uniform on `{(z, τ) | |Im z| ≤ c, Im τ ≥ ε}`. -/
theorem jacobiTheta_tendstoUniformlyOn {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    TendstoUniformlyOn (fun (s : Finset ℤ) (p : ℂ × ℂ) ↦ ∑ n ∈ s, jacobiThetaTerm n p.1 p.2)
      (fun p ↦ jacobiTheta p.1 p.2) atTop {p : ℂ × ℂ | |p.1.im| ≤ c ∧ ε ≤ p.2.im} := by
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound (c + ε / 2) hε 0).mul_left (Real.exp (π * c))
  refine tendstoUniformlyOn_tsum hb (fun n p hp ↦ ?_)
  simpa using norm_jacobiThetaTerm_le hp.1 hp.2 hε n

/-- Lemma 2.3.2: `ϑ` is holomorphic in `z` on `ℂ`. -/
theorem jacobiTheta_differentiable_z (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ jacobiTheta z τ) := by
  intro z
  simp_rw [jacobiTheta_eq_jacobiTheta₂]
  have h1 : DifferentiableAt ℂ (fun z ↦ jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) z :=
    (differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop)
  exact h1.mul (by fun_prop)

/-- Lemma 2.3.2: `ϑ` is holomorphic in `τ` on `ℍ`. -/
theorem jacobiTheta_differentiableOn_tau (z : ℂ) :
    DifferentiableOn ℂ (fun τ ↦ jacobiTheta z τ) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  simp_rw [jacobiTheta_eq_jacobiTheta₂]
  have hF := (hasFDerivAt_jacobiTheta₂ (z + 1 / 2 + τ / 2) (hτ : 0 < τ.im)).differentiableAt
  have h1 : DifferentiableAt ℂ (fun τ ↦ jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) τ := by
    exact hF.comp τ (f := fun τ : ℂ ↦ (z + 1 / 2 + τ / 2, τ)) (by fun_prop)
  exact (h1.mul (by fun_prop)).differentiableWithinAt

/-- Lemma 2.3.2: `ϑ` is jointly continuous on `ℂ × ℍ`. -/
theorem jacobiTheta_continuousOn :
    ContinuousOn (fun p : ℂ × ℂ ↦ jacobiTheta p.1 p.2) {p : ℂ × ℂ | 0 < p.2.im} := by
  intro p hp
  simp_rw [jacobiTheta_eq_jacobiTheta₂]
  have hc := continuousAt_jacobiTheta₂ (p.1 + 1 / 2 + p.2 / 2) (hp : 0 < p.2.im)
  have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ jacobiTheta₂ (p.1 + 1 / 2 + p.2 / 2) p.2) p := by
    exact hc.comp (f := fun p : ℂ × ℂ ↦ (p.1 + 1 / 2 + p.2 / 2, p.2)) (by fun_prop)
  exact (h1.mul (by fun_prop)).continuousWithinAt

/-! ## Row 2.3.3 (`p1:lem:qpfourier`) -/

/-- `a_n(f; y) = ∫_0^1 f(x + iy) e^{-2πin(x + iy)} dx` (Lemma 2.3.3). -/
noncomputable def fourierCoeffAt (f : ℂ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f (x + y * I) * cexp (-2 * π * I * n * (x + y * I))

/-- `V_m(C)` (Lemma 2.3.3(d)): entire `f` with `f(z + 1) = f(z)` and
`f(z + τ) = C e^{-2πimz} f(z)`. -/
def quasiPeriodicSpace (τ C : ℂ) (m : ℤ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ (∀ z, f (z + 1) = f z) ∧
    ∀ z, f (z + τ) = C * cexp (-2 * π * I * m * z) * f z}
  add_mem' := by
    rintro f g ⟨hf, hf1, hfτ⟩ ⟨hg, hg1, hgτ⟩
    refine ⟨hf.add hg, fun z ↦ ?_, fun z ↦ ?_⟩
    · simp [hf1, hg1]
    · simp only [Pi.add_apply, hfτ, hgτ]; ring
  zero_mem' := ⟨differentiable_const 0, fun _ ↦ rfl, fun z ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf1, hfτ⟩
    refine ⟨hf.const_smul c, fun z ↦ ?_, fun z ↦ ?_⟩
    · simp [hf1]
    · simp only [Pi.smul_apply, smul_eq_mul, hfτ]; ring

/-- The integrand of `a_n(f; y)` as an entire function of `w = x + iy`. -/
private lemma differentiable_fourierIntegrand {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℤ) :
    Differentiable ℂ (fun w ↦ f w * cexp (-2 * π * I * n * w)) :=
  hf.mul (by fun_prop)

private lemma fourierIntegrand_add_one {f : ℂ → ℂ} (h1 : ∀ z, f (z + 1) = f z) (n : ℤ) (w : ℂ) :
    f (w + 1) * cexp (-2 * π * I * n * (w + 1)) = f w * cexp (-2 * π * I * n * w) := by
  rw [h1]; congr 1
  rw [show -2 * π * I * n * (w + 1) = -2 * π * I * n * w + (-n : ℤ) * (2 * π * I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fourierCoeffAt_indep {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = f z) (n : ℤ) (y y' : ℝ) :
    fourierCoeffAt f n y = fourierCoeffAt f n y' := by
  set g := fun w ↦ f w * cexp (-2 * π * I * n * w)
  have hg := differentiable_fourierIntegrand hf n
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn g (y * I) (1 + y' * I)
    hg.differentiableOn
  simp only [mul_re, I_re, mul_zero, ofReal_re, I_im, mul_one, sub_zero, add_re,
    one_re, ofReal_im, add_im, one_im, mul_im, zero_add, add_zero, ofReal_one,
    ofReal_zero] at hrect
  have hside : (∫ t : ℝ in y..y', g (1 + t * I)) = ∫ t : ℝ in y..y', g (0 + t * I) := by
    congr 1; funext t
    simp only [g]; rw [show (1 : ℂ) + t * I = (0 + t * I) + 1 by ring]
    exact fourierIntegrand_add_one h1 n _
  unfold fourierCoeffAt
  simp only [zero_add] at hside hrect
  have : (∫ x : ℝ in (0 : ℝ)..1, g (x + y * I)) = ∫ x : ℝ in (0 : ℝ)..1, g (x + y' * I) := by
    rw [hside] at hrect; linear_combination hrect
  simpa [g] using this

/-- A 1-periodic continuous `φ : ℝ → ℂ` as a continuous map on `AddCircle 1`. -/
private noncomputable def toCircleMap {φ : ℝ → ℂ} (hφ : Continuous φ) (hp : Function.Periodic φ 1) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨hp.lift, continuous_coinduced_dom.2 (by
    change Continuous (hp.lift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)))
    have : hp.lift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = φ := funext fun x ↦ hp.lift_coe x
    rw [this]; exact hφ)⟩

private lemma fourierCoeff_toCircleMap {φ : ℝ → ℂ} (hφ : Continuous φ) (hp : Function.Periodic φ 1)
    (n : ℤ) :
    fourierCoeff (toCircleMap hφ hp) n = ∫ x in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * φ x := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [zero_add, div_one, one_smul, smul_eq_mul]
  congr 1; funext x
  rw [fourier_coe_apply]
  simp only [toCircleMap, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  congr 2; push_cast; ring

private lemma eq_zero_of_fourierCoeffAt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = f z) (h0 : ∀ n : ℤ, fourierCoeffAt f n 0 = 0) : f = 0 := by
  set φ : ℝ → ℂ := fun x ↦ f x
  have hφ : Continuous φ := hf.continuous.comp continuous_ofReal
  have hp : Function.Periodic φ 1 := fun x ↦ by simp [φ, h1]
  set F := toCircleMap hφ hp
  have hcoef : ∀ n, fourierCoeff F n = 0 := by
    intro n
    rw [fourierCoeff_toCircleMap, ← h0 n]
    unfold fourierCoeffAt
    congr 1; funext x; simp [φ, mul_comm]
  have hF : F = 0 := by
    have hz : fourierCoeff F = 0 := funext hcoef
    have hs := hasSum_fourier_series_of_summable (f := F) (by rw [hz]; exact summable_zero)
    have hfun : (fun i ↦ fourierCoeff F i • fourier i) = fun _ ↦ (0 : C(AddCircle (1 : ℝ), ℂ)) := by
      funext i; rw [hcoef i]; ext x; simp
    rw [hfun] at hs
    exact hs.unique hasSum_zero
  have hreal : ∀ x : ℝ, f x = 0 := by
    intro x
    have := congrArg (fun G : C(AddCircle (1 : ℝ), ℂ) ↦ G (x : AddCircle (1 : ℝ))) hF
    simpa [F, toCircleMap, Function.Periodic.lift_coe, φ] using this
  -- identity theorem
  have han : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    exact ht.frequently (Frequently.of_forall fun t ↦ hreal t)
  funext z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
    hfreq (mem_univ z)

private lemma fourierCoeffAt_rec_aux {τ : ℂ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z) {C : ℂ} {m : ℤ}
    (hτf : ∀ z, f (z + τ) = C * cexp (-2 * π * I * m * z) * f z) (n : ℤ) :
    fourierCoeffAt f n 0 = C * cexp (-2 * π * I * n * τ) * fourierCoeffAt f (n + m) 0 := by
  rw [fourierCoeffAt_indep hf h1 n 0 τ.im]
  unfold fourierCoeffAt
  set G : ℝ → ℂ := fun x ↦ f (x + τ.im * I) * cexp (-2 * π * I * n * (x + τ.im * I))
  have hper : Function.Periodic G 1 := fun x ↦ by
    simp only [G]; push_cast
    rw [show (x : ℂ) + 1 + τ.im * I = (x + τ.im * I) + 1 by ring]
    exact fourierIntegrand_add_one h1 n _
  have hshift : (∫ x in (0 : ℝ)..1, G x) = ∫ x in (0 : ℝ)..1, G (x + τ.re) := by
    rw [intervalIntegral.integral_comp_add_right G τ.re, zero_add, add_comm (1 : ℝ) τ.re]
    simpa using (hper.intervalIntegral_add_eq 0 τ.re)
  change (∫ x in (0 : ℝ)..1, G x) = _
  rw [hshift, ← intervalIntegral.integral_const_mul]
  congr 1; funext x
  simp only [G]
  have hx : ((x + τ.re : ℝ) : ℂ) + τ.im * I = x + τ := by
    push_cast; rw [add_assoc, Complex.re_add_im]
  rw [hx, hτf]
  simp only [ofReal_zero, zero_mul, add_zero]
  rw [show C * cexp (-2 * π * I * m * x) * f x * cexp (-2 * π * I * n * (x + τ)) =
      C * cexp (-2 * π * I * n * τ) * (f x * (cexp (-2 * π * I * m * x) *
        cexp (-2 * π * I * n * x))) by
    rw [show -2 * π * I * n * ((x : ℂ) + τ) = -2 * π * I * n * x + -2 * π * I * n * τ by ring,
      Complex.exp_add]; ring]
  rw [← Complex.exp_add]; congr 3; push_cast; ring

private lemma fourierCoeffAt_rec {τ : ℂ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z) {C : ℂ} (hC : C ≠ 0) {m : ℤ}
    (hτf : ∀ z, f (z + τ) = C * cexp (-2 * π * I * m * z) * f z) (n : ℤ) :
    fourierCoeffAt f (n + m) 0 = C⁻¹ * cexp (2 * π * I * n * τ) * fourierCoeffAt f n 0 := by
  rw [fourierCoeffAt_rec_aux hf h1 hτf n]
  have he : cexp (2 * π * I * n * τ) * cexp (-2 * π * I * n * τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  rw [show C⁻¹ * cexp (2 * π * I * n * τ) *
      (C * cexp (-2 * π * I * n * τ) * fourierCoeffAt f (n + m) 0) =
      (C⁻¹ * C) * (cexp (2 * π * I * n * τ) * cexp (-2 * π * I * n * τ)) *
        fourierCoeffAt f (n + m) 0 by ring, inv_mul_cancel₀ hC, he, one_mul, one_mul]

private lemma eq_zero_of_quasiPeriodic {τ : ℂ} {C : ℂ} (hC : C ≠ 0)
    {m : ℤ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : f ∈ quasiPeriodicSpace τ C m)
    (h0 : ∀ k : ℤ, 0 ≤ k → k < m → fourierCoeffAt f k 0 = 0) : f = 0 := by
  obtain ⟨hdf, h1, hτf⟩ := hf
  have hrec := fourierCoeffAt_rec hdf h1 hC hτf
  have hup : ∀ n, fourierCoeffAt f n 0 = 0 → fourierCoeffAt f (n + m) 0 = 0 := fun n h ↦ by
    rw [hrec n, h, mul_zero]
  have hdown : ∀ n, fourierCoeffAt f (n + m) 0 = 0 → fourierCoeffAt f n 0 = 0 := fun n h ↦ by
    rw [hrec n] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (inv_ne_zero hC) (Complex.exp_ne_zero _))
  refine eq_zero_of_fourierCoeffAt hdf h1 fun n ↦ ?_
  have hm0 : 0 < m := by omega
  have hr := h0 (n % m) (Int.emod_nonneg n hm0.ne') (Int.emod_lt_of_pos n hm0)
  have key : ∀ q : ℤ, fourierCoeffAt f (n % m + m * q) 0 = 0 := by
    intro q
    induction q using Int.induction_on with
    | zero => simpa using hr
    | succ q ih => rw [show n % m + m * (q + 1) = (n % m + m * q) + m by ring]; exact hup _ ih
    | pred q ih =>
      apply hdown
      rw [show n % m + m * (-q - 1) + m = n % m + m * (-q) by ring]; exact ih
  have := key (n / m)
  rwa [add_comm, Int.mul_ediv_add_emod] at this


private lemma intervalIntegrable_fourierIntegrand {f : ℂ → ℂ} (hf : Continuous f) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + (0 : ℝ) * I) * cexp (-2 * π * I * n * (x + (0 : ℝ) * I)))
      MeasureTheory.volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦
    f (x + (0 : ℝ) * I) * cexp (-2 * π * I * n * (x + (0 : ℝ) * I))).intervalIntegrable 0 1

private lemma fourierCoeffAt_sub_smul {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (c : ℂ) (n : ℤ) :
    fourierCoeffAt (f - c • g) n 0 = fourierCoeffAt f n 0 - c * fourierCoeffAt g n 0 := by
  unfold fourierCoeffAt
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (intervalIntegrable_fourierIntegrand hf n)
    ((intervalIntegrable_fourierIntegrand hg n).const_mul c)]
  congr 1; funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma fourierCoeffAt_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fourierCoeffAt (f + g) n 0 = fourierCoeffAt f n 0 + fourierCoeffAt g n 0 := by
  unfold fourierCoeffAt
  rw [← intervalIntegral.integral_add (intervalIntegrable_fourierIntegrand hf n)
    (intervalIntegrable_fourierIntegrand hg n)]
  congr 1; funext x; simp only [Pi.add_apply]; ring

private lemma fourierCoeffAt_smul {f : ℂ → ℂ} (c : ℂ) (n : ℤ) :
    fourierCoeffAt (c • f) n 0 = c * fourierCoeffAt f n 0 := by
  unfold fourierCoeffAt
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Lemma 2.3.3(a)** (`p1:lem:qpfourier`). For entire `f` of period `1`, `a_n(f; y)` does
not depend on `y`. -/
theorem quasiPeriodic_fourier_rigidity {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = f z) (n : ℤ) (y y' : ℝ) :
    fourierCoeffAt f n y = fourierCoeffAt f n y' :=
  fourierCoeffAt_indep hf h1 n y y'

/-- **Lemma 2.3.3(b)**. For entire `f` of period `1`, if `a_n(f) = 0` for all `n`, then
`f = 0`. -/
theorem quasiPeriodic_eq_zero_of_fourierCoeff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = f z) (h0 : ∀ n : ℤ, fourierCoeffAt f n 0 = 0) : f = 0 :=
  eq_zero_of_fourierCoeffAt hf h1 h0

/-- **Lemma 2.3.3(c)**. If moreover `f(z + τ) = C e^{-2πimz} f(z)` with `C ≠ 0`, then
`a_{n+m}(f) = C⁻¹ e^{2πinτ} a_n(f)`. -/
theorem quasiPeriodic_fourierCoeff_rec {τ : ℂ} (hτ : 0 < τ.im) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z) {C : ℂ} (hC : C ≠ 0) {m : ℤ}
    (hτf : ∀ z, f (z + τ) = C * cexp (-2 * π * I * m * z) * f z) (n : ℤ) :
    fourierCoeffAt f (n + m) 0 = C⁻¹ * cexp (2 * π * I * n * τ) * fourierCoeffAt f n 0 :=
  fourierCoeffAt_rec hf h1 hC hτf n

/-- **Lemma 2.3.3(d)**. For `m ≥ 1`, `f ↦ (a_0(f), …, a_{m-1}(f))` is injective on `V_m(C)`. -/
theorem quasiPeriodicSpace_eq_zero_of_fourierCoeff {τ : ℂ} (hτ : 0 < τ.im) {C : ℂ} (hC : C ≠ 0)
    {m : ℤ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : f ∈ quasiPeriodicSpace τ C m)
    (h0 : ∀ k : ℤ, 0 ≤ k → k < m → fourierCoeffAt f k 0 = 0) : f = 0 :=
  eq_zero_of_quasiPeriodic hC hm hf h0

/-- Lemma 2.3.3(d): hence `dim V_m(C) ≤ m`. -/
theorem quasiPeriodicSpace_finrank_le {τ : ℂ} (hτ : 0 < τ.im) {C : ℂ} (hC : C ≠ 0)
    {m : ℤ} (hm : 1 ≤ m) :
    FiniteDimensional ℂ (quasiPeriodicSpace τ C m) ∧
      (Module.finrank ℂ (quasiPeriodicSpace τ C m) : ℤ) ≤ m := by
  let L : quasiPeriodicSpace τ C m →ₗ[ℂ] (Fin m.toNat → ℂ) :=
    { toFun := fun f k ↦ fourierCoeffAt f.1 k 0
      map_add' := fun f g ↦ by
        funext k
        exact fourierCoeffAt_add f.2.1.continuous g.2.1.continuous _
      map_smul' := fun c f ↦ by
        funext k
        exact fourierCoeffAt_smul c _ }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine eq_zero_of_quasiPeriodic hC hm f.2 fun k hk0 hkm ↦ ?_
    have := congrFun hf ⟨k.toNat, by omega⟩
    simpa [L, Int.toNat_of_nonneg hk0] using this
  refine ⟨Module.Finite.of_injective L hinj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at this
  have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  omega

/-- Lemma 2.3.3(d), case `m = 1`: if `g ∈ V_1(C)` is not identically zero, then `a_0(g) ≠ 0`
and every `f ∈ V_1(C)` equals `(a_0(f)/a_0(g)) g`. -/
theorem quasiPeriodicSpace_one_eq_smul {τ : ℂ} (hτ : 0 < τ.im) {C : ℂ} (hC : C ≠ 0)
    {g : ℂ → ℂ} (hg : g ∈ quasiPeriodicSpace τ C 1) (hg0 : g ≠ 0) :
    fourierCoeffAt g 0 0 ≠ 0 ∧ ∀ f ∈ quasiPeriodicSpace τ C 1,
      f = (fourierCoeffAt f 0 0 / fourierCoeffAt g 0 0) • g := by
  have hg00 : fourierCoeffAt g 0 0 ≠ 0 := by
    intro h
    exact hg0 (eq_zero_of_quasiPeriodic hC le_rfl hg fun k hk0 hk1 ↦ by
      obtain rfl : k = 0 := by omega
      exact h)
  refine ⟨hg00, fun f hf ↦ ?_⟩
  set c := fourierCoeffAt f 0 0 / fourierCoeffAt g 0 0
  have hmem : f - c • g ∈ quasiPeriodicSpace τ C 1 :=
    Submodule.sub_mem _ hf (Submodule.smul_mem _ c hg)
  have hz := eq_zero_of_quasiPeriodic hC le_rfl hmem fun k hk0 hk1 ↦ by
    obtain rfl : k = 0 := by omega
    rw [fourierCoeffAt_sub_smul hf.1.continuous hg.1.continuous]
    simp only [c]; field_simp; ring
  exact (sub_eq_zero.1 hz)

/-! ## Row 2.3.5 (`p1:lem:prodzero`)

Stated before row 2.3.4, which uses it. -/

section ProdZeroAux
variable {U : Set ℂ} {a : ℕ → ℂ → ℂ}

private lemma hasProdLocallyUniformlyOn_one_add_aux (hU : IsOpen U)
    (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n) :
    HasProdLocallyUniformlyOn (fun n z ↦ 1 + a n z) (fun z ↦ ∏' n, (1 + a n z)) U := by
  refine hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK ↦ ?_
  obtain ⟨M, hM, hMb⟩ := hsum K hKU hK
  exact hM.hasProdUniformlyOn_nat_one_add hK (Eventually.of_forall fun n z hz ↦ hMb n z hz)
    (fun n ↦ (ha n).continuousOn.mono hKU)

private lemma summable_norm_at (hsum : ∀ K ⊆ U, IsCompact K →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    Summable (fun n ↦ ‖a n z₀‖) := by
  obtain ⟨M, hM, hMb⟩ := hsum {z₀} (singleton_subset_iff.2 hz₀) isCompact_singleton
  exact hM.of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ hMb n z₀ rfl

private lemma differentiableOn_tprod_aux (hU : IsOpen U) (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z ↦ ∏' n, (1 + a n z)) U :=
  (hasProdLocallyUniformlyOn_one_add_aux hU ha hsum).differentiableOn
    (.of_forall fun s ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun n _ ↦ (ha n).const_add 1)) hU

end ProdZeroAux

/-- **Lemma 2.3.5** (`p1:lem:prodzero`). Let `U` be open and `a_n : U → ℂ` holomorphic with
`Σ_n sup_K |a_n| < ∞` for every compact `K ⊆ U` (equivalently, a summable majorant on `K`).
Then `Π(z) = ∏ (1 + a_n(z))` vanishes at `z₀ ∈ U` iff some factor does. -/
theorem tprod_one_add_eq_zero_iff {U : Set ℂ} (hU : IsOpen U) {a : ℕ → ℂ → ℂ}
    (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∏' n, (1 + a n z₀) = 0 ↔ ∃ n, 1 + a n z₀ = 0 := by
  have hs := summable_norm_at hsum hz₀
  constructor
  · intro h; by_contra hne; simp only [not_exists] at hne
    exact tprod_one_add_ne_zero_of_summable hne hs h
  · rintro ⟨k, hk⟩
    classical
    have hmul : Multipliable (Function.update (fun n ↦ 1 + a n z₀) k 1) := by
      have : Function.update (fun n ↦ 1 + a n z₀) k 1 =
          fun n ↦ 1 + Function.update (fun n ↦ a n z₀) k 0 n := by
        funext n; by_cases h : n = k <;> simp [Function.update, h]
      rw [this]
      refine multipliable_one_add_of_summable (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
      intro n; by_cases h : n = k <;> simp [Function.update, h]
    rw [hmul.tprod_eq_mul_tprod_ite' k, hk, zero_mul]

/-- Lemma 2.3.5: under the same hypotheses the product converges locally uniformly on `U`. -/
theorem multipliableLocallyUniformlyOn_one_add {U : Set ℂ} (hU : IsOpen U) {a : ℕ → ℂ → ℂ}
    (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n) :
    MultipliableLocallyUniformlyOn (fun n z ↦ 1 + a n z) U :=
  (hasProdLocallyUniformlyOn_one_add_aux hU ha hsum).multipliableLocallyUniformlyOn

/-- Lemma 2.3.5: under the same hypotheses `Π` is holomorphic on `U`. -/
theorem differentiableOn_tprod_one_add {U : Set ℂ} (hU : IsOpen U) {a : ℕ → ℂ → ℂ}
    (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z ↦ ∏' n, (1 + a n z)) U :=
  differentiableOn_tprod_aux hU ha hsum

/-- Lemma 2.3.5: if exactly one factor, the `k`-th, vanishes at `z₀` and `a_k'(z₀) ≠ 0`,
then `Π(z₀) = 0` and `Π'(z₀) ≠ 0`. -/
theorem tprod_one_add_simple_zero {U : Set ℂ} (hU : IsOpen U) {a : ℕ → ℂ → ℂ}
    (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖a n z‖ ≤ M n)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {k : ℕ} (hk : 1 + a k z₀ = 0)
    (honly : ∀ n, n ≠ k → 1 + a n z₀ ≠ 0) (hk' : deriv (a k) z₀ ≠ 0) :
    ∏' n, (1 + a n z₀) = 0 ∧ deriv (fun z ↦ ∏' n, (1 + a n z)) z₀ ≠ 0 := by
  classical
  set b : ℕ → ℂ → ℂ := fun n z ↦ if n = k then 0 else a n z
  have hb : ∀ n, DifferentiableOn ℂ (b n) U := fun n ↦ by
    by_cases h : n = k
    · simp only [b, h, ite_true]; exact differentiableOn_const 0
    · simp only [b, h, ite_false]; exact ha n
  have hbsum : ∀ K ⊆ U, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ z ∈ K, ‖b n z‖ ≤ M n := by
    intro K hKU hK
    obtain ⟨M, hM, hMb⟩ := hsum K hKU hK
    refine ⟨M, hM, fun n z hz ↦ ?_⟩
    by_cases h : n = k
    · simp only [b, h, ite_true, norm_zero]; exact (norm_nonneg _).trans (hMb k z hz)
    · simp only [b, h, ite_false]; exact hMb n z hz
  -- the product splits off the `k`-th factor on `U`
  have hsplit : ∀ z ∈ U, ∏' n, (1 + a n z) = (1 + a k z) * ∏' n, (1 + b n z) := by
    intro z hz
    have hs := summable_norm_at hsum hz
    have hmul : Multipliable (Function.update (fun n ↦ 1 + a n z) k 1) := by
      have : Function.update (fun n ↦ 1 + a n z) k 1 = fun n ↦ 1 + b n z := by
        funext n; by_cases h : n = k <;> simp [Function.update, b, h]
      rw [this]
      refine multipliable_one_add_of_summable (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)
      intro n; by_cases h : n = k <;> simp [b, h]
    rw [hmul.tprod_eq_mul_tprod_ite' k]
    congr 1; exact tprod_congr fun n ↦ by by_cases h : n = k <;> simp [b, h]
  refine ⟨by rw [hsplit z₀ hz₀, hk, zero_mul], ?_⟩
  have hPb : DifferentiableOn ℂ (fun z ↦ ∏' n, (1 + b n z)) U :=
    differentiableOn_tprod_aux hU hb hbsum
  have hPb0 : ∏' n, (1 + b n z₀) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) (summable_norm_at hbsum hz₀)
    by_cases h : n = k
    · simp [b, h]
    · simpa [b, h] using honly n h
  have hU0 : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have heq : (fun z ↦ ∏' n, (1 + a n z)) =ᶠ[𝓝 z₀] fun z ↦ (1 + a k z) * ∏' n, (1 + b n z) :=
    Filter.eventually_of_mem hU0 hsplit
  rw [heq.deriv_eq]
  have hak : DifferentiableAt ℂ (a k) z₀ := (ha k).differentiableAt hU0
  have hd : HasDerivAt (fun z ↦ (1 + a k z) * ∏' n, (1 + b n z))
      (deriv (a k) z₀ * ∏' n, (1 + b n z₀) +
        (1 + a k z₀) * deriv (fun z ↦ ∏' n, (1 + b n z)) z₀) z₀ :=
    (hak.hasDerivAt.const_add 1).mul (hPb.differentiableAt hU0).hasDerivAt
  rw [hd.deriv, hk, zero_mul, add_zero]
  exact mul_ne_zero hk' hPb0

/-! ## Row 2.3.4 (`p1:prop:theta`)

Proposition 2.3.4 (Zwegers 1.3), one theorem per part:
(1) `jacobiTheta_add_one`, (2) `jacobiTheta_add_tau`, (3) `jacobiTheta_unique`,
(4) `jacobiTheta_neg`, (5) `jacobiTheta_eq_zero_iff` and `jacobiTheta_zero_simple`,
(6) `jacobiTheta_tau_add_one`, (7) `jacobiTheta_S`, (8) `jacobiTheta_triple_product`,
(9) `deriv_jacobiTheta_zero_tau_add_one` and `deriv_jacobiTheta_zero_S`,
(10) `deriv_jacobiTheta_zero_eq_eta_cube`. -/

private lemma exp_two_pi_I_mul_half_add (n : ℤ) : cexp (2 * π * I * ((n : ℂ) + 1 / 2)) = -1 := by
  have : 2 * π * I * ((n : ℂ) + 1 / 2) = n * (2 * π * I) + π * I := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

private lemma jacobiThetaTerm_add_one (n : ℤ) (z τ : ℂ) :
    jacobiThetaTerm n (z + 1) τ = -jacobiThetaTerm n z τ := by
  unfold jacobiThetaTerm
  have : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 + 1 / 2) =
      (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
        2 * π * I * ((n : ℂ) + 1 / 2) := by ring
  rw [this, Complex.exp_add, exp_two_pi_I_mul_half_add]; ring

private lemma jacobiThetaTerm_add_tau (n : ℤ) (z τ : ℂ) :
    jacobiThetaTerm n (z + τ) τ =
      -cexp (-π * I * τ - 2 * π * I * z) * jacobiThetaTerm (n + 1) z τ := by
  unfold jacobiThetaTerm
  push_cast
  have : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + τ + 1 / 2) =
      (-π * I * τ - 2 * π * I * z) + (π * I * ((n : ℂ) + 1 + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 + 1 / 2) * (z + 1 / 2)) + -(π * I) := by
    ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

private lemma jacobiThetaTerm_neg (n : ℤ) (z τ : ℂ) :
    jacobiThetaTerm (-n - 1) (-z) τ = -jacobiThetaTerm n z τ := by
  unfold jacobiThetaTerm
  push_cast
  have : π * I * (-(n : ℂ) - 1 + 1 / 2) ^ 2 * τ +
      2 * π * I * (-(n : ℂ) - 1 + 1 / 2) * (-z + 1 / 2) =
      (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
        -(2 * π * I * ((n : ℂ) + 1 / 2)) := by ring
  rw [this, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_mul_half_add]; ring

private lemma jacobiThetaTerm_tau_add_one (n : ℤ) (z τ : ℂ) :
    jacobiThetaTerm n z (τ + 1) = cexp (π * I / 4) * jacobiThetaTerm n z τ := by
  unfold jacobiThetaTerm
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2) =
      (k : ℂ) * (2 * π * I) + (π * I / 4 +
        (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))) := by
    have hk' : ((n : ℂ) * ((n : ℂ) + 1)) = (k : ℂ) + k := by exact_mod_cast hk
    linear_combination (π * I) * hk'
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]

/-- **Proposition 2.3.4(1)**. `ϑ(z + 1) = -ϑ(z)`. -/
theorem jacobiTheta_add_one (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (z + 1) τ = -jacobiTheta z τ := by
  unfold jacobiTheta
  simp only [jacobiThetaTerm_add_one, tsum_neg]

/-- **Proposition 2.3.4(2)**. `ϑ(z + τ) = -e^{-πiτ - 2πiz} ϑ(z)`. -/
theorem jacobiTheta_add_tau (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (z + τ) τ = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta z τ := by
  unfold jacobiTheta
  calc ∑' n : ℤ, jacobiThetaTerm n (z + τ) τ
      = ∑' n : ℤ, -cexp (-π * I * τ - 2 * π * I * z) * jacobiThetaTerm (n + 1) z τ :=
        tsum_congr fun n ↦ jacobiThetaTerm_add_tau n z τ
    _ = -cexp (-π * I * τ - 2 * π * I * z) * ∑' n : ℤ, jacobiThetaTerm (n + 1) z τ := tsum_mul_left
    _ = _ := congrArg _ ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ jacobiThetaTerm n z τ))

/-! ### Jacobi triple product (Proposition 2.3.4(8)), classical form

With `w = e^{2πiZ}`, `p = e^{πiτ}`:
`θ₂(Z, τ) = ∏_{n ≥ 0} (1 - p^{2n+2})(1 + w p^{2n+1})(1 + w⁻¹ p^{2n+1})`
(equation `(p1:eq:JTP)`, with `n` shifted by one). -/

private lemma summable_norm_mul_pow {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0)
    (j : ℕ) : Summable (fun n : ℕ ↦ ‖c * p ^ (k * n + j)‖) := by
  have hg : Summable (fun n : ℕ ↦ ‖c‖ * ‖p‖ ^ j * (‖p‖ ^ k) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg _) hp hk)).mul_left _
  refine hg.congr fun n ↦ ?_
  rw [norm_mul, norm_pow, pow_add, pow_mul]; ring

/-- `∏_{n ≥ 0} (1 + c p^{kn + j})`. -/
private noncomputable def jtpProd (c p : ℂ) (k j : ℕ) : ℂ := ∏' n : ℕ, (1 + c * p ^ (k * n + j))

private lemma multipliable_jtp {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    Multipliable (fun n : ℕ ↦ 1 + c * p ^ (k * n + j)) :=
  multipliable_one_add_of_summable (summable_norm_mul_pow hp c hk j)

private lemma jtpProd_ne_zero {p : ℂ} (hp : ‖p‖ < 1) {c : ℂ} {k : ℕ} (hk : k ≠ 0) {j : ℕ}
    (hlt : ∀ n : ℕ, ‖c * p ^ (k * n + j)‖ < 1) : jtpProd c p k j ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun n h ↦ ?_) (summable_norm_mul_pow hp c hk j)
  have h1 := hlt n
  have : c * p ^ (k * n + j) = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at h1; exact lt_irrefl _ h1

/-- Peeling off the first factor:
`∏_n (1 + c p^{kn+j}) = (1 + c p^j) ∏_n (1 + (c p^k) p^{kn+j})`. -/
private lemma jtpProd_peel {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    jtpProd c p k j = (1 + c * p ^ j) * jtpProd (c * p ^ k) p k j := by
  unfold jtpProd
  rw [tprod_eq_zero_mul' ?_]
  · simp only [mul_zero, zero_add]
    congr 1
    refine tprod_congr fun n ↦ ?_
    rw [mul_add, mul_one, pow_add, pow_add, pow_add]; ring
  · have := multipliable_jtp hp (c * p ^ k) hk j
    refine this.congr fun n ↦ ?_
    rw [mul_add, mul_one, pow_add, pow_add, pow_add]; ring

/-- The product side `𝒫(w, p)` of `(p1:eq:JTP)`. -/
private noncomputable def jtpP (w p : ℂ) : ℂ :=
  jtpProd (-p ^ 2) p 2 0 * jtpProd w p 2 1 * jtpProd w⁻¹ p 2 1

/-- Step 1a: `𝒫(wp², p) = (wp)⁻¹ 𝒫(w, p)`. -/
private lemma jtpP_shift {p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    jtpP (w * p ^ 2) p = (w * p)⁻¹ * jtpP w p := by
  unfold jtpP
  have hB := jtpProd_peel hp w (k := 2) two_ne_zero 1
  have hC := jtpProd_peel hp (w * p ^ 2)⁻¹ (k := 2) two_ne_zero 1
  rw [show (w * p ^ 2)⁻¹ * p ^ 2 = w⁻¹ by field_simp] at hC
  rw [hB, hC]
  field_simp
  ring

private lemma norm_exp_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp; nlinarith [Real.pi_pos]

/-- `𝒫` as a function of `(Z, τ)`: `w = e^{2πiZ}`, `p = e^{πiτ}`. -/
private noncomputable def jtpZ (Z τ : ℂ) : ℂ := jtpP (cexp (2 * π * I * Z)) (cexp (π * I * τ))

private lemma jtpZ_add_one (Z τ : ℂ) : jtpZ (Z + 1) τ = jtpZ Z τ := by
  unfold jtpZ
  rw [show 2 * π * I * (Z + 1) = 2 * π * I * Z + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma jtpZ_add_tau (Z τ : ℂ) (hτ : 0 < τ.im) :
    jtpZ (Z + τ) τ = cexp (-π * I * (τ + 2 * Z)) * jtpZ Z τ := by
  unfold jtpZ
  rw [show cexp (2 * π * I * (Z + τ)) = cexp (2 * π * I * Z) * cexp (π * I * τ) ^ 2 by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring,
    jtpP_shift (norm_exp_pi_I_lt_one hτ) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
    ← Complex.exp_add, ← Complex.exp_neg]
  congr 2; ring

/-- Differentiability in `w`-coordinate factors: `Z ↦ ∏_n (1 + e^{±2πiZ} p^{2n+1})`. -/
private lemma differentiable_jtpProd_exp {p : ℂ} (hp : ‖p‖ < 1) (s : ℂ) :
    Differentiable ℂ (fun Z : ℂ ↦ jtpProd (cexp (s * Z)) p 2 1) := by
  intro Z
  have h := differentiableOn_tprod_aux (U := univ) (a := fun n Z ↦ cexp (s * Z) * p ^ (2 * n + 1))
    isOpen_univ (fun n ↦ by fun_prop) fun K _ hK ↦ by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (by fun_prop : Continuous fun Z : ℂ ↦ cexp (s * Z)).continuousOn
      refine ⟨fun n ↦ ‖((max M 0 : ℝ) : ℂ) * p ^ (2 * n + 1)‖,
        summable_norm_mul_pow hp _ two_ne_zero 1, fun n Z hZ ↦ ?_⟩
      show _ ≤ ‖((max M 0 : ℝ) : ℂ) * p ^ (2 * n + 1)‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right ((hM Z hZ).trans (le_max_left _ _)) (norm_nonneg _)
  exact (h Z (mem_univ Z)).differentiableAt (isOpen_univ.mem_nhds (mem_univ Z))
    |>.congr_of_eventuallyEq
    (Eventually.of_forall fun Z ↦ rfl)

private lemma differentiable_jtpZ {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun Z ↦ jtpZ Z τ) := by
  have hp := norm_exp_pi_I_lt_one hτ
  unfold jtpZ jtpP
  have h1 := differentiable_jtpProd_exp hp (2 * π * I)
  have h2 := differentiable_jtpProd_exp hp (-(2 * π * I))
  have h2' : (fun Z : ℂ ↦ jtpProd (cexp (2 * π * I * Z))⁻¹ (cexp (π * I * τ)) 2 1) =
      fun Z ↦ jtpProd (cexp (-(2 * π * I) * Z)) (cexp (π * I * τ)) 2 1 := by
    funext Z; rw [← Complex.exp_neg, neg_mul]
  have h3 : Differentiable ℂ
      (fun Z : ℂ ↦ jtpProd (cexp (2 * π * I * Z))⁻¹ (cexp (π * I * τ)) 2 1) :=
    by rw [h2']; exact h2
  exact ((differentiable_const _).mul h1).mul h3

private lemma jtpZ_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jtpZ 0 τ ≠ 0 := by
  have hp := norm_exp_pi_I_lt_one hτ
  unfold jtpZ jtpP
  simp only [mul_zero, Complex.exp_zero, inv_one]
  have hlt : ∀ (c : ℂ) (j : ℕ), ‖c‖ ≤ 1 → j ≠ 0 →
      ∀ n : ℕ, ‖c * cexp (π * I * τ) ^ (2 * n + j)‖ < 1 := fun c j hc hj n ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) hc).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hp (by omega))
  refine mul_ne_zero (mul_ne_zero (jtpProd_ne_zero hp two_ne_zero fun n ↦ ?_)
    (jtpProd_ne_zero hp two_ne_zero (hlt 1 1 (by simp) one_ne_zero)))
    (jtpProd_ne_zero hp two_ne_zero (hlt 1 1 (by simp) one_ne_zero))
  rw [neg_mul, norm_neg, ← pow_add, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hp (by omega)

/-- Step 1b (via Lemma 2.3.3(d)): `θ₂(·, τ) = c(τ) 𝒫(·, τ)` with `c(τ) = θ₂(0, τ)/𝒫(0, τ)`. -/
private lemma jacobiTheta₂_eq_mul_jtpZ {τ : ℂ} (hτ : 0 < τ.im) (Z : ℂ) :
    jacobiTheta₂ Z τ = jacobiTheta₂ 0 τ / jtpZ 0 τ * jtpZ Z τ := by
  set C := cexp (-π * I * τ)
  have hC : C ≠ 0 := Complex.exp_ne_zero _
  have hsh : ∀ Z : ℂ, cexp (-π * I * (τ + 2 * Z)) = C * cexp (-2 * π * I * ((1 : ℤ) : ℂ) * Z) := by
    intro Z; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hg : (fun Z ↦ jtpZ Z τ) ∈ quasiPeriodicSpace τ C 1 :=
    ⟨differentiable_jtpZ hτ, fun Z ↦ jtpZ_add_one Z τ,
      fun Z ↦ by simp only; rw [jtpZ_add_tau Z τ hτ, hsh]⟩
  have hf : (fun Z ↦ jacobiTheta₂ Z τ) ∈ quasiPeriodicSpace τ C 1 :=
    ⟨fun Z ↦ differentiableAt_jacobiTheta₂_fst Z hτ, fun Z ↦ jacobiTheta₂_add_left Z τ,
      fun Z ↦ by simp only; rw [jacobiTheta₂_add_left', hsh]⟩
  have hg0 : (fun Z ↦ jtpZ Z τ) ≠ 0 := fun h ↦ jtpZ_zero_ne_zero hτ (congrFun h 0)
  obtain ⟨_, hall⟩ := quasiPeriodicSpace_one_eq_smul hτ hC hg hg0
  have h := hall _ hf
  set c := fourierCoeffAt (fun Z ↦ jacobiTheta₂ Z τ) 0 0 / fourierCoeffAt (fun Z ↦ jtpZ Z τ) 0 0
  have hZ : ∀ Z, jacobiTheta₂ Z τ = c * jtpZ Z τ := fun Z ↦ by
    have := congrFun h Z; simpa using this
  rw [hZ Z, hZ 0, mul_div_cancel_right₀ _ (jtpZ_zero_ne_zero hτ)]

/-! Step 1c: `c(τ) = c(4τ)`. -/

private lemma jtpProd_shift_j {p : ℂ} (c : ℂ) (k j : ℕ) :
    jtpProd c p k j = jtpProd (c * p ^ j) p k 0 := by
  unfold jtpProd; refine tprod_congr fun n ↦ ?_; rw [add_zero, pow_add]; ring

private lemma jtpProd_rebase {p : ℂ} (c : ℂ) (m k j : ℕ) :
    jtpProd c (p ^ m) k j = jtpProd (c * p ^ (m * j)) p (m * k) 0 := by
  unfold jtpProd; refine tprod_congr fun n ↦ ?_
  rw [← pow_mul, add_zero, mul_assoc, ← pow_add]; congr 2; ring

/-- Even/odd split: `∏_n (1 + c p^{kn}) = ∏_m (1 + c p^{2km}) ∏_m (1 + c p^k p^{2km})`. -/
private lemma jtpProd_split {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0) :
    jtpProd c p k 0 = jtpProd c p (2 * k) 0 * jtpProd (c * p ^ k) p (2 * k) 0 := by
  unfold jtpProd
  rw [← tprod_even_mul_odd]
  · congr 1
    · refine tprod_congr fun m ↦ ?_; congr 2; ring
    · refine tprod_congr fun m ↦ ?_; rw [mul_assoc, ← pow_add]; congr 3; ring
  · exact (multipliable_jtp hp c (by omega : 2 * k ≠ 0) 0).congr fun m ↦ by congr 2; ring
  · exact (multipliable_jtp hp (c * p ^ k) (by omega : 2 * k ≠ 0) 0).congr fun m ↦ by
      rw [mul_assoc, ← pow_add]; congr 3; ring

/-- `∏_n (1 + c p^{kn}) ∏_n (1 - c p^{kn}) = ∏_n (1 - c² p^{2kn})`. -/
private lemma jtpProd_mul_neg {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0) :
    jtpProd c p k 0 * jtpProd (-c) p k 0 = jtpProd (-c ^ 2) p (2 * k) 0 := by
  unfold jtpProd
  rw [← (multipliable_jtp hp c hk 0).tprod_mul (multipliable_jtp hp (-c) hk 0)]
  refine tprod_congr fun n ↦ ?_
  simp only [add_zero]
  rw [show 2 * k * n = k * n + k * n by ring, pow_add]; ring

private lemma jtpP_I_eq (p : ℂ) (hp : ‖p‖ < 1) : jtpP I p = jtpP (-1) (p ^ 4) := by
  unfold jtpP
  have l2 : jtpProd I p 2 1 = jtpProd (I * p) p 2 0 := by rw [jtpProd_shift_j, pow_one]
  have l3 : jtpProd I⁻¹ p 2 1 = jtpProd (-I * p) p 2 0 := by
    rw [jtpProd_shift_j, pow_one, Complex.inv_I]
  have r1 : jtpProd (-(p ^ 4) ^ 2) (p ^ 4) 2 0 = jtpProd (-p ^ 8) p 8 0 := by
    rw [jtpProd_rebase]; congr 1; ring
  have r2 : jtpProd (-1) (p ^ 4) 2 1 = jtpProd (-p ^ 4) p 8 0 := by
    rw [jtpProd_rebase]; congr 1; ring
  have r3 : jtpProd (-1)⁻¹ (p ^ 4) 2 1 = jtpProd (-p ^ 4) p 8 0 := by
    rw [jtpProd_rebase]; congr 1; ring
  rw [l2, l3, r1, r2, r3]
  have hBC : jtpProd (I * p) p 2 0 * jtpProd (-I * p) p 2 0 = jtpProd (p ^ 2) p 4 0 := by
    rw [show -I * p = -(I * p) by ring, jtpProd_mul_neg hp _ two_ne_zero,
      show (2 * 2 : ℕ) = 4 from rfl, show -(I * p) ^ 2 = p ^ 2 by rw [mul_pow, I_sq]; ring]
  have hA : jtpProd (-p ^ 2) p 2 0 = jtpProd (-p ^ 2) p 4 0 * jtpProd (-p ^ 4) p 4 0 := by
    rw [jtpProd_split hp (-p ^ 2) (k := 2) two_ne_zero, show (2 * 2 : ℕ) = 4 from rfl,
      show -p ^ 2 * p ^ 2 = -p ^ 4 by ring]
  have hA2 : jtpProd (-p ^ 4) p 4 0 = jtpProd (-p ^ 4) p 8 0 * jtpProd (-p ^ 8) p 8 0 := by
    rw [jtpProd_split hp (-p ^ 4) (k := 4) (by norm_num), show (2 * 4 : ℕ) = 8 from rfl,
      show -p ^ 4 * p ^ 4 = -p ^ 8 by ring]
  have h1 : jtpProd (p ^ 2) p 4 0 * jtpProd (-p ^ 2) p 4 0 = jtpProd (-p ^ 4) p 8 0 := by
    rw [show -p ^ 2 = -(p ^ 2) by ring, jtpProd_mul_neg hp _ (by norm_num),
      show (2 * 4 : ℕ) = 8 from rfl, show -(p ^ 2) ^ 2 = -p ^ 4 by ring]
  rw [hA, hA2]
  linear_combination (jtpProd (-p ^ 4) p 8 0 * jtpProd (-p ^ 8) p 8 0) * h1 +
    (jtpProd (-p ^ 2) p 4 0 * jtpProd (-p ^ 4) p 8 0 * jtpProd (-p ^ 8) p 8 0) * hBC

/-- Series side of Step 1c: `θ₂(1/4, τ) = θ₂(1/2, 4τ)` (odd terms cancel in pairs). -/
private lemma jacobiTheta₂_quarter {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 4) τ = jacobiTheta₂ (1 / 2) (4 * τ) := by
  set f : ℤ → ℂ := fun n ↦ jacobiTheta₂_term n (1 / 4) τ
  have hf : Summable f := (summable_jacobiTheta₂_term_iff _ _).2 hτ
  have hneg : ∑' n, f (-n) = ∑' n, f n := (Equiv.neg ℤ).tsum_eq f
  set g : ℤ → ℂ := fun n ↦ (f n + f (-n)) / 2
  have hfg : ∑' n, f n = ∑' n, g n := by
    simp only [g, div_eq_mul_inv, tsum_mul_right]
    have hs2 : Summable (fun n ↦ f (-n)) := hf.comp_injective neg_injective
    rw [hf.tsum_add hs2, hneg]; ring
  have hodd : ∀ n : ℤ, n ∉ Set.range (fun m : ℤ ↦ 2 * m) → g n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : Odd n := by
      rcases Int.even_or_odd n with ⟨m, hm⟩ | h
      · exact absurd ⟨m, by rw [hm]; ring⟩ hn
      · exact h
    simp only [g, f, jacobiTheta₂_term]
    have : cexp (2 * π * I * ((-(2 * k + 1) : ℤ) : ℂ) * (1 / 4) +
          π * I * ((-(2 * k + 1) : ℤ) : ℂ) ^ 2 * τ) =
        -cexp (2 * π * I * ((2 * k + 1 : ℤ) : ℂ) * (1 / 4) +
          π * I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * τ) := by
      rw [show 2 * π * I * ((-(2 * k + 1) : ℤ) : ℂ) * (1 / 4) +
          π * I * ((-(2 * k + 1) : ℤ) : ℂ) ^ 2 * τ =
          (2 * π * I * ((2 * k + 1 : ℤ) : ℂ) * (1 / 4) + π * I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * τ) +
            ((-k - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [this]; ring
  have heven : ∀ m : ℤ, g (2 * m) = jacobiTheta₂_term m (1 / 2) (4 * τ) := by
    intro m
    simp only [g, f, jacobiTheta₂_term]
    have h1 : cexp (2 * π * I * ((-(2 * m)) : ℤ) * (1 / 4) +
        π * I * (((-(2 * m)) : ℤ) : ℂ) ^ 2 * τ) =
        cexp (2 * π * I * ((2 * m : ℤ) : ℂ) * (1 / 4) + π * I * ((2 * m : ℤ) : ℂ) ^ 2 * τ) := by
      rw [show 2 * π * I * ((-(2 * m)) : ℤ) * (1 / 4) + π * I * (((-(2 * m)) : ℤ) : ℂ) ^ 2 * τ =
          (2 * π * I * ((2 * m : ℤ) : ℂ) * (1 / 4) + π * I * ((2 * m : ℤ) : ℂ) ^ 2 * τ) +
            ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1]
    rw [show cexp (2 * π * I * ((2 * m : ℤ) : ℂ) * (1 / 4) + π * I * ((2 * m : ℤ) : ℂ) ^ 2 * τ) =
        cexp (2 * π * I * (m : ℂ) * (1 / 2) + π * I * (m : ℂ) ^ 2 * (4 * τ)) by
      congr 1; push_cast; ring]
    ring
  change ∑' n, f n = jacobiTheta₂ (1 / 2) (4 * τ)
  rw [hfg, ← (mul_right_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0)).tsum_eq
    (fun n hn ↦ by_contra fun h ↦ hn (hodd n h))]
  unfold jacobiTheta₂
  exact tsum_congr heven

/-! Step 1d: `c ≡ 1`. -/

private noncomputable def jtpConst (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ / jtpZ 0 τ

private lemma im_four_mul {τ : ℂ} (hτ : 0 < τ.im) : 0 < (4 * τ).im := by
  simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith

private lemma jtpConst_four_mul {τ : ℂ} (hτ : 0 < τ.im) : jtpConst τ = jtpConst (4 * τ) := by
  have hp := norm_exp_pi_I_lt_one hτ
  have h1 := jacobiTheta₂_eq_mul_jtpZ hτ (1 / 4)
  have h2 := jacobiTheta₂_eq_mul_jtpZ (im_four_mul hτ) (1 / 2)
  rw [jacobiTheta₂_quarter hτ, h2] at h1
  have hX : jtpZ (1 / 2) (4 * τ) = jtpZ (1 / 4) τ := by
    unfold jtpZ
    have e1 : cexp (2 * π * I * (1 / 4)) = I := by
      rw [show 2 * π * I * (1 / 4) = π * I / 2 by ring]
      rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have e2 : cexp (2 * π * I * (1 / 2)) = -1 := by
      rw [show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]
    have e3 : cexp (π * I * (4 * τ)) = cexp (π * I * τ) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2, e3, jtpP_I_eq _ hp]
  have hX0 : jtpZ (1 / 4) τ ≠ 0 := by
    unfold jtpZ jtpP
    have hlt : ∀ (c : ℂ) (j : ℕ), ‖c‖ ≤ 1 → j ≠ 0 →
        ∀ n : ℕ, ‖c * cexp (π * I * τ) ^ (2 * n + j)‖ < 1 := fun c j hc hj n ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) hc).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hp (by omega))
    have hw : ‖cexp (2 * π * I * (1 / 4))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    refine mul_ne_zero (mul_ne_zero (jtpProd_ne_zero hp two_ne_zero fun n ↦ ?_)
      (jtpProd_ne_zero hp two_ne_zero (hlt _ 1 hw.le one_ne_zero)))
      (jtpProd_ne_zero hp two_ne_zero (hlt _ 1 (by rw [norm_inv, hw, inv_one]) one_ne_zero))
    rw [neg_mul, norm_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  rw [hX] at h1
  unfold jtpConst
  exact (mul_right_cancel₀ hX0 h1).symm

/-- `‖∏ (1 + f) - 1‖ ≤ exp(∑ ‖f‖) - 1`. -/
private lemma norm_tprod_one_add_sub_one_le {f : ℕ → ℂ} (hf : Summable fun n ↦ ‖f n‖) :
    ‖∏' n, (1 + f n) - 1‖ ≤ Real.exp (∑' n, ‖f n‖) - 1 := by
  have hP := (multipliable_one_add_of_summable hf).hasProd
  have ht : Tendsto (fun s : Finset ℕ ↦ ‖∏ i ∈ s, (1 + f i) - 1‖) atTop
      (𝓝 ‖∏' n, (1 + f n) - 1‖) := (hP.sub_const 1).norm
  refine le_of_tendsto ht (Eventually.of_forall fun s ↦
    (s.norm_prod_one_add_sub_one_le f).trans ?_)
  gcongr
  exact hf.sum_le_tsum s fun i _ ↦ norm_nonneg _

private lemma norm_jtpProd_sub_one_le {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0)
    (j : ℕ) : ‖jtpProd c p k j - 1‖ ≤ Real.exp (‖c‖ * ‖p‖ ^ j / (1 - ‖p‖ ^ k)) - 1 := by
  have hs := summable_norm_mul_pow hp c hk j
  refine (norm_tprod_one_add_sub_one_le hs).trans (le_of_eq ?_)
  congr 2
  have hpk : ‖p‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) hp hk
  rw [show (fun n : ℕ ↦ ‖c * p ^ (k * n + j)‖) = fun n ↦ ‖c‖ * ‖p‖ ^ j * (‖p‖ ^ k) ^ n by
    funext n; rw [norm_mul, norm_pow, pow_add, pow_mul]; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hpk]
  ring

/-- `∏ (1 + c(x) x^{2n+j}) → 1` as `x → 0`, along any sequence, for `‖c(x)‖ ≤ ‖x‖^i`. -/
private lemma tendsto_jtpProd_one {ι : Type*} {l : Filter ι} {x c : ι → ℂ} {j : ℕ}
    (hx : Tendsto (fun t ↦ ‖x t‖) l (𝓝 0)) (hx1 : ∀ t, ‖x t‖ < 1)
    (hc : Tendsto (fun t ↦ ‖c t‖ * ‖x t‖ ^ j) l (𝓝 0)) :
    Tendsto (fun t ↦ jtpProd (c t) (x t) 2 j) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun t ↦ Real.exp (‖c t‖ * ‖x t‖ ^ j / (1 - ‖x t‖ ^ 2)) - 1) l (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 1 - ‖x t‖ ^ 2) l (𝓝 1) := by
      simpa using (hx.pow 2).const_sub 1
    have h2 : Tendsto (fun t ↦ ‖c t‖ * ‖x t‖ ^ j / (1 - ‖x t‖ ^ 2)) l (𝓝 (0 / 1)) :=
      hc.div h1 one_ne_zero
    rw [zero_div] at h2
    simpa using ((Real.continuous_exp.tendsto 0).comp h2).sub_const 1
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_jtpProd_sub_one_le (hx1 t) (c t) two_ne_zero j) hg

private lemma jtpConst_eq_one {τ : ℂ} (hτ : 0 < τ.im) : jtpConst τ = 1 := by
  set T : ℕ → ℂ := fun k ↦ (4 : ℂ) ^ k * τ
  have hTim : ∀ k, (T k).im = 4 ^ k * τ.im := fun k ↦ by
    simp only [T]
    rw [show (4 : ℂ) ^ k = (((4 : ℝ) ^ k : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
  have hTpos : ∀ k, 0 < (T k).im := fun k ↦ by rw [hTim]; positivity
  have hc : ∀ k, jtpConst τ = jtpConst (T k) := by
    intro k; induction k with
    | zero => simp [T]
    | succ k ih =>
      rw [ih, jtpConst_four_mul (hTpos k)]; congr 1; simp only [T]; ring
  have hy : Tendsto (fun k ↦ (T k).im) atTop atTop := by
    simp only [hTim]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_mul_const hτ
  -- `‖e^{πiT_k}‖ = e^{-π Im T_k} → 0`
  set x : ℕ → ℂ := fun k ↦ cexp (π * I * T k)
  have hxn : ∀ k, ‖x k‖ = Real.exp (-π * (T k).im) := fun k ↦ by
    simp only [x]; rw [Complex.norm_exp]; congr 1; simp
  have hx : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 0) := by
    simp only [hxn]
    have h : Tendsto (fun k ↦ -π * (T k).im) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp (hy.const_mul_atTop Real.pi_pos)
      refine this.congr fun k ↦ ?_
      simp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp h
  have hx1 : ∀ k, ‖x k‖ < 1 := fun k ↦ norm_exp_pi_I_lt_one (hTpos k)
  -- the series side
  have hθ : Tendsto (fun k ↦ jacobiTheta₂ 0 (T k)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun k ↦ 2 / (1 - Real.exp (-π * (T k).im)) * Real.exp (-π * (T k).im))
        atTop (𝓝 0) := by
      have he : Tendsto (fun k ↦ Real.exp (-π * (T k).im)) atTop (𝓝 0) := by
        simpa [hxn] using hx
      simpa [div_eq_mul_inv] using (((he.const_sub 1).inv₀ (by norm_num)).const_mul 2).mul he
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hb
    rw [← _root_.jacobiTheta_eq_jacobiTheta₂]
    exact norm_jacobiTheta_sub_one_le (hTpos k)
  -- the product side
  have hP : Tendsto (fun k ↦ jtpZ 0 (T k)) atTop (𝓝 1) := by
    have hA := tendsto_jtpProd_one (j := 0) (c := fun k ↦ -x k ^ 2) hx hx1 (by
      simpa [norm_neg, norm_pow] using hx.pow 2)
    have hB := tendsto_jtpProd_one (j := 1) (c := fun _ ↦ 1) hx hx1 (by simpa using hx)
    simpa [jtpZ, jtpP, x] using (hA.mul hB).mul hB
  have hlim := hθ.div hP one_ne_zero
  rw [div_one] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hc) hlim

/-- **Jacobi triple product**, classical form `(p1:eq:JTP)`. -/
private lemma jacobiTheta₂_eq_jtpZ {τ : ℂ} (hτ : 0 < τ.im) (Z : ℂ) :
    jacobiTheta₂ Z τ = jtpZ Z τ := by
  have h := jacobiTheta₂_eq_mul_jtpZ hτ Z
  have h1 := jtpConst_eq_one hτ
  unfold jtpConst at h1
  rw [h1, one_mul] at h
  exact h

private lemma exp_pi_I_div_two' : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The product with the factor vanishing at `z = 0` removed:
`A(z) = -i q^{1/8} ζ^{-1/2} ∏(1 - qⁿ⁺¹)(1 - ζqⁿ⁺¹)(1 - ζ⁻¹qⁿ⁺¹)`. -/
private noncomputable def thetaRest (z τ : ℂ) : ℂ :=
  -I * cexp (π * I * τ / 4) * cexp (-π * I * z) *
    (jtpProd (-cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0 *
      jtpProd (-cexp (2 * π * I * z) * cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0 *
      jtpProd (-(cexp (2 * π * I * z))⁻¹ * cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0)

/-- `ϑ(z) = (1 - ζ) A(z)` (from the triple product). -/
private lemma jacobiTheta_eq_one_sub_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta z τ = (1 - cexp (2 * π * I * z)) * thetaRest z τ := by
  have hp := norm_exp_pi_I_lt_one hτ
  unfold thetaRest
  set p := cexp (π * I * τ) with hpdef
  set ζ := cexp (2 * π * I * z) with hζ
  have hw : cexp (2 * π * I * (z + 1 / 2 + τ / 2)) = -ζ * p := by
    rw [hζ, hpdef, show 2 * π * I * (z + 1 / 2 + τ / 2) = 2 * π * I * z + π * I + π * I * τ by
      ring, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_eq_jtpZ hτ]
  unfold jtpZ jtpP
  rw [hw, ← hpdef]
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hB : jtpProd (-ζ * p) p 2 1 = jtpProd (-ζ * p ^ 2) p 2 0 := by
    rw [jtpProd_shift_j, pow_one]; congr 1; ring
  have hC : jtpProd (-ζ * p)⁻¹ p 2 1 = jtpProd (-ζ⁻¹) p 2 0 := by
    rw [jtpProd_shift_j, pow_one]; congr 1; field_simp
  have hpeel3 : jtpProd (-ζ⁻¹) p 2 0 = (1 - ζ⁻¹) * jtpProd (-ζ⁻¹ * p ^ 2) p 2 0 := by
    rw [jtpProd_peel hp _ two_ne_zero 0, pow_zero, mul_one]; ring
  rw [hB, hC, hpeel3]
  have hE : cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * (1 - ζ⁻¹) =
      -I * cexp (π * I * τ / 4) * cexp (-π * I * z) * (1 - ζ) := by
    have e1 : cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) =
        cexp (π * I * τ / 4) * cexp (π * I * z) * I := by
      rw [show cexp (π * I * τ / 4) * cexp (π * I * z) * I =
          cexp (π * I * τ / 4 + π * I * z + π * I / 2) by
        rw [Complex.exp_add (π * I * τ / 4 + π * I * z), Complex.exp_add (π * I * τ / 4),
          exp_pi_I_div_two']]
      congr 1; ring
    have e2 : ζ = cexp (π * I * z) * cexp (π * I * z) := by
      rw [hζ, ← Complex.exp_add]; congr 1; ring
    have e3 : cexp (-π * I * z) = (cexp (π * I * z))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have hexp0 : cexp (π * I * z) ≠ 0 := Complex.exp_ne_zero _
    rw [e1, e2, e3]
    field_simp
    ring
  linear_combination (jtpProd (-p ^ 2) p 2 0 * jtpProd (-ζ * p ^ 2) p 2 0 *
    jtpProd (-ζ⁻¹ * p ^ 2) p 2 0) * hE

private lemma differentiable_jtpProd_cexp {p : ℂ} (hp : ‖p‖ < 1) (c s : ℂ) {k : ℕ} (hk : k ≠ 0)
    (j : ℕ) : Differentiable ℂ (fun Z : ℂ ↦ jtpProd (c * cexp (s * Z)) p k j) := by
  intro Z
  have h := differentiableOn_tprod_aux (U := univ)
    (a := fun n Z ↦ c * cexp (s * Z) * p ^ (k * n + j))
    isOpen_univ (fun n ↦ by fun_prop) fun K _ hK ↦ by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (by fun_prop : Continuous fun Z : ℂ ↦ c * cexp (s * Z)).continuousOn
      refine ⟨fun n ↦ ‖((max M 0 : ℝ) : ℂ) * p ^ (k * n + j)‖,
        summable_norm_mul_pow hp _ hk j, fun n Z hZ ↦ ?_⟩
      show _ ≤ ‖((max M 0 : ℝ) : ℂ) * p ^ (k * n + j)‖
      rw [norm_mul (((max M 0 : ℝ)) : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _), norm_mul (c * cexp (s * Z))]
      exact mul_le_mul_of_nonneg_right ((hM Z hZ).trans (le_max_left _ _)) (norm_nonneg _)
  exact (h Z (mem_univ Z)).differentiableAt (isOpen_univ.mem_nhds (mem_univ Z))

private lemma differentiable_thetaRest {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ thetaRest z τ) := by
  have hp := norm_exp_pi_I_lt_one hτ
  unfold thetaRest
  have h2 := differentiable_jtpProd_cexp hp (-cexp (π * I * τ) ^ 2) (2 * π * I) two_ne_zero 0
  have h3 := differentiable_jtpProd_cexp hp (-cexp (π * I * τ) ^ 2) (-(2 * π * I)) two_ne_zero 0
  have e2 : (fun z ↦
      jtpProd (-cexp (2 * π * I * z) * cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0) =
      fun z ↦ jtpProd (-cexp (π * I * τ) ^ 2 * cexp (2 * π * I * z)) (cexp (π * I * τ)) 2 0 := by
    funext z; congr 1; ring
  have e3 : (fun z ↦ jtpProd (-(cexp (2 * π * I * z))⁻¹ * cexp (π * I * τ) ^ 2)
      (cexp (π * I * τ)) 2 0) =
      fun z ↦ jtpProd (-cexp (π * I * τ) ^ 2 * cexp (-(2 * π * I) * z)) (cexp (π * I * τ)) 2 0 := by
    funext z; congr 1
    rw [show -(2 * π * I) * z = -(2 * π * I * z) by ring, Complex.exp_neg]; ring
  have h2' : Differentiable ℂ
      (fun z ↦ jtpProd (-cexp (2 * π * I * z) * cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0) := by
    rw [e2]; exact h2
  have h3' : Differentiable ℂ (fun z ↦ jtpProd (-(cexp (2 * π * I * z))⁻¹ * cexp (π * I * τ) ^ 2)
      (cexp (π * I * τ)) 2 0) := by
    rw [e3]; exact h3
  exact ((by fun_prop : Differentiable ℂ fun z : ℂ ↦
    -I * cexp (π * I * τ / 4) * cexp (-π * I * z))).mul
    (((differentiable_const _).mul h2').mul h3')

/-- Part (10): `ϑ'(0; τ) = -2π η(τ)³`. -/
private lemma hasDerivAt_jacobiTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z ↦ jacobiTheta z τ) (-2 * π * eta τ ^ 3) 0 := by
  have hp := norm_exp_pi_I_lt_one hτ
  have hfun : (fun z ↦ jacobiTheta z τ) = fun z ↦ (1 - cexp (2 * π * I * z)) * thetaRest z τ :=
    funext (jacobiTheta_eq_one_sub_mul hτ)
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - cexp (2 * π * I * z)) (-(2 * π * I)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp.const_sub 1
    simpa using this
  have h2 := (differentiable_thetaRest hτ 0).hasDerivAt
  convert h1.mul h2 using 1
  simp only [mul_zero, Complex.exp_zero, sub_self, zero_mul, add_zero]
  -- `A(0) = -i q^{1/8} ∏ (1 - qⁿ⁺¹)³` and `η³ = q^{1/8} ∏ (1 - qⁿ⁺¹)³`
  unfold thetaRest eta
  simp only [mul_zero, Complex.exp_zero, inv_one, one_mul, neg_mul, mul_one]
  have hPA : ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) =
      jtpProd (-cexp (π * I * τ) ^ 2) (cexp (π * I * τ)) 2 0 := by
    unfold jtpProd
    refine tprod_congr fun n ↦ ?_
    rw [show cexp (2 * π * I * τ) = cexp (π * I * τ) ^ 2 by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, ← pow_mul]
    rw [add_zero, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
  rw [hPA]
  have he : cexp (2 * π * I * τ / 24) ^ 3 = cexp (π * I * τ / 4) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, he]
  ring_nf
  rw [I_sq]; ring

private lemma jtpProd_eq_zero_iff {p : ℂ} (hp : ‖p‖ < 1) (c : ℂ) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    jtpProd c p k j = 0 ↔ ∃ n : ℕ, 1 + c * p ^ (k * n + j) = 0 := by
  have := tprod_one_add_eq_zero_iff (U := univ) (a := fun n (_ : ℂ) ↦ c * p ^ (k * n + j))
    isOpen_univ (fun n ↦ differentiableOn_const _)
    (fun K _ _ ↦ ⟨_, summable_norm_mul_pow hp c hk j, fun n _ _ ↦ le_rfl⟩) (mem_univ (0 : ℂ))
  exact this

private lemma exp_two_pi_I_eq_one_iff (w : ℂ) : cexp (2 * π * I * w) = 1 ↔ ∃ m : ℤ, w = m := by
  rw [Complex.exp_eq_one_iff]
  have h : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, mul_left_cancel₀ h (by rw [hm]; ring)⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, by ring⟩

private lemma deriv_jacobiTheta_zero_ne {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta z τ) 0 ≠ 0 := by
  rw [(hasDerivAt_jacobiTheta_zero hτ).deriv]
  exact mul_ne_zero (mul_ne_zero (by simp) (by exact_mod_cast Real.pi_ne_zero))
    (pow_ne_zero 3 (eta_ne_zero τ hτ))

private lemma deriv_jacobiTheta_add_one {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    deriv (fun z ↦ jacobiTheta z τ) (w + 1) = -deriv (fun z ↦ jacobiTheta z τ) w := by
  have hd := (jacobiTheta_differentiable_z τ hτ (w + 1)).hasDerivAt.comp_add_const w 1
  have h : (fun z ↦ jacobiTheta (z + 1) τ) = fun z ↦ -jacobiTheta z τ :=
    funext fun z ↦ jacobiTheta_add_one z τ hτ
  rw [h] at hd
  exact hd.unique (jacobiTheta_differentiable_z τ hτ w).hasDerivAt.fun_neg

private lemma deriv_jacobiTheta_add_tau {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ} (hw : jacobiTheta w τ = 0) :
    deriv (fun z ↦ jacobiTheta z τ) (w + τ) =
      -cexp (-π * I * τ - 2 * π * I * w) * deriv (fun z ↦ jacobiTheta z τ) w := by
  have hd := (jacobiTheta_differentiable_z τ hτ (w + τ)).hasDerivAt.comp_add_const w τ
  have h : (fun z ↦ jacobiTheta (z + τ) τ) =
      fun z ↦ -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta z τ :=
    funext fun z ↦ jacobiTheta_add_tau z τ hτ
  rw [h] at hd
  have he : HasDerivAt (fun z : ℂ ↦ -cexp (-π * I * τ - 2 * π * I * z))
      (-(cexp (-π * I * τ - 2 * π * I * w) * (-(2 * π * I)))) w := by
    have := (((hasDerivAt_id w).const_mul (2 * π * I)).const_sub (-π * I * τ)).cexp.fun_neg
    simpa using this
  have h2 := he.mul (jacobiTheta_differentiable_z τ hτ w).hasDerivAt
  rw [hd.unique h2, hw]; ring

/-- **Proposition 2.3.4(3)**. Up to a multiplicative constant, `z ↦ ϑ(z)` is the unique
holomorphic function satisfying (1) and (2). -/
theorem jacobiTheta_unique (τ : ℂ) (hτ : 0 < τ.im) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + 1) = -f z)
    (h2 : ∀ z, f (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * f z) :
    ∃ c : ℂ, f = fun z ↦ c * jacobiTheta z τ := by
  set C := -cexp (-2 * π * I * τ)
  have hC : C ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hmem : ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ z, F (z + 1) = -F z) →
      (∀ z, F (z + τ) = -cexp (-π * I * τ - 2 * π * I * z) * F z) →
      (fun z ↦ cexp (-π * I * z) * F z) ∈ quasiPeriodicSpace τ C 1 := by
    intro F hF hF1 hF2
    refine ⟨(by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (-π * I * z)).mul hF,
      fun z ↦ ?_, fun z ↦ ?_⟩
    · simp only
      rw [hF1, show -π * I * (z + 1) = -π * I * z + -(π * I) by ring, Complex.exp_add,
        Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    · simp only
      rw [hF2]
      have e : cexp (-π * I * (z + τ)) * cexp (-π * I * τ - 2 * π * I * z) =
          cexp (-2 * π * I * τ) * cexp (-2 * π * I * ((1 : ℤ) : ℂ) * z) * cexp (-π * I * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [C]
      linear_combination (-F z) * e
  have hg := hmem _ (jacobiTheta_differentiable_z τ hτ) (fun z ↦ jacobiTheta_add_one z τ hτ)
    (fun z ↦ jacobiTheta_add_tau z τ hτ)
  have hg0 : (fun z ↦ cexp (-π * I * z) * jacobiTheta z τ) ≠ 0 := by
    intro h
    apply deriv_jacobiTheta_zero_ne hτ
    have : (fun z ↦ jacobiTheta z τ) = 0 := funext fun z ↦ by
      have := congrFun h z
      simpa [Complex.exp_ne_zero] using this
    rw [this]; simp
  obtain ⟨_, hall⟩ := quasiPeriodicSpace_one_eq_smul hτ hC hg hg0
  have hfe := hall _ (hmem f hf h1 h2)
  refine ⟨fourierCoeffAt (fun z ↦ cexp (-π * I * z) * f z) 0 0 /
    fourierCoeffAt (fun z ↦ cexp (-π * I * z) * jacobiTheta z τ) 0 0, funext fun z ↦ ?_⟩
  have := congrFun hfe z
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have he : cexp (-π * I * z) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ he
  rw [this]; ring

/-- **Proposition 2.3.4(4)**. `ϑ(-z) = -ϑ(z)`. -/
theorem jacobiTheta_neg (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (-z) τ = -jacobiTheta z τ := by
  unfold jacobiTheta
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by ring, fun n ↦ by ring⟩
  calc ∑' n : ℤ, jacobiThetaTerm n (-z) τ = ∑' n : ℤ, jacobiThetaTerm (e n) (-z) τ :=
        (e.tsum_eq (fun n ↦ jacobiThetaTerm n (-z) τ)).symm
    _ = ∑' n : ℤ, -jacobiThetaTerm n z τ := by
        congr 1; funext n; exact jacobiThetaTerm_neg n z τ
    _ = -∑' n : ℤ, jacobiThetaTerm n z τ := tsum_neg

/-- **Proposition 2.3.4(5)**. The zeros of `ϑ(·; τ)` are exactly `z = nτ + m`, `n, m ∈ ℤ`. -/
theorem jacobiTheta_eq_zero_iff (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta z τ = 0 ↔ ∃ n m : ℤ, z = n * τ + m := by
  have hp := norm_exp_pi_I_lt_one hτ
  set p := cexp (π * I * τ) with hpdef
  set ζ := cexp (2 * π * I * z) with hζ
  have hpow : ∀ n : ℕ, p ^ (2 * n + 2) = cexp (2 * π * I * (((n : ℤ) + 1 : ℤ) * τ)) := by
    intro n; rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hA : jtpProd (-p ^ 2) p 2 0 ≠ 0 := by
    refine jtpProd_ne_zero hp two_ne_zero fun n ↦ ?_
    rw [neg_mul, norm_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have hB : jtpProd (-ζ * p ^ 2) p 2 0 = 0 ↔ ∃ n : ℕ, z = (-((n : ℤ) + 1) : ℤ) * τ + 0 ∨
      ∃ m : ℤ, z = (-((n : ℤ) + 1) : ℤ) * τ + m := by
    rw [jtpProd_eq_zero_iff hp _ two_ne_zero 0]
    refine exists_congr fun n ↦ ?_
    rw [add_zero, mul_assoc, ← pow_add, show 2 + 2 * n = 2 * n + 2 by ring, hpow, hζ,
      neg_mul, ← sub_eq_add_neg, sub_eq_zero, eq_comm, ← Complex.exp_add,
      show 2 * π * I * z + 2 * π * I * ((((n : ℤ) + 1 : ℤ) : ℂ) * τ) =
        2 * π * I * (z + (((n : ℤ) + 1 : ℤ) : ℂ) * τ) by ring, exp_two_pi_I_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩; right; exact ⟨m, by push_cast at hm ⊢; linear_combination hm⟩
    · rintro (h | ⟨m, h⟩)
      · exact ⟨0, by push_cast at h ⊢; linear_combination h⟩
      · exact ⟨m, by push_cast at h ⊢; linear_combination h⟩
  have hC : jtpProd (-ζ⁻¹ * p ^ 2) p 2 0 = 0 ↔ ∃ n : ℕ,
      ∃ m : ℤ, z = (((n : ℤ) + 1) : ℤ) * τ + m := by
    rw [jtpProd_eq_zero_iff hp _ two_ne_zero 0]
    refine exists_congr fun n ↦ ?_
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    rw [add_zero, mul_assoc, ← pow_add, show 2 + 2 * n = 2 * n + 2 by ring, hpow,
      neg_mul, ← sub_eq_add_neg, sub_eq_zero, eq_comm, inv_mul_eq_one₀ hζ0, hζ,
      Complex.exp_eq_exp_iff_exists_int]
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, mul_left_cancel₀ h2 (by rw [hm]; ring)⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  have hζ1 : 1 - ζ = 0 ↔ ∃ m : ℤ, z = m := by
    rw [sub_eq_zero, eq_comm, hζ, exp_two_pi_I_eq_one_iff]
  rw [jacobiTheta_eq_one_sub_mul hτ z]
  unfold thetaRest
  rw [← hpdef, ← hζ]
  have hpre : -I * cexp (π * I * τ / 4) * cexp (-π * I * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simp) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  simp only [mul_eq_zero, hpre, hA, false_or, hζ1, hB, hC]
  constructor
  · rintro ((⟨m, rfl⟩) | (⟨n, (h | ⟨m, h⟩)⟩) | ⟨n, m, h⟩)
    · exact ⟨0, m, by simp⟩
    · exact ⟨-((n : ℤ) + 1), 0, by rw [h]; simp⟩
    · exact ⟨_, m, h⟩
    · exact ⟨_, m, h⟩
  · rintro ⟨N, M, rfl⟩
    rcases lt_trichotomy N 0 with hN | rfl | hN
    · right; left
      refine ⟨(-N - 1).toNat, Or.inr ⟨M, ?_⟩⟩
      rw [show ((-(((-N - 1).toNat : ℤ) + 1)) : ℤ) = N by omega]
    · left; exact ⟨M, by simp⟩
    · right; right
      refine ⟨(N - 1).toNat, M, ?_⟩
      rw [show ((((N - 1).toNat : ℤ) + 1) : ℤ) = N by omega]

/-- Proposition 2.3.4(5): the zeros are simple. -/
theorem jacobiTheta_zero_simple (τ : ℂ) (hτ : 0 < τ.im) (n m : ℤ) :
    deriv (fun z ↦ jacobiTheta z τ) (n * τ + m) ≠ 0 := by
  have hz : ∀ n m : ℤ, jacobiTheta (n * τ + m) τ = 0 := fun n m ↦
    (jacobiTheta_eq_zero_iff _ τ hτ).2 ⟨n, m, rfl⟩
  -- along `nτ`
  have hn : ∀ n : ℤ, deriv (fun z ↦ jacobiTheta z τ) (n * τ) ≠ 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using deriv_jacobiTheta_zero_ne hτ
    | succ k ih =>
      have h0 : jacobiTheta ((k : ℤ) * τ) τ = 0 := by simpa using hz k 0
      rw [show (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (k : ℤ) * τ + τ by push_cast; ring,
        deriv_jacobiTheta_add_tau hτ h0]
      exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) ih
    | pred k ih =>
      intro h
      have h0 : jacobiTheta ((-(k : ℤ) - 1 : ℤ) * τ) τ = 0 := by simpa using hz (-(k : ℤ) - 1) 0
      have := deriv_jacobiTheta_add_tau hτ h0
      rw [show (((-(k : ℤ) - 1 : ℤ) : ℂ)) * τ + τ = ((-(k : ℤ) : ℤ) : ℂ) * τ by push_cast; ring,
        h, mul_zero] at this
      exact ih this
  -- along `nτ + m`
  induction m using Int.induction_on with
  | zero => simpa using hn n
  | succ k ih =>
    rw [show (n : ℂ) * τ + (((k : ℤ) + 1 : ℤ) : ℂ) = ((n : ℂ) * τ + ((k : ℤ) : ℂ)) + 1 by
      push_cast; ring, deriv_jacobiTheta_add_one hτ]
    exact neg_ne_zero.2 ih
  | pred k ih =>
    intro h
    have := deriv_jacobiTheta_add_one hτ ((n : ℂ) * τ + ((-(k : ℤ) - 1 : ℤ) : ℂ))
    rw [show (n : ℂ) * τ + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = (n : ℂ) * τ + ((-(k : ℤ) : ℤ) : ℂ) by
      push_cast; ring, h, neg_zero] at this
    exact ih this

/-- **Proposition 2.3.4(6)**. `ϑ(z; τ + 1) = e^{πi/4} ϑ(z; τ)`. -/
theorem jacobiTheta_tau_add_one (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta z (τ + 1) = cexp (π * I / 4) * jacobiTheta z τ := by
  unfold jacobiTheta
  simp only [jacobiThetaTerm_tau_add_one, tsum_mul_left]

private lemma exp_pi_I_div_two : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma sqrtBranch_eq_cpow (w : ℂ) : sqrtBranch w = w ^ (1 / 2 : ℂ) := by
  simp [sqrtBranch, Complex.sqrt]

/-- **Proposition 2.3.4(7)**. `ϑ(z/τ; -1/τ) = -i √(-iτ) e^{πiz²/τ} ϑ(z; τ)`. -/
theorem jacobiTheta_S (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (z / τ) (-1 / τ) =
      -I * sqrtBranch (-I * τ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  set Z := z - 1 / 2 + τ / 2 with hZ
  set s := (-I * τ) ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs]; refine Complex.cpow_ne_zero_iff.2 (Or.inl ?_)
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [sqrtBranch_eq_cpow, ← hs, jacobiTheta_eq_jacobiTheta₂ (z / τ) (-1 / τ),
    show z / τ + 1 / 2 + -1 / τ / 2 = Z / τ by rw [hZ]; field_simp; ring]
  have hFE := jacobiTheta₂_functional_equation Z τ
  rw [← hs] at hFE
  have hB := jacobiTheta_eq_jacobiTheta₂ (z - 1) τ
  rw [show z - 1 + 1 / 2 + τ / 2 = Z by rw [hZ]; ring] at hB
  have hA := jacobiTheta_add_one (z - 1) τ hτ
  rw [sub_add_cancel] at hA
  have e1 : cexp (-π * I * Z ^ 2 / τ) * cexp (π * I * Z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e2 : cexp (π * I * Z ^ 2 / τ) * cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) =
      I * cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (z - 1 + 1 / 2)) := by
    rw [show I * cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (z - 1 + 1 / 2)) =
        cexp (π * I / 2 + π * I * z ^ 2 / τ + (π * I * τ / 4 + π * I * (z - 1 + 1 / 2))) by
      rw [Complex.exp_add (π * I / 2 + π * I * z ^ 2 / τ), Complex.exp_add (π * I / 2),
        exp_pi_I_div_two], ← Complex.exp_add]
    congr 1; rw [hZ]; field_simp; ring
  have hss : s * (1 / s) = 1 := mul_one_div_cancel hs0
  rw [hA, hB, hFE]
  linear_combination
    (-jacobiTheta₂ (Z / τ) (-1 / τ) *
      cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2))) * e1 +
    (cexp (-π * I * Z ^ 2 / τ) * jacobiTheta₂ (Z / τ) (-1 / τ)) * e2 -
    (I * cexp (π * I * z ^ 2 / τ) * cexp (-π * I * Z ^ 2 / τ) * jacobiTheta₂ (Z / τ) (-1 / τ) *
      cexp (π * I * τ / 4 + π * I * (z - 1 + 1 / 2))) * hss

/-- **Proposition 2.3.4(8)** (Jacobi triple product).
`ϑ(z; τ) = -i q^{1/8} ζ^{-1/2} ∏_{n ≥ 1} (1 - qⁿ)(1 - ζqⁿ⁻¹)(1 - ζ⁻¹qⁿ)`, with
`q = e^{2πiτ}`, `ζ = e^{2πiz}`, `q^{1/8} = e^{πiτ/4}`, `ζ^{-1/2} = e^{-πiz}`. -/
theorem jacobiTheta_triple_product (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta z τ =
      -I * cexp (π * I * τ / 4) * cexp (-π * I * z) *
        ∏' n : ℕ, ((1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          (1 - cexp (2 * π * I * z) * cexp (2 * π * I * τ) ^ n) *
          (1 - (cexp (2 * π * I * z))⁻¹ * cexp (2 * π * I * τ) ^ (n + 1))) := by
  have hp := norm_exp_pi_I_lt_one hτ
  rw [jacobiTheta_eq_one_sub_mul hτ z]
  unfold thetaRest
  set p := cexp (π * I * τ) with hpdef
  set ζ := cexp (2 * π * I * z) with hζ
  have hq : cexp (2 * π * I * τ) = p ^ 2 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq]
  have m1 := multipliable_jtp hp (-p ^ 2) two_ne_zero 0
  have m2 := multipliable_jtp hp (-ζ) two_ne_zero 0
  have m3 := multipliable_jtp hp (-ζ⁻¹ * p ^ 2) two_ne_zero 0
  have hT : ∏' n : ℕ, ((1 - (p ^ 2) ^ (n + 1)) * (1 - ζ * (p ^ 2) ^ n) *
      (1 - ζ⁻¹ * (p ^ 2) ^ (n + 1))) =
      jtpProd (-p ^ 2) p 2 0 * jtpProd (-ζ) p 2 0 * jtpProd (-ζ⁻¹ * p ^ 2) p 2 0 := by
    unfold jtpProd
    rw [← m1.tprod_mul m2, ← (m1.mul m2).tprod_mul m3]
    refine tprod_congr fun n ↦ ?_
    simp only [add_zero, ← pow_mul]
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
  have hpeel2 : jtpProd (-ζ) p 2 0 = (1 - ζ) * jtpProd (-ζ * p ^ 2) p 2 0 := by
    rw [jtpProd_peel hp _ two_ne_zero 0, pow_zero, mul_one]; ring
  rw [hT, hpeel2]
  ring

/-- **Proposition 2.3.4(9)**, first part. `ϑ'(0; τ + 1) = e^{πi/4} ϑ'(0; τ)`. -/
theorem deriv_jacobiTheta_zero_tau_add_one (τ : ℂ) (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta z (τ + 1)) 0 =
      cexp (π * I / 4) * deriv (fun z ↦ jacobiTheta z τ) 0 := by
  have : (fun z ↦ jacobiTheta z (τ + 1)) = fun z ↦ cexp (π * I / 4) * jacobiTheta z τ :=
    funext fun z ↦ jacobiTheta_tau_add_one z τ hτ
  rw [this, deriv_const_mul _ (jacobiTheta_differentiable_z τ hτ 0)]

/-- **Proposition 2.3.4(9)**, second part. `ϑ'(0; -1/τ) = (-iτ)^{3/2} ϑ'(0; τ)`, with
`(-iτ)^{3/2} = (-iτ) √(-iτ)` (Definition 2.1.2). -/
theorem deriv_jacobiTheta_zero_S (τ : ℂ) (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta z (-1 / τ)) 0 =
      (-I * τ) * sqrtBranch (-I * τ) * deriv (fun z ↦ jacobiTheta z τ) 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ : 0 < (-1 / τ).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.2 hτ0)
  set s := sqrtBranch (-I * τ)
  have hD := (jacobiTheta_differentiable_z (-1 / τ) hσ 0).hasDerivAt
  have hL : HasDerivAt (fun z ↦ jacobiTheta (z / τ) (-1 / τ))
      (deriv (fun z ↦ jacobiTheta z (-1 / τ)) 0 * (1 / τ)) 0 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ z / τ) (1 / τ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const τ
    have := (show HasDerivAt (fun z ↦ jacobiTheta z (-1 / τ))
      (deriv (fun z ↦ jacobiTheta z (-1 / τ)) 0) ((0 : ℂ) / τ) by rw [zero_div]; exact hD).comp
      (0 : ℂ) h2
    exact this
  have hE : HasDerivAt (fun z : ℂ ↦ cexp (π * I * z ^ 2 / τ)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (π * I)).div_const τ |>.cexp
    simpa using h
  have hT := (jacobiTheta_differentiable_z τ hτ 0).hasDerivAt
  have hR : HasDerivAt (fun z ↦ -I * s * cexp (π * I * z ^ 2 / τ) * jacobiTheta z τ)
      (-I * s * deriv (fun z ↦ jacobiTheta z τ) 0) 0 := by
    have := ((hE.const_mul (-I * s)).mul hT)
    convert this using 1
    simp
  have hfun : (fun z ↦ jacobiTheta (z / τ) (-1 / τ)) =
      fun z ↦ -I * s * cexp (π * I * z ^ 2 / τ) * jacobiTheta z τ :=
    funext fun z ↦ jacobiTheta_S z τ hτ
  rw [hfun] at hL
  have := hL.unique hR
  rw [mul_one_div, div_eq_iff hτ0] at this
  linear_combination this

/-- **Proposition 2.3.4(10)**. `ϑ'(0; τ) = -2π η(τ)³`. -/
theorem deriv_jacobiTheta_zero_eq_eta_cube (τ : ℂ) (hτ : 0 < τ.im) :
    deriv (fun z ↦ jacobiTheta z τ) 0 = -2 * π * eta τ ^ 3 := by
  exact (hasDerivAt_jacobiTheta_zero hτ).deriv

/-! ## Row 2.3.6 (`p1:lem:eta-laws`) -/

private lemma im_neg_one_div_pos' {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 hτ0)

private lemma neg_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- **Lemma 2.3.6** (`p1:lem:eta-laws`). For `τ ∈ ℍ`: `η(τ + 1) = e^{πi/12} η(τ)` and
`η(-1/τ) = √(-iτ) η(τ)`. -/
theorem eta_T_and_S (τ : ℂ) (hτ : 0 < τ.im) :
    eta (τ + 1) = cexp (π * I / 12) * eta τ ∧ eta (-1 / τ) = sqrtBranch (-I * τ) * eta τ := by
  constructor
  · unfold eta
    rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one,
      show (2 * π * I * τ + 2 * π * I) / 24 = π * I / 12 + 2 * π * I * τ / 24 by ring,
      Complex.exp_add]
    ring
  -- the S-law
  set U : Set ℂ := {τ : ℂ | 0 < τ.im}
  set ρ : ℂ → ℂ := fun τ ↦ eta (-1 / τ) / (sqrtBranch (-I * τ) * eta τ)
  have hden : ∀ τ ∈ U, sqrtBranch (-I * τ) * eta τ ≠ 0 := fun τ hτ ↦
    mul_ne_zero (sqrtBranch_ne_zero (neg_I_mul_ne_zero hτ)) (eta_ne_zero τ hτ)
  have hcube : ∀ τ ∈ U, ρ τ ^ 3 = 1 := by
    intro τ hτ
    have hσ := im_neg_one_div_pos' hτ
    have h9 := deriv_jacobiTheta_zero_S τ hτ
    rw [deriv_jacobiTheta_zero_eq_eta_cube _ hσ, deriv_jacobiTheta_zero_eq_eta_cube _ hτ] at h9
    have hs : sqrtBranch (-I * τ) ^ 2 = -I * τ := sqrtBranch_sq _
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : eta (-1 / τ) ^ 3 = (sqrtBranch (-I * τ) * eta τ) ^ 3 := by
      rw [mul_pow, show sqrtBranch (-I * τ) ^ 3 = sqrtBranch (-I * τ) ^ 2 * sqrtBranch (-I * τ) by
        ring, hs]
      have := mul_left_cancel₀ (by simp [hπ] : (-2 * π : ℂ) ≠ 0)
        (show -2 * π * eta (-1 / τ) ^ 3 = -2 * π * (-I * τ * sqrtBranch (-I * τ) * eta τ ^ 3) by
          rw [h9]; ring)
      rw [this]
    simp only [ρ]
    rw [div_pow, h3, div_self (pow_ne_zero 3 (hden τ hτ))]
  have hcont : ContinuousOn ρ U := by
    intro τ hτ
    have hτ : 0 < τ.im := hτ
    have hσ := im_neg_one_div_pos' hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
    have he1 : ContinuousAt (fun τ ↦ eta (-1 / τ)) τ :=
      ((eta_differentiableOn (-1 / τ) hσ).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hσ)).continuousAt.comp
        (continuousAt_const.div continuousAt_id hτ0)
    have he2 : ContinuousAt eta τ :=
      ((eta_differentiableOn τ hτ).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ)).continuousAt
    have hsq : ContinuousAt (fun τ : ℂ ↦ sqrtBranch (-I * τ)) τ := by
      have hslit : -I * τ ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left; simpa using hτ
      have := (continuousAt_cpow_const (b := (2 : ℂ)⁻¹) hslit).comp
        (continuousAt_const.mul continuousAt_id : ContinuousAt (fun τ : ℂ ↦ -I * τ) τ)
      have e : (fun τ : ℂ ↦ sqrtBranch (-I * τ)) =
          (fun x : ℂ ↦ x ^ (2 : ℂ)⁻¹) ∘ (fun τ ↦ -I * τ) := by
        funext x; simp [sqrtBranch, Complex.sqrt]
      rw [e]; exact this
    exact (he1.div (hsq.mul he2) (hden τ hτ)).continuousWithinAt
  have hT : (({w : ℂ | w ^ 3 = 1}) : Set ℂ).Finite :=
    (Polynomial.nthRoots 3 (1 : ℂ)).toFinset.finite_toSet.subset fun w hw ↦ by
      simpa [Polynomial.mem_nthRoots] using hw
  have hI : I ∈ U := by simp [U]
  have hconst := (convex_halfSpace_im_gt 0).isPreconnected.constant_of_mapsTo hT.isDiscrete
    hcont (fun τ hτ ↦ hcube τ hτ) (show τ ∈ U from hτ) hI
  have hρI : ρ I = 1 := by
    simp only [ρ]
    rw [show -1 / I = I by field_simp; rw [I_sq], show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg]]
    rw [show sqrtBranch 1 = 1 by simp [sqrtBranch, Complex.sqrt], one_mul,
      div_self (eta_ne_zero I (by simp))]
  rw [hρI] at hconst
  simp only [ρ] at hconst
  rw [div_eq_one_iff_eq (hden τ hτ)] at hconst
  exact hconst

end MockTheta.LerchSums
