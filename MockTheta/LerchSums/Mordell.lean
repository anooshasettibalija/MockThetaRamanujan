import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Ambient

/-!
# The Mordell integral `h`

Chapter 2 of the TeX: Lerch Sums, Appell–Lerch Series and the Mordell Integral.
TeX sections: §2.2 The Mordell integral `h`.

The Mordell integral `h(z; τ) = ∫_ℝ e^{πiτx² - 2πzx} / cosh πx dx`, its convergence and holomorphy,
the auxiliary results on Gaussians, the zeros of `cosh πx`, residues and rectangle contour
integrals with simple poles (including principal values on the boundary), Fourier transforms of
`sech` and of Gaussians, and Zwegers' Proposition 1.2: the elliptic laws, uniqueness, evenness
and the `S`-transformation of `h`.

## Main declarations
* `MockTheta.LerchSums.mordellH` — Definition `p1:def:h`; `mordellH_integrable` is Lemma `p1:lem:h-conv`.
* `MockTheta.LerchSums.residue_mordell_integrand` — Lemma `p1:lem:res-h`.
* `MockTheta.LerchSums.rect_integral_inv_sub`, `MockTheta.LerchSums.rect_residue_simple_poles` — Lemmas
  `p1:lem:rectlog`, `p1:lem:rectres`.
* `MockTheta.LerchSums.mordellH_add_one`, `MockTheta.LerchSums.mordellH_add_tau` — Propositions
  `p1:prop:h1`, `p1:prop:h2` (Zwegers 1.2(1), (2)).
* `MockTheta.LerchSums.mordellH_unique`, `MockTheta.LerchSums.mordellH_even` — Propositions `p1:prop:h3`,
  `p1:prop:h4`.
* `MockTheta.LerchSums.fourier_sech`, `MockTheta.LerchSums.fourier_gaussian` — Lemmas
  `p1:lem:fourier-sech`, `p1:lem:fourier-gauss`.
* `MockTheta.LerchSums.mordellH_S` — Proposition `p1:prop:h5` (Zwegers 1.2(5)).
* `MockTheta.LerchSums.mordellH_S_viaUnique` — Lemma `p1:lem:h5-alt`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `2.2.1`, `2.2.2`, `2.2.3`,
`2.2.4`, `2.2.5`, `2.2.6`, `2.2.7`, `2.2.9`, `2.2.10`, `2.2.11`, `2.2.12`, `2.2.13`, `2.2.14`,
`2.2.15`, `2.2.16`, `2.2.18`.

Residues are read as in Remark `p1:rem:resmeaning`: `Res_{w=p} G` is the number `r_p` of equation
`(eq:simplepole)`, encoded by `HasSimplePoleResidueWithin`. Functions on `ℍ` are written as
functions of `τ : ℂ`, with `0 < τ.im` as a hypothesis where the TeX says `τ ∈ ℍ`. `√(-iτ)` is
`sqrtBranch (-I * τ)` (Definition 2.1.2).
-/

namespace MockTheta.LerchSums

open Complex Real MeasureTheory Filter Topology Set

/-! ## Row 2.2.1 (`p1:def:h`) -/

/-- The Mordell integrand `x ↦ e^{πiτx² - 2πzx} / cosh πx` (Definition 2.2.1), on `ℂ`. -/
noncomputable def mordellIntegrand (z τ x : ℂ) : ℂ :=
  cexp (π * I * τ * x ^ 2 - 2 * π * z * x) / Complex.cosh (π * x)

/-- **Definition 2.2.1** (`p1:def:h`). The Mordell integral
`h(z; τ) = ∫_ℝ e^{πiτx² - 2πzx} / cosh πx dx`. -/
noncomputable def mordellH (z τ : ℂ) : ℂ :=
  ∫ x : ℝ, mordellIntegrand z τ x

/-! ## Row 2.2.2 (`p1:lem:h-conv`) -/

/-- For real `x`, `cosh πx` (as a complex number) has norm `≥ 1`. -/
private lemma one_le_norm_cosh_pi (x : ℝ) : 1 ≤ ‖Complex.cosh (π * (x : ℂ))‖ := by
  have : Complex.cosh (π * (x : ℂ)) = (Real.cosh (π * x) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  exact Real.one_le_cosh _

private lemma cosh_pi_ne_zero (x : ℝ) : Complex.cosh (π * (x : ℂ)) ≠ 0 := by
  intro h; have := one_le_norm_cosh_pi x; rw [h, norm_zero] at this; linarith

/-- `x ↦ e^{-a x² + C|x|}` is integrable on `ℝ` for `a > 0`. -/
private lemma integrable_exp_neg_sq_add_abs {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + C * |x|)) := by
  have hb : 0 < (a : ℂ).re := by simpa using ha
  have h1 := (integrable_cexp_quadratic hb (C : ℂ) 0).norm
  have h2 := (integrable_cexp_quadratic hb (-C : ℂ) 0).norm
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (-a * x ^ 2 + C * |x|)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [Pi.add_apply, Complex.norm_exp]
    have e1 : (-(a : ℂ) * (x : ℂ) ^ 2 + (C : ℂ) * x + 0).re = -a * x ^ 2 + C * x := by
      simp [sq]
    have e2 : (-(a : ℂ) * (x : ℂ) ^ 2 + (-C : ℂ) * x + 0).re = -a * x ^ 2 + -C * x := by
      simp [sq]
    rw [e1, e2]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-a * x ^ 2 + -C * x)]
    · rw [abs_of_nonpos hx]
      have : -a * x ^ 2 + C * -x = -a * x ^ 2 + -C * x := by ring
      rw [this]; linarith [Real.exp_pos (-a * x ^ 2 + C * x)]

/-- Norm of the Mordell integrand on the real line. -/
private lemma norm_mordellIntegrand_le (z τ : ℂ) (x : ℝ) :
    ‖mordellIntegrand z τ x‖ ≤ Real.exp (-π * τ.im * x ^ 2 + 2 * π * |z.re| * |x|) := by
  unfold mordellIntegrand
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) (one_le_norm_cosh_pi x)).trans ?_
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x).re = -π * τ.im * x ^ 2 - 2 * π * z.re * x := by
    simp [sq]
  rw [this]
  have : -(2 * π * z.re * x) ≤ 2 * π * |z.re| * |x| := by
    have := neg_abs_le (z.re * x)
    rw [abs_mul] at this
    nlinarith [Real.pi_pos]
  linarith

private lemma continuous_mordellIntegrand (z τ : ℂ) :
    Continuous (fun x : ℝ ↦ mordellIntegrand z τ x) := by
  have hc : Continuous (fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x)) := by
    fun_prop
  have hd : Continuous (fun x : ℝ ↦ Complex.cosh (π * (x : ℂ))) := by fun_prop
  exact hc.div hd cosh_pi_ne_zero

/-- **Lemma 2.2.2** (`p1:lem:h-conv`). For `τ ∈ ℍ` and `z ∈ ℂ` the Mordell integrand is
absolutely integrable on `ℝ`. -/
theorem mordellH_integrable (z τ : ℂ) (hτ : 0 < τ.im) :
    Integrable (fun x : ℝ ↦ mordellIntegrand z τ x) := by
  refine (integrable_exp_neg_sq_add_abs (by positivity : 0 < π * τ.im) (2 * π * |z.re|)).mono'
    ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (continuous_mordellIntegrand z τ).aestronglyMeasurable
  · convert norm_mordellIntegrand_le z τ x using 3; ring

private lemma hasDerivAt_mordellIntegrand_z (z τ : ℂ) (x : ℝ) :
    HasDerivAt (fun z ↦ mordellIntegrand z τ x) (-2 * π * x * mordellIntegrand z τ x) z := by
  unfold mordellIntegrand
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * z * (x : ℂ)) (2 * π * x) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * π : ℂ)).mul_const (x : ℂ)
  have h := h1.const_sub (π * I * τ * (x : ℂ) ^ 2)
  have := (h.cexp).div_const (Complex.cosh (π * (x : ℂ)))
  convert this using 1; ring

private lemma hasDerivAt_mordellIntegrand_tau (z τ : ℂ) (x : ℝ) :
    HasDerivAt (fun τ ↦ mordellIntegrand z τ x) (π * I * x ^ 2 * mordellIntegrand z τ x) τ := by
  unfold mordellIntegrand
  have h : HasDerivAt (fun τ : ℂ ↦ π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x) (π * I * x ^ 2) τ := by
    have := ((hasDerivAt_id τ).const_mul (π * I)).mul_const ((x : ℂ) ^ 2)
      |>.sub_const (2 * π * z * x)
    simpa using this
  have := (h.cexp).div_const (Complex.cosh (π * (x : ℂ)))
  convert this using 1; ring

private lemma abs_le_exp_abs (x : ℝ) : |x| ≤ Real.exp |x| := by
  linarith [Real.add_one_le_exp |x|]

private lemma sq_le_two_exp_abs (x : ℝ) : x ^ 2 ≤ 2 * Real.exp |x| := by
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [← sq_abs x]; nlinarith [abs_nonneg x]

/-- Lemma 2.2.2: for fixed `τ ∈ ℍ`, `z ↦ h(z; τ)` is entire. -/
theorem mordellH_differentiable_z (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ mordellH z τ) := by
  intro z₀
  set C := 2 * π * (|z₀.re| + 1) + 1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (x : ℝ) ↦ mordellIntegrand z τ x)
    (F' := fun z (x : ℝ) ↦ -2 * π * x * mordellIntegrand z τ x)
    (bound := fun x : ℝ ↦ 2 * π * Real.exp (-(π * τ.im) * x ^ 2 + C * |x|))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (continuous_mordellIntegrand z τ).aestronglyMeasurable)
    (mordellH_integrable z₀ τ hτ)
    ((by fun_prop : Continuous fun x : ℝ ↦ -2 * π * (x : ℂ)).mul
      (continuous_mordellIntegrand z₀ τ)).aestronglyMeasurable
    (Eventually.of_forall fun x z hz ↦ ?_)
    ((integrable_exp_neg_sq_add_abs (by positivity) C).const_mul (2 * π))
    (Eventually.of_forall fun x z _ ↦ hasDerivAt_mordellIntegrand_z z τ x)
  · exact key.2.differentiableAt
  · have hz : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    have hre : |z.re| ≤ |z₀.re| + 1 := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa using Complex.abs_re_le_norm (z - z₀)
      have := abs_sub_abs_le_abs_sub z.re z₀.re
      linarith
    rw [norm_mul]
    have hx : ‖-2 * π * (x : ℂ)‖ = 2 * π * |x| := by
      rw [show -2 * π * (x : ℂ) = ((-2 * π * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_mul]
      simp [abs_of_pos Real.pi_pos]
    rw [hx]
    have hb := norm_mordellIntegrand_le z τ x
    have hb' : Real.exp (-π * τ.im * x ^ 2 + 2 * π * |z.re| * |x|) ≤
        Real.exp (-(π * τ.im) * x ^ 2 + (2 * π * (|z₀.re| + 1)) * |x|) := by
      apply Real.exp_le_exp.2
      have h3 : 2 * π * |z.re| * |x| ≤ 2 * π * (|z₀.re| + 1) * |x| := by
        have := mul_le_mul_of_nonneg_right hre (abs_nonneg x)
        have hp : 0 ≤ 2 * π := by positivity
        nlinarith
      have h4 : -(π * τ.im) * x ^ 2 = -π * τ.im * x ^ 2 := by ring
      linarith
    calc 2 * π * |x| * ‖mordellIntegrand z τ x‖
        ≤ 2 * π * Real.exp |x| *
            Real.exp (-(π * τ.im) * x ^ 2 + (2 * π * (|z₀.re| + 1)) * |x|) := by
          gcongr
          · exact abs_le_exp_abs x
          · exact hb.trans hb'
      _ = 2 * π * Real.exp (-(π * τ.im) * x ^ 2 + C * |x|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Lemma 2.2.2: for fixed `z`, `τ ↦ h(z; τ)` is holomorphic on `ℍ`. -/
theorem mordellH_differentiableOn_tau (z : ℂ) :
    DifferentiableOn ℂ (fun τ ↦ mordellH z τ) {τ : ℂ | 0 < τ.im} := by
  intro τ₀ hτ₀
  have hτ₀ : 0 < τ₀.im := hτ₀
  set C := 2 * π * |z.re| + 1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ (x : ℝ) ↦ mordellIntegrand z τ x)
    (F' := fun τ (x : ℝ) ↦ π * I * x ^ 2 * mordellIntegrand z τ x)
    (bound := fun x : ℝ ↦ 2 * π * Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 + C * |x|))
    (Metric.ball_mem_nhds τ₀ (half_pos hτ₀))
    (Eventually.of_forall fun τ ↦ (continuous_mordellIntegrand z τ).aestronglyMeasurable)
    (mordellH_integrable z τ₀ hτ₀)
    ((by fun_prop : Continuous fun x : ℝ ↦ π * I * (x : ℂ) ^ 2).mul
      (continuous_mordellIntegrand z τ₀)).aestronglyMeasurable
    (Eventually.of_forall fun x τ hτ ↦ ?_)
    ((integrable_exp_neg_sq_add_abs (by positivity) C).const_mul (2 * π))
    (Eventually.of_forall fun x τ _ ↦ hasDerivAt_mordellIntegrand_tau z τ x)
  · exact key.2.differentiableAt.differentiableWithinAt
  · have hτ' : ‖τ - τ₀‖ < τ₀.im / 2 := by simpa [dist_eq_norm] using hτ
    have him : τ₀.im / 2 ≤ τ.im := by
      have h1 : |τ.im - τ₀.im| ≤ ‖τ - τ₀‖ := by simpa using Complex.abs_im_le_norm (τ - τ₀)
      have := neg_abs_le (τ.im - τ₀.im)
      linarith
    rw [norm_mul]
    have hx : ‖π * I * (x : ℂ) ^ 2‖ = π * x ^ 2 := by
      rw [show π * I * (x : ℂ) ^ 2 = ((π * x ^ 2 : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
        abs_of_nonneg (by positivity)]
    rw [hx]
    have hb := norm_mordellIntegrand_le z τ x
    have hb' : Real.exp (-π * τ.im * x ^ 2 + 2 * π * |z.re| * |x|) ≤
        Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 + (2 * π * |z.re|) * |x|) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ π * x ^ 2)
      nlinarith
    calc π * x ^ 2 * ‖mordellIntegrand z τ x‖
        ≤ π * (2 * Real.exp |x|) *
            Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 + (2 * π * |z.re|) * |x|) := by
          gcongr
          · exact sq_le_two_exp_abs x
          · exact hb.trans hb'
      _ = 2 * π * Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 + C * |x|) := by
          rw [show π * (2 * Real.exp |x|) * Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 +
              (2 * π * |z.re|) * |x|) = 2 * π * (Real.exp |x| *
              Real.exp (-(π * (τ₀.im / 2)) * x ^ 2 + (2 * π * |z.re|) * |x|)) by ring,
            ← Real.exp_add]
          congr 2; ring

/-! ## Row 2.2.3 (`p1:lem:gauss`) -/

/-- For `Re u > 0`, `(u⁻¹)^{1/2} = 1/√u` (principal branches). -/
private lemma inv_cpow_half_eq {u : ℂ} (hu : 0 < u.re) :
    (u⁻¹) ^ (1 / 2 : ℂ) = 1 / sqrtBranch u := by
  have harg : u.arg ≠ π := by
    have := (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hu)
    intro h; rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  rw [Complex.inv_cpow u _ harg, sqrtBranch, Complex.sqrt, one_div, one_div]

/-- **Lemma 2.2.3** (`p1:lem:gauss`). For `τ ∈ ℍ` and `w ∈ ℂ`,
`∫_ℝ e^{πiτx² - 2πwx} dx = e^{πiw²/τ} / √(-iτ)`. -/
theorem gaussian_shifted (τ w : ℂ) (hτ : 0 < τ.im) :
    ∫ x : ℝ, cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * w * x) =
      1 / sqrtBranch (-I * τ) * cexp (π * I * w ^ 2 / τ) := by
  have hb : (π * I * τ).re < 0 := by
    simp; nlinarith [Real.pi_pos]
  have h := integral_cexp_quadratic hb (-2 * π * w) 0
  have hfun : (fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * w * x)) =
      fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2 + (-2 * π * w) * x + 0) := by
    funext x; ring_nf
  rw [hfun, h]
  have hu : 0 < (-I * τ).re := by simpa using hτ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h1 : (π : ℂ) / -(π * I * τ) = (-I * τ)⁻¹ := by
    field_simp
  rw [h1, inv_cpow_half_eq hu]
  congr 2
  field_simp; ring_nf; simp [I_sq]

/-! ## Row 2.2.4 (`p1:lem:cosh-poles`) -/

/-- **Lemma 2.2.4** (`p1:lem:cosh-poles`). The zeros of `x ↦ cosh πx` are exactly the points
`x = i(n + 1/2)`, `n ∈ ℤ`. -/
theorem cosh_pi_zeros (x : ℂ) :
    Complex.cosh (π * x) = 0 ↔ ∃ n : ℤ, x = I * ((n : ℂ) + 1 / 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    have : x = (2 * k + 1) * π / 2 / (π * I) := by
      rw [← hk]; field_simp
    rw [this]; field_simp; push_cast; ring_nf; simp [I_sq]; ring
  · rintro ⟨n, rfl⟩
    refine ⟨-n - 1, ?_⟩
    push_cast; ring_nf; simp [I_sq]; ring

/-- `d/dx cosh πx = π sinh πx`. -/
private lemma deriv_cosh_pi_mul (w : ℂ) :
    deriv (fun x : ℂ ↦ Complex.cosh (π * x)) w = π * Complex.sinh (π * w) := by
  have h := (Complex.hasDerivAt_cosh (π * w)).comp w ((hasDerivAt_id w).const_mul (π : ℂ))
  simp [mul_comm]

/-- Lemma 2.2.4: every zero of `cosh πx` is simple. -/
theorem cosh_pi_zeros_simple (n : ℤ) :
    deriv (fun x : ℂ ↦ Complex.cosh (π * x)) (I * ((n : ℂ) + 1 / 2)) ≠ 0 := by
  have hz : Complex.cosh (π * (I * ((n : ℂ) + 1 / 2))) = 0 := (cosh_pi_zeros _).2 ⟨n, rfl⟩
  have hs : Complex.sinh (π * (I * ((n : ℂ) + 1 / 2))) ^ 2 = -1 := by
    have := Complex.cosh_sq_sub_sinh_sq (π * (I * ((n : ℂ) + 1 / 2)))
    rw [hz] at this; linear_combination -this
  rw [deriv_cosh_pi_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine mul_ne_zero hπ ?_
  intro h0; rw [h0] at hs; norm_num at hs

/-- Lemma 2.2.4: `d/dx cosh πx |_{x = i/2} = π sinh(πi/2) = πi`. -/
theorem deriv_cosh_pi_at_half_I :
    deriv (fun x : ℂ ↦ Complex.cosh (π * x)) (I / 2) = π * I := by
  rw [deriv_cosh_pi_mul]
  have : (π : ℂ) * (I / 2) = (π / 2 : ℝ) * I := by push_cast; ring
  rw [this, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp

/-! ## Residues (Remark `p1:rem:resmeaning`, equation `(eq:simplepole)`) -/

/-- Equation `(eq:simplepole)`: `G(w) - r / (w - p)` has a finite limit as `w → p` inside `s`.
The number `r` is what the document writes `Res_{w=p} G` (Remark `p1:rem:resmeaning`). -/
def HasSimplePoleResidueWithin (G : ℂ → ℂ) (s : Set ℂ) (p r : ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (fun w ↦ G w - r / (w - p)) (𝓝[s] p) (𝓝 L)

/-! ## Row 2.2.5 (`p1:lem:res-h`) -/

/-- Simple pole of a quotient: if `N`, `D` are holomorphic near `p`, `D p = 0`, `D' p ≠ 0` and
`G = N / D` near `p`, then `G(w) - (N p / D' p)/(w - p)` has a limit at `p`. -/
private lemma hasSimplePoleResidue_div_aux {N D G : ℂ → ℂ} {p : ℂ}
    (hN : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ N w) (hD : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ D w)
    (hDp : D p = 0) (hD' : deriv D p ≠ 0) (hG : ∀ᶠ w in 𝓝[≠] p, G w = N w / D w) :
    HasSimplePoleResidueWithin G {p}ᶜ p (N p / deriv D p) := by
  set s : Set ℂ := {w | DifferentiableAt ℂ D w}
  have hs : s ∈ 𝓝 p := hD
  have hDs : DifferentiableOn ℂ D s :=
    fun w hw ↦ (hw : DifferentiableAt ℂ D w).differentiableWithinAt
  set E := dslope D p
  have hE : DifferentiableAt ℂ E p :=
    ((Complex.differentiableOn_dslope hs).2 hDs).differentiableAt hs
  have hEp : E p = deriv D p := dslope_same D p
  have hEne : ∀ᶠ w in 𝓝 p, E w ≠ 0 :=
    hE.continuousAt.eventually_ne (hEp ▸ hD')
  set H := fun w ↦ N w / E w
  have hH : HasDerivAt H (deriv H p) p :=
    (hN.self_of_nhds.div hE (hEp ▸ hD')).hasDerivAt
  refine ⟨deriv H p, ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope.1 hH
  rw [show (𝓝[{p}ᶜ] p) = 𝓝[≠] p from rfl]
  refine hslope.congr' ?_
  filter_upwards [hG, nhdsWithin_le_nhds hEne, self_mem_nhdsWithin] with w hGw hEw hwp
  have hwp' : w - p ≠ 0 := sub_ne_zero.2 hwp
  have hDw : D w = (w - p) * E w := by
    simp only [E, dslope_of_ne D hwp, slope_def_field, hDp, sub_zero]
    field_simp
  rw [slope_def_field, hGw, hDw]
  simp only [H, hEp]
  field_simp

/-- **Lemma 2.2.5** (`p1:lem:res-h`). For `z ∈ ℂ`, `τ ∈ ℍ`,
`Res_{x=i/2} e^{πiτx² - 2πzx} / cosh πx = e^{-πiτ/4 - πiz} / (πi)`. -/
theorem residue_mordell_integrand (z τ : ℂ) (hτ : 0 < τ.im) :
    HasSimplePoleResidueWithin (mordellIntegrand z τ) {I / 2}ᶜ (I / 2)
      (cexp (-π * I * τ / 4 - π * I * z) / (π * I)) := by
  have hDp : Complex.cosh (π * (I / 2)) = 0 :=
    (cosh_pi_zeros (I / 2)).2 ⟨0, by push_cast; ring⟩
  have h := hasSimplePoleResidue_div_aux (G := mordellIntegrand z τ)
    (N := fun w ↦ cexp (π * I * τ * w ^ 2 - 2 * π * z * w))
    (D := fun w ↦ Complex.cosh (π * w)) (p := I / 2)
    (Eventually.of_forall fun w ↦ by fun_prop) (Eventually.of_forall fun w ↦ by fun_prop)
    hDp (by
      rw [deriv_cosh_pi_at_half_I]
      exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    (Eventually.of_forall fun w ↦ rfl)
  rw [deriv_cosh_pi_at_half_I] at h
  convert h using 3
  ring_nf; simp; ring

/-- Lemma 2.2.5, consequence: `2πi · Res_{x=i/2} = 2e^{-πiz - πiτ/4}`. -/
theorem two_pi_I_mul_residue_mordell (z τ : ℂ) :
    2 * π * I * (cexp (-π * I * τ / 4 - π * I * z) / (π * I)) =
      2 * cexp (-π * I * z - π * I * τ / 4) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  congr 1; ring

/-! ## Rectangles (`p1:ssec:rectres`, equation `(eq:rectint)`) -/

/-- Equation `(eq:rectint)`: the counterclockwise boundary integral over
`R = [a, b] × [c, d]` (bottom, right, top, left). -/
noncomputable def rectBoundaryIntegral (G : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, G (x + c * I)) + I * (∫ y in c..d, G (b + y * I))
    - (∫ x in a..b, G (x + d * I)) - I * (∫ y in c..d, G (a + y * I))

/-- `∮^{(ε)}_{∂R} G` (`p1:ssec:rectres`): the boundary integral `(eq:rectint)` with the
intervals `(Re p - ε, Re p + ε)` removed from the bottom (resp. top) integral for each point
`p ∈ P` on the bottom (resp. top) edge. -/
noncomputable def rectBoundaryIntegralPunct (G : ℂ → ℂ) (a b c d : ℝ) (P : Set ℂ) (ε : ℝ) :
    ℂ :=
  (∫ x in Ioc a b \ ⋃ p ∈ {p ∈ P | p.im = c}, Ioo (p.re - ε) (p.re + ε), G (x + c * I))
    + I * (∫ y in c..d, G (b + y * I))
    - (∫ x in Ioc a b \ ⋃ p ∈ {p ∈ P | p.im = d}, Ioo (p.re - ε) (p.re + ε), G (x + d * I))
    - I * (∫ y in c..d, G (a + y * I))

/-- `PV ∮_{∂R} G = L` (`p1:ssec:rectres`): the punctured boundary integrals tend to `L` as
`ε ↓ 0`. -/
def HasRectPV (G : ℂ → ℂ) (a b c d : ℝ) (P : Set ℂ) (L : ℂ) : Prop :=
  Tendsto (fun ε ↦ rectBoundaryIntegralPunct G a b c d P ε) (𝓝[>] 0) (𝓝 L)

/-! ## Row 2.2.6 (`p1:lem:rectlog`) -/

/-- FTC along a horizontal segment. -/
private lemma integral_hor_eq_sub {L f : ℂ → ℂ} {a₁ a₂ y : ℝ}
    (hL : ∀ x ∈ uIcc a₁ a₂, HasDerivAt L (f (x + y * I)) (x + y * I))
    (hf : ContinuousOn (fun x : ℝ ↦ f (x + y * I)) (uIcc a₁ a₂)) :
    ∫ x in a₁..a₂, f (x + y * I) = L (a₂ + y * I) - L (a₁ + y * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ L (x + y * I))
    (fun x hx ↦ ?_)
    (hf.intervalIntegrable)
  have h2 : HasDerivAt (fun z : ℂ ↦ L (z + y * I)) (f (x + y * I)) (x : ℂ) := by
    have := (hL x hx).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (y * I))
    rw [mul_one] at this; exact this
  exact h2.comp_ofReal

/-- FTC along a vertical segment: `I ∫_c^d f(x + tI) dt = L(x + dI) - L(x + cI)`. -/
private lemma integral_ver_eq_sub {L f : ℂ → ℂ} {x c d : ℝ}
    (hL : ∀ t ∈ uIcc c d, HasDerivAt L (f (x + t * I)) (x + t * I))
    (hf : ContinuousOn (fun t : ℝ ↦ f (x + t * I)) (uIcc c d)) :
    I * ∫ t in c..d, f (x + t * I) = L (x + d * I) - L (x + c * I) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ L (x + t * I))
    (fun t ht ↦ ?_)
    ((hf.const_smul I).intervalIntegrable)
  have h2 : HasDerivAt (fun z : ℂ ↦ L (x + z * I)) (f (x + t * I) * I) (t : ℂ) := by
    have := (hL t ht).comp (t : ℂ) (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ))
    rw [one_mul] at this; exact this
  have h3 := h2.comp_ofReal
  rw [mul_comm] at h3; exact h3

/-- `log(k(w - p))` is a primitive of `1/(w - p)` wherever `k(w - p)` is in the slit plane. -/
private lemma hasDerivAt_log_mul_sub {k p w : ℂ} (hk : k ≠ 0) (hw : k * (w - p) ∈ slitPlane) :
    HasDerivAt (fun w ↦ Complex.log (k * (w - p))) (1 / (w - p)) w := by
  have h1 : HasDerivAt (fun w ↦ k * (w - p)) (k * 1) w :=
    ((hasDerivAt_id' w).sub_const p).const_mul k
  have h2 := h1.clog hw
  have hwp : w - p ≠ 0 := by
    rintro h; rw [h, mul_zero] at hw; exact slitPlane_ne_zero hw rfl
  convert h2 using 1
  field_simp

/-- `log(iε) - log(-iε) = πi` for `ε > 0`. -/
private lemma log_I_mul_sub_log_neg_I_mul {ε : ℝ} (hε : 0 < ε) :
    Complex.log (I * ε) - Complex.log (-I * ε) = π * I := by
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hε]
  · simp only [sub_im, Complex.log_im]
    rw [mul_comm I, mul_comm (-I), Complex.arg_real_mul _ hε, Complex.arg_real_mul _ hε,
      Complex.arg_I, Complex.arg_neg_I]
    simp

/-- The bottom-edge set `Ioc a b \ (x₀ - ε, x₀ + ε)` splits into two closed pieces. -/
private lemma setIntegral_Ioc_diff_Ioo {F : ℝ → ℂ} {a b x₀ ε : ℝ} (h1 : a ≤ x₀ - ε)
    (h2 : x₀ + ε ≤ b) (hε : 0 < ε)
    (hF1 : ContinuousOn F (Icc a (x₀ - ε))) (hF2 : ContinuousOn F (Icc (x₀ + ε) b)) :
    ∫ x in Ioc a b \ Ioo (x₀ - ε) (x₀ + ε), F x =
      (∫ x in a..(x₀ - ε), F x) + ∫ x in (x₀ + ε)..b, F x := by
  have hset : Ioc a b \ Ioo (x₀ - ε) (x₀ + ε) = Ioc a (x₀ - ε) ∪ Icc (x₀ + ε) b := by
    ext x; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_union, mem_Icc, not_and_or, not_lt]
    constructor
    · rintro ⟨⟨hax, hxb⟩, h | h⟩
      · left; exact ⟨hax, h⟩
      · right; exact ⟨h, hxb⟩
    · rintro (⟨hax, hx⟩ | ⟨hx, hxb⟩)
      · exact ⟨⟨hax, by linarith⟩, Or.inl hx⟩
      · exact ⟨⟨by linarith, hxb⟩, Or.inr hx⟩
  have hdisj : Disjoint (Ioc a (x₀ - ε)) (Icc (x₀ + ε) b) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩; linarith
  rw [hset, setIntegral_union hdisj measurableSet_Icc
      (hF1.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      (hF2.integrableOn_compact isCompact_Icc),
    intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2,
    integral_Icc_eq_integral_Ioc]

private lemma continuousOn_inv_sub_hor {p : ℂ} {y : ℝ} {S : Set ℝ}
    (h : ∀ x ∈ S, (x : ℂ) + y * I - p ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ 1 / ((x : ℂ) + y * I - p)) S := by
  have hc : Continuous (fun x : ℝ ↦ (x : ℂ) + y * I - p) :=
    (continuous_ofReal.add continuous_const).sub continuous_const
  intro x hx
  exact (continuousAt_const.div hc.continuousAt (h x hx)).continuousWithinAt

private lemma continuousOn_inv_sub_ver {p : ℂ} {x : ℝ} {S : Set ℝ}
    (h : ∀ t ∈ S, (x : ℂ) + t * I - p ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ 1 / ((x : ℂ) + t * I - p)) S := by
  have hc : Continuous (fun t : ℝ ↦ (x : ℂ) + t * I - p) :=
    (continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const
  intro t ht
  exact (continuousAt_const.div hc.continuousAt (h t ht)).continuousWithinAt

/-- Lemma 2.2.6(a), pole on the bottom edge. -/
private lemma rect_punct_inv_sub_bottom {a b c d : ℝ} (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = c) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < min (p.re - a) (b - p.re)) :
    rectBoundaryIntegralPunct (fun w ↦ 1 / (w - p)) a b c d {p} ε = π * I := by
  set x₀ := p.re with hx₀
  have hε1 : ε < x₀ - a := lt_of_lt_of_le hεp (min_le_left _ _)
  have hε2 : ε < b - x₀ := lt_of_lt_of_le hεp (min_le_right _ _)
  have hp : p = x₀ + c * I := by rw [← hpy]; exact (Complex.re_add_im p).symm
  unfold rectBoundaryIntegralPunct
  have hS1 : (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = c}, Ioo (p'.re - ε) (p'.re + ε)) =
      Ioo (x₀ - ε) (x₀ + ε) := by
    have : {p' ∈ ({p} : Set ℂ) | p'.im = c} = {p} := by
      ext q; simp only [mem_setOf_eq, mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, h ▸ hpy⟩
    rw [this]; simp [x₀]
  have hS2 : (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = d}, Ioo (p'.re - ε) (p'.re + ε)) = ∅ := by
    have : {p' ∈ ({p} : Set ℂ) | p'.im = d} = ∅ := by
      ext q; simp only [mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro h hq; rw [h, hpy] at hq; exact hcd.ne hq
    rw [this]; simp
  rw [hS1, hS2, sdiff_empty, ← intervalIntegral.integral_of_le (by linarith : a ≤ b)]
  -- the primitive and where it is valid
  set L : ℂ → ℂ := fun w ↦ Complex.log (-I * (w - p))
  have hslit : ∀ w : ℂ, (c < w.im ∨ w.re ≠ x₀) → -I * (w - p) ∈ slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff]
    have hre : (-I * (w - p)).re = w.im - c := by simp [hp]
    have him : (-I * (w - p)).im = -(w.re - x₀) := by simp [hp]
    rw [hre, him]
    rcases hw with h | h
    · left; linarith
    · right; intro h'; exact h (by linarith)
  have hL : ∀ w : ℂ, (c < w.im ∨ w.re ≠ x₀) → HasDerivAt L (1 / (w - p)) w :=
    fun w hw ↦ hasDerivAt_log_mul_sub (neg_ne_zero.2 I_ne_zero) (hslit w hw)
  have hne : ∀ w : ℂ, (c < w.im ∨ w.re ≠ x₀) → w - p ≠ 0 := by
    intro w hw h0
    have := hslit w hw; rw [h0, mul_zero] at this; exact slitPlane_ne_zero this rfl
  -- the five pieces
  have hb1 : ∫ x in a..(x₀ - ε), 1 / ((x : ℂ) + c * I - p) =
      L ((x₀ - ε : ℝ) + c * I) - L (a + c * I) := by
    have hx : ∀ x ∈ uIcc a (x₀ - ε), ((x : ℂ) + c * I).re ≠ x₀ := by
      intro x hx; rw [uIcc_of_le (by linarith)] at hx; simp; linarith [hx.2]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x hx' ↦ hL _ (Or.inr (hx x hx')))
      (continuousOn_inv_sub_hor fun x hx' ↦ hne _ (Or.inr (hx x hx')))
  have hb2 : ∫ x in (x₀ + ε)..b, 1 / ((x : ℂ) + c * I - p) =
      L (b + c * I) - L ((x₀ + ε : ℝ) + c * I) := by
    have hx : ∀ x ∈ uIcc (x₀ + ε) b, ((x : ℂ) + c * I).re ≠ x₀ := by
      intro x hx; rw [uIcc_of_le (by linarith)] at hx; simp; linarith [hx.1]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x hx' ↦ hL _ (Or.inr (hx x hx')))
      (continuousOn_inv_sub_hor fun x hx' ↦ hne _ (Or.inr (hx x hx')))
  have ht : ∫ x in a..b, 1 / ((x : ℂ) + d * I - p) = L (b + d * I) - L (a + d * I) := by
    have hy : ∀ x : ℝ, c < ((x : ℂ) + d * I).im := fun x ↦ by simp [hcd]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x _ ↦ hL _ (Or.inl (hy x)))
      (continuousOn_inv_sub_hor fun x _ ↦ hne _ (Or.inl (hy x)))
  have hr : I * ∫ t in c..d, 1 / ((b : ℂ) + t * I - p) = L (b + d * I) - L (b + c * I) := by
    have hx : ∀ t : ℝ, ((b : ℂ) + t * I).re ≠ x₀ := fun t ↦ by
      simp; exact ne_of_gt (by linarith [hpx.2])
    exact integral_ver_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun t _ ↦ hL _ (Or.inr (hx t)))
      (continuousOn_inv_sub_ver fun t _ ↦ hne _ (Or.inr (hx t)))
  have hl : I * ∫ t in c..d, 1 / ((a : ℂ) + t * I - p) = L (a + d * I) - L (a + c * I) := by
    have hx : ∀ t : ℝ, ((a : ℂ) + t * I).re ≠ x₀ := fun t ↦ by
      simp; exact ne_of_lt (by linarith [hpx.1])
    exact integral_ver_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun t _ ↦ hL _ (Or.inr (hx t)))
      (continuousOn_inv_sub_ver fun t _ ↦ hne _ (Or.inr (hx t)))
  have hbot : ∫ x in Ioc a b \ Ioo (x₀ - ε) (x₀ + ε), 1 / ((x : ℂ) + c * I - p) =
      (∫ x in a..(x₀ - ε), 1 / ((x : ℂ) + c * I - p)) +
        ∫ x in (x₀ + ε)..b, 1 / ((x : ℂ) + c * I - p) := by
    refine setIntegral_Ioc_diff_Ioo (by linarith) (by linarith) hε
      (continuousOn_inv_sub_hor fun x hx ↦ hne _ (Or.inr ?_))
      (continuousOn_inv_sub_hor fun x hx ↦ hne _ (Or.inr ?_))
    · simp; linarith [hx.2]
    · simp; linarith [hx.1]
  simp only []
  rw [hbot, hb1, hb2, hr, ht, hl]
  have e1 : L (((x₀ - ε : ℝ) : ℂ) + c * I) = Complex.log (I * ε) := by
    simp only [L]; congr 1; rw [hp]; push_cast; ring
  have e2 : L (((x₀ + ε : ℝ) : ℂ) + c * I) = Complex.log (-I * ε) := by
    simp only [L]; congr 1; rw [hp]; push_cast; ring
  rw [← log_I_mul_sub_log_neg_I_mul hε, ← e1, ← e2]
  ring

/-- Lemma 2.2.6(a), pole on the top edge. -/
private lemma rect_punct_inv_sub_top {a b c d : ℝ} (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = d) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < min (p.re - a) (b - p.re)) :
    rectBoundaryIntegralPunct (fun w ↦ 1 / (w - p)) a b c d {p} ε = π * I := by
  set x₀ := p.re with hx₀
  have hε1 : ε < x₀ - a := lt_of_lt_of_le hεp (min_le_left _ _)
  have hε2 : ε < b - x₀ := lt_of_lt_of_le hεp (min_le_right _ _)
  have hp : p = x₀ + d * I := by rw [← hpy]; exact (Complex.re_add_im p).symm
  unfold rectBoundaryIntegralPunct
  have hS1 : (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = d}, Ioo (p'.re - ε) (p'.re + ε)) =
      Ioo (x₀ - ε) (x₀ + ε) := by
    have : {p' ∈ ({p} : Set ℂ) | p'.im = d} = {p} := by
      ext q; simp only [mem_setOf_eq, mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, h ▸ hpy⟩
    rw [this]; simp [x₀]
  have hS2 : (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = c}, Ioo (p'.re - ε) (p'.re + ε)) = ∅ := by
    have : {p' ∈ ({p} : Set ℂ) | p'.im = c} = ∅ := by
      ext q; simp only [mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro h hq; rw [h, hpy] at hq; exact hcd.ne' hq
    rw [this]; simp
  rw [hS1, hS2, sdiff_empty, ← intervalIntegral.integral_of_le (by linarith : a ≤ b)]
  set L : ℂ → ℂ := fun w ↦ Complex.log (I * (w - p))
  have hslit : ∀ w : ℂ, (w.im < d ∨ w.re ≠ x₀) → I * (w - p) ∈ slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff]
    have hre : (I * (w - p)).re = d - w.im := by simp [hp]
    have him : (I * (w - p)).im = w.re - x₀ := by simp [hp]
    rw [hre, him]
    rcases hw with h | h
    · left; linarith
    · right; intro h'; exact h (by linarith)
  have hL : ∀ w : ℂ, (w.im < d ∨ w.re ≠ x₀) → HasDerivAt L (1 / (w - p)) w :=
    fun w hw ↦ hasDerivAt_log_mul_sub I_ne_zero (hslit w hw)
  have hne : ∀ w : ℂ, (w.im < d ∨ w.re ≠ x₀) → w - p ≠ 0 := by
    intro w hw h0
    have := hslit w hw; rw [h0, mul_zero] at this; exact slitPlane_ne_zero this rfl
  have ht1 : ∫ x in a..(x₀ - ε), 1 / ((x : ℂ) + d * I - p) =
      L ((x₀ - ε : ℝ) + d * I) - L (a + d * I) := by
    have hx : ∀ x ∈ uIcc a (x₀ - ε), ((x : ℂ) + d * I).re ≠ x₀ := by
      intro x hx; rw [uIcc_of_le (by linarith)] at hx; simp; linarith [hx.2]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x hx' ↦ hL _ (Or.inr (hx x hx')))
      (continuousOn_inv_sub_hor fun x hx' ↦ hne _ (Or.inr (hx x hx')))
  have ht2 : ∫ x in (x₀ + ε)..b, 1 / ((x : ℂ) + d * I - p) =
      L (b + d * I) - L ((x₀ + ε : ℝ) + d * I) := by
    have hx : ∀ x ∈ uIcc (x₀ + ε) b, ((x : ℂ) + d * I).re ≠ x₀ := by
      intro x hx; rw [uIcc_of_le (by linarith)] at hx; simp; linarith [hx.1]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x hx' ↦ hL _ (Or.inr (hx x hx')))
      (continuousOn_inv_sub_hor fun x hx' ↦ hne _ (Or.inr (hx x hx')))
  have hb : ∫ x in a..b, 1 / ((x : ℂ) + c * I - p) = L (b + c * I) - L (a + c * I) := by
    have hy : ∀ x : ℝ, ((x : ℂ) + c * I).im < d := fun x ↦ by simp [hcd]
    exact integral_hor_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun x _ ↦ hL _ (Or.inl (hy x)))
      (continuousOn_inv_sub_hor fun x _ ↦ hne _ (Or.inl (hy x)))
  have hr : I * ∫ t in c..d, 1 / ((b : ℂ) + t * I - p) = L (b + d * I) - L (b + c * I) := by
    have hx : ∀ t : ℝ, ((b : ℂ) + t * I).re ≠ x₀ := fun t ↦ by
      simp; exact ne_of_gt (by linarith [hpx.2])
    exact integral_ver_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun t _ ↦ hL _ (Or.inr (hx t)))
      (continuousOn_inv_sub_ver fun t _ ↦ hne _ (Or.inr (hx t)))
  have hl : I * ∫ t in c..d, 1 / ((a : ℂ) + t * I - p) = L (a + d * I) - L (a + c * I) := by
    have hx : ∀ t : ℝ, ((a : ℂ) + t * I).re ≠ x₀ := fun t ↦ by
      simp; exact ne_of_lt (by linarith [hpx.1])
    exact integral_ver_eq_sub (L := L) (f := fun w ↦ 1 / (w - p))
      (fun t _ ↦ hL _ (Or.inr (hx t)))
      (continuousOn_inv_sub_ver fun t _ ↦ hne _ (Or.inr (hx t)))
  have htop : ∫ x in Ioc a b \ Ioo (x₀ - ε) (x₀ + ε), 1 / ((x : ℂ) + d * I - p) =
      (∫ x in a..(x₀ - ε), 1 / ((x : ℂ) + d * I - p)) +
        ∫ x in (x₀ + ε)..b, 1 / ((x : ℂ) + d * I - p) := by
    refine setIntegral_Ioc_diff_Ioo (by linarith) (by linarith) hε
      (continuousOn_inv_sub_hor fun x hx ↦ hne _ (Or.inr ?_))
      (continuousOn_inv_sub_hor fun x hx ↦ hne _ (Or.inr ?_))
    · simp; linarith [hx.2]
    · simp; linarith [hx.1]
  simp only []
  rw [htop, ht1, ht2, hr, hb, hl]
  have e1 : L (((x₀ + ε : ℝ) : ℂ) + d * I) = Complex.log (I * ε) := by
    simp only [L]; congr 1; rw [hp]; push_cast; ring
  have e2 : L (((x₀ - ε : ℝ) : ℂ) + d * I) = Complex.log (-I * ε) := by
    simp only [L]; congr 1; rw [hp]; push_cast; ring
  rw [← log_I_mul_sub_log_neg_I_mul hε, ← e1, ← e2]
  ring


private lemma punct_set_self {p : ℂ} {y ε : ℝ} (h : p.im = y) :
    (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = y}, Ioo (p'.re - ε) (p'.re + ε)) =
      Ioo (p.re - ε) (p.re + ε) := by
  have : {p' ∈ ({p} : Set ℂ) | p'.im = y} = {p} := by
    ext q; simp only [mem_setOf_eq, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h' ↦ ⟨h', h' ▸ h⟩⟩
  rw [this]; simp

private lemma punct_set_empty {p : ℂ} {y ε : ℝ} (h : p.im ≠ y) :
    (⋃ p' ∈ {p' ∈ ({p} : Set ℂ) | p'.im = y}, Ioo (p'.re - ε) (p'.re + ε)) = ∅ := by
  have : {p' ∈ ({p} : Set ℂ) | p'.im = y} = ∅ := by
    ext q; simp only [mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro h' hq; rw [h'] at hq; exact h hq
  rw [this]; simp

/-- **Lemma 2.2.6(a)** (`p1:lem:rectlog`). If `p = x₀ + iy₀` lies on the open top or bottom
edge of `R = [a, b] × [c, d]`, then `∮^{(ε)}_{∂R} dw/(w - p) = πi` for every
`0 < ε < min(x₀ - a, b - x₀)`. -/
theorem rect_integral_inv_sub {a b c d : ℝ} (hab : a < b) (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = c ∨ p.im = d) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < min (p.re - a) (b - p.re)) :
    rectBoundaryIntegralPunct (fun w ↦ 1 / (w - p)) a b c d {p} ε = π * I := by
  rcases hpy with h | h
  · exact rect_punct_inv_sub_bottom hcd hpx h hε hεp
  · exact rect_punct_inv_sub_top hcd hpx h hε hεp

/-- Lemma 2.2.6(a): in particular `PV ∮_{∂R} dw/(w - p) = πi`. -/
theorem rect_integral_inv_sub_pv {a b c d : ℝ} (hab : a < b) (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = c ∨ p.im = d) :
    HasRectPV (fun w ↦ 1 / (w - p)) a b c d {p} (π * I) := by
  have hm : 0 < min (p.re - a) (b - p.re) := lt_min (by linarith [hpx.1]) (by linarith [hpx.2])
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  symm
  rcases hpy with h | h
  · exact rect_punct_inv_sub_bottom hcd hpx h hε.1 hε.2
  · exact rect_punct_inv_sub_top hcd hpx h hε.1 hε.2

/-- **Lemma 2.2.6(b)** (`p1:lem:rectlog`). If `p` lies in the interior of `R`, then
`∮_{∂R} dw/(w - p) = 2πi`. -/
theorem rect_integral_inv_sub_interior {a b c d : ℝ} {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im ∈ Ioo c d) :
    rectBoundaryIntegral (fun w ↦ 1 / (w - p)) a b c d = 2 * π * I := by
  have hm : 0 < min (p.re - a) (b - p.re) := lt_min (by linarith [hpx.1]) (by linarith [hpx.2])
  set ε := min (p.re - a) (b - p.re) / 2
  have hε : 0 < ε := half_pos hm
  have hεp : ε < min (p.re - a) (b - p.re) := half_lt_self hm
  have h1 := rect_punct_inv_sub_top (c := c) (d := p.im) hpy.1 hpx rfl hε hεp
  have h2 := rect_punct_inv_sub_bottom (c := p.im) (d := d) hpy.2 hpx rfl hε hεp
  unfold rectBoundaryIntegralPunct at h1 h2
  rw [punct_set_empty (ne_of_gt hpy.1), punct_set_self rfl, sdiff_empty,
    ← intervalIntegral.integral_of_le (le_of_lt (lt_trans hpx.1 hpx.2))] at h1
  rw [punct_set_empty (ne_of_lt hpy.2), punct_set_self rfl, sdiff_empty,
    ← intervalIntegral.integral_of_le (le_of_lt (lt_trans hpx.1 hpx.2))] at h2
  have hne : ∀ x : ℝ, x ≠ p.re → ∀ t : ℝ, (x : ℂ) + t * I - p ≠ 0 := by
    intro x hx t h0; apply hx
    have := congrArg Complex.re h0; simp at this; linarith
  have hbi : ∀ y₁ y₂ : ℝ, IntervalIntegrable (fun t : ℝ ↦ 1 / ((b : ℂ) + t * I - p)) volume y₁ y₂ :=
    fun y₁ y₂ ↦ (continuousOn_inv_sub_ver fun t _ ↦
      hne b (ne_of_gt hpx.2) t).intervalIntegrable
  have hai : ∀ y₁ y₂ : ℝ, IntervalIntegrable (fun t : ℝ ↦ 1 / ((a : ℂ) + t * I - p)) volume y₁ y₂ :=
    fun y₁ y₂ ↦ (continuousOn_inv_sub_ver fun t _ ↦
      hne a (ne_of_lt hpx.1) t).intervalIntegrable
  unfold rectBoundaryIntegral
  simp only [] at h1 h2 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (hbi c p.im) (hbi p.im d),
    ← intervalIntegral.integral_add_adjacent_intervals (hai c p.im) (hai p.im d)]
  linear_combination h1 + h2

/-! ## Row 2.2.7 (`p1:lem:rectres`) -/

private lemma tendsto_sum_inv_sub {P : Finset ℂ} (r : ℂ → ℂ) {p : ℂ} (hp : p ∉ (P : Set ℂ))
    (l : Filter ℂ) (hl : l ≤ 𝓝 p) :
    Tendsto (fun w ↦ ∑ q ∈ P, r q / (w - q)) l (𝓝 (∑ q ∈ P, r q / (p - q))) := by
  refine tendsto_finsetSum _ fun q hq ↦ ?_
  have hqp : p - q ≠ 0 := sub_ne_zero.2 fun h ↦ hp (h ▸ hq)
  exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const) hqp).tendsto).mono_left hl

/-- Removing finitely many simple poles: `G - Σ_{q ∈ P} r_q/(w - q)` extends continuously to `R`. -/
private lemma exists_removable_extension {G : ℂ → ℂ} {R : Set ℂ} (P : Finset ℂ) (r : ℂ → ℂ)
    (hcont : ContinuousOn G (R \ ↑P))
    (hres : ∀ p ∈ P, HasSimplePoleResidueWithin G (R \ ↑P) p (r p)) :
    ∃ H : ℂ → ℂ, ContinuousOn H R ∧
      (∀ w, w ∉ (P : Set ℂ) → H w = G w - ∑ q ∈ P, r q / (w - q)) ∧
      (∀ w, w ∉ (P : Set ℂ) → DifferentiableAt ℂ G w → DifferentiableAt ℂ H w) := by
  classical
  set F : ℂ → ℂ := fun w ↦ G w - ∑ q ∈ P, r q / (w - q)
  have hPc : IsClosed (P : Set ℂ) := P.finite_toSet.isClosed
  have hlim : ∀ p ∈ P, ∃ L, Tendsto F (𝓝[R \ ↑P] p) (𝓝 L) := by
    intro p hp
    obtain ⟨L, hL⟩ := hres p hp
    have hpe : p ∉ ((P.erase p : Finset ℂ) : Set ℂ) := by simp
    have hrest := tendsto_sum_inv_sub (P := P.erase p) r hpe (𝓝[R \ ↑P] p) nhdsWithin_le_nhds
    refine ⟨L - ∑ q ∈ P.erase p, r q / (p - q), (hL.sub hrest).congr fun w ↦ ?_⟩
    simp only [F, ← Finset.add_sum_erase P (fun q ↦ r q / (w - q)) hp]
    ring
  let H : ℂ → ℂ := fun w ↦ if hw : w ∈ P then Classical.choose (hlim w hw) else F w
  have hHF : ∀ w, w ∉ (P : Set ℂ) → H w = F w := fun w hw ↦ dite_eq_right (by simpa using hw)
  refine ⟨H, fun w hwR ↦ ?_, hHF, fun w hw hG ↦ ?_⟩
  · by_cases hw : w ∈ (P : Set ℂ)
    · have hwP : w ∈ P := by simpa using hw
      have hL := Classical.choose_spec (hlim w hwP)
      rw [← continuousWithinAt_sdiff_self]
      have hnb : ((P : Set ℂ) \ {w})ᶜ ∈ 𝓝 w :=
        (P.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      have hset : (R \ {w}) ∩ ((P : Set ℂ) \ {w})ᶜ = R \ ↑P := by
        ext y
        simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_compl_iff, not_and, not_not]
        constructor
        · rintro ⟨⟨hyR, hyw⟩, h⟩
          exact ⟨hyR, fun hyP ↦ hyw (h hyP)⟩
        · rintro ⟨hyR, hyP⟩
          exact ⟨⟨hyR, fun hyw ↦ hyP (hyw ▸ hw)⟩, fun h ↦ absurd h hyP⟩
      rw [← continuousWithinAt_inter hnb, hset]
      have hHw : H w = Classical.choose (hlim w hwP) := dite_eq_left hwP
      unfold ContinuousWithinAt
      rw [hHw]
      exact hL.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hHF y hy.2).symm)
    · have hnb : (P : Set ℂ)ᶜ ∈ 𝓝 w := hPc.isOpen_compl.mem_nhds hw
      have hF : ContinuousWithinAt F (R \ ↑P) w :=
        (hcont w ⟨hwR, hw⟩).sub (tendsto_sum_inv_sub r hw _ nhdsWithin_le_nhds)
      have hH : ContinuousWithinAt H (R \ ↑P) w :=
        hF.congr (fun y hy ↦ hHF y hy.2) (hHF w hw)
      rwa [Set.sdiff_eq, continuousWithinAt_inter hnb] at hH
  · have hnb : (P : Set ℂ)ᶜ ∈ 𝓝 w := hPc.isOpen_compl.mem_nhds hw
    have hsum : DifferentiableAt ℂ (fun w ↦ ∑ q ∈ P, r q / (w - q)) w := by
      refine DifferentiableAt.fun_sum fun q hq ↦ ?_
      have hqw : w - q ≠ 0 := sub_ne_zero.2 fun h ↦ hw (h ▸ hq)
      fun_prop (disch := exact hqw)
    have hFd : DifferentiableAt ℂ F w := hG.sub hsum
    exact hFd.congr_of_eventuallyEq (Filter.eventually_of_mem hnb fun y hy ↦ hHF y hy)

/-- An edge integral of `G - Σ r_q/(w - q)` splits linearly. -/
private lemma edge_integral_sub_sum {g : ℝ → ℂ} {h : ℝ → ℂ} {P : Finset ℂ} (r : ℂ → ℂ)
    {u : ℂ → ℝ → ℂ} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    (hu : ∀ q ∈ P, ContinuousOn (u q) (uIcc a b))
    (hh : ∀ x ∈ uIcc a b, h x = g x - ∑ q ∈ P, r q * u q x) :
    ∫ x in a..b, h x = (∫ x in a..b, g x) - ∑ q ∈ P, r q * ∫ x in a..b, u q x := by
  have hi : ∀ q ∈ P, IntervalIntegrable (fun x ↦ r q * u q x) volume a b :=
    fun q hq ↦ ((hu q hq).intervalIntegrable).const_mul (r q)
  have hsum : IntervalIntegrable (fun x ↦ ∑ q ∈ P, r q * u q x) volume a b := by
    simpa [Finset.sum_fn] using IntervalIntegrable.sum (μ := volume) P hi
  rw [intervalIntegral.integral_congr hh, intervalIntegral.integral_sub hg.intervalIntegrable hsum,
    intervalIntegral.integral_finsetSum hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ intervalIntegral.integral_const_mul _ _

/-- Removing more: `‖∫_{A∖U} f - ∫_{A∖V} f‖ ≤ K m` for `U ⊆ V`, `|f| ≤ K` on `(A∖U) ∩ V`,
`vol V ≤ m`. -/
private lemma norm_setIntegral_sdiff_sub_le {f : ℝ → ℂ} {A U V : Set ℝ}
    (hA : MeasurableSet A) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hUV : U ⊆ V) (hfi : IntegrableOn f (A \ U))
    {K m : ℝ} (hK0 : 0 ≤ K) (hm0 : 0 ≤ m)
    (hK : ∀ x ∈ (A \ U) ∩ V, ‖f x‖ ≤ K) (hm : volume V ≤ ENNReal.ofReal m) :
    ‖(∫ x in A \ U, f x) - ∫ x in A \ V, f x‖ ≤ K * m := by
  have hsplit : A \ U = (A \ V) ∪ ((A \ U) ∩ V) := by
    ext x; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨hxA, hxU⟩; by_cases hxV : x ∈ V
      · right; exact ⟨⟨hxA, hxU⟩, hxV⟩
      · left; exact ⟨hxA, hxV⟩
    · rintro (⟨hxA, hxV⟩ | ⟨⟨hxA, hxU⟩, _⟩)
      · exact ⟨hxA, fun hxU ↦ hxV (hUV hxU)⟩
      · exact ⟨hxA, hxU⟩
  have hdisj : Disjoint (A \ V) ((A \ U) ∩ V) := by
    rw [Set.disjoint_left]; rintro x ⟨_, hxV⟩ ⟨_, hxV'⟩; exact hxV hxV'
  have hsub1 : A \ V ⊆ A \ U := fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 (hUV h)⟩
  have hsub2 : (A \ U) ∩ V ⊆ A \ U := inter_subset_left
  conv_lhs => rw [show (∫ x in A \ U, f x) = ∫ x in (A \ V) ∪ ((A \ U) ∩ V), f x by rw [← hsplit]]
  rw [setIntegral_union hdisj ((hA.diff hU).inter hV) (hfi.mono_set hsub1)
    (hfi.mono_set hsub2), add_sub_cancel_left]
  have hmeas : volume ((A \ U) ∩ V) < ⊤ :=
    lt_of_le_of_lt ((measure_mono inter_subset_right).trans hm) ENNReal.ofReal_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hmeas hK).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hK0
  exact ENNReal.toReal_le_of_le_ofReal hm0 ((measure_mono inter_subset_right).trans hm)


/-- The set removed from the edge `Im w = y` in `rectBoundaryIntegralPunct`. -/
private def punctU (Q : Set ℂ) (y ε : ℝ) : Set ℝ :=
  ⋃ p ∈ {p ∈ Q | p.im = y}, Ioo (p.re - ε) (p.re + ε)

private lemma isOpen_punctU (Q : Set ℂ) (y ε : ℝ) : IsOpen (punctU Q y ε) :=
  isOpen_biUnion fun _ _ ↦ isOpen_Ioo

private lemma punctU_mono {Q Q' : Set ℂ} (h : Q ⊆ Q') (y ε : ℝ) :
    punctU Q y ε ⊆ punctU Q' y ε :=
  biUnion_subset_biUnion_left fun _ hp ↦ ⟨h hp.1, hp.2⟩

private lemma punctU_empty (y ε : ℝ) : punctU ∅ y ε = ∅ := by
  simp [punctU]

private lemma volume_punctU_le (T : Finset ℂ) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (punctU ↑T y ε) ≤ ENNReal.ofReal (2 * ε * T.card) := by
  have hsub : punctU ↑T y ε ⊆ ⋃ p ∈ T, Ioo (p.re - ε) (p.re + ε) :=
    biUnion_subset_biUnion_left fun _ hp ↦ by exact_mod_cast hp.1
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le T _).trans (le_of_eq ?_))
  rw [Finset.sum_congr rfl fun p _ ↦ by
      rw [Real.volume_Ioo, show p.re + ε - (p.re - ε) = 2 * ε by ring],
    Finset.sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * ε),
    ENNReal.ofReal_natCast]

private lemma punct_eq_of_empty (F : ℂ → ℂ) {a b : ℝ} (hab : a ≤ b) (c d ε : ℝ) :
    rectBoundaryIntegralPunct F a b c d ∅ ε = rectBoundaryIntegral F a b c d := by
  unfold rectBoundaryIntegralPunct rectBoundaryIntegral
  have h := punctU_empty c ε; have h' := punctU_empty d ε
  unfold punctU at h h'
  rw [h, h', sdiff_empty, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab]

/-- Punctured integrals over `Q ⊆ T` differ by at most `2 K (2 ε |T|)`. -/
private lemma punct_diff_le {F : ℂ → ℂ} {a b c d ε K : ℝ} {Q : Set ℂ} {T : Finset ℂ}
    (hQ : Q ⊆ ↑T) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hint : ∀ y, y = c ∨ y = d → IntegrableOn (fun x : ℝ ↦ F (x + y * I)) (Ioc a b \ punctU Q y ε))
    (hbd : ∀ y, y = c ∨ y = d → ∀ x ∈ (Ioc a b \ punctU Q y ε) ∩ punctU ↑T y ε,
      ‖F (x + y * I)‖ ≤ K) :
    ‖rectBoundaryIntegralPunct F a b c d Q ε - rectBoundaryIntegralPunct F a b c d ↑T ε‖ ≤
      2 * (K * (2 * ε * T.card)) := by
  have e : ∀ y, y = c ∨ y = d →
      ‖(∫ x in Ioc a b \ punctU Q y ε, F (x + y * I)) -
        ∫ x in Ioc a b \ punctU ↑T y ε, F (x + y * I)‖ ≤ K * (2 * ε * T.card) := fun y hy ↦
    norm_setIntegral_sdiff_sub_le measurableSet_Ioc (isOpen_punctU _ _ _).measurableSet
      (isOpen_punctU _ _ _).measurableSet (punctU_mono hQ y ε) (hint y hy) hK (by positivity)
      (hbd y hy) (volume_punctU_le T y hε)
  have hc := e c (Or.inl rfl); have hd := e d (Or.inr rfl)
  unfold rectBoundaryIntegralPunct
  unfold punctU at hc hd
  calc _ = ‖((∫ x in Ioc a b \ ⋃ p ∈ {p ∈ Q | p.im = c}, Ioo (p.re - ε) (p.re + ε), F (x + c * I))
          - ∫ x in Ioc a b \ ⋃ p ∈ {p ∈ (↑T : Set ℂ) | p.im = c}, Ioo (p.re - ε) (p.re + ε),
            F (x + c * I))
        - ((∫ x in Ioc a b \ ⋃ p ∈ {p ∈ Q | p.im = d}, Ioo (p.re - ε) (p.re + ε), F (x + d * I))
          - ∫ x in Ioc a b \ ⋃ p ∈ {p ∈ (↑T : Set ℂ) | p.im = d}, Ioo (p.re - ε) (p.re + ε),
            F (x + d * I))‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- Convergence from a linear bound. -/
private lemma tendsto_of_norm_sub_le {f : ℝ → ℂ} {L : ℂ} (C : ℝ)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f ε - L‖ ≤ C * ε) : Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul C).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h hC

private lemma ne_of_not_mem_punctU {Q : Set ℂ} {q : ℂ} (hq : q ∈ Q) {y ε x : ℝ} (hε : 0 < ε)
    (hx : x ∉ punctU Q y ε) : (x : ℂ) + y * I ≠ q := by
  intro h
  have hre : x = q.re := by rw [← h]; simp
  have him : y = q.im := by rw [← h]; simp
  apply hx
  simp only [punctU, mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨q, ⟨hq, him.symm⟩, by rw [hre]; constructor <;> linarith⟩

private lemma norm_one_div_le {z : ℂ} {κ : ℝ} (hκ : 0 < κ) (h : κ ≤ ‖z‖) : ‖1 / z‖ ≤ 1 / κ := by
  rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hκ h

private lemma integrableOn_hor {F : ℂ → ℂ} {a b y : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContinuousOn (fun x : ℝ ↦ F (x + y * I)) (Icc a b \ U)) :
    IntegrableOn (fun x : ℝ ↦ F (x + y * I)) (Ioc a b \ U) :=
  (hF.integrableOn_compact (isCompact_Icc.diff hU)).mono_set
    (sdiff_subset_sdiff_left Ioc_subset_Icc_self)

private lemma setIntegral_eq_add_sum {A : Set ℝ} (hA : MeasurableSet A) {g h : ℝ → ℂ}
    {P : Finset ℂ} (r : ℂ → ℂ) (u : ℂ → ℝ → ℂ) (hh : IntegrableOn h A)
    (hu : ∀ q ∈ P, IntegrableOn (u q) A) (heq : ∀ x ∈ A, g x = h x + ∑ q ∈ P, r q * u q x) :
    ∫ x in A, g x = (∫ x in A, h x) + ∑ q ∈ P, r q * ∫ x in A, u q x := by
  have hi : ∀ q ∈ P, Integrable (fun x ↦ r q * u q x) (volume.restrict A) :=
    fun q hq ↦ (hu q hq).const_mul (r q)
  rw [setIntegral_congr_fun hA heq, integral_add hh (integrable_finsetSum P hi),
    integral_finsetSum P hi]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _

private lemma rectBoundaryIntegral_eq_zero {H : ℂ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (s : Set ℂ) (hs : s.Countable) (hHc : ContinuousOn H (Icc a b ×ℂ Icc c d))
    (hHd : ∀ w ∈ Ioo a b ×ℂ Ioo c d \ s, DifferentiableAt ℂ H w) :
    rectBoundaryIntegral H a b c d = 0 := by
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable H
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) s hs
    (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, uIcc_of_le hab.le, uIcc_of_le hcd.le]
      exact hHc)
    (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left hcd.le, max_eq_right hcd.le]
      exact hHd)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcauchy
  unfold rectBoundaryIntegral
  linear_combination hcauchy


/-- **Lemma 2.2.7** (`p1:lem:rectres`). Residue theorem on `R = [a, b] × [c, d]` with simple
poles: `S` finite in the interior, `S∂` finite in the open top and bottom edges, `G` continuous
on `R \ (S ∪ S∂)` and complex differentiable at every interior point outside `S`, with
residue `r p` at each `p ∈ S ∪ S∂` in the sense of `(eq:simplepole)`. Then
`PV ∮_{∂R} G = 2πi Σ_{p ∈ S} r_p + πi Σ_{p ∈ S∂} r_p`. -/
theorem rect_residue_simple_poles {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (S Sb : Finset ℂ) (hS : ∀ p ∈ S, p ∈ Ioo a b ×ℂ Ioo c d)
    (hSb : ∀ p ∈ Sb, p ∈ Ioo a b ×ℂ ({c, d} : Set ℝ))
    (G : ℂ → ℂ) (hcont : ContinuousOn G (Icc a b ×ℂ Icc c d \ (↑S ∪ ↑Sb)))
    (hdiff : ∀ w ∈ Ioo a b ×ℂ Ioo c d \ ↑S, DifferentiableAt ℂ G w)
    (r : ℂ → ℂ)
    (hres : ∀ p ∈ S ∪ Sb,
      HasSimplePoleResidueWithin G (Icc a b ×ℂ Icc c d \ (↑S ∪ ↑Sb)) p (r p)) :
    HasRectPV G a b c d ↑Sb
      (2 * π * I * ∑ p ∈ S, r p + π * I * ∑ p ∈ Sb, r p) := by
  classical
  set P := S ∪ Sb with hPdef
  have hPc : ((P : Finset ℂ) : Set ℂ) = ↑S ∪ ↑Sb := Finset.coe_union S Sb
  rw [← hPc] at hcont hres
  obtain ⟨H, hHc, hHeq, hHd⟩ := exists_removable_extension P r hcont hres
  -- positions of the poles
  have hSm : ∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d := fun p hp ↦ hS p hp
  have hSbm : ∀ p ∈ Sb, p.re ∈ Ioo a b ∧ (p.im = c ∨ p.im = d) := fun p hp ↦ by
    have := hSb p hp; simp only [mem_reProdIm, mem_insert_iff, mem_singleton_iff] at this
    exact this
  have hPre : ∀ p ∈ P, p.re ∈ Ioo a b := fun p hp ↦ by
    rcases Finset.mem_union.1 hp with h | h
    exacts [(hSm p h).1, (hSbm p h).1]
  have hdisj : Disjoint S Sb := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (hSm p h1).2; rcases (hSbm p h2).2 with h | h <;> rw [h] at this
    exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
  -- Cauchy for `H`
  have hH0 : rectBoundaryIntegral H a b c d = 0 :=
    rectBoundaryIntegral_eq_zero hab hcd (↑P) P.countable_toSet hHc fun w hw ↦
      hHd w hw.2 (hdiff w ⟨hw.1, fun h ↦ hw.2 (by rw [hPc]; exact Or.inl h)⟩)
  -- points of the punctured edges and of the vertical edges avoid `P`
  have hnotH : ∀ y, (y = c ∨ y = d) → ∀ ε, 0 < ε → ∀ x, x ∉ punctU (↑Sb) y ε →
      (x : ℂ) + y * I ∉ (P : Set ℂ) := by
    intro y hy ε hε x hx hP
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hP) with h | h
    · have := (hSm _ h).2; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, zero_add, add_zero] at this
      rcases hy with rfl | rfl
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    · exact ne_of_not_mem_punctU (Finset.mem_coe.2 h) hε hx rfl
  have hnotV : ∀ x, (x = a ∨ x = b) → ∀ t : ℝ, (x : ℂ) + t * I ∉ (P : Set ℂ) := by
    intro x hx t hP
    have := hPre _ (Finset.mem_coe.1 hP); simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero] at this
    rcases hx with rfl | rfl
    exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
  have hGHu : ∀ w, w ∉ (P : Set ℂ) → G w = H w + ∑ q ∈ P, r q * (1 / (w - q)) := by
    intro w hw; rw [hHeq w hw]
    have : ∑ q ∈ P, r q / (w - q) = ∑ q ∈ P, r q * (1 / (w - q)) :=
      Finset.sum_congr rfl fun q _ ↦ by ring
    rw [this]; ring
  have hRmem : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc c d → (x : ℂ) + y * I ∈ Icc a b ×ℂ Icc c d := by
    intro x y hx hy
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, hy⟩
  have hyI : ∀ y, (y = c ∨ y = d) → y ∈ Icc c d := by
    rintro y (rfl | rfl); exacts [⟨le_rfl, hcd.le⟩, ⟨hcd.le, le_rfl⟩]
  have hxI : ∀ x, (x = a ∨ x = b) → x ∈ Icc a b := by
    rintro x (rfl | rfl); exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩]
  -- decomposition of the punctured integral of `G`
  have hdec : ∀ ε, 0 < ε → rectBoundaryIntegralPunct G a b c d ↑Sb ε =
      rectBoundaryIntegralPunct H a b c d ↑Sb ε +
        ∑ q ∈ P, r q * rectBoundaryIntegralPunct (fun w ↦ 1 / (w - q)) a b c d ↑Sb ε := by
    intro ε hε
    have hor : ∀ y, (y = c ∨ y = d) →
        ∫ x in Ioc a b \ punctU (↑Sb) y ε, G (x + y * I) =
          (∫ x in Ioc a b \ punctU (↑Sb) y ε, H (x + y * I)) +
            ∑ q ∈ P, r q * ∫ x in Ioc a b \ punctU (↑Sb) y ε, 1 / ((x : ℂ) + y * I - q) := by
      intro y hy
      refine setIntegral_eq_add_sum (measurableSet_Ioc.diff (isOpen_punctU _ _ _).measurableSet)
        r (fun q (x : ℝ) ↦ 1 / ((x : ℂ) + y * I - q))
        (integrableOn_hor (isOpen_punctU _ _ _)
          (hHc.comp (by fun_prop) fun x hx ↦ hRmem x y hx.1 (hyI y hy)))
        (fun q hq ↦ integrableOn_hor (F := fun w ↦ 1 / (w - q)) (isOpen_punctU _ _ _)
          (continuousOn_inv_sub_hor fun x hx h0 ↦
            hnotH y hy ε hε x hx.2 (by rw [sub_eq_zero.1 h0]; exact hq)))
        fun x hx ↦ hGHu _ (hnotH y hy ε hε x hx.2)
    have ver : ∀ x, (x = a ∨ x = b) →
        ∫ t in c..d, G (x + t * I) =
          (∫ t in c..d, H (x + t * I)) + ∑ q ∈ P, r q * ∫ t in c..d, 1 / ((x : ℂ) + t * I - q) := by
      intro x hx
      simp only [intervalIntegral.integral_of_le hcd.le]
      refine setIntegral_eq_add_sum measurableSet_Ioc r (fun q (t : ℝ) ↦ 1 / ((x : ℂ) + t * I - q))
        ((hHc.comp (by fun_prop) fun t ht ↦ hRmem x t (hxI x hx) ht).integrableOn_compact
          isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (fun q hq ↦ ((continuousOn_inv_sub_ver fun t _ h0 ↦
            hnotV x hx t (by rw [sub_eq_zero.1 h0]; exact hq)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
        fun t _ ↦ hGHu _ (hnotV x hx t)
    have hc := hor c (Or.inl rfl); have hd := hor d (Or.inr rfl)
    have va := ver a (Or.inl rfl); have vb := ver b (Or.inr rfl)
    unfold punctU at hc hd
    unfold rectBoundaryIntegralPunct
    rw [hc, hd, va, vb]
    beta_reduce
    rw [Finset.sum_congr rfl fun q _ ↦ show r q * ((((∫ x in Ioc a b \ ⋃ p ∈ {p | p ∈ (↑Sb : Set ℂ)
        ∧ p.im = c}, Ioo (p.re - ε) (p.re + ε), 1 / ((x : ℂ) + c * I - q)) +
        I * ∫ y in c..d, 1 / ((b : ℂ) + y * I - q)) - ∫ x in Ioc a b \ ⋃ p ∈ {p | p ∈ (↑Sb : Set ℂ)
        ∧ p.im = d}, Ioo (p.re - ε) (p.re + ε), 1 / ((x : ℂ) + d * I - q)) -
        I * ∫ y in c..d, 1 / ((a : ℂ) + y * I - q)) =
        r q * (∫ x in Ioc a b \ ⋃ p ∈ {p | p ∈ (↑Sb : Set ℂ) ∧ p.im = c}, Ioo (p.re - ε) (p.re + ε),
          1 / ((x : ℂ) + c * I - q)) + I * (r q * ∫ y in c..d, 1 / ((b : ℂ) + y * I - q)) -
        r q * (∫ x in Ioc a b \ ⋃ p ∈ {p | p ∈ (↑Sb : Set ℂ) ∧ p.im = d}, Ioo (p.re - ε) (p.re + ε),
          1 / ((x : ℂ) + d * I - q)) - I * (r q * ∫ y in c..d, 1 / ((a : ℂ) + y * I - q))
        by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  -- the `H` part tends to `∮ H = 0`
  obtain ⟨KH0, hKH0⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hHc
  have tH : Tendsto (fun ε ↦ rectBoundaryIntegralPunct H a b c d ↑Sb ε) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_norm_sub_le (4 * max KH0 0 * Sb.card) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have := punct_diff_le (F := H) (a := a) (b := b) (c := c) (d := d) (Q := ∅) (T := Sb)
      (empty_subset _) hε.le (le_max_right _ _)
      (fun y hy ↦ by
        rw [punctU_empty, sdiff_empty]
        exact ((hHc.comp (by fun_prop) fun x hx ↦ hRmem x y hx (hyI y hy)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (fun y hy x hx ↦ (hKH0 _ (hRmem x y (Ioc_subset_Icc_self hx.1.1) (hyI y hy))).trans
        (le_max_left _ _))
    rw [punct_eq_of_empty H hab.le, hH0, zero_sub, norm_neg] at this
    rw [sub_zero]
    exact this.trans (le_of_eq (by ring))
  -- interior poles
  have tS : ∀ q ∈ S, Tendsto (fun ε ↦ rectBoundaryIntegralPunct (fun w ↦ 1 / (w - q))
      a b c d ↑Sb ε) (𝓝[>] 0) (𝓝 (2 * π * I)) := by
    intro q hq
    obtain ⟨hqx, hqy⟩ := hSm q hq
    have hm : 0 < min (q.im - c) (d - q.im) := lt_min (by linarith [hqy.1]) (by linarith [hqy.2])
    have hne : ∀ y, (y = c ∨ y = d) → ∀ x : ℝ,
        min (q.im - c) (d - q.im) ≤ ‖(x : ℂ) + y * I - q‖ := by
      intro y hy x
      refine le_trans ?_ (abs_im_le_norm _)
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      rcases hy with hy | hy <;> rw [hy]
      · rw [abs_sub_comm, abs_of_pos (by linarith [hqy.1])]; exact min_le_left _ _
      · rw [abs_of_pos (by linarith [hqy.2])]; exact min_le_right _ _
    refine tendsto_of_norm_sub_le (4 * (1 / min (q.im - c) (d - q.im)) * Sb.card) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have := punct_diff_le (F := fun w ↦ 1 / (w - q)) (a := a) (b := b) (c := c) (d := d)
      (Q := ∅) (T := Sb) (empty_subset _) hε.le (by positivity)
      (fun y hy ↦ by
        rw [punctU_empty, sdiff_empty]
        refine ((continuousOn_inv_sub_hor fun x _ h0 ↦ ?_).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
        have := hne y hy x; rw [h0, norm_zero] at this; linarith)
      (fun y hy x _ ↦ norm_one_div_le hm (hne y hy x))
    rw [punct_eq_of_empty _ hab.le, rect_integral_inv_sub_interior hqx hqy, norm_sub_rev] at this
    exact this.trans (le_of_eq (by ring))
  -- boundary poles
  have tSb : ∀ q ∈ Sb, Tendsto (fun ε ↦ rectBoundaryIntegralPunct (fun w ↦ 1 / (w - q))
      a b c d ↑Sb ε) (𝓝[>] 0) (𝓝 (π * I)) := by
    intro q hq
    obtain ⟨hqx, hqy⟩ := hSbm q hq
    have hcl : IsClosed (↑(Sb.erase q) : Set ℂ) := (Sb.erase q).finite_toSet.isClosed
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl q (by simp)
    have hsep : ∀ p ∈ Sb, p ≠ q → δ ≤ ‖p - q‖ := by
      intro p hp hpq
      by_contra h; push Not at h
      exact hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
        (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hpq, hp⟩))
    have hκ : 0 < min (δ / 2) (d - c) := lt_min (by positivity) (by linarith)
    have hε₁ : 0 < min (δ / 2) (min (q.re - a) (b - q.re)) :=
      lt_min (by positivity) (lt_min (by linarith [hqx.1]) (by linarith [hqx.2]))
    refine tendsto_of_norm_sub_le (4 * (1 / min (δ / 2) (d - c)) * Sb.card) ?_
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    have hεpos := hε.1
    have hεδ : ε < δ / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hne : ∀ y, (y = c ∨ y = d) → ∀ x ∉ punctU {q} y ε, (x : ℂ) + y * I - q ≠ 0 :=
      fun y _ x hx h0 ↦ ne_of_not_mem_punctU (mem_singleton q) hεpos hx (sub_eq_zero.1 h0)
    have hbd : ∀ y, (y = c ∨ y = d) → ∀ x ∈ (Ioc a b \ punctU {q} y ε) ∩ punctU (↑Sb) y ε,
        min (δ / 2) (d - c) ≤ ‖(x : ℂ) + y * I - q‖ := by
      rintro y hy x ⟨⟨_, hxq⟩, hxS⟩
      by_cases hyq : y = q.im
      · simp only [punctU, mem_iUnion, mem_ofPred_eq, exists_prop, Finset.mem_coe] at hxS
        obtain ⟨p, ⟨hp, hpy⟩, hxp⟩ := hxS
        have hpq : p ≠ q := by
          rintro rfl
          exact hxq (by
            simp only [punctU, mem_iUnion, mem_ofPred_eq, exists_prop, mem_singleton_iff]
            exact ⟨p, ⟨rfl, hpy⟩, hxp⟩)
        have h1 := hsep p hp hpq
        have h2 : ‖p - q‖ = |p.re - q.re| := by
          have : p - q = ((p.re - q.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hpy, hyq]
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans ?_ (abs_re_le_norm _)
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        have hk : min (δ / 2) (d - c) ≤ δ / 2 := min_le_left _ _
        rw [h2] at h1
        have h3 := abs_sub_abs_le_abs_sub (p.re - q.re) (x - q.re)
        have hxp' : |x - p.re| < ε := abs_sub_lt_iff.2 ⟨by linarith [hxp.2], by linarith [hxp.1]⟩
        have h4 : |p.re - q.re - (x - q.re)| = |x - p.re| := by
          rw [abs_sub_comm]; ring_nf
        linarith
      · refine le_trans ?_ (abs_im_le_norm _)
        simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        have hk : min (δ / 2) (d - c) ≤ d - c := min_le_right _ _
        rcases hy with hy | hy <;> rcases hqy with h | h
        · exact absurd (hy.trans h.symm) hyq
        · rw [hy, h, abs_sub_comm, abs_of_pos (sub_pos.2 hcd)]; exact hk
        · rw [hy, h, abs_of_pos (sub_pos.2 hcd)]; exact hk
        · exact absurd (hy.trans h.symm) hyq
    have := punct_diff_le (F := fun w ↦ 1 / (w - q)) (a := a) (b := b) (c := c) (d := d)
      (Q := {q}) (T := Sb) (singleton_subset_iff.2 (Finset.mem_coe.2 hq)) hεpos.le (by positivity)
      (fun y hy ↦ integrableOn_hor (F := fun w ↦ 1 / (w - q)) (isOpen_punctU _ _ _)
        (continuousOn_inv_sub_hor fun x hx ↦ hne y hy x hx.2))
      (fun y hy x hx ↦ norm_one_div_le hκ (hbd y hy x hx))
    rw [rect_integral_inv_sub hab hcd hqx hqy hεpos (lt_of_lt_of_le hε.2 (min_le_right _ _)),
      norm_sub_rev] at this
    exact this.trans (le_of_eq (by ring))
  -- assembly
  have tP : ∀ q ∈ P, Tendsto (fun ε ↦ r q * rectBoundaryIntegralPunct (fun w ↦ 1 / (w - q))
      a b c d ↑Sb ε) (𝓝[>] 0) (𝓝 (r q * (if q ∈ S then 2 * π * I else π * I))) := by
    intro q hq
    refine Tendsto.const_mul (r q) ?_
    split_ifs with h
    · exact tS q h
    · exact tSb q ((Finset.mem_union.1 hq).resolve_left h)
  have hlim := tH.add (tendsto_finsetSum P tP)
  have heqL : (0 : ℂ) + ∑ q ∈ P, r q * (if q ∈ S then 2 * π * I else π * I) =
      2 * π * I * ∑ p ∈ S, r p + π * I * ∑ p ∈ Sb, r p := by
    rw [zero_add, hPdef, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun q hq ↦ by rw [ite_eq_left hq]; ring
    · exact Finset.sum_congr rfl fun q hq ↦ by
        rw [ite_eq_right (Finset.disjoint_right.1 hdisj hq)]; ring
  rw [heqL] at hlim
  unfold HasRectPV
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hdec ε hε).symm

/-- Lemma 2.2.7, case `S∂ = ∅`: the left side is the ordinary boundary integral
`(eq:rectint)`. -/
theorem rect_residue_simple_poles_interior {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (S : Finset ℂ) (hS : ∀ p ∈ S, p ∈ Ioo a b ×ℂ Ioo c d)
    (G : ℂ → ℂ) (hcont : ContinuousOn G (Icc a b ×ℂ Icc c d \ ↑S))
    (hdiff : ∀ w ∈ Ioo a b ×ℂ Ioo c d \ ↑S, DifferentiableAt ℂ G w)
    (r : ℂ → ℂ)
    (hres : ∀ p ∈ S, HasSimplePoleResidueWithin G (Icc a b ×ℂ Icc c d \ ↑S) p (r p)) :
    rectBoundaryIntegral G a b c d = 2 * π * I * ∑ p ∈ S, r p := by
  obtain ⟨H, hHc, hHeq, hHd⟩ := exists_removable_extension S r hcont hres
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable H
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) (↑S) S.countable_toSet
    (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, uIcc_of_le hab.le, uIcc_of_le hcd.le]
      exact hHc)
    (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left hcd.le, max_eq_right hcd.le]
      intro w hw
      exact hHd w hw.2 (hdiff w hw))
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcauchy
  -- boundary points avoid the poles
  have hnot : ∀ x y : ℝ, (y = c ∨ y = d ∨ x = a ∨ x = b) → (x : ℂ) + y * I ∉ (S : Set ℂ) := by
    intro x y hxy hS'
    have := (hS _ hS'); simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, mem_Ioo] at this
    rcases hxy with h | h | h | h <;> (subst h; linarith [this.1.1, this.1.2, this.2.1, this.2.2])
  have hR : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc c d → (y = c ∨ y = d ∨ x = a ∨ x = b) →
      (x : ℂ) + y * I ∈ Icc a b ×ℂ Icc c d \ ↑S := by
    intro x y hx hy hxy
    refine ⟨?_, hnot x y hxy⟩
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, hy⟩
  have hqne : ∀ q ∈ S, ∀ x y : ℝ, (y = c ∨ y = d ∨ x = a ∨ x = b) → (x : ℂ) + y * I - q ≠ 0 :=
    fun q hq x y hxy h0 ↦ hnot x y hxy (by rw [sub_eq_zero.1 h0]; exact hq)
  have hpt : ∀ x y : ℝ, (y = c ∨ y = d ∨ x = a ∨ x = b) →
      H ((x : ℂ) + y * I) = G ((x : ℂ) + y * I) - ∑ q ∈ S, r q * (1 / ((x : ℂ) + y * I - q)) := by
    intro x y hxy
    rw [hHeq _ (hnot x y hxy)]; congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  -- the four edges
  have eB := edge_integral_sub_sum (h := fun x : ℝ ↦ H ((x : ℂ) + c * I))
    (g := fun x : ℝ ↦ G ((x : ℂ) + c * I)) (P := S) r
    (u := fun q (x : ℝ) ↦ 1 / ((x : ℂ) + c * I - q)) (a := a) (b := b)
    (hcont.comp (by fun_prop) fun x hx ↦ hR x c (by rwa [uIcc_of_le hab.le] at hx)
      ⟨le_rfl, hcd.le⟩ (Or.inl rfl))
    (fun q hq ↦ continuousOn_inv_sub_hor fun x _ ↦ hqne q hq x c (Or.inl rfl))
    (fun x _ ↦ hpt x c (Or.inl rfl))
  have eT := edge_integral_sub_sum (h := fun x : ℝ ↦ H ((x : ℂ) + d * I))
    (g := fun x : ℝ ↦ G ((x : ℂ) + d * I)) (P := S) r
    (u := fun q (x : ℝ) ↦ 1 / ((x : ℂ) + d * I - q)) (a := a) (b := b)
    (hcont.comp (by fun_prop) fun x hx ↦ hR x d (by rwa [uIcc_of_le hab.le] at hx)
      ⟨hcd.le, le_rfl⟩ (Or.inr (Or.inl rfl)))
    (fun q hq ↦ continuousOn_inv_sub_hor fun x _ ↦ hqne q hq x d (Or.inr (Or.inl rfl)))
    (fun x _ ↦ hpt x d (Or.inr (Or.inl rfl)))
  have eR := edge_integral_sub_sum (h := fun t : ℝ ↦ H ((b : ℂ) + t * I))
    (g := fun t : ℝ ↦ G ((b : ℂ) + t * I)) (P := S) r
    (u := fun q (t : ℝ) ↦ 1 / ((b : ℂ) + t * I - q)) (a := c) (b := d)
    (hcont.comp (by fun_prop) fun t ht ↦ hR b t ⟨hab.le, le_rfl⟩
      (by rwa [uIcc_of_le hcd.le] at ht) (Or.inr (Or.inr (Or.inr rfl))))
    (fun q hq ↦ continuousOn_inv_sub_ver fun t _ ↦ hqne q hq b t (Or.inr (Or.inr (Or.inr rfl))))
    (fun t _ ↦ hpt b t (Or.inr (Or.inr (Or.inr rfl))))
  have eL := edge_integral_sub_sum (h := fun t : ℝ ↦ H ((a : ℂ) + t * I))
    (g := fun t : ℝ ↦ G ((a : ℂ) + t * I)) (P := S) r
    (u := fun q (t : ℝ) ↦ 1 / ((a : ℂ) + t * I - q)) (a := c) (b := d)
    (hcont.comp (by fun_prop) fun t ht ↦ hR a t ⟨le_rfl, hab.le⟩
      (by rwa [uIcc_of_le hcd.le] at ht) (Or.inr (Or.inr (Or.inl rfl))))
    (fun q hq ↦ continuousOn_inv_sub_ver fun t _ ↦ hqne q hq a t (Or.inr (Or.inr (Or.inl rfl))))
    (fun t _ ↦ hpt a t (Or.inr (Or.inr (Or.inl rfl))))
  -- each pole contributes `2πi r_q`
  have hpole : ∀ q ∈ S, rectBoundaryIntegral (fun w ↦ 1 / (w - q)) a b c d = 2 * π * I := by
    intro q hq
    have := hS q hq
    exact rect_integral_inv_sub_interior this.1 this.2
  have hsumq : (∑ q ∈ S, r q * ∫ x in a..b, 1 / ((x : ℂ) + c * I - q)) +
      I * (∑ q ∈ S, r q * ∫ t in c..d, 1 / ((b : ℂ) + t * I - q)) -
      (∑ q ∈ S, r q * ∫ x in a..b, 1 / ((x : ℂ) + d * I - q)) -
      I * (∑ q ∈ S, r q * ∫ t in c..d, 1 / ((a : ℂ) + t * I - q)) =
      2 * π * I * ∑ p ∈ S, r p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have := hpole q hq
    unfold rectBoundaryIntegral at this
    simp only [] at this
    linear_combination r q * this
  unfold rectBoundaryIntegral
  linear_combination hcauchy - eB + eT - I * eR + I * eL + hsumq

/-- Lemma 2.2.7, supplement: if `N`, `D` are holomorphic near `p`, `D p = 0`, `D' p ≠ 0` and
`G = N / D` near `p`, then `(eq:simplepole)` holds with `r_p = N(p) / D'(p)`. -/
theorem hasSimplePoleResidue_div {N D G : ℂ → ℂ} {p : ℂ}
    (hN : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ N w) (hD : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ D w)
    (hDp : D p = 0) (hD' : deriv D p ≠ 0) (hG : ∀ᶠ w in 𝓝[≠] p, G w = N w / D w) :
    HasSimplePoleResidueWithin G {p}ᶜ p (N p / deriv D p) := by
  exact hasSimplePoleResidue_div_aux hN hD hDp hD' hG

/-! ## Rows 2.2.9–2.2.12 (`p1:prop:h1`–`p1:prop:h4`) -/

/-- Equation (E1) of Proposition 2.2.11: `f(z) + f(z + 1) = (2/√(-iτ)) e^{πi(z + 1/2)²/τ}`. -/
def MordellE1 (f : ℂ → ℂ) (τ : ℂ) : Prop :=
  ∀ z : ℂ, f z + f (z + 1) = 2 / sqrtBranch (-I * τ) * cexp (π * I * (z + 1 / 2) ^ 2 / τ)

/-- Equation (E2) of Proposition 2.2.11: `f(z) + e^{-2πiz - πiτ} f(z + τ) = 2e^{-πiz - πiτ/4}`. -/
def MordellE2 (f : ℂ → ℂ) (τ : ℂ) : Prop :=
  ∀ z : ℂ, f z + cexp (-2 * π * I * z - π * I * τ) * f (z + τ) =
    2 * cexp (-π * I * z - π * I * τ / 4)

/-- The integrands of `h(z)` and `h(z + 1)` add up to a shifted Gaussian. -/
private lemma mordellIntegrand_add_add_one (z τ : ℂ) (x : ℝ) :
    mordellIntegrand z τ x + mordellIntegrand (z + 1) τ x =
      2 * cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * (z + 1 / 2) * x) := by
  unfold mordellIntegrand
  have hc : Complex.cosh (π * (x : ℂ)) ≠ 0 := by
    have : Complex.cosh (π * (x : ℂ)) = (Real.cosh (π * x) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast (Real.cosh_pos _).ne'
  set A := π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x
  have e1 : π * I * τ * (x : ℂ) ^ 2 - 2 * π * (z + 1) * x = A + (-(π * x) + -(π * x)) := by ring
  have e2 : π * I * τ * (x : ℂ) ^ 2 - 2 * π * (z + 1 / 2) * x = A + -(π * x) := by ring
  have hcosh : Complex.cosh (π * (x : ℂ)) = (cexp (π * x) + cexp (-(π * x))) / 2 := by
    rw [← Complex.two_cosh]; ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_add, ← add_div,
    div_eq_iff hc, hcosh]
  have : cexp (π * x) * cexp (-(π * x)) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (-cexp A) * this

/-- **Proposition 2.2.9** (`p1:prop:h1`, Zwegers 1.2(1)). For `z ∈ ℂ`, `τ ∈ ℍ`,
`h(z) + h(z + 1) = (2/√(-iτ)) e^{πi(z + 1/2)²/τ}`. -/
theorem mordellH_add_one (z τ : ℂ) (hτ : 0 < τ.im) :
    mordellH z τ + mordellH (z + 1) τ =
      2 / sqrtBranch (-I * τ) * cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
  unfold mordellH
  rw [← integral_add (mordellH_integrable z τ hτ) (mordellH_integrable (z + 1) τ hτ)]
  simp_rw [mordellIntegrand_add_add_one, integral_const_mul, gaussian_shifted τ _ hτ]
  ring

private lemma cosh_pi_ne_zero_strip {w : ℂ} (h0 : 0 ≤ w.im) (h1 : w.im ≤ 1) (hw : w ≠ I / 2) :
    Complex.cosh (π * w) ≠ 0 := by
  intro h
  obtain ⟨n, rfl⟩ := (cosh_pi_zeros w).1 h
  simp only [mul_im, I_re, add_re, intCast_re, one_div, inv_re, re_ofNat, normSq_ofNat,
    div_self_mul_self', zero_mul, I_im, add_im, intCast_im, inv_im, im_ofNat, neg_zero,
    zero_div, add_zero, one_mul, zero_add] at h0 h1
  have hn : n = 0 := by
    have a : (-1 : ℝ) < n := by linarith
    have b : (n : ℝ) < 1 := by linarith
    have a' : -1 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  apply hw; subst hn; push_cast; ring

/-- Step 1 of Proposition 2.2.10: the integrand on `ℝ + i`. -/
private lemma mordellIntegrand_add_I (z τ : ℂ) (x : ℝ) :
    mordellIntegrand z τ ((x : ℂ) + I) =
      -(cexp (-2 * π * I * z - π * I * τ) * mordellIntegrand (z + τ) τ x) := by
  unfold mordellIntegrand
  have hc : Complex.cosh (π * ((x : ℂ) + I)) = -Complex.cosh (π * x) := by
    rw [mul_add, Complex.cosh_add, show (π : ℂ) * I = (π : ℂ) * I from rfl,
      Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    push_cast; ring
  have he : π * I * τ * ((x : ℂ) + I) ^ 2 - 2 * π * z * ((x : ℂ) + I) =
      (-2 * π * I * z - π * I * τ) + (π * I * τ * (x : ℂ) ^ 2 - 2 * π * (z + τ) * x) := by
    linear_combination (2 * π * τ * x + π * I * τ) * I_sq
  rw [hc, he, Complex.exp_add]
  ring

private lemma one_le_norm_cosh_vert {σ s : ℝ} (hσ : 1 ≤ |σ|) :
    1 ≤ ‖Complex.cosh (π * ((σ : ℂ) + s * I))‖ := by
  set w := π * ((σ : ℂ) + s * I)
  have hre : w.re = π * σ := by simp [w]
  have h2 : 2 * Complex.cosh w = cexp w + cexp (-w) := Complex.two_cosh w
  have hn1 : ‖cexp w‖ = Real.exp (π * σ) := by rw [Complex.norm_exp, hre]
  have hn2 : ‖cexp (-w)‖ = Real.exp (-(π * σ)) := by rw [Complex.norm_exp, neg_re, hre]
  have hπ : 3 ≤ π * |σ| := by nlinarith [Real.pi_gt_three]
  have hbig : 3 ≤ Real.exp (π * |σ|) := by
    linarith [Real.add_one_le_exp (π * |σ|), Real.pi_gt_three]
  have hsmall : Real.exp (-(π * |σ|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have key : 2 ≤ ‖2 * Complex.cosh w‖ := by
    rw [h2]
    rcases le_total 0 σ with hs | hs
    · rw [abs_of_nonneg hs] at hbig hsmall
      have := norm_sub_norm_le (cexp w) (-cexp (-w))
      rw [norm_neg, sub_neg_eq_add, hn1, hn2] at this
      linarith
    · rw [abs_of_nonpos hs, show -(π * -σ) = π * σ by ring] at hsmall
      rw [abs_of_nonpos hs] at hbig
      have := norm_sub_norm_le (cexp (-w)) (-cexp w)
      rw [norm_neg, sub_neg_eq_add, add_comm, hn1, hn2] at this
      have e : -(π * σ) = π * -σ := by ring
      rw [e] at this; linarith
  rw [norm_mul, Complex.norm_two] at key
  linarith

/-- Bound on the vertical sides `Re x = ±T` (proof of Proposition 2.2.10, Step 2). -/
private lemma norm_mordellIntegrand_vert_le (z τ : ℂ) (hτ : 0 < τ.im) {T σ s : ℝ} (hT : 1 ≤ T)
    (hσ : |σ| = T) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖mordellIntegrand z τ ((σ : ℂ) + s * I)‖ ≤ Real.exp (-(π * τ.im) * T ^ 2 +
      2 * π * (|τ.re| + |z.re|) * T + (π * τ.im + 2 * π * |z.im|)) := by
  unfold mordellIntegrand
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) (one_le_norm_cosh_vert (by rw [hσ]; exact hT))).trans ?_
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (π * I * τ * ((σ : ℂ) + s * I) ^ 2 - 2 * π * z * ((σ : ℂ) + s * I)).re =
      -(π * τ.im) * (σ ^ 2 - s ^ 2) - 2 * π * (τ.re * σ * s) - 2 * π * (z.re * σ) +
        2 * π * (z.im * s) := by
    simp [sq]; ring
  rw [hre]
  have hσ2 : σ ^ 2 = T ^ 2 := by rw [← sq_abs, hσ]
  have h1 : -(τ.re * σ * s) ≤ |τ.re| * T := by
    have := neg_abs_le (τ.re * σ * s)
    rw [abs_mul, abs_mul, hσ, abs_of_nonneg hs0] at this
    nlinarith [abs_nonneg τ.re, mul_nonneg (abs_nonneg τ.re) (by linarith : (0:ℝ) ≤ T)]
  have h2 : -(z.re * σ) ≤ |z.re| * T := by
    have := neg_abs_le (z.re * σ); rw [abs_mul, hσ] at this; linarith
  have h3 : z.im * s ≤ |z.im| := by
    have := le_abs_self (z.im * s)
    rw [abs_mul, abs_of_nonneg hs0] at this
    nlinarith [abs_nonneg z.im]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h4 : τ.im * s ^ 2 ≤ τ.im := by nlinarith [mul_le_mul_of_nonneg_left hs2 hτ.le]
  have hπ := Real.pi_pos
  rw [hσ2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le, mul_le_mul_of_nonneg_left h2 hπ.le,
    mul_le_mul_of_nonneg_left h3 hπ.le, mul_le_mul_of_nonneg_left h4 hπ.le]

private lemma tendsto_exp_neg_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.exp (-a * T ^ 2 + b * T + c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ a * T + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun T : ℝ ↦ T * (a * T + -b) + -c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀ h1)
  have h3 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
  refine h3.congr fun T ↦ ?_
  simp only [Function.comp_apply]
  congr 1; ring

private lemma tendsto_vert_integral_zero (z τ : ℂ) (hτ : 0 < τ.im) (f : ℝ → ℝ)
    (hf : ∀ T, |f T| = |T|) :
    Tendsto (fun T : ℝ ↦ ∫ y in (0 : ℝ)..1, mordellIntegrand z τ ((f T : ℂ) + y * I)) atTop
      (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_exp_neg_quadratic (by positivity : 0 < π * τ.im) (2 * π * (|τ.re| + |z.re|))
      (π * τ.im + 2 * π * |z.im|))
  filter_upwards [eventually_ge_atTop 1] with T hT
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ mordellIntegrand z τ ((f T : ℂ) + y * I)) fun y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hy
      exact norm_mordellIntegrand_vert_le z τ hτ hT (by rw [hf, abs_of_nonneg (by linarith)])
        hy.1.le hy.2
  simpa using this

/-- **Proposition 2.2.10** (`p1:prop:h2`, Zwegers 1.2(2)). For `z ∈ ℂ`, `τ ∈ ℍ`,
`h(z) + e^{-2πiz - πiτ} h(z + τ) = 2e^{-πiz - πiτ/4}`. -/
theorem mordellH_add_tau (z τ : ℂ) (hτ : 0 < τ.im) :
    mordellH z τ + cexp (-2 * π * I * z - π * I * τ) * mordellH (z + τ) τ =
      2 * cexp (-π * I * z - π * I * τ / 4) := by
  set c := cexp (-2 * π * I * z - π * I * τ) with hc
  -- the residue theorem on `[-T, T] × [0, 1]`
  have hrect : ∀ T : ℝ, 0 < T → rectBoundaryIntegral (mordellIntegrand z τ) (-T) T 0 1 =
      2 * cexp (-π * I * z - π * I * τ / 4) := by
    intro T hT
    have hne : ∀ w ∈ Icc (-T) T ×ℂ Icc (0 : ℝ) 1 \ ↑({I / 2} : Finset ℂ),
        Complex.cosh (π * w) ≠ 0 := by
      intro w hw
      have hw1 := hw.1
      simp only [mem_reProdIm, mem_Icc] at hw1
      exact cosh_pi_ne_zero_strip hw1.2.1 hw1.2.2 (by simpa using hw.2)
    have h := rect_residue_simple_poles_interior (a := -T) (b := T) (c := 0) (d := 1)
      (by linarith) one_pos {I / 2}
      (by
        intro p hp
        rw [Finset.mem_singleton.1 hp]
        simp only [mem_reProdIm, mem_Ioo]
        norm_num
        exact hT)
      (mordellIntegrand z τ)
      (fun w hw ↦ by
        have := hne w hw
        have hc : ContinuousAt (fun x ↦ cexp (π * I * τ * x ^ 2 - 2 * π * z * x) /
            Complex.cosh (π * x)) w := by fun_prop (disch := exact this)
        exact hc.continuousWithinAt)
      (fun w hw ↦ by
        have := hne w ⟨⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩, hw.2⟩
        show DifferentiableAt ℂ (fun x ↦ cexp (π * I * τ * x ^ 2 - 2 * π * z * x) /
            Complex.cosh (π * x)) w
        fun_prop (disch := exact this))
      (fun _ ↦ cexp (-π * I * τ / 4 - π * I * z) / (π * I))
      (fun p hp ↦ by
        rw [Finset.mem_singleton.1 hp]
        obtain ⟨L, hL⟩ := residue_mordell_integrand z τ hτ
        exact ⟨L, hL.mono_left (nhdsWithin_mono _ fun w hw ↦ by simpa using hw.2)⟩)
    rw [h, Finset.sum_singleton]
    exact two_pi_I_mul_residue_mordell z τ
  -- the horizontal sides
  have htop : ∀ T : ℝ, ∫ x in -T..T, mordellIntegrand z τ ((x : ℂ) + ((1 : ℝ) : ℂ) * I) =
      -(c * ∫ x in -T..T, mordellIntegrand (z + τ) τ x) := by
    intro T
    simp only [ofReal_one, one_mul, mordellIntegrand_add_I]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hbot : ∀ T : ℝ, ∫ x in -T..T, mordellIntegrand z τ ((x : ℂ) + ((0 : ℝ) : ℂ) * I) =
      ∫ x in -T..T, mordellIntegrand z τ x := by
    intro T; simp
  have hA := intervalIntegral_tendsto_integral (mordellH_integrable z τ hτ)
    tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral (mordellH_integrable (z + τ) τ hτ)
    tendsto_neg_atTop_atBot tendsto_id
  have hVp := tendsto_vert_integral_zero z τ hτ id fun T ↦ rfl
  have hVm := tendsto_vert_integral_zero z τ hτ (fun T ↦ -T) fun T ↦ abs_neg T
  have hlim : Tendsto (fun T : ℝ ↦ rectBoundaryIntegral (mordellIntegrand z τ) (-T) T 0 1) atTop
      (𝓝 (mordellH z τ + c * mordellH (z + τ) τ)) := by
    have := ((hA.add (hVp.const_mul I)).add (hB.const_mul c)).sub (hVm.const_mul I)
    simp only [mul_zero, add_zero, sub_zero] at this
    refine this.congr fun T ↦ ?_
    unfold rectBoundaryIntegral
    rw [hbot, htop]
    simp only [id]
    ring
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_gt_atTop 0] with T hT; exact (hrect T hT).symm))

/-- A function invariant under `+ a` is invariant under `+ n a`, `n ∈ ℤ`. -/
private lemma invariant_zsmul {q : ℂ → ℝ} {a : ℂ} (h : ∀ z, q (z + a) = q z) (n : ℤ) (z : ℂ) :
    q (z + n * a) = q z := by
  induction n using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    have e : z + (((k : ℤ) + 1 : ℤ) : ℂ) * a = (z + ((k : ℤ) : ℂ) * a) + a := by push_cast; ring
    rw [e, h, ih]
  | pred k ih =>
    have e : z + (((-(k : ℤ) - 1 : ℤ)) : ℂ) * a + a = z + ((-(k : ℤ) : ℤ) : ℂ) * a := by
      push_cast; ring
    rw [← h, e, ih]

/-- Every `z` is `w + n + mτ` with `w` in the closed fundamental parallelogram. -/
private lemma exists_fundamental (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    ∃ m n : ℤ, ∃ s t : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      z = (s * τ + t) + n * 1 + m * τ := by
  set m := ⌊z.im / τ.im⌋
  set s := z.im / τ.im - m
  set n := ⌊(z - m * τ).re - s * τ.re⌋
  set t := (z - m * τ).re - s * τ.re - n
  refine ⟨m, n, s, t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, sub_zero, zero_mul,
      mul_one, sub_re, t]
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul, add_zero,
      mul_one, s]
    field_simp
    ring

/-- **Proposition 2.2.11** (`p1:prop:h3`, Zwegers 1.2(3)). For `τ ∈ ℍ`, `z ↦ h(z; τ)` is the
unique entire function satisfying (E1) and (E2). -/
theorem mordellH_unique (τ : ℂ) (hτ : 0 < τ.im) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h1 : MordellE1 f τ) (h2 : MordellE2 f τ) :
    f = fun z ↦ mordellH z τ := by
  set g : ℂ → ℂ := fun z ↦ f z - mordellH z τ with hg
  have hgd : Differentiable ℂ g := hf.sub (mordellH_differentiable_z τ hτ)
  have g1 : ∀ z, g (z + 1) = -g z := by
    intro z
    have a := h1 z; have b := mordellH_add_one z τ hτ
    simp only [g]; linear_combination a - b
  have g2 : ∀ z, g z = -(cexp (-2 * π * I * z - π * I * τ) * g (z + τ)) := by
    intro z
    have a := h2 z; have b := mordellH_add_tau z τ hτ
    simp only [g]; linear_combination a - b
  set y := τ.im
  set q : ℂ → ℝ := fun z ↦ ‖g z‖ * Real.exp (π * z.im ^ 2 / y) with hq
  have q1 : ∀ z, q (z + 1) = q z := by
    intro z; simp only [q, g1, norm_neg, add_im, one_im, add_zero]
  have q2 : ∀ z, q (z + τ) = q z := by
    intro z
    simp only [q]
    rw [g2 z, norm_neg, norm_mul, Complex.norm_exp]
    have hre : (-2 * π * I * z - π * I * τ).re = 2 * π * z.im + π * y := by
      simp [y]
    rw [hre, mul_comm (Real.exp _) (‖g (z + τ)‖), mul_assoc, ← Real.exp_add, add_im]
    congr 2
    field_simp
    simp only [y]; ring
  -- `q` is bounded by its maximum on the fundamental parallelogram
  set K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * τ + p.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hqc : Continuous q := by
    have := hgd.continuous
    simp only [q]; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hqc.continuousOn
  have hbd : ∀ z, ‖g z‖ ≤ M := by
    intro z
    obtain ⟨m, n, s, t, hs, ht, hz⟩ := exists_fundamental τ hτ z
    have hwK : (s : ℂ) * τ + t ∈ K := ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    have hqz : q z = q ((s : ℂ) * τ + t) := by
      rw [hz, invariant_zsmul q2 m, invariant_zsmul q1 n]
    have := hM _ hwK
    rw [Real.norm_eq_abs, ← hqz, abs_of_nonneg (by positivity)] at this
    refine le_trans ?_ this
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  -- Liouville
  have hconst : ∀ z, g z = g 0 := fun z ↦
    hgd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M, by
      rintro _ ⟨w, rfl⟩; exact hbd w⟩) z 0
  have h0 : g 0 = 0 := by
    have := g1 0; rw [zero_add, hconst 1] at this
    linear_combination this / 2
  funext z
  have := hconst z; rw [h0] at this
  simp only [g] at this
  exact sub_eq_zero.1 this

/-- **Proposition 2.2.12** (`p1:prop:h4`, Zwegers 1.2(4)). `h(-z; τ) = h(z; τ)`. -/
theorem mordellH_even (z τ : ℂ) (hτ : 0 < τ.im) : mordellH (-z) τ = mordellH z τ := by
  unfold mordellH
  calc ∫ x : ℝ, mordellIntegrand (-z) τ x
      = ∫ x : ℝ, mordellIntegrand z τ ((-x : ℝ) : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        unfold mordellIntegrand
        rw [Complex.ofReal_neg, show (π : ℂ) * -(x : ℂ) = -(π * x) by ring, Complex.cosh_neg]
        congr 2; ring
    _ = ∫ x : ℝ, mordellIntegrand z τ x :=
        integral_neg_eq_self (fun x : ℝ ↦ mordellIntegrand z τ x) volume

/-! ## Rows 2.2.13–2.2.15 (`p1:def:fourier`, `p1:lem:fourier-sech`, `p1:lem:fourier-gauss`) -/

/-- **Definition 2.2.13** (`p1:def:fourier`). `(𝓕 f)(z) = ∫_ℝ f(x) e^{+2πizx} dx`, for complex
`z`. Note the plus sign (Mathlib's Fourier integral uses `e^{-2πixξ}`). -/
noncomputable def fourierPlus (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * cexp (2 * π * I * z * x)

/-- `cosh π(w + i) = -cosh πw`. -/
private lemma cosh_pi_add_I (w : ℂ) : Complex.cosh (π * (w + I)) = -Complex.cosh (π * w) := by
  rw [mul_add, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
  push_cast; ring

/-- `e^{π|σ|} - 1 ≤ 2|cosh π(σ + is)|`. -/
private lemma exp_sub_one_le_two_norm_cosh (σ s : ℝ) :
    Real.exp (π * |σ|) - 1 ≤ 2 * ‖Complex.cosh (π * ((σ : ℂ) + s * I))‖ := by
  set w := π * ((σ : ℂ) + s * I)
  have hre : w.re = π * σ := by simp [w]
  have h2 : 2 * Complex.cosh w = cexp w + cexp (-w) := Complex.two_cosh w
  have hn1 : ‖cexp w‖ = Real.exp (π * σ) := by rw [Complex.norm_exp, hre]
  have hn2 : ‖cexp (-w)‖ = Real.exp (-(π * σ)) := by rw [Complex.norm_exp, neg_re, hre]
  have hsmall : Real.exp (-(π * |σ|)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, abs_nonneg σ])
  have key : Real.exp (π * |σ|) - 1 ≤ ‖2 * Complex.cosh w‖ := by
    rw [h2]
    rcases le_total 0 σ with hs | hs
    · rw [abs_of_nonneg hs] at hsmall ⊢
      have := norm_sub_norm_le (cexp w) (-cexp (-w))
      rw [norm_neg, sub_neg_eq_add, hn1, hn2] at this
      linarith
    · rw [abs_of_nonpos hs, show -(π * -σ) = π * σ by ring] at hsmall
      rw [abs_of_nonpos hs]
      have := norm_sub_norm_le (cexp (-w)) (-cexp w)
      rw [norm_neg, sub_neg_eq_add, add_comm, hn1, hn2] at this
      rw [show π * -σ = -(π * σ) by ring]; linarith
  rwa [norm_mul, Complex.norm_two] at key

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) := by
  have hI : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha).congr_fun
      (fun x hx ↦ by simp only [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  have hIc : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ici (-0)) := by
    rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hI
  have hL : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Iic 0) := by
    simpa only [abs_neg] using hIc.comp_neg_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hL.union hI

/-- Bound for the kernel `e^{2πizx} / cosh πx` on the real line. -/
private lemma norm_sech_kernel_le (z : ℂ) (x : ℝ) :
    ‖cexp (2 * π * I * z * x) / Complex.cosh (π * x)‖ ≤
      2 * Real.exp (-(π - 2 * π * |z.im|) * |x|) := by
  have hc : Complex.cosh (π * (x : ℂ)) = (Real.cosh (π * x) : ℂ) := by push_cast; rfl
  have hcosh : Real.exp (π * |x|) / 2 ≤ Real.cosh (π * x) := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(π * x))]
    · rw [abs_of_nonpos hx, show π * -x = -(π * x) by ring]; linarith [Real.exp_pos (π * x)]
  have hnum : ‖cexp (2 * π * I * z * x)‖ ≤ Real.exp (2 * π * |z.im| * |x|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (2 * π * I * z * x).re = -(2 * π * (z.im * x)) := by simp; ring
    rw [this]
    have := neg_abs_le (z.im * x); rw [abs_mul] at this
    nlinarith [Real.pi_pos]
  rw [norm_div, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _),
    div_le_iff₀ (Real.cosh_pos _)]
  calc ‖cexp (2 * π * I * z * x)‖ ≤ Real.exp (2 * π * |z.im| * |x|) := hnum
    _ = 2 * Real.exp (-(π - 2 * π * |z.im|) * |x|) * (Real.exp (π * |x|) / 2) := by
        have e : Real.exp (2 * π * |z.im| * |x|) =
            Real.exp (-(π - 2 * π * |z.im|) * |x|) * Real.exp (π * |x|) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]; ring
    _ ≤ 2 * Real.exp (-(π - 2 * π * |z.im|) * |x|) * Real.cosh (π * x) :=
        mul_le_mul_of_nonneg_left hcosh (by positivity)

/-- Bound for the kernel on the vertical sides `Re x = ±T`. -/
private lemma norm_sech_kernel_vert_le (z : ℂ) {T σ s : ℝ} (hT : 1 ≤ T) (hσ : |σ| = T)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖cexp (2 * π * I * z * ((σ : ℂ) + s * I)) / Complex.cosh (π * ((σ : ℂ) + s * I))‖ ≤
      4 * Real.exp (2 * π * |z.re| + (2 * π * |z.im| - π) * T) := by
  have hcosh := exp_sub_one_le_two_norm_cosh σ s
  rw [hσ] at hcosh
  have hbig : 2 ≤ Real.exp (π * T) := by
    linarith [Real.add_one_le_exp (π * T), Real.pi_gt_three, (by nlinarith [Real.pi_gt_three] :
      3 ≤ π * T)]
  have hden : Real.exp (π * T) / 4 ≤ ‖Complex.cosh (π * ((σ : ℂ) + s * I))‖ := by linarith
  have hnum : ‖cexp (2 * π * I * z * ((σ : ℂ) + s * I))‖ ≤
      Real.exp (2 * π * |z.im| * T + 2 * π * |z.re|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (2 * π * I * z * ((σ : ℂ) + s * I)).re = -(2 * π * (z.im * σ)) - 2 * π * (z.re * s) := by
      simp; ring
    rw [this]
    have h1 := neg_abs_le (z.im * σ); rw [abs_mul, hσ] at h1
    have h2 : -(z.re * s) ≤ |z.re| := by
      have := neg_abs_le (z.re * s); rw [abs_mul, abs_of_nonneg hs0] at this
      nlinarith [abs_nonneg z.re]
    nlinarith [Real.pi_pos]
  have hpos : 0 < Real.exp (π * T) / 4 := by positivity
  rw [norm_div, div_le_iff₀ (hpos.trans_le hden)]
  calc _ ≤ Real.exp (2 * π * |z.im| * T + 2 * π * |z.re|) := hnum
    _ = 4 * Real.exp (2 * π * |z.re| + (2 * π * |z.im| - π) * T) * (Real.exp (π * T) / 4) := by
        have e : Real.exp (2 * π * |z.im| * T + 2 * π * |z.re|) =
            Real.exp (2 * π * |z.re| + (2 * π * |z.im| - π) * T) * Real.exp (π * T) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private lemma integrable_sech_kernel (z : ℂ) (hz : |z.im| < 1 / 2) :
    Integrable (fun x : ℝ ↦ cexp (2 * π * I * z * x) / Complex.cosh (π * x)) := by
  have ha : 0 < π - 2 * π * |z.im| := by nlinarith [Real.pi_pos]
  refine ((integrable_exp_neg_mul_abs ha).const_mul 2).mono' ?_
    (Eventually.of_forall fun x ↦ norm_sech_kernel_le z x)
  have : Continuous (fun x : ℝ ↦ cexp (2 * π * I * z * x) / Complex.cosh (π * x)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ cexp (2 * π * I * z * x)).div (by fun_prop)
      cosh_pi_ne_zero
  exact this.aestronglyMeasurable

private lemma tendsto_vert_sech_zero (z : ℂ) (hz : |z.im| < 1 / 2) (f : ℝ → ℝ)
    (hf : ∀ T, |f T| = |T|) :
    Tendsto (fun T : ℝ ↦ ∫ y in (0 : ℝ)..1, cexp (2 * π * I * z * ((f T : ℂ) + y * I)) /
      Complex.cosh (π * ((f T : ℂ) + y * I))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : 2 * π * |z.im| - π < 0 := by nlinarith [Real.pi_pos]
  have hdec : Tendsto (fun T : ℝ ↦ 4 * Real.exp (2 * π * |z.re| + (2 * π * |z.im| - π) * T))
      atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ (2 * π * |z.re|) (tendsto_id.const_mul_atTop_of_neg hb))
    simpa using this.const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdec
  filter_upwards [eventually_ge_atTop 1] with T hT
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ cexp (2 * π * I * z * ((f T : ℂ) + y * I)) /
      Complex.cosh (π * ((f T : ℂ) + y * I))) fun y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hy
      exact norm_sech_kernel_vert_le z hT (by rw [hf, abs_of_nonneg (by linarith)]) hy.1.le hy.2
  simpa using this

/-- **Lemma 2.2.14** (`p1:lem:fourier-sech`). `x ↦ 1 / cosh πx` is integrable on `ℝ`. -/
theorem integrable_sech_pi :
    Integrable (fun x : ℝ ↦ 1 / Complex.cosh (π * x)) := by
  simpa using integrable_sech_kernel 0 (by simp)

/-- **Lemma 2.2.14** (`p1:lem:fourier-sech`). `𝓕(1/cosh πx)(z) = 1/cosh πz` for
`|Im z| < 1/2`. -/
theorem fourier_sech (z : ℂ) (hz : |z.im| < 1 / 2) :
    fourierPlus (fun x : ℝ ↦ 1 / Complex.cosh (π * x)) z = 1 / Complex.cosh (π * z) := by
  set K : ℂ → ℂ := fun w ↦ cexp (2 * π * I * z * w) / Complex.cosh (π * w) with hK
  have hF : fourierPlus (fun x : ℝ ↦ 1 / Complex.cosh (π * x)) z = ∫ x : ℝ, K x := by
    unfold fourierPlus
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [K]; ring)
  set F := ∫ x : ℝ, K x
  -- residue theorem on `[-T, T] × [0, 1]`
  have hrect : ∀ T : ℝ, 0 < T → rectBoundaryIntegral K (-T) T 0 1 = 2 * cexp (-π * z) := by
    intro T hT
    have hne : ∀ w ∈ Icc (-T) T ×ℂ Icc (0 : ℝ) 1 \ ↑({I / 2} : Finset ℂ),
        Complex.cosh (π * w) ≠ 0 := by
      intro w hw
      have hw1 := hw.1
      simp only [mem_reProdIm, mem_Icc] at hw1
      exact cosh_pi_ne_zero_strip hw1.2.1 hw1.2.2 (by simpa using hw.2)
    have hDp : Complex.cosh (π * (I / 2)) = 0 :=
      (cosh_pi_zeros (I / 2)).2 ⟨0, by push_cast; ring⟩
    have hres := hasSimplePoleResidue_div (G := K) (N := fun w ↦ cexp (2 * π * I * z * w))
      (D := fun w ↦ Complex.cosh (π * w)) (p := I / 2)
      (Eventually.of_forall fun w ↦ by fun_prop) (Eventually.of_forall fun w ↦ by fun_prop)
      hDp (by
        rw [deriv_cosh_pi_at_half_I]
        exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
      (Eventually.of_forall fun w ↦ rfl)
    rw [deriv_cosh_pi_at_half_I] at hres
    have h := rect_residue_simple_poles_interior (a := -T) (b := T) (c := 0) (d := 1)
      (by linarith) one_pos {I / 2}
      (by
        intro p hp
        rw [Finset.mem_singleton.1 hp]
        simp only [mem_reProdIm, mem_Ioo]
        norm_num
        exact hT)
      K
      (fun w hw ↦ by
        have := hne w hw
        have hc : ContinuousAt (fun x ↦ cexp (2 * π * I * z * x) / Complex.cosh (π * x)) w := by
          fun_prop (disch := exact this)
        exact hc.continuousWithinAt)
      (fun w hw ↦ by
        have := hne w ⟨⟨Ioo_subset_Icc_self hw.1.1, Ioo_subset_Icc_self hw.1.2⟩, hw.2⟩
        show DifferentiableAt ℂ (fun x ↦ cexp (2 * π * I * z * x) / Complex.cosh (π * x)) w
        fun_prop (disch := exact this))
      (fun _ ↦ cexp (2 * π * I * z * (I / 2)) / (π * I))
      (fun p hp ↦ by
        rw [Finset.mem_singleton.1 hp]
        obtain ⟨L, hL⟩ := hres
        exact ⟨L, hL.mono_left (nhdsWithin_mono _ fun w hw ↦ by simpa using hw.2)⟩)
    rw [h, Finset.sum_singleton]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e : 2 * π * I * z * (I / 2) = -π * z := by linear_combination (π * z) * I_sq
    rw [e]; field_simp
  -- the horizontal sides
  have htop : ∀ T : ℝ, ∫ x in -T..T, K ((x : ℂ) + ((1 : ℝ) : ℂ) * I) =
      -(cexp (-2 * π * z) * ∫ x in -T..T, K x) := by
    intro T
    have hpt : ∀ x : ℝ, K ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = -(cexp (-2 * π * z) * K x) := by
      intro x
      simp only [K, ofReal_one, one_mul, cosh_pi_add_I]
      have e : 2 * π * I * z * ((x : ℂ) + I) = -2 * π * z + 2 * π * I * z * x := by
        linear_combination (2 * π * z) * I_sq
      rw [e, Complex.exp_add]; ring
    simp only [hpt]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hbot : ∀ T : ℝ, ∫ x in -T..T, K ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = ∫ x in -T..T, K x := by
    intro T; simp
  have hA := intervalIntegral_tendsto_integral (integrable_sech_kernel z hz)
    tendsto_neg_atTop_atBot tendsto_id
  have hVp := tendsto_vert_sech_zero z hz id fun T ↦ rfl
  have hVm := tendsto_vert_sech_zero z hz (fun T ↦ -T) fun T ↦ abs_neg T
  have hlim : Tendsto (fun T : ℝ ↦ rectBoundaryIntegral K (-T) T 0 1) atTop
      (𝓝 (F + cexp (-2 * π * z) * F)) := by
    have := ((hA.add (hVp.const_mul I)).add (hA.const_mul (cexp (-2 * π * z)))).sub
      (hVm.const_mul I)
    simp only [mul_zero, add_zero, sub_zero] at this
    refine this.congr fun T ↦ ?_
    unfold rectBoundaryIntegral
    rw [hbot, htop]
    simp only [id, K]
    ring
  have hFeq : F + cexp (-2 * π * z) * F = 2 * cexp (-π * z) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop 0] with T hT; exact (hrect T hT).symm))
  -- solve for `F`
  have hAE : cexp (π * z) * cexp (-π * z) = 1 := by rw [← Complex.exp_add]; simp
  have hE2 : cexp (-2 * π * z) = cexp (-π * z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hcosh : Complex.cosh (π * z) = (cexp (π * z) + cexp (-π * z)) / 2 := by
    rw [neg_mul, ← Complex.two_cosh]; ring
  rw [hF]
  refine eq_one_div_of_mul_eq_one_right ?_
  rw [hcosh]
  rw [hE2] at hFeq
  linear_combination (cexp (π * z) / 2) * hFeq + ((2 - cexp (-π * z) * F) / 2) * hAE

/-- **Lemma 2.2.15** (`p1:lem:fourier-gauss`). `f_τ(x) = e^{πiτx²}` is integrable for
`τ ∈ ℍ`. -/
theorem integrable_gaussian (τ : ℂ) (hτ : 0 < τ.im) :
    Integrable (fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2)) := by
  have hb : (π * I * τ).re < 0 := by simp; nlinarith [Real.pi_pos]
  simpa using integrable_cexp_quadratic' hb 0 0

/-- **Lemma 2.2.15** (`p1:lem:fourier-gauss`). `𝓕 f_τ = f_{-1/τ} / √(-iτ)`, i.e.
`∫_ℝ e^{πiτx²} e^{2πizx} dx = e^{-πiz²/τ} / √(-iτ)`. -/
theorem fourier_gaussian (τ z : ℂ) (hτ : 0 < τ.im) :
    fourierPlus (fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2)) z =
      1 / sqrtBranch (-I * τ) * cexp (-π * I * z ^ 2 / τ) := by
  unfold fourierPlus
  have h := gaussian_shifted τ (-I * z) hτ
  have hf : (fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2) * cexp (2 * π * I * z * x)) =
      fun x : ℝ ↦ cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * (-I * z) * x) := by
    funext x; rw [← Complex.exp_add]; congr 1; ring_nf
  rw [hf, h]
  congr 2; ring_nf; rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring

/-! ## Row 2.2.16 (`p1:prop:h5`) -/

private lemma sqrtBranch_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (sqrtBranch w).re := by
  rw [sqrtBranch, Complex.sqrt, cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  have := norm_nonneg w
  linarith

/-- `√(i/τ) = 1/√(-iτ)` for `τ ∈ ℍ` (both principal roots lie in the right half-plane). -/
private lemma sqrtBranch_neg_I_mul_S (τ : ℂ) (hτ : 0 < τ.im) :
    sqrtBranch (-I * (-1 / τ)) = (sqrtBranch (-I * τ))⁻¹ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hre : 0 < (-I * τ).re := by simpa using hτ
  have hv := sqrtBranch_re_pos hre
  have hv0 : sqrtBranch (-I * τ) ≠ 0 := sqrtBranch_ne_zero (by
    intro h; rw [h, zero_re] at hre; exact lt_irrefl _ hre)
  refine sqrtBranch_eq_of_sq ?_ ?_
  · rw [inv_re]; exact div_pos hv (normSq_pos.2 hv0)
  · rw [inv_pow, sqrtBranch_sq]
    field_simp
    linear_combination -I_sq

private lemma im_neg_one_div_pos (τ : ℂ) (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 hτ0)

/-- The function `F` of Lemma 2.2.18 (a copy of `mordellHS`, which is declared further below). -/
private noncomputable def mordellHS' (τ z : ℂ) : ℂ :=
  1 / sqrtBranch (-I * τ) * cexp (π * I * z ^ 2 / τ) * mordellH (z / τ) (-1 / τ)

/-- Lemma 2.2.18 for `mordellHS'`. -/
private lemma mordellHS'_props (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (mordellHS' τ) ∧ MordellE1 (mordellHS' τ) τ ∧ MordellE2 (mordellHS' τ) τ ∧
      mordellHS' τ = fun z ↦ mordellH z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hσ := im_neg_one_div_pos τ hτ
  set s := sqrtBranch (-I * τ) with hs
  have hs0 : s ≠ 0 := sqrtBranch_ne_zero (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hd : Differentiable ℂ (mordellHS' τ) := by
    have h1 : Differentiable ℂ (fun z : ℂ ↦ mordellH (z / τ) (-1 / τ)) :=
      (mordellH_differentiable_z (-1 / τ) hσ).comp (differentiable_id.div_const τ)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ 1 / s * cexp (π * I * z ^ 2 / τ)) := by fun_prop
    exact h2.mul h1
  have hE1 : MordellE1 (mordellHS' τ) τ := by
    intro z
    unfold mordellHS'
    have hB := mordellH_add_tau ((z + 1) / τ) (-1 / τ) hσ
    rw [show (z + 1) / τ + -1 / τ = z / τ by field_simp; ring] at hB
    have e1 : cexp (π * I * (z + 1) ^ 2 / τ) *
        cexp (-2 * π * I * ((z + 1) / τ) - π * I * (-1 / τ)) = cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e2 : cexp (π * I * (z + 1) ^ 2 / τ) *
        cexp (-π * I * ((z + 1) / τ) - π * I * (-1 / τ) / 4) =
          cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    rw [← hs]
    linear_combination (1 / s * cexp (π * I * (z + 1) ^ 2 / τ)) * hB -
      (mordellH (z / τ) (-1 / τ) / s) * e1 + (2 / s) * e2
  have hE2 : MordellE2 (mordellHS' τ) τ := by
    intro z
    unfold mordellHS'
    rw [show (z + τ) / τ = z / τ + 1 by field_simp]
    have hA := mordellH_add_one (z / τ) (-1 / τ) hσ
    rw [sqrtBranch_neg_I_mul_S τ hτ, ← hs, div_inv_eq_mul] at hA
    have e3 : cexp (-2 * π * I * z - π * I * τ) * cexp (π * I * (z + τ) ^ 2 / τ) =
        cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e4 : cexp (π * I * z ^ 2 / τ) * cexp (π * I * (z / τ + 1 / 2) ^ 2 / (-1 / τ)) =
        cexp (-π * I * z - π * I * τ / 4) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have hvv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    rw [← hs]
    linear_combination (1 / s * cexp (π * I * z ^ 2 / τ)) * hA +
      (mordellH (z / τ + 1) (-1 / τ) / s) * e3 + 2 * e4 +
      2 * cexp (π * I * z ^ 2 / τ) * cexp (π * I * (z / τ + 1 / 2) ^ 2 / (-1 / τ)) * hvv
  exact ⟨hd, hE1, hE2, mordellH_unique τ hτ _ hd hE1 hE2⟩

/-- **Proposition 2.2.16** (`p1:prop:h5`, Zwegers 1.2(5)). For `z ∈ ℂ`, `τ ∈ ℍ`,
`h(z/τ; -1/τ) = √(-iτ) e^{-πiz²/τ} h(z; τ)`. -/
theorem mordellH_S (z τ : ℂ) (hτ : 0 < τ.im) :
    mordellH (z / τ) (-1 / τ) = sqrtBranch (-I * τ) * cexp (-π * I * z ^ 2 / τ) * mordellH z τ := by
  have h := congrFun (mordellHS'_props τ hτ).2.2.2 z
  unfold mordellHS' at h
  have hs0 : sqrtBranch (-I * τ) ≠ 0 := sqrtBranch_ne_zero (by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith)
  have hE : cexp (-π * I * z ^ 2 / τ) * cexp (π * I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  rw [← h]
  calc mordellH (z / τ) (-1 / τ)
      = (sqrtBranch (-I * τ) * (1 / sqrtBranch (-I * τ))) *
          (cexp (-π * I * z ^ 2 / τ) * cexp (π * I * z ^ 2 / τ)) * mordellH (z / τ) (-1 / τ) := by
        rw [mul_one_div_cancel hs0, hE]; ring
    _ = _ := by ring

/-! ## Row 2.2.18 (`p1:lem:h5-alt`) -/

/-- The function `F(z) = e^{πiz²/τ} h(z/τ; -1/τ) / √(-iτ)` of Lemma 2.2.18. -/
noncomputable def mordellHS (τ z : ℂ) : ℂ :=
  1 / sqrtBranch (-I * τ) * cexp (π * I * z ^ 2 / τ) * mordellH (z / τ) (-1 / τ)

/-- **Lemma 2.2.18** (`p1:lem:h5-alt`). For `τ ∈ ℍ`, `F` is entire, satisfies (E1) and (E2),
and consequently `F = h(·; τ)`. -/
theorem mordellH_S_viaUnique (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (mordellHS τ) ∧ MordellE1 (mordellHS τ) τ ∧ MordellE2 (mordellHS τ) τ ∧
      mordellHS τ = fun z ↦ mordellH z τ := by
  exact mordellHS'_props τ hτ

end MockTheta.LerchSums
