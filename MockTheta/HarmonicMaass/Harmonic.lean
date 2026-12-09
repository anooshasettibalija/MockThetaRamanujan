import Mathlib
import MockTheta.HarmonicMaass.Defs
import MockTheta.MockThetaConjectures.Functional

/-!
# Harmonic Maass forms, the operator `ξ` and shadows

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms, §9.3 The ξ-operator and shadows.

The two forms of `Δ_k`, expansions of quasi-periodic functions, uniqueness of singular parts, the
factorisation `Δ_κ = -R_{κ-2} L_κ`, Hecke's bound, the incomplete Gamma function, the Fourier
expansion of a harmonic Maass form at a cusp, the weight shift of `ξ`, and `ξ` computing the
shadow.

## Main declarations
* `hyperbolicLaplacian_eq` — Lemma 9.2.2 (`p8:lem:lapforms`), the two forms of `Δ_k`.
* `qExpansion_quasiperiodic` — Lemma 9.2.7 (`p8:lem:qperexp`), expansion of a quasi-periodic function.
* `singularPart_unique_exponents` — Lemma 9.2.8 (`p8:lem:Pexps`), uniqueness of singular parts.
* `hyperbolicLaplacian_factor` — Lemma 9.2.9 (`p8:lem:factor`), `Δ_κ = -R_{κ-2} L_κ`.
* `growth_bound_holomorphic_form` — Lemma 9.2.10 (`p8:lem:hecke`), Hecke's bound.
* `incGamma_hasDerivAt`, `incGamma_le` — Lemma 9.2.11 (`p8:lem:incgamma`).
* `HarmonicMaassForm.fourier` — Proposition 9.2.12 (`p8:prop:fourier`), Fourier expansion at a cusp.
* `xiOperator_slash` — Lemma 9.3.2 (`p8:lem:xibasic`), `ξ` shifts the weight.
* `xi_of_harmonic` — Proposition 9.3.3 (`p8:prop:xishadow`), `ξ` maps `H_{2-k}` to `S_k`.
* `harmonic_shadow_data` — auxiliary for row 9.5.3: the shadow and the non-holomorphic part at `∞`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `9.2.2`, `9.2.7`, `9.2.8`,
`9.2.9`, `9.2.10`, `9.2.11`, `9.2.12`, `9.3.2`, `9.3.3`.

Some of these statements carry hypotheses that their proofs do not use; versions without them are
in `HarmonicMaass/XiOperatorSharp.lean`, `HarmonicMaass/FullClauses.lean` and
`Counterparts/UnusedHypothesisFree.lean`.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee)

/-! ### Row 9.2.2: the two forms of `Δ_k` agree (`p8:lem:lapforms`) -/

/-! ### Proof of row 9.2.2 (`p8:lem:lapforms`) -/

/-- For `f` that is `C²` near `τ`, `∂_w (x ↦ Df(x) v)` at `τ` is `D²f(τ) w v`. -/
private lemma hasFDerivAt_fderiv_apply {f : ℂ → ℂ} {τ : ℂ}
    (hD : DifferentiableAt ℝ (fderiv ℝ f) τ) (v : ℂ) :
    HasFDerivAt (fun x ↦ fderiv ℝ f x v) ((fderiv ℝ (fderiv ℝ f) τ).flip v) τ := by
  have := hD.hasFDerivAt.clm_apply (hasFDerivAt_const v τ)
  simpa using this

/-- **Lemma 9.2.2** (`p8:lem:lapforms`). On `C²(ℍ)`,
`Δ_k = -4 v² ∂_τ ∂_τ̄ + 2 i k v ∂_τ̄`. -/
theorem hyperbolicLaplacian_eq (k : ℝ) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f uhp) {τ : ℂ}
    (hτ : τ ∈ uhp) :
    hyperbolicLaplacian k f τ =
      -4 * (τ.im : ℂ) ^ 2 * LerchSums.wirtingerU (LerchSums.wirtingerUBar f) τ +
        2 * I * (k : ℂ) * (τ.im : ℂ) * LerchSums.wirtingerUBar f τ := by
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hfτ : ContDiffAt ℝ 2 f τ := hf.contDiffAt (huhp.mem_nhds hτ)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) τ :=
    (hfτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hfτ.isSymmSndFDerivAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ f) τ
  have h1 := hasFDerivAt_fderiv_apply hD 1
  have hI := hasFDerivAt_fderiv_apply hD I
  -- `∂̄ f` and its derivative
  have hubar : HasFDerivAt (LerchSums.wirtingerUBar f)
      ((1 / 2 : ℂ) • ((D2.flip 1) + I • (D2.flip I))) τ := by
    have := (h1.add (hI.const_mul I)).const_mul (1 / 2 : ℂ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    simp only [LerchSums.wirtingerUBar, Pi.add_apply]; ring
  have e1 : partialU f = fun x ↦ fderiv ℝ f x 1 := rfl
  have e2 : partialV f = fun x ↦ fderiv ℝ f x I := rfl
  simp only [hyperbolicLaplacian, e1, e2]
  simp only [partialU, partialV, LerchSums.wirtingerU, hubar.fderiv, h1.fderiv, hI.fderiv]
  simp only [LerchSums.wirtingerUBar]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  have hs : D2 I 1 = D2 1 I := hsymm I 1
  rw [hs]
  linear_combination (-(τ.im : ℂ) ^ 2 * D2 I I) * I_sq

open MockTheta.MockThetaConjectures.Hickerson (annulus laurentCoeff)

/-- The periodic function `G(τ) e(-θτ/h)` on `ℍ`, extended by `0`. -/
private noncomputable def perExt (G : ℂ → ℂ) (h θ : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then G z * ee (-(θ : ℂ) * z / h) else 0

private lemma perExt_periodic {G : ℂ → ℂ} {h θ : ℝ} (hh : 0 < h) (hper : QuasiPeriodic G h θ) :
    Function.Periodic (perExt G h θ) h := by
  intro z
  unfold perExt
  have him : (z + (h : ℂ)).im = z.im := by simp
  rw [him]
  split_ifs with hz
  · rw [hper z hz]
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : ee (-(θ : ℂ) * (z + h) / h) = ee (-(θ : ℂ) * z / h) * ee (-(θ : ℂ)) := by
      unfold ee; rw [← Complex.exp_add]; congr 1; field_simp; ring
    rw [this]
    have h1 : ee (θ : ℂ) * ee (-(θ : ℂ)) = 1 := by
      unfold ee; rw [← Complex.exp_add]; simp
    linear_combination (G z * ee (-(θ : ℂ) * z / h)) * h1
  · rfl

private lemma perExt_diff {G : ℂ → ℂ} {h θ : ℝ} (hG : DifferentiableOn ℂ G uhp) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (perExt G h θ) z := by
  have hU : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ uhp := hz
  have h1 : DifferentiableAt ℂ (fun w => G w * ee (-(θ : ℂ) * w / h)) z :=
    (hG.differentiableAt (hU.mem_nhds hzU)).mul (by unfold ee; fun_prop)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hzU] with w hw
  simp only [perExt, if_pos (show 0 < w.im from hw)]

private lemma im_invQParam_pos {h : ℝ} (hh : 0 < h) {q : ℂ} (hq : q ∈ annulus 0 1) :
    0 < (Function.Periodic.invQParam h q).im := by
  rw [Function.Periodic.im_invQParam]
  have h1 : Real.log ‖q‖ < 0 := Real.log_neg hq.1 hq.2
  have : 0 < h / (2 * π) := by positivity
  rw [neg_div, neg_mul]
  exact neg_pos.2 (mul_neg_of_pos_of_neg this h1)

private lemma cusp_diff {G : ℂ → ℂ} {h θ : ℝ} (hh : 0 < h) (hG : DifferentiableOn ℂ G uhp)
    (hper : QuasiPeriodic G h θ) :
    DifferentiableOn ℂ (Function.Periodic.cuspFunction h (perExt G h θ)) (annulus 0 1) := by
  intro q hq
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq.1
  have := Function.Periodic.differentiableAt_cuspFunction hh.ne' (perExt_periodic hh hper)
    (perExt_diff (θ := θ) hG (im_invQParam_pos hh hq))
  rw [Function.Periodic.qParam_right_inv hh.ne' hq0] at this
  exact this.differentiableWithinAt

private lemma qper_eq_laurent {G : ℂ → ℂ} {h θ : ℝ} (hh : 0 < h) (hper : QuasiPeriodic G h θ)
    (n : ℤ) {v : ℝ} (hv : 0 < v) :
    qperCoeff G h (((n : ℝ) + θ) / h) v =
      laurentCoeff (Function.Periodic.cuspFunction h (perExt G h θ)) n (Real.exp (-2 * π * v / h)) := by
  set g := Function.Periodic.cuspFunction h (perExt G h θ) with hg
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (2 * π / h : ℝ) ≠ 0 := by positivity
  -- pointwise value of the integrand of `laurentCoeff`
  have hpt : ∀ u : ℝ, (Real.exp (-2 * π * v / h) : ℂ) ^ (-n) *
      (g ((Real.exp (-2 * π * v / h) : ℝ) * cexp (((2 * π / h * u : ℝ) : ℂ) * I)) *
        cexp (-I * n * ((2 * π / h * u : ℝ) : ℂ))) =
      ((Real.exp (2 * π * (((n : ℝ) + θ) / h) * v) : ℝ) : ℂ) *
        (G ((u : ℂ) + (v : ℂ) * I) * ee (-(((((n : ℝ) + θ) / h : ℝ) : ℂ) * (u : ℂ)))) := by
    intro u
    have hq : ((Real.exp (-2 * π * v / h) : ℝ) : ℂ) * cexp (((2 * π / h * u : ℝ) : ℂ) * I) =
        Function.Periodic.qParam h ((u : ℂ) + (v : ℂ) * I) := by
      rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    rw [hq, hg, Function.Periodic.eq_cuspFunction hh.ne' (perExt_periodic hh hper)]
    have him : 0 < ((u : ℂ) + (v : ℂ) * I).im := by simp; exact hv
    simp only [perExt, if_pos him]
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_int_mul]
    unfold ee
    have key : cexp (((-n : ℤ) : ℂ) * ((-2 * π * v / h : ℝ) : ℂ)) *
        cexp (2 * π * I * (-(θ : ℂ) * ((u : ℂ) + (v : ℂ) * I) / h)) *
        cexp (-I * n * ((2 * π / h * u : ℝ) : ℂ)) =
        cexp ((2 * π * (((n : ℝ) + θ) / h) * v : ℝ) : ℂ) *
        cexp (2 * π * I * -(((((n : ℝ) + θ) / h : ℝ) : ℂ) * (u : ℂ))) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    linear_combination (G ((u : ℂ) + (v : ℂ) * I)) * key
  unfold qperCoeff laurentCoeff
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun φ : ℝ => g ((Real.exp (-2 * π * v / h) : ℝ) * cexp ((φ : ℂ) * I)) * cexp (-I * n * (φ : ℂ)))
    (a := 0) (b := h) hc
  rw [show 2 * π / h * h = 2 * π by field_simp, mul_zero] at hsub
  have hint : ∫ φ in (0 : ℝ)..(2 * π),
      g ((Real.exp (-2 * π * v / h) : ℝ) * cexp ((φ : ℂ) * I)) * cexp (-I * n * (φ : ℂ)) =
      (2 * π / h : ℝ) * ∫ u in (0 : ℝ)..h,
        g ((Real.exp (-2 * π * v / h) : ℝ) * cexp (((2 * π / h * u : ℝ) : ℂ) * I)) *
          cexp (-I * n * ((2 * π / h * u : ℝ) : ℂ)) := by
    rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc,
      Complex.ofReal_one, one_mul]
  rw [hint]
  rw [show ((Real.exp (-2 * π * v / h) : ℝ) : ℂ) ^ (-n) / (2 * π : ℂ) *
      (((2 * π / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h,
        g ((Real.exp (-2 * π * v / h) : ℝ) * cexp (((2 * π / h * u : ℝ) : ℂ) * I)) *
          cexp (-I * n * ((2 * π / h * u : ℝ) : ℂ))) =
      ((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h, ((Real.exp (-2 * π * v / h) : ℝ) : ℂ) ^ (-n) *
        (g ((Real.exp (-2 * π * v / h) : ℝ) * cexp (((2 * π / h * u : ℝ) : ℂ) * I)) *
          cexp (-I * n * ((2 * π / h * u : ℝ) : ℂ))) by
    rw [intervalIntegral.integral_const_mul]
    have hJ : ∀ J : ℂ, ((Real.exp (-2 * π * v / h) : ℝ) : ℂ) ^ (-n) / (2 * π : ℂ) *
        (((2 * π / h : ℝ) : ℂ) * J) = ((1 / h : ℝ) : ℂ) * (((Real.exp (-2 * π * v / h) : ℝ) : ℂ) ^ (-n) * J) := by
      intro J; push_cast; field_simp
    exact hJ _]
  rw [intervalIntegral.integral_congr (fun u _ => hpt u), intervalIntegral.integral_const_mul]
  have hK : ∀ J : ℂ, ((Real.exp (2 * π * (((n : ℝ) + θ) / h) * v) : ℝ) : ℂ) * ((1 / h : ℝ) : ℂ) * J =
      ((1 / h : ℝ) : ℂ) * (((Real.exp (2 * π * (((n : ℝ) + θ) / h) * v) : ℝ) : ℂ) * J) := fun J => by ring
  exact hK _

private lemma norm_ee_real' (x : ℝ) : ‖ee (x : ℂ)‖ = 1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * I * x = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma ee_split {h : ℝ} (hh : 0 < h) (θ : ℝ) (n : ℤ) (τ : ℂ) :
    ee (((((n : ℝ) + θ) / h : ℝ) : ℂ) * τ) =
      Function.Periodic.qParam h τ ^ n * ee ((θ : ℂ) * τ / h) := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold ee Function.Periodic.qParam
  rw [← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1; push_cast; field_simp

/-! ### Row 9.2.7: expansion of a holomorphic quasi-periodic function (`p8:lem:qperexp`) -/

/-- **Lemma 9.2.7** (`p8:lem:qperexp`). Let `h > 0`, `θ ∈ ℝ`, `E = h⁻¹(ℤ + θ)` (indexed by
`n ↦ ν_n = (n + θ)/h`), and `G` holomorphic on `ℍ` with `G(τ + h) = e(θ) G(τ)`.
(a) `c(ν) = qperCoeff G h ν v` does not depend on `v > 0`, and
`|c(ν)| ≤ e^{2πνv} sup_u |G(u + iv)|`;
(b) `∑_{ν ∈ E} |c(ν)| e^{-2πνv} < ∞` for every `v > 0`, `∑_ν c(ν) e(ντ)` converges absolutely and
locally uniformly on `ℍ` with sum `G(τ)`; in particular `G = 0` if all `c(ν)` vanish. -/
theorem qExpansion_quasiperiodic {h θ : ℝ} (hh : 0 < h) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G uhp) (hper : QuasiPeriodic G h θ) :
    let ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / h
    (∀ (n : ℤ) {v v' : ℝ}, 0 < v → 0 < v' → qperCoeff G h (ν n) v = qperCoeff G h (ν n) v') ∧
    (∀ (n : ℤ) {v M : ℝ}, 0 < v → (∀ u : ℝ, ‖G ((u : ℂ) + (v : ℂ) * I)‖ ≤ M) →
      ‖qperCoeff G h (ν n) 1‖ ≤ Real.exp (2 * π * ν n * v) * M) ∧
    (∀ v : ℝ, 0 < v →
      Summable (fun n : ℤ ↦ ‖qperCoeff G h (ν n) 1‖ * Real.exp (-2 * π * ν n * v))) ∧
    (∀ τ ∈ uhp, Summable (fun n : ℤ ↦ ‖qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ)‖) ∧
      HasSum (fun n : ℤ ↦ qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ)) (G τ)) ∧
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℤ) (τ : ℂ) ↦ ∑ n ∈ s, qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ))
      G atTop uhp ∧
    ((∀ n : ℤ, qperCoeff G h (ν n) 1 = 0) → ∀ τ ∈ uhp, G τ = 0) := by
  intro ν
  set g := Function.Periodic.cuspFunction h (perExt G h θ) with hg
  have hgd : DifferentiableOn ℂ g (annulus 0 1) := cusp_diff hh hG hper
  have hρ : ∀ v : ℝ, 0 < v → 0 < Real.exp (-2 * π * v / h) ∧ Real.exp (-2 * π * v / h) < 1 :=
    fun v hv => ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by
      have : 0 < 2 * π * v / h := by positivity
      linarith [show -2 * π * v / h = -(2 * π * v / h) by ring])⟩
  have hc : ∀ (n : ℤ) (v : ℝ), 0 < v →
      qperCoeff G h (ν n) v = laurentCoeff g n (Real.exp (-2 * π * v / h)) :=
    fun n v hv => qper_eq_laurent hh hper n hv
  have hc1 : ∀ (n : ℤ) (v : ℝ), 0 < v → qperCoeff G h (ν n) v = qperCoeff G h (ν n) 1 := by
    intro n v hv
    rw [hc n v hv, hc n 1 one_pos]
    exact MockTheta.MockThetaConjectures.Hickerson.laurentCoeff_indep le_rfl hgd n (hρ v hv).1 (hρ v hv).2
      (hρ 1 one_pos).1 (hρ 1 one_pos).2
  -- the Laurent expansion at `q = 𝕢 τ`
  have hq : ∀ τ ∈ uhp, Function.Periodic.qParam h τ ∈ annulus 0 1 := fun τ hτ =>
    ⟨norm_pos_iff.2 (Function.Periodic.qParam_ne_zero τ),
      Function.Periodic.norm_qParam_lt_one hh hτ⟩
  have hgq : ∀ τ ∈ uhp, g (Function.Periodic.qParam h τ) = G τ * ee (-(θ : ℂ) * τ / h) := by
    intro τ hτ
    rw [hg, Function.Periodic.eq_cuspFunction hh.ne' (perExt_periodic hh hper)]
    simp only [perExt, if_pos (show 0 < τ.im from hτ)]
  have hmul : ∀ τ : ℂ, ee (-(θ : ℂ) * τ / h) * ee ((θ : ℂ) * τ / h) = 1 := by
    intro τ; unfold ee
    rw [← Complex.exp_add, show 2 * π * I * (-(θ : ℂ) * τ / h) + 2 * π * I * ((θ : ℂ) * τ / h) = 0 by
      ring, Complex.exp_zero]
  have hterm : ∀ (n : ℤ) (τ : ℂ), qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ) =
      laurentCoeff g n (Real.exp (-2 * π * 1 / h)) * Function.Periodic.qParam h τ ^ n *
        ee ((θ : ℂ) * τ / h) := by
    intro n τ
    rw [hc n 1 one_pos, show ((ν n : ℝ) : ℂ) = ((((n : ℝ) + θ) / h : ℝ) : ℂ) from rfl,
      ee_split hh θ n τ]; ring
  have hexp : ∀ τ ∈ uhp,
      Summable (fun n : ℤ ↦ ‖qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ)‖) ∧
      HasSum (fun n : ℤ ↦ qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ)) (G τ) := by
    intro τ hτ
    obtain ⟨hs, hsum⟩ := MockTheta.MockThetaConjectures.Hickerson.laurentCoeff_hasSum le_rfl hgd
      (hρ 1 one_pos).1 (hρ 1 one_pos).2 (hq τ hτ)
    refine ⟨?_, ?_⟩
    · refine (hs.mul_right ‖ee ((θ : ℂ) * τ / h)‖).congr fun n => ?_
      simp only [hterm, norm_mul]
    · have := hsum.mul_right (ee ((θ : ℂ) * τ / h))
      rw [hgq τ hτ, show G τ * ee (-(θ : ℂ) * τ / h) * ee ((θ : ℂ) * τ / h) = G τ by
        rw [mul_assoc, hmul, mul_one]] at this
      exact this.congr_fun fun n => hterm n τ
  refine ⟨fun n v v' hv hv' => by rw [hc1 n v hv, hc1 n v' hv'], fun n v M hv hM => ?_,
    fun v hv => ?_, hexp, ?_, fun h0 τ hτ => ?_⟩
  · -- (a) bound
    rw [← hc1 n v hv]
    unfold qperCoeff
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / h)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := M)
      (f := fun u : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) * ee (-((ν n : ℂ) * (u : ℂ)))) (fun u _ => by
        rw [norm_mul, show -((ν n : ℂ) * (u : ℂ)) = ((-(ν n * u) : ℝ) : ℂ) by push_cast; ring,
          norm_ee_real', mul_one]
        exact hM u)
    rw [sub_zero, abs_of_pos hh] at hint
    calc Real.exp (2 * π * ν n * v) * (1 / h) * ‖∫ u in (0 : ℝ)..h,
          G ((u : ℂ) + (v : ℂ) * I) * ee (-((ν n : ℂ) * (u : ℂ)))‖
        ≤ Real.exp (2 * π * ν n * v) * (1 / h) * (M * h) := by gcongr
      _ = Real.exp (2 * π * ν n * v) * M := by field_simp
  · -- (b) summability along `Im τ = v`
    obtain ⟨hs, -⟩ := MockTheta.MockThetaConjectures.Hickerson.laurentCoeff_hasSum le_rfl hgd
      (hρ 1 one_pos).1 (hρ 1 one_pos).2 (z := ((Real.exp (-2 * π * v / h) : ℝ) : ℂ))
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (hρ v hv).1.le]; exact (hρ v hv).1,
        by rw [Complex.norm_real, Real.norm_of_nonneg (hρ v hv).1.le]; exact (hρ v hv).2⟩
    refine (hs.mul_right (Real.exp (-2 * π * θ * v / h))).congr fun n => ?_
    rw [hc n 1 one_pos, norm_mul, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg (hρ v hv).1.le, mul_assoc]
    congr 1
    rw [← Real.exp_log (zpow_pos (hρ v hv).1 n), Real.log_zpow, Real.log_exp, ← Real.exp_add]
    congr 1; simp only [ν]; field_simp; ring
  · -- (b) locally uniform convergence
    have hU : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    have hK' : IsCompact (Function.Periodic.qParam h '' K) :=
      hK.image (Function.Periodic.continuous_qParam (h := h))
    have hKA : Function.Periodic.qParam h '' K ⊆ annulus 0 1 := by
      rintro _ ⟨τ, hτ, rfl⟩; exact hq τ (hKU hτ)
    have hT := MockTheta.MockThetaConjectures.Hickerson.laurentCoeff_tendstoUniformlyOn_compact le_rfl hgd
      (hρ 1 one_pos).1 (hρ 1 one_pos).2 hK' hKA
    have hT2 := (hT.comp (Function.Periodic.qParam h)).mono
      (fun τ hτ => ⟨τ, hτ, rfl⟩ : K ⊆ Function.Periodic.qParam h ⁻¹' (Function.Periodic.qParam h '' K))
    have hcont : ContinuousOn (fun τ : ℂ => ee ((θ : ℂ) * τ / h)) K := by
      unfold ee; fun_prop
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    rw [Metric.tendstoUniformlyOn_iff] at hT2 ⊢
    intro ε hε
    have hB1 : 0 < |B| + 1 := by positivity
    filter_upwards [hT2 (ε / (|B| + 1)) (div_pos hε hB1)] with s hs τ hτ
    have hτU : τ ∈ uhp := hKU hτ
    have e1 : G τ = ee ((θ : ℂ) * τ / h) * g (Function.Periodic.qParam h τ) := by
      rw [hgq τ hτU, ← mul_assoc, mul_comm (ee _) (G τ), mul_assoc, mul_comm (ee _), hmul, mul_one]
    have e2 : ∑ n ∈ s, qperCoeff G h (ν n) 1 * ee ((ν n : ℂ) * τ) =
        ee ((θ : ℂ) * τ / h) * ∑ n ∈ s, laurentCoeff g n (Real.exp (-2 * π * 1 / h)) *
          Function.Periodic.qParam h τ ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [hterm]; ring
    specialize hs τ hτ
    simp only [Function.comp] at hs
    rw [dist_eq_norm] at hs ⊢
    rw [e1, e2, ← mul_sub, norm_mul]
    calc ‖ee ((θ : ℂ) * τ / h)‖ * ‖g (Function.Periodic.qParam h τ) -
          ∑ n ∈ s, laurentCoeff g n (Real.exp (-2 * π * 1 / h)) * Function.Periodic.qParam h τ ^ n‖
        ≤ |B| * (ε / (|B| + 1)) := by
          exact mul_le_mul ((hB τ hτ).trans (le_abs_self B)) hs.le (norm_nonneg _) (abs_nonneg B)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hB1]; nlinarith [abs_nonneg B]
  · have := (hexp τ hτ).2
    simp only [h0, zero_mul] at this
    exact (hasSum_zero.unique this).symm

/-! ### Proof of row 9.2.8 (`p8:lem:Pexps`) -/

section Pexps

private lemma ee_mul_I (ν v : ℝ) : ee ((ν : ℂ) * ((v : ℂ) * I)) = (Real.exp (-2 * π * ν * v) : ℂ) := by
  rw [ee, Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring

/-- (a) by induction on the number of exponents: along `τ = iv` the most negative exponent
dominates. -/
private lemma finExp_eq_zero_aux (n : ℕ) : ∀ (D : FinExpSum), D.exps.card = n →
    ∀ {C ε y₀ : ℝ}, 0 < ε →
    (∀ τ : ℂ, y₀ ≤ τ.im → ‖D.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
    ∀ ν ∈ D.exps, D.coeff ν = 0 := by
  induction n with
  | zero =>
    intro D hD _ _ _ _ _ ν hν
    rw [Finset.card_eq_zero] at hD; rw [hD] at hν; simp at hν
  | succ n ih =>
    intro D hD C ε y₀ hε hbd
    have hne : D.exps.Nonempty := by rw [← Finset.card_pos, hD]; omega
    obtain ⟨ν₁, hν₁m, hν₁min⟩ : ∃ ν₁ ∈ D.exps, ∀ ν ∈ D.exps, ν₁ ≤ ν :=
      ⟨_, Finset.min'_mem _ hne, fun ν hν ↦ Finset.min'_le _ _ hν⟩
    have hν₁0 : ν₁ ≤ 0 := D.exps_nonpos _ hν₁m
    -- `f v = D(iv) e^{2πν₁v}`
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ,
        f = fun v : ℝ ↦ D.eval ((v : ℂ) * I) * ((Real.exp (2 * π * ν₁ * v) : ℝ) : ℂ) := ⟨_, rfl⟩
    have hf_eq : ∀ v : ℝ, f v = D.coeff ν₁ + ∑ ν ∈ D.exps.erase ν₁,
        D.coeff ν * (Real.exp (-2 * π * (ν - ν₁) * v) : ℂ) := by
      intro v
      simp only [hf, FinExpSum.eval, Finset.sum_mul]
      rw [← Finset.add_sum_erase _ _ hν₁m]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [ee_mul_I, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        rw [show -2 * π * ν₁ * v + 2 * π * ν₁ * v = 0 by ring, Real.exp_zero]; simp
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [ee_mul_I, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; ring
    have hlim1 : Tendsto f atTop (𝓝 (D.coeff ν₁)) := by
      have : Tendsto (fun v : ℝ ↦ D.coeff ν₁ + ∑ ν ∈ D.exps.erase ν₁,
          D.coeff ν * (Real.exp (-2 * π * (ν - ν₁) * v) : ℂ)) atTop (𝓝 (D.coeff ν₁ + 0)) := by
        refine tendsto_const_nhds.add ?_
        rw [show (0 : ℂ) = ∑ ν ∈ D.exps.erase ν₁, D.coeff ν * 0 by simp]
        refine tendsto_finsetSum _ fun ν hν ↦ (Tendsto.const_mul _ ?_)
        have hlt : ν₁ < ν := lt_of_le_of_ne (hν₁min _ (Finset.mem_of_mem_erase hν))
          (Finset.ne_of_mem_erase hν).symm
        have h2 : Tendsto (fun v : ℝ ↦ Real.exp (-2 * π * (ν - ν₁) * v)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          refine Tendsto.const_mul_atTop_of_neg ?_ tendsto_id
          nlinarith [Real.pi_pos]
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
        rw [Complex.ofReal_zero] at h3
        exact h3
      rw [add_zero] at this
      exact this.congr fun v ↦ (hf_eq v).symm
    have hlim0 : Tendsto f atTop (𝓝 0) := by
      have hb : ∀ᶠ v : ℝ in atTop, ‖f v‖ ≤ |C| * Real.exp (-ε * v) := by
        filter_upwards [eventually_ge_atTop (max y₀ 0)] with v hv
        have hvy : y₀ ≤ ((v : ℂ) * I).im := by simp; exact le_of_max_le_left hv
        have hv0 : 0 ≤ v := le_of_max_le_right hv
        have h1 := hbd _ hvy
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, mul_one] at h1
        simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (2 * π * ν₁ * v) ≤ 1 := by
          rw [← Real.exp_zero]; apply Real.exp_le_exp.2
          have : ν₁ * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hν₁0 hv0
          nlinarith [Real.pi_pos]
        calc ‖D.eval ((v : ℂ) * I)‖ * Real.exp (2 * π * ν₁ * v)
            ≤ ‖D.eval ((v : ℂ) * I)‖ * 1 :=
              mul_le_mul_of_nonneg_left he (norm_nonneg _)
          _ ≤ C * Real.exp (-ε * v) := by rw [mul_one]; exact h1
          _ ≤ |C| * Real.exp (-ε * v) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      have hz : Tendsto (fun v : ℝ ↦ |C| * Real.exp (-ε * v)) atTop (𝓝 0) := by
        have : Tendsto (fun v : ℝ ↦ Real.exp (-ε * v)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        simpa using this.const_mul |C|
      exact squeeze_zero_norm' hb hz
    have hc1 : D.coeff ν₁ = 0 := tendsto_nhds_unique hlim1 hlim0
    -- remove `ν₁`
    let D' : FinExpSum := ⟨D.exps.erase ν₁, D.coeff,
      fun ν hν ↦ D.exps_nonpos ν (Finset.mem_of_mem_erase hν)⟩
    have hev : ∀ τ, D'.eval τ = D.eval τ := fun τ ↦ by
      simp only [FinExpSum.eval, D']
      exact Finset.sum_erase _ (by rw [hc1, zero_mul])
    have hcard : D'.exps.card = n := by
      simp only [D']; rw [Finset.card_erase_of_mem hν₁m, hD]; rfl
    intro ν hν
    by_cases h : ν = ν₁
    · rw [h, hc1]
    · exact ih D' hcard hε (fun τ hτ ↦ by rw [hev]; exact hbd τ hτ) ν
        (Finset.mem_erase.2 ⟨h, hν⟩)

private lemma finExp_eq_zero (D : FinExpSum) {C ε y₀ : ℝ} (hε : 0 < ε)
    (hbd : ∀ τ : ℂ, y₀ ≤ τ.im → ‖D.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) :
    ∀ ν ∈ D.exps, D.coeff ν = 0 :=
  finExp_eq_zero_aux _ D rfl hε hbd

private lemma eval_eq_sum_superset (P : FinExpSum) {S : Finset ℝ} (hS : P.exps ⊆ S) (τ : ℂ) :
    P.eval τ = ∑ ν ∈ S, P.c ν * ee ((ν : ℂ) * τ) := by
  simp only [FinExpSum.eval, FinExpSum.c]
  rw [← Finset.sum_subset hS (fun ν _ hν ↦ by simp [hν])]
  exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]

private lemma norm_ee_real (θ : ℝ) : ‖ee (θ : ℂ)‖ = 1 := by
  rw [ee, Complex.norm_exp]; simp

end Pexps

/-! ### Row 9.2.8: exponents and uniqueness of the singular part (`p8:lem:Pexps`) -/

/-- **Lemma 9.2.8** (`p8:lem:Pexps`). Let `h > 0`, `θ ∈ ℝ`, `G` continuous on `ℍ` with
`G(τ + h) = e(θ) G(τ)`. Finite exponential sums have distinct real exponents `≤ 0`.
(a) A finite exponential sum `D` with `|D(u + iv)| ≤ C e^{-εv}` (`ε > 0`, all `u`, `v ≥ y₀`) is
zero; (b) two finite exponential sums approximating `G` to `O(e^{-εv})` coincide; (c) if `P`
approximates `G` to `O(e^{-εv})` then its non-zero coefficients sit at exponents in
`h⁻¹(ℤ + θ)`. -/
theorem singularPart_unique_exponents :
    (∀ (D : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
      (∀ τ : ℂ, y₀ ≤ τ.im → ‖D.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
      ∀ ν ∈ D.exps, D.coeff ν = 0) ∧
    (∀ {h θ : ℝ}, 0 < h → ∀ {G : ℂ → ℂ}, ContinuousOn G uhp → QuasiPeriodic G h θ →
      (∀ (P P' : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P'.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        P.c = P'.c) ∧
      (∀ (P : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∃ n : ℤ, ν = ((n : ℝ) + θ) / h)) := by
  refine ⟨fun D C ε y₀ hε hbd ↦ finExp_eq_zero D hε hbd, fun {h θ} hh {G} _ hG ↦ ⟨?_, ?_⟩⟩
  · intro P P' C ε y₀ hε hP hP'
    let D : FinExpSum := ⟨P.exps ∪ P'.exps, fun ν ↦ P.c ν - P'.c ν, fun ν hν ↦ by
      rcases Finset.mem_union.1 hν with h1 | h1
      · exact P.exps_nonpos ν h1
      · exact P'.exps_nonpos ν h1⟩
    have hev : ∀ τ, D.eval τ = P.eval τ - P'.eval τ := fun τ ↦ by
      rw [eval_eq_sum_superset P Finset.subset_union_left,
        eval_eq_sum_superset P' Finset.subset_union_right, ← Finset.sum_sub_distrib]
      simp only [FinExpSum.eval, D]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have hz := finExp_eq_zero D (C := 2 * C) (y₀ := y₀) hε fun τ hτ ↦ by
      rw [hev, show P.eval τ - P'.eval τ = (G τ - P'.eval τ) - (G τ - P.eval τ) by ring]
      refine (norm_sub_le _ _).trans ?_
      linarith [hP τ hτ, hP' τ hτ]
    funext ν
    by_cases hν : ν ∈ P.exps ∪ P'.exps
    · exact sub_eq_zero.1 (hz ν hν)
    · rw [Finset.mem_union, not_or] at hν
      simp [FinExpSum.c, hν.1, hν.2]
  · intro P C ε y₀ hε hP ν hν hc
    let Q : FinExpSum := ⟨P.exps, fun ν ↦ P.coeff ν * (ee ((ν : ℂ) * h) - ee θ), P.exps_nonpos⟩
    have hev : ∀ τ, Q.eval τ = P.eval (τ + h) - ee θ * P.eval τ := fun τ ↦ by
      simp only [FinExpSum.eval, Q, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show ee ((ν : ℂ) * (τ + h)) = ee ((ν : ℂ) * h) * ee ((ν : ℂ) * τ) by
        rw [ee, ee, ee, ← Complex.exp_add]; congr 1; ring]
      ring
    have hz := finExp_eq_zero Q (C := 2 * C) (y₀ := max y₀ 1) hε fun τ hτ ↦ by
      have hτ1 : 0 < τ.im := by linarith [le_max_right y₀ 1]
      have hτy : y₀ ≤ τ.im := le_trans (le_max_left _ _) hτ
      have hτh : y₀ ≤ (τ + h).im := by simpa using hτy
      have hGq := hG τ hτ1
      rw [hev, show P.eval (τ + h) - ee θ * P.eval τ =
        -(G (τ + h) - P.eval (τ + h)) + ee θ * (G τ - P.eval τ) by rw [hGq]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_ee_real, one_mul]
      have h1 := hP _ hτh
      rw [show (τ + h).im = τ.im by simp] at h1
      linarith [hP τ hτy]
    have hzν := hz ν hν
    simp only [Q, mul_eq_zero, hc, false_or, sub_eq_zero] at hzν
    rw [ee, ee] at hzν
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hzν
    refine ⟨n, ?_⟩
    have hn' : ((ν * h : ℝ) : ℂ) * (2 * π * I) = ((θ + n : ℝ) : ℂ) * (2 * π * I) := by
      push_cast; linear_combination hn
    have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hn'
    have hr : ν * h = θ + n := by exact_mod_cast this
    field_simp
    linarith

/-! ### Row 9.2.9: factorisation of `Δ_κ` (`p8:lem:factor`) -/

/-! ### Proof of row 9.2.9 (`p8:lem:factor`) -/

private lemma hasFDerivAt_im_ofReal (τ : ℂ) :
    HasFDerivAt (fun x : ℂ ↦ (x.im : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM) τ :=
  Complex.ofRealCLM.hasFDerivAt.comp τ Complex.imCLM.hasFDerivAt

/-- `∂_τ̄ f` is real-differentiable at points of `ℍ` when `f` is `C²` on `ℍ`. -/
private lemma ubar_differentiableAt {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f uhp) {τ : ℂ}
    (hτ : τ ∈ uhp) : DifferentiableAt ℝ (LerchSums.wirtingerUBar f) τ := by
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hfτ : ContDiffAt ℝ 2 f τ := hf.contDiffAt (huhp.mem_nhds hτ)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) τ :=
    (hfτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x 1) τ := hD.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x I) τ := hD.clm_apply (differentiableAt_const _)
  have : LerchSums.wirtingerUBar f = fun x ↦ (fderiv ℝ f x 1 + I * fderiv ℝ f x I) * (2 : ℂ)⁻¹ := by
    funext x; simp [LerchSums.wirtingerUBar, div_eq_mul_inv]
  rw [this]
  have h2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x 1 + I * fderiv ℝ f x I) τ :=
    h1.add (hI.const_mul I)
  exact h2.mul_const _

private lemma factor_eq (κ : ℝ) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f uhp) {τ : ℂ} (hτ : τ ∈ uhp) :
    hyperbolicLaplacian κ f τ = -raisingOp (κ - 2) (loweringOp κ f) τ := by
  have hv : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hτ)
  have hw := (ubar_differentiableAt hf hτ).hasFDerivAt
  have hg : HasFDerivAt (fun x ↦ -2 * I * (x.im : ℂ) ^ 2 * LerchSums.wirtingerUBar f x) _ τ :=
    ((((hasFDerivAt_im_ofReal τ).pow 2).const_mul (-2 * I)).mul hw)
  have hL : loweringOp κ f = fun x ↦ -2 * I * (x.im : ℂ) ^ 2 * LerchSums.wirtingerUBar f x := by
    funext x; simp [loweringOp]
  rw [hyperbolicLaplacian_eq κ hf hτ, raisingOp, hL]
  simp only [LerchSums.wirtingerU]
  rw [hg.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Complex.one_im, Complex.I_im, Complex.ofReal_zero, Complex.ofReal_one, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, mul_one]
  rw [show ((κ - 2 : ℝ) : ℂ) / (τ.im : ℂ) * (-2 * I * (τ.im : ℂ) ^ 2 * LerchSums.wirtingerUBar f τ) =
      ((κ : ℂ) - 2) * (-2 * I * (τ.im : ℂ) * LerchSums.wirtingerUBar f τ) by
    field_simp; push_cast; ring]
  linear_combination (-2 * (τ.im : ℂ) ^ 2 * fderiv ℝ (LerchSums.wirtingerUBar f) τ 1 +
    2 * I * (τ.im : ℂ) ^ 2 * fderiv ℝ (LerchSums.wirtingerUBar f) τ I +
    4 * I * (τ.im : ℂ) * LerchSums.wirtingerUBar f τ) * I_sq

private lemma ubar_xi (κ : ℝ) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f uhp) {τ : ℂ} (hτ : τ ∈ uhp) :
    DifferentiableAt ℝ (xiOperator κ f) τ ∧
    LerchSums.wirtingerUBar (xiOperator κ f) τ =
      (-I / 2) * ((τ.im ^ (κ - 2) : ℝ) : ℂ) * conj (hyperbolicLaplacian κ f τ) := by
  have hτ' : 0 < τ.im := hτ
  have hw := (ubar_differentiableAt hf hτ).hasFDerivAt
  have hp : HasFDerivAt (fun x : ℂ ↦ ((x.im ^ κ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((κ * τ.im ^ (κ - 1)) • Complex.imCLM)) τ :=
    Complex.ofRealCLM.hasFDerivAt.comp τ
      ((Real.hasDerivAt_rpow_const (Or.inl hτ'.ne')).comp_hasFDerivAt τ
        Complex.imCLM.hasFDerivAt)
  have hc : HasFDerivAt (fun x ↦ conj (LerchSums.wirtingerUBar f x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (LerchSums.wirtingerUBar f) τ)) τ :=
    Complex.conjCLE.hasFDerivAt.comp τ hw
  have hξ : HasFDerivAt (xiOperator κ f) _ τ := (hp.const_mul (2 * I)).mul hc
  refine ⟨hξ.differentiableAt, ?_⟩
  rw [LerchSums.wirtingerUBar, hξ.fderiv, hyperbolicLaplacian_eq κ hf hτ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Complex.one_im, Complex.I_im, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, LerchSums.wirtingerU, map_add, map_mul,
    map_sub, map_div₀, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hk : τ.im ^ κ = τ.im ^ (κ - 2) * τ.im ^ (2 : ℝ) := by
    rw [← Real.rpow_add hτ']; ring_nf
  have hk1 : τ.im ^ (κ - 1) = τ.im ^ (κ - 2) * τ.im := by
    rw [← Real.rpow_add_one hτ'.ne']; ring_nf
  rw [hk, hk1, Real.rpow_two]
  push_cast
  linear_combination (0 : ℂ) * I_sq

/-- **Lemma 9.2.9** (`p8:lem:factor`). With `L_κ = -2 i v² ∂_τ̄`, `R_κ = 2 i ∂_τ + κ/v`:
`Δ_κ = -R_{κ-2} L_κ` on `C²(ℍ)`, and `Δ_κ f = 0 ⟺ ξ_κ f` is holomorphic. -/
theorem hyperbolicLaplacian_factor (κ : ℝ) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f uhp) :
    (∀ τ ∈ uhp, hyperbolicLaplacian κ f τ = -raisingOp (κ - 2) (loweringOp κ f) τ) ∧
    ((∀ τ ∈ uhp, hyperbolicLaplacian κ f τ = 0) ↔ DifferentiableOn ℂ (xiOperator κ f) uhp) := by
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun τ hτ ↦ factor_eq κ hf hτ, ⟨fun h ↦ ?_, fun h τ hτ ↦ ?_⟩⟩
  · refine LerchSums.differentiableOn_of_wirtingerUBar_eq_zero huhp
      (fun τ hτ ↦ (ubar_xi κ hf hτ).1.differentiableWithinAt) fun τ hτ ↦ ?_
    rw [(ubar_xi κ hf hτ).2, h τ hτ, map_zero, mul_zero]
  · have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt
      (h.differentiableAt (huhp.mem_nhds hτ))
    rw [(ubar_xi κ hf hτ).2] at h0
    have hv : ((τ.im ^ (κ - 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne'
    have hI : (-I / 2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (mul_ne_zero hI hv)
    · simpa using h1

private lemma hk_det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private lemma hk_jAut_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : jAut γ τ ≠ 0 := by
  intro h
  have hτ' : 0 < τ.im := hτ
  have him := congrArg Complex.im h
  simp [jAut] at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h
    simp [jAut, hc] at hre
    have := hk_det_SL γ
    rw [show (γ 1 1 : ℂ) = 0 by exact_mod_cast hre, show (γ 1 0 : ℂ) = 0 by exact_mod_cast hc]
      at this
    simp at this
  · linarith

private lemma hk_mob_im (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    (mob γ τ).im = τ.im / Complex.normSq (jAut γ τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [mob, Complex.div_im]
  simp only [jAut, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * hdet

private lemma hk_mob_mem (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : mob γ τ ∈ uhp := by
  show 0 < (mob γ τ).im
  rw [hk_mob_im γ hτ]
  exact div_pos hτ (Complex.normSq_pos.2 (hk_jAut_ne_zero γ hτ))

private lemma hk_hasDerivAt_mob (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    HasDerivAt (mob γ) (1 / jAut γ τ ^ 2) τ := by
  have hj := hk_jAut_ne_zero γ hτ
  have h1 : HasDerivAt (fun z : ℂ ↦ (γ 0 0 : ℂ) * z + γ 0 1) (γ 0 0 : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (jAut γ) (γ 1 0 : ℂ) τ := by
    unfold jAut
    simpa using ((hasDerivAt_id τ).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  refine (h1.div h2 hj).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hj) (pow_ne_zero 2 hj)]
  have := hk_det_SL γ
  simp only [jAut] at hj ⊢
  linear_combination ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * this

private lemma hk_differentiableAt_jAut_cpow (γ : SL(2, ℤ)) (s : ℂ) {τ : ℂ} (hτ : τ ∈ uhp) :
    DifferentiableAt ℂ (fun z ↦ jAut γ z ^ s) τ := by
  by_cases hc : (γ 1 0 : ℂ) = 0
  · have : (fun z ↦ jAut γ z ^ s) = fun _ ↦ (γ 1 1 : ℂ) ^ s := by
      funext z; simp [jAut, hc]
    rw [this]; exact differentiableAt_const _
  · have hτ' : 0 < τ.im := hτ
    have hslit : jAut γ τ ∈ Complex.slitPlane := by
      refine Or.inr ?_
      simp only [jAut, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      exact mul_ne_zero (by exact_mod_cast hc) hτ'.ne'
    have hd : DifferentiableAt ℂ (jAut γ) τ := by unfold jAut; fun_prop
    exact hd.cpow (differentiableAt_const _) hslit

private lemma hk_mob_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    mob (A * B) τ = mob A (mob B τ) ∧ jAut (A * B) τ = jAut A (mob B τ) * jAut B τ := by
  have hB := hk_jAut_ne_zero B hτ
  have hAB : jAut A (mob B τ) ≠ 0 := hk_jAut_ne_zero A (hk_mob_mem B hτ)
  have hjAB : jAut (A * B) τ ≠ 0 := hk_jAut_ne_zero (A * B) hτ
  simp only [mob, jAut] at hB hAB hjAB ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hjAB ⊢
  push_cast at hjAB ⊢
  constructor
  · rw [div_eq_div_iff hjAB hAB]
    field_simp
    ring
  · field_simp
    ring

private lemma hk_norm_cpow_negk (z : ℂ) (k : ℝ) : ‖z ^ (-(k : ℂ))‖ = ‖z‖ ^ (-k) := by
  rw [show (-(k : ℂ)) = ((-k : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

private lemma hk_slash_mul_rel {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : HasWeightMultiplier k Γ lam F) {g g₀ : SL(2, ℤ)} (hg₀ : g₀ ∈ Γ)
    (hmob : ∀ z, mob g₀ z = mob g z) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR k F (g * γ) τ =
      (lam g₀ * (jAut (g * γ) τ ^ (-(k : ℂ)) * jAut g₀ (mob γ τ) ^ (k : ℂ) * jAut γ τ ^ (k : ℂ))) *
        slashR k F γ τ := by
  have hτ' := hk_mob_mem γ hτ
  have h1 := (hF g₀ hg₀).2 (mob γ τ) hτ'
  unfold slashR at h1 ⊢
  have hj0 := hk_jAut_ne_zero g₀ hτ'
  have hjγ := hk_jAut_ne_zero γ hτ
  have hc : ∀ z : ℂ, z ≠ 0 → z ^ (-(k : ℂ)) * z ^ (k : ℂ) = 1 := fun z hz => by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]
  have hF0 : F (mob g₀ (mob γ τ)) = lam g₀ * F (mob γ τ) * jAut g₀ (mob γ τ) ^ (k : ℂ) := by
    rw [← h1]; linear_combination (-F (mob g₀ (mob γ τ))) * hc _ hj0
  rw [(hk_mob_mul g γ hτ).1, ← hmob, hF0]
  linear_combination (-(lam g₀ * F (mob γ τ) * jAut g₀ (mob γ τ) ^ (k : ℂ) *
    jAut (g * γ) τ ^ (-(k : ℂ)))) * hc _ hjγ

private lemma hk_norm_slash_factor {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {g g₀ : SL(2, ℤ)} (hg₀ : g₀ ∈ Γ) (hl : ∀ γ ∈ Γ, ‖lam γ‖ = 1)
    (hnorm : ∀ z, ‖jAut g₀ z‖ = ‖jAut g z‖) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    ‖lam g₀ * (jAut (g * γ) τ ^ (-(k : ℂ)) * jAut g₀ (mob γ τ) ^ (k : ℂ) * jAut γ τ ^ (k : ℂ))‖
      = 1 := by
  have ha := norm_pos_iff.2 (hk_jAut_ne_zero g (hk_mob_mem γ hτ))
  have hb := norm_pos_iff.2 (hk_jAut_ne_zero γ hτ)
  rw [norm_mul, hl g₀ hg₀, one_mul, norm_mul, norm_mul, hk_norm_cpow_negk, norm_cpow_real,
    norm_cpow_real, (hk_mob_mul g γ hτ).2, hnorm, norm_mul, Real.mul_rpow ha.le hb.le,
    Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  field_simp

private lemma hk_mob_one (τ : ℂ) : mob 1 τ = τ := by simp [mob, jAut]

private lemma hk_fd_cover {τ : ℂ} (hτ : τ ∈ uhp) : ∃ A : SL(2, ℤ), ∃ z ∈ fdSet, τ = mob A z := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (⟨τ, hτ⟩ : UpperHalfPlane)
  have hz : ((g • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = mob g τ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob, jAut]
  refine ⟨g⁻¹, mob g τ, ⟨hk_mob_mem g hτ, ?_, ?_⟩, ?_⟩
  · rw [← hz]; exact hg.2
  · have h1 := hg.1
    rw [Complex.normSq_eq_norm_sq, hz] at h1
    nlinarith [norm_nonneg (mob g τ)]
  · rw [← (hk_mob_mul g⁻¹ g hτ).1, inv_mul_cancel, hk_mob_one]

private lemma hk_slashR_diff {w : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g uhp) (A : SL(2, ℤ)) :
    DifferentiableOn ℂ (slashR w g A) uhp := by
  intro τ hτ
  have hU : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold slashR
  refine (hk_differentiableAt_jAut_cpow A _ hτ).mul ?_
  exact (hg.differentiableAt (hU.mem_nhds (hk_mob_mem A hτ))).comp τ (hk_hasDerivAt_mob A hτ).differentiableAt

private lemma hk_norm_ee_mul (x : ℝ) (τ : ℂ) : ‖ee ((x : ℂ) * τ)‖ = Real.exp (-2 * π * x * τ.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma hk_norm_slash_mul (w : ℝ) (F : ℂ → ℂ) (B M : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    ‖slashR w F (B * M) τ‖ = ‖jAut M τ‖ ^ (-w) * ‖slashR w F B (mob M τ)‖ := by
  have ha := norm_nonneg (jAut B (mob M τ))
  have hb := norm_nonneg (jAut M τ)
  unfold slashR
  rw [(hk_mob_mul B M hτ).1, (hk_mob_mul B M hτ).2, norm_mul, norm_mul, hk_norm_cpow_negk,
    hk_norm_cpow_negk, norm_mul, Real.mul_rpow ha hb]
  ring

private lemma hk_norm_slash_Gamma {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {s : ℂ → ℂ} (hs : HasWeightMultiplier w Γ lam s) {g : SL(2, ℤ)} (hg : g ∈ Γ) (γ : SL(2, ℤ))
    {z : ℂ} (hz : z ∈ uhp) : ‖slashR w s (g * γ) z‖ = ‖slashR w s γ z‖ := by
  rw [hk_slash_mul_rel hs hg (fun _ => rfl) γ hz, norm_mul,
    hk_norm_slash_factor hg (fun γ hγ => (hs γ hγ).1) (fun _ => rfl) γ hz, one_mul]

private lemma hk_jAut_lower (M : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    1 ≤ ‖jAut M τ‖ ∨ τ.im ≤ ‖jAut M τ‖ := by
  by_cases hc : M 1 0 = 0
  · left
    have hdet := M.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have h11 : M 1 1 = 1 ∨ M 1 1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hdet |>.elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    unfold jAut; rw [hc]
    rcases h11 with h | h <;> simp [h]
  · right
    have h1 : (1 : ℝ) ≤ |((M 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    have him : (jAut M τ).im = (M 1 0 : ℝ) * τ.im := by simp [jAut]
    have hτ' : 0 < τ.im := hτ
    calc τ.im ≤ |((M 1 0 : ℤ) : ℝ)| * τ.im := le_mul_of_one_le_left hτ'.le h1
      _ = |(jAut M τ).im| := by rw [him, abs_mul, abs_of_pos hτ']
      _ ≤ ‖jAut M τ‖ := Complex.abs_im_le_norm _

private lemma hk_jpow_le {w : ℝ} (hw : 0 ≤ w) (M : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    ‖jAut M τ‖ ^ (-w) ≤ 1 + τ.im ^ (-w) := by
  have hτ' : 0 < τ.im := hτ
  have h0 : 0 ≤ τ.im ^ (-w) := Real.rpow_nonneg hτ'.le _
  rcases hk_jAut_lower M hτ with h | h
  · linarith [Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.2 hw)]
  · linarith [Real.rpow_le_rpow_of_nonpos hτ' h (neg_nonpos.2 hw)]

private lemma hk_fd_im {z : ℂ} (hz : z ∈ fdSet) : 1 / 2 ≤ z.im := by
  obtain ⟨h0, hre, hn⟩ := hz
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg z.re]
  nlinarith

private lemma hk_line_bound {w : ℝ} {s : ℂ → ℂ} (hsd : DifferentiableOn ℂ s uhp) {γ : SL(2, ℤ)}
    (hv : CoeffsVanishAt w s γ false) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, 1 / 2 ≤ z.im → ‖slashR w s γ z‖ ≤ D := by
  obtain ⟨h, θ, hh, hper, hvan⟩ := hv
  have hd := hk_slashR_diff (w := w) hsd γ
  obtain ⟨-, -, hsum, hexp, -, -⟩ := qExpansion_quasiperiodic hh hd hper
  refine ⟨∑' n : ℤ, ‖qperCoeff (slashR w s γ) h (((n : ℝ) + θ) / h) 1‖ *
      Real.exp (-2 * π * (((n : ℝ) + θ) / h) * (1 / 2)),
    tsum_nonneg fun _ => by positivity, fun z hz => ?_⟩
  have hzU : z ∈ uhp := show 0 < z.im by linarith
  obtain ⟨hs1, hF⟩ := hexp z hzU
  rw [← hF.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs1).trans
    (hs1.tsum_le_tsum (fun n => ?_) (hsum (1 / 2) (by norm_num)))
  rw [norm_mul, hk_norm_ee_mul]
  by_cases hn : ((n : ℝ) + θ) / h < 0
  · rw [hvan n (by simpa using hn), norm_zero, zero_mul, zero_mul]
  · push_neg at hn
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hn) (sub_nonneg.2 hz)]

private lemma hk_bound_a {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {w : ℝ}
    (hw : 0 ≤ w) {lam : SL(2, ℤ) → ℂ} {s : ℂ → ℂ} (hs : s ∈ holoForms w Γ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SL(2, ℤ)), ∀ τ ∈ uhp,
      ‖slashR w s A τ‖ ≤ C * (1 + τ.im ^ (-w)) := by
  haveI := hΓ
  haveI : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  have hD := fun q : SL(2, ℤ) ⧸ Γ => hk_line_bound hs.1 (hs.2.2 (Quotient.out q)⁻¹)
  choose D hD0 hD using hD
  refine ⟨∑ q, D q, Finset.sum_nonneg fun q _ => hD0 q, fun A τ hτ => ?_⟩
  obtain ⟨B, z, hz, hAz⟩ := hk_fd_cover (hk_mob_mem A hτ)
  have hMz : mob (B⁻¹ * A) τ = z := by
    rw [(hk_mob_mul B⁻¹ A hτ).1, hAz, ← (hk_mob_mul B⁻¹ B hz.1).1, inv_mul_cancel, hk_mob_one]
  obtain ⟨⟨g, hg⟩, hgq⟩ := QuotientGroup.mk_out_eq_mul Γ B⁻¹
  have hB : B = g * (Quotient.out (QuotientGroup.mk B⁻¹ : SL(2, ℤ) ⧸ Γ))⁻¹ := by
    rw [hgq]; group
  have hτ' : 0 < τ.im := hτ
  rw [show A = B * (B⁻¹ * A) by group, hk_norm_slash_mul w s B _ hτ, hMz]
  conv_lhs => rw [hB, hk_norm_slash_Gamma hs.2.1 hg _ hz.1]
  calc _ ≤ (1 + τ.im ^ (-w)) * D (QuotientGroup.mk B⁻¹) :=
        mul_le_mul (hk_jpow_le hw _ hτ) (hD _ z (hk_fd_im hz)) (norm_nonneg _)
          (add_nonneg zero_le_one (Real.rpow_nonneg hτ'.le _))
    _ ≤ (1 + τ.im ^ (-w)) * ∑ q, D q := by
        gcongr
        exact Finset.single_le_sum (fun q _ => hD0 q) (Finset.mem_univ _)
    _ = _ := mul_comm _ _

private lemma hk_rpow_exp_bound {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) :
    ∃ K : ℝ, ∀ y : ℝ, 0 < y → y ^ p * Real.exp (-b * y) ≤ K := by
  set N := ⌈p⌉₊
  refine ⟨1 + (N.factorial : ℝ) / b ^ N, fun y hy => ?_⟩
  have h1 : y ^ p ≤ 1 + y ^ N := by
    rcases le_total y 1 with hy1 | hy1
    · have := Real.rpow_le_one hy.le hy1 hp
      linarith [pow_nonneg hy.le N]
    · have := Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil p)
      rw [Real.rpow_natCast] at this
      linarith
  have h2 : y ^ N * Real.exp (-b * y) ≤ (N.factorial : ℝ) / b ^ N := by
    have h := Real.pow_div_factorial_le_exp (b * y) (mul_pos hb hy).le N
    have hbN : 0 < b ^ N := pow_pos hb N
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [mul_pow, div_le_iff₀ hf] at h
    rw [le_div_iff₀ hbN]
    have hee : Real.exp (-b * y) * Real.exp (b * y) = 1 := by rw [← Real.exp_add]; simp
    calc y ^ N * Real.exp (-b * y) * b ^ N = (b ^ N * y ^ N) * Real.exp (-b * y) := by ring
      _ ≤ (Real.exp (b * y) * N.factorial) * Real.exp (-b * y) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = N.factorial := by linear_combination (N.factorial : ℝ) * hee
  have h3 : Real.exp (-b * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he := Real.exp_pos (-b * y)
  nlinarith

private lemma hk_line_bound_cusp {w : ℝ} (hw : 0 ≤ w) {s : ℂ → ℂ} (hsd : DifferentiableOn ℂ s uhp)
    {γ : SL(2, ℤ)} (hv : CoeffsVanishAt w s γ true) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, 1 / 2 ≤ z.im → z.im ^ (w / 2) * ‖slashR w s γ z‖ ≤ D := by
  obtain ⟨h, θ, hh, hper, hvan⟩ := hv
  have hd := hk_slashR_diff (w := w) hsd γ
  obtain ⟨-, -, hsum, hexp, -, -⟩ := qExpansion_quasiperiodic hh hd hper
  set ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / h with hνdef
  set c : ℤ → ℂ := fun n ↦ qperCoeff (slashR w s γ) h (ν n) 1 with hcdef
  set n₀ : ℤ := ⌊-θ⌋ + 1 with hn₀
  have hν₀ : 0 < ν n₀ := by
    simp only [hνdef, hn₀]; push_cast
    have := Int.lt_floor_add_one (-θ)
    exact div_pos (by linarith) hh
  have hνpos : ∀ n : ℤ, 0 < ν n → ν n₀ ≤ ν n := by
    intro n hn
    simp only [hνdef] at hn ⊢
    have h1 : -θ < n := by
      have := (div_pos_iff_of_pos_right hh).1 hn; linarith
    have h2 : ⌊-θ⌋ < n := Int.floor_lt.2 h1
    have h3 : n₀ ≤ n := by omega
    gcongr
  set S₁ := ∑' n : ℤ, ‖c n‖ * Real.exp (-2 * π * ν n * (1 / 2))
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ => by positivity
  obtain ⟨K, hK⟩ := hk_rpow_exp_bound (p := w / 2) (b := 2 * π * ν n₀) (by positivity)
    (by positivity)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ 1 ^ (w / 2) * Real.exp (-(2 * π * ν n₀) * 1)).trans
    (hK 1 one_pos)
  refine ⟨S₁ * Real.exp (2 * π * ν n₀ * (1 / 2)) * K, by positivity, fun z hz => ?_⟩
  have hzU : z ∈ uhp := show 0 < z.im by linarith
  obtain ⟨hs1, hF⟩ := hexp z hzU
  have hbound : ‖slashR w s γ z‖ ≤ S₁ * Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2)) := by
    rw [← hF.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    rw [← tsum_mul_right]
    refine hs1.tsum_le_tsum (fun n => ?_) ((hsum (1 / 2) (by norm_num)).mul_right _)
    show ‖c n * ee ((ν n : ℂ) * z)‖ ≤ ‖c n‖ * Real.exp (-2 * π * ν n * (1 / 2)) *
      Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2))
    rw [norm_mul, hk_norm_ee_mul, mul_assoc (‖c n‖), ← Real.exp_add]
    by_cases hn : 0 < ν n
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := hνpos n hn
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hz)]
    · have hc0 : c n = 0 := hvan n (by simpa using hn)
      rw [hc0]; simp
  have hp0 : 0 ≤ z.im ^ (w / 2) := Real.rpow_nonneg (by linarith) _
  calc z.im ^ (w / 2) * ‖slashR w s γ z‖
      ≤ z.im ^ (w / 2) * (S₁ * Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2))) :=
        mul_le_mul_of_nonneg_left hbound hp0
    _ = S₁ * Real.exp (2 * π * ν n₀ * (1 / 2)) *
          (z.im ^ (w / 2) * Real.exp (-(2 * π * ν n₀) * z.im)) := by
        rw [show -(2 * π * ν n₀) * (z.im - 1 / 2) = 2 * π * ν n₀ * (1 / 2) + -(2 * π * ν n₀) * z.im
          by ring, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK z.im (by linarith)) (by positivity)

private lemma hk_bound_c {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {w : ℝ}
    (hw : 0 ≤ w) {lam : SL(2, ℤ) → ℂ} {s : ℂ → ℂ} (hs : s ∈ cuspForms w Γ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SL(2, ℤ)), ∀ τ ∈ uhp,
      ‖slashR w s A τ‖ ≤ C * τ.im ^ (-w / 2) := by
  haveI := hΓ
  haveI : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  have hD := fun q : SL(2, ℤ) ⧸ Γ => hk_line_bound_cusp hw hs.1 (hs.2.2 (Quotient.out q)⁻¹)
  choose D hD0 hD using hD
  refine ⟨∑ q, D q, Finset.sum_nonneg fun q _ => hD0 q, fun A τ hτ => ?_⟩
  obtain ⟨B, z, hz, hAz⟩ := hk_fd_cover (hk_mob_mem A hτ)
  have hMz : mob (B⁻¹ * A) τ = z := by
    rw [(hk_mob_mul B⁻¹ A hτ).1, hAz, ← (hk_mob_mul B⁻¹ B hz.1).1, inv_mul_cancel, hk_mob_one]
  obtain ⟨⟨g, hg⟩, hgq⟩ := QuotientGroup.mk_out_eq_mul Γ B⁻¹
  have hB : B = g * (Quotient.out (QuotientGroup.mk B⁻¹ : SL(2, ℤ) ⧸ Γ))⁻¹ := by
    rw [hgq]; group
  have hτ' : 0 < τ.im := hτ
  have hzim : z.im = τ.im / ‖jAut (B⁻¹ * A) τ‖ ^ 2 := by
    rw [← hMz, hk_mob_im _ hτ, Complex.normSq_eq_norm_sq]
  have hj : 0 < ‖jAut (B⁻¹ * A) τ‖ := norm_pos_iff.2 (hk_jAut_ne_zero _ hτ)
  have hX : ‖slashR w s B z‖ =
      ‖slashR w s (Quotient.out (QuotientGroup.mk B⁻¹ : SL(2, ℤ) ⧸ Γ))⁻¹ z‖ := by
    conv_lhs => rw [hB]
    exact hk_norm_slash_Gamma hs.2.1 hg _ hz.1
  rw [show A = B * (B⁻¹ * A) by group, hk_norm_slash_mul w s B _ hτ, hMz, hX]
  set X := ‖slashR w s (Quotient.out (QuotientGroup.mk B⁻¹ : SL(2, ℤ) ⧸ Γ))⁻¹ z‖
  set J := ‖jAut (B⁻¹ * A) τ‖
  have hkey : J ^ (-w) * X = τ.im ^ (-w / 2) * (z.im ^ (w / 2) * X) := by
    rw [hzim, Real.div_rpow hτ'.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hj.le,
      Real.rpow_neg hj.le, show -w / 2 = -(w / 2) by ring, Real.rpow_neg hτ'.le]
    push_cast
    have h1 : 0 < τ.im ^ (w / 2) := Real.rpow_pos_of_pos hτ' _
    have h2 : 0 < J ^ (2 * (w / 2)) := Real.rpow_pos_of_pos hj _
    rw [show 2 * (w / 2) = w by ring] at h2 ⊢
    field_simp
  rw [hkey]
  calc τ.im ^ (-w / 2) * (z.im ^ (w / 2) * X) ≤ τ.im ^ (-w / 2) * D (QuotientGroup.mk B⁻¹) :=
        mul_le_mul_of_nonneg_left (hD _ z (hk_fd_im hz)) (Real.rpow_nonneg hτ'.le _)
    _ ≤ τ.im ^ (-w / 2) * ∑ q, D q := by
        gcongr
        exact Finset.single_le_sum (fun q _ => hD0 q) (Finset.mem_univ _)
    _ = _ := mul_comm _ _

private lemma hk_coeff {w : ℝ} {s : ℂ → ℂ} (hsd : DifferentiableOn ℂ s uhp) {C : ℝ}
    {φ : ℝ → ℝ} (hb : ∀ (A : SL(2, ℤ)), ∀ τ ∈ uhp, ‖slashR w s A τ‖ ≤ C * φ τ.im)
    (A : SL(2, ℤ)) {h θ : ℝ} (hh : 0 < h) (hper : QuasiPeriodic (slashR w s A) h θ) (n : ℤ)
    (hν : 0 < ((n : ℝ) + θ) / h) :
    ‖qperCoeff (slashR w s A) h (((n : ℝ) + θ) / h) 1‖ ≤
      Real.exp (2 * π) * (C * φ (1 / (((n : ℝ) + θ) / h))) := by
  have hd := hk_slashR_diff (w := w) hsd A
  obtain ⟨-, hc, -⟩ := qExpansion_quasiperiodic hh hd hper
  set v := 1 / (((n : ℝ) + θ) / h) with hv
  have hv0 : 0 < v := one_div_pos.2 hν
  have := hc n (v := v) (M := C * φ v) hv0 (fun u => by
      have him : ((u : ℂ) + (v : ℂ) * I).im = v := by simp
      have := hb A ((u : ℂ) + (v : ℂ) * I) (show 0 < ((u : ℂ) + (v : ℂ) * I).im by rw [him]; exact hv0)
      rwa [him] at this)
  refine this.trans (le_of_eq ?_)
  have hnθ : (n : ℝ) + θ ≠ 0 := by
    intro h0; rw [h0, zero_div] at hν; exact lt_irrefl _ hν
  congr 2
  simp only [hv]
  field_simp

/-! ### Row 9.2.10: growth of holomorphic forms and coefficient bounds (`p8:lem:hecke`) -/

/-- **Lemma 9.2.10** (`p8:lem:hecke`). Let `Γ` have finite index, `w ≥ 0`, `s` holomorphic on `ℍ`
with `s ‖_w γ = λ(γ) s`, `|λ| = 1`, for `γ ∈ Γ`, and suppose the expansion of `s ‖_w A` has no
negative exponent at every cusp. Then `|s‖_w A (u + iy)| ≤ C (1 + y^{-w})` for all `A`, and the
expansion coefficients satisfy `|c(ν)| ≤ C' (1 + ν^w)` for `ν > 0`. If all exponents are
positive (a cusp form), `|s‖_w A| ≤ C y^{-w/2}` and `|c(ν)| ≤ C' ν^{w/2}`. -/
theorem growth_bound_holomorphic_form {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {w : ℝ}
    (hw : 0 ≤ w) {lam : SL(2, ℤ) → ℂ} {s : ℂ → ℂ} (hs : s ∈ holoForms w Γ lam) :
    (∃ C : ℝ, ∀ (A : SL(2, ℤ)), ∀ τ ∈ uhp,
      ‖slashR w s A τ‖ ≤ C * (1 + τ.im ^ (-w))) ∧
    (∃ C' : ℝ, ∀ (A : SL(2, ℤ)) {h θ : ℝ}, 0 < h → QuasiPeriodic (slashR w s A) h θ →
      ∀ n : ℤ, 0 < ((n : ℝ) + θ) / h →
        ‖qperCoeff (slashR w s A) h (((n : ℝ) + θ) / h) 1‖ ≤
          C' * (1 + (((n : ℝ) + θ) / h) ^ w)) ∧
    (s ∈ cuspForms w Γ lam →
      (∃ C : ℝ, ∀ (A : SL(2, ℤ)), ∀ τ ∈ uhp, ‖slashR w s A τ‖ ≤ C * τ.im ^ (-w / 2)) ∧
      (∃ C' : ℝ, ∀ (A : SL(2, ℤ)) {h θ : ℝ}, 0 < h → QuasiPeriodic (slashR w s A) h θ →
        ∀ n : ℤ, 0 < ((n : ℝ) + θ) / h →
          ‖qperCoeff (slashR w s A) h (((n : ℝ) + θ) / h) 1‖ ≤
            C' * (((n : ℝ) + θ) / h) ^ (w / 2))) := by
  obtain ⟨C, -, hC⟩ := hk_bound_a hΓ hw hs
  have hinv : ∀ {x : ℝ} (y : ℝ), 0 < x → (1 / x) ^ (-y) = x ^ y := fun {x} y hx => by
    rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  refine ⟨⟨C, hC⟩, ⟨Real.exp (2 * π) * C, fun A h θ hh hper n hν => ?_⟩, fun hcusp => ?_⟩
  · have := hk_coeff hs.1 (φ := fun y => 1 + y ^ (-w)) hC A hh hper n hν
    simp only [hinv w hν] at this
    linarith
  · obtain ⟨C₂, -, hC₂⟩ := hk_bound_c hΓ hw hcusp
    refine ⟨⟨C₂, hC₂⟩, ⟨Real.exp (2 * π) * C₂, fun A h θ hh hper n hν => ?_⟩⟩
    have := hk_coeff hcusp.1 (φ := fun y => y ^ (-w / 2)) hC₂ A hh hper n hν
    simp only [neg_div, hinv (w / 2) hν] at this
    linarith

/-! ### Row 9.2.11: the incomplete Gamma function (`p8:lem:incgamma`) -/

/-! ### Proof of row 9.2.11 (`p8:lem:incgamma`) -/

private lemma incGamma_integrand_cont (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ici x) :=
  ((continuousOn_id.rpow_const fun _t ht ↦ Or.inl (ne_of_gt (lt_of_lt_of_le hx ht)))).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma incGamma_integrable (s : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) := by
  refine integrable_of_isBigO_exp_neg (b := 1 / 2) (by norm_num) (incGamma_integrand_cont s hx) ?_
  have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s - 1) (1 / 2) (by norm_num)).isBigO_one ℝ
  have := hg.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ Real.exp (-(1 / 2) * t)) atTop)
  refine this.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by simp)
  simp only
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma incGamma_split (s : ℝ) {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    incGamma s y = incGamma s a - ∫ t in a..y, t ^ (s - 1) * Real.exp (-t) := by
  have hI := incGamma_integrable s ha
  have hunion : Ioi a = Ioc a y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hay).symm
  have hdisj : Disjoint (Ioc a y) (Ioi y) := Ioc_disjoint_Ioi le_rfl
  unfold incGamma
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
    (hI.mono_set (Ioi_subset_Ioi hay)), intervalIntegral.integral_of_le hay]
  ring

private lemma incGamma_hasDerivAt' (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (incGamma s) (-(x ^ (s - 1) * Real.exp (-x))) x := by
  set f : ℝ → ℝ := fun t ↦ t ^ (s - 1) * Real.exp (-t)
  have ha : 0 < x / 2 := by linarith
  have hcont : ContinuousAt f x :=
    (incGamma_integrand_cont s ha).continuousAt (Ici_mem_nhds (by linarith))
  have hii : IntervalIntegrable f volume (x / 2) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((incGamma_integrable s ha).mono_set Ioc_subset_Ioi_self)
  have hFTC : HasDerivAt (fun y ↦ ∫ t in x / 2..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hii
      ((incGamma_integrand_cont s ha).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici x
        |>.filter_mono (by
          rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds (by linarith))])) hcont
  have hev : (fun y ↦ incGamma s (x / 2) - ∫ t in x / 2..y, f t) =ᶠ[𝓝 x] incGamma s := by
    filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with y hy
    exact (incGamma_split s ha (le_of_lt hy)).symm
  exact ((hasDerivAt_const x _).sub hFTC).congr_of_eventuallyEq hev.symm |>.congr_deriv
    (by simp [f])

private lemma incGamma_pos (s : ℝ) {x : ℝ} (hx : 0 < x) : 0 < incGamma s x := by
  have hI := incGamma_integrable s hx
  have h1 : 0 < ∫ t in x..x + 1, t ^ (s - 1) * Real.exp (-t) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hI.mono_set Ioc_subset_Ioi_self)) (fun t ht ↦ ?_)
      (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _) (Real.exp_pos _)
  have h2 : 0 ≤ incGamma s (x + 1) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _) (Real.exp_pos _).le
  rw [incGamma_split s hx (by linarith : x ≤ x + 1)] at h2
  linarith

private lemma incGamma_key {a x t : ℝ} (hx : 0 < x) (hxa : 2 * a ≤ x) (hxt : x ≤ t) :
    t ^ a * Real.exp (-t) ≤ x ^ a * Real.exp (-x / 2) * Real.exp (-(1 / 2) * t) := by
  have ht : 0 < t := lt_of_lt_of_le hx hxt
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log t - Real.log x ≤ (t - x) / x := by
    rw [← Real.log_div ht.ne' hx.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ht hx)
    rw [div_sub_one hx.ne'] at this
    exact this
  have hlog0 : 0 ≤ Real.log t - Real.log x := sub_nonneg.2 (Real.log_le_log hx hxt)
  rcases le_or_gt a 0 with ha | ha
  · nlinarith
  · have h1 : a * ((t - x) / x) ≤ (t - x) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hx (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    nlinarith

/-- **Lemma 9.2.11 (a)** (`p8:lem:incgamma`). For `s ∈ ℝ`, `x > 0` the integral defining
`Γ(s, x)` converges, `Γ(s, x) > 0`, and `x ↦ Γ(s, x)` is `C¹` on `(0, ∞)` with
`∂_x Γ(s, x) = -x^{s-1} e^{-x}`. -/
theorem incGamma_hasDerivAt (s : ℝ) :
    (∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x)) ∧
    (∀ x : ℝ, 0 < x → 0 < incGamma s x) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt (incGamma s) (-(x ^ (s - 1) * Real.exp (-x))) x) ∧
    ContDiffOn ℝ 1 (incGamma s) (Ioi 0) := by
  refine ⟨fun x hx ↦ incGamma_integrable s hx, fun x hx ↦ incGamma_pos s hx,
    fun x hx ↦ incGamma_hasDerivAt' s hx, ?_⟩
  have hd : EqOn (deriv (incGamma s)) (fun x ↦ -(x ^ (s - 1) * Real.exp (-x))) (Ioi 0) :=
    fun x hx ↦ (incGamma_hasDerivAt' s hx).deriv
  have hc : ContinuousOn (fun x : ℝ ↦ -(x ^ (s - 1) * Real.exp (-x))) (Ioi 0) :=
    ((continuousOn_id.rpow_const fun _t ht ↦ Or.inl (ne_of_gt ht)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).neg
  have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := 0) (f := incGamma s)
    isOpen_Ioi).2 ⟨fun x hx ↦ (incGamma_hasDerivAt' s hx).differentiableAt.differentiableWithinAt,
      by simp, (contDiffOn_zero.2 hc).congr hd⟩
  simpa using this

/-- **Lemma 9.2.11 (b)** (`p8:lem:incgamma`). For every `x₀ > 0` there is `C_{s,x₀}` with
`Γ(s, x) ≤ C_{s,x₀} x^{s-1} e^{-x}` for all `x ≥ x₀`. -/
theorem incGamma_le (s : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, ∀ x : ℝ, x₀ ≤ x → incGamma s x ≤ C * (x ^ (s - 1) * Real.exp (-x)) := by
  set a := s - 1 with ha
  set X := max x₀ (2 * a) with hXdef
  have hX0 : 0 < X := lt_of_lt_of_le hx₀ (le_max_left _ _)
  set m := min (x₀ ^ a) (X ^ a) * Real.exp (-X) with hmdef
  have hm : 0 < m :=
    mul_pos (lt_min (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_pos_of_pos hX0 _)) (Real.exp_pos _)
  refine ⟨max 2 (incGamma s x₀ / m), fun x hx ↦ ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hpos : 0 < x ^ a * Real.exp (-x) := mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.exp_pos _)
  by_cases hxX : X ≤ x
  · have h2a : 2 * a ≤ x := le_trans (le_max_right _ _) hxX
    have hb : incGamma s x ≤ 2 * (x ^ a * Real.exp (-x)) := by
      unfold incGamma
      calc ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t)
          ≤ ∫ t in Ioi x, x ^ a * Real.exp (-x / 2) * Real.exp (-(1 / 2) * t) :=
            setIntegral_mono_on (incGamma_integrable s hxpos)
              ((exp_neg_integrableOn_Ioi x (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
              measurableSet_Ioi fun t ht ↦ incGamma_key hxpos h2a (le_of_lt ht)
        _ = x ^ a * Real.exp (-x / 2) * (-Real.exp (-(1 / 2) * x) / (-(1 / 2))) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
        _ = 2 * (x ^ a * Real.exp (-x)) := by
            rw [show -Real.exp (-(1 / 2) * x) / (-(1 / 2)) = 2 * Real.exp (-x / 2) by
              rw [show -(1 / 2) * x = -x / 2 by ring]; ring]
            rw [show x ^ a * Real.exp (-x / 2) * (2 * Real.exp (-x / 2)) =
              2 * (x ^ a * (Real.exp (-x / 2) * Real.exp (-x / 2))) by ring, ← Real.exp_add]
            congr 3; ring
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · push Not at hxX
    have hmono : incGamma s x ≤ incGamma s x₀ :=
      setIntegral_mono_set (incGamma_integrable s hx₀)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans hx₀ ht)) _) (Real.exp_pos _).le)
        (Eventually.of_forall fun t ht ↦ Ioi_subset_Ioi hx ht)
    have hlow : m ≤ x ^ a * Real.exp (-x) := by
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (Real.rpow_nonneg hxpos.le _)
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hx₀.le hx ha0)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hxpos hxX.le ha0.le)
    have hG0 : 0 < incGamma s x₀ := incGamma_pos s hx₀
    have h3 : incGamma s x₀ ≤ incGamma s x₀ / m * (x ^ a * Real.exp (-x)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hlow hG0.le
    exact hmono.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le))

/-! Row 9.2.12 (`p8:prop:fourier`, `HarmonicMaassForm.fourier`) is stated and proved below,
after row 9.3.2, whose `xiOperator_slash` its proof uses. -/

/-! ### Proof of row 9.3.2 (`p8:lem:xibasic`) -/

section XiBasic

private lemma ubar_const_mul (c : ℂ) (g : ℂ → ℂ) (τ : ℂ) :
    LerchSums.wirtingerUBar (fun z ↦ c * g z) τ = c * LerchSums.wirtingerUBar g τ := by
  by_cases hg : DifferentiableAt ℝ g τ
  · simp only [LerchSums.wirtingerUBar]
    rw [fderiv_const_mul hg]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · by_cases hc : c = 0
    · subst hc; simp [LerchSums.wirtingerUBar]
    · have hcg : ¬ DifferentiableAt ℝ (fun z ↦ c * g z) τ := fun h ↦ hg (by
        have := h.const_mul c⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using this)
      simp only [LerchSums.wirtingerUBar, fderiv_zero_of_not_differentiableAt hg,
        fderiv_zero_of_not_differentiableAt hcg]
      simp

private lemma ubar_mul_holo {h g : ℂ → ℂ} {τ : ℂ} (hh : DifferentiableAt ℂ h τ)
    (hg : DifferentiableAt ℝ g τ) :
    LerchSums.wirtingerUBar (fun z ↦ h z * g z) τ = h τ * LerchSums.wirtingerUBar g τ := by
  have hhR : DifferentiableAt ℝ h τ := hh.restrictScalars ℝ
  have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hh
  simp only [LerchSums.wirtingerUBar] at h0 ⊢
  rw [show (fun z ↦ h z * g z) = h * g from rfl, fderiv_mul hhR hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination (g τ) * h0

private lemma ubar_comp_holo {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f (g τ))
    (hg : DifferentiableAt ℂ g τ) :
    LerchSums.wirtingerUBar (fun z ↦ f (g z)) τ = conj (deriv g τ) * LerchSums.wirtingerUBar f (g τ) := by
  have hgR := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hc := hf.hasFDerivAt.comp τ hgR
  simp only [LerchSums.wirtingerUBar]
  rw [show (fun z ↦ f (g z)) = f ∘ g from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  rw [LerchSums.realLinear_apply (fderiv ℝ f (g τ)) (deriv g τ),
    LerchSums.realLinear_apply (fderiv ℝ f (g τ)) (I * deriv g τ)]
  have hconj : conj (deriv g τ) = ((deriv g τ).re : ℂ) - ((deriv g τ).im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hconj]
  simp only [one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, sub_zero, zero_add]
  push_cast
  linear_combination ((deriv g τ).im : ℂ) * fderiv ℝ f (g τ) I / 2 * I_sq

private lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private lemma jAut_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : jAut γ τ ≠ 0 := by
  intro h
  have hτ' : 0 < τ.im := hτ
  have him := congrArg Complex.im h
  simp [jAut] at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h
    simp [jAut, hc] at hre
    have := det_SL γ
    rw [show (γ 1 1 : ℂ) = 0 by exact_mod_cast hre, show (γ 1 0 : ℂ) = 0 by exact_mod_cast hc]
      at this
    simp at this
  · linarith

private lemma mob_im (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    (mob γ τ).im = τ.im / Complex.normSq (jAut γ τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [mob, Complex.div_im]
  simp only [jAut, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * hdet

private lemma mob_mem (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : mob γ τ ∈ uhp := by
  show 0 < (mob γ τ).im
  rw [mob_im γ hτ]
  exact div_pos hτ (Complex.normSq_pos.2 (jAut_ne_zero γ hτ))

private lemma hasDerivAt_mob (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    HasDerivAt (mob γ) (1 / jAut γ τ ^ 2) τ := by
  have hj := jAut_ne_zero γ hτ
  have h1 : HasDerivAt (fun z : ℂ ↦ (γ 0 0 : ℂ) * z + γ 0 1) (γ 0 0 : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (jAut γ) (γ 1 0 : ℂ) τ := by
    unfold jAut
    simpa using ((hasDerivAt_id τ).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  refine (h1.div h2 hj).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hj) (pow_ne_zero 2 hj)]
  have := det_SL γ
  simp only [jAut] at hj ⊢
  linear_combination ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * this

private lemma differentiableAt_jAut_cpow (γ : SL(2, ℤ)) (s : ℂ) {τ : ℂ} (hτ : τ ∈ uhp) :
    DifferentiableAt ℂ (fun z ↦ jAut γ z ^ s) τ := by
  by_cases hc : (γ 1 0 : ℂ) = 0
  · have : (fun z ↦ jAut γ z ^ s) = fun _ ↦ (γ 1 1 : ℂ) ^ s := by
      funext z; simp [jAut, hc]
    rw [this]; exact differentiableAt_const _
  · have hτ' : 0 < τ.im := hτ
    have hslit : jAut γ τ ∈ Complex.slitPlane := by
      refine Or.inr ?_
      simp only [jAut, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      exact mul_ne_zero (by exact_mod_cast hc) hτ'.ne'
    have hd : DifferentiableAt ℂ (jAut γ) τ := by unfold jAut; fun_prop
    exact hd.cpow (differentiableAt_const _) hslit

/-- `\overline{j^{-κ}} = j^{κ} |j|^{-2κ}` for real `κ` and `j ≠ 0` (no branch condition). -/
private lemma conj_cpow_neg {j : ℂ} (hj : j ≠ 0) (κ : ℝ) :
    conj (j ^ (-(κ : ℂ))) = j ^ (κ : ℂ) * ((Complex.normSq j ^ (-κ) : ℝ) : ℂ) := by
  have hn : 0 < Complex.normSq j := Complex.normSq_pos.2 hj
  rw [cpow_def_of_ne_zero hj, cpow_def_of_ne_zero hj, ← Complex.exp_conj,
    Real.rpow_def_of_pos hn, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hlog : Real.log (Complex.normSq j) = 2 * Real.log ‖j‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  apply Complex.ext
  · simp [Complex.log_re, hlog]; ring
  · simp [Complex.log_im]

private lemma xi_congr {κ : ℝ} {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) :
    xiOperator κ f τ = xiOperator κ g τ := by
  simp only [xiOperator, LerchSums.wirtingerUBar, h.fderiv_eq]

private lemma xi_const_mul (κ : ℝ) (c : ℂ) (f : ℂ → ℂ) (τ : ℂ) :
    xiOperator κ (fun z ↦ c * f z) τ = conj c * xiOperator κ f τ := by
  simp only [xiOperator, ubar_const_mul, map_mul]
  ring

private lemma xi_slashR (κ : ℝ) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f uhp) (γ : SL(2, ℤ))
    {τ : ℂ} (hτ : τ ∈ uhp) :
    xiOperator κ (slashR κ f γ) τ = slashR (2 - κ) (xiOperator κ f) γ τ := by
  have hopen : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hj := jAut_ne_zero γ hτ
  have hm := mob_mem γ hτ
  have hfd : DifferentiableAt ℝ f (mob γ τ) :=
    (hf.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hm)
  have hmd := hasDerivAt_mob γ hτ
  have hgd : DifferentiableAt ℝ (fun z ↦ f (mob γ z)) τ :=
    hfd.comp τ (hmd.differentiableAt.restrictScalars ℝ)
  have hubar : LerchSums.wirtingerUBar (slashR κ f γ) τ =
      jAut γ τ ^ (-(κ : ℂ)) * (conj (1 / jAut γ τ ^ 2) * LerchSums.wirtingerUBar f (mob γ τ)) := by
    rw [show slashR κ f γ = fun z ↦ jAut γ z ^ (-(κ : ℂ)) * f (mob γ z) from rfl,
      ubar_mul_holo (differentiableAt_jAut_cpow γ _ hτ) hgd,
      ubar_comp_holo hfd hmd.differentiableAt, hmd.deriv]
  have hτ' : 0 < τ.im := hτ
  simp only [xiOperator, slashR]
  rw [hubar, mob_im γ hτ, Real.div_rpow hτ'.le (Complex.normSq_nonneg _)]
  simp only [map_mul, map_div₀, map_one, map_pow, conj_conj]
  rw [conj_cpow_neg hj κ, show -(((2 - κ : ℝ)) : ℂ) = (κ : ℂ) + (-2 : ℂ) by push_cast; ring,
    cpow_add _ _ hj, show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast,
    Real.rpow_neg (Complex.normSq_nonneg _)]
  have hnq : Complex.normSq (jAut γ τ) ^ κ ≠ 0 :=
    (Real.rpow_pos_of_pos (Complex.normSq_pos.2 hj) κ).ne'
  push_cast
  field_simp
  try ring

private lemma conj_slashFactor (k2 : ℤ) (γ : SL(2, ℤ)) :
    conj (slashFactor k2 γ) = slashFactor (4 - k2) γ := by
  have hev : Even (4 - k2) ↔ Even k2 := by
    rw [Int.even_sub]; simp [show Even (4 : ℤ) from ⟨2, by norm_num⟩]
  simp only [slashFactor, hev]
  split_ifs with h
  · simp
  · rw [map_mul, map_zpow₀, map_intCast]
    congr 1
    unfold FifthOrderVector.Theta.epsD
    split_ifs
    · simp
    · rw [Complex.conj_I, zpow_sub₀ I_ne_zero, show I ^ (4 : ℤ) = 1 by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, I_pow_four], one_div,
        ← inv_zpow, Complex.inv_I]

end XiBasic

/-! ### Row 9.3.2: `ξ` is antilinear and shifts the weight (`p8:lem:xibasic`) -/

/-- **Lemma 9.3.2** (`p8:lem:xibasic`). For real `κ`, smooth `f` and `γ ∈ SL₂(ℤ)`:
`ξ_κ (f ‖_κ γ) = (ξ_κ f) ‖_{2-κ} γ`; the same for the slash of `p8:def:slash` with `k = k2/2`
(for `k ∉ ℤ`, `γ ∈ Γ₀(4)`); consequently a multiplier `λ` becomes `\overline{λ}`; and `ξ_κ` is
antilinear. -/
theorem xiOperator_slash :
    (∀ (κ : ℝ) {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f uhp → ∀ (γ : SL(2, ℤ)), ∀ τ ∈ uhp,
      xiOperator κ (slashR κ f γ) τ = slashR (2 - κ) (xiOperator κ f) γ τ) ∧
    (∀ (k2 : ℤ) {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f uhp → ∀ (γ : SL(2, ℤ)),
      (Odd k2 → γ ∈ CongruenceSubgroup.Gamma0 4) → ∀ τ ∈ uhp,
      xiOperator ((k2 : ℝ) / 2) (slash k2 f γ) τ =
        slash (4 - k2) (xiOperator ((k2 : ℝ) / 2) f) γ τ) ∧
    (∀ (κ : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) {f : ℂ → ℂ},
      ContDiffOn ℝ ∞ f uhp → HasWeightMultiplier κ Γ lam f →
      HasWeightMultiplier (2 - κ) Γ (fun γ ↦ conj (lam γ)) (xiOperator κ f)) ∧
    (∀ (κ : ℝ) (c : ℂ) {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f uhp → ∀ τ ∈ uhp,
      xiOperator κ (fun z ↦ c * f z) τ = conj c * xiOperator κ f τ) := by
  have hopen : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun κ f hf γ τ hτ ↦ xi_slashR κ hf γ hτ, ?_, ?_,
    fun κ c f _ τ _ ↦ xi_const_mul κ c f τ⟩
  · intro k2 f hf γ _ τ hτ
    have hsl : slash k2 f γ = fun z ↦ slashFactor k2 γ * slashR ((k2 : ℝ) / 2) f γ z := by
      funext z; simp only [slash, slashR]; push_cast; ring
    have hsl' : slash (4 - k2) (xiOperator ((k2 : ℝ) / 2) f) γ τ =
        slashFactor (4 - k2) γ * slashR (2 - (k2 : ℝ) / 2) (xiOperator ((k2 : ℝ) / 2) f) γ τ := by
      simp only [slash, slashR]; push_cast; ring_nf
    rw [hsl, xi_const_mul, xi_slashR _ hf γ hτ, hsl', conj_slashFactor]
  · intro κ Γ lam f hf hlam γ hγ
    obtain ⟨hn, hl⟩ := hlam γ hγ
    refine ⟨by rw [Complex.norm_conj]; exact hn, fun τ hτ ↦ ?_⟩
    rw [← xi_slashR κ hf γ hτ, ← xi_const_mul]
    apply xi_congr
    filter_upwards [hopen.mem_nhds hτ] with z hz using hl z hz

/-! ### Proof of row 9.2.12 (`p8:prop:fourier`) -/

private lemma hf_conjT_entries (A : SL(2, ℤ)) (m : ℤ) :
    (A * ModularGroup.T ^ m * A⁻¹) 0 0 = 1 - A 0 0 * A 1 0 * m ∧
    (A * ModularGroup.T ^ m * A⁻¹) 0 1 = A 0 0 ^ 2 * m ∧
    (A * ModularGroup.T ^ m * A⁻¹) 1 0 = -(A 1 0 ^ 2 * m) ∧
    (A * ModularGroup.T ^ m * A⁻¹) 1 1 = 1 + A 0 0 * A 1 0 * m := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.prop; rw [Matrix.det_fin_two] at this; exact this
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    ModularGroup.coe_T_zpow, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  exact ⟨by linear_combination hdet, by ring, by ring, by linear_combination hdet⟩

private lemma hf_exists_conjT_mem {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) (A : SL(2, ℤ)) :
    ∃ n : ℕ, 1 ≤ n ∧ A * ModularGroup.T ^ (n : ℤ) * A⁻¹ ∈ Γ := by
  haveI : Finite (SL(2, ℤ) ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  let f : ℕ → SL(2, ℤ) ⧸ Γ := fun k => (A * ModularGroup.T ^ (k : ℤ) * A⁻¹ : SL(2, ℤ))
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hmem := QuotientGroup.eq.1 h
  have e : (A * ModularGroup.T ^ (i : ℤ) * A⁻¹)⁻¹ * (A * ModularGroup.T ^ (j : ℤ) * A⁻¹) =
      A * ModularGroup.T ^ ((j : ℤ) - i) * A⁻¹ := by
    rw [zpow_sub]; group
  rw [e] at hmem
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have : ((j - i : ℕ) : ℤ) = (j : ℤ) - i := by omega
    rw [this]; exact hmem
  · refine ⟨i - j, by omega, ?_⟩
    have : ((i - j : ℕ) : ℤ) = -((j : ℤ) - i) := by omega
    rw [this, show A * ModularGroup.T ^ (-((j : ℤ) - i)) * A⁻¹ =
      (A * ModularGroup.T ^ ((j : ℤ) - i) * A⁻¹)⁻¹ by rw [zpow_neg]; group]
    exact Γ.inv_mem hmem

/-- Slashing by `A Tⁿ` is translating by `n`. -/
private lemma hf_slash_AT (w : ℝ) (f : ℂ → ℂ) (A : SL(2, ℤ)) (n : ℤ) (τ : ℂ) :
    slashR w f (A * ModularGroup.T ^ n) τ = slashR w f A (τ + n) := by
  have hj : jAut (A * ModularGroup.T ^ n) τ = jAut A (τ + n) := by
    simp only [jAut, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    push_cast; ring
  have hm : mob (A * ModularGroup.T ^ n) τ = mob A (τ + n) := by
    unfold mob; rw [hj]
    congr 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    push_cast; ring
  unfold slashR; rw [hj, hm]

/-- `(ab)^{-w} a^w b^w` takes one of the three values `e(wk)`, `k ∈ {-1, 0, 1}`. -/
private lemma hf_cpow_cocycle {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) :
    ∃ k : ℤ, k ∈ ({-1, 0, 1} : Set ℤ) ∧
      (a * b) ^ (-(w : ℂ)) * a ^ (w : ℂ) * b ^ (w : ℂ) = cexp (w * k * (2 * π * I)) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have he : cexp (Complex.log a + Complex.log b) = cexp (Complex.log (a * b)) := by
    rw [Complex.exp_add, Complex.exp_log ha, Complex.exp_log hb, Complex.exp_log hab]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨k, ?_, ?_⟩
  · have him : a.arg + b.arg = (a * b).arg + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa [Complex.log_im] using this
    have h1 := Complex.neg_pi_lt_arg a; have h2 := Complex.arg_le_pi a
    have h3 := Complex.neg_pi_lt_arg b; have h4 := Complex.arg_le_pi b
    have h5 := Complex.neg_pi_lt_arg (a * b); have h6 := Complex.arg_le_pi (a * b)
    have hpi := Real.pi_pos
    have hk1 : (k : ℝ) < 2 := by nlinarith
    have hk2 : (-2 : ℝ) < k := by nlinarith
    have : k < 2 := by exact_mod_cast hk1
    have : -2 < k := by exact_mod_cast hk2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rw [Complex.cpow_def_of_ne_zero hab, Complex.cpow_def_of_ne_zero ha,
      Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (w : ℂ) * hk

private lemma hf_uhp_preconnected : IsPreconnected uhp :=
  (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected

/-- A form with a unitary multiplier on a subgroup of finite index is quasi-periodic at
every cusp. -/
private lemma hf_quasiPeriodic {w : ℝ} {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ} (hf : HasWeightMultiplier w Γ lam f) (A : SL(2, ℤ)) :
    ∃ h θ : ℝ, 0 < h ∧ QuasiPeriodic (slashR w f A) h θ := by
  obtain ⟨n, hn, hγ⟩ := hf_exists_conjT_mem hΓ A
  set γ := A * ModularGroup.T ^ (n : ℤ) * A⁻¹ with hγdef
  have hγA : γ * A = A * ModularGroup.T ^ (n : ℤ) := by rw [hγdef]; group
  set c : ℂ → ℂ := fun τ ↦ jAut (γ * A) τ ^ (-(w : ℂ)) * jAut γ (mob A τ) ^ (w : ℂ) *
    jAut A τ ^ (w : ℂ) with hcdef
  have hrel : ∀ τ ∈ uhp, slashR w f A (τ + (n : ℂ)) = (lam γ * c τ) * slashR w f A τ := by
    intro τ hτ
    have := hk_slash_mul_rel hf hγ (fun _ => rfl) A hτ
    have h2 : slashR w f (γ * A) τ = slashR w f A (τ + (n : ℂ)) := by
      rw [hγA, hf_slash_AT, Int.cast_natCast]
    rw [h2] at this
    simpa [hcdef, mul_assoc] using this
  -- `c` is continuous and takes finitely many values
  have hcc : ContinuousOn c uhp := by
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    refine ((((hk_differentiableAt_jAut_cpow (γ * A) _ hτ).continuousAt).mul ?_).mul
      (hk_differentiableAt_jAut_cpow A _ hτ).continuousAt)
    exact ((hk_differentiableAt_jAut_cpow γ _ (hk_mob_mem A hτ)).comp τ
      (hk_hasDerivAt_mob A hτ).differentiableAt).continuousAt
  set T : Set ℂ := (fun k : ℤ ↦ cexp (w * k * (2 * π * I))) '' ({-1, 0, 1} : Set ℤ)
  have hTf : T.Finite := (Set.toFinite _).image _
  have hcT : MapsTo c uhp T := by
    intro τ hτ
    obtain ⟨k, hk, he⟩ := hf_cpow_cocycle (hk_jAut_ne_zero γ (hk_mob_mem A hτ))
      (hk_jAut_ne_zero A hτ) w
    refine ⟨k, hk, ?_⟩
    simp only [hcdef]
    rw [(hk_mob_mul γ A hτ).2]
    exact he.symm
  haveI : Finite T := hTf.to_subtype
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  have hconst : ∀ τ ∈ uhp, c τ = c I := fun τ hτ =>
    hf_uhp_preconnected.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2 inferInstance) hcc hcT hτ hI
  -- the phase
  have hc1 : ‖lam γ * c I‖ = 1 := by
    rw [norm_mul, (hf γ hγ).1, one_mul]
    obtain ⟨k, -, hk⟩ := hcT hI
    rw [← hk, Complex.norm_exp]
    simp
  refine ⟨n, Complex.arg (lam γ * c I) / (2 * π), by exact_mod_cast hn, fun τ hτ => ?_⟩
  rw [Complex.ofReal_natCast, hrel τ hτ, hconst τ hτ]
  congr 1
  have hz : cexp (Complex.arg (lam γ * c I) * I) = lam γ * c I := by
    have := Complex.norm_mul_exp_arg_mul_I (lam γ * c I)
    rwa [hc1, Complex.ofReal_one, one_mul] at this
  symm
  unfold ee
  rw [show 2 * π * I * ((Complex.arg (lam γ * c I) / (2 * π) : ℝ) : ℂ) =
    Complex.arg (lam γ * c I) * I by push_cast; field_simp, hz]

private lemma hf_uhp_open : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im

private lemma hf_line_mem {t v : ℝ} (hv : 0 < v) : (t : ℂ) + (v : ℂ) * I ∈ uhp := by
  show 0 < ((t : ℂ) + (v : ℂ) * I).im; simpa using hv

private lemma hf_norm_ee_real' (μ t : ℝ) : ‖ee ((μ : ℂ) * (t : ℂ))‖ = 1 := by
  unfold ee; rw [Complex.norm_exp]; simp

private lemma hf_cont_line {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ uhp) (μ : ℝ) {v : ℝ} (hv : 0 < v)
    (h : ℝ) : ContinuousOn (fun t : ℝ ↦ Φ ((t : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ)))
      (uIcc 0 h) := by
  refine ContinuousOn.mul ?_ (Continuous.continuousOn ?_)
  · exact hΦ.comp (by fun_prop) (fun t _ => hf_line_mem hv)
  · unfold ee; fun_prop

/-- Differentiation in `v` of `α(v) = ∫₀^h R(t + iv) e(μt) dt`. -/
private lemma hf_alpha_deriv {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R uhp) (μ : ℝ) {h : ℝ}
    (hh : 0 < h) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (x : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ)))
      (∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) I * ee ((μ : ℂ) * (t : ℂ))) v := by
  have hRc : ContinuousOn R uhp := hR.continuousOn
  have hDc : ContinuousOn (fun z ↦ fderiv ℝ R z I) uhp :=
    (hR.continuousOn_fderiv_of_isOpen hf_uhp_open (by simp)).clm_apply continuousOn_const
  set K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 h ×ˢ Icc (v / 2) (2 * v))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ uhp := by
    rintro _ ⟨p, hp, rfl⟩; exact hf_line_mem (by linarith [hp.2.1])
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hDc.mono hKU)
  have hs : Ioo (v / 2) (2 * v) ∈ 𝓝 v := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  set Fx : ℝ → ℝ → ℂ := fun x t ↦ R ((t : ℂ) + (x : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ)) with hFx
  set Fd : ℝ → ℝ → ℂ := fun x t ↦ fderiv ℝ R ((t : ℂ) + (x : ℂ) * I) I * ee ((μ : ℂ) * (t : ℂ))
    with hFd
  have hm : ∀ᶠ x in 𝓝 v, AEStronglyMeasurable (Fx x) (volume.restrict (uIoc 0 h)) :=
    Filter.eventually_of_mem hs fun x hx ↦ by
      rw [uIoc_of_le hh.le]
      exact ((hf_cont_line hRc μ (by linarith [hx.1]) h).intervalIntegrable).1.aestronglyMeasurable
  have hi : IntervalIntegrable (Fx v) volume 0 h := (hf_cont_line hRc μ hv h).intervalIntegrable
  have hm' : AEStronglyMeasurable (Fd v) (volume.restrict (uIoc 0 h)) := by
    rw [uIoc_of_le hh.le]
    exact ((hf_cont_line hDc μ hv h).intervalIntegrable).1.aestronglyMeasurable
  have hb : ∀ᵐ t ∂volume, t ∈ uIoc 0 h → ∀ x ∈ Ioo (v / 2) (2 * v), ‖Fd x t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le hh.le] at ht
    simp only [hFd]
    rw [norm_mul, hf_norm_ee_real' μ t, mul_one]
    exact hM _ ⟨(t, x), ⟨⟨ht.1.le, ht.2⟩, hx.1.le, hx.2.le⟩, rfl⟩
  have hd : ∀ᵐ t ∂volume, t ∈ uIoc 0 h → ∀ x ∈ Ioo (v / 2) (2 * v),
      HasDerivAt (fun x ↦ Fx x t) (Fd x t) x := by
    refine Filter.Eventually.of_forall fun t _ x hx ↦ ?_
    have hz := hf_line_mem (t := t) (by linarith [hx.1] : 0 < x)
    have hdR : HasFDerivAt R (fderiv ℝ R ((t : ℂ) + (x : ℂ) * I)) ((t : ℂ) + (x : ℂ) * I) :=
      ((hR.contDiffAt (hf_uhp_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hp : HasDerivAt (fun x : ℝ ↦ (t : ℂ) + (x : ℂ) * I) I x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.mul_const I).const_add (t : ℂ)
    exact (hdR.comp_hasDerivAt x hp).mul_const _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm hi hm' hb
    intervalIntegrable_const hd).2

private lemma hf_ee_hasDerivAt (μ t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ee ((μ : ℂ) * (t : ℂ))) (2 * π * I * μ * ee ((μ : ℂ) * (t : ℂ))) t := by
  unfold ee
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * π * I * ((μ : ℂ) * (t : ℂ))) (2 * π * I * μ) t := by
    have h0 := ((hasDerivAt_id t).ofReal_comp).const_mul (2 * π * I * (μ : ℂ))
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp; ring
    · simp
  convert h1.cexp using 1; ring

private lemma hf_ee_add (a b : ℂ) : ee a * ee b = ee (a + b) := by
  unfold ee; rw [← Complex.exp_add]; ring_nf

private lemma hf_ee_int (n : ℤ) : ee (n : ℂ) = 1 := by
  unfold ee; rw [show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma hf_R_line {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R uhp) {t v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t : ℝ ↦ R ((t : ℂ) + (v : ℂ) * I)) (fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1) t := by
  have hz := hf_line_mem (t := t) hv
  have hdR : HasFDerivAt R (fderiv ℝ R ((t : ℂ) + (v : ℂ) * I)) ((t : ℂ) + (v : ℂ) * I) :=
    ((hR.contDiffAt (hf_uhp_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (v : ℂ) * I) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).add_const ((v : ℂ) * I)
  exact hdR.comp_hasDerivAt t hp

/-- Integration by parts in `u`: the boundary terms cancel by quasi-periodicity. -/
private lemma hf_ibp {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R uhp) {h θ : ℝ} (hh : 0 < h)
    (hper : QuasiPeriodic R h θ) {μ : ℝ} {n : ℤ} (hμh : θ + μ * h = n) {v : ℝ} (hv : 0 < v) :
    ∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1 * ee ((μ : ℂ) * (t : ℂ)) =
      -(2 * π * I * μ) * ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ)) := by
  have hD1 : ContinuousOn (fun z ↦ fderiv ℝ R z 1) uhp :=
    (hR.continuousOn_fderiv_of_isOpen hf_uhp_open (by simp)).clm_apply continuousOn_const
  have hRc : ContinuousOn R uhp := hR.continuousOn
  have hu'i : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1) volume 0 h :=
    (hD1.comp (by fun_prop) (fun t _ => hf_line_mem hv)).intervalIntegrable
  have hv'i : IntervalIntegrable (fun t : ℝ ↦ 2 * π * I * μ * ee ((μ : ℂ) * (t : ℂ))) volume 0 h :=
    (Continuous.continuousOn (by unfold ee; fun_prop)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hf_R_line hR (t := t) hv) (fun t _ => hf_ee_hasDerivAt μ t) hu'i hv'i
  have hb : R ((h : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (h : ℂ)) =
      R (((0 : ℝ) : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * ((0 : ℝ) : ℂ)) := by
    have := hper (((0 : ℝ) : ℂ) + (v : ℂ) * I) (hf_line_mem hv)
    rw [show ((0 : ℝ) : ℂ) + (v : ℂ) * I + (h : ℂ) = (h : ℂ) + (v : ℂ) * I by push_cast; ring]
      at this
    rw [this, Complex.ofReal_zero, mul_zero]
    rw [mul_comm (ee _), mul_assoc, hf_ee_add,
      show (θ : ℂ) + (μ : ℂ) * (h : ℂ) = ((n : ℤ) : ℂ) by exact_mod_cast hμh, hf_ee_int]
    unfold ee; simp
  have e1 : ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (v : ℂ) * I) * (2 * π * I * μ * ee ((μ : ℂ) * (t : ℂ))) =
      (2 * π * I * μ) * ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  rw [e1, hb, sub_self, zero_sub] at hibp
  linear_combination hibp

/-- The coefficients of `ξ_κ R` in terms of `α(v) = ∫₀^h R(t + iv) e(μt) dt` and `α'(v)`. -/
private lemma hf_coeff_id (κ : ℝ) {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R uhp) {h θ : ℝ} (hh : 0 < h)
    (hper : QuasiPeriodic R h θ) {μ : ℝ} {n : ℤ} (hμh : θ + μ * h = n) {v : ℝ} (hv : 0 < v) :
    qperCoeff (xiOperator κ R) h μ v =
      ((Real.exp (2 * π * μ * v) / h * v ^ κ : ℝ) : ℂ) *
        conj ((∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) I * ee ((μ : ℂ) * (t : ℂ))) -
          2 * π * μ * ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ))) := by
  have hD1 : ContinuousOn (fun z ↦ fderiv ℝ R z 1) uhp :=
    (hR.continuousOn_fderiv_of_isOpen hf_uhp_open (by simp)).clm_apply continuousOn_const
  have hDI : ContinuousOn (fun z ↦ fderiv ℝ R z I) uhp :=
    (hR.continuousOn_fderiv_of_isOpen hf_uhp_open (by simp)).clm_apply continuousOn_const
  set A1 := ∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1 * ee ((μ : ℂ) * (t : ℂ))
  set AI := ∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) I * ee ((μ : ℂ) * (t : ℂ))
  set α := ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (v : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ))
  have hA1 : A1 = -(2 * π * I * μ) * α := hf_ibp hR hh hper hμh hv
  have hconj_ee : ∀ t : ℝ, ee (-((μ : ℂ) * (t : ℂ))) = conj (ee ((μ : ℂ) * (t : ℂ))) := by
    intro t; unfold ee; rw [← Complex.exp_conj]; congr 1
    rw [map_mul, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have hpt : ∀ t : ℝ, xiOperator κ R ((t : ℂ) + (v : ℂ) * I) * ee (-((μ : ℂ) * (t : ℂ))) =
      (2 * I * ((v ^ κ : ℝ) : ℂ)) * conj ((fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1 *
        ee ((μ : ℂ) * (t : ℂ)) + I * (fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) I *
        ee ((μ : ℂ) * (t : ℂ)))) / 2) := by
    intro t
    unfold xiOperator LerchSums.wirtingerUBar
    rw [hconj_ee]
    have him : ((t : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [him]
    simp only [map_div₀, map_add, map_mul, map_ofNat]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) 1 *
      ee ((μ : ℂ) * (t : ℂ))) volume 0 h := (hf_cont_line hD1 μ hv h).intervalIntegrable
  have hiI : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ R ((t : ℂ) + (v : ℂ) * I) I *
      ee ((μ : ℂ) * (t : ℂ))) volume 0 h := (hf_cont_line hDI μ hv h).intervalIntegrable
  have hint : ∫ t in (0 : ℝ)..h, xiOperator κ R ((t : ℂ) + (v : ℂ) * I) * ee (-((μ : ℂ) * (t : ℂ)))
      = (2 * I * ((v ^ κ : ℝ) : ℂ)) * conj ((A1 + I * AI) / 2) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le hh.le, integral_conj, ← intervalIntegral.integral_of_le hh.le]
    congr 1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 (hiI.const_mul I),
      intervalIntegral.integral_const_mul]
  unfold qperCoeff
  rw [hint, hA1]
  simp only [map_div₀, map_add, map_mul, map_neg, map_sub, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma hf_alpha_bound {R : ℂ → ℂ} (μ : ℝ) {h : ℝ} (hh : 0 < h) {x Cx : ℝ}
    (hb : ∀ t : ℝ, ‖R ((t : ℂ) + (x : ℂ) * I)‖ ≤ Cx) :
    ‖∫ t in (0 : ℝ)..h, R ((t : ℂ) + (x : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ))‖ ≤ h * Cx := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cx)
    (f := fun t : ℝ ↦ R ((t : ℂ) + (x : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ))) (fun t _ => by
      rw [norm_mul, hf_norm_ee_real', mul_one]; exact hb t)
  rw [sub_zero, abs_of_pos hh] at this
  linarith

/-- If `|b| ≤ K v e^{-εv}` for all large `v`, then `b = 0`. -/
private lemma hf_zero_of_decay {b : ℂ} {K ε V : ℝ} (hε : 0 < ε)
    (hb : ∀ v : ℝ, V ≤ v → 0 < v → ‖b‖ ≤ K * v * Real.exp (-ε * v)) : b = 0 := by
  have hK : ∀ v : ℝ, V ≤ v → 0 < v → ‖b‖ * v ≤ 2 * max K 0 / ε ^ 2 := by
    intro v hV hv
    have h2 := Real.pow_div_factorial_le_exp (ε * v) (by positivity) 2
    norm_num [Nat.factorial] at h2
    have he : 0 < Real.exp (ε * v) := Real.exp_pos _
    have h3 : v * Real.exp (-ε * v) ≤ 2 / (ε ^ 2 * v) := by
      rw [show -ε * v = -(ε * v) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ he (by positivity)]
      nlinarith [h2]
    have h4 : ‖b‖ ≤ max K 0 * (2 / (ε ^ 2 * v)) := by
      calc ‖b‖ ≤ K * v * Real.exp (-ε * v) := hb v hV hv
        _ ≤ max K 0 * (v * Real.exp (-ε * v)) := by
            rw [mul_assoc]; gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    calc ‖b‖ * v ≤ max K 0 * (2 / (ε ^ 2 * v)) * v := by gcongr
      _ = 2 * max K 0 / ε ^ 2 := by field_simp
  by_contra hne
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hne
  set v := max (max V 1) (2 * max K 0 / ε ^ 2 / ‖b‖ + 1)
  have hv1 : 1 ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  have := hK v ((le_max_left _ _).trans (le_max_left _ _)) (by linarith)
  have hv2 : 2 * max K 0 / ε ^ 2 / ‖b‖ + 1 ≤ v := le_max_right _ _
  rw [div_add_one hbpos.ne', div_le_iff₀ hbpos] at hv2
  nlinarith

/-- **Vanishing of the non-positive coefficients of `ξ R`** when `R` decays exponentially. -/
private lemma hf_vanish {κ : ℝ} (hκ : κ ≤ 2) {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R uhp) {h θ : ℝ}
    (hh : 0 < h) (hper : QuasiPeriodic R h θ) (hGd : DifferentiableOn ℂ (xiOperator κ R) uhp)
    (hGper : QuasiPeriodic (xiOperator κ R) h (-θ)) {C ε y₀ : ℝ} (hε : 0 < ε)
    (hRb : ∀ τ : ℂ, y₀ ≤ τ.im → ‖R τ‖ ≤ C * Real.exp (-ε * τ.im)) (n : ℤ)
    (hμ : ((n : ℝ) + -θ) / h ≤ 0) :
    qperCoeff (xiOperator κ R) h (((n : ℝ) + -θ) / h) 1 = 0 := by
  set μ := ((n : ℝ) + -θ) / h with hμdef
  have hμh : θ + μ * h = n := by rw [hμdef]; field_simp; ring
  set b := qperCoeff (xiOperator κ R) h μ 1
  obtain ⟨hind, -⟩ := qExpansion_quasiperiodic hh hGd hGper
  have hbv : ∀ v : ℝ, 0 < v → qperCoeff (xiOperator κ R) h μ v = b := fun v hv => hind n hv one_pos
  set α : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..h, R ((t : ℂ) + (x : ℂ) * I) * ee ((μ : ℂ) * (t : ℂ))
  set α1 : ℝ → ℂ := fun x ↦
    ∫ t in (0 : ℝ)..h, fderiv ℝ R ((t : ℂ) + (x : ℂ) * I) I * ee ((μ : ℂ) * (t : ℂ))
  set w : ℝ → ℝ := fun x ↦ h * x ^ (-κ) * Real.exp (-(4 * π * μ) * x)
  set β : ℝ → ℂ := fun x ↦ α x * ((Real.exp (-(2 * π * μ) * x) : ℝ) : ℂ)
  -- derivative of `β`
  have hβ : ∀ x : ℝ, 0 < x → HasDerivAt β (conj b * ((w x : ℝ) : ℂ)) x := by
    intro x hx
    have hα := hf_alpha_deriv hR μ hh hx
    have he : HasDerivAt (fun x : ℝ ↦ ((Real.exp (-(2 * π * μ) * x) : ℝ) : ℂ))
        (((-(2 * π * μ) * Real.exp (-(2 * π * μ) * x)) : ℝ) : ℂ) x := by
      have := ((hasDerivAt_id x).const_mul (-(2 * π * μ))).exp.ofReal_comp
      simpa [mul_comm] using this
    have hprod := hα.mul he
    convert hprod using 1
    have hid := hf_coeff_id κ hR hh hper hμh hx
    rw [hbv x hx] at hid
    set r : ℝ := Real.exp (2 * π * μ * x) / h * x ^ κ
    set X := α1 x - 2 * π * μ * α x
    have hcb : conj b = (r : ℂ) * X := by
      rw [hid, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have h1 : x ^ (-κ) * x ^ κ = 1 := by rw [← Real.rpow_add hx]; simp
    have h2 : Real.exp (-(4 * π * μ) * x) * Real.exp (2 * π * μ * x) =
        Real.exp (-(2 * π * μ) * x) := by rw [← Real.exp_add]; ring_nf
    have hw : w x * r = Real.exp (-(2 * π * μ) * x) := by
      calc w x * r = (x ^ (-κ) * x ^ κ) *
            (Real.exp (-(4 * π * μ) * x) * Real.exp (2 * π * μ * x)) * (h / h) := by
            simp only [w, r]; ring
        _ = _ := by rw [h1, h2, div_self hh.ne']; ring
    calc conj b * ((w x : ℝ) : ℂ) = X * ((w x * r : ℝ) : ℂ) := by rw [hcb]; push_cast; ring
      _ = X * ((Real.exp (-(2 * π * μ) * x) : ℝ) : ℂ) := by rw [hw]
      _ = _ := by simp only [X]; push_cast; ring
  -- bound on `β`
  set C' := max C 0
  have hRb' : ∀ τ : ℂ, y₀ ≤ τ.im → ‖R τ‖ ≤ C' * Real.exp (-ε * τ.im) := fun τ hτ =>
    (hRb τ hτ).trans (by gcongr; exact le_max_left _ _)
  have hβb : ∀ x : ℝ, y₀ ≤ x → 0 < x →
      ‖β x‖ ≤ h * C' * Real.exp (-ε * x) * Real.exp (-(2 * π * μ) * x) := by
    intro x hy hx
    have hα := hf_alpha_bound (R := R) μ hh (Cx := C' * Real.exp (-ε * x)) (x := x)
      fun t => by
        have him : ((t : ℂ) + (x : ℂ) * I).im = x := by simp
        have := hRb' ((t : ℂ) + (x : ℂ) * I) (by rw [him]; exact hy)
        rwa [him] at this
    show ‖α x * ((Real.exp (-(2 * π * μ) * x) : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖α x‖ * Real.exp (-(2 * π * μ) * x)
        ≤ (h * (C' * Real.exp (-ε * x))) * Real.exp (-(2 * π * μ) * x) :=
          mul_le_mul_of_nonneg_right hα (Real.exp_pos _).le
      _ = _ := by ring
  -- the estimate
  refine hf_zero_of_decay (K := 8 * C') (V := max 1 y₀) hε fun v hV hv => ?_
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hV
  have hvy : y₀ ≤ v := (le_max_right _ _).trans hV
  have hIcc : ∀ x ∈ uIcc v (2 * v), v ≤ x ∧ x ≤ 2 * v := fun x hx => by
    rw [uIcc_of_le (by linarith)] at hx; exact hx
  have hwr : ContinuousOn w (uIcc v (2 * v)) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) (by fun_prop)
    intro x hx
    have hx0 : 0 < x := by linarith [(hIcc x hx).1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')).continuousWithinAt
  have hwc : ContinuousOn (fun x ↦ conj b * ((w x : ℝ) : ℂ)) (uIcc v (2 * v)) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hwr)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := β)
    (f' := fun x ↦ conj b * ((w x : ℝ) : ℂ))
    (fun x hx => hβ x (by linarith [(hIcc x hx).1])) hwc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hFTC
  set E := Real.exp (-(4 * π * μ) * v)
  set D := Real.exp (-ε * v)
  have hE : 0 < E := Real.exp_pos _
  have hD : 0 < D := Real.exp_pos _
  have hlow : ∀ x ∈ Icc v (2 * v), h * (1 / (2 * v) ^ 2) * E ≤ w x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hr1 : x ^ (-2 : ℝ) ≤ x ^ (-κ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hr2 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp
    have hr3 : 1 / (2 * v) ^ 2 ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hx.2 2)
    have he : E ≤ Real.exp (-(4 * π * μ) * x) := Real.exp_le_exp.2 (by
      nlinarith [Real.pi_pos, hx.1, mul_nonneg Real.pi_pos.le (neg_nonneg.2 hμ)])
    simp only [w]
    gcongr
    · linarith
  have hint : v * (h * (1 / (2 * v) ^ 2) * E) ≤ ∫ x in v..2 * v, w x := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := v) (b := 2 * v) (by linarith)
      intervalIntegrable_const hwr.intervalIntegrable hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * v - v = v by ring] at this
    exact this
  have hwnn : 0 ≤ ∫ x in v..2 * v, w x := le_trans (by positivity) hint
  have hnorm : ‖b‖ * ∫ x in v..2 * v, w x = ‖β (2 * v) - β v‖ := by
    rw [← hFTC, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hwnn]
  have hup : ‖β (2 * v) - β v‖ ≤ 2 * h * C' * D * E := by
    have h1 := hβb (2 * v) (by linarith) (by linarith)
    have h2 := hβb v hvy hv
    have e1 : Real.exp (-ε * (2 * v)) * Real.exp (-(2 * π * μ) * (2 * v)) ≤ D * E := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    have e2 : Real.exp (-ε * v) * Real.exp (-(2 * π * μ) * v) ≤ D * E := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      nlinarith [mul_nonneg Real.pi_pos.le (neg_nonneg.2 hμ)]
    have hC' : 0 ≤ C' := le_max_right _ _
    calc ‖β (2 * v) - β v‖ ≤ ‖β (2 * v)‖ + ‖β v‖ := norm_sub_le _ _
      _ ≤ h * C' * (Real.exp (-ε * (2 * v)) * Real.exp (-(2 * π * μ) * (2 * v))) +
          h * C' * (Real.exp (-ε * v) * Real.exp (-(2 * π * μ) * v)) := by
          exact add_le_add (h1.trans_eq (by ring)) (h2.trans_eq (by ring))
      _ ≤ h * C' * (D * E) + h * C' * (D * E) := by gcongr
      _ = _ := by ring
  have hkey : ‖b‖ * (h * E / (4 * v)) ≤ (8 * C' * v * D) * (h * E / (4 * v)) := by
    have h3 : ‖b‖ * (v * (h * (1 / (2 * v) ^ 2) * E)) ≤ 2 * h * C' * D * E := by
      calc _ ≤ ‖b‖ * ∫ x in v..2 * v, w x := by gcongr
        _ ≤ _ := by rw [hnorm]; exact hup
    have e : v * (h * (1 / (2 * v) ^ 2) * E) = h * E / (4 * v) := by field_simp; ring
    rw [e] at h3
    calc _ ≤ 2 * h * C' * D * E := h3
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_right hkey (by positivity)

private lemma hf_slash_smooth {w : ℝ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f uhp) (A : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (slashR w f A) uhp := by
  have hj : DifferentiableOn ℂ (fun τ ↦ jAut A τ ^ (-(w : ℂ))) uhp := fun τ hτ =>
    (hk_differentiableAt_jAut_cpow A _ hτ).differentiableWithinAt
  have hm : DifferentiableOn ℂ (mob A) uhp := fun τ hτ =>
    (hk_hasDerivAt_mob A hτ).differentiableAt.differentiableWithinAt
  have hj' : ContDiffOn ℝ ∞ (fun τ ↦ jAut A τ ^ (-(w : ℂ))) uhp :=
    (hj.contDiffOn hf_uhp_open).restrict_scalars ℝ
  have hm' : ContDiffOn ℝ ∞ (mob A) uhp := (hm.contDiffOn hf_uhp_open).restrict_scalars ℝ
  exact hj'.mul (hf.comp hm' fun τ hτ => hk_mob_mem A hτ)

private lemma hf_P_diff (P : FinExpSum) : Differentiable ℂ P.eval := by
  unfold FinExpSum.eval ee
  fun_prop

private lemma hf_P_qper (P : FinExpSum) {h θ : ℝ} (hh : 0 < h)
    (hP : ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∃ n : ℤ, ν = ((n : ℝ) + θ) / h) (τ : ℂ) :
    P.eval (τ + h) = ee θ * P.eval τ := by
  unfold FinExpSum.eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  by_cases hc : P.coeff ν = 0
  · simp [hc]
  obtain ⟨n, hn⟩ := hP ν hν hc
  have hνh : ν * h = n + θ := by rw [hn]; field_simp
  have e1 : (ν : ℂ) * (τ + h) = (ν : ℂ) * τ + ((n : ℤ) : ℂ) + (θ : ℂ) := by
    have : (ν : ℂ) * (h : ℂ) = ((n : ℤ) : ℂ) + (θ : ℂ) := by exact_mod_cast hνh
    linear_combination this
  rw [e1, ← hf_ee_add, ← hf_ee_add, hf_ee_int]
  ring

private lemma hf_xi_sub_holo {κ : ℝ} {F Q : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ)
    (hQ : DifferentiableAt ℂ Q τ) :
    xiOperator κ (fun z ↦ F z - Q z) τ = xiOperator κ F τ := by
  have hQR : DifferentiableAt ℝ Q τ := hQ.restrictScalars ℝ
  have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hQ
  unfold xiOperator
  congr 2
  unfold LerchSums.wirtingerUBar at h0 ⊢
  rw [fderiv_fun_sub hF hQR]
  simp only [ContinuousLinearMap.sub_apply]
  linear_combination (-1) * h0

private lemma hf_xi_translate {κ : ℝ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F uhp) {h θ : ℝ}
    (hper : QuasiPeriodic F h θ) {τ : ℂ} (hτ : τ ∈ uhp) :
    xiOperator κ F (τ + h) = ee (-θ : ℝ) * xiOperator κ F τ := by
  have hτh : τ + h ∈ uhp := by have : 0 < τ.im := hτ; show 0 < (τ + h).im; simpa using this
  have hFd : DifferentiableAt ℝ F (τ + h) :=
    (hF.contDiffAt (hf_uhp_open.mem_nhds hτh)).differentiableAt (by simp)
  have hg : DifferentiableAt ℂ (fun z : ℂ ↦ z + h) τ := by fun_prop
  have h1 : xiOperator κ (fun z ↦ F (z + h)) τ = xiOperator κ F (τ + h) := by
    unfold xiOperator
    rw [ubar_comp_holo (f := F) (g := fun z : ℂ ↦ z + h) hFd hg]
    have hd : deriv (fun z : ℂ ↦ z + h) τ = 1 := by simp
    rw [hd, map_one, one_mul]
    simp
  have h2 : (fun z ↦ F (z + h)) =ᶠ[𝓝 τ] (fun z ↦ ee θ * F z) :=
    Filter.eventually_of_mem (hf_uhp_open.mem_nhds hτ) fun z hz => hper z hz
  rw [← h1, xi_congr h2, xi_const_mul]
  congr 1
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

private lemma hf_qperCoeff_congr {G₁ G₂ : ℂ → ℂ} (hG : ∀ τ ∈ uhp, G₁ τ = G₂ τ) (h ν : ℝ) {v : ℝ}
    (hv : 0 < v) : qperCoeff G₁ h ν v = qperCoeff G₂ h ν v := by
  have : ∫ u in (0 : ℝ)..h, G₁ ((u : ℂ) + (v : ℂ) * I) * ee (-((ν : ℂ) * (u : ℂ))) =
      ∫ u in (0 : ℝ)..h, G₂ ((u : ℂ) + (v : ℂ) * I) * ee (-((ν : ℂ) * (u : ℂ))) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [hG _ (hf_line_mem hv)]
  unfold qperCoeff; rw [this]

/-- At a cusp `A` with quasi-period `(h, θ)` of `f ‖ A`, the expansion of `(ξ f) ‖ A` has no
exponent `≤ 0`. -/
private lemma hf_xi_cusp {κ : ℝ} (hκ : κ ≤ 2) {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {f : ℂ → ℂ} (hf : f ∈ harmonicSpace κ Γ lam) (A : SL(2, ℤ)) {h θ : ℝ} (hh : 0 < h)
    (hper : QuasiPeriodic (slashR κ f A) h θ) :
    DifferentiableOn ℂ (slashR (2 - κ) (xiOperator κ f) A) uhp ∧
    QuasiPeriodic (slashR (2 - κ) (xiOperator κ f) A) h (-θ) ∧
    ∀ n : ℤ, ((n : ℝ) + -θ) / h ≤ 0 →
      qperCoeff (slashR (2 - κ) (xiOperator κ f) A) h (((n : ℝ) + -θ) / h) 1 = 0 := by
  obtain ⟨hfs, hfw, hΔ, hcusp⟩ := hf
  set F := slashR κ f A with hFdef
  have hFs : ContDiffOn ℝ ∞ F uhp := hf_slash_smooth hfs A
  have hxid : DifferentiableOn ℂ (xiOperator κ f) uhp :=
    (hyperbolicLaplacian_factor κ (hfs.of_le (by simp))).2.1 hΔ
  have hGd : DifferentiableOn ℂ (slashR (2 - κ) (xiOperator κ f) A) uhp := hk_slashR_diff hxid A
  have hGF : ∀ τ ∈ uhp, slashR (2 - κ) (xiOperator κ f) A τ = xiOperator κ F τ := fun τ hτ =>
    (xiOperator_slash.1 κ hfs A τ hτ).symm
  have hGper : QuasiPeriodic (slashR (2 - κ) (xiOperator κ f) A) h (-θ) := by
    intro τ hτ
    have hτh : τ + h ∈ uhp := by have : 0 < τ.im := hτ; show 0 < (τ + h).im; simpa using this
    rw [hGF _ hτh, hGF _ hτ, hf_xi_translate hFs hper hτ]
  refine ⟨hGd, hGper, fun n hn => ?_⟩
  obtain ⟨P, C, ε, y₀, hε, hy₀, hP⟩ := hcusp A
  have hlat := (singularPart_unique_exponents.2 hh hFs.continuousOn hper).2 P hε
    (fun τ hτ => hP τ hτ)
  set R : ℂ → ℂ := fun z ↦ F z - P.eval z
  have hRs : ContDiffOn ℝ ∞ R uhp :=
    hFs.sub ((hf_P_diff P).contDiff.restrict_scalars ℝ).contDiffOn
  have hRper : QuasiPeriodic R h θ := fun τ hτ => by
    simp only [R]; rw [hper τ hτ, hf_P_qper P hh hlat τ]; ring
  have hRxi : ∀ τ ∈ uhp, xiOperator κ R τ = slashR (2 - κ) (xiOperator κ f) A τ := by
    intro τ hτ
    rw [hGF τ hτ]
    exact hf_xi_sub_holo ((hFs.contDiffAt (hf_uhp_open.mem_nhds hτ)).differentiableAt (by simp))
      ((hf_P_diff P) τ)
  have hRd : DifferentiableOn ℂ (xiOperator κ R) uhp := hGd.congr fun τ hτ => hRxi τ hτ
  have hRqp : QuasiPeriodic (xiOperator κ R) h (-θ) := fun τ hτ => by
    have hτh : τ + h ∈ uhp := by have : 0 < τ.im := hτ; show 0 < (τ + h).im; simpa using this
    rw [hRxi _ hτh, hRxi _ hτ]; exact hGper τ hτ
  have := hf_vanish hκ hRs hh hRper hRd hRqp hε (fun τ hτ => hP τ hτ) n hn
  rwa [hf_qperCoeff_congr hRxi _ _ one_pos] at this

private lemma hf_ee_neg_norm (m : ℝ) (τ : ℂ) : ‖ee (-(m : ℂ) * τ)‖ = Real.exp (2 * π * m * τ.im) := by
  have := hk_norm_ee_mul (-m) τ
  push_cast at this
  rw [this]; congr 1; ring

private lemma hf_rpow_two_sided {a b y p : ℝ} (ha : 0 < a) (hy : a ≤ y) (hyb : y ≤ b) :
    y ^ p ≤ a ^ p + b ^ p := by
  have hy0 : 0 < y := lt_of_lt_of_le ha hy
  rcases le_total 0 p with hp | hp
  · have := Real.rpow_le_rpow hy0.le hyb hp
    linarith [Real.rpow_nonneg ha.le p]
  · have := Real.rpow_le_rpow_of_nonpos ha hy hp
    linarith [Real.rpow_nonneg (ha.le.trans (hy.trans hyb)) p]

/-- Bound for one term of `F⁻`. -/
private lemma hf_term_le {κ m m₀ v₁ CΓ : ℝ} (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hv₁ : 0 < v₁)
    (hΓ : ∀ x : ℝ, 4 * π * m₀ * v₁ ≤ x →
      incGamma (1 - κ) x ≤ CΓ * (x ^ (1 - κ - 1) * Real.exp (-x)))
    (b : ℂ) {τ : ℂ} (hτ : v₁ ≤ τ.im) :
    ‖-(conj b) * ((4 * π * m) ^ (κ - 1) : ℝ) * (incGamma (1 - κ) (4 * π * m * τ.im) : ℂ) *
        ee (-(m : ℂ) * τ)‖ ≤
      max CΓ 0 / (4 * π * m₀) * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
  have hm0 : 0 < m := lt_of_lt_of_le hm₀ hm
  have hv : 0 < τ.im := lt_of_lt_of_le hv₁ hτ
  have hx : 0 < 4 * π * m * τ.im := by positivity
  have hΓpos := (incGamma_hasDerivAt (1 - κ)).2.1 _ hx
  have hΓle := hΓ (4 * π * m * τ.im) (by gcongr)
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg hΓpos.le, hf_ee_neg_norm]
  have h1 : (4 * π * m) ^ (κ - 1) * (4 * π * m * τ.im) ^ (1 - κ - 1) =
      (4 * π * m)⁻¹ * τ.im ^ (-κ) := by
    rw [show 1 - κ - 1 = -κ by ring, Real.mul_rpow (by positivity) hv.le, ← mul_assoc,
      ← Real.rpow_add (by positivity), show κ - 1 + -κ = -1 by ring, Real.rpow_neg_one]
  have h2 : Real.exp (-(4 * π * m * τ.im)) * Real.exp (2 * π * m * τ.im) =
      Real.exp (-2 * π * m * τ.im) := by rw [← Real.exp_add]; ring_nf
  have h3 : (4 * π * m)⁻¹ ≤ (4 * π * m₀)⁻¹ := by
    apply inv_anti₀ (by positivity); gcongr
  have hC : CΓ ≤ max CΓ 0 := le_max_left _ _
  calc ‖b‖ * (4 * π * m) ^ (κ - 1) * incGamma (1 - κ) (4 * π * m * τ.im) *
        Real.exp (2 * π * m * τ.im)
      ≤ ‖b‖ * (4 * π * m) ^ (κ - 1) * (max CΓ 0 * ((4 * π * m * τ.im) ^ (1 - κ - 1) *
          Real.exp (-(4 * π * m * τ.im)))) * Real.exp (2 * π * m * τ.im) := by
        gcongr
        exact hΓle.trans (mul_le_mul_of_nonneg_right hC (by positivity))
    _ = max CΓ 0 * ((4 * π * m) ^ (κ - 1) * (4 * π * m * τ.im) ^ (1 - κ - 1)) * ‖b‖ *
          (Real.exp (-(4 * π * m * τ.im)) * Real.exp (2 * π * m * τ.im)) := by ring
    _ = max CΓ 0 * (4 * π * m)⁻¹ * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
        rw [h1, h2]; ring
    _ ≤ max CΓ 0 * (4 * π * m₀)⁻¹ * τ.im ^ (-κ) * (‖b‖ * Real.exp (-2 * π * m * τ.im)) := by
        gcongr
    _ = _ := by rw [div_eq_mul_inv]

private lemma hf_rpow_id {x y κ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ (κ - 1) * (x * y) ^ (1 - κ - 1) * x = y ^ (-κ) := by
  rw [show 1 - κ - 1 = -κ by ring, Real.mul_rpow hx.le hy.le]
  have : x ^ (κ - 1) * x ^ (-κ) * x = 1 := by
    rw [← Real.rpow_add hx, show κ - 1 + -κ = -1 by ring, Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']
  calc x ^ (κ - 1) * (x ^ (-κ) * y ^ (-κ)) * x = (x ^ (κ - 1) * x ^ (-κ) * x) * y ^ (-κ) := by ring
    _ = _ := by rw [this, one_mul]

private lemma hf_ee_conj (m : ℝ) (τ : ℂ) :
    ee (-(m : ℂ) * τ) * ((Real.exp (-(4 * π * m * τ.im)) : ℝ) : ℂ) = conj (ee ((m : ℂ) * τ)) := by
  unfold ee
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- Termwise `∂/∂τ̄` of the series `F⁻`. -/
private lemma hf_ubar_series {κ m₀ : ℝ} {m : ℕ → ℝ} (hm₀ : 0 < m₀) (hmm : ∀ n, m₀ ≤ m n)
    {b : ℕ → ℂ} (hbsum : ∀ v : ℝ, 0 < v → Summable (fun k : ℕ ↦ ‖b k‖ * Real.exp (-2 * π * m k * v)))
    {τ : ℂ} (hτ : 0 < τ.im)
    (hTs : Summable (fun n : ℕ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
      (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ))) :
    DifferentiableAt ℝ (fun σ ↦ ∑' n : ℕ, -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
      (incGamma (1 - κ) (4 * π * m n * σ.im) : ℂ) * ee (-(m n : ℂ) * σ)) τ ∧
    LerchSums.wirtingerUBar (fun σ ↦ ∑' n : ℕ, -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
      (incGamma (1 - κ) (4 * π * m n * σ.im) : ℂ) * ee (-(m n : ℂ) * σ)) τ =
      conj ((2 * I * ((τ.im ^ κ : ℝ) : ℂ))⁻¹) * conj (∑' n, b n * ee ((m n : ℂ) * τ)) := by
  have hmpos : ∀ n, 0 < m n := fun n => lt_of_lt_of_le hm₀ (hmm n)
  set c : ℕ → ℂ := fun n ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) with hcdef
  set H : ℕ → ℝ → ℝ := fun n y ↦ incGamma (1 - κ) (4 * π * m n * y) with hHdef
  set Hd : ℕ → ℝ → ℝ := fun n y ↦
    -((4 * π * m n * y) ^ (1 - κ - 1) * Real.exp (-(4 * π * m n * y))) * (4 * π * m n) with hHddef
  set g : ℕ → ℂ → ℂ := fun n σ ↦ c n * ee (-(m n : ℂ) * σ) with hgdef
  set gd : ℕ → ℂ → ℂ := fun n σ ↦ g n σ * (2 * π * I * (-(m n : ℂ))) with hgddef
  set T : ℕ → ℂ → ℂ := fun n σ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
      (incGamma (1 - κ) (4 * π * m n * σ.im) : ℂ) * ee (-(m n : ℂ) * σ) with hTdef
  have hT : ∀ n σ, T n σ = (H n σ.im : ℂ) * g n σ := fun n σ => by
    simp only [hTdef, hHdef, hgdef, hcdef]; ring
  have hH : ∀ n (y : ℝ), 0 < y → HasDerivAt (H n) (Hd n y) y := by
    intro n y hy
    have hx : 0 < 4 * π * m n * y := by have := hmpos n; positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ 4 * π * m n * y) (4 * π * m n) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * π * m n)
    exact ((incGamma_hasDerivAt (1 - κ)).2.2.1 _ hx).comp y h1
  have hg : ∀ n σ, HasDerivAt (g n) (gd n σ) σ := by
    intro n σ
    have h0 := (hasDerivAt_id σ).const_mul (2 * π * I * (-(m n : ℂ)))
    simp only [id, mul_one] at h0
    have h1 := (h0.cexp).const_mul (c n)
    have h2 : HasDerivAt (g n) (c n * (cexp (2 * π * I * (-(m n : ℂ)) * σ) *
        (2 * π * I * (-(m n : ℂ))))) σ := by
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only [hgdef, ee]; congr 2; ring
    refine h2.congr_deriv ?_
    simp only [hgddef, hgdef, ee]
    rw [show 2 * π * I * (-(m n : ℂ)) * σ = 2 * π * I * (-(m n : ℂ) * σ) by ring]; ring
  set D : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n σ ↦
    (H n σ.im : ℂ) • ((ContinuousLinearMap.toSpanSingleton ℂ (gd n σ)).restrictScalars ℝ) +
      g n σ • (ofRealCLM.comp (Hd n σ.im • Complex.imCLM)) with hDdef
  have hD : ∀ n σ, 0 < σ.im → HasFDerivAt (T n) (D n σ) σ := by
    intro n σ hσ
    have h1 : HasFDerivAt (fun σ : ℂ ↦ (H n σ.im : ℂ)) (ofRealCLM.comp (Hd n σ.im • Complex.imCLM)) σ := by
      have := ofRealCLM.hasFDerivAt.comp σ ((hH n σ.im hσ).hasFDerivAt.comp σ Complex.imCLM.hasFDerivAt)
      refine this.congr_fderiv ?_
      ext v; simp [mul_comm]
    have h2 : HasFDerivAt (g n) ((ContinuousLinearMap.toSpanSingleton ℂ (gd n σ)).restrictScalars ℝ) σ :=
      (hg n σ).hasFDerivAt.restrictScalars ℝ
    have := h1.mul h2
    have hfun : T n = fun σ ↦ (H n σ.im : ℂ) * g n σ := funext fun σ => hT n σ
    rw [hfun]
    exact this
  -- bounds on a ball
  set v := τ.im
  set ε := v / 2 with hεdef
  have hε : 0 < ε := by positivity
  set s : Set ℂ := Metric.ball τ ε with hsdef
  have hs_im : ∀ σ ∈ s, ε < σ.im ∧ σ.im < 3 * ε := by
    intro σ hσ
    have h0 : dist σ τ < ε := hσ
    rw [dist_eq_norm] at h0
    have h1 := (abs_im_le_norm (σ - τ)).trans_lt h0
    rw [sub_im, abs_lt] at h1; constructor <;> linarith
  obtain ⟨CΓ, hCΓ⟩ := incGamma_le (1 - κ) (x₀ := 4 * π * m₀ * ε) (by positivity)
  set K : ℝ := (max CΓ 0 / 2 + 1) * (ε ^ (-κ) + (3 * ε) ^ (-κ)) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ n σ, σ ∈ s → ‖D n σ‖ ≤ K * (‖b n‖ * Real.exp (-2 * π * m n * ε)) := by
    intro n σ hσ
    obtain ⟨hy, hy3⟩ := hs_im σ hσ
    have hy0 : 0 < σ.im := hε.trans hy
    set y := σ.im
    have hm := hmpos n
    set X := 4 * π * m n with hX
    have hX0 : 0 < X := by positivity
    have hXy : 0 < X * y := by positivity
    have hgn : ‖g n σ‖ = ‖b n‖ * X ^ (κ - 1) * Real.exp (2 * π * m n * y) := by
      simp only [hgdef, hcdef]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hf_ee_neg_norm]
    have hgdn : ‖gd n σ‖ = ‖g n σ‖ * (2 * π * m n) := by
      simp only [hgddef]
      rw [norm_mul]
      congr 1
      rw [show (2 * π * I * (-(m n : ℂ)) : ℂ) = ((-(2 * π * m n) : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
    have hHn : |H n y| ≤ max CΓ 0 * ((X * y) ^ (1 - κ - 1) * Real.exp (-(X * y))) := by
      have hpos := (incGamma_hasDerivAt (1 - κ)).2.1 _ hXy
      simp only [hHdef]
      rw [abs_of_pos hpos]
      refine (hCΓ _ ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      show 4 * π * m₀ * ε ≤ 4 * π * m n * σ.im
      have := hmm n
      gcongr
    have hHdn : |Hd n y| = (X * y) ^ (1 - κ - 1) * Real.exp (-(X * y)) * X := by
      simp only [hHddef]
      rw [abs_mul, abs_neg, abs_of_pos hX0, abs_of_pos (by positivity)]
    have hyk : y ^ (-κ) ≤ ε ^ (-κ) + (3 * ε) ^ (-κ) := hf_rpow_two_sided hε hy.le hy3.le
    have hexp : Real.exp (-2 * π * m n * y) ≤ Real.exp (-2 * π * m n * ε) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hm.le) (sub_nonneg.2 hy.le)]
    have hcomb : Real.exp (-(X * y)) * Real.exp (2 * π * m n * y) = Real.exp (-2 * π * m n * y) := by
      rw [← Real.exp_add, hX]; ring_nf
    have hid := hf_rpow_id (κ := κ) hX0 hy0
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [hDdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hw := norm_nonneg w
    calc ‖(H n y : ℂ) * (w * gd n σ) + g n σ * ((Hd n y * w.im : ℝ) : ℂ)‖
        ≤ |H n y| * (‖w‖ * ‖gd n σ‖) + ‖g n σ‖ * (|Hd n y| * ‖w‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            gcongr; exact abs_im_le_norm w
      _ ≤ max CΓ 0 * ((X * y) ^ (1 - κ - 1) * Real.exp (-(X * y))) *
            (‖w‖ * (‖b n‖ * X ^ (κ - 1) * Real.exp (2 * π * m n * y) * (2 * π * m n))) +
          ‖b n‖ * X ^ (κ - 1) * Real.exp (2 * π * m n * y) *
            ((X * y) ^ (1 - κ - 1) * Real.exp (-(X * y)) * X * ‖w‖) := by
          rw [hgdn, hgn, hHdn]
          gcongr
      _ = (max CΓ 0 / 2 + 1) * (X ^ (κ - 1) * (X * y) ^ (1 - κ - 1) * X) * ‖b n‖ *
            (Real.exp (-(X * y)) * Real.exp (2 * π * m n * y)) * ‖w‖ := by
          rw [hX]; field_simp; ring
      _ = (max CΓ 0 / 2 + 1) * y ^ (-κ) * ‖b n‖ * Real.exp (-2 * π * m n * y) * ‖w‖ := by
          rw [hid, hcomb]
      _ ≤ (max CΓ 0 / 2 + 1) * (ε ^ (-κ) + (3 * ε) ^ (-κ)) * ‖b n‖ *
            Real.exp (-2 * π * m n * ε) * ‖w‖ := by gcongr
      _ = _ := by rw [hKdef]; ring
  have hsum := (hbsum ε hε).mul_left K
  have hτs : τ ∈ s := Metric.mem_ball_self hε
  have hF := hasFDerivAt_tsum_of_isPreconnected (f := T) (f' := D) hsum
    Metric.isOpen_ball (convex_ball τ ε).isPreconnected
    (fun n σ hσ ↦ hD n σ (hε.trans (hs_im σ hσ).1)) hbound hτs hTs hτs
  refine ⟨hF.differentiableAt, ?_⟩
  have hDsum : Summable fun n ↦ D n τ := Summable.of_norm_bounded hsum fun n ↦ hbound n τ hτs
  have happ : ∀ w, (∑' n, D n τ) w = ∑' n, D n τ w := fun w ↦
    (ContinuousLinearMap.apply ℝ ℂ w).map_tsum hDsum
  have hs' : ∀ w, Summable fun n ↦ D n τ w := fun w ↦ hDsum.mapL (ContinuousLinearMap.apply ℝ ℂ w)
  have hvk : (0 : ℝ) < v ^ κ := Real.rpow_pos_of_pos hτ _
  have hterm : ∀ n, (D n τ 1 + I * D n τ I) / 2 =
      conj ((2 * I * ((v ^ κ : ℝ) : ℂ))⁻¹) * conj (b n * ee ((m n : ℂ) * τ)) := by
    intro n
    have hL : (D n τ 1 + I * D n τ I) / 2 = I * g n τ * (Hd n τ.im : ℂ) / 2 := by
      simp only [hDdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul, one_im,
        I_im, mul_zero, ofReal_zero, add_zero, one_mul, mul_one]
      linear_combination ((H n τ.im : ℂ) * gd n τ / 2) * I_sq
    have hX0 : 0 < 4 * π * m n := by have := hmpos n; positivity
    have hid := hf_rpow_id (κ := κ) hX0 hτ
    set Z : ℂ := conj (b n) * (ee (-(m n : ℂ) * τ) *
      ((Real.exp (-(4 * π * m n * τ.im)) : ℝ) : ℂ)) with hZ
    have hgH : g n τ * (Hd n τ.im : ℂ) = Z * (((v ^ (-κ)) : ℝ) : ℂ) := by
      rw [← hid]
      simp only [hgdef, hcdef, hHddef, hZ]
      push_cast; ring
    have hR : conj (b n * ee ((m n : ℂ) * τ)) = Z := by
      rw [map_mul, ← hf_ee_conj]
    have hw : (((v ^ κ : ℝ)) : ℂ) * (((v ^ (-κ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hτ]; simp
    have hwne : (((v ^ κ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hvk.ne'
    rw [hL, show I * g n τ * (Hd n τ.im : ℂ) / 2 = I * (g n τ * (Hd n τ.im : ℂ)) / 2 by ring, hgH,
      hR, map_inv₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hne : (2 * -I * (((v ^ κ : ℝ)) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (neg_ne_zero.2 I_ne_zero)) hwne
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hne]
    linear_combination (Z * (((v ^ κ : ℝ)) : ℂ) * (((v ^ (-κ)) : ℝ) : ℂ)) * I_sq - Z * hw
  rw [LerchSums.wirtingerUBar, hF.fderiv, happ, happ, ← tsum_mul_left,
    ← (hs' 1).tsum_add ((hs' I).mul_left I), ← tsum_div_const, tsum_congr hterm, tsum_mul_left,
    Complex.conj_tsum]

private lemma hf_int_ee (j : ℤ) {h : ℝ} (hh : 0 < h) :
    ∫ t in (0 : ℝ)..h, ee ((((j : ℝ) / h : ℝ) : ℂ) * (t : ℂ)) = if j = 0 then (h : ℂ) else 0 := by
  split_ifs with hj
  · subst hj; simp [ee]
  · have hc : (2 * π * I * (((j : ℝ) / h : ℝ) : ℂ)) ≠ 0 := by
      have : ((j : ℝ) / h) ≠ 0 := div_ne_zero (by exact_mod_cast hj) hh.ne'
      simp [Real.pi_ne_zero, I_ne_zero, hj, hh.ne']
    have e : ∀ t : ℝ, ee ((((j : ℝ) / h : ℝ) : ℂ) * (t : ℂ)) =
        cexp ((2 * π * I * (((j : ℝ) / h : ℝ) : ℂ)) * t) := fun t => by unfold ee; ring_nf
    simp_rw [e]
    have h1 : cexp (2 * π * I * (((j : ℝ) / h : ℝ) : ℂ) * (h : ℂ)) = 1 := by
      have : 2 * π * I * (((j : ℝ) / h : ℝ) : ℂ) * (h : ℂ) = (j : ℂ) * (2 * π * I) := by
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [integral_exp_mul_complex hc, h1]
    simp

/-- The coefficient of a finite exponential sum with exponents in `h⁻¹(ℤ + θ)`. -/
private lemma hf_qper_P (P : FinExpSum) {h θ : ℝ} (hh : 0 < h)
    (hP : ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∃ n : ℤ, ν = ((n : ℝ) + θ) / h) (n : ℤ) {v : ℝ} :
    qperCoeff P.eval h (((n : ℝ) + θ) / h) v = P.c (((n : ℝ) + θ) / h) := by
  set ν := ((n : ℝ) + θ) / h
  have hterm : ∀ ν' ∈ P.exps, (Real.exp (2 * π * ν * v) : ℂ) * ((1 / h : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..h, P.coeff ν' * ee ((ν' : ℂ) * ((t : ℂ) + (v : ℂ) * I)) * ee (-((ν : ℂ) * (t : ℂ)))
      = if ν' = ν then P.coeff ν' else 0 := by
    intro ν' hν'
    by_cases hc : P.coeff ν' = 0
    · simp [hc]
    obtain ⟨k, hk⟩ := hP ν' hν' hc
    have e : ∀ t : ℝ, P.coeff ν' * ee ((ν' : ℂ) * ((t : ℂ) + (v : ℂ) * I)) * ee (-((ν : ℂ) * (t : ℂ))) =
        P.coeff ν' * (Real.exp (-2 * π * ν' * v) : ℂ) *
          ee (((((k - n : ℤ) : ℝ) / h : ℝ) : ℂ) * (t : ℂ)) := by
      intro t
      have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      have hmul : ∀ a b c : ℂ, a * cexp b * cexp c = a * cexp (b + c) := fun a b c => by
        rw [mul_assoc, ← Complex.exp_add]
      unfold ee
      rw [Complex.ofReal_exp, hmul, hmul]
      congr 2
      simp only [ν, hk]
      push_cast
      field_simp
      ring_nf
      rw [I_sq]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, hf_int_ee _ hh]
    by_cases hkn : k = n
    · subst hkn
      have : ν' = ν := by simp only [ν, hk]
      rw [if_pos this, if_pos (by simp), this]
      have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      have hXY : (Real.exp (2 * π * ν * v) : ℂ) * (Real.exp (-2 * π * ν * v) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      push_cast at hXY ⊢
      rw [one_div, show cexp (2 * π * ν * v) * (h : ℂ)⁻¹ * (P.coeff ν * cexp (-2 * π * ν * v) * h) =
        P.coeff ν * (cexp (2 * π * ν * v) * cexp (-2 * π * ν * v)) * ((h : ℂ) * (h : ℂ)⁻¹) by ring,
        hXY, mul_inv_cancel₀ hh', mul_one, mul_one]
    · have hne : ν' ≠ ν := by
        intro h'
        apply hkn
        have : ((k : ℝ) + θ) / h = ((n : ℝ) + θ) / h := hk ▸ h'
        have : (k : ℝ) = n := by field_simp at this; linarith
        exact_mod_cast this
      rw [if_neg hne, if_neg (sub_ne_zero.2 hkn)]
      simp
  unfold qperCoeff FinExpSum.eval
  have hint : ∀ ν' ∈ P.exps, IntervalIntegrable (fun t : ℝ ↦ P.coeff ν' *
      ee ((ν' : ℂ) * ((t : ℂ) + (v : ℂ) * I)) * ee (-((ν : ℂ) * (t : ℂ)))) volume 0 h :=
    fun ν' _ => (Continuous.continuousOn (by unfold ee; fun_prop)).intervalIntegrable
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rfl

private lemma hf_qper_sub {G₁ G₂ : ℂ → ℂ} (h₁ : ContinuousOn G₁ uhp) (h₂ : ContinuousOn G₂ uhp)
    (h ν : ℝ) {v : ℝ} (hv : 0 < v) :
    qperCoeff (fun τ ↦ G₁ τ - G₂ τ) h ν v = qperCoeff G₁ h ν v - qperCoeff G₂ h ν v := by
  unfold qperCoeff
  have i1 : IntervalIntegrable (fun u : ℝ ↦ G₁ ((u : ℂ) + (v : ℂ) * I) * ee (-((ν : ℂ) * (u : ℂ))))
      volume 0 h := by
    have := hf_cont_line h₁ (-ν) hv h
    refine (this.congr fun t _ => ?_).intervalIntegrable
    congr 1; congr 1; push_cast; ring
  have i2 : IntervalIntegrable (fun u : ℝ ↦ G₂ ((u : ℂ) + (v : ℂ) * I) * ee (-((ν : ℂ) * (u : ℂ))))
      volume 0 h := by
    have := hf_cont_line h₂ (-ν) hv h
    refine (this.congr fun t _ => ?_).intervalIntegrable
    congr 1; congr 1; push_cast; ring
  rw [← mul_sub, ← intervalIntegral.integral_sub i1 i2]
  congr 2; ext u; ring

/-! ### Row 9.2.12: Fourier expansion of a harmonic Maass form (`p8:prop:fourier`) -/

/-- **Proposition 9.2.12** (`p8:prop:fourier`). Let `κ = k2/2 ≤ 2`, `Γ` of finite index, `λ`
unitary, `f ∈ H_κ(Γ, λ)`, `A ∈ SL₂(ℤ)` (the cusp `A∞`), `F = f ‖_κ A`, and `h > 0`,
`θ ∈ [0, 1)` with `F(τ + h) = e(θ) F(τ)`. Write `m_n = (n + 1 - θ)/h` (`n ∈ ℕ`) for the positive
elements of `E' = h⁻¹(ℤ - θ)`, `m₀ = (1 - θ)/h`, and `ν_n = (n + θ)/h` (`n ∈ ℤ`) for `E`.
(a) `S = ξ_κ f` is holomorphic, has weight `2 - κ` on `Γ` with multiplier `\overline{λ}`,
`S ‖_{2-κ} A = ξ_κ F = ∑_n b(n) e(m_n τ)` (positive exponents only), and `S` is a cusp form;
(b) `F⁻(τ) = ∑_n c⁻(n) Γ(1 - κ, 4π m_n v) e(-m_n τ)` with `c⁻(n) = -\overline{b(n)} (4π m_n)^{κ-1}`
converges absolutely and locally uniformly, `F⁻(τ + h) = e(θ) F⁻(τ)`, and
`|F⁻(u + iv)| ≤ C v^{max(0, -κ)} e^{-2π m₀ v}` for `v ≥ 1`;
(c) `F⁺ = F - F⁻` is holomorphic, `(h, θ)`-quasi-periodic, and its expansion coefficients at
exponents `ν ≤ 0` are those of the singular part `P` of `F` (condition (iii) at `A`). -/
theorem HarmonicMaassForm.fourier {k2 : ℤ} (hk : k2 ≤ 4) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) (A : SL(2, ℤ)) {h θ : ℝ} (hh : 0 < h)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hper : QuasiPeriodic (slashR ((k2 : ℝ) / 2) f A) h θ) :
    let κ : ℝ := (k2 : ℝ) / 2
    let F : ℂ → ℂ := slashR κ f A
    let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / h
    let ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / h
    -- (a)
    (DifferentiableOn ℂ (xiOperator κ f) uhp ∧
      HasWeightMultiplier (2 - κ) Γ (fun γ ↦ conj (lam γ)) (xiOperator κ f) ∧
      (∀ τ ∈ uhp, slashR (2 - κ) (xiOperator κ f) A τ = xiOperator κ F τ) ∧
      xiOperator κ f ∈ cuspForms (2 - κ) Γ (fun γ ↦ conj (lam γ))) ∧
    ∃ b : ℕ → ℂ,
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (xiOperator κ F τ)) ∧
      let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
        -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
          (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)
      -- (b)
      ((∀ τ ∈ uhp, Summable (fun n : ℕ ↦ ‖-(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
          (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)‖)) ∧
        TendstoLocallyUniformlyOn
          (fun (s : Finset ℕ) (τ : ℂ) ↦ ∑ n ∈ s, -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
            (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) Fm atTop uhp ∧
        QuasiPeriodic Fm h θ ∧
        ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
          ‖Fm τ‖ ≤ C * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * τ.im)) ∧
      -- (c)
      (DifferentiableOn ℂ (fun τ ↦ F τ - Fm τ) uhp ∧
        QuasiPeriodic (fun τ ↦ F τ - Fm τ) h θ ∧
        ∀ P : FinExpSum, CuspCondAt κ f A P → ∀ n : ℤ, ν n ≤ 0 →
          qperCoeff (fun τ ↦ F τ - Fm τ) h (ν n) 1 = P.c (ν n)) := by
  intro κ F m ν
  have hκ : κ ≤ 2 := by
    show (k2 : ℝ) / 2 ≤ 2
    have : (k2 : ℝ) ≤ 4 := by exact_mod_cast hk
    linarith
  have hf' := hf
  obtain ⟨hfs, hfw, hΔ, hcusp⟩ := hf'
  have hFs : ContDiffOn ℝ ∞ F uhp := hf_slash_smooth hfs A
  have hxid : DifferentiableOn ℂ (xiOperator κ f) uhp :=
    (hyperbolicLaplacian_factor κ (hfs.of_le (by simp))).2.1 hΔ
  have hGF : ∀ τ ∈ uhp, slashR (2 - κ) (xiOperator κ f) A τ = xiOperator κ F τ := fun τ hτ =>
    (xiOperator_slash.1 κ hfs A τ hτ).symm
  obtain ⟨hGd, hGper, hvan⟩ := hf_xi_cusp hκ hf A hh hper
  set G := slashR (2 - κ) (xiOperator κ f) A with hGdef
  obtain ⟨-, -, hsum, hexp, -, -⟩ := qExpansion_quasiperiodic hh hGd hGper
  set c : ℤ → ℂ := fun n ↦ qperCoeff G h (((n : ℝ) + -θ) / h) 1 with hcdef
  set b : ℕ → ℂ := fun k ↦ c ((k : ℤ) + 1) with hbdef
  have hm : ∀ k : ℕ, m k = ((((k : ℤ) + 1 : ℤ) : ℝ) + -θ) / h := fun k => by
    simp only [m]; push_cast; ring
  have hm₀ : 0 < (1 - θ) / h := div_pos (by linarith) hh
  have hmm₀ : ∀ k : ℕ, (1 - θ) / h ≤ m k := fun k => by
    simp only [m]; gcongr; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmpos : ∀ k : ℕ, 0 < m k := fun k => lt_of_lt_of_le hm₀ (hmm₀ k)
  -- the expansion of `ξ F`
  have hxiexp : ∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (xiOperator κ F τ) := by
    intro τ hτ
    rw [← hGF τ hτ]
    have hZ := (hexp τ hτ).2
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) := fun a b hab => by
      simpa using hab
    have hz : ∀ n ∉ Set.range (fun k : ℕ ↦ (k : ℤ) + 1),
        c n * ee ((((((n : ℝ) + -θ) / h) : ℝ) : ℂ) * τ) = 0 := by
      intro n hn
      have hn0 : n ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hn ⟨(n - 1).toNat, by simp; omega⟩
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      have : ((n : ℝ) + -θ) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
      rw [show c n = 0 from hvan n this, zero_mul]
    have := (hinj.hasSum_iff hz).2 hZ
    convert this using 2 with k
    simp only [Function.comp, hbdef, hm k]
  -- summability of the coefficients
  have hbsum : ∀ v : ℝ, 0 < v → Summable (fun k : ℕ ↦ ‖b k‖ * Real.exp (-2 * π * m k * v)) := by
    intro v hv
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) := fun a b hab => by
      simpa using hab
    have := (hsum v hv).comp_injective hinj
    convert this using 2 with k
    simp only [Function.comp, hbdef, hm k]
    rfl
  -- (a)
  have hcuspf : xiOperator κ f ∈ cuspForms (2 - κ) Γ (fun γ ↦ conj (lam γ)) := by
    refine ⟨hxid, xiOperator_slash.2.2.1 κ Γ lam hfs hfw, fun A' => ?_⟩
    obtain ⟨h', θ', hh', hper'⟩ := hf_quasiPeriodic hΓ hfw A'
    obtain ⟨-, hq, hv⟩ := hf_xi_cusp hκ hf A' hh' hper'
    exact ⟨h', -θ', hh', hq, fun n hn => hv n (by simpa using hn)⟩
  refine ⟨⟨hxid, xiOperator_slash.2.2.1 κ Γ lam hfs hfw, hGF, hcuspf⟩, b, hxiexp, ?_⟩
  intro Fm
  set T : ℕ → ℂ → ℂ := fun n τ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
    (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ) with hTdef
  have hFmT : ∀ τ, Fm τ = ∑' n, T n τ := fun τ => rfl
  -- uniform term bounds above height `v₁`
  have hTb : ∀ v₁ : ℝ, 0 < v₁ → ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (τ : ℂ), v₁ ≤ τ.im →
      ‖T n τ‖ ≤ K * τ.im ^ (-κ) * (‖b n‖ * Real.exp (-2 * π * m n * τ.im)) := by
    intro v₁ hv₁
    obtain ⟨CΓ, hCΓ⟩ := incGamma_le (1 - κ) (x₀ := 4 * π * ((1 - θ) / h) * v₁) (by positivity)
    exact ⟨max CΓ 0 / (4 * π * ((1 - θ) / h)), by positivity, fun n τ hτ =>
      hf_term_le hm₀ (hmm₀ n) hv₁ hCΓ (b n) hτ⟩
  have hsummT : ∀ τ ∈ uhp, Summable (fun n : ℕ ↦ ‖T n τ‖) := by
    intro τ hτ
    have hv : 0 < τ.im := hτ
    obtain ⟨K, -, hK⟩ := hTb τ.im hv
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hK n τ le_rfl)
      (((hbsum τ.im hv).mul_left (K * τ.im ^ (-κ))))
  have hFmqp : QuasiPeriodic Fm h θ := by
    intro τ hτ
    rw [hFmT, hFmT, ← tsum_mul_left]
    congr 1; ext n
    simp only [hTdef]
    have him : (τ + (h : ℂ)).im = τ.im := by simp
    rw [him]
    have he : ee (-(m n : ℂ) * (τ + h)) = ee θ * ee (-(m n : ℂ) * τ) := by
      have hmh : (m n : ℂ) * h = ((n : ℤ) : ℂ) + 1 - θ := by
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        simp only [m]; push_cast; field_simp
      rw [hf_ee_add, show -(m n : ℂ) * (τ + h) = ((-((n : ℤ) + 1) : ℤ) : ℂ) + (θ + -(m n : ℂ) * τ) by
        push_cast; linear_combination -hmh, ← hf_ee_add, hf_ee_int, one_mul]
    rw [he]; ring
  refine ⟨⟨hsummT, ?_, ?_, ?_⟩, ?_⟩
  · -- locally uniform convergence
    intro U hU x hx
    have hv : 0 < x.im := hx
    set N : Set ℂ := {z | x.im / 2 < z.im ∧ z.im < 2 * x.im}
    have hNo : IsOpen N := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hxN : x ∈ N := ⟨by linarith, by linarith⟩
    obtain ⟨K, hK0, hK⟩ := hTb (x.im / 2) (by positivity)
    set u : ℕ → ℝ := fun n ↦ K * ((x.im / 2) ^ (-κ) + (2 * x.im) ^ (-κ)) *
      (‖b n‖ * Real.exp (-2 * π * m n * (x.im / 2)))
    have hu : Summable u := (hbsum (x.im / 2) (by positivity)).mul_left _
    have hfu : ∀ n z, z ∈ N → ‖T n z‖ ≤ u n := by
      intro n z hz
      refine (hK n z hz.1.le).trans ?_
      have h1 : z.im ^ (-κ) ≤ (x.im / 2) ^ (-κ) + (2 * x.im) ^ (-κ) :=
        hf_rpow_two_sided (by positivity) hz.1.le hz.2.le
      have hq := mul_nonneg (mul_nonneg Real.pi_pos.le (hmpos n).le) (sub_nonneg.2 hz.1.le)
      have h2 : Real.exp (-2 * π * m n * z.im) ≤ Real.exp (-2 * π * m n * (x.im / 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
      simp only [u]
      gcongr
    exact ⟨N, mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hxN), tendstoUniformlyOn_tsum hu hfu U hU⟩
  · exact hFmqp
  · -- the bound for `v ≥ 1`
    obtain ⟨K, hK0, hK⟩ := hTb 1 one_pos
    set S₁ := ∑' n, ‖b n‖ * Real.exp (-2 * π * m n * 1)
    have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ => by positivity
    refine ⟨K * S₁ * Real.exp (2 * π * ((1 - θ) / h)), fun τ hτ => ?_⟩
    have hv : 0 < τ.im := by linarith
    have hτU : τ ∈ uhp := hv
    have hpt : ∀ n, ‖T n τ‖ ≤ K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) *
        (‖b n‖ * Real.exp (-2 * π * m n * 1)) := by
      intro n
      refine (hK n τ hτ).trans ?_
      have h1 : Real.exp (-2 * π * m n * τ.im) ≤
          Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * Real.exp (-2 * π * m n * 1) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2
        have := hmm₀ n
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.2 this),
          mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hτ)]
      have h0 : 0 ≤ K * τ.im ^ (-κ) := mul_nonneg hK0 (Real.rpow_nonneg hv.le _)
      calc K * τ.im ^ (-κ) * (‖b n‖ * Real.exp (-2 * π * m n * τ.im))
          ≤ K * τ.im ^ (-κ) * (‖b n‖ * (Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) *
              Real.exp (-2 * π * m n * 1))) := by gcongr
        _ = _ := by ring
    have hsb := (hbsum 1 one_pos).mul_left
      (K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)))
    have hp : τ.im ^ (-κ) ≤ τ.im ^ (max 0 (-κ)) :=
      Real.rpow_le_rpow_of_exponent_le hτ (le_max_right _ _)
    calc ‖Fm τ‖ = ‖∑' n, T n τ‖ := by rw [hFmT]
      _ ≤ ∑' n, ‖T n τ‖ := norm_tsum_le_tsum_norm (hsummT τ hτU)
      _ ≤ ∑' n, K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) *
            (‖b n‖ * Real.exp (-2 * π * m n * 1)) := (hsummT τ hτU).tsum_le_tsum hpt hsb
      _ = K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * S₁ := tsum_mul_left
      _ ≤ K * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * S₁ := by
          gcongr
      _ = _ := by
          rw [show -2 * π * ((1 - θ) / h) * (τ.im - 1) =
            2 * π * ((1 - θ) / h) + -2 * π * ((1 - θ) / h) * τ.im by ring, Real.exp_add]
          ring
  · -- (c)
    have hFmd : ∀ τ ∈ uhp, DifferentiableAt ℝ Fm τ ∧ LerchSums.wirtingerUBar Fm τ =
        conj ((2 * I * ((τ.im ^ κ : ℝ) : ℂ))⁻¹) * conj (∑' n, b n * ee ((m n : ℂ) * τ)) :=
      fun τ hτ => hf_ubar_series hm₀ hmm₀ hbsum hτ (hsummT τ hτ).of_norm
    have hFd : ∀ τ ∈ uhp, DifferentiableAt ℝ F τ := fun τ hτ =>
      (hFs.contDiffAt (hf_uhp_open.mem_nhds hτ)).differentiableAt (by simp)
    have hHd : DifferentiableOn ℂ (fun τ ↦ F τ - Fm τ) uhp := by
      refine LerchSums.differentiableOn_of_wirtingerUBar_eq_zero hf_uhp_open
        (fun τ hτ => ((hFd τ hτ).sub (hFmd τ hτ).1).differentiableWithinAt) fun τ hτ => ?_
      have hv : 0 < τ.im := hτ
      have hne : (2 * I * ((τ.im ^ κ : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
          (by exact_mod_cast (Real.rpow_pos_of_pos hv κ).ne')
      have hubF : LerchSums.wirtingerUBar F τ =
          conj ((2 * I * ((τ.im ^ κ : ℝ) : ℂ))⁻¹) * conj (xiOperator κ F τ) := by
        rw [show xiOperator κ F τ = 2 * I * ((τ.im ^ κ : ℝ) : ℂ) *
          conj (LerchSums.wirtingerUBar F τ) from rfl, ← map_mul, ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul, Complex.conj_conj]
      have hsub : LerchSums.wirtingerUBar (fun τ ↦ F τ - Fm τ) τ =
          LerchSums.wirtingerUBar F τ - LerchSums.wirtingerUBar Fm τ := by
        unfold LerchSums.wirtingerUBar
        rw [fderiv_fun_sub (hFd τ hτ) (hFmd τ hτ).1]
        simp only [ContinuousLinearMap.sub_apply]
        ring
      rw [hsub, hubF, (hFmd τ hτ).2, (hxiexp τ hτ).tsum_eq, sub_self]
    have hHqp : QuasiPeriodic (fun τ ↦ F τ - Fm τ) h θ := fun τ hτ => by
      show F (τ + h) - Fm (τ + h) = ee θ * (F τ - Fm τ)
      rw [show F (τ + h) = ee θ * F τ from hper τ hτ, hFmqp τ hτ]; ring
    refine ⟨hHd, hHqp, fun P hP n hn => ?_⟩
    obtain ⟨C, ε, y₀, hε, hy₀, hPb⟩ := hP
    obtain ⟨hind, hcb, -⟩ := qExpansion_quasiperiodic hh hHd hHqp
    have hlat := (singularPart_unique_exponents.2 hh hFs.continuousOn hper).2 P hε
      (fun τ hτ => hPb τ hτ)
    -- the bound on `F⁻` for `v ≥ 1`
    obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
        ‖Fm τ‖ ≤ C₂ * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * τ.im) := by
      obtain ⟨K, hK0, hK⟩ := hTb 1 one_pos
      set S₁ := ∑' n, ‖b n‖ * Real.exp (-2 * π * m n * 1)
      refine ⟨K * S₁ * Real.exp (2 * π * ((1 - θ) / h)), fun τ hτ => ?_⟩
      have hv : 0 < τ.im := by linarith
      have hτU : τ ∈ uhp := hv
      have hpt : ∀ n, ‖T n τ‖ ≤ K * τ.im ^ (-κ) *
          Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * (‖b n‖ * Real.exp (-2 * π * m n * 1)) := by
        intro n
        refine (hK n τ hτ).trans ?_
        have h1 : Real.exp (-2 * π * m n * τ.im) ≤
            Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * Real.exp (-2 * π * m n * 1) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.2
          have := hmm₀ n
          nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.2 this),
            mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hτ)]
        have h0 : 0 ≤ K * τ.im ^ (-κ) := mul_nonneg hK0 (Real.rpow_nonneg hv.le _)
        calc K * τ.im ^ (-κ) * (‖b n‖ * Real.exp (-2 * π * m n * τ.im))
            ≤ K * τ.im ^ (-κ) * (‖b n‖ * (Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) *
                Real.exp (-2 * π * m n * 1))) := by gcongr
          _ = _ := by ring
      have hsb := (hbsum 1 one_pos).mul_left
        (K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)))
      have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ => by positivity
      have hp : τ.im ^ (-κ) ≤ τ.im ^ (max 0 (-κ)) :=
        Real.rpow_le_rpow_of_exponent_le hτ (le_max_right _ _)
      calc ‖Fm τ‖ = ‖∑' n, T n τ‖ := by rw [hFmT]
        _ ≤ ∑' n, ‖T n τ‖ := norm_tsum_le_tsum_norm (hsummT τ hτU)
        _ ≤ ∑' n, K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) *
              (‖b n‖ * Real.exp (-2 * π * m n * 1)) := (hsummT τ hτU).tsum_le_tsum hpt hsb
        _ = K * τ.im ^ (-κ) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * S₁ := tsum_mul_left
        _ ≤ K * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * (τ.im - 1)) * S₁ := by
            gcongr
        _ = _ := by
            rw [show -2 * π * ((1 - θ) / h) * (τ.im - 1) =
              2 * π * ((1 - θ) / h) + -2 * π * ((1 - θ) / h) * τ.im by ring, Real.exp_add]
            ring
    obtain ⟨Kp, hKp⟩ := hk_rpow_exp_bound (p := max 0 (-κ)) (b := π * ((1 - θ) / h))
      (le_max_left _ _) (by positivity)
    set δ := min ε (π * ((1 - θ) / h))
    have hδ : 0 < δ := lt_min hε (by positivity)
    set d : ℂ := qperCoeff (fun τ ↦ F τ - Fm τ) h (ν n) 1 - P.c (ν n)
    suffices hd : d = 0 by simpa [d, sub_eq_zero] using hd
    refine hf_zero_of_decay (K := max C 0 + max C₂ 0 * max Kp 0) (V := max 1 y₀) hδ
      fun v hV hv => ?_
    have hv1 : 1 ≤ v := (le_max_left _ _).trans hV
    have hvy : y₀ ≤ v := (le_max_right _ _).trans hV
    -- `d` is the coefficient of `F⁺ - P`
    have hPc : ContinuousOn P.eval uhp := (hf_P_diff P).continuous.continuousOn
    have hHc : ContinuousOn (fun τ ↦ F τ - Fm τ) uhp := hHd.continuousOn
    have hD : DifferentiableOn ℂ (fun τ ↦ (F τ - Fm τ) - P.eval τ) uhp :=
      hHd.sub (hf_P_diff P).differentiableOn
    have hDqp : QuasiPeriodic (fun τ ↦ (F τ - Fm τ) - P.eval τ) h θ := fun τ hτ => by
      show (F (τ + h) - Fm (τ + h)) - P.eval (τ + h) = ee θ * ((F τ - Fm τ) - P.eval τ)
      have e1 : F (τ + h) - Fm (τ + h) = ee θ * (F τ - Fm τ) := hHqp τ hτ
      rw [e1, hf_P_qper P hh hlat τ]; ring
    have hd' : d = qperCoeff (fun τ ↦ (F τ - Fm τ) - P.eval τ) h (ν n) 1 := by
      rw [hf_qper_sub hHc hPc _ _ one_pos, hf_qper_P P hh hlat n]
    have hbd := (qExpansion_quasiperiodic hh hD hDqp).2.1 n (v := v)
      (M := (max C 0 + max C₂ 0 * max Kp 0) * Real.exp (-δ * v)) hv (fun u => by
        have him : ((u : ℂ) + (v : ℂ) * I).im = v := by simp
        set z := (u : ℂ) + (v : ℂ) * I
        have h1 := hPb z (by rw [him]; exact hvy)
        have h2 := hC₂ z (by rw [him]; exact hv1)
        rw [him] at h1 h2
        have hkp := hKp v hv
        have e1 : C * Real.exp (-ε * v) ≤ max C 0 * Real.exp (-δ * v) := by
          gcongr
          · exact le_max_left _ _
          · exact min_le_left _ _
        have e2 : C₂ * v ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * v) ≤
            max C₂ 0 * max Kp 0 * Real.exp (-δ * v) := by
          have hsplit : Real.exp (-2 * π * ((1 - θ) / h) * v) =
              Real.exp (-(π * ((1 - θ) / h)) * v) * Real.exp (-(π * ((1 - θ) / h)) * v) := by
            rw [← Real.exp_add]; ring_nf
          have hδ2 : Real.exp (-(π * ((1 - θ) / h)) * v) ≤ Real.exp (-δ * v) := by
            apply Real.exp_le_exp.2
            have := min_le_right ε (π * ((1 - θ) / h))
            nlinarith
          calc C₂ * v ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / h) * v)
              ≤ max C₂ 0 * (v ^ (max 0 (-κ)) * Real.exp (-(π * ((1 - θ) / h)) * v)) *
                  Real.exp (-(π * ((1 - θ) / h)) * v) := by
                rw [hsplit]
                have : 0 ≤ v ^ (max 0 (-κ)) * Real.exp (-(π * ((1 - θ) / h)) * v) *
                  Real.exp (-(π * ((1 - θ) / h)) * v) := by positivity
                nlinarith [le_max_left C₂ 0]
            _ ≤ max C₂ 0 * max Kp 0 * Real.exp (-δ * v) := by
                have hA : v ^ (max 0 (-κ)) * Real.exp (-(π * ((1 - θ) / h)) * v) ≤ max Kp 0 :=
                  hkp.trans (le_max_left _ _)
                have hC0 : 0 ≤ max C₂ 0 := le_max_right _ _
                have hK0 : 0 ≤ max Kp 0 := le_max_right _ _
                calc max C₂ 0 * (v ^ (max 0 (-κ)) * Real.exp (-(π * ((1 - θ) / h)) * v)) *
                      Real.exp (-(π * ((1 - θ) / h)) * v)
                    ≤ max C₂ 0 * max Kp 0 * Real.exp (-(π * ((1 - θ) / h)) * v) := by gcongr
                  _ ≤ _ := by gcongr
        calc ‖(F z - Fm z) - P.eval z‖ = ‖(F z - P.eval z) - Fm z‖ := by ring_nf
          _ ≤ ‖F z - P.eval z‖ + ‖Fm z‖ := norm_sub_le _ _
          _ ≤ C * Real.exp (-ε * v) + C₂ * v ^ (max 0 (-κ)) *
                Real.exp (-2 * π * ((1 - θ) / h) * v) := add_le_add h1 h2
          _ ≤ _ := by rw [add_mul]; exact add_le_add e1 e2)
    rw [hd']
    have hνn : ν n ≤ 0 := hn
    calc ‖qperCoeff (fun τ ↦ (F τ - Fm τ) - P.eval τ) h (ν n) 1‖
        ≤ Real.exp (2 * π * ν n * v) * ((max C 0 + max C₂ 0 * max Kp 0) * Real.exp (-δ * v)) := hbd
      _ ≤ 1 * ((max C 0 + max C₂ 0 * max Kp 0) * Real.exp (-δ * v)) := by
          gcongr
          exact Real.exp_le_one_iff.2 (by
            nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (neg_nonneg.2 hνn)) hv.le])
      _ ≤ (max C 0 + max C₂ 0 * max Kp 0) * v * Real.exp (-δ * v) := by
          rw [one_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hv1)
            (by positivity)

/-! ### Proof of row 9.3.3 (`p8:prop:xishadow`) -/

private lemma hf_coeff_eq_P {H : ℂ → ℂ} (hHd : DifferentiableOn ℂ H uhp) {h θ : ℝ} (hh : 0 < h)
    (hHqp : QuasiPeriodic H h θ) (P : FinExpSum)
    (hlat : ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∃ n : ℤ, ν = ((n : ℝ) + θ) / h)
    {C ε y₀ : ℝ} (hε : 0 < ε) (hb : ∀ τ : ℂ, y₀ ≤ τ.im → ‖H τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im))
    (n : ℤ) (hn : ((n : ℝ) + θ) / h ≤ 0) :
    qperCoeff H h (((n : ℝ) + θ) / h) 1 = P.c (((n : ℝ) + θ) / h) := by
  set ν := ((n : ℝ) + θ) / h
  set d : ℂ := qperCoeff H h ν 1 - P.c ν
  suffices hd : d = 0 by simpa [d, sub_eq_zero] using hd
  have hPc : ContinuousOn P.eval uhp := (hf_P_diff P).continuous.continuousOn
  have hD : DifferentiableOn ℂ (fun τ ↦ H τ - P.eval τ) uhp := hHd.sub (hf_P_diff P).differentiableOn
  have hDqp : QuasiPeriodic (fun τ ↦ H τ - P.eval τ) h θ := fun τ hτ => by
    show H (τ + h) - P.eval (τ + h) = ee θ * (H τ - P.eval τ)
    rw [hHqp τ hτ, hf_P_qper P hh hlat τ]; ring
  have hd' : d = qperCoeff (fun τ ↦ H τ - P.eval τ) h ν 1 := by
    rw [hf_qper_sub hHd.continuousOn hPc _ _ one_pos, hf_qper_P P hh hlat n]
  refine hf_zero_of_decay (K := max C 0) (V := max 1 y₀) hε fun v hV hv => ?_
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hV
  have hvy : y₀ ≤ v := (le_max_right _ _).trans hV
  have hbd := (qExpansion_quasiperiodic hh hD hDqp).2.1 n (v := v)
    (M := max C 0 * Real.exp (-ε * v)) hv (fun u => by
      have him : ((u : ℂ) + (v : ℂ) * I).im = v := by simp
      have h1 := hb ((u : ℂ) + (v : ℂ) * I) (by rw [him]; exact hvy)
      rw [him] at h1
      exact h1.trans (by gcongr; exact le_max_left _ _))
  rw [hd']
  calc ‖qperCoeff (fun τ ↦ H τ - P.eval τ) h ν 1‖
      ≤ Real.exp (2 * π * ν * v) * (max C 0 * Real.exp (-ε * v)) := hbd
    _ ≤ 1 * (max C 0 * Real.exp (-ε * v)) := by
        gcongr
        exact Real.exp_le_one_iff.2 (by
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (neg_nonneg.2 hn)) hv.le])
    _ ≤ max C 0 * v * Real.exp (-ε * v) := by
        rw [one_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hv1)
          (le_max_right _ _)

private lemma hf_norm_slashFactor (k2 : ℤ) (γ : SL(2, ℤ)) : ‖slashFactor k2 γ‖ = 1 := by
  unfold slashFactor
  split_ifs
  · simp
  · rw [norm_mul, norm_zpow]
    have h1 : ‖FifthOrderVector.Theta.epsD (γ 1 1)‖ = 1 := by
      unfold FifthOrderVector.Theta.epsD; split_ifs <;> simp
    have h2 : ‖((FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℤ) : ℂ)‖ = 1 := by
      have hg : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          have := γ.2; rw [Matrix.det_fin_two] at this; exact this
        have hc : Int.gcd (γ 1 0) (γ 1 1) = 1 :=
          Int.isCoprime_iff_gcd_eq_one.1 ⟨-γ 0 1, γ 0 0, by linear_combination hdet⟩
        show Nat.gcd (γ 1 0).natAbs (((γ 1 1).natAbs : ℤ)).natAbs = 1
        rw [Int.natAbs_natCast]; exact hc
      unfold FifthOrderVector.Theta.extJacobiSym
      rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> split_ifs <;> simp [h]
    rw [h1, h2, one_zpow, one_mul]

/-! ### Row 9.3.3: `ξ` computes the shadow (`p8:prop:xishadow`) -/

/-- **Proposition 9.3.3** (`p8:prop:xishadow`). Let `k = k2/2 ≥ 3/2`, `Γ = Γ₀(N)` or `Γ₁(N)`
(`4 ∣ N` if `k ∉ ℤ`), `χ` a Nebentypus (unimodular on residues prime to `N`), and
`f ∈ H_{2-k}(Γ, χ)`. Then
`f⁻ = ∑_{n<0} c⁻(n) Γ(k-1, -4πnv) qⁿ` (so `f - f⁻` is holomorphic) and
`ξ_{2-k} f = -(4π)^{k-1} ∑_{n≥1} \overline{c⁻(-n)} n^{k-1} qⁿ ∈ S_k(Γ)`; moreover `ξ_{2-k} f = 0`
iff `f` is weakly holomorphic. (The indices below are `n ↦ -(n + 1)` resp. `n ↦ n + 1`; the
multipliers in the naive-slash sense of `p8:rem:cuspconv` are explicit: `f` has naive multiplier
`v(γ) = χ(d) / slashFactor (4 - k2) γ` and `ξ_{2-k} f` has `\overline{v(γ)}`, as in row 9.3.2.) -/
theorem xi_of_harmonic {k2 : ℤ} (hk : 3 ≤ k2) {N : ℕ} (hN : 0 < N) (hN4 : Odd k2 → 4 ∣ N)
    {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {χ : ℤ → ℂ} (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) {f : ℂ → ℂ}
    (hf : f ∈ HarmonicMaassForm (4 - k2) Γ χ) :
    let k : ℝ := (k2 : ℝ) / 2
    let v : SL(2, ℤ) → ℂ := fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ
    ∃ cm : ℕ → ℂ,
      DifferentiableOn ℂ (fun τ ↦ f τ - ∑' n : ℕ, cm n *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) uhp ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -((4 * π) ^ (k - 1) : ℝ) * conj (cm n) *
          ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) * ee (((n : ℂ) + 1) * τ))
        (xiOperator (2 - k) f τ)) ∧
      xiOperator (2 - k) f ∈ cuspForms k Γ (fun γ ↦ conj (v γ)) ∧
      ((∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0) ↔ WeaklyHolomorphicForm (2 - k) Γ v f) := by
  intro k v
  haveI : NeZero N := ⟨hN.ne'⟩
  have hΓfin : Γ.FiniteIndex := by rcases hΓ with rfl | rfl <;> infer_instance
  have hΓ0 : ∀ γ ∈ Γ, (N : ℤ) ∣ γ 1 0 := by
    rcases hΓ with rfl | rfl
    · intro γ hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    · intro γ hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((CongruenceSubgroup.Gamma1_mem N γ).1 hγ).2.2
  have hTmem : ModularGroup.T ∈ Γ := by
    rcases hΓ with rfl | rfl
    · rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]
    · rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.T]
  set κ : ℝ := ((4 - k2 : ℤ) : ℝ) / 2 with hκdef
  have hκ : κ = 2 - k := by simp only [κ, k]; push_cast; ring
  obtain ⟨hfs, hfsl, hΔ, hcusp⟩ := hf
  have hslash : ∀ γ τ, slash (4 - k2) f γ τ = slashFactor (4 - k2) γ * slashR κ f γ τ := by
    intro γ τ; unfold slash slashR; congr 3; simp only [κ]; push_cast; ring
  have hsf : ∀ γ, slashFactor (4 - k2) γ ≠ 0 := fun γ h => by
    have := hf_norm_slashFactor (4 - k2) γ; rw [h, norm_zero] at this; exact zero_ne_one this
  have hw : HasWeightMultiplier κ Γ v f := by
    intro γ hγ
    have hcop : IsCoprime (γ 1 1) (N : ℤ) := by
      obtain ⟨t, ht⟩ := hΓ0 γ hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.2; rw [Matrix.det_fin_two] at this; exact this
      exact ⟨γ 0 0, -(γ 0 1 * t), by rw [ht] at hdet; linear_combination hdet⟩
    refine ⟨?_, fun τ hτ => ?_⟩
    · show ‖χ (γ 1 1) / slashFactor (4 - k2) γ‖ = 1
      rw [norm_div, hf_norm_slashFactor, div_one]; exact hχ _ hcop
    · have := hfsl γ hγ τ hτ
      rw [hslash] at this
      show slashR κ f γ τ = χ (γ 1 1) / slashFactor (4 - k2) γ * f τ
      field_simp [hsf γ]
      linear_combination this
  have hharm : f ∈ harmonicSpace κ Γ v := ⟨hfs, hw, hΔ, hcusp⟩
  have hF1 : ∀ z, slashR κ f 1 z = f z := fun z => by
    unfold slashR; rw [hk_mob_one]; simp [jAut]
  have hsfT : slashFactor (4 - k2) ModularGroup.T = 1 := by
    unfold slashFactor
    split_ifs
    · rfl
    · simp [ModularGroup.T, FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hsf1 : slashFactor (4 - k2) 1 = 1 := by
    unfold slashFactor
    split_ifs
    · rfl
    · simp [FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hχ1 : ∀ τ ∈ uhp, χ 1 * f τ = f τ := fun τ hτ => by
    have := hfsl 1 Γ.one_mem τ hτ
    rw [hslash, hsf1, one_mul, hF1] at this
    simpa using this.symm
  have hfT : ∀ τ ∈ uhp, f (τ + 1) = f τ := fun τ hτ => by
    have := (hw ModularGroup.T hTmem).2 τ hτ
    have hl : slashR κ f ModularGroup.T τ = f (τ + 1) := by
      unfold slashR mob jAut; simp [ModularGroup.T]
    rw [hl] at this
    rw [this]
    show χ (ModularGroup.T 1 1) / slashFactor (4 - k2) ModularGroup.T * f τ = f τ
    rw [hsfT, div_one]
    simpa [ModularGroup.T] using hχ1 τ hτ
  have hper : QuasiPeriodic (slashR κ f 1) 1 0 := fun τ hτ => by
    rw [hF1, hF1]; push_cast
    rw [hfT τ hτ]; simp [ee]
  obtain ⟨⟨hxid, -, -, hcuspf⟩, b, hbexp, -, hHd, -, -⟩ :=
    HarmonicMaassForm.fourier (k2 := 4 - k2) (by omega) hΓfin hharm 1 one_pos le_rfl one_pos hper
  have hF1' : slashR κ f 1 = f := funext hF1
  simp only [← hκdef, hF1'] at hHd hbexp hcuspf
  rw [hκ] at hHd hbexp hcuspf hw
  rw [show (2 : ℝ) - (2 - k) = k by ring] at hcuspf
  have r1 : (2 : ℝ) - k - 1 = 1 - k := by ring
  have r2 : (1 : ℝ) - (2 - k) = k - 1 := by ring
  simp only [r1, r2, sub_zero, div_one] at hHd hbexp
  have hk1 : (1 : ℝ) < k := by
    simp only [k]; have : (3 : ℝ) ≤ k2 := by exact_mod_cast hk
    linarith
  set cm : ℕ → ℂ := fun n ↦ -(conj (b n)) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) with hcm
  refine ⟨cm, ?_, ?_, hcuspf, ?_⟩
  · refine hHd.congr fun τ hτ => ?_
    show f τ - ∑' n : ℕ, cm n * (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) *
        ee (-((n : ℂ) + 1) * τ) =
      f τ - ∑' n : ℕ, -(conj (b n)) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-(((n : ℝ) + 1 : ℝ) : ℂ) * τ)
    refine congrArg (f τ - ·) (tsum_congr fun n => ?_)
    simp only [hcm]; push_cast; ring
  · intro τ hτ
    convert hbexp τ hτ using 1
    funext n
    simp only [hcm]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < 4 * π := by positivity
    have hpow : (4 * π) ^ (k - 1) * (4 * π * ((n : ℝ) + 1)) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1) = 1 := by
      rw [Real.mul_rpow h4.le hn.le]
      have a1 : (4 * π) ^ (k - 1) * (4 * π) ^ (1 - k) = 1 := by
        rw [← Real.rpow_add h4]; simp
      have a2 : ((n : ℝ) + 1) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1) = 1 := by
        rw [← Real.rpow_add hn]; simp
      calc (4 * π) ^ (k - 1) * ((4 * π) ^ (1 - k) * ((n : ℝ) + 1) ^ (1 - k)) * ((n : ℝ) + 1) ^ (k - 1)
          = ((4 * π) ^ (k - 1) * (4 * π) ^ (1 - k)) *
            (((n : ℝ) + 1) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1)) := by ring
        _ = 1 := by rw [a1, a2, one_mul]
    have hpowC : (((4 * π) ^ (k - 1) : ℝ) : ℂ) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) *
        ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hpow
    rw [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
    push_cast at hpowC ⊢
    linear_combination (b n * ee (((n : ℂ) + 1) * τ)) * hpowC
  · have hw' : HasWeightMultiplier (2 - k) Γ v f := hw
    have hcusp' : ∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt (2 - k) f A P := by
      rw [← hκ]; exact hcusp
    constructor
    · intro h0
      have hfd : DifferentiableOn ℂ f uhp := by
        refine LerchSums.differentiableOn_of_wirtingerUBar_eq_zero hf_uhp_open
          (hfs.differentiableOn (by simp)) fun τ hτ => ?_
        have h1 := h0 τ hτ
        unfold xiOperator at h1
        have hv : (0 : ℝ) < τ.im := hτ
        have hne : (2 * I * ((τ.im ^ (2 - k) : ℝ) : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
            (by exact_mod_cast (Real.rpow_pos_of_pos hv _).ne')
        have := (mul_eq_zero.1 h1).resolve_left hne
        simpa using this
      refine ⟨hΓfin, hfd, hw', fun A => ?_⟩
      obtain ⟨h, θ, hh, hqp⟩ := hf_quasiPeriodic hΓfin hw' A
      obtain ⟨P, C, ε, y₀, hε, -, hPb⟩ := hcusp' A
      have hFd := hk_slashR_diff (w := 2 - k) hfd A
      have hlat := (singularPart_unique_exponents.2 hh hFd.continuousOn hqp).2 P hε
        (fun τ hτ => hPb τ hτ)
      refine ⟨h, θ, hh, hqp, ?_⟩
      have hinj : Function.Injective (fun n : ℤ ↦ ((n : ℝ) + θ) / h) := fun a c hac => by
        have : (a : ℝ) = c := by
          have := hac; simp only at this
          field_simp at this; linarith
        exact_mod_cast this
      refine ((P.exps.finite_toSet).preimage hinj.injOn).subset fun n hn => ?_
      obtain ⟨hneg, hne⟩ := hn
      have heq := hf_coeff_eq_P hFd hh hqp P hlat hε (fun τ hτ => hPb τ hτ) n hneg.le
      rw [heq] at hne
      show ((n : ℝ) + θ) / h ∈ P.exps
      by_contra hmem
      exact hne (by simp [FinExpSum.c, hmem])
    · rintro ⟨-, hfd, -, -⟩ τ hτ
      unfold xiOperator
      rw [LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hfd.differentiableAt
        (hf_uhp_open.mem_nhds hτ))]
      simp

/-! ### Auxiliary data for row 9.5.3 (`p8:lem:Fminusradial`, proved in `HarmonicMaass/Core.lean`) -/

/-- Exponential decay of a holomorphic quasi-periodic function whose expansion has only positive
exponents. -/
private lemma hf_cusp_decay {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G uhp) {h θ : ℝ} (hh : 0 < h)
    (hGper : QuasiPeriodic G h θ)
    (hvan : ∀ n : ℤ, ((n : ℝ) + θ) / h ≤ 0 → qperCoeff G h (((n : ℝ) + θ) / h) 1 = 0) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ z : ℂ, 1 / 2 ≤ z.im → ‖G z‖ ≤ C * Real.exp (-β * z.im) := by
  obtain ⟨-, -, hsum, hexp, -, -⟩ := qExpansion_quasiperiodic hh hGd hGper
  set ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / h with hνdef
  set c : ℤ → ℂ := fun n ↦ qperCoeff G h (ν n) 1 with hcdef
  set n₀ : ℤ := ⌊-θ⌋ + 1 with hn₀
  have hν₀ : 0 < ν n₀ := by
    simp only [hνdef, hn₀]; push_cast
    have := Int.lt_floor_add_one (-θ)
    exact div_pos (by linarith) hh
  have hνpos : ∀ n : ℤ, 0 < ν n → ν n₀ ≤ ν n := by
    intro n hn
    simp only [hνdef] at hn ⊢
    have h1 : -θ < n := by
      have := (div_pos_iff_of_pos_right hh).1 hn; linarith
    have h2 : ⌊-θ⌋ < n := Int.floor_lt.2 h1
    have h3 : n₀ ≤ n := by omega
    gcongr
  set S₁ := ∑' n : ℤ, ‖c n‖ * Real.exp (-2 * π * ν n * (1 / 2))
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ => by positivity
  refine ⟨S₁ * Real.exp (2 * π * ν n₀ * (1 / 2)), 2 * π * ν n₀, by positivity, by positivity,
    fun z hz => ?_⟩
  have hzU : z ∈ uhp := show 0 < z.im by linarith
  obtain ⟨hs1, hF⟩ := hexp z hzU
  have hbound : ‖G z‖ ≤ S₁ * Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2)) := by
    rw [← hF.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    rw [← tsum_mul_right]
    refine hs1.tsum_le_tsum (fun n => ?_) ((hsum (1 / 2) (by norm_num)).mul_right _)
    show ‖c n * ee ((ν n : ℂ) * z)‖ ≤ ‖c n‖ * Real.exp (-2 * π * ν n * (1 / 2)) *
      Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2))
    rw [norm_mul, hk_norm_ee_mul, mul_assoc (‖c n‖), ← Real.exp_add]
    by_cases hn : 0 < ν n
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := hνpos n hn
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hz)]
    · have hc0 : c n = 0 := hvan n (le_of_not_gt hn)
      rw [hc0]; simp
  calc ‖G z‖ ≤ S₁ * Real.exp (-(2 * π * ν n₀) * (z.im - 1 / 2)) := hbound
    _ = _ := by
        rw [show -(2 * π * ν n₀) * (z.im - 1 / 2) = 2 * π * ν n₀ * (1 / 2) + -(2 * π * ν n₀) * z.im
          by ring, Real.exp_add]; ring

/-- Auxiliary to row 9.5.3 (`p8:lem:Fminusradial`, in `HarmonicMaass/Core.lean`): for `F ∈ H_κ(Γ, λ)`,
`κ ≤ 2`, with quasi-period `(h, θ)` at `∞`, `θ ∈ [0, 1)`, the shadow `S = ξ_κ F` is holomorphic
with multiplier `\overline{λ}`, `S = ∑_n b(n) e(m_n τ)` with `m_n = (n + 1 - θ)/h` and
`∑ |b(n)| e^{-2π m_n v} < ∞` for `v > 0`, and `S ‖_{2-κ} A` decays exponentially at every cusp. -/
theorem harmonic_shadow_data {k2 : ℤ} (hk : k2 ≤ 4) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) {h θ : ℝ} (hh : 0 < h) (hθ0 : 0 ≤ θ)
    (hper : QuasiPeriodic F h θ) :
    DifferentiableOn ℂ (xiOperator ((k2 : ℝ) / 2) F) uhp ∧
    HasWeightMultiplier (2 - (k2 : ℝ) / 2) Γ (fun γ ↦ conj (lam γ)) (xiOperator ((k2 : ℝ) / 2) F) ∧
    (∃ b : ℕ → ℂ,
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee (((((n : ℝ) + 1 - θ) / h : ℝ) : ℂ) * τ))
        (xiOperator ((k2 : ℝ) / 2) F τ)) ∧
      ∀ v : ℝ, 0 < v → Summable (fun n : ℕ ↦ ‖b n‖ * Real.exp (-2 * π * (((n : ℝ) + 1 - θ) / h) * v))) ∧
    ∀ A : SL(2, ℤ), ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ z : ℂ, 1 / 2 ≤ z.im →
      ‖slashR (2 - (k2 : ℝ) / 2) (xiOperator ((k2 : ℝ) / 2) F) A z‖ ≤ C * Real.exp (-β * z.im) := by
  set κ : ℝ := (k2 : ℝ) / 2 with hκdef
  have hκ : κ ≤ 2 := by
    simp only [κ]; have : (k2 : ℝ) ≤ 4 := by exact_mod_cast hk
    linarith
  have hF' := hF
  obtain ⟨hfs, hfw, hΔ, -⟩ := hF'
  have hxid : DifferentiableOn ℂ (xiOperator κ F) uhp :=
    (hyperbolicLaplacian_factor κ (hfs.of_le (by simp))).2.1 hΔ
  have hS1 : ∀ (w : ℝ) (g : ℂ → ℂ), slashR w g 1 = g := fun w g => funext fun z => by
    unfold slashR; rw [hk_mob_one]; simp [jAut]
  refine ⟨hxid, xiOperator_slash.2.2.1 κ Γ lam hfs hfw, ?_, fun A => ?_⟩
  · have hper1 : QuasiPeriodic (slashR κ F 1) h θ := by rw [hS1]; exact hper
    obtain ⟨hGd, hGper, hvan⟩ := hf_xi_cusp hκ hF 1 hh hper1
    rw [hS1] at hGd hGper hvan
    obtain ⟨-, -, hsum, hexp, -, -⟩ := qExpansion_quasiperiodic hh hGd hGper
    set c : ℤ → ℂ := fun n ↦ qperCoeff (xiOperator κ F) h (((n : ℝ) + -θ) / h) 1 with hcdef
    have hm : ∀ k : ℕ, ((k : ℝ) + 1 - θ) / h = ((((k : ℤ) + 1 : ℤ) : ℝ) + -θ) / h := fun k => by
      push_cast; ring
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) := fun a b hab => by
      simpa using hab
    refine ⟨fun k ↦ c ((k : ℤ) + 1), fun τ hτ => ?_, fun v hv => ?_⟩
    · have hZ := (hexp τ hτ).2
      have hz : ∀ n ∉ Set.range (fun k : ℕ ↦ (k : ℤ) + 1),
          c n * ee ((((((n : ℝ) + -θ) / h) : ℝ) : ℂ) * τ) = 0 := by
        intro n hn
        have hn0 : n ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hn ⟨(n - 1).toNat, by simp; omega⟩
        have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
        have : ((n : ℝ) + -θ) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
        rw [show c n = 0 from hvan n this, zero_mul]
      have := (hinj.hasSum_iff hz).2 hZ
      convert this using 2 with k
      simp only [Function.comp, hm k]
    · have := (hsum v hv).comp_injective hinj
      convert this using 2 with k
      simp only [Function.comp, hm k]
      rfl
  · obtain ⟨h', θ', hh', hper'⟩ := hf_quasiPeriodic hΓ hfw A
    obtain ⟨hGd, hGper, hvan⟩ := hf_xi_cusp hκ hF A hh' hper'
    exact hf_cusp_decay hGd hh' hGper hvan


/-- Auxiliary (used by row 9.6.1; `p8:eq:transport`): for `g ∈ Γ`, the slash at `g A` is a
unimodular constant times the slash at `A`. -/
theorem slashR_transport {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : HasWeightMultiplier k Γ lam F) {g : SL(2, ℤ)} (hg : g ∈ Γ) (A : SL(2, ℤ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ τ ∈ uhp, slashR k F (g * A) τ = c * slashR k F A τ := by
  set c : ℂ → ℂ := fun τ ↦ jAut (g * A) τ ^ (-(k : ℂ)) * jAut g (mob A τ) ^ (k : ℂ) *
    jAut A τ ^ (k : ℂ) with hcdef
  have hrel : ∀ τ ∈ uhp, slashR k F (g * A) τ = (lam g * c τ) * slashR k F A τ := fun τ hτ => by
    simpa [hcdef, mul_assoc] using hk_slash_mul_rel hF hg (fun _ => rfl) A hτ
  have hcc : ContinuousOn c uhp := by
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    refine ((((hk_differentiableAt_jAut_cpow (g * A) _ hτ).continuousAt).mul ?_).mul
      (hk_differentiableAt_jAut_cpow A _ hτ).continuousAt)
    exact ((hk_differentiableAt_jAut_cpow g _ (hk_mob_mem A hτ)).comp τ
      (hk_hasDerivAt_mob A hτ).differentiableAt).continuousAt
  set T : Set ℂ := (fun m : ℤ ↦ cexp (k * m * (2 * π * I))) '' ({-1, 0, 1} : Set ℤ)
  have hTf : T.Finite := (Set.toFinite _).image _
  have hcT : MapsTo c uhp T := by
    intro τ hτ
    obtain ⟨m, hm, he⟩ := hf_cpow_cocycle (hk_jAut_ne_zero g (hk_mob_mem A hτ))
      (hk_jAut_ne_zero A hτ) k
    refine ⟨m, hm, ?_⟩
    simp only [hcdef]
    rw [(hk_mob_mul g A hτ).2]
    exact he.symm
  haveI : Finite T := hTf.to_subtype
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  have hconst : ∀ τ ∈ uhp, c τ = c I := fun τ hτ =>
    hf_uhp_preconnected.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2 inferInstance) hcc hcT hτ hI
  refine ⟨lam g * c I, ?_, fun τ hτ => by rw [hrel τ hτ, hconst τ hτ]⟩
  rw [norm_mul, (hF g hg).1, one_mul]
  obtain ⟨m, -, hm⟩ := hcT hI
  rw [← hm, Complex.norm_exp]
  simp

end MockTheta.HarmonicMaass
