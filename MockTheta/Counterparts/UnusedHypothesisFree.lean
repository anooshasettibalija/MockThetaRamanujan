import MockTheta.LerchSums.All
import MockTheta.IndefiniteTheta.Basic
import MockTheta.SeventhOrder.Basic
import MockTheta.FifthOrder.Basic
import MockTheta.HarmonicMaass.Basic
import MockTheta.HarmonicMaass.XiOperatorSharp
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Versions without unused hypotheses

Counterparts for Chapters 2, 4, 5, 6, 9, 10, 11 and 12 of the
TeX.

Versions (`*_clean`) without unused hypotheses of the 42 statements recorded as
`UNUSED-HYPOTHESIS` in `docs/KNOWN_DIFFERENCES.md`. Row `9.3.2` is covered instead by
`MockTheta.HarmonicMaass.xiOperator_const_mul` and `MockTheta.HarmonicMaass.xiOperator_slash_clean` in
`MockTheta.HarmonicMaass.XiOperatorSharp`.

## Main declarations
* `MockTheta.LerchSums.residue_mordell_integrand_clean` — row 2.2.5; further rows 2.2.6–2.7.2.
* `MockTheta.IndefiniteTheta.indefTheta_ab_add_int_clean` — row 4.5.1; further rows 4.1.2–4.6.3.
* `MockTheta.SeventhOrder.betaSum_reduce_clean` — rows 5.5.1 and 6.5.1; further rows 5.6.1, 5.6.4, 5.7.4.
* `MockTheta.FifthOrder.Fifth.inner_theta_clean` — row 6.6.4; further rows 6.6.7, 6.7.1, 6.7.2.
* `MockTheta.HarmonicMaass.petersson_props_clean` — row 9.4.1; further rows 9.2.8, 9.4.3.
* `MockTheta.MockThetaConjectures.Hickerson.g_rank_clean` — row 10.4.3.
* `MockTheta.FifthOrderVector.Theta.jacobi_reciprocity_clean`, `phase_integral_clean`, `sum_congruence_clean` — rows 11.6.4, 11.7.5, 11.7.10.
* `MockTheta.ThirdSeventhVectors.vector_multiplier_from_shadow_clean` — row 12.3.2; further rows 12.2.2, 12.3.5, 12.8.1.

## Numbered statements
None; this file adds counterparts of rows declared elsewhere. No existing declaration is modified.

Every theorem in this file was checked mechanically to have no unused binders (at top level and
inside conjuncts) and to depend only on the standard Lean axioms `propext`, `Classical.choice`,
and `Quot.sound`.
-/

/-! ## Lerch sums (Rows 2.2.5 – 2.7.2) -/

namespace MockTheta.LerchSums

open Complex Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate

open private hasSimplePoleResidue_div_aux
  from MockTheta.LerchSums.Mordell

open private norm_jacobiThetaTerm_le fourierCoeffAt_rec eq_zero_of_quasiPeriodic
  fourierCoeffAt_add fourierCoeffAt_smul fourierCoeffAt_sub_smul
  jacobiThetaTerm_add_one jacobiThetaTerm_add_tau jacobiThetaTerm_neg jacobiThetaTerm_tau_add_one
  summable_norm_at
  from MockTheta.LerchSums.Theta

open private tendstoLocallyUniformlyOn_lerchExcept continuousAt_lerchTerm
  isOpen_lerchDomainExcept differentiableAt_lerchTerm_line altSum_term
  from MockTheta.LerchSums.Lerch

open private summable_poly_gauss eventually_le_abs_half norm_correctionRTerm_le_tail
  correctionRTerm_add_one correctionRTerm_neg correctionRTerm_tau_add_one
  from MockTheta.LerchSums.CorrectionR

/-! ### Row 2.2.5 (`residue_mordell_integrand`) -/

/-- Clean counterpart of `residue_mordell_integrand` (row `2.2.5`): drops unused `hτ : 0 < τ.im`. -/
theorem residue_mordell_integrand_clean (z τ : ℂ) :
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

/-! ### Row 2.2.6 (`rect_integral_inv_sub`, `rect_integral_inv_sub_pv`) -/

/-- Clean counterpart of `rect_integral_inv_sub` (row `2.2.6`): drops redundant `hab : a < b`
(implied by `hpx : p.re ∈ Ioo a b`). -/
theorem rect_integral_inv_sub_clean {a b c d : ℝ} (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = c ∨ p.im = d) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < min (p.re - a) (b - p.re)) :
    rectBoundaryIntegralPunct (fun w ↦ 1 / (w - p)) a b c d {p} ε = π * I :=
  rect_integral_inv_sub (lt_trans hpx.1 hpx.2) hcd hpx hpy hε hεp

/-- Clean counterpart of `rect_integral_inv_sub_pv` (row `2.2.6`): drops redundant `hab : a < b`
(implied by `hpx : p.re ∈ Ioo a b`). -/
theorem rect_integral_inv_sub_pv_clean {a b c d : ℝ} (hcd : c < d) {p : ℂ}
    (hpx : p.re ∈ Ioo a b) (hpy : p.im = c ∨ p.im = d) :
    HasRectPV (fun w ↦ 1 / (w - p)) a b c d {p} (π * I) :=
  rect_integral_inv_sub_pv (lt_trans hpx.1 hpx.2) hcd hpx hpy

/-! ### Row 2.2.12 (`mordellH_even`) -/

/-- Clean counterpart of `mordellH_even` (row `2.2.12`): drops unused `hτ : 0 < τ.im`. -/
theorem mordellH_even_clean (z τ : ℂ) : mordellH (-z) τ = mordellH z τ := by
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

/-! ### Row 2.3.2 (`jacobiTheta_summable`, `jacobiTheta_tendstoUniformlyOn`) -/

/-- Clean counterpart of `jacobiTheta_summable` (row `2.3.2`): drops unused `hc : 0 < c`. -/
theorem jacobiTheta_summable_clean {c ε : ℝ} (hε : 0 < ε) {z τ : ℂ}
    (hz : |z.im| ≤ c) (hτ : ε ≤ τ.im) :
    Summable (fun n : ℤ ↦ ‖jacobiThetaTerm n z τ‖) := by
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound (c + ε / 2) hε 0).mul_left (Real.exp (π * c))
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hb
  simpa using norm_jacobiThetaTerm_le hz hτ hε n

/-- Clean counterpart of `jacobiTheta_tendstoUniformlyOn` (row `2.3.2`): drops unused
`hc : 0 < c`. -/
theorem jacobiTheta_tendstoUniformlyOn_clean {c ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun (s : Finset ℤ) (p : ℂ × ℂ) ↦ ∑ n ∈ s, jacobiThetaTerm n p.1 p.2)
      (fun p ↦ jacobiTheta p.1 p.2) atTop {p : ℂ × ℂ | |p.1.im| ≤ c ∧ ε ≤ p.2.im} := by
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound (c + ε / 2) hε 0).mul_left (Real.exp (π * c))
  refine tendstoUniformlyOn_tsum hb (fun n p hp ↦ ?_)
  simpa using norm_jacobiThetaTerm_le hp.1 hp.2 hε n

/-! ### Row 2.3.3 (`quasiPeriodic_*`) -/

/-- Clean counterpart of `quasiPeriodic_fourierCoeff_rec` (row `2.3.3`): drops unused
`hτ : 0 < τ.im`. -/
theorem quasiPeriodic_fourierCoeff_rec_clean {τ : ℂ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + 1) = f z) {C : ℂ} (hC : C ≠ 0) {m : ℤ}
    (hτf : ∀ z, f (z + τ) = C * cexp (-2 * π * I * m * z) * f z) (n : ℤ) :
    fourierCoeffAt f (n + m) 0 = C⁻¹ * cexp (2 * π * I * n * τ) * fourierCoeffAt f n 0 :=
  fourierCoeffAt_rec hf h1 hC hτf n

/-- Clean counterpart of `quasiPeriodicSpace_eq_zero_of_fourierCoeff` (row `2.3.3`): drops unused
`hτ : 0 < τ.im`. -/
theorem quasiPeriodicSpace_eq_zero_of_fourierCoeff_clean {τ : ℂ} {C : ℂ} (hC : C ≠ 0)
    {m : ℤ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : f ∈ quasiPeriodicSpace τ C m)
    (h0 : ∀ k : ℤ, 0 ≤ k → k < m → fourierCoeffAt f k 0 = 0) : f = 0 :=
  eq_zero_of_quasiPeriodic hC hm hf h0

/-- Clean counterpart of `quasiPeriodicSpace_finrank_le` (row `2.3.3`): drops unused
`hτ : 0 < τ.im`. -/
theorem quasiPeriodicSpace_finrank_le_clean {τ : ℂ} {C : ℂ} (hC : C ≠ 0)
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

/-- Clean counterpart of `quasiPeriodicSpace_one_eq_smul` (row `2.3.3`): drops unused
`hτ : 0 < τ.im`. -/
theorem quasiPeriodicSpace_one_eq_smul_clean {τ : ℂ} {C : ℂ} (hC : C ≠ 0)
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
  exact sub_eq_zero.1 hz

/-! ### Row 2.3.4 (`jacobiTheta_add_one`, `jacobiTheta_add_tau`, `jacobiTheta_neg`, `jacobiTheta_tau_add_one`) -/

/-- Clean counterpart of `jacobiTheta_add_one` (row `2.3.4`): drops unused `hτ : 0 < τ.im`. -/
theorem jacobiTheta_add_one_clean (z τ : ℂ) :
    jacobiTheta (z + 1) τ = -jacobiTheta z τ := by
  unfold jacobiTheta
  simp only [jacobiThetaTerm_add_one, tsum_neg]

/-- Clean counterpart of `jacobiTheta_add_tau` (row `2.3.4`): drops unused `hτ : 0 < τ.im`. -/
theorem jacobiTheta_add_tau_clean (z τ : ℂ) :
    jacobiTheta (z + τ) τ = -cexp (-π * I * τ - 2 * π * I * z) * jacobiTheta z τ := by
  unfold jacobiTheta
  calc ∑' n : ℤ, jacobiThetaTerm n (z + τ) τ
      = ∑' n : ℤ, -cexp (-π * I * τ - 2 * π * I * z) * jacobiThetaTerm (n + 1) z τ :=
        tsum_congr fun n ↦ jacobiThetaTerm_add_tau n z τ
    _ = -cexp (-π * I * τ - 2 * π * I * z) * ∑' n : ℤ, jacobiThetaTerm (n + 1) z τ := tsum_mul_left
    _ = _ := congrArg _ ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ jacobiThetaTerm n z τ))

/-- Clean counterpart of `jacobiTheta_neg` (row `2.3.4`): drops unused `hτ : 0 < τ.im`. -/
theorem jacobiTheta_neg_clean (z τ : ℂ) :
    jacobiTheta (-z) τ = -jacobiTheta z τ := by
  unfold jacobiTheta
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by ring, fun n ↦ by ring⟩
  calc ∑' n : ℤ, jacobiThetaTerm n (-z) τ = ∑' n : ℤ, jacobiThetaTerm (e n) (-z) τ :=
        (e.tsum_eq (fun n ↦ jacobiThetaTerm n (-z) τ)).symm
    _ = ∑' n : ℤ, -jacobiThetaTerm n z τ := by
        congr 1; funext n; exact jacobiThetaTerm_neg n z τ
    _ = -∑' n : ℤ, jacobiThetaTerm n z τ := tsum_neg

/-- Clean counterpart of `jacobiTheta_tau_add_one` (row `2.3.4`): drops unused `hτ : 0 < τ.im`. -/
theorem jacobiTheta_tau_add_one_clean (z τ : ℂ) :
    jacobiTheta z (τ + 1) = cexp (π * I / 4) * jacobiTheta z τ := by
  unfold jacobiTheta
  simp only [jacobiThetaTerm_tau_add_one, tsum_mul_left]

/-! ### Row 2.3.5 (`tprod_one_add_eq_zero_iff`) -/

/-- Clean counterpart of `tprod_one_add_eq_zero_iff` (row `2.3.5`): drops unused `hU` and `ha`. -/
theorem tprod_one_add_eq_zero_iff_clean {U : Set ℂ} {a : ℕ → ℂ → ℂ}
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

/-! ### Row 2.4.1 (`lerchSeriesExcept_*`, `lerchTerm_simple_pole`) -/

/-- Clean counterpart of `lerchSeriesExcept_continuousOn` (row `2.4.1`): drops unused
`hτ : 0 < τ.im`. -/
theorem lerchSeriesExcept_continuousOn_clean (n₀ : ℤ) {τ : ℂ} :
    ContinuousOn (fun p : ℂ × ℂ ↦ lerchSeriesExcept n₀ p.1 p.2 τ)
      {p | (p.1, p.2, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {p : ℂ × ℂ | (p.1, p.2, τ) ∈ lerchDomainExcept n₀})
    (fun p : ℂ × ℂ ↦ (p.1, p.2, τ)) (fun p (hp : (p.1, p.2, τ) ∈ lerchDomainExcept n₀) ↦ hp)
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousOn
  refine h.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
  refine continuousOn_finsetSum _ fun n _ p hp ↦ ?_
  have hp' : (p.1, p.2, τ) ∈ lerchDomainExcept n₀ := hp
  exact (ContinuousAt.comp (f := fun p : ℂ × ℂ ↦ (p.1, p.2, τ)) (x := p)
    (continuousAt_lerchTerm n (hp'.2 n n.2))
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, p.2, τ)).continuousAt).continuousWithinAt

/-- Clean counterpart of `lerchSeriesExcept_differentiableOn_u` (row `2.4.1`): drops unused
`hτ : 0 < τ.im`. -/
theorem lerchSeriesExcept_differentiableOn_u_clean (n₀ : ℤ) {τ : ℂ} (v : ℂ) :
    DifferentiableOn ℂ (fun u ↦ lerchSeriesExcept n₀ u v τ)
      {u | (u, v, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {u | (u, v, τ) ∈ lerchDomainExcept n₀}) (fun u : ℂ ↦ (u, v, τ)) (fun u hu ↦ hu)
    (by fun_prop : Continuous fun u : ℂ ↦ (u, v, τ)).continuousOn
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_)
    ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop))
  refine DifferentiableOn.fun_sum fun n _ u hu ↦ ?_
  have := differentiableAt_lerchTerm_line n 0 1 v 0 τ u (by simpa using hu.2 n n.2)
  simp only [zero_add, one_mul, zero_mul, add_zero] at this
  exact this.differentiableWithinAt

/-- Clean counterpart of `lerchSeriesExcept_differentiableOn_diag` (row `2.4.1`): drops unused
`hτ : 0 < τ.im`. -/
theorem lerchSeriesExcept_differentiableOn_diag_clean (n₀ : ℤ) {τ : ℂ} (u v : ℂ) :
    DifferentiableOn ℂ (fun z ↦ lerchSeriesExcept n₀ (u + z) (v + z) τ)
      {z | (u + z, v + z, τ) ∈ lerchDomainExcept n₀} := by
  have h := (tendstoLocallyUniformlyOn_lerchExcept n₀).comp
    (t := {z | (u + z, v + z, τ) ∈ lerchDomainExcept n₀})
    (fun z : ℂ ↦ (u + z, v + z, τ)) (fun z hz ↦ hz)
    (by fun_prop : Continuous fun z : ℂ ↦ (u + z, v + z, τ)).continuousOn
  refine h.differentiableOn (Eventually.of_forall fun s ↦ ?_)
    ((isOpen_lerchDomainExcept n₀).preimage (by fun_prop))
  refine DifferentiableOn.fun_sum fun n _ z hz ↦ ?_
  have := differentiableAt_lerchTerm_line n u 1 v 1 τ z (by simpa using hz.2 n n.2)
  simp only [one_mul] at this
  exact this.differentiableWithinAt

/-- Clean counterpart of `lerchTerm_simple_pole` (row `2.4.1`): drops unused `hτ : 0 < τ.im`. -/
theorem lerchTerm_simple_pole_clean (n₀ m : ℤ) (v τ : ℂ) :
    ∃ c : ℂ, Tendsto (fun u ↦ (u - (-n₀ * τ + m)) * lerchTerm n₀ u v τ)
      (𝓝[≠] (-n₀ * τ + m)) (𝓝 c) := by
  set N := (-1 : ℂ) ^ n₀ * cexp (π * I * ((n₀ : ℂ) ^ 2 + n₀) * τ + 2 * π * I * n₀ * v)
  have hg0 : 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m)) = 0 := by
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * (-n₀ * τ + m) = (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hg' : HasDerivAt (fun u : ℂ ↦ 1 - cexp (2 * π * I * n₀ * τ + 2 * π * I * u))
      (-(2 * π * I)) (-n₀ * τ + m) := by
    have := (((hasDerivAt_id (-n₀ * τ + (m : ℂ))).const_mul (2 * π * I)).const_add
      (2 * π * I * n₀ * τ)).cexp.const_sub 1
    refine this.congr_deriv ?_
    rw [show 2 * π * I * n₀ * τ + 2 * π * I * id (-n₀ * τ + (m : ℂ)) = (m : ℂ) * (2 * π * I) by
      simp only [id]; ring, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg'
  have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨N / -(2 * π * I), (tendsto_const_nhds.div hslope h2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Pi.div_apply]
  rw [slope_def_field, hg0, sub_zero]
  unfold lerchTerm
  rw [div_div_eq_mul_div]
  ring

/-! ### Row 2.4.3 (`theta_eq_altSum`) -/

/-- Clean counterpart of `theta_eq_altSum` (row `2.4.3`): drops unused `hτ : 0 < τ.im`. -/
theorem theta_eq_altSum_clean (v τ : ℂ) :
    I * cexp (-π * I * τ / 4 + π * I * v) * jacobiTheta v τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) := by
  unfold jacobiTheta
  rw [← tsum_mul_left]
  simp_rw [altSum_term]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v))

/-! ### Row 2.5.7 (`correctionR_summable`, `correctionR_tendstoUniformlyOn`) -/

/-- Clean counterpart of `correctionR_summable` (row `2.5.7`): drops unused `hc : 0 < c`. -/
theorem correctionR_summable_clean {c ε : ℝ} (hε : 0 < ε) {u τ : ℂ}
    (ha : |coordA u τ| < c) (hy : ε < τ.im) :
    Summable (fun n : ℤ ↦ ‖correctionRTerm n u τ‖) := by
  refine Summable.of_norm_bounded_eventually
    (by simpa using summable_poly_gauss (by positivity : 0 < π * ε / 4) 0) ?_
  filter_upwards [eventually_le_abs_half (2 * c)] with n hn
  rw [norm_norm]
  simpa using norm_correctionRTerm_le_tail hε n ha hy hn

/-- Clean counterpart of `correctionR_tendstoUniformlyOn` (row `2.5.7`): drops unused
`hc : 0 < c`. -/
theorem correctionR_tendstoUniformlyOn_clean {c ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun (s : Finset ℤ) (p : ℂ × ℂ) ↦ ∑ n ∈ s, correctionRTerm n p.1 p.2)
      (fun p ↦ correctionR p.1 p.2) atTop
      {p : ℂ × ℂ | |coordA p.1 p.2| < c ∧ ε < p.2.im} := by
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually
    (by simpa using summable_poly_gauss (by positivity : 0 < π * ε / 4) 0) ?_
  filter_upwards [eventually_le_abs_half (2 * c)] with n hn
  intro p hp
  simpa using norm_correctionRTerm_le_tail hε n hp.1 hp.2 hn

/-! ### Row 2.5.8 (`correctionR_add_one`, `correctionR_neg`) -/

/-- Clean counterpart of `correctionR_add_one` (row `2.5.8`): drops unused `hτ : 0 < τ.im`. -/
theorem correctionR_add_one_clean (u τ : ℂ) :
    correctionR (u + 1) τ = -correctionR u τ := by
  unfold correctionR
  rw [← tsum_neg]
  exact tsum_congr fun n ↦ correctionRTerm_add_one n u τ

/-- Clean counterpart of `correctionR_neg` (row `2.5.8`): drops unused `hτ : 0 < τ.im`. -/
theorem correctionR_neg_clean (u τ : ℂ) :
    correctionR (-u) τ = correctionR u τ := by
  unfold correctionR
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -n - 1, fun n ↦ -n - 1, fun n ↦ by ring, fun n ↦ by ring⟩
  rw [← e.tsum_eq]
  exact tsum_congr fun n ↦ correctionRTerm_neg n u τ

/-! ### Row 2.5.9 (`correctionR_tau_add_one`) -/

/-- Clean counterpart of `correctionR_tau_add_one` (row `2.5.9`): drops unused `hτ : 0 < τ.im`. -/
theorem correctionR_tau_add_one_clean (u τ : ℂ) :
    correctionR u (τ + 1) = cexp (-π * I / 4) * correctionR u τ := by
  unfold correctionR
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ correctionRTerm_tau_add_one n u τ

/-! ### Row 2.7.2 (`unaryTheta_*`) -/

/-- Clean counterpart of `unaryTheta_add_one_left` (row `2.7.2`): drops unused `hτ : 0 < τ.im`. -/
theorem unaryTheta_add_one_left_clean (a b : ℝ) (τ : ℂ) :
    unaryTheta (a + 1) b τ = unaryTheta a b τ := by
  unfold unaryTheta
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ unaryThetaTerm a b n τ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, unaryThetaTerm]
  rw [show (n : ℝ) + (a + 1) = ((n + 1 : ℤ) : ℝ) + a by push_cast; ring]

/-- Clean counterpart of `unaryTheta_add_one_right` (row `2.7.2`): drops unused `hτ : 0 < τ.im`. -/
theorem unaryTheta_add_one_right_clean (a b : ℝ) (τ : ℂ) :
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

/-- Clean counterpart of `unaryTheta_neg_neg` (row `2.7.2`): drops unused `hτ : 0 < τ.im`. -/
theorem unaryTheta_neg_neg_clean (a b : ℝ) (τ : ℂ) :
    unaryTheta (-a) (-b) τ = -unaryTheta a b τ := by
  unfold unaryTheta
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq (fun n ↦ -unaryThetaTerm a b n τ)]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, unaryThetaTerm]
  rw [show (n : ℝ) + -a = -(((-n : ℤ) : ℝ) + a) by push_cast; ring]
  push_cast
  ring_nf

/-- Clean counterpart of `unaryTheta_tau_add_one` (row `2.7.2`): drops unused `hτ : 0 < τ.im`. -/
theorem unaryTheta_tau_add_one_clean (a b : ℝ) (τ : ℂ) :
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

end MockTheta.LerchSums

/-! ## Indefinite theta series (Rows 4.1.2 – 4.6.3) -/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix
open MockTheta.LerchSums (betaFn)

open private plane_decomp shell_sum_le summable_shell
  from MockTheta.IndefiniteTheta.Convergence

open private B_add_left B_smul_left B_comm B_self Q_zero
  OA_data Q_iso B_iso mulVecEquiv weight_iso bilin_invariant
  from MockTheta.IndefiniteTheta.Orthogonal

private lemma intCast_mv {r : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℤ) :
    C.map (Int.cast : ℤ → R) *ᵥ (fun i ↦ (v i : R)) = fun i ↦ ((C *ᵥ v) i : R) := by
  ext i; simp [mulVec, dotProduct]

/-! ### Row 4.1.2 (`gram_ineq_plane`) -/

/-- Clean counterpart of `gram_ineq_plane` (row `4.1.2`): drops redundant
`hlin : LinearIndependent ℝ ![p₁, p₂]` (implied by `hΔ`). -/
theorem gram_ineq_plane_clean {r : ℕ} (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 < 0) :
    (∀ ν : Fin r → ℝ, ∃! x : (Fin r → ℝ) × (Fin r → ℝ),
      x.1 ∈ Submodule.span ℝ {p₁, p₂} ∧ F.B x.2 p₁ = 0 ∧ F.B x.2 p₂ = 0 ∧ ν = x.1 + x.2) ∧
    (∀ w : Fin r → ℝ, F.B w p₁ = 0 → F.B w p₂ = 0 → w ≠ 0 → 0 < F.Q w) ∧
    (∀ ν νP w : Fin r → ℝ, νP ∈ Submodule.span ℝ {p₁, p₂} → F.B w p₁ = 0 → F.B w p₂ = 0 →
      ν = νP + w → ν ∉ Submodule.span ℝ {p₁, p₂} →
      (Matrix.of fun i j : Fin 3 ↦ F.B (![p₁, p₂, ν] i) (![p₁, p₂, ν] j)).det =
          2 * (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) * F.Q w ∧
        (Matrix.of fun i j : Fin 3 ↦ F.B (![p₁, p₂, ν] i) (![p₁, p₂, ν] j)).det < 0) := by
  have hlin : LinearIndependent ℝ ![p₁, p₂] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hD0 : F.B p₁ p₁ * F.B p₂ p₂ - F.B p₁ p₂ ^ 2 ≠ 0 := by
      rw [B_self, B_self]; linarith
    have h1 : F.B (a • p₁ + b • p₂) p₁ = 0 := by rw [hab]; simp [IndefForm.B, bilinForm]
    have h2 : F.B (a • p₁ + b • p₂) p₂ = 0 := by rw [hab]; simp [IndefForm.B, bilinForm]
    rw [B_add_left, B_smul_left, B_smul_left, B_comm F p₂ p₁] at h1
    rw [B_add_left, B_smul_left, B_smul_left] at h2
    have ha : a * (F.B p₁ p₁ * F.B p₂ p₂ - F.B p₁ p₂ ^ 2) = 0 := by
      linear_combination F.B p₂ p₂ * h1 - F.B p₁ p₂ * h2
    have hb : b * (F.B p₁ p₁ * F.B p₂ p₂ - F.B p₁ p₂ ^ 2) = 0 := by
      linear_combination F.B p₁ p₁ * h2 - F.B p₁ p₂ * h1
    exact ⟨(mul_eq_zero.1 ha).resolve_right hD0, (mul_eq_zero.1 hb).resolve_right hD0⟩
  exact gram_ineq_plane F hlin hΔ

/-! ### Row 4.2.5 (`indefWeight_decomp`) -/

/-- Clean counterpart of `indefWeight_decomp` (row `4.2.5`): drops unused `hc₀ : F.Q c₀ < 0`. -/
theorem indefWeight_decomp_clean {r : ℕ} (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) (ν : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    indefWeight F.A c₁ c₂ ν τ =
      (((Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)) -
          Real.sign (F.B c₁ ν) * betaFn (-(F.B c₁ ν ^ 2 / F.Q c₁) * τ.im) +
          Real.sign (F.B c₂ ν) * betaFn (-(F.B c₂ ν ^ 2 / F.Q c₂) * τ.im) : ℝ) : ℂ) := by
  have key : ∀ c : Fin r → ℝ, c ∈ coneCQ F.A c₀ → indefWeightSingle F.A c ν τ =
      ((Real.sign (F.B c ν) * (1 - betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)) : ℝ) : ℂ) := by
    intro c hc
    have hQ : quadForm F.A c < 0 := hc.1
    rw [indefWeightSingle]
    simp only [hQ, ↓reduceIte]
    rw [MockTheta.LerchSums.errE_eq_sgn_beta]
    have hq : 0 < Real.sqrt (-quadForm F.A c) := Real.sqrt_pos.2 (by linarith)
    have hy : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
    set x := bilinForm F.A c ν / Real.sqrt (-quadForm F.A c) * Real.sqrt τ.im
    have hsign : Real.sign x = Real.sign (F.B c ν) := by
      change Real.sign x = Real.sign (bilinForm F.A c ν)
      rcases lt_trichotomy (bilinForm F.A c ν) 0 with h | h | h
      · rw [Real.sign_of_neg h, Real.sign_of_neg]
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hq) hy
      · simp [x, h]
      · rw [Real.sign_of_pos h, Real.sign_of_pos]; positivity
    have hsq : x ^ 2 = -(F.B c ν ^ 2 / F.Q c) * τ.im := by
      change x ^ 2 = -(bilinForm F.A c ν ^ 2 / quadForm F.A c) * τ.im
      simp only [x]
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
      field_simp
    rw [hsign, hsq]
  rw [indefWeight, key c₁ hc₁, key c₂ hc₂]
  push_cast
  ring

/-! ### Row 4.3.1 (`Qc_posdef`) -/

/-- Clean counterpart of `Qc_posdef` (row `4.3.1`): drops unused `hc₀ : F.Q c₀ < 0`. -/
theorem Qc_posdef_clean {r : ℕ} (F : IndefForm r) {c₀ c : Fin r → ℝ}
    (hc : c ∈ coneCQ F.A c₀) {ν : Fin r → ℝ} (hν : ν ≠ 0) :
    0 < quadFormQc F.A c ν := by
  have hcQ : F.Q c < 0 := hc.1
  obtain ⟨⟨t, w⟩, ⟨hw, hνd⟩, -⟩ := perp_decomp F hcQ ν
  simp only at hw hνd
  obtain ⟨h1, h2⟩ := perp_decomp_forms F c w hw t
  change 0 < F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
  rw [hνd, h1, h2]
  have e : t ^ 2 * F.Q c + F.Q w - (2 * t * F.Q c) ^ 2 / (2 * F.Q c) = F.Q w + t ^ 2 * -F.Q c := by
    field_simp [hcQ.ne]; ring
  rw [e]
  by_cases hw0 : w = 0
  · have ht : t ≠ 0 := by rintro rfl; apply hν; rw [hνd, hw0]; simp
    rw [hw0, Q_zero, zero_add]
    exact mul_pos (by positivity) (by linarith)
  · have := perp_posdef F hcQ hw hw0
    nlinarith [sq_nonneg t]

/-! ### Row 4.3.2 (`Qplus_posdef`) -/

/-- Clean counterpart of `Qplus_posdef` (row `4.3.2`): drops unused `hc₀ : F.Q c₀ < 0`. -/
theorem Qplus_posdef_clean {r : ℕ} (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀)
    (hlin : LinearIndependent ℝ ![c₁, c₂]) {ν : Fin r → ℝ} (hν : ν ≠ 0) :
    0 < quadFormPlus F.A c₁ c₂ ν := by
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  have hp : ¬ ∃ t : ℝ, c₂ = t • c₁ := by
    rintro ⟨t, ht⟩
    rw [LinearIndependent.pair_iff] at hlin
    have := hlin t (-1) (by rw [ht]; simp)
    norm_num at this
  have hΔ := (gram_ineq F hq₁ c₂).2 hp
  obtain ⟨w, -, -, -, hwpos, hQν, hzero⟩ := plane_decomp F hlin hΔ ν
  change 0 < F.Q ν + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) * (F.B c₁ ν * F.B c₂ ν)
  rw [hQν]
  set x₁ := F.B c₁ ν
  set x₂ := F.B c₂ ν
  set Δ := 4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2
  have e : F.Q w + (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2 - F.B c₁ c₂ * x₁ * x₂) / Δ +
      F.B c₁ c₂ / Δ * (x₁ * x₂) = F.Q w + (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2) / Δ := by
    field_simp [hΔ.ne]; ring
  rw [e]
  have hnum : F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₁) hq₂.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₂) hq₁.le]
  have h1 : 0 ≤ (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2) / Δ := div_nonneg_of_nonpos hnum hΔ.le
  by_cases hw0 : w = 0
  · rw [hw0, Q_zero, zero_add]
    have hx : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h; push Not at h; exact hν (hzero hw0 h.1 h.2)
    apply div_pos_of_neg_of_neg _ hΔ
    rcases hx with hx | hx
    · have : 0 < x₁ ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₂) hq₁.le]
    · have : 0 < x₂ ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₁) hq₂.le]
  · linarith [hwpos hw0]

/-! ### Row 4.3.4 (`lattice_sum_exp_linear`) -/

/-- Clean counterpart of `lattice_sum_exp_linear` (row `4.3.4`): drops unused `hC : 0 ≤ C`. -/
theorem lattice_sum_exp_linear_clean {r : ℕ} (a : Fin r → ℝ) (S : Set (Fin r → ℤ))
    (L : (Fin r → ℝ) → ℝ) {m C : ℝ} (hm : 0 < m)
    (hL : ∀ n ∈ S, m * ‖a + fun i ↦ (n i : ℝ)‖ - C ≤ L (a + fun i ↦ (n i : ℝ))) :
    Summable (fun k : ℕ ↦ (latticeShellCount a k : ℝ) * Real.exp (-m * k)) ∧
    Summable (fun n : S ↦ Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ)))) ∧
    ∑' n : S, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * ∑' k : ℕ, (latticeShellCount a k : ℝ) * Real.exp (-m * k) := by
  set T := ∑' k : ℕ, (latticeShellCount a k : ℝ) * Real.exp (-m * k)
  have hb : ∀ n : S, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * Real.exp (-m * ‖a + fun i ↦ ((n : Fin r → ℤ) i : ℝ)‖) := by
    intro n
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := hL n n.2; linarith
  have hu : ∀ u : Finset S, ∑ n ∈ u, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * T := by
    intro u
    refine (Finset.sum_le_sum fun n _ ↦ hb n).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    have := shell_sum_le a hm (u.map (Function.Embedding.subtype _))
    rwa [Finset.sum_map] at this
  exact ⟨summable_shell a hm, summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hu,
    Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hu⟩

/-! ### Row 4.5.1 (`indefTheta_ab_add_int`) -/

/-- Clean counterpart of `indefTheta_ab_add_int` (row `4.5.1`): drops unused
`c₀`, `hc₀`, `hc₁`, `hc₂`, `ha`, and `hτ`. -/
theorem indefTheta_ab_add_int_clean {r : ℕ} (F : IndefForm r) (c₁ c₂ a b : Fin r → ℝ)
    (lam : Fin r → ℤ) (τ : ℂ) :
    indefTheta F.A c₁ c₂ (a + fun i ↦ (lam i : ℝ)) b τ = indefTheta F.A c₁ c₂ a b τ := by
  rw [indefTheta, indefTheta]
  conv_rhs => rw [← (Equiv.addRight lam).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have e : a + (fun i ↦ (((Equiv.addRight lam) n) i : ℝ)) =
      (a + fun i ↦ (lam i : ℝ)) + fun i ↦ (n i : ℝ) := by
    funext i; simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]; ring
  rw [e]

/-! ### Row 4.6.2 (`indefTheta_OA`) -/

/-- Clean counterpart of `indefTheta_OA` (row `4.6.2`): drops unused `hc₁`, `hc₂`, and `hz`. -/
theorem indefTheta_OA_clean {r : ℕ} (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {C : Matrix (Fin r) (Fin r) ℤ} (hC : C ∈ OAplusZ F.A c₀)
    (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) :
    let CR : Matrix (Fin r) (Fin r) ℝ := C.map (Int.cast : ℤ → ℝ)
    let CC : Matrix (Fin r) (Fin r) ℂ := C.map (Int.cast : ℤ → ℂ)
    (fun c ↦ CR *ᵥ c) '' coneCQ F.A c₀ = coneCQ F.A c₀ ∧
    (fun c ↦ CR *ᵥ c) '' cuspSQ F.A c₀ = cuspSQ F.A c₀ ∧
    indefThetaZ F.A (CR *ᵥ c₁) (CR *ᵥ c₂) (CC *ᵥ z) τ = indefThetaZ F.A c₁ c₂ z τ := by
  intro CR CC
  have hc₀bar : c₀ ∈ coneCQbar F.A c₀ :=
    Or.inl ⟨hc₀, by change F.B c₀ c₀ < 0; rw [B_self]; linarith⟩
  have hD₀ : ((0 : Fin r → ℂ), (I : ℂ)) ∈ domainD F.A c₀ ∩ domainD F.A c₀ := by
    refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩ <;> simp [admissibleR, show quadForm F.A c₀ < 0 from hc₀]
  have hOA := indefTheta_OA F hc₀ hC hc₀bar hc₀bar hD₀
  refine ⟨hOA.1, hOA.2.1, ?_⟩
  obtain ⟨D, hCD, hDC, hCA, -, -, -⟩ := OA_data F hc₀ hC
  rw [indefThetaZ, ← (mulVecEquiv hCD hDC).tsum_eq, indefThetaZ]
  refine tsum_congr fun n ↦ ?_
  have hcA : charA (CC *ᵥ z) τ = CR *ᵥ charA z τ := by
    funext i
    simp only [charA, CC, CR, mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    ring
  have hν : (fun i ↦ (((mulVecEquiv hCD hDC) n) i : ℝ)) + charA (CC *ᵥ z) τ =
      CR *ᵥ ((fun i ↦ (n i : ℝ)) + charA z τ) := by
    rw [hcA, mulVec_add, intCast_mv]; rfl
  have hnC : (fun i ↦ ((((mulVecEquiv hCD hDC) n) i : ℤ) : ℂ)) = CC *ᵥ fun i ↦ (n i : ℂ) := by
    rw [intCast_mv]; rfl
  simp only [indefThetaZTerm]
  rw [hν, weight_iso F hCA, hnC]
  congr 3
  · simp only [quadFormC, bilinFormC]; rw [bilin_invariant F.A C hCA]
  · simp only [bilinFormC]; rw [bilin_invariant F.A C hCA]

/-! ### Row 4.6.3 (`indefTheta_ab_OA`) -/

/-- Clean counterpart of `indefTheta_ab_OA` (row `4.6.3`): drops unused `hc₁`, `hc₂`, and `hτ`. -/
theorem indefTheta_ab_OA_clean {r : ℕ} (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {C : Matrix (Fin r) (Fin r) ℤ} (hC : C ∈ OAplusZ F.A c₀)
    (c₁ c₂ : Fin r → ℝ) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) (τ : ℂ) :
    let CR : Matrix (Fin r) (Fin r) ℝ := C.map (Int.cast : ℤ → ℝ)
    CR *ᵥ a ∈ admissibleR F.A (CR *ᵥ c₁) ∩ admissibleR F.A (CR *ᵥ c₂) ∧
    indefTheta F.A (CR *ᵥ c₁) (CR *ᵥ c₂) (CR *ᵥ a) (CR *ᵥ b) τ =
      indefTheta F.A c₁ c₂ a b τ := by
  intro CR
  obtain ⟨D, hCD, hDC, hCA, -, -, -⟩ := OA_data F hc₀ hC
  have hR : ∀ c, a ∈ admissibleR F.A c → CR *ᵥ a ∈ admissibleR F.A (CR *ᵥ c) := by
    intro c hac
    have h1 : quadForm F.A (CR *ᵥ c) = quadForm F.A c := Q_iso F hCA c
    have h2 : bilinForm F.A (CR *ᵥ c) (CR *ᵥ a) = bilinForm F.A c a := B_iso F hCA c a
    by_cases hq : quadForm F.A c < 0
    · simp [admissibleR, h1, hq]
    · simp only [admissibleR, h1, hq, ↓reduceIte, Set.mem_ofPred_eq] at hac ⊢
      intro n; rw [h2]; exact hac n
  refine ⟨⟨hR c₁ ha.1, hR c₂ ha.2⟩, ?_⟩
  rw [indefTheta, ← (mulVecEquiv hCD hDC).tsum_eq, indefTheta]
  refine tsum_congr fun n ↦ ?_
  have hν : CR *ᵥ a + (fun i ↦ (((mulVecEquiv hCD hDC) n) i : ℝ)) =
      CR *ᵥ (a + fun i ↦ (n i : ℝ)) := by
    rw [mulVec_add, intCast_mv]; rfl
  rw [hν, weight_iso F hCA, show quadForm F.A (CR *ᵥ (a + fun i ↦ (n i : ℝ))) =
    quadForm F.A (a + fun i ↦ (n i : ℝ)) from Q_iso F hCA _,
    show bilinForm F.A (CR *ᵥ (a + fun i ↦ (n i : ℝ))) (CR *ᵥ b) =
      bilinForm F.A (a + fun i ↦ (n i : ℝ)) b from B_iso F hCA _ _]

end MockTheta.IndefiniteTheta

/-! ## Seventh order functions (Rows 5.5.1 / 6.5.1, 5.6.1, 5.6.4, 5.7.4) -/

namespace MockTheta.SeventhOrder

open Complex Real
open MockTheta.LerchSums (betaFn Rab)
open MockTheta.IndefiniteTheta (IndefForm coneCQ)

open private B_add_left' B_add_right' B_smul_left' B_smul_right' B_sub_right'
  B_comm' B_self' Q_add' Q_smul' Qc_coercive summable_gauss_lattice sign_mul_neg term_norm_le
  from MockTheta.SeventhOrder.BetaReduce

open private B7_c1_left B7_eval Q7_eval
  from MockTheta.SeventhOrder.Eval

open private vth7_shift vth7_T_gen
  from MockTheta.SeventhOrder.Vector

/-! ### Rows 5.5.1 and 6.5.1 (`betaSum_reduce`) -/

/-- Clean counterpart of `betaSum_reduce` (rows `5.5.1` and `6.5.1`): drops unused
`hcPrim : IsPrimitive cZ`. -/
theorem betaSum_reduce_clean {r : ℕ} (F : IndefForm r) (c₀ : Fin r → ℝ)
    (cZ : Fin r → ℤ)
    (hc : (fun i ↦ (cZ i : ℝ)) ∈ coneCQ F.A c₀)
    (a b : Fin r → ℝ) (P₀ : Finset (Fin r → ℝ))
    (hP₀_mem : ∀ μ₀ ∈ P₀,
      (∃ n : Fin r → ℤ, μ₀ = a + fun i ↦ (n i : ℝ)) ∧
      0 ≤ F.B (fun i ↦ (cZ i : ℝ)) μ₀ / (2 * F.Q (fun i ↦ (cZ i : ℝ))) ∧
      F.B (fun i ↦ (cZ i : ℝ)) μ₀ / (2 * F.Q (fun i ↦ (cZ i : ℝ))) < 1)
    (hP₀_rep : ∀ n : Fin r → ℤ,
      let c : Fin r → ℝ := fun i ↦ (cZ i : ℝ)
      let μ : Fin r → ℝ := a + fun i ↦ (n i : ℝ)
      0 ≤ F.B c μ / (2 * F.Q c) → F.B c μ / (2 * F.Q c) < 1 →
      ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0},
        μ = p.1.1 + fun i ↦ (p.2.1 i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    let c : Fin r → ℝ := fun i ↦ (cZ i : ℝ)
    (∑' n : Fin r → ℤ,
      let ν : Fin r → ℝ := a + fun i ↦ (n i : ℝ)
      ((Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im) : ℝ) : ℂ) *
        cexp (2 * π * I * (F.Q ν : ℂ) * τ + 2 * π * I * (F.B ν b : ℂ))) =
    -∑ μ₀ ∈ P₀,
      Rab (F.B c μ₀ / (2 * F.Q c)) (-F.B c b) (-2 * (F.Q c : ℂ) * τ) *
        ∑' ξ : {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0},
          let μ₀Perp : Fin r → ℝ := μ₀ - (F.B c μ₀ / (2 * F.Q c)) • c
          let bPerp : Fin r → ℝ := b - (F.B c b / (2 * F.Q c)) • c
          let α : Fin r → ℝ := μ₀Perp + fun i ↦ (ξ.1 i : ℝ)
          cexp (2 * π * I * (F.Q α : ℂ) * τ + 2 * π * I * (F.B α bPerp : ℂ)) := by
  intro c
  have hq : F.Q c < 0 := hc.1
  have hq0 : F.Q c ≠ 0 := hq.ne
  set q := F.Q c with hqdef
  have hBcc : F.B c c = 2 * q := B_self' F c
  set κf : (Fin r → ℝ) → ℝ := fun μ ↦ F.B c μ / (2 * q) with hκf
  have hκ_add : ∀ (μ : Fin r → ℝ) (ξ : Fin r → ℤ) (m : ℤ), F.B c (fun i ↦ (ξ i : ℝ)) = 0 →
      κf (μ + (fun i ↦ (ξ i : ℝ)) + (m : ℝ) • c) = κf μ + m := by
    intro μ ξ m hξ
    simp only [hκf, B_add_right', B_smul_right', hξ, hBcc]
    field_simp; ring
  set P := {μ₀ // μ₀ ∈ P₀}
  set Sp := {ξ : Fin r → ℤ // F.B c (fun i ↦ (ξ i : ℝ)) = 0}
  choose n0 hn0 using fun μ₀ : P ↦ (hP₀_mem μ₀.1 μ₀.2).1
  have hstrip : ∀ μ₀ : P, 0 ≤ κf μ₀.1 ∧ κf μ₀.1 < 1 := fun μ₀ ↦ (hP₀_mem μ₀.1 μ₀.2).2
  let e : P × (ℤ × Sp) → (Fin r → ℤ) := fun x ↦ n0 x.1 + x.2.2.1 + x.2.1 • cZ
  have he : ∀ x : P × (ℤ × Sp), a + (fun i ↦ ((e x) i : ℝ)) =
      x.1.1 + (fun i ↦ (x.2.2.1 i : ℝ)) + (x.2.1 : ℝ) • c := by
    intro x; rw [hn0 x.1]; ext i; simp [e, c]; ring
  have hfloor : ∀ (μ₀ : P) (m : ℤ), ⌊κf μ₀.1 + m⌋ = m := fun μ₀ m ↦ by
    rw [Int.floor_eq_iff]; constructor <;> linarith [hstrip μ₀]
  have hcast_inj : ∀ n n' : Fin r → ℤ,
      (a + fun i ↦ (n i : ℝ)) = (a + fun i ↦ (n' i : ℝ)) → n = n' :=
    fun n n' h ↦ by
      ext i; have := congrFun h i; simp at this; exact_mod_cast this
  have hbij : Function.Bijective e := by
    constructor
    · rintro ⟨μ₀, m, ξ⟩ ⟨μ₀', m', ξ'⟩ hx
      have h1 := he ⟨μ₀, m, ξ⟩
      have h2 := he ⟨μ₀', m', ξ'⟩
      rw [hx] at h1; rw [h1] at h2
      simp only at h2
      have hk := congrArg κf h2
      rw [hκ_add _ _ _ ξ.2, hκ_add _ _ _ ξ'.2] at hk
      have hm : m = m' := by rw [← hfloor μ₀ m, ← hfloor μ₀' m', hk]
      subst hm
      have h3 : μ₀.1 + (fun i ↦ (ξ.1 i : ℝ)) = μ₀'.1 + (fun i ↦ (ξ'.1 i : ℝ)) := by
        have := congrArg (fun v ↦ v - (m : ℝ) • c) h2; simpa using this
      have hrep := hP₀_rep (n0 μ₀ + ξ.1)
      simp only at hrep
      have hμ : (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) = μ₀.1 + fun i ↦ (ξ.1 i : ℝ) := by
        rw [hn0 μ₀]; ext i; simp; ring
      have hκμ : κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) = κf μ₀.1 := by
        rw [hμ]; have := hκ_add μ₀.1 ξ.1 0 ξ.2; simpa using this
      have hlo : 0 ≤ κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) := by rw [hκμ]; exact (hstrip μ₀).1
      have hhi : κf (a + fun i ↦ ((n0 μ₀ + ξ.1) i : ℝ)) < 1 := by rw [hκμ]; exact (hstrip μ₀).2
      obtain ⟨p, -, huniq⟩ := hrep hlo hhi
      have e1 := huniq (μ₀, ξ) hμ
      have e2 := huniq (μ₀', ξ') (hμ.trans h3)
      have := e1.trans e2.symm
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · intro n
      set m := ⌊κf (a + fun i ↦ (n i : ℝ))⌋ with hm
      have hrep := hP₀_rep (n - m • cZ)
      simp only at hrep
      have hμ : (a + fun i ↦ ((n - m • cZ) i : ℝ)) = (a + fun i ↦ (n i : ℝ)) - (m : ℝ) • c := by
        ext i; simp [c]; ring
      have hκμ : κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) = κf (a + fun i ↦ (n i : ℝ)) - m := by
        rw [hμ]; simp only [hκf, B_sub_right', B_smul_right', hBcc]; field_simp
      have hlo : 0 ≤ κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) := by
        rw [hκμ]; linarith [Int.floor_le (κf (a + fun i ↦ (n i : ℝ)))]
      have hhi : κf (a + fun i ↦ ((n - m • cZ) i : ℝ)) < 1 := by
        rw [hκμ]; linarith [Int.lt_floor_add_one (κf (a + fun i ↦ (n i : ℝ)))]
      obtain ⟨⟨μ₀, ξ⟩, hp, -⟩ := hrep hlo hhi
      refine ⟨⟨μ₀, m, ξ⟩, hcast_inj _ _ ?_⟩
      rw [he]; simp only
      rw [← hp, hμ]; abel
  set y := τ.im with hy
  set σ : ℂ := -2 * (q : ℂ) * τ with hσ
  have hσim : σ.im = -2 * q * y := by simp [hσ, hy]
  have hσpos : 0 < σ.im := by rw [hσim]; nlinarith
  set bP : Fin r → ℝ := b - (F.B c b / (2 * q)) • c with hbP
  let θ : P → Sp → ℂ := fun μ₀ ξ ↦
    cexp (2 * π * I * (F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
      2 * π * I * (F.B (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ))
  let T : (Fin r → ℝ) → ℂ := fun ν ↦
    ((Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / q) * y) : ℝ) : ℂ) *
      cexp (2 * π * I * (F.Q ν : ℂ) * τ + 2 * π * I * (F.B ν b : ℂ))
  have hperp : ∀ (μ₀ : P) (ξ : Sp), F.B c (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) = 0 := by
    intro μ₀ ξ
    rw [B_add_right', B_sub_right', B_smul_right', hBcc, ξ.2]
    simp only [hκf]; field_simp; ring
  have hfac : ∀ x : P × (ℤ × Sp), T (a + fun i ↦ ((e x) i : ℝ)) =
      -(LerchSums.RabTerm (κf x.1.1) (-F.B c b) x.2.1 σ * θ x.1 x.2.2) := by
    rintro ⟨μ₀, m, ξ⟩
    set κ₀ := κf μ₀.1
    set α : Fin r → ℝ := μ₀.1 - κ₀ • c + fun i ↦ (ξ.1 i : ℝ) with hα
    set lam : ℝ := (m : ℝ) + κ₀ with hlam
    have hν : a + (fun i ↦ ((e (μ₀, m, ξ)) i : ℝ)) = lam • c + α := by
      rw [he]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hα,
        hlam]; ring
    have hBα : F.B c α = 0 := hperp μ₀ ξ
    have hBν : F.B c (lam • c + α) = lam * (2 * q) := by
      rw [B_add_right', B_smul_right', hBcc, hBα, add_zero]
    have hQν : F.Q (lam • c + α) = lam ^ 2 * q + F.Q α := by
      rw [Q_add', Q_smul', B_smul_left', hBα, mul_zero, add_zero]
    have hBνb : F.B (lam • c + α) b = lam * F.B c b + F.B α bP := by
      rw [B_add_left', B_smul_left', hbP, B_sub_right', B_smul_right', B_comm' F α c, hBα]
      ring
    have hsign : Real.sign (lam * (2 * q)) = -Real.sign lam := sign_mul_neg (by linarith) lam
    have hβ : -((lam * (2 * q)) ^ 2 / q) * y = 2 * ((m : ℝ) + κ₀) ^ 2 * σ.im := by
      rw [hσim, hlam]; field_simp
    show T (a + fun i ↦ ((e (μ₀, m, ξ)) i : ℝ)) = _
    simp only [T]
    rw [hν, hBν, hQν, hBνb, hsign, hβ]
    unfold LerchSums.RabTerm
    simp only [θ]
    rw [← hα, ← hlam]
    have hexp : cexp (2 * π * I * ((lam ^ 2 * q + F.Q α : ℝ) : ℂ) * τ +
        2 * π * I * ((lam * F.B c b + F.B α bP : ℝ) : ℂ)) =
        cexp (-π * I * ((lam : ℝ) : ℂ) ^ 2 * σ -
            2 * π * I * ((lam : ℝ) : ℂ) * ((-F.B c b : ℝ) : ℂ)) *
          cexp (2 * π * I * (F.Q α : ℂ) * τ + 2 * π * I * (F.B α bP : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [hσ]; push_cast; ring
    rw [hexp]; push_cast; ring
  obtain ⟨κ, hκ, hcoer⟩ := Qc_coercive F hq
  have hs : 0 < 2 * π * κ * y := by positivity
  have hTsum : Summable (fun n : Fin r → ℤ ↦ ‖T (a + fun i ↦ (n i : ℝ))‖) := by
    have hg := summable_gauss_lattice a Set.univ hs
    have hg' : Summable (fun n : Fin r → ℤ ↦
        Real.exp (-(2 * π * κ * y * ‖a + fun i ↦ (n i : ℝ)‖ ^ 2))) :=
      (Equiv.Set.univ (Fin r → ℤ)).symm.summable_iff.2 hg
    refine hg'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (term_norm_le F hq b _ hτ).trans (Real.exp_le_exp.2 ?_)
    have := hcoer (a + fun i ↦ (n i : ℝ))
    have hy0 : 0 < y := hτ
    nlinarith [Real.pi_pos]
  have hθsum : ∀ μ₀ : P, Summable (fun ξ : Sp ↦ ‖θ μ₀ ξ‖) := by
    intro μ₀
    have hg := summable_gauss_lattice (μ₀.1 - κf μ₀.1 • c)
      {ξ : Fin r → ℤ | F.B c (fun i ↦ (ξ i : ℝ)) = 0} hs
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_) hg
    simp only [θ]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have hQ := MockTheta.IndefiniteTheta.Qc_eq_on_perp F.A c _ (hperp μ₀ ξ)
    have := hcoer (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ))
    rw [hQ] at this
    have hre : (2 * π * I * (F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
        2 * π * I * (F.B (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ)).re =
        -2 * π * F.Q (μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)) * y := by
      simp [Complex.mul_re, hy]
    rw [hre]
    have hy0 : 0 < y := hτ
    change _ ≤ -(2 * π * κ * y * ‖μ₀.1 - κf μ₀.1 • c + fun i ↦ (ξ.1 i : ℝ)‖ ^ 2)
    change κ * _ ≤ F.Q _ at this
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hy0).le (sub_nonneg.2 this)]
  have hRsum : ∀ μ₀ : P, Summable (fun m : ℤ ↦ ‖LerchSums.RabTerm (κf μ₀.1) (-F.B c b) m σ‖) :=
    fun μ₀ ↦ LerchSums.Rab_summable _ _ hσpos
  let E := Equiv.ofBijective e hbij
  have hfs : Summable (fun x : P × (ℤ × Sp) ↦ T (a + fun i ↦ ((e x) i : ℝ))) :=
    (E.summable_iff (f := fun n : Fin r → ℤ ↦ T (a + fun i ↦ (n i : ℝ)))).2 hTsum.of_norm
  show ∑' n : Fin r → ℤ, T (a + fun i ↦ (n i : ℝ)) = _
  rw [← E.tsum_eq (fun n : Fin r → ℤ ↦ T (a + fun i ↦ (n i : ℝ)))]
  change ∑' x : P × (ℤ × Sp), T (a + fun i ↦ ((e x) i : ℝ)) = _
  rw [hfs.tsum_prod, tsum_fintype]
  have hinner : ∀ μ₀ : P, ∑' p : ℤ × Sp, T (a + fun i ↦ ((e (μ₀, p)) i : ℝ)) =
      -(Rab (κf μ₀.1) (-F.B c b) σ * ∑' ξ : Sp, θ μ₀ ξ) := by
    intro μ₀
    simp only [hfac]
    rw [tsum_neg, LerchSums.Rab, tsum_mul_tsum_of_summable_norm (hRsum μ₀) (hθsum μ₀)]
  simp only [hinner]
  rw [Finset.sum_neg_distrib, Finset.sum_coe_sort P₀
    (fun μ₀ ↦ Rab (κf μ₀) (-F.B c b) σ * ∑' ξ : Sp,
      cexp (2 * π * I * (F.Q (μ₀ - κf μ₀ • c + fun i ↦ (ξ.1 i : ℝ)) : ℂ) * τ +
        2 * π * I * (F.B (μ₀ - κf μ₀ • c + fun i ↦ (ξ.1 i : ℝ)) bP : ℂ)))]

/-! ### Row 5.6.1 (`P0_c1`) -/

/-- Clean counterpart of `P0_c1` (row `5.6.1`): drops unused `hkOdd : Odd k`. -/
theorem P0_c1_clean {k j : ℤ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    let P₀ : Finset (Fin 2 → ℝ) :=
      ({1, 2, 3} : Finset ℤ).image (fun m : ℤ ↦ (((k : ℝ) / 14 - (m : ℝ)) • e7))
    (∀ ξ : Fin 2 → ℤ, B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 ↔ ξ 0 = 0) ∧
    (∀ μ : Fin 2 → ℝ, B7 c1 μ / (2 * Q7 c1) = -(μ 0) / 3) ∧
    (∀ μ₀ ∈ P₀,
      (∃ n : Fin 2 → ℤ, μ₀ = aVec k + fun i ↦ (n i : ℝ)) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1) ∧
    (∀ n : Fin 2 → ℤ,
      let μ : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
      0 ≤ B7 c1 μ / (2 * Q7 c1) → B7 c1 μ / (2 * Q7 c1) < 1 →
      ∃! p : {μ₀ // μ₀ ∈ P₀} × {ξ : Fin 2 → ℤ // B7 c1 (fun i ↦ (ξ i : ℝ)) = 0},
        μ = p.1.1 + fun i ↦ (p.2.1 i : ℝ)) ∧
    (∀ m : ℤ, m ∈ ({1, 2, 3} : Finset ℤ) →
      let lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
      let μ₀ : Fin 2 → ℝ := lam • e7
      B7 c1 μ₀ / (2 * Q7 c1) = ((14 * (m : ℝ) - (k : ℝ)) / 42) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1 ∧
      μ₀ - (B7 c1 μ₀ / (2 * Q7 c1)) • c1 = ![0, 7 * lam / 3]) ∧
    B7 c1 (aVec j) = (j : ℝ) / 2 ∧
    aVec j - (B7 c1 (aVec j) / (2 * Q7 c1)) • c1 = ![0, (j : ℝ) / 6] ∧
    (∀ t : ℝ,
      Q7 ![0, t] = (3 / 2 : ℝ) * t ^ 2 ∧
      B7 ![0, t] ![0, (j : ℝ) / 6] = (j : ℝ) * t / 2) := by
  intro P₀
  have hQc1 : Q7 c1 = -(21 / 2 : ℝ) := A7_facts.2.2.2.2.1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk5R : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have h1 : ∀ ξ : Fin 2 → ℤ, B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 ↔ ξ 0 = 0 := by
    intro ξ
    rw [B7_c1_left]
    constructor
    · intro h
      have h0 : (ξ 0 : ℝ) = 0 := by linarith
      exact_mod_cast h0
    · intro h; simp [h]
  have h2 : ∀ μ : Fin 2 → ℝ, B7 c1 μ / (2 * Q7 c1) = -(μ 0) / 3 := by
    intro μ
    rw [B7_c1_left, hQc1]; ring
  have h5 : ∀ m : ℤ, m ∈ ({1, 2, 3} : Finset ℤ) →
      let lam : ℝ := (k : ℝ) / 14 - (m : ℝ)
      let μ₀ : Fin 2 → ℝ := lam • e7
      B7 c1 μ₀ / (2 * Q7 c1) = ((14 * (m : ℝ) - (k : ℝ)) / 42) ∧
      0 ≤ B7 c1 μ₀ / (2 * Q7 c1) ∧ B7 c1 μ₀ / (2 * Q7 c1) < 1 ∧
      μ₀ - (B7 c1 μ₀ / (2 * Q7 c1)) • c1 = ![0, 7 * lam / 3] := by
    intro m hm lam μ₀
    have hm_bounds : (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num
    have hq_eq : B7 c1 μ₀ / (2 * Q7 c1) = (14 * (m : ℝ) - (k : ℝ)) / 42 := by
      rw [h2]
      simp only [μ₀, lam, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      ring
    refine ⟨hq_eq, by rw [hq_eq]; linarith, by rw [hq_eq]; linarith, ?_⟩
    rw [hq_eq]
    ext i; fin_cases i
    · simp only [μ₀, lam, e7, c1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change lam * 1 - (14 * (m : ℝ) - (k : ℝ)) / 42 * (-3) = 0
      simp only [lam]; ring
    · simp only [μ₀, lam, e7, c1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change lam * 1 - (14 * (m : ℝ) - (k : ℝ)) / 42 * 4 = 7 * lam / 3
      simp only [lam]; ring
  refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_, ?_⟩
  · intro μ₀ hμ₀
    rcases Finset.mem_image.mp hμ₀ with ⟨m, hm, rfl⟩
    obtain ⟨_, hge, hlt, _⟩ := h5 m hm
    refine ⟨⟨![-m, -m], ?_⟩, hge, hlt⟩
    ext i; fin_cases i <;> (simp [aVec, e7]; ring)
  · intro n μ hge hlt
    rw [h2] at hge hlt
    have hμ0 : μ 0 = (k : ℝ) / 14 + (n 0 : ℝ) := by
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_one]
    rw [hμ0] at hge hlt
    have hn0_le : n 0 ≤ -1 := by
      have : (n 0 : ℝ) < 0 := by linarith
      have : (n 0 : ℤ) < 0 := by exact_mod_cast this
      omega
    have hn0_ge : -3 ≤ n 0 := by
      have : (-4 : ℝ) < (n 0 : ℝ) := by linarith
      have : (-4 : ℤ) < n 0 := by exact_mod_cast this
      omega
    let m : ℤ := -n 0
    have hm_mem : m ∈ ({1, 2, 3} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, m]; omega
    let μ₀ : Fin 2 → ℝ := ((k : ℝ) / 14 - (m : ℝ)) • e7
    have hμ₀_mem : μ₀ ∈ P₀ := Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩
    let ξ : Fin 2 → ℤ := ![0, n 1 + m]
    have hξ_perp : B7 c1 (fun i ↦ (ξ i : ℝ)) = 0 := (h1 ξ).mpr rfl
    refine ⟨(⟨μ₀, hμ₀_mem⟩, ⟨ξ, hξ_perp⟩), ?_, ?_⟩
    · ext i; fin_cases i
      · change (k : ℝ) / 14 * 1 + (n 0 : ℝ) = ((k : ℝ) / 14 - (m : ℝ)) * 1 + ((0 : ℤ) : ℝ)
        simp [m]
      · change (k : ℝ) / 14 * 1 + (n 1 : ℝ) = ((k : ℝ) / 14 - (m : ℝ)) * 1 + ((n 1 + m : ℤ) : ℝ)
        push_cast [m]; ring
    · rintro ⟨⟨μ₀', hμ₀'⟩, ⟨ξ', hξ'⟩⟩ hEq
      have hξ'0 : ξ' 0 = 0 := (h1 ξ').mp hξ'
      rcases Finset.mem_image.mp hμ₀' with ⟨m', hm', rfl⟩
      have heq0 := congrFun hEq 0
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        mul_one, hξ'0, Int.cast_zero, add_zero] at heq0
      have hm'_R : (m' : ℝ) = (m : ℝ) := by simp only [m, Int.cast_neg]; linarith
      have hm'_eq : m' = m := by exact_mod_cast hm'_R
      have hμ_eq : ((k : ℝ) / 14 - (m' : ℝ)) • e7 = μ₀ := by simp only [μ₀, hm'_eq]
      have heq1 := congrFun hEq 1
      simp only [μ, aVec, e7, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, hm'_eq] at heq1
      have hξ'1_R : (ξ' 1 : ℝ) = ((n 1 + m : ℤ) : ℝ) := by push_cast; linarith
      have hξ'1 : ξ' 1 = n 1 + m := by exact_mod_cast hξ'1_R
      have hξ_eq : ξ' = ξ := by
        ext i; fin_cases i
        · exact hξ'0
        · exact hξ'1
      exact Prod.ext (Subtype.ext hμ_eq) (Subtype.ext hξ_eq)
  · rw [B7_c1_left]; simp [aVec, e7]; ring
  · rw [h2]
    ext i; fin_cases i
    · change (j : ℝ) / 14 * 1 - -((j : ℝ) / 14 * 1) / 3 * (-3) = 0; ring
    · change (j : ℝ) / 14 * 1 - -((j : ℝ) / 14 * 1) / 3 * 4 = (j : ℝ) / 6; ring
  · intro t
    constructor
    · rw [Q7_eval]; simp
    · rw [B7_eval]; simp; ring

/-! ### Row 5.6.4 (`sigma_swap`) -/

/-- Clean counterpart of `sigma_swap` (row `5.6.4`): drops unused `_hτ : 0 < τ.im` in conjunct 4. -/
theorem sigma_swap_clean :
    swapMat.transpose * A7 * swapMat = A7 ∧
    swapVec e7 = e7 ∧
    swapVec c2 = -c1 ∧
    ∀ (k j : ℤ) (τ : ℂ),
      betaSumSigma c2 k j τ = -betaSumSigma c1 k j τ := by
  refine ⟨sigma_swap.1, sigma_swap.2.1, sigma_swap.2.2.1, ?_⟩
  intro k j τ
  let eSwap : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun n ↦ ![n 1, n 0]
      invFun := fun n ↦ ![n 1, n 0]
      left_inv := fun n ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
  unfold betaSumSigma
  rw [← eSwap.tsum_eq, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  set ν1 : Fin 2 → ℝ := aVec k + fun i ↦ (n i : ℝ)
  set ν2 : Fin 2 → ℝ := aVec k + fun i ↦ ((eSwap n i : ℤ) : ℝ)
  have h0 : ν2 0 = ν1 1 := by
    change (k : ℝ) / 14 * 1 + (n 1 : ℝ) = (k : ℝ) / 14 * 1 + (n 1 : ℝ); rfl
  have h1 : ν2 1 = ν1 0 := by
    change (k : ℝ) / 14 * 1 + (n 0 : ℝ) = (k : ℝ) / 14 * 1 + (n 0 : ℝ); rfl
  have hBc2 : B7 c2 ν2 = -B7 c1 ν1 := by
    rw [B7_eval, B7_c1_left, h0, h1]
    simp only [c2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hQc : Q7 c2 = Q7 c1 := by
    rw [A7_facts.2.2.2.2.1, A7_facts.2.2.2.2.2.1]
  have hQ : Q7 ν2 = Q7 ν1 := by rw [Q7_eval, Q7_eval, h0, h1]; ring
  have hB : B7 ν2 (aVec j) = B7 ν1 (aVec j) := by
    rw [B7_eval, B7_eval, h0, h1]
    simp only [aVec, e7, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    ring
  have hsgn : Real.sign (-B7 c1 ν1) = -Real.sign (B7 c1 ν1) := by
    rcases lt_trichotomy (B7 c1 ν1) 0 with h | h | h
    · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg h]; ring
    · rw [h, neg_zero, Real.sign_zero, neg_zero]
    · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos h]
  dsimp only
  rw [hBc2, hQc, hQ, hB, hsgn, neg_sq]
  push_cast; ring

/-! ### Row 5.7.4 (`vth7_T`) -/

/-- Clean counterpart of `vth7_T` (row `5.7.4`): drops unused `Odd k` and `Odd j` in conjuncts
1 and 2. -/
theorem vth7_T_clean {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ k j : ℤ,
      vth7 k j (τ + 1) =
        cexp (-2 * π * I * (Q7 (aVec k) : ℂ) -
          π * I * (B7 ((3 / 7 : ℝ) • e7) (aVec k) : ℂ)) *
          vth7 k (k + j + 3) τ) ∧
    (∀ k j l : ℤ,
      vth7 k (j + 2 * l) τ = zeta 7 ^ (k * l) * vth7 k j τ) ∧
    vth7 1 1 (τ + 1) = zeta 28 * vth7 1 1 τ ∧
    vth7 3 5 (τ + 1) = zeta 28 ^ (9 : ℤ) * vth7 3 5 τ ∧
    vth7 5 3 (τ + 1) = zeta 28 ^ (25 : ℤ) * vth7 5 3 τ :=
  ⟨fun k j ↦ vth7_T_gen k j hτ, fun k j l ↦ vth7_shift k j l hτ, (vth7_T hτ).2.2⟩

end MockTheta.SeventhOrder

/-! ## Fifth order functions (Rows 6.6.4, 6.6.7, 6.7.1, 6.7.2) -/

namespace MockTheta.FifthOrder

open Complex Real
open MockTheta.LerchSums (Rab)

open private RabTerm_neg from MockTheta.FifthOrder.Completion

/-! ### Row 6.6.7 (`R_periodic`) -/

/-- Clean counterpart of `R_periodic` (row `6.6.7`): drops unused `hτ : 0 < τ.im`. -/
theorem R_periodic_clean (a b : ℝ) (n : ℤ) (τ : ℂ) :
    Rab (a + 1) b τ = Rab a b τ ∧
    Rab a (b + (n : ℝ)) τ = cexp (-2 * π * I * (a : ℂ) * (n : ℂ)) * Rab a b τ ∧
    Rab (-a) (-b) τ = -Rab a b τ ∧
    Rab (-a) b τ = -Rab a (-b) τ := by
  have hneg : ∀ b' : ℝ, Rab (-a) b' τ = -Rab a (-b') τ := by
    intro b'
    unfold Rab
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    exact tsum_congr fun m ↦ RabTerm_neg a b' m τ
  refine ⟨?_, ?_, ?_, hneg b⟩
  · unfold Rab
    conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    unfold LerchSums.RabTerm
    have e : ((m : ℝ) + (a + 1)) = (((Equiv.addRight (1 : ℤ)) m : ℤ) : ℝ) + a := by
      simp only [Equiv.coe_addRight]; push_cast; ring
    rw [e]
  · unfold Rab
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    unfold LerchSums.RabTerm
    rw [mul_left_comm]
    congr 1
    have h1 : cexp (((-(m * n) : ℤ) : ℂ) * (2 * π * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I _
    rw [← Complex.exp_add, ← mul_one (cexp (_ + _)), ← h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [hneg, neg_neg]

namespace Fifth

open Matrix
open MockTheta.IndefiniteTheta (indefTheta quadForm)

open private innerXi_eq_sum term_half term_int theta_val
  from MockTheta.FifthOrder.Completion

open private term_shift indefWeight_add_one term_T
  from MockTheta.FifthOrder.Transform

/-! ### Row 6.6.4 (`Fifth.inner_theta`) -/

/-- Clean counterpart of `Fifth.inner_theta` (row `6.6.4`): drops unused `0 < τ.im` in the
identification clause. -/
theorem inner_theta_clean (i cIdx : Fin 2) :
    let c : Fin 2 → ℝ := cVec i cIdx
    let g : Fin 2 → ℝ := perpGen cIdx
    (∀ ξ : Fin 2 → ℤ,
      B5 i c (fun k ↦ (ξ k : ℝ)) = 0 ↔ ∃ t : ℤ, (fun k ↦ (ξ k : ℝ)) = (t : ℝ) • g) ∧
    (∀ t : ℝ, Q5 i (t • g) = (if i = 0 then 3 / 2 else 1) * t ^ 2) ∧
    ∀ j : Fin 6,
      let b : Fin 2 → ℝ := dataB i j
      let θ : ℝ := B5 i g (b - (B5 i c b / (2 * Q5 i c)) • c)
      (∃ n : ℤ, 2 * θ = n) ∧
      (i = 0 → ∃ n : ℤ, θ = n + 1 / 2) ∧
      (i = 1 → ((∃ n : ℤ, θ = n) ↔ (j = 2 ∨ j = 3))) ∧
      ∀ (μ₀ : Fin 2 → ℝ) (lam : ℝ) (τ : ℂ),
        μ₀ - (B5 i c μ₀ / (2 * Q5 i c)) • c = lam • g →
        ((∃ n : ℤ, θ = n + 1 / 2) →
          innerXi i c μ₀ b τ =
            cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) *
              (if i = 0 then Psi lam τ else Psi2 lam τ)) ∧
        (i = 1 → (∃ n : ℤ, θ = n) →
          innerXi i c μ₀ b τ = cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * Phi2 lam τ) := by
  dsimp only
  have horig := inner_theta i cIdx
  refine ⟨horig.1, horig.2.1, fun j ↦ ?_⟩
  have hj := horig.2.2 j
  refine ⟨hj.1, hj.2.1, hj.2.2.1, fun μ₀ lam τ hμ ↦ ?_⟩
  simp only [theta_val]
  rw [innerXi_eq_sum i cIdx j μ₀ lam τ hμ]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hi ⟨n, hn⟩ ↦ ?_⟩
  · split_ifs with hi
    · subst hi
      show _ = _ * MockTheta.SeventhOrder.innerPsi lam τ
      unfold MockTheta.SeventhOrder.innerPsi
      rw [← tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      exact term_half (3 / 2) 3 _ lam t n τ (by norm_num) hn
    · unfold Psi2
      rw [← tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      have := term_half 1 2 _ lam t n τ (by norm_num) hn
      push_cast at this ⊢
      exact this
  · subst hi
    unfold Phi2
    rw [← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    have := term_int 1 2 _ lam t n τ (by norm_num) hn
    push_cast at this ⊢
    exact this

/-! ### Row 6.7.1 (`Fifth.b_shift`) -/

/-- Clean counterpart of `Fifth.b_shift` (row `6.7.1`): drops unused `hτ : 0 < τ.im`. -/
theorem b_shift_clean (i : Fin 2) {μ : Fin 2 → ℝ}
    (hμ : ∃ z : Fin 2 → ℤ, (matOf i).map (Int.cast : ℤ → ℝ) *ᵥ μ = fun k ↦ (z k : ℝ))
    (a b : Fin 2 → ℝ) (τ : ℂ) :
    vth5 i a (b + μ) τ = cexp (2 * π * I * (B5 i a μ : ℂ)) * vth5 i a b τ ∧
    ThetaSgn i a (b + μ) τ = cexp (2 * π * I * (B5 i a μ : ℂ)) * ThetaSgn i a b τ := by
  constructor
  · unfold vth5 indefTheta
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have := term_shift i hμ a b n
      (2 * π * I * (quadForm (matOf i) (a + fun k ↦ (n k : ℝ)) : ℂ) * τ)
    simp only [B5] at this ⊢
    rw [this]; ring
  · unfold ThetaSgn ThetaSgnTerm
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only
    rw [term_shift i hμ a b n]; ring

/-! ### Row 6.7.2 (`Fifth.T_rule`) -/

/-- Clean counterpart of `Fifth.T_rule` (row `6.7.2`): drops unused `0 < τ.im` in conjunct 1. -/
theorem T_rule_clean :
    (∀ (i : Fin 2) (a b δ : Fin 2 → ℝ),
      (∀ n : Fin 2 → ℤ, ∃ m : ℤ,
        B5 i (fun k ↦ (n k : ℝ)) δ =
          B5 i a (fun k ↦ (n k : ℝ)) + Q5 i (fun k ↦ (n k : ℝ)) + m) →
      ∀ (τ : ℂ),
        vth5 i a b (τ + 1) =
            cexp (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ)) * vth5 i a (b + δ) τ ∧
          ThetaSgn i a b (τ + 1) =
            cexp (2 * π * I * ((Q5 i a - B5 i a δ : ℝ) : ℂ)) * ThetaSgn i a (b + δ) τ) ∧
    (∀ (a : Fin 2 → ℝ) (n : Fin 2 → ℤ), ∃ m : ℤ,
      B5 0 (fun k ↦ (n k : ℝ)) (a + ![1 / 10, 0]) =
        B5 0 a (fun k ↦ (n k : ℝ)) + Q5 0 (fun k ↦ (n k : ℝ)) + m) ∧
    (∀ (a : Fin 2 → ℝ) (n : Fin 2 → ℤ), ∃ m : ℤ,
      B5 1 (fun k ↦ (n k : ℝ)) (a + ![1 / 10, -(1 / 6)]) =
        B5 1 a (fun k ↦ (n k : ℝ)) + Q5 1 (fun k ↦ (n k : ℝ)) + m) := by
  refine ⟨fun i a b δ hδ τ ↦ ⟨?_, ?_⟩, T_rule.2.1, T_rule.2.2⟩
  · unfold vth5 indefTheta
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := hδ n
    have := term_T i a b δ n m hm τ
    simp only [Q5, B5] at this ⊢
    rw [indefWeight_add_one, this]; ring
  · unfold ThetaSgn ThetaSgnTerm
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := hδ n
    simp only
    rw [term_T i a b δ n m hm τ]; ring

end Fifth

end MockTheta.FifthOrder

/-! ## Harmonic Maass forms (Rows 9.2.8, 9.3.2, 9.4.1, 9.4.3)

Note: Row `9.3.2` (`xiOperator_slash`) is already cleanly covered by
`MockTheta.HarmonicMaass.xiOperator_const_mul` and `MockTheta.HarmonicMaass.xiOperator_slash_clean` in
`MockTheta.HarmonicMaass.XiOperatorSharp` (verified to have 0 unused binders).
-/

namespace MockTheta.HarmonicMaass

open Complex Real MeasureTheory Set
open scoped MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee)

open private finExp_eq_zero eval_eq_sum_superset norm_ee_real
  from MockTheta.HarmonicMaass.Harmonic

open private petersson_indep petersson_pos mem_of_hat width_dvd
  from MockTheta.HarmonicMaass.Pairing

/-! ### Row 9.2.8 (`singularPart_unique_exponents`) -/

/-- Clean counterpart of `singularPart_unique_exponents` (row `9.2.8`): drops unused
`ContinuousOn G uhp` in conjunct 2. -/
theorem singularPart_unique_exponents_clean :
    (∀ (D : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
      (∀ τ : ℂ, y₀ ≤ τ.im → ‖D.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
      ∀ ν ∈ D.exps, D.coeff ν = 0) ∧
    (∀ {h θ : ℝ}, 0 < h → ∀ {G : ℂ → ℂ}, QuasiPeriodic G h θ →
      (∀ (P P' : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P'.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        P.c = P'.c) ∧
      (∀ (P : FinExpSum) {C ε y₀ : ℝ}, 0 < ε →
        (∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im)) →
        ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∃ n : ℤ, ν = ((n : ℝ) + θ) / h)) := by
  refine ⟨singularPart_unique_exponents.1, fun {h θ} hh {G} hG ↦ ⟨?_, ?_⟩⟩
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

/-! ### Row 9.4.1 (`petersson_props`) -/

/-- Clean counterpart of `petersson_props` (row `9.4.1`): drops unused `hΓ : Γ.FiniteIndex` and
the two unused `IntegrableOn` hypotheses in conjunct 1. -/
theorem petersson_props_clean {Γ : Subgroup SL(2, ℤ)} (k : ℝ) (lam : SL(2, ℤ) → ℂ) :
    (∀ {g₁ g₂ : ℂ → ℂ}, HasWeightMultiplier k Γ lam g₁ → HasWeightMultiplier k Γ lam g₂ →
      ∀ {m : ℕ} (γs γs' : Fin m → SL(2, ℤ)), IsCosetReps Γ γs → IsCosetReps Γ γs' →
      petersson k γs g₁ g₂ = petersson k γs' g₁ g₂) ∧
    (∀ {S : ℂ → ℂ}, HasWeightMultiplier k Γ lam S → ContinuousOn S uhp →
      (∃ τ ∈ uhp, S τ ≠ 0) →
      ∀ {m : ℕ} (γs : Fin m → SL(2, ℤ)), IsCosetReps Γ γs →
      (∀ j, IntegrableOn (peterssonIntegrand k S S (γs j)) fdSet) →
      (petersson k γs S S).im = 0 ∧ 0 < (petersson k γs S S).re) :=
  ⟨fun {_ _} h₁ h₂ {_} γs γs' hγs hγs' ↦ petersson_indep h₁ h₂ γs γs' hγs hγs',
   fun {_} hS hSc hne {_} γs hγs hint ↦ petersson_pos hS hSc hne γs hγs hint⟩

/-! ### Row 9.4.3 (`coset_T_orbits`) -/

/-- Clean counterpart of `coset_T_orbits` (row `9.4.3`): drops redundant `hG : G.FiniteIndex`
(implied by finite cusp representatives `As` and widths `hh`). -/
theorem coset_T_orbits_clean {G : Subgroup SL(2, ℤ)} (hneg : -1 ∈ G) {s : ℕ}
    {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps G As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth G (As i) (h i)) :
    (∀ A : SL(2, ℤ), ∃! p : (i : Fin s) × Fin (h i),
      ∃ g ∈ G, A = g * As p.1 * ModularGroup.T ^ (p.2 : ℤ)) ∧
    G.index = ∑ i, h i := by
  have hG : G.FiniteIndex := by
    let e : ((i : Fin s) × Fin (h i)) → Quotient (QuotientGroup.rightRel G) :=
      fun p ↦ Quotient.mk _ (As p.1 * ModularGroup.T ^ (p.2 : ℤ))
    have hsurj : Function.Surjective e := by
      intro c
      induction c using Quotient.inductionOn with
      | h A =>
        obtain ⟨i, ⟨g, hg, n, hA⟩, -⟩ := hAs A
        have hhi : 0 < h i := (hh i).1.1
        have hr0 : 0 ≤ n % (h i : ℤ) := Int.emod_nonneg _ (by omega)
        have hrl : n % (h i : ℤ) < h i := Int.emod_lt_of_pos _ (by omega)
        refine ⟨⟨i, ⟨(n % (h i : ℤ)).toNat, by omega⟩⟩,
          Quotient.sound (show (QuotientGroup.rightRel G) _ _ from ?_)⟩
        rw [QuotientGroup.rightRel_apply]
        have hmem := G.mul_mem (mem_of_hat hneg hg)
          ((width_dvd hneg (hh i) _).2 ⟨n / h i, rfl⟩)
        have heq : A * (As i * ModularGroup.T ^ (((n % (h i : ℤ)).toNat : ℕ) : ℤ))⁻¹ =
            g * (As i * ModularGroup.T ^ ((h i : ℤ) * (n / h i)) * (As i)⁻¹) := by
          have hdiv : n - n % (h i : ℤ) = (h i : ℤ) * (n / h i) := by
            linarith [Int.emod_add_mul_ediv n (h i : ℤ)]
          rw [Int.toNat_of_nonneg hr0, hA, mul_inv_rev, ← zpow_neg]
          calc g * As i * ModularGroup.T ^ n * (ModularGroup.T ^ (-(n % (h i : ℤ))) * (As i)⁻¹)
              = g * (As i * (ModularGroup.T ^ n * ModularGroup.T ^ (-(n % (h i : ℤ)))) * (As i)⁻¹) := by
                group
            _ = g * (As i * ModularGroup.T ^ ((h i : ℤ) * (n / h i)) * (As i)⁻¹) := by
                rw [← zpow_add, ← sub_eq_add_neg, hdiv]
        rw [heq]
        exact hmem
    have : Finite (Quotient (QuotientGroup.rightRel G)) := Finite.of_surjective e hsurj
    have : Finite (SL(2, ℤ) ⧸ G) :=
      Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel G)
    exact Subgroup.finiteIndex_of_finite_quotient
  exact coset_T_orbits hG hneg hAs hh

end MockTheta.HarmonicMaass

/-! ## Mock theta conjectures (Row 10.4.3) -/

namespace MockTheta.MockThetaConjectures.Hickerson

open Complex
open MockTheta.BaileyChain (qPochhammer)

/-! ### Row 10.4.3 (`g_rank`) -/

/-- Clean counterpart of `g_rank` (row `10.4.3`): drops unused `hq1 : ‖q‖ < 1`, and drops unused
`x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k` in conjunct 1. -/
theorem g_rank_clean {q : ℂ} (hq0 : 0 < ‖q‖) :
    (∀ (x : ℂ), g x q = x⁻¹ * (-1 + dysonR x q / (1 - x))) ∧
    Phi q = -1 + dysonR q (q ^ 5) / (1 - q) ∧
    Psi q = -1 + dysonR (q ^ 2) (q ^ 5) / (1 - q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hform : ∀ (x p : ℂ), g x p = x⁻¹ * (-1 + dysonR x p / (1 - x)) := by
    intro x p
    have hsum : (∑' n : ℕ, p ^ (n ^ 2) / (qPochhammer x p (n + 1) * qPochhammer (p / x) p n)) =
        dysonR x p / (1 - x) := by
      rw [div_eq_mul_inv (dysonR x p), dysonR, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [MockTheta.BaileyChain.qPochhammer_succ_left, mul_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    simp only [g, hsum]
  refine ⟨fun x ↦ hform x q, ?_, ?_⟩
  · rw [Phi_eq_g hqne, hform q (q ^ 5), ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
  · have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
    rw [Psi_eq_g hqne, hform (q ^ 2) (q ^ 5), ← mul_assoc, mul_inv_cancel₀ hq2, one_mul]

end MockTheta.MockThetaConjectures.Hickerson

/-! ## Fifth order vector (Rows 11.6.4, 11.7.5, 11.7.10) -/

namespace MockTheta.FifthOrderVector.Theta

open Complex UpperHalfPlane
open scoped MatrixGroups
open MockTheta.LerchSums (sqrtBranch)

/-! ### Row 11.6.4 (`jacobi_reciprocity`) -/

/-- Clean counterpart of `jacobi_reciprocity` (row `11.6.4`): drops unused
`hcop : Nat.Coprime m n`. -/
theorem jacobi_reciprocity_clean {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym (m : ℤ) n =
      jacobiSym (n : ℤ) m * (-1 : ℤ) ^ (((m - 1) / 2) * ((n - 1) / 2)) := by
  have h := jacobiSym.quadratic_reciprocity hm hn
  have hm' : m / 2 = (m - 1) / 2 := by obtain ⟨k, rfl⟩ := hm; omega
  have hn' : n / 2 = (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [hm', hn', mul_comm] at h
  exact h

/-! ### Row 11.7.5 (`phase_integral`) -/

/-- Clean counterpart of `phase_integral` (row `11.7.5`): drops unused `ht : 0 < t`. -/
theorem phase_integral_clean {N t : ℕ} (hN : 0 < N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    let w' : ℝ × ℝ := rowMulSL w γ
    ∃ m n : ℤ,
      w'.1 - w.1 = (m : ℝ) ∧
      w'.2 - w.2 = (n : ℝ) ∧
      ((2 * N * t : ℤ) ∣ m) ∧
      ((2 * N * t : ℤ) ∣ n) ∧
      ∃ E : ℤ,
        C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) =
          (E : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    rw [mul_zero, CongruenceSubgroup.Gamma_mem] at hγ
    have ha : γ 0 0 = 1 := hγ.1
    have hb : γ 0 1 = 0 := hγ.2.1
    have hc : γ 1 0 = 0 := hγ.2.2.1
    have hd : γ 1 1 = 1 := hγ.2.2.2
    refine ⟨0, 0, ?_, ?_, dvd_zero _, dvd_zero _, 0, ?_⟩
    · simp [rowMulSL, ha, hc]
    · simp [rowMulSL, hb, hd]
    · simp [C0, rowMulSL, ha, hb, hc, hd]
  · exact phase_integral hN (Nat.pos_of_ne_zero ht) hγ μ μ'

/-! ### Row 11.7.10 (`sum_congruence`) -/

/-- Clean counterpart of `sum_congruence` (row `11.7.10`): drops unused `hNpos`, `hNeven`, and
`hMpos`. -/
theorem sum_congruence_clean {N M r : ℕ}
    (m : Fin r → ThetaMonomial) (hmN : ∀ k, (m k).N = N) (hmM : ∀ k, (m k).scaleLcm ∣ M)
    (c : Fin r → ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M)) (τ : ℍ) :
    let F : ℍ → ℂ := fun w ↦ ∑ k : Fin r, c k * (m k).eval w
    F (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * F τ := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hγk : γ ∈ CongruenceSubgroup.Gamma (2 * (m k).N ^ 2 * (m k).scaleLcm) := by
    rw [hmN k]
    have hdvd : ((2 * N ^ 2 * (m k).scaleLcm : ℕ) : ℤ) ∣ ((2 * N ^ 2 * M : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (mul_dvd_mul_left (2 * N ^ 2) (hmM k))
    rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : ((2 * N ^ 2 * M : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγ.1, sub_self]
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) _).mpr (dvd_trans hdvd h0)
      push_cast at h1; exact sub_eq_zero.mp h1
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.1)
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2.1)
    · have h0 : ((2 * N ^ 2 * M : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγ.2.2.2, sub_self]
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) _).mpr (dvd_trans hdvd h0)
      push_cast at h1; exact sub_eq_zero.mp h1
  rw [monomial_principal (m k) hγk τ]; ring

end MockTheta.FifthOrderVector.Theta

/-! ## Third and seventh order vectors (Rows 12.2.2, 12.3.2, 12.3.5, 12.8.1) -/

namespace MockTheta.ThirdSeventhVectors

open Complex Real Matrix UpperHalfPlane Filter Topology
open scoped MatrixGroups ContDiff
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.ThirdOrder (xiHalf)
open MockTheta.FifthOrderVector.Theta (ee nuTheta C0 rowMulSL slashHalf scaleUHP)
open MockTheta.ThirdSeventhVectors.Theta (slashThreeHalves)

/-! ### Row 12.2.2 (`Theta.phase_principal`) -/

/-- Clean counterpart of `Theta.phase_principal` (row `12.2.2`): drops unused `ht : 0 < t`. -/
theorem Theta.phase_principal_clean {N t : ℕ} (hN : 0 < N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    let w' : ℝ × ℝ := rowMulSL w γ
    ∃ m n : ℤ,
      w'.1 - w.1 = (m : ℝ) ∧
      w'.2 - w.2 = (n : ℝ) ∧
      ((2 * N * t : ℤ) ∣ m) ∧
      ((2 * N * t : ℤ) ∣ n) ∧
      ∃ κ : ℤ,
        C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) =
          (κ : ℝ) :=
  MockTheta.FifthOrderVector.Theta.phase_integral_clean hN hγ μ μ'

/-! ### Row 12.3.2 (`vector_multiplier_from_shadow`) -/

/-- Clean counterpart of `vector_multiplier_from_shadow` (row `12.3.2`): drops unused `hρT`,
`hρS`, `hGhat_hol`, and `hLpos`. -/
theorem vector_multiplier_from_shadow_clean {r : ℕ} (H Ghat : ℂ → Fin r → ℂ)
    (hH_smooth : ∀ j : Fin r, ContDiffOn ℝ ∞ (fun z ↦ H z j) {z : ℂ | 0 < z.im})
    (ρT ρS : Matrix (Fin r) (Fin r) ℂ)
    (hHT : ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) ModularGroup.T τ = (ρT *ᵥ H (τ : ℂ)) j)
    (hHS : ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) ModularGroup.S τ = (ρS *ᵥ H (τ : ℂ)) j)
    (hxi : ∀ (j : Fin r) (τ : ℍ), xiHalf (fun z ↦ H z j) (τ : ℂ) = Ghat (τ : ℂ) j)
    (hGhat_indep : LinearIndependent ℂ (fun j : Fin r ↦ fun τ : ℍ ↦ Ghat (τ : ℂ) j))
    {L : ℕ} (hL8 : 8 ∣ L)
    (hGhat_law : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ (j : Fin r) (τ : ℍ),
      slashThreeHalves (fun w : ℍ ↦ Ghat (w : ℂ) j) γ τ = nuTheta γ * Ghat (τ : ℂ) j) :
    ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ (j : Fin r) (τ : ℍ),
      slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = nuTheta γ * H (τ : ℂ) j ∧
      H ((γ • τ : ℍ) : ℂ) j =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * H (τ : ℂ) j := by
  have hrep : ∀ γ : SL(2, ℤ), ∃ R : Matrix (Fin r) (Fin r) ℂ,
      ∀ (j : Fin r) (τ : ℍ), slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = (R *ᵥ H (τ : ℂ)) j := by
    have hword : ∀ w : List (SL(2, ℤ)),
        (∀ g ∈ w, g = ModularGroup.S ∨ g = ModularGroup.T) →
        ∃ R : Matrix (Fin r) (Fin r) ℂ,
          ∀ (j : Fin r) (τ : ℍ),
            slashHalf (fun u : ℍ ↦ H (u : ℂ) j) w.prod τ = (R *ᵥ H (τ : ℂ)) j := by
      intro w
      induction w with
      | nil =>
        intro _
        refine ⟨1, fun j τ ↦ ?_⟩
        unfold slashHalf
        have h1 : sqrtBranch (((1 : SL(2, ℤ)) 1 0 : ℂ) * (τ : ℂ) + ((1 : SL(2, ℤ)) 1 1 : ℂ)) = 1 := by
          have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
          have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
          rw [h10, h11]; simp only [Int.cast_zero, zero_mul, Int.cast_one, zero_add]
          exact MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp) (by ring)
        rw [List.prod_nil, h1, inv_one, one_mul, one_smul, Matrix.one_mulVec]
      | cons g ws ih =>
        intro hmem
        obtain ⟨R', hR'⟩ := ih fun x hx ↦ hmem x (List.mem_cons_of_mem g hx)
        have hg : ∃ Rg : Matrix (Fin r) (Fin r) ℂ,
            ∀ (j : Fin r) (τ : ℍ), slashHalf (fun u : ℍ ↦ H (u : ℂ) j) g τ = (Rg *ᵥ H (τ : ℂ)) j := by
          rcases hmem g List.mem_cons_self with rfl | rfl
          · exact ⟨ρS, hHS⟩
          · exact ⟨ρT, hHT⟩
        obtain ⟨Rg, hRg⟩ := hg
        let κ : ℂ := MockTheta.FifthOrderVector.Theta.kappa g ws.prod
        have hκ_sq : κ * κ = 1 := by
          rcases (MockTheta.FifthOrderVector.Theta.slash_cocycle g ws.prod).1 with h | h <;>
            simp [κ, h]
        refine ⟨κ • (Rg * R'), fun j τ ↦ ?_⟩
        rw [List.prod_cons]
        have hcoc := (MockTheta.FifthOrderVector.Theta.slash_cocycle g ws.prod).2 (fun u : ℍ ↦ H (u : ℂ) j) τ
        have hfun : slashHalf (fun u : ℍ ↦ H (u : ℂ) j) g = fun u : ℍ ↦ (Rg *ᵥ H (u : ℂ)) j :=
          funext (hRg j)
        rw [hfun] at hcoc
        have hlin : slashHalf (fun u : ℍ ↦ (Rg *ᵥ H (u : ℂ)) j) ws.prod τ =
            ((Rg * R') *ᵥ H (τ : ℂ)) j := by
          unfold slashHalf
          simp only [mulVec, dotProduct, Finset.mul_sum]
          have hstep : ∑ k : Fin r, (sqrtBranch ((ws.prod 1 0 : ℂ) * (τ : ℂ) + (ws.prod 1 1 : ℂ)))⁻¹ *
              (Rg j k * H ((ws.prod • τ : ℍ) : ℂ) k) =
              ∑ k : Fin r, Rg j k * slashHalf (fun u : ℍ ↦ H (u : ℂ) k) ws.prod τ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            unfold slashHalf; ring
          rw [hstep]
          simp_rw [hR']
          simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hlin] at hcoc
        have hmul := congrArg (κ * ·) hcoc
        dsimp only [κ] at hmul hκ_sq ⊢
        rw [← mul_assoc, hκ_sq, one_mul] at hmul
        rw [← hmul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    intro γ
    obtain ⟨w, _, hw_mem, hw_prod⟩ := MockTheta.FifthOrderVector.Theta.SL2Z_positive_word γ
    rw [← hw_prod]
    exact hword w hw_mem
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro γ hγ j τ
  obtain ⟨R, hR⟩ := hrep γ
  have hR_star : ∀ (i k : Fin r), (R.map star) i k = if k = i then nuTheta γ else 0 := by
    intro i
    have hxi_eq : ∀ w : ℍ,
        (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i = nuTheta γ * Ghat (w : ℂ) i := by
      intro w
      have hev : (fun z : ℂ ↦ slashHalfC (fun u ↦ H u i) γ z) =ᶠ[nhds (w : ℂ)]
          (fun z : ℂ ↦ (R *ᵥ H z) i) := by
        filter_upwards [hU_open.mem_nhds w.im_pos] with z hz
        let u : ℍ := ⟨z, hz⟩
        have h1 : slashHalfC (fun v ↦ H v i) γ z = slashHalf (fun v : ℍ ↦ H (v : ℂ) i) γ u := by
          unfold slashHalfC slashHalf; congr 2
          exact (UpperHalfPlane.coe_specialLinearGroup_apply γ u).symm
        rw [h1, hR i u]
      have hxi_congr : xiHalf (slashHalfC (fun u ↦ H u i) γ) (w : ℂ) =
          xiHalf (fun z ↦ (R *ᵥ H z) i) (w : ℂ) := by
        unfold xiHalf MockTheta.LerchSums.wirtingerUBar
        rw [hev.fderiv_eq]
      have hL := xi_slash.1 (fun z ↦ H z i) (hH_smooth i) γ w
      have hR' := xi_slash.2 R H hH_smooth w i
      have hL' : slashThreeHalves (fun u : ℍ ↦ xiHalf (fun z ↦ H z i) (u : ℂ)) γ w =
          nuTheta γ * Ghat (w : ℂ) i := by
        have hfn : (fun u : ℍ ↦ xiHalf (fun z ↦ H z i) (u : ℂ)) = fun u : ℍ ↦ Ghat (u : ℂ) i :=
          funext (hxi i)
        rw [hfn, hGhat_law γ hγ i w]
      have hR'' : (R.map star *ᵥ fun k ↦ xiHalf (fun z ↦ H z k) (w : ℂ)) i =
          (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i := by
        simp_rw [hxi]
      rw [← hR'', ← hR', ← hxi_congr, hL, hL']
    have hlin_comb : ∑ k : Fin r,
        ((R.map star) i k - if k = i then nuTheta γ else 0) • (fun w : ℍ ↦ Ghat (w : ℂ) k) = 0 := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsub : ∑ k : Fin r, ((R.map star) i k - if k = i then nuTheta γ else 0) * Ghat (w : ℂ) k =
          (R.map star *ᵥ fun k ↦ Ghat (w : ℂ) k) i - nuTheta γ * Ghat (w : ℂ) i := by
        simp only [sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsub, hxi_eq w, sub_self]
    have hcoeff := (Fintype.linearIndependent_iff.mp hGhat_indep) _ hlin_comb
    intro k
    exact sub_eq_zero.mp (hcoeff k)
  have hnu_real : star (nuTheta γ) = nuTheta γ := by
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have hL_dvd : (L : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    have h8_dvd : (8 : ℤ) ∣ (γ 1 1 - 1) := dvd_trans (Int.natCast_dvd_natCast.mpr hL8) hL_dvd
    have heps : MockTheta.FifthOrderVector.Theta.epsD (γ 1 1) = 1 := by
      unfold MockTheta.FifthOrderVector.Theta.epsD
      obtain ⟨q, hq⟩ := h8_dvd
      exact ite_eq_left (by omega)
    unfold nuTheta
    rw [heps, inv_one, one_mul, Complex.star_def, map_intCast]
  have hR_eq : ∀ (i k : Fin r), R i k = if k = i then nuTheta γ else 0 := by
    intro i k
    have hst := hR_star i k
    rw [Matrix.map_apply] at hst
    have hst2 := congrArg star hst
    rw [star_star] at hst2
    rw [hst2]
    split_ifs <;> simp [hnu_real]
  have hslash : slashHalf (fun w : ℍ ↦ H (w : ℂ) j) γ τ = nuTheta γ * H (τ : ℂ) j := by
    rw [hR j τ]
    simp only [mulVec, dotProduct, hR_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  refine ⟨hslash, ?_⟩
  have hsq_ne : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  unfold slashHalf at hslash
  have hmul := congrArg (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * ·) hslash
  dsimp only at hmul
  rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul] at hmul
  rw [hmul]; ring

/-! ### Row 12.3.5 (`nonvanishing_of_leading_term`) -/

/-- Clean counterpart of `nonvanishing_of_leading_term` (row `12.3.5`): drops redundant
`hΛ_cnt : Λ.Countable` (implied by `hΛ_ge`). -/
theorem nonvanishing_of_leading_term_clean (Λ : Set ℝ)
    (c : Λ → ℂ) (l₀ : Λ)
    (hΛ_ge : ∀ l : Λ, ∃ k : ℕ, (l : ℝ) = (l₀ : ℝ) + (k : ℝ))
    (hc0 : c l₀ ≠ 0)
    (hsum : Summable (fun l : Λ ↦ ‖c l‖ * Real.exp (-2 * π * (l : ℝ)))) :
    let u : ℍ → ℂ := fun τ ↦ ∑' l : Λ, c l * ee ((l : ℝ) * (τ : ℂ))
    (∀ τ : ℍ, 1 ≤ (τ : ℂ).im → Summable (fun l : Λ ↦ ‖c l * ee ((l : ℝ) * (τ : ℂ))‖)) ∧
    (∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ τ : ℍ, y₀ ≤ (τ : ℂ).im → u τ ≠ 0) ∧
    (∃ τ : ℍ, u τ ≠ 0) := by
  have hΛ_cnt : Λ.Countable := by
    have hinj : Function.Injective (fun l : Λ ↦ Classical.choose (hΛ_ge l)) := by
      intro x y hxy
      dsimp only at hxy
      apply Subtype.ext
      rw [Classical.choose_spec (hΛ_ge x), Classical.choose_spec (hΛ_ge y), hxy]
    exact Set.countable_coe_iff.mp hinj.countable
  exact nonvanishing_of_leading_term Λ hΛ_cnt c l₀ hΛ_ge hc0 hsum

/-! ### Row 12.8.1 (`Third.dilate2_principal`) -/

/-- Clean counterpart of `Third.dilate2_principal` (row `12.8.1`): drops unused
`hLpos : 0 < L`. -/
theorem Third.dilate2_principal_clean {L : ℕ} (hL4 : 4 ∣ L) (G : ℍ → ℂ)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ, slashHalf G γ τ = nuTheta γ * G τ) :
    let F : ℍ → ℂ := fun τ ↦ G (scaleUHP 2 (by norm_num) τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma (2 * L), ∀ τ : ℍ, slashHalf F γ τ = nuTheta γ * F τ := by
  by_cases hL : L = 0
  · subst hL
    intro F γ hγ τ
    rw [mul_zero, CongruenceSubgroup.Gamma_mem] at hγ
    have hγ1 : γ = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
      · exact hγ.1
      · exact hγ.2.1
      · exact hγ.2.2.1
      · exact hγ.2.2.2
    subst hγ1
    have hsq1 : sqrtBranch 1 = 1 :=
      MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp) (by ring)
    have hnu1 : nuTheta 1 = 1 := by
      have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
      have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
      simp [nuTheta, MockTheta.FifthOrderVector.Theta.epsD, MockTheta.FifthOrderVector.Theta.extJacobiSym, h10, h11]
    simp [slashHalf, hsq1, hnu1]
  · exact Third.dilate2_principal (Nat.pos_of_ne_zero hL) hL4 G hG

end MockTheta.ThirdSeventhVectors
