import Mathlib

/-!
# Mathlib name checks

No Part. This file only `#check`s names in the pinned Mathlib (`fc4f59e5…`, tag v4.36.0) that the
formalisation relies on or considered. It is not imported by `MockTheta.lean`; build it on its own
with `lake build MockTheta.Kernel.MathlibCheck`.

Every `#check` below elaborates, so each name exists in this Mathlib. Names that were probed and do
**not** exist are listed in the comment at the end; they are not `#check`ed, so that this file builds.

## Main declarations
None (only `#check` and `#synth` commands).

## Numbered statements
None; this file contains only `#check`s.
-/

open scoped MatrixGroups

/-! ## Upper half plane, square root, modular forms -/

#check UpperHalfPlane
#check UpperHalfPlane.coe
#check UpperHalfPlane.im
#check UpperHalfPlane.im_pos
#check UpperHalfPlane.mk
#check UpperHalfPlane.upperHalfPlaneSet   -- the set `ℍₒ ⊆ ℂ`
#check UpperHalfPlane.denom
#check UpperHalfPlane.num
#check UpperHalfPlane.modular_S_smul
#check UpperHalfPlane.modular_T_smul
#check UpperHalfPlane.qExpansion
#check Function.Periodic.qParam
#check Function.Periodic.cuspFunction

-- Square root: `Complex.sqrt a = a ^ (2⁻¹ : ℂ)` (principal branch, cut on `(-∞, 0]`).
-- There is no dedicated square root on `ℍ`; `sqrtUHP` has to be our own definition.
#check Complex.sqrt
#check Complex.cpow
#check Complex.cpow_def
#check Complex.cpow_mul
#check Complex.mul_cpow_ofReal_nonneg
#check Complex.cpow_ofNat_inv_pow   -- `(x ^ (n⁻¹)) ^ n = x`
#check Complex.log
#check Complex.arg
#check Complex.slitPlane
#check Complex.hasDerivAt_sqrt
#check Complex.differentiableOn_sqrt
#check Complex.continuousOn_sqrt

#check ModularForm
#check CuspForm
#check SlashInvariantForm
#check ModularFormClass
#check CuspFormClass
#check ModularFormClass.holo
#check SlashInvariantFormClass.slash_action_eq
#check ModularForm.slash_action_eq'_iff
#check SlashAction
#check ModularForm.mul
#check ModularForm.mcast
#check CongruenceSubgroup.Gamma
#check CongruenceSubgroup.Gamma0
#check CongruenceSubgroup.Gamma1
#check ModularGroup.S
#check ModularGroup.T
#check ModularGroup.exists_smul_mem_fd
-- Blueprint name `SL2Z_generators`: exists, but in namespace `SpecialLinearGroup`.
#check SpecialLinearGroup.SL2Z_generators

-- Dedekind eta (definition and non-vanishing only; no transformation laws in Mathlib).
#check ModularForm.eta
#check ModularForm.eta_q
#check ModularForm.eta_ne_zero
#check ModularForm.multipliable_one_sub_pow
#check ModularForm.logDeriv_eta_eq_E2

/-! ## Infinite products (`tprod`), q-Pochhammer -/

#check tprod
#check HasProd
#check Multipliable
#check Multipliable.hasProd
#check HasProd.tprod_eq
#check Multipliable.tprod_mul
#check tprod_one_add
#check multipliable_one_add_of_summable
#check multipliable_one_sub_of_summable
#check Complex.multipliable_one_add_of_summable
#check tprod_one_add_ne_zero_of_summable
#check MultipliableLocallyUniformlyOn
#check HasProdLocallyUniformlyOn
#check Finset.prod_range_succ
-- Only the classical (non-q) Pochhammer symbols exist:
#check ascPochhammer
#check descPochhammer

/-! ## Eisenstein series, `E₄` -/

#check eisensteinSeries
#check ModularForm.E          -- `{k : ℕ} → 3 ≤ k → ModularForm 𝒮ℒ k`
#check ModularForm.E₄         -- `ModularForm.E (k := 4)`
#check ModularForm.E₆
#check EisensteinSeries.E2
#check ModularForm.discriminant
#check ModularForm.E₄_qExpansion_coeff_one
#check ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq

/-! ## Jacobi theta -/

#check jacobiTheta
#check jacobiTheta₂
#check jacobiTheta₂_term
#check hasSum_jacobiTheta₂_term
#check jacobiTheta_eq_jacobiTheta₂
#check jacobiTheta_eq_tsum_nat
#check jacobiTheta_S_smul
#check jacobiTheta_T_sq_smul
#check jacobiTheta_two_add
#check jacobiTheta₂_functional_equation
#check jacobiTheta₂_add_left
#check jacobiTheta₂_add_right
#check jacobiTheta₂_neg_left
#check differentiableAt_jacobiTheta
#check differentiableAt_jacobiTheta₂_fst
#check differentiableAt_jacobiTheta₂_snd

/-! ## termwise differentiation of `tsum` -/

-- `hasDerivAt_tsum` needs a summable bound on the derivatives at every point of the whole space;
-- on `ℍ` use the `_of_isPreconnected` version or the complex Weierstrass lemmas below.
#check hasDerivAt_tsum
#check hasDerivAt_tsum_of_isPreconnected
#check hasFDerivAt_tsum
#check hasFDerivAt_tsum_of_isPreconnected
#check differentiable_tsum
#check differentiable_tsum'
#check deriv_tsum
#check deriv_tsum_apply
#check derivWithin_tsum
#check iteratedDerivWithin_tsum
#check Complex.differentiableOn_tsum_of_summable_norm
#check Complex.hasSum_deriv_of_summable_norm
#check TendstoLocallyUniformlyOn.deriv
#check TendstoLocallyUniformlyOn.differentiableOn

/-! ## Jacobi symbol, quadratic reciprocity -/

#check jacobiSym
#check jacobiSym.mul_left
#check jacobiSym.mul_right
#check jacobiSym.mod_left
#check jacobiSym.mod_right
#check jacobiSym.at_neg_one
#check jacobiSym.at_two
#check jacobiSym.at_neg_two
#check jacobiSym.quadratic_reciprocity
#check jacobiSym.quadratic_reciprocity'
#check jacobiSym.quadratic_reciprocity_one_mod_four
#check jacobiSym.quadratic_reciprocity_three_mod_four
#check jacobiSym.quadratic_reciprocity_if
#check jacobiSym.legendreSym.to_jacobiSym   -- declared inside `namespace jacobiSym`
#check legendreSym.quadratic_reciprocity

/-! ## Cauchy's theorem on a rectangle -/

-- Only the "integral = 0" forms exist for rectangles; there is no rectangle residue
-- (`∮ dw/(w-p) = 2πi`) or principal-value lemma. Circle versions exist.
#check Complex.integral_boundary_rect_eq_zero_of_differentiableOn
#check Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
#check Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
#check Complex.integral_boundary_rect_of_differentiableOn_real
#check Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable

/-! ## Gaussian integral, Fourier transform of a Gaussian, Poisson summation -/

#check integral_gaussian              -- root namespace, not `Real.`
#check integral_gaussian_complex
#check integral_gaussian_Ioi
#check integral_gaussian_complex_Ioi
#check fourierIntegral_gaussian
#check fourier_gaussian_pi
#check fourier_gaussian_pi'
#check fourier_gaussian_innerProductSpace
#check Real.tsum_eq_tsum_fourier
#check Real.tsum_eq_tsum_fourier_of_rpow_decay
#check Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
#check SchwartzMap.tsum_eq_tsum_fourier
#check Complex.tsum_exp_neg_quadratic
#check Complex.tsum_exp_neg_mul_int_sq
#check Real.tsum_exp_neg_mul_int_sq

/-! ## `SL(2, ℤ)` generators -/

-- Statement: `Subgroup.closure {ModularGroup.S, ModularGroup.T} = ⊤` in `SL(2, ℤ)`,
-- with `S = !![0, -1; 1, 0]` and `T = !![1, 1; 0, 1]`.
#check SpecialLinearGroup.SL2Z_generators
#check ModularGroup.coe_S
#check ModularGroup.coe_T

/-! ## `E₄` normalisation (input (M1))

`ModularForm.E hk = (1/2) • eisensteinSeriesMF hk 0`, and `eisensteinSeries` (level 1, `a = 0`)
is `∑' v : gammaSet 1 1 0, (v 0 * z + v 1) ^ (-k)`, i.e. the sum over coprime `(c, d)`.
So `E₄ z = (1/2) ∑_{gcd(c,d)=1} (c z + d)⁻⁴`, which is exactly the formula in M1.
Equivalently, `E₄ z = (2 ζ(4))⁻¹ ∑'_{(m,n) ≠ 0} (m z + n)⁻⁴`.
The q-expansion has constant term `1` and coefficient `240` at `q`. -/

#check eisensteinSeries
#check EisensteinSeries.gammaSet
#check EisensteinSeries.eisSummand
#check EisensteinSeries.eisensteinSeriesSIF
#check ModularForm.eisensteinSeriesMF
#check EisensteinSeries.E_qExpansion_coeff
#check EisensteinSeries.E_qExpansion_coeff_zero
#check EisensteinSeries.q_expansion_riemannZeta
#check tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries
#check EisensteinSeries.summable_norm_eisSummand
#check EisensteinSeries.eisensteinSeries_tendstoLocallyUniformlyOn
#check EisensteinSeries.eisensteinSeriesSIF_mdifferentiable
#check ModularFormClass.holo
#check UpperHalfPlane.mdifferentiable_iff
#check SlashInvariantForm.slash_action_eqn'
#check SlashInvariantForm.slash_action_eqn''
#check SlashInvariantForm.slash_action_eqn_SL''
#synth Subgroup.HasDetOne 𝒮ℒ

/-! ## Probed and missing in this Mathlib

* Square root / modular forms:
  `Complex.sqrt_sq`, `Complex.sq_sqrt`, `ModularForm.slash`,
  `SL2Z_generators` (root namespace), `Matrix.SpecialLinearGroup.SL2Z_generators`,
  `ModularGroup.SL2Z_generated_by_S_and_T` (blueprint name),
  `ModularForm.eta_S_smul`, `ModularForm.eta_T_smul`, `ModularForm.eta_comp_S`
  (no eta transformation law), `qExpansion` / `ModularFormClass.qExpansion`
  (it is `UpperHalfPlane.qExpansion`), `UpperHalfPlane.sqrt`.
* Products: `qPochhammer`, `QPochhammer`, `Polynomial.qPochhammer`,
  `qPochhammer_neg_index` (no q-Pochhammer anywhere), `tprod_mul`
  (it is `Multipliable.tprod_mul`), `tprod_eq_zero_iff`.
* Eisenstein: `EisensteinSeries.E`, `EisensteinSeries.E₄`, `EisensteinSeries.E₆`
  (they live in `ModularForm`), `ModularForm.E4` / `EisensteinSeries.E4` (ASCII spelling;
  it is `ModularForm.E₄`), `ModularForm.E2` (it is `EisensteinSeries.E2`),
  `EisensteinSeries.eisensteinSeries_MF`, `EisensteinSeries.eisensteinSeries_SIF`,
  `EisensteinSeries.eisensteinSeries_MDifferentiable`.
* Wrong guesses (the real name is in brackets): `Real.integral_gaussian`
  (`integral_gaussian`), `Complex.integral_gaussian` (`integral_gaussian_complex`),
  `Real.fourierIntegral_gaussian` (`fourierIntegral_gaussian`),
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on` (`…_differentiableOn`),
  `jacobiSym.quadraticReciprocity` (`jacobiSym.quadratic_reciprocity`),
  `ModularGroup.SL2Z_generators` (`SpecialLinearGroup.SL2Z_generators`),
  `Complex.hasDerivAt_tsum` (`hasDerivAt_tsum`), `legendreSym.to_jacobiSym`
  (`jacobiSym.legendreSym.to_jacobiSym`), `EisensteinSeries.tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`
  (root namespace), `eisensteinSeriesMF` (`ModularForm.eisensteinSeriesMF`).
  Really missing: a rectangle residue / principal-value lemma for `∮ dw/(w-p)`.
* Theta: `differentiableAt_jacobiTheta₂` (use `_fst` / `_snd`),
  `differentiable_jacobiTheta`, and no Jacobi triple product
  (`jacobiTheta₂_eq_tprod`, `jacobi_triple_product`, `jacobiTripleProduct`,
  `JacobiTheta.tripleProduct` all missing).
-/
