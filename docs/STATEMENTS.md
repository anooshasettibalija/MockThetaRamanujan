# Numbered statements and their Lean declarations

Every numbered statement (definition, lemma, proposition, theorem, corollary) of the blueprint
that is formalized, with the Lean declarations that state it. Statement numbers are those of
the blueprint (chapter, section, counter); the Lean docstrings cite them as "Row x.y.z".
`closed` means: proved in Lean without `sorry`, with only the standard axioms, and the statement
checked against the blueprint by AI models (see [`VERIFICATION.md`](VERIFICATION.md)); the
remaining differences are listed in [`KNOWN_DIFFERENCES.md`](KNOWN_DIFFERENCES.md).
Where a statement of one chapter restates a statement of another, it cites the declaration
made in the chapter where the statement is proved. Row 7.2.4 uses Mathlib's congruence subgroups.
Counterpart declarations (stronger or guard-free versions) are listed in `KNOWN_DIFFERENCES.md`,
not here.

## Chapter 2. Lerch sums, Appell–Lerch series and the Mordell integral

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 2.1.1 | `MockTheta.LerchSums.UpperHalfPlane`, `MockTheta.LerchSums.coordA`, `MockTheta.LerchSums.coordB`, `MockTheta.LerchSums.eq_coordA_mul_sub_coordB` | closed |
| 2.1.2 | `MockTheta.LerchSums.sqrtBranch` | closed |
| 2.1.3 | `MockTheta.LerchSums.eta`, `MockTheta.LerchSums.eta_multipliable`, `MockTheta.LerchSums.eta_multipliableLocallyUniformlyOn`, `MockTheta.LerchSums.eta_differentiableOn`, `MockTheta.LerchSums.eta_ne_zero`, `MockTheta.LerchSums.eta_eq_modularForm_eta` | closed |
| 2.1.4 | `MockTheta.LerchSums.etaMultiplier` | closed |
| 2.2.1 | `MockTheta.LerchSums.mordellH`, `MockTheta.LerchSums.mordellIntegrand` | closed |
| 2.2.2 | `MockTheta.LerchSums.mordellH_integrable`, `MockTheta.LerchSums.mordellH_differentiable_z`, `MockTheta.LerchSums.mordellH_differentiableOn_tau` | closed |
| 2.2.3 | `MockTheta.LerchSums.gaussian_shifted` | closed |
| 2.2.4 | `MockTheta.LerchSums.cosh_pi_zeros`, `MockTheta.LerchSums.cosh_pi_zeros_simple`, `MockTheta.LerchSums.deriv_cosh_pi_at_half_I` | closed |
| 2.2.5 | `MockTheta.LerchSums.residue_mordell_integrand`, `MockTheta.LerchSums.two_pi_I_mul_residue_mordell` | closed |
| 2.2.6 | `MockTheta.LerchSums.rect_integral_inv_sub`, `MockTheta.LerchSums.rect_integral_inv_sub_pv`, `MockTheta.LerchSums.rect_integral_inv_sub_interior` | closed |
| 2.2.7 | `MockTheta.LerchSums.rect_residue_simple_poles`, `MockTheta.LerchSums.rect_residue_simple_poles_interior`, `MockTheta.LerchSums.hasSimplePoleResidue_div` | closed |
| 2.2.9 | `MockTheta.LerchSums.mordellH_add_one` | closed |
| 2.2.10 | `MockTheta.LerchSums.mordellH_add_tau` | closed |
| 2.2.11 | `MockTheta.LerchSums.mordellH_unique`, `MockTheta.LerchSums.MordellE1`, `MockTheta.LerchSums.MordellE2` | closed |
| 2.2.12 | `MockTheta.LerchSums.mordellH_even` | closed |
| 2.2.13 | `MockTheta.LerchSums.fourierPlus` | closed |
| 2.2.14 | `MockTheta.LerchSums.integrable_sech_pi`, `MockTheta.LerchSums.fourier_sech` | closed |
| 2.2.15 | `MockTheta.LerchSums.integrable_gaussian`, `MockTheta.LerchSums.fourier_gaussian` | closed |
| 2.2.16 | `MockTheta.LerchSums.mordellH_S` | closed |
| 2.2.18 | `MockTheta.LerchSums.mordellH_S_viaUnique`, `MockTheta.LerchSums.mordellHS` | closed |
| 2.3.1 | `MockTheta.LerchSums.jacobiTheta`, `MockTheta.LerchSums.jacobiThetaTerm` | closed |
| 2.3.2 | `MockTheta.LerchSums.jacobiTheta_summable`, `MockTheta.LerchSums.jacobiTheta_tendstoUniformlyOn`, `MockTheta.LerchSums.jacobiTheta_differentiable_z`, `MockTheta.LerchSums.jacobiTheta_differentiableOn_tau`, `MockTheta.LerchSums.jacobiTheta_continuousOn` | closed |
| 2.3.3 | `MockTheta.LerchSums.quasiPeriodic_fourier_rigidity`, `MockTheta.LerchSums.quasiPeriodic_eq_zero_of_fourierCoeff`, `MockTheta.LerchSums.quasiPeriodic_fourierCoeff_rec`, `MockTheta.LerchSums.quasiPeriodicSpace_eq_zero_of_fourierCoeff`, `MockTheta.LerchSums.quasiPeriodicSpace_finrank_le`, `MockTheta.LerchSums.quasiPeriodicSpace_one_eq_smul` | closed |
| 2.3.4 | `MockTheta.LerchSums.jacobiTheta_add_one`, `MockTheta.LerchSums.jacobiTheta_add_tau`, `MockTheta.LerchSums.jacobiTheta_unique`, `MockTheta.LerchSums.jacobiTheta_neg`, `MockTheta.LerchSums.jacobiTheta_eq_zero_iff`, `MockTheta.LerchSums.jacobiTheta_zero_simple`, `MockTheta.LerchSums.jacobiTheta_tau_add_one`, `MockTheta.LerchSums.jacobiTheta_S`, `MockTheta.LerchSums.jacobiTheta_triple_product`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_tau_add_one`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_S`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_eq_eta_cube` | closed |
| 2.3.5 | `MockTheta.LerchSums.tprod_one_add_eq_zero_iff`, `MockTheta.LerchSums.multipliableLocallyUniformlyOn_one_add`, `MockTheta.LerchSums.differentiableOn_tprod_one_add`, `MockTheta.LerchSums.tprod_one_add_simple_zero` | closed |
| 2.3.6 | `MockTheta.LerchSums.eta_T_and_S` | closed |
| 2.4.1 | `MockTheta.LerchSums.lerchTerm`, `MockTheta.LerchSums.lerchSeries`, `MockTheta.LerchSums.lerchSeriesExcept`, `MockTheta.LerchSums.lerchDomain`, `MockTheta.LerchSums.lerchDomainExcept`, `MockTheta.LerchSums.lerchSeries_summable`, `MockTheta.LerchSums.lerchSeries_tendstoLocallyUniformlyOn`, `MockTheta.LerchSums.lerchSeries_continuousOn`, `MockTheta.LerchSums.lerchSeries_differentiableOn_u`, `MockTheta.LerchSums.lerchSeries_differentiable_v`, `MockTheta.LerchSums.lerchSeries_differentiableOn_diag`, `MockTheta.LerchSums.lerchSeriesExcept_summable`, `MockTheta.LerchSums.lerchSeriesExcept_tendstoLocallyUniformlyOn`, `MockTheta.LerchSums.lerchDomain_subset_except`, `MockTheta.LerchSums.lerchSeriesExcept_continuousOn`, `MockTheta.LerchSums.lerchSeriesExcept_differentiableOn_u`, `MockTheta.LerchSums.lerchSeriesExcept_differentiable_v`, `MockTheta.LerchSums.lerchSeriesExcept_differentiableOn_diag`, `MockTheta.LerchSums.lerchSeries_eq_term_add_except`, `MockTheta.LerchSums.lerchTerm_simple_pole` | closed |
| 2.4.2 | `MockTheta.LerchSums.lerchMu` | closed |
| 2.4.3 | `MockTheta.LerchSums.theta_eq_altSum` | closed |
| 2.4.4 | `MockTheta.LerchSums.lerchMu_add_one_left`, `MockTheta.LerchSums.lerchMu_add_one_right`, `MockTheta.LerchSums.lerchMu_add_tau_left`, `MockTheta.LerchSums.lerchMu_add_tau_add_tau`, `MockTheta.LerchSums.lerchMu_neg_neg`, `MockTheta.LerchSums.lerchMu_meromorphicOn`, `MockTheta.LerchSums.lerchMu_differentiableOn_u`, `MockTheta.LerchSums.lerchMu_simple_pole`, `MockTheta.LerchSums.lerchMu_residue_zero`, `MockTheta.LerchSums.lerchMu_continuousOn`, `MockTheta.LerchSums.lerchMu_differentiableOn_v`, `MockTheta.LerchSums.lerchMu_differentiableOn_diag`, `MockTheta.LerchSums.lerchMu_add_add_sub`, `MockTheta.LerchSums.lerchMu_symm` | closed |
| 2.4.5 | `MockTheta.LerchSums.lerchMu_tau_add_one`, `MockTheta.LerchSums.lerchMu_S` | closed |
| 2.5.1 | `MockTheta.LerchSums.errE` | closed |
| 2.5.2 | `MockTheta.LerchSums.errE_differentiable`, `MockTheta.LerchSums.errE_neg`, `MockTheta.LerchSums.errE_eq_tsum`, `MockTheta.LerchSums.deriv_errE`, `MockTheta.LerchSums.errE_tendsto_atTop`, `MockTheta.LerchSums.errE_tendsto_atBot` | closed |
| 2.5.3 | `MockTheta.LerchSums.betaFn` | closed |
| 2.5.4 | `MockTheta.LerchSums.errE_eq_sgn_beta`, `MockTheta.LerchSums.betaFn_nonneg`, `MockTheta.LerchSums.betaFn_le_exp`, `MockTheta.LerchSums.betaFn_zero` | closed |
| 2.5.5 | `MockTheta.LerchSums.correctionR`, `MockTheta.LerchSums.correctionRTerm` | closed |
| 2.5.7 | `MockTheta.LerchSums.correctionR_summable`, `MockTheta.LerchSums.correctionR_tendstoUniformlyOn`, `MockTheta.LerchSums.correctionR_contDiffOn`, `MockTheta.LerchSums.wirtingerUBar_correctionR`, `MockTheta.LerchSums.wirtingerUBar_correctionR_tau` | closed |
| 2.5.8 | `MockTheta.LerchSums.correctionR_add_one`, `MockTheta.LerchSums.correctionR_add_tau`, `MockTheta.LerchSums.correctionR_neg` | closed |
| 2.5.9 | `MockTheta.LerchSums.correctionR_tau_add_one`, `MockTheta.LerchSums.correctionR_S` | closed |
| 2.6.1 | `MockTheta.LerchSums.muTilde` | closed |
| 2.6.2 | `MockTheta.LerchSums.sqrtUHP_cocycle_sign` | closed |
| 2.6.3 | `MockTheta.LerchSums.jacobiTheta_modular_multiplier` | closed |
| 2.6.4 | `MockTheta.LerchSums.etaMultiplier_const`, `MockTheta.LerchSums.etaMultiplier_pow_24` | closed |
| 2.6.5 | `MockTheta.LerchSums.muTilde_add_lattice`, `MockTheta.LerchSums.muTilde_SL2Z`, `MockTheta.LerchSums.muTilde_neg_neg`, `MockTheta.LerchSums.muTilde_symm`, `MockTheta.LerchSums.muTilde_add_add_sub`, `MockTheta.LerchSums.muTilde_contDiffOn_u`, `MockTheta.LerchSums.muTilde_norm_tendsto_atTop`, `MockTheta.LerchSums.muTilde_residue_zero` | closed |
| 2.7.1 | `MockTheta.LerchSums.unaryTheta` | closed |
| 2.7.2 | `MockTheta.LerchSums.unaryTheta_add_one_left`, `MockTheta.LerchSums.unaryTheta_add_one_right`, `MockTheta.LerchSums.unaryTheta_neg_neg`, `MockTheta.LerchSums.unaryTheta_tau_add_one`, `MockTheta.LerchSums.unaryTheta_S` | closed |
| 2.7.3 | `MockTheta.LerchSums.correctionR_eq_periodIntegral` | closed |
| 2.7.5 | `MockTheta.LerchSums.gaussian_over_linear` | closed |
| 2.7.6 | `MockTheta.LerchSums.mittagLeffler_squares` | closed |
| 2.7.7 | `MockTheta.LerchSums.hyperbolic_partialFractions` | closed |
| 2.7.8 | `MockTheta.LerchSums.hyperbolic_three_expansions` | closed |
| 2.7.9 | `MockTheta.LerchSums.unaryTheta_cusp_bound` | closed |
| 2.8.1 | `MockTheta.LerchSums.Rab` | closed |
| 2.8.2 | `MockTheta.LerchSums.casimirHalf` | closed |
| 2.8.3 | `MockTheta.LerchSums.casimirHalf_factored` | closed |
| 2.8.4 | `MockTheta.LerchSums.Rab_eq_correctionR`, `MockTheta.LerchSums.Rab_eq_periodIntegral`, `MockTheta.LerchSums.Rab_bounded_at_cusp`, `MockTheta.LerchSums.Rab_tendsto_at_cusp`, `MockTheta.LerchSums.wirtingerUBar_Rab`, `MockTheta.LerchSums.Rab_casimir_eigen` | closed |

## Chapter 3. The third order mock theta functions

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 3.1.1 | `MockTheta.ThirdOrder.IsMockTheta` | closed |
| 3.1.3 | `MockTheta.BaileyChain.qPochhammer`, `MockTheta.BaileyChain.qPochhammerInf` | closed |
| 3.1.4 | `MockTheta.ThirdOrder.ThirdOrderName`, `MockTheta.ThirdOrder.thirdOrderTerm`, `MockTheta.ThirdOrder.thirdOrder`, `MockTheta.ThirdOrder.thirdOrder_summable` | closed |
| 3.2.1 | `MockTheta.ThirdOrder.f_eq_appellLerch` | closed |
| 3.2.2 | `MockTheta.ThirdOrder.pentagonal`, `MockTheta.ThirdOrder.jacobiTheta_at_sigma_three_sigma` | closed |
| 3.2.3 | `MockTheta.ThirdOrder.appellForms_linked`, `MockTheta.ThirdOrder.appellATerm`, `MockTheta.ThirdOrder.appellBTerm` | closed |
| 3.2.4 | `MockTheta.ThirdOrder.appell_AB_equiv` | closed |
| 3.2.5 | `MockTheta.ThirdOrder.watson_master` | closed |
| 3.2.6 | `MockTheta.ThirdOrder.bailey_sum_limit` | closed |
| 3.2.7 | `MockTheta.ThirdOrder.baileyPair_watson` | closed |
| 3.2.10 | `MockTheta.ThirdOrder.g3`, `MockTheta.ThirdOrder.g3Term`, `MockTheta.ThirdOrder.g3_summable` | closed |
| 3.2.11 | `MockTheta.ThirdOrder.g3_omega_f` | closed |
| 3.2.12 | `MockTheta.ThirdOrder.baileyPair_g3` | closed |
| 3.2.13 | `MockTheta.ThirdOrder.g3_series_eq_appellLerch`, `MockTheta.ThirdOrder.g3Series` | closed |
| 3.2.15 | `MockTheta.ThirdOrder.appell_partialFraction` | closed |
| 3.2.16 | `MockTheta.ThirdOrder.g3_cube_split`, `MockTheta.ThirdOrder.cubeSplitTerm` | closed |
| 3.2.17 | `MockTheta.ThirdOrder.g3_eq_mu` | closed |
| 3.2.18 | `MockTheta.ThirdOrder.lerchMu_shift`, `MockTheta.ThirdOrder.lerchShiftEps`, `MockTheta.ThirdOrder.lerchShiftTheta` | closed |
| 3.2.19 | `MockTheta.ThirdOrder.g3_collapse_to_mu` | closed |
| 3.3.1 | `MockTheta.ThirdOrder.watson_f_omega`, `MockTheta.ThirdOrder.watsonJ1`, `MockTheta.ThirdOrder.watsonJ1Integrand` | closed |
| 3.4.1 | `MockTheta.ThirdOrder.thirdOrderVector` | closed |
| 3.4.2 | `MockTheta.ThirdOrder.jIntegrals`, `MockTheta.ThirdOrder.jIntegrand`, `MockTheta.ThirdOrder.jIntegrals_integrable` | closed |
| 3.4.3 | `MockTheta.ThirdOrder.defectVector` | closed |
| 3.4.4 | `MockTheta.ThirdOrder.thirdOrderVector_transform`, `MockTheta.ThirdOrder.thirdOrderT` | closed |
| 3.5.1 | `MockTheta.ThirdOrder.thirdOrderTheta` | closed |
| 3.5.2 | `MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta`, `MockTheta.ThirdOrder.Theta` | closed |
| 3.5.3 | `MockTheta.ThirdOrder.unaryTheta_div_three` | closed |
| 3.5.4 | `MockTheta.ThirdOrder.Theta_symmetries` | closed |
| 3.5.5 | `MockTheta.ThirdOrder.thirdOrderTheta_transform`, `MockTheta.ThirdOrder.thirdOrderThetaT`, `MockTheta.ThirdOrder.thirdOrderS` | closed |
| 3.6.1 | `MockTheta.LerchSums.gaussian_over_linear` | closed |
| 3.6.2 | `MockTheta.LerchSums.hyperbolic_three_expansions`, `MockTheta.LerchSums.hyperbolic_three_expansions_cosh`, `MockTheta.LerchSums.hyperbolic_three_expansions_sinh` | closed |
| 3.6.3 | `MockTheta.ThirdOrder.sqrt_neg_inv_identity` | closed |
| 3.6.4 | `MockTheta.ThirdOrder.defect_eq_periodIntegral` | closed |
| 3.7.1 | `MockTheta.ThirdOrder.thirdOrderEichler`, `MockTheta.ThirdOrder.thirdOrderThetaTilde`, `MockTheta.ThirdOrder.thirdOrderEichler_integrable` | closed |
| 3.7.2 | `MockTheta.ThirdOrder.eichlerIntegrand_primitive_limits` | closed |
| 3.7.3 | `MockTheta.ThirdOrder.thirdOrderEichler_transform` | closed |
| 3.7.4 | `MockTheta.ThirdOrder.thirdOrderVector_S_components` | closed |
| 3.8.1 | `MockTheta.ThirdOrder.thirdOrderEichler_smooth`, `MockTheta.ThirdOrder.thirdOrderEichler_dbar` | closed |
| 3.8.2 | `MockTheta.ThirdOrder.thirdOrder_completion`, `MockTheta.ThirdOrder.thirdOrderCompletion` | closed |
| 3.8.3 | `MockTheta.ThirdOrder.thirdOrder_shadow`, `MockTheta.ThirdOrder.xiHalf` | closed |
| 3.8.4 | `MockTheta.ThirdOrder.thirdOrderEichler_bounded` | closed |
| 3.9.1 | `MockTheta.ThirdOrder.thirdOrder_mu_representations_derived`, `MockTheta.ThirdOrder.muDictAlpha`, `MockTheta.ThirdOrder.muDictSigma`, `MockTheta.ThirdOrder.muDictTheta`, `MockTheta.ThirdOrder.muDictB` | closed |
| 3.9.2 | `MockTheta.ThirdOrder.thirdOrder_g3_forms` | closed |

## Chapter 4. Indefinite theta series

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 4.1.1 | `MockTheta.IndefiniteTheta.IndefForm` | closed |
| 4.1.2 | `MockTheta.IndefiniteTheta.perp_posdef` | closed |
| 4.1.3 | `MockTheta.IndefiniteTheta.negCone_twoComponents` | closed |
| 4.1.4 | `MockTheta.IndefiniteTheta.coneCQ` | closed |
| 4.1.5 | `MockTheta.IndefiniteTheta.cusp_pairing_neg` | closed |
| 4.2.1 | `MockTheta.IndefiniteTheta.indefWeight` | closed |
| 4.2.2 | `MockTheta.IndefiniteTheta.indefTheta` | closed |
| 4.2.5 | `MockTheta.IndefiniteTheta.indefWeight_decomp` | closed |
| 4.3.1 | `MockTheta.IndefiniteTheta.Qc_posdef` | closed |
| 4.3.2 | `MockTheta.IndefiniteTheta.Qplus_posdef` | closed |
| 4.3.3 | `MockTheta.IndefiniteTheta.closure_pair` | closed |
| 4.3.4 | `MockTheta.IndefiniteTheta.lattice_sum_exp_linear` | closed |
| 4.3.5 | `MockTheta.IndefiniteTheta.indefWeight_bound` | closed |
| 4.3.6 | `MockTheta.IndefiniteTheta.indefTheta_summable` | closed |
| 4.4.1 | `MockTheta.IndefiniteTheta.indefThetaZ_cocycle`, `MockTheta.IndefiniteTheta.indefThetaZ_elliptic`, `MockTheta.IndefiniteTheta.indefThetaZ_neg`, `MockTheta.IndefiniteTheta.indefThetaZ_continuousOn_cones`, `MockTheta.IndefiniteTheta.indefThetaZ_boundary`, `MockTheta.IndefiniteTheta.indefThetaZ_T` | closed |
| 4.4.2 | `MockTheta.IndefiniteTheta.gaussian_fourier_rdim` | closed |
| 4.4.3 | `MockTheta.IndefiniteTheta.gaussian_fourier_complex_matrix` | closed |
| 4.4.4 | `MockTheta.IndefiniteTheta.poisson_summation_rdim` | closed |
| 4.4.5 | `MockTheta.IndefiniteTheta.indefWeight_fourier` | closed |
| 4.4.6 | `MockTheta.IndefiniteTheta.indefTheta_Slaw` | closed |
| 4.5.1 | `MockTheta.IndefiniteTheta.indefTheta_ab_add_int`, `MockTheta.IndefiniteTheta.indefTheta_ab_add_dual`, `MockTheta.IndefiniteTheta.indefTheta_ab_neg`, `MockTheta.IndefiniteTheta.indefTheta_ab_T`, `MockTheta.IndefiniteTheta.indefTheta_ab_S` | closed |
| 4.6.1 | `MockTheta.IndefiniteTheta.OAplus` | closed |
| 4.6.2 | `MockTheta.IndefiniteTheta.indefTheta_OA` | closed |
| 4.6.3 | `MockTheta.IndefiniteTheta.indefTheta_ab_OA` | closed |

## Chapter 5. The seventh order mock theta functions

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 5.1.1 | `MockTheta.SeventhOrder.F0`, `MockTheta.SeventhOrder.F1`, `MockTheta.SeventhOrder.F2`, `MockTheta.SeventhOrder.zeta` | closed |
| 5.1.2 | `MockTheta.SeventhOrder.F_eulerian` | closed |
| 5.2.1 | `MockTheta.BaileyChain.BaileyPair` | closed |
| 5.2.2 | `MockTheta.SeventhOrder.euler_expansions` | closed |
| 5.2.4 | `MockTheta.SeventhOrder.cauchy_durfee` | closed |
| 5.2.6 | `MockTheta.SeventhOrder.bailey_limit` | closed |
| 5.2.7 | `MockTheta.SeventhOrder.Tpoly`, `MockTheta.SeventhOrder.Tpoly'` | closed |
| 5.2.8 | `MockTheta.SeventhOrder.alpha0`, `MockTheta.SeventhOrder.alpha1`, `MockTheta.SeventhOrder.alpha2` | closed |
| 5.2.9 | `MockTheta.SeventhOrder.baileyPair_F0`, `MockTheta.SeventhOrder.baileyPair_F1`, `MockTheta.SeventhOrder.baileyPair_F2` | closed |
| 5.3.1 | `MockTheta.SeventhOrder.qinf_F_single` | closed |
| 5.3.2 | `MockTheta.SeventhOrder.heckeSum` | closed |
| 5.3.3 | `MockTheta.SeventhOrder.cone_reindex` | closed |
| 5.3.4 | `MockTheta.SeventhOrder.hecke_F0` | closed |
| 5.4.1 | `MockTheta.SeventhOrder.A7` | closed |
| 5.4.2 | `MockTheta.SeventhOrder.A7_facts` | closed |
| 5.4.3 | `MockTheta.SeventhOrder.vth7` | closed |
| 5.4.4 | `MockTheta.SeventhOrder.vth7_exponents` | closed |
| 5.4.5 | `MockTheta.SeventhOrder.vth7_signpart` | closed |
| 5.5.1 | `MockTheta.SeventhOrder.betaSum_reduce` | closed |
| 5.6.1 | `MockTheta.SeventhOrder.P0_c1` | closed |
| 5.6.2 | `MockTheta.SeventhOrder.innerTheta` | closed |
| 5.6.3 | `MockTheta.SeventhOrder.betaSum_c1` | closed |
| 5.6.4 | `MockTheta.SeventhOrder.sigma_swap` | closed |
| 5.6.5 | `MockTheta.SeventhOrder.vth7_completion` | closed |
| 5.7.1 | `MockTheta.SeventhOrder.F7` | closed |
| 5.7.2 | `MockTheta.SeventhOrder.g7_normalisation` | closed |
| 5.7.3 | `MockTheta.SeventhOrder.F7_eq_H7_add_G7` | closed |
| 5.7.4 | `MockTheta.SeventhOrder.vth7_T` | closed |
| 5.7.6 | `MockTheta.SeventhOrder.vth7_basis` | closed |
| 5.7.7 | `MockTheta.SeventhOrder.M7` | closed |
| 5.7.8 | `MockTheta.SeventhOrder.M7_sq` | closed |
| 5.7.9 | `MockTheta.SeventhOrder.vth7_S` | closed |
| 5.7.10 | `MockTheta.SeventhOrder.H7_modular` | closed |
| 5.8.1 | `MockTheta.SeventhOrder.Rab_scaled_period` | closed |
| 5.8.2 | `MockTheta.SeventhOrder.g7_decay` | closed |
| 5.8.3 | `MockTheta.SeventhOrder.G7_period` | closed |
| 5.8.4 | `MockTheta.SeventhOrder.G7_dbar` | closed |
| 5.8.5 | `MockTheta.SeventhOrder.g7_S` | closed |
| 5.8.6 | `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive` | closed |
| 5.8.8 | `MockTheta.SeventhOrder.F7_nonmodularity` | closed |

## Chapter 6. The fifth order mock theta functions

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 6.1.4 | `MockTheta.FifthOrder.Fifth.hasSum`, `MockTheta.FifthOrder.Fifth.analyticAt` | closed |
| 6.2.3 | `MockTheta.BaileyChain.euler_one`, `MockTheta.BaileyChain.euler_two` | closed |
| 6.2.4 | `MockTheta.FifthOrder.Bailey.cauchy_durfee` | closed |
| 6.2.5 | `MockTheta.FifthOrder.Bailey.limiting_lemma` | closed |
| 6.2.6 | `MockTheta.FifthOrder.Bailey.finite_form` | closed |
| 6.3.1 | `MockTheta.FifthOrder.Fifth.cone_summable` | closed |
| 6.3.6 | `MockTheta.FifthOrder.Fifth.hecke_psi0`, `MockTheta.FifthOrder.Fifth.hecke_psi1`, `MockTheta.FifthOrder.Fifth.hecke_phi0`, `MockTheta.FifthOrder.Fifth.hecke_phi1` | closed |
| 6.3.7 | `MockTheta.FifthOrder.Fifth.cone_psi0`, `MockTheta.FifthOrder.Fifth.cone_psi1`, `MockTheta.FifthOrder.Fifth.cone_phi0`, `MockTheta.FifthOrder.Fifth.cone_phi1` | closed |
| 6.4.5 | `MockTheta.FifthOrder.Fifth.ThetaSgn_summable` | closed |
| 6.4.7 | `MockTheta.FifthOrder.Fifth.ThetaSgn`, `MockTheta.FifthOrder.Fifth.vth5`, `MockTheta.FifthOrder.Fifth.cone_indicator` | closed |
| 6.4.8 | `MockTheta.FifthOrder.Fifth.lemma48` | closed |
| 6.4.9 | `MockTheta.FifthOrder.Fifth.eta_quotients` | closed |
| 6.4.10 | `MockTheta.FifthOrder.Fifth.lemma411` | closed |
| 6.5.1 | `MockTheta.SeventhOrder.betaSum_reduce` | closed |
| 6.6.1 | `MockTheta.FifthOrder.Psi`, `MockTheta.FifthOrder.Psi2`, `MockTheta.FifthOrder.Phi2` | closed |
| 6.6.2 | `MockTheta.FifthOrder.Psi_even` | closed |
| 6.6.4 | `MockTheta.FifthOrder.Fifth.inner_theta` | closed |
| 6.6.5 | `MockTheta.FifthOrder.Psi2_eval`, `MockTheta.FifthOrder.Phi2_eval` | closed |
| 6.6.7 | `MockTheta.FifthOrder.R_periodic` | closed |
| 6.6.8 | `MockTheta.FifthOrder.Fifth.kappa_table` | closed |
| 6.6.11 | `MockTheta.FifthOrder.Fifth.phase_ledger` | closed |
| 6.6.12 | `MockTheta.FifthOrder.Fifth.F51_eq`, `MockTheta.FifthOrder.Fifth.F52_eq` | closed |
| 6.7.1 | `MockTheta.FifthOrder.Fifth.b_shift` | closed |
| 6.7.2 | `MockTheta.FifthOrder.Fifth.T_rule` | closed |
| 6.7.3 | `MockTheta.FifthOrder.Fifth.C_involution`, `MockTheta.FifthOrder.Fifth.Cinv` | closed |
| 6.7.4 | `MockTheta.FifthOrder.Fifth.M5`, `MockTheta.FifthOrder.Fifth.M5C` | closed |
| 6.7.5 | `MockTheta.FifthOrder.Fifth.M5_sq` | closed |
| 6.7.6 | `MockTheta.FifthOrder.Fifth.f_triple`, `MockTheta.FifthOrder.Fifth.fTriple`, `MockTheta.FifthOrder.Fifth.eta_gamma_half`, `MockTheta.FifthOrder.Fifth.gammaHalf` | closed |
| 6.7.7 | `MockTheta.FifthOrder.Fifth.S_ledger` | closed |
| 6.7.8 | `MockTheta.FifthOrder.Fifth.prop410` | closed |
| 6.7.9 | `MockTheta.FifthOrder.Fifth.prop413` | closed |
| 6.8.1 | `MockTheta.FifthOrder.Fifth.G_cancel` | closed |
| 6.8.3 | `MockTheta.FifthOrder.Fifth.F5_modular` | closed |
| 6.9.2 | `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` | closed |

## Chapter 7. All seventeen functions: Ramanujan's three conditions

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 7.2.1 | `MockTheta.SeventeenFunctions.IsEulerian` | closed |
| 7.2.3 | `MockTheta.SeventeenFunctions.radialLimit`, `MockTheta.SeventeenFunctions.IsExponentialSingularity` | closed |
| 7.2.4 | `CongruenceSubgroup.Gamma`, `CongruenceSubgroup.Gamma0`, `CongruenceSubgroup.Gamma1` | closed |
| 7.2.5 | `MockTheta.SeventeenFunctions.RamanujanConditions` | closed |
| 7.3.1 | `MockTheta.ThirdOrder.thirdOrder` | closed |
| 7.3.2 | `MockTheta.SeventeenFunctions.Fifth.f0`, `MockTheta.SeventeenFunctions.Fifth.f1`, `MockTheta.SeventeenFunctions.Fifth.F0`, `MockTheta.SeventeenFunctions.Fifth.F1`, `MockTheta.SeventeenFunctions.Fifth.psi0`, `MockTheta.SeventeenFunctions.Fifth.psi1`, `MockTheta.SeventeenFunctions.Fifth.phi0`, `MockTheta.SeventeenFunctions.Fifth.phi1`, `MockTheta.SeventeenFunctions.Fifth.chi0`, `MockTheta.SeventeenFunctions.Fifth.chi1` | closed |
| 7.3.3 | `MockTheta.SeventhOrder.F0`, `MockTheta.SeventhOrder.F1`, `MockTheta.SeventhOrder.F2` | closed |
| 7.3.4 | `MockTheta.ThirdOrder.thirdOrder` | closed |
| 7.3.5 | `MockTheta.SeventeenFunctions.chi_product_form`, `MockTheta.SeventeenFunctions.rho_product_form` | closed |
| 7.3.6 | `MockTheta.SeventeenFunctions.all_twenty_eulerian` | closed |
| 7.3.7 | `MockTheta.SeventeenFunctions.all_converge` | closed |
| 7.4.1 | `MockTheta.SeventeenFunctions.b` | closed |
| 7.4.2 | `MockTheta.SeventeenFunctions.b_eq_eta_quotient` | closed |
| 7.4.3 | `MockTheta.SeventeenFunctions.master_g3_form` | closed |
| 7.4.4 | `MockTheta.SeventeenFunctions.watson_relations_third` | closed |
| 7.5.1 | `MockTheta.SeventeenFunctions.lerchL` | closed |
| 7.5.2 | `MockTheta.SeventeenFunctions.lerchL_elementary` | closed |
| 7.5.3 | `MockTheta.SeventeenFunctions.lerchLambda_shift` | closed |
| 7.5.4 | `MockTheta.SeventeenFunctions.lerchL_shift_reflection` | closed |
| 7.5.5 | `MockTheta.SeventeenFunctions.lerchL_dissect2` | closed |
| 7.5.6 | `MockTheta.SeventeenFunctions.theta_values_q12` | closed |
| 7.5.7 | `MockTheta.SeventeenFunctions.watson_f_psi` | closed |
| 7.5.8 | `MockTheta.SeventeenFunctions.watson_phi_psi` | closed |
| 7.5.9 | `MockTheta.SeventeenFunctions.watson_phi_psi_f` | closed |
| 7.5.10 | `MockTheta.SeventeenFunctions.watson_nu_omega` | closed |
| 7.5.11 | `MockTheta.SeventeenFunctions.watson_nu_exponent` | closed |
| 7.6.1 | `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` | closed |
| 7.6.2 | `MockTheta.SeventeenFunctions.Fifth.chi_components` | closed |
| 7.7.1 | `MockTheta.LerchSums.unaryTheta` | closed |
| 7.7.2 | `MockTheta.SeventeenFunctions.IsMockModular` | closed |
| 7.7.3 | `MockTheta.SeventeenFunctions.all_seventeen_mockModular` | closed |
| 7.7.5 | `MockTheta.SeventeenFunctions.RamanujanConditions.addConst` | closed |
| 7.7.10 | `MockTheta.SeventeenFunctions.Rab_scaled_xi`, `MockTheta.SeventeenFunctions.Rab_scaled_decay`, `MockTheta.SeventeenFunctions.Rab_scaled_radial` | closed |
| 7.7.11 | `MockTheta.SeventeenFunctions.unaryTheta_linearIndependent` | closed |
| 7.7.12 | `MockTheta.SeventeenFunctions.completion` | closed |
| 7.7.13 | `MockTheta.SeventeenFunctions.shadow_explicit`, `MockTheta.SeventeenFunctions.shadow_ne_zero` | closed |
| 7.7.14 | `MockTheta.SeventeenFunctions.nonholPart_radial_limit` | closed |
| 7.7.16 | `MockTheta.SeventeenFunctions.HasFinitePrincipalParts` | closed |
| 7.7.17 | `MockTheta.SeventeenFunctions.HasFinitePrincipalParts.unique` | closed |
| 7.7.18 | `MockTheta.SeventeenFunctions.HasFinitePrincipalParts.closure` | closed |
| 7.7.19 | `MockTheta.SeventeenFunctions.completion_harmonic`, `MockTheta.SeventeenFunctions.completion_hasFinitePrincipalParts` | closed |
| 7.7.21 | `MockTheta.SeventeenFunctions.nonholPart_typeN` | closed |
| 7.7.22 | `MockTheta.SeventeenFunctions.completion_level` | closed |
| 7.7.24 | `MockTheta.SeventeenFunctions.Theta.extSymbol_eq_one` | closed |
| 7.7.25 | `MockTheta.SeventeenFunctions.dilate_law_Gamma1` | closed |
| 7.7.26 | `MockTheta.SeventeenFunctions.AdmissibleCompletion.nonhol_series` | closed |
| 7.7.27 | `MockTheta.SeventeenFunctions.radial_growth_of_principal_part` | closed |
| 7.7.28 | `MockTheta.SeventeenFunctions.completion_dilate_mem_H` | closed |
| 7.7.29 | `MockTheta.SeventeenFunctions.radial_dilate` | closed |
| 7.7.30 | `MockTheta.SeventeenFunctions.cutterClass_closed` | closed |
| 7.7.31 | `MockTheta.SeventeenFunctions.exists_nonconstant_principal_part` | closed |
| 7.7.33 | `MockTheta.SeventeenFunctions.normalisation_transfer` | closed |
| 7.8.1 | `MockTheta.SeventeenFunctions.all_seventeen_R1` | closed |
| 7.8.2 | `MockTheta.SeventeenFunctions.R1_sharp` | closed |
| 7.8.4 | `MockTheta.SeventeenFunctions.f_hecke` | closed |
| 7.9.1 | `MockTheta.SeventeenFunctions.R2.E4_Delta` | closed |
| 7.9.2 | `MockTheta.SeventeenFunctions.R2.j_facts` | closed |
| 7.9.3 | `MockTheta.SeventeenFunctions.R2.jN_cusps` | closed |
| 7.9.4 | `MockTheta.SeventeenFunctions.R2.theta_cusp_expansion` | closed |
| 7.9.5 | `MockTheta.SeventeenFunctions.R2.exists_cutter_with_principal_part` | closed |
| 7.9.7 | `MockTheta.SeventeenFunctions.all_seventeen_R2` | closed |
| 7.9.10 | `MockTheta.SeventeenFunctions.R2_unnormalised` | closed |
| 7.9.12 | `MockTheta.SeventeenFunctions.R3_unnormalised` | closed |
| 7.9.13 | `MockTheta.SeventeenFunctions.U1` | closed |
| 7.9.15 | `MockTheta.SeventeenFunctions.choi_alphabeta_one` | closed |
| 7.9.17 | `MockTheta.SeventeenFunctions.qPochhammer_neg_shift` | closed |
| 7.9.18 | `MockTheta.SeventeenFunctions.bailey_product_formula` | closed |
| 7.9.19 | `MockTheta.SeventeenFunctions.bailey_two_psi_two` | closed |
| 7.9.20 | `MockTheta.SeventeenFunctions.choi_bilateral` | closed |
| 7.9.21 | `MockTheta.SeventeenFunctions.choi_alphabeta_one_proved` | closed |
| 7.9.22 | `MockTheta.SeventeenFunctions.pochhammer_block_bound` | closed |
| 7.9.24 | `MockTheta.SeventeenFunctions.correctionR_real_bound` | closed |
| 7.9.25 | `MockTheta.SeventeenFunctions.theta_eta_cusp_bounds` | closed |
| 7.9.26 | `MockTheta.SeventeenFunctions.theta_gamma_law` | closed |
| 7.9.27 | `MockTheta.SeventeenFunctions.FOR.gamma_transform` | closed |
| 7.9.28 | `MockTheta.SeventeenFunctions.FOR.theorem12` | closed |
| 7.9.29 | `MockTheta.SeventeenFunctions.FOR.theorem11` | closed |
| 7.9.32 | `MockTheta.SeventeenFunctions.ramanujan_asymptotic` | closed |
| 7.9.33 | `MockTheta.SeventeenFunctions.pochhammer_block_lower` | closed |
| 7.9.34 | `MockTheta.SeventeenFunctions.two_limit_principles` | closed |
| 7.9.35 | `MockTheta.SeventeenFunctions.Fifth.companion` | closed |
| 7.9.36 | `MockTheta.SeventeenFunctions.Fifth.radial_limits` | closed |
| 7.9.39 | `MockTheta.SeventeenFunctions.Rab_radial_limit_rational` | closed |
| 7.9.40 | `MockTheta.SeventeenFunctions.seventh_R2_explicit` | closed |
| 7.10.1 | `MockTheta.HarmonicMaass.HarmonicMaassForm` | closed |
| 7.10.2 | `MockTheta.SeventeenFunctions.seventeen_areHolomorphicParts` | closed |
| 7.10.3 | `MockTheta.HarmonicMaass.bruinierFunke_coeff`, `MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow` | closed |
| 7.10.7 | `MockTheta.HarmonicMaass.R3_core` | closed |
| 7.10.8 | `MockTheta.HarmonicMaass.R3_all_seventeen`, `MockTheta.HarmonicMaass.R3_for_seventeen` | closed |
| 7.10.9 | `MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock` | closed |
| 7.11.1 | `MockTheta.SeventeenFunctions.Third.F3_is_Zwegers2001` | closed |

## Chapter 8. Bailey pairs, Bailey's lemma and the Bailey chain

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 8.2.1 | `MockTheta.BaileyChain.qPochhammer` | closed |
| 8.2.2 | `MockTheta.BaileyChain.qPochhammer_rec` | closed |
| 8.2.3 | `MockTheta.BaileyChain.gaussBinom` | closed |
| 8.2.4 | `MockTheta.BaileyChain.gaussBinom_succ_left` | closed |
| 8.2.5 | `MockTheta.BaileyChain.basicHypergeom` | closed |
| 8.2.6 | `MockTheta.BaileyChain.veryWellPoised` | closed |
| 8.3.1 | `MockTheta.BaileyChain.qBinomialTheorem` | closed |
| 8.3.2 | `MockTheta.BaileyChain.euler_one` | closed |
| 8.3.3 | `MockTheta.BaileyChain.qVandermonde` | closed |
| 8.3.4 | `MockTheta.BaileyChain.heine` | closed |
| 8.3.5 | `MockTheta.BaileyChain.qGauss` | closed |
| 8.3.6 | `MockTheta.BaileyChain.eulerTransformation` | closed |
| 8.3.7 | `MockTheta.BaileyChain.qPfaffSaalschutz` | closed |
| 8.4.1 | `MockTheta.BaileyChain.jackson6phi5` | closed |
| 8.5.1 | `MockTheta.BaileyChain.BaileyPair` | closed |
| 8.5.2 | `MockTheta.BaileyChain.BaileyPair_alpha_of_beta` | closed |
| 8.5.3 | `MockTheta.BaileyChain.BaileyPair_finite` | closed |
| 8.5.4 | `MockTheta.BaileyChain.baileyLemma` | closed |
| 8.5.5 | `MockTheta.BaileyChain.baileyChain` | closed |
| 8.5.6 | `MockTheta.BaileyChain.baileyLemma_limit` | closed |
| 8.5.7 | `MockTheta.BaileyChain.unitBaileyPair` | closed |
| 8.6.1 | `MockTheta.BaileyChain.rogersRamanujan` | closed |
| 8.6.2 | `MockTheta.BaileyChain.jacobiTripleProduct` | closed |
| 8.7.1 | `MockTheta.BaileyChain.BaileyPairBase` | closed |
| 8.9.1 | `MockTheta.SeventhOrder.Tpoly` | closed |
| 8.9.2 | `MockTheta.SeventhOrder.baileyPair_F0` | closed |
| 8.9.3 | `MockTheta.BaileyChain.BP0_iff_recurrence` | closed |
| 8.9.5 | `MockTheta.BaileyChain.Seventh.Upoly` | closed |
| 8.9.6 | `MockTheta.BaileyChain.Seventh.V_of_U` | closed |
| 8.9.7 | `MockTheta.BaileyChain.Seventh.U_closed` | closed |
| 8.9.8 | `MockTheta.BaileyChain.Seventh.three_pairs` | closed |
| 8.9.9 | `MockTheta.BaileyChain.Seventh.pairs_of_Andrews` | closed |
| 8.10.1 | `MockTheta.BaileyChain.Fifth.cPoly` | closed |
| 8.10.2 | `MockTheta.BaileyChain.Fifth.four_pairs` | closed |
| 8.10.3 | `MockTheta.BaileyChain.Fifth.BPf0_iff_recurrence` | closed |
| 8.10.4 | `MockTheta.BaileyChain.Andrews86.pair_one` | closed |
| 8.10.5 | `MockTheta.BaileyChain.Andrews86.lemma_two` | closed |
| 8.10.6 | `MockTheta.BaileyChain.Andrews86.thm_three` | closed |
| 8.10.7 | `MockTheta.BaileyChain.Andrews86.thm_four` | closed |
| 8.10.8 | `MockTheta.BaileyChain.Fifth.four_pairs_of_Andrews` | closed |
| 8.11.1 | `MockTheta.FifthOrder.Fifth.hecke_psi0`, `MockTheta.FifthOrder.Fifth.hecke_psi1`, `MockTheta.FifthOrder.Fifth.hecke_phi0`, `MockTheta.FifthOrder.Fifth.hecke_phi1` | closed |
| 8.11.2 | `MockTheta.BaileyChain.Fifth.F0_hecke`, `MockTheta.BaileyChain.Fifth.F1_hecke` | closed |
| 8.11.4 | `MockTheta.BaileyChain.Fifth.sigma_minus_one` | closed |
| 8.11.5 | `MockTheta.BaileyChain.Fifth.A1_reduced` | closed |
| 8.11.6 | `MockTheta.BaileyChain.Fifth.hecke_A_b0` | closed |
| 8.11.7 | `MockTheta.BaileyChain.Fifth.A1_A2` | closed |
| 8.11.8 | `MockTheta.BaileyChain.baileyLemma_rho` | closed |
| 8.11.9 | `MockTheta.BaileyChain.Fifth.A3_A4` | closed |
| 8.12.1 | `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` | closed |
| 8.12.2 | `MockTheta.BaileyChain.qPochhammer_neg_index` | closed |
| 8.12.3 | `MockTheta.BaileyChain.Fifth.bilateral_F0`, `MockTheta.BaileyChain.Fifth.bilateral_F1` | closed |
| 8.12.4 | `MockTheta.BaileyChain.Fifth.chi_iff_bilateral` | closed |
| 8.12.6 | `MockTheta.BaileyChain.Fifth.euler_product_odd` | closed |
| 8.12.7 | `MockTheta.BaileyChain.Fifth.chi0_dual` | closed |
| 8.12.8 | `MockTheta.BaileyChain.Fifth.evenPart`, `MockTheta.BaileyChain.Fifth.oddPart`, `MockTheta.BaileyChain.Fifth.evenPart_oddPart_eq`, `MockTheta.BaileyChain.Fifth.evenPart_oddPart_sq` | closed |
| 8.12.9 | `MockTheta.BaileyChain.Fifth.phi0_closing`, `MockTheta.BaileyChain.Fifth.phi1_closing` | closed |
| 8.13.1 | `MockTheta.ThirdOrder.watson_f_omega` | closed |

## Chapter 9. Condition (R3): harmonic Maass forms and the Bruinier–Funke pairing

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 9.2.1 | `MockTheta.HarmonicMaass.hyperbolicLaplacian` | closed |
| 9.2.2 | `MockTheta.HarmonicMaass.hyperbolicLaplacian_eq` | closed |
| 9.2.3 | `MockTheta.HarmonicMaass.slash` | closed |
| 9.2.4 | `MockTheta.HarmonicMaass.HarmonicMaassForm`, `MockTheta.HarmonicMaass.HarmonicMaassFormMG`, `MockTheta.HarmonicMaass.harmonicSpace` | closed |
| 9.2.7 | `MockTheta.HarmonicMaass.qExpansion_quasiperiodic` | closed |
| 9.2.8 | `MockTheta.HarmonicMaass.singularPart_unique_exponents` | closed |
| 9.2.9 | `MockTheta.HarmonicMaass.hyperbolicLaplacian_factor` | closed |
| 9.2.10 | `MockTheta.HarmonicMaass.growth_bound_holomorphic_form` | closed |
| 9.2.11 | `MockTheta.HarmonicMaass.incGamma`, `MockTheta.HarmonicMaass.incGamma_hasDerivAt`, `MockTheta.HarmonicMaass.incGamma_le` | closed |
| 9.2.12 | `MockTheta.HarmonicMaass.HarmonicMaassForm.fourier` | closed |
| 9.2.14 | `MockTheta.HarmonicMaass.dilated_completion_mem_harmonic` | closed |
| 9.3.1 | `MockTheta.HarmonicMaass.xiOperator` | closed |
| 9.3.2 | `MockTheta.HarmonicMaass.xiOperator_slash` | closed |
| 9.3.3 | `MockTheta.HarmonicMaass.xi_of_harmonic` | closed |
| 9.3.4 | `MockTheta.HarmonicMaass.shadow`, `MockTheta.HarmonicMaass.IsMockModular` | closed |
| 9.4.1 | `MockTheta.HarmonicMaass.bruinierFunkePairing`, `MockTheta.HarmonicMaass.petersson`, `MockTheta.HarmonicMaass.petersson_props` | closed |
| 9.4.2 | `MockTheta.HarmonicMaass.green_under_graph` | closed |
| 9.4.3 | `MockTheta.HarmonicMaass.coset_T_orbits` | closed |
| 9.4.4 | `MockTheta.HarmonicMaass.bruinierFunke_coeff` | closed |
| 9.4.6 | `MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow` | closed |
| 9.5.1 | `MockTheta.HarmonicMaass.WeaklyHolomorphicForm` | closed |
| 9.5.2 | `MockTheta.HarmonicMaass.weaklyHolomorphic_cusp_expansion` | closed |
| 9.5.3 | `MockTheta.HarmonicMaass.nonholomorphic_part_radially_bounded` | closed |
| 9.5.4 | `MockTheta.HarmonicMaass.finiteIndex_orbit_dense`, `MockTheta.HarmonicMaass.mobReal` | closed |
| 9.5.5 | `MockTheta.HarmonicMaass.cusp_comparison` | closed |
| 9.5.6 | `MockTheta.HarmonicMaass.R3_core` | closed |
| 9.5.7 | `MockTheta.HarmonicMaass.R1_abstract` | closed |
| 9.6.1 | `MockTheta.HarmonicMaass.same_weight_of_same_singularities` | closed |
| 9.7.1 | `MockTheta.HarmonicMaass.R3_all_seventeen` | closed |
| 9.7.2 | `MockTheta.HarmonicMaass.R3_for_seventeen`, `MockTheta.HarmonicMaass.R3Conclusion`, `MockTheta.HarmonicMaass.WatsonFn` | closed |

## Chapter 10. Hickerson's proof of the fifth order mock theta conjectures

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 10.1.1 | `MockTheta.MockThetaConjectures.Hickerson.Phi` | closed |
| 10.1.2 | `MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f0` | closed |
| 10.2.1 | `MockTheta.MockThetaConjectures.Hickerson.j` | closed |
| 10.2.2 | `MockTheta.MockThetaConjectures.Hickerson.j_zeros` | closed |
| 10.2.3 | `MockTheta.MockThetaConjectures.Hickerson.j_basic` | closed |
| 10.2.4 | `MockTheta.MockThetaConjectures.Hickerson.exponent_function_principle` | closed |
| 10.2.5 | `MockTheta.MockThetaConjectures.Hickerson.product_identities` | closed |
| 10.3.1 | `MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_annulus` | closed |
| 10.3.2 | `MockTheta.MockThetaConjectures.Hickerson.quasi_periodic_rigidity` | closed |
| 10.3.3 | `MockTheta.MockThetaConjectures.Hickerson.coef_functional_equation` | closed |
| 10.3.4 | `MockTheta.MockThetaConjectures.Hickerson.zero_count_functional_equation` | closed |
| 10.3.5 | `MockTheta.MockThetaConjectures.Hickerson.cubic_identity` | closed |
| 10.3.6 | `MockTheta.MockThetaConjectures.Hickerson.product_to_sum` | closed |
| 10.3.7 | `MockTheta.MockThetaConjectures.Hickerson.theta_difference` | closed |
| 10.3.8 | `MockTheta.MockThetaConjectures.Hickerson.residue_inv_j` | closed |
| 10.3.9 | `MockTheta.MockThetaConjectures.Hickerson.kronecker_bilateral` | closed |
| 10.3.10 | `MockTheta.MockThetaConjectures.Hickerson.double_sum_sg` | closed |
| 10.3.11 | `MockTheta.MockThetaConjectures.Hickerson.double_sum_parity` | closed |
| 10.3.12 | `MockTheta.MockThetaConjectures.Hickerson.double_sum_parity_z` | closed |
| 10.3.13 | `MockTheta.MockThetaConjectures.Hickerson.riemann_relation` | closed |
| 10.3.14 | `MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12` | closed |
| 10.4.1 | `MockTheta.MockThetaConjectures.Hickerson.g` | closed |
| 10.4.2 | `MockTheta.MockThetaConjectures.Hickerson.g_eq_lambert` | closed |
| 10.4.3 | `MockTheta.MockThetaConjectures.Hickerson.g_rank` | closed |
| 10.4.4 | `MockTheta.MockThetaConjectures.Hickerson.A` | closed |
| 10.4.5 | `MockTheta.MockThetaConjectures.Hickerson.g_constant_term` | closed |
| 10.4.6 | `MockTheta.MockThetaConjectures.Hickerson.A_expansion` | closed |
| 10.5.1 | `MockTheta.MockThetaConjectures.Hickerson.hecke_sg` | closed |
| 10.5.2 | `MockTheta.MockThetaConjectures.Hickerson.B` | closed |
| 10.5.3 | `MockTheta.MockThetaConjectures.Hickerson.B_functional_equations` | closed |
| 10.5.4 | `MockTheta.MockThetaConjectures.Hickerson.B_laurent_coefficients` | closed |
| 10.5.5 | `MockTheta.MockThetaConjectures.Hickerson.B_expansion` | closed |
| 10.6.1 | `MockTheta.MockThetaConjectures.Hickerson.nine_theta_terms` | closed |
| 10.6.2 | `MockTheta.MockThetaConjectures.Hickerson.nine_theta_decomposition` | closed |
| 10.6.3 | `MockTheta.MockThetaConjectures.Hickerson.nine_theta_functional_equations` | closed |
| 10.6.4 | `MockTheta.MockThetaConjectures.Hickerson.nine_theta_removable` | closed |
| 10.6.5 | `MockTheta.MockThetaConjectures.Hickerson.nine_theta_values` | closed |
| 10.8.1 | `MockTheta.MockThetaConjectures.Hickerson.M1` | closed |
| 10.8.2 | `MockTheta.MockThetaConjectures.Hickerson.fifth_order_ten_identities` | closed |
| 10.8.3 | `MockTheta.BaileyChain.euler_one`, `MockTheta.BaileyChain.euler_two` | closed |
| 10.8.4 | `MockTheta.MockThetaConjectures.Hickerson.R_parity` | closed |
| 10.8.5 | `MockTheta.MockThetaConjectures.Hickerson.psi_reduction` | closed |
| 10.8.6 | `MockTheta.MockThetaConjectures.Hickerson.f_plus_minus_theta` | closed |
| 10.8.7 | `MockTheta.MockThetaConjectures.Hickerson.watson_six` | closed |
| 10.8.8 | `MockTheta.MockThetaConjectures.Hickerson.watson_corollaries` | closed |
| 10.8.9 | `MockTheta.MockThetaConjectures.Hickerson.kronecker_dictionary` | closed |
| 10.8.10 | `MockTheta.MockThetaConjectures.Hickerson.kronecker_relations` | closed |
| 10.8.11 | `MockTheta.MockThetaConjectures.Hickerson.fifth_order_product_identities` | closed |
| 10.8.12 | `MockTheta.MockThetaConjectures.Hickerson.psi_sum_diff` | closed |

## Chapter 11. The fifth order vector is congruence-modular

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 11.2.1 | `MockTheta.FifthOrderVector.Theta.elem` | closed |
| 11.2.2 | `MockTheta.FifthOrderVector.Theta.Tlaw` | closed |
| 11.2.3 | `MockTheta.FifthOrderVector.Theta.Slaw` | closed |
| 11.3.1 | `MockTheta.FifthOrderVector.Theta.slash_cocycle` | closed |
| 11.3.2 | `MockTheta.FifthOrderVector.Theta.SL2Z_positive_word` | closed |
| 11.3.3 | `MockTheta.FifthOrderVector.Theta.closure` | closed |
| 11.3.4 | `MockTheta.FifthOrderVector.Theta.ThetaMonomial` | closed |
| 11.3.5 | `MockTheta.FifthOrderVector.Theta.monomial_slash` | closed |
| 11.3.6 | `MockTheta.FifthOrderVector.Theta.sum_modular` | closed |
| 11.4.1 | `MockTheta.FifthOrderVector.Fifth.blocks` | closed |
| 11.4.2 | `MockTheta.FifthOrderVector.Fifth.six_products` | closed |
| 11.4.3 | `MockTheta.FifthOrderVector.Fifth.terms_are_monomials` | closed |
| 11.5.1 | `MockTheta.FifthOrderVector.Fifth.component`, `MockTheta.FifthOrderVector.Fifth.component_eq_A` | closed |
| 11.5.2 | `MockTheta.FifthOrderVector.Theta.slash_half_variable` | closed |
| 11.5.3 | `MockTheta.FifthOrderVector.Fifth.six_forms_finite_index` | closed |
| 11.5.4 | `MockTheta.FifthOrderVector.Fifth.six_independent` | closed |
| 11.5.5 | `MockTheta.FifthOrderVector.Fifth.R_gamma` | closed |
| 11.5.6 | `MockTheta.FifthOrderVector.Fifth.rho_finite` | closed |
| 11.5.8 | `MockTheta.FifthOrderVector.Fifth.six_forms_finite_index_cor` | closed |
| 11.6.1 | `MockTheta.FifthOrderVector.Theta.jacobi_basic` | closed |
| 11.6.2 | `MockTheta.FifthOrderVector.Theta.gauss_sum` | closed |
| 11.6.3 | `MockTheta.FifthOrderVector.Theta.gauss_sum_sign` | closed |
| 11.6.4 | `MockTheta.FifthOrderVector.Theta.jacobi_reciprocity` | closed |
| 11.6.5 | `MockTheta.FifthOrderVector.Theta.nuTheta` | closed |
| 11.6.6 | `MockTheta.FifthOrderVector.Theta.theta_T_W_V` | closed |
| 11.6.7 | `MockTheta.FifthOrderVector.Theta.nu_theta_periodic` | closed |
| 11.6.8 | `MockTheta.FifthOrderVector.Theta.theta_neg_gamma` | closed |
| 11.6.9 | `MockTheta.FifthOrderVector.Theta.theta_right_moves` | closed |
| 11.6.10 | `MockTheta.FifthOrderVector.Theta.theta_gamma0_four` | closed |
| 11.7.1 | `MockTheta.FifthOrderVector.Theta.eq_shift_jacobi` | closed |
| 11.7.2 | `MockTheta.LerchSums.jacobiTheta_modular_multiplier` | closed |
| 11.7.3 | `MockTheta.FifthOrderVector.Theta.heisenberg` | closed |
| 11.7.4 | `MockTheta.FifthOrderVector.Theta.general_law` | closed |
| 11.7.5 | `MockTheta.FifthOrderVector.Theta.phase_integral` | closed |
| 11.7.6 | `MockTheta.FifthOrderVector.Theta.law_principal` | closed |
| 11.7.7 | `MockTheta.FifthOrderVector.Theta.law_scaled` | closed |
| 11.7.8 | `MockTheta.FifthOrderVector.Theta.omega_eq_nu_theta` | closed |
| 11.7.9 | `MockTheta.FifthOrderVector.Theta.monomial_principal` | closed |
| 11.7.10 | `MockTheta.FifthOrderVector.Theta.sum_congruence` | closed |
| 11.7.11 | `MockTheta.FifthOrderVector.Fifth.six_forms_congruence` | closed |
| 11.7.13 | `MockTheta.FifthOrderVector.Fifth.six_forms_gamma1` | closed |

## Chapter 12. The third and seventh order vectors are congruence-modular

| Statement | Lean declaration(s) | Status |
|---|---|---|
| 12.2.1 | `MockTheta.ThirdSeventhVectors.Theta.derivative_law` | closed |
| 12.2.2 | `MockTheta.ThirdSeventhVectors.Theta.phase_principal` | closed |
| 12.2.3 | `MockTheta.ThirdSeventhVectors.Theta.derivative_principal` | closed |
| 12.2.4 | `MockTheta.ThirdSeventhVectors.Theta.omega_scaled_eq_nu_theta` | closed |
| 12.2.5 | `MockTheta.ThirdSeventhVectors.Theta.unary_principal` | closed |
| 12.3.1 | `MockTheta.ThirdSeventhVectors.xi_slash` | closed |
| 12.3.2 | `MockTheta.ThirdSeventhVectors.vector_multiplier_from_shadow` | closed |
| 12.3.4 | `MockTheta.ThirdSeventhVectors.linearIndependent_of_translation_eigen` | closed |
| 12.3.5 | `MockTheta.ThirdSeventhVectors.nonvanishing_of_leading_term` | closed |
| 12.4.1 | `MockTheta.ThirdSeventhVectors.Third.vector_principal` | closed |
| 12.4.2 | `MockTheta.ThirdSeventhVectors.Third.f_omega_principal` | closed |
| 12.5.1 | `MockTheta.ThirdSeventhVectors.Seventh.vector_principal` | closed |
| 12.5.2 | `MockTheta.ThirdSeventhVectors.Seventh.functions_principal` | closed |
| 12.6.1 | `MockTheta.ThirdSeventhVectors.Theta.etaQuotient_principal` | closed |
| 12.6.2 | `MockTheta.ThirdSeventhVectors.Third.chi_rho_principal` | closed |
| 12.7.1 | `MockTheta.ThirdSeventhVectors.Third.halfShift_principal` | closed |
| 12.7.2 | `MockTheta.ThirdSeventhVectors.Third.phi_psi_principal` | closed |
| 12.8.1 | `MockTheta.ThirdSeventhVectors.Third.dilate2_principal` | closed |
| 12.8.3 | `MockTheta.ThirdSeventhVectors.Third.nu_principal` | closed |
| 12.9.1 | `MockTheta.ThirdSeventhVectors.Fifth.functions_principal` | closed |
| 12.9.3 | `MockTheta.ThirdSeventhVectors.allSeventeen_principal` | closed |
| 12.9.4 | `MockTheta.ThirdSeventhVectors.allSeventeen_gamma1` | closed |
