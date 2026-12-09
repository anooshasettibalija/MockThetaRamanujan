import MockTheta.SeventeenFunctions.FullClauses
import MockTheta.HarmonicMaass.FullClauses
import MockTheta.Counterparts.FullClausesLerchToFifthOrder
import MockTheta.Counterparts.FullClausesBaileyToVectors
import MockTheta.Counterparts.UnusedHypothesisFree
import MockTheta.Counterparts.WellDefinedAndFormal

/-!
# Index of counterpart declarations

Counterparts for Chapters 2–12 of the TeX.

Imports six modules that add, for the entries of `docs/KNOWN_DIFFERENCES.md`, new declarations
stating the missing clause, or a version without unused hypotheses, with domain guards, or over
formal power series. The original statements and declarations are unchanged, so the differences
recorded for them still hold; this file displays the new declarations with `#check`.

- `MockTheta.SeventeenFunctions.FullClauses` — the 18 `SeventeenFunctions` weaker/partial entries (including
  explicit cutter levels `N = k² N₀` and `2 L N'`, `E₄`-sum convergence, general-`δ` `R1_sharp`,
  real-weight & `μ = 0` principal-part growth, type-`(N)` decay & termwise `∂̄`, and the
  20-function square-class shadow table).
- `MockTheta.HarmonicMaass.FullClauses` — the 7 `HarmonicMaass` weaker/partial entries (including existence
  of `(h, θ)` from `Γ.FiniteIndex`, `M^! ⊆ H`, existential `bruinierFunke_coeff`,
  `IsMockModularGeneral`, and dilated period-integral representation).
- `MockTheta.Counterparts.FullClausesLerchToFifthOrder` — the 21 `LerchSums`, `ThirdOrder`, `IndefiniteTheta`, `SeventhOrder` and `FifthOrder` weaker/partial entries
  (including `3.6.1` ODE & limit, `5.8.6` piecewise `C¹` paths, formal `PowerSeries ℤ` &
  `Polynomial ℤ` identities in `SeventhOrder`, half-integer `λ`, and `FifthOrder` `eta_triple` / `kappa_table` /
  `phase_ledger`).
- `MockTheta.Counterparts.FullClausesBaileyToVectors` — the 41 `BaileyChain`, `MockThetaConjectures`, `FifthOrderVector` and `ThirdSeventhVectors` weaker/partial
  entries (including formal `RatFunc` liftings for `BaileyChain`, `10.3.1` unbounded Laurent, `10.3.3`
  `finrank ≤ n`, `11.5.2` exact subgroup & sign `κ`, and unconditional `ThirdSeventhVectors` principal parts).
- `MockTheta.Counterparts.UnusedHypothesisFree` — the 42 `UNUSED-HYPOTHESIS` entries (verified
  mechanically to have no unused binders).
- `MockTheta.Counterparts.WellDefinedAndFormal` — the 13 `JUNK-VALUE`, `TOTAL-FUNCTION`, and
  `OTHER` entries (including `gaussBinomPoly` in `ℤ[X]`, full-disk `chi0_chi1_rel`,
  `BaileyPairFPS` over `ℤ[[q]]`, `IsEulerianFPS` + `isEulerian_zero`/`one`/`countable`,
  `HarmonicMaassFormGuarded`, and guarded `nuTheta` helpers).

## Main declarations
None; this file contains only `#check` commands.

## Numbered statements
None; this file contains only `#check` commands.
-/

-- Chapter 7
#check @MockTheta.SeventeenFunctions.E4_Delta_full
#check @MockTheta.SeventeenFunctions.jN_cusps_full
#check @MockTheta.SeventeenFunctions.exists_cutter_explicit_level
#check @MockTheta.SeventeenFunctions.R2_explicit_level
#check @MockTheta.SeventeenFunctions.R2_dilated_twenty_explicit_level
#check @MockTheta.SeventeenFunctions.cutterClass_closed_explicit_level
#check @MockTheta.SeventeenFunctions.seventeen_ramanujanConditionsStrict
#check @MockTheta.SeventeenFunctions.twentyEulerianData_eval
#check @MockTheta.SeventeenFunctions.all_seventeen_mockModular_full
#check @MockTheta.SeventeenFunctions.RamanujanConditions.addConst_full
#check @MockTheta.SeventeenFunctions.R1_sharp_general_delta
#check @MockTheta.SeventeenFunctions.R1_sharp_M_ratio
#check @MockTheta.SeventeenFunctions.two_limit_principles_full
#check @MockTheta.SeventeenFunctions.seventh_R2_explicit_full
#check @MockTheta.SeventeenFunctions.harmonicMaassForm_part6_summary
#check @MockTheta.SeventeenFunctions.bruinierFunke_part6_full
#check @MockTheta.SeventeenFunctions.AdmissibleCompletion.nonhol_series_explicit
#check @MockTheta.SeventeenFunctions.radial_growth_of_principal_part_real
#check @MockTheta.SeventeenFunctions.completion_dilate_mem_H_full
#check @MockTheta.SeventeenFunctions.shadow_squareClass_expansion

-- Chapter 9
#check @MockTheta.HarmonicMaass.R3_abstract_clean
#check @MockTheta.HarmonicMaass.exists_quasiPeriod_of_finiteIndex
#check @MockTheta.HarmonicMaass.HarmonicMaassForm.fourier_unconditional
#check @MockTheta.HarmonicMaass.nonholomorphic_part_radially_bounded_unconditional
#check @MockTheta.HarmonicMaass.xi_of_harmonic_complete
#check @MockTheta.HarmonicMaass.bruinierFunke_coeff_exists
#check @MockTheta.HarmonicMaass.IsMockModularGeneral
#check @MockTheta.HarmonicMaass.dilated_completion_mem_harmonic_full

-- Chapters 2, 3, 4, 5 and 6
#check @MockTheta.ThirdOrder.seventeen_isMockTheta_repaired
#check @MockTheta.ThirdOrder.muDict_collapse_iff
#check @MockTheta.LerchSums.gaussian_over_linear_ode
#check @MockTheta.ThirdOrder.thirdOrder_shadow_full
#check @MockTheta.ThirdOrder.thirdOrder_mu_representations_derived_full
#check @MockTheta.SeventhOrder.F_eulerian_PS
#check @MockTheta.SeventhOrder.euler_expansions_PS
#check @MockTheta.SeventhOrder.cauchy_durfee_PS
#check @MockTheta.SeventhOrder.baileyPairs_poly
#check @MockTheta.SeventhOrder.cone_reindex_half
#check @MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1
#check @MockTheta.FifthOrder.Psi2_Phi2_eval_full
#check @MockTheta.FifthOrder.Fifth.phase_ledger_const_product

-- Chapters 8, 10, 11 and 12
#check @MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_annulus_unbounded
#check @MockTheta.MockThetaConjectures.Hickerson.coef_functional_equation_finrank
#check @MockTheta.FifthOrderVector.Theta.slash_half_variable_exact
#check @MockTheta.ThirdSeventhVectors.Third.chi_rho_principal_unconditional
#check @MockTheta.ThirdSeventhVectors.Third.nu_principal_unconditional
#check @MockTheta.ThirdSeventhVectors.allTwenty_gamma1_concrete
#check @MockTheta.BaileyChain.Formal.qVandermonde_ratFunc
#check @MockTheta.BaileyChain.Formal.baileyLemma_ratFunc
#check @MockTheta.BaileyChain.Seventh.U_closed_with_parity

-- Versions without unused hypotheses
#check @MockTheta.LerchSums.residue_mordell_integrand_clean
#check @MockTheta.IndefiniteTheta.indefTheta_ab_add_int_clean
#check @MockTheta.SeventhOrder.betaSum_reduce_clean
#check @MockTheta.HarmonicMaass.petersson_props_clean
#check @MockTheta.MockThetaConjectures.Hickerson.g_rank_clean
#check @MockTheta.ThirdSeventhVectors.vector_multiplier_from_shadow_clean

-- Guarded, well-defined and formal versions, and `nuTheta`
#check @MockTheta.Extras.Guarded2.gaussBinomPoly_aeval_eq
#check @MockTheta.Extras.Guarded2.chi0_chi1_rel_full_disk
#check @MockTheta.Extras.Guarded2.baileyPairFPS_to_complex
#check @MockTheta.Extras.Guarded2.isEulerian_countable
#check @MockTheta.Extras.Guarded2.isMockThetaFull_and_unnormalised_and_finiteSums_seventeen
#check @MockTheta.Extras.Guarded2.sc_slash_guarded
