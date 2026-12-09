import MockTheta.SeventeenFunctions.EulerianCountable
import MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths
import MockTheta.Counterparts.LerchBundleEulerianExplicitLevel

/-!
# Index: formal Bailey limit, cornered paths, Lerch bundle, Eulerian series, explicit levels

Counterparts for Chapters 2, 3, 5 and 7 of the TeX.

Imports `MockTheta.SeventeenFunctions.EulerianCountable` (the `SeventeenFunctions.*` Eulerian countability
declarations cited in `docs/KNOWN_DIFFERENCES.md`) and two modules of
counterparts, and displays their declarations with `#check`:
- `MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths` — (row `5.2.6`,
  formal limiting Bailey lemma over `ℤ[[q]]`: `SeventhOrder.bailey_limit_FPS`, `bailey_limit_FPS_cleared`,
  `bailey_limit_FPS_pow`) and (row `5.8.6`, piecewise `C¹` paths with genuine corners via
  `derivWithin`: `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners`,
  `abs_add_I_satisfies_piecewiseC1_corners`).
- `MockTheta.Counterparts.LerchBundleEulerianExplicitLevel` — (row `2.4.4`,
  `Extras.Guarded2.lerchMu_prop14_complete`), (row `7.9.7`,
  `SeventeenFunctions.R2_explicit_level_forall`, `R2_dilated_twenty_explicit_level_forall`), (rows
  `7.3.6`/`7.2.1`: the statement of row 7.3.6 is `SeventeenFunctions.twentyEulerianData_fps_hasSum` together
  with `twentyEulerianData_isEulerianFPS`, uniqueness `twentyEulerianData_fps_unique`, and the
  `seventeenEulerianData_*` versions), and (row `7.2.5`,
  `ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm`, `R2_single_implies_R2FiniteSumsUHP`,
  and its corollary `ramanujanConditions_R2_implies_R2FiniteSumsUHP`).
The differences they address are listed in `docs/KNOWN_DIFFERENCES.md`.

## Main declarations
None; this file contains only `#check` commands.

## Numbered statements
None; this file contains only `#check` commands.

No existing declaration is modified. Caveats are listed in `docs/KNOWN_DIFFERENCES.md` and
`docs/VERIFICATION.md`.
-/

-- `SeventeenFunctions.EulerianCountable` declarations alongside
-- `Extras.Guarded2.isEulerian_*` (note that `SeventeenFunctions.eulerian_countable_on_disc` and
-- `Extras.Guarded2.isEulerian_countable` are two distinct, both valid, countability statements).
#check @MockTheta.SeventeenFunctions.isEulerian_zero
#check @MockTheta.SeventeenFunctions.isEulerian_one
#check @MockTheta.SeventeenFunctions.isEulerian_natCast
#check @MockTheta.SeventeenFunctions.eulerian_countable_on_disc
#check @MockTheta.SeventeenFunctions.countable_isEulerian_const
#check @MockTheta.SeventeenFunctions.exists_const_not_isEulerian

-- Row 5.2.6: limiting Bailey lemma in `ℤ[[q]]` (`MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths`).
#check @MockTheta.SeventhOrder.cauchy_durfee_FPS
#check @MockTheta.SeventhOrder.bailey_limit_FPS
#check @MockTheta.SeventhOrder.bailey_limit_FPS_cleared
#check @MockTheta.SeventhOrder.bailey_limit_FPS_pow
#check @MockTheta.SeventhOrder.bailey_limit_FPS_unit_one

-- Row 5.8.6: piecewise `C¹` paths with genuine corners via `derivWithin`
-- (`MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths`).
#check @MockTheta.SeventhOrder.continuousOn_of_piecewise_differentiableOn
#check @MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners
#check @MockTheta.SeventhOrder.abs_add_I_satisfies_piecewiseC1_corners
#check @MockTheta.SeventhOrder.abs_add_I_integral_corners

-- Row 2.4.4: complete 8-part Zwegers Prop. 1.4 bundle
-- (`MockTheta.Counterparts.LerchBundleEulerianExplicitLevel`).
#check @MockTheta.Extras.Guarded2.lerchMu_prop14_complete

-- Rows 7.3.6, 7.2.1: `IsEulerianFPS` & `ℂ[[q]]` uniqueness
-- (`MockTheta.Counterparts.LerchBundleEulerianExplicitLevel`). Row 7.3.6 is `…_fps_hasSum` together
-- with `…_isEulerianFPS`; `…_isEulerianFPS` alone holds for every `EulerianTerm`.
#check @MockTheta.SeventeenFunctions.twentyEulerianData_isEulerianFPS
#check @MockTheta.SeventeenFunctions.twentyEulerianData_fps_hasSum
#check @MockTheta.SeventeenFunctions.twentyEulerianData_fps_unique
#check @MockTheta.SeventeenFunctions.seventeenEulerianData_isEulerianFPS
#check @MockTheta.SeventeenFunctions.seventeenEulerianData_fps_hasSum
#check @MockTheta.SeventeenFunctions.seventeenEulerianData_fps_unique

-- Row 7.2.5: (R2) implies finite-sum (R2)
-- (`MockTheta.Counterparts.LerchBundleEulerianExplicitLevel`).
#check @MockTheta.ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm
#check @MockTheta.ThirdOrder.R2_single_implies_R2FiniteSumsUHP
#check @MockTheta.ThirdOrder.ramanujanConditions_R2_implies_R2FiniteSumsUHP

-- Row 7.9.7: universal-`σ`, universal-`N₀` explicit-level `(R2)`
-- (`MockTheta.Counterparts.LerchBundleEulerianExplicitLevel`).
#check @MockTheta.SeventeenFunctions.R2_explicit_level_of_principalPart
#check @MockTheta.SeventeenFunctions.R2_explicit_level_forall
#check @MockTheta.SeventeenFunctions.R2_dilated_twenty_explicit_level_of_principalPart
#check @MockTheta.SeventeenFunctions.R2_dilated_twenty_explicit_level_forall
