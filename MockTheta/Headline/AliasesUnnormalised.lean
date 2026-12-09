import MockTheta.Headline.Aliases
import MockTheta.ThirdOrder.MockUnnormalised
import MockTheta.ThirdOrder.EtaNotMock
import MockTheta.SeventeenFunctions.R2DilatedTwenty
import MockTheta.SeventeenFunctions.CompanionHol
import MockTheta.HarmonicMaass.R3FiniteSums
import MockTheta.HarmonicMaass.EtaPlusMock

/-!
# Headline aliases: unnormalised predicate, (R3) against finite sums, `f + 1/(q; q)_∞`

Further headline aliases (`MockTheta/Headline/Aliases.lean` is unchanged). The aliases add no
mathematics. "Theta function" means ONE weakly holomorphic form of ONE weight in all of (R2), and in
(R3) except where finite sums are named; see `docs/KNOWN_DIFFERENCES.md`, "Reading of 'theta function'".

## Main declarations
* `isMockThetaUnnormalised` — (R1)–(R3) for each of the seventeen series `M(q)` itself.
* `not_isMockTheta_inv_qPochhammerInf` — `IsMockTheta` does not accept `1/(q; q)_∞`.
* `thm_7_9_7_d` — Theorem 7.9.7(d) for all twenty functions, with a cutter on `Γ₀(N)`.
* `R3_finite_sums` — (R3) against finite sums of forms of different weights (an extension of the TeX).
* `not_isMockTheta_f_add` — `f(q) + 1/(q; q)_∞` is not `IsMockTheta`.
* `MockTheta.HarmonicMaass.R3_abstract` — a clearer name for `R3_all_seventeen`.

## Numbered statements
None; this file defines aliases of declarations made elsewhere.
-/

namespace MockTheta.Headline

/-- Next to `isMockThetaFull`: (R1)–(R3) for each of the seventeen series `M(q)` itself, with cutters `q^α θ`, and no
existential quantifier over a normalisation of `M` (`ThirdOrder.IsMockThetaUnnormalised`). -/
alias isMockThetaUnnormalised := MockTheta.ThirdOrder.seventeen_isMockThetaUnnormalised

/-- The existential normalisation in `IsMockTheta` does not accept the modular form `1/(q; q)_∞`: no
`(γ, δ, c)` works. -/
alias not_isMockTheta_inv_qPochhammerInf := MockTheta.ThirdOrder.not_isMockTheta_inv_qPochhammerInf

/-- **Theorem 7.9.7(d)** for all twenty functions, with a cutter on `Γ₀(N)` with the theta multiplier. -/
alias thm_7_9_7_d := MockTheta.SeventeenFunctions.R2_dilated_twenty_Gamma0

/-- (R3) for the seventeen functions against finite sums `∑ q^{cᵢ} gᵢ` of weakly holomorphic forms of possibly
different real weights. An extension; the tex states (R3) for one form of one weight. -/
alias R3_finite_sums := MockTheta.HarmonicMaass.R3_finite_sums_for_seventeen

/-- `f(q) + 1/(q; q)_∞` is not `IsMockTheta`: the class of Definition 7.2.5 is not closed under adding a
theta function. -/
alias not_isMockTheta_f_add := MockTheta.HarmonicMaass.not_isMockTheta_f_add_inv_qPochhammerInf

end MockTheta.Headline

namespace MockTheta.HarmonicMaass

/-- **Row 9.7.1**: clearer name for `R3_all_seventeen`, which is a theorem about ONE function `M`
under (P1)–(P3). The instances for the seventeen functions are `R3_for_seventeen` and `R3_full_for_seventeen`. -/
alias R3_abstract := R3_all_seventeen

end MockTheta.HarmonicMaass

#check @MockTheta.Headline.isMockThetaFull
#check @MockTheta.Headline.isMockThetaUnnormalised
#check @MockTheta.Headline.not_isMockTheta_inv_qPochhammerInf
#check @MockTheta.Headline.thm_7_9_7_d
#check @MockTheta.Headline.R3_finite_sums
#check @MockTheta.Headline.not_isMockTheta_f_add
#check @MockTheta.HarmonicMaass.R3_abstract
#check @MockTheta.SeventeenFunctions.Fifth.companionHol_eq_companion
