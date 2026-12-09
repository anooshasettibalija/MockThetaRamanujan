import MockTheta.Headline.AliasesUnnormalised
import MockTheta.ThirdOrder.MockFiniteSums
import MockTheta.SeventeenFunctions.ChoiBaileyAnnulus
import MockTheta.HarmonicMaass.XiOperatorSharp
import MockTheta.SeventeenFunctions.RedundantHypothesesDropped

/-!
# Headline aliases: finite-sum predicates and statements without unused hypotheses

Further headline aliases and `#check`s (`MockTheta/Headline/Aliases.lean` statements are
unchanged). The aliases add no mathematics.

## Main declarations
* `isMockThetaFiniteSums` — the finite-sum predicate `ThirdOrder.IsMockThetaFiniteSums` for the seventeen series.
* `not_isMockThetaFiniteSums_inv_qPochhammerInf` — the finite-sum predicate excludes `1/(q; q)_∞`.
* `seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums` — it holds for `M(q) + 1/(q; q)_∞`.
* `seventeen_dilated_finiteSums` — dilated (R1)–(R3) with finite-sum cutters.
* `qPochhammer_neg_shift_guarded` — annulus-guarded `qPochhammer_neg_shift`.
* `xi_of_harmonic_summable` — `HarmonicMaass.xi_of_harmonic` without the unused `hN4`, with `0 ≤ k2`.

## Numbered statements
None; this file defines aliases of declarations made elsewhere.
-/

namespace MockTheta.Headline

/-- Each of the seventeen series satisfies `ThirdOrder.IsMockThetaFiniteSums`, the unnormalised predicate
in which `(R2)` and `(R3)` use finite sums `∑ e(cᵢ τ) gᵢ(τ)` of weakly holomorphic forms of possibly
different real weights. Its `(R2)` is weaker and its `(R3)` stronger than in Definition 7.2.5;
see `docs/KNOWN_DIFFERENCES.md`. -/
alias isMockThetaFiniteSums := MockTheta.ThirdOrder.seventeen_isMockThetaFiniteSums

/-- The finite-sum predicate excludes the modular form `1/(q; q)_∞`. -/
alias not_isMockThetaFiniteSums_inv_qPochhammerInf :=
  MockTheta.ThirdOrder.not_isMockThetaFiniteSums_inv_qPochhammerInf

/-- Unlike the single-weight predicates, the finite-sum predicate holds for `M(q) + 1/(q; q)_∞`
for each of the seventeen functions `M`. Closure of the predicate under adding other forms is
not proved. -/
alias seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums :=
  MockTheta.ThirdOrder.seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums

/-- Dilated `(R1)–(R3)` with finite-sum cutters for all seventeen functions. -/
alias seventeen_dilated_finiteSums :=
  MockTheta.ThirdOrder.seventeen_dilated_ramanujanConditionsFiniteSums

/-- Annulus-guarded `qPochhammer_neg_shift` with `Summable` proofs on both sides of the
`₂ψ₂` and `₁ψ₁` reversal identities (a guarded companion of the original statement, whose equalities
outside the annulus hold only because both `tsum`s are `0`). -/
alias qPochhammer_neg_shift_guarded := MockTheta.SeventeenFunctions.qPochhammer_neg_shift_guarded

/-- Strengthened `HarmonicMaass.xi_of_harmonic` concluding explicit `Summable` of the non-holomorphic
`f⁻` series, dropping the unused `hN4` hypothesis and weakening `3 ≤ k2` to `0 ≤ k2`. -/
alias xi_of_harmonic_summable := MockTheta.HarmonicMaass.xi_of_harmonic_summable

end MockTheta.Headline

#check @MockTheta.Headline.isMockThetaFiniteSums
#check @MockTheta.Headline.not_isMockThetaFiniteSums_inv_qPochhammerInf
#check @MockTheta.Headline.seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums
#check @MockTheta.Headline.seventeen_dilated_finiteSums
#check @MockTheta.Headline.qPochhammer_neg_shift_guarded
#check @MockTheta.Headline.xi_of_harmonic_summable
#check @MockTheta.ThirdOrder.R2_finite_sums_for_seventeen
#check @MockTheta.ThirdOrder.R2_finite_sums_dilated
#check @MockTheta.ThirdOrder.R2FiniteSums.add_whf
#check @MockTheta.ThirdOrder.R3FiniteSums.add_whf
#check @MockTheta.SeventeenFunctions.twoPsiTwo_reversal_guarded
#check @MockTheta.SeventeenFunctions.onePsiOne_reversal_guarded
#check @MockTheta.HarmonicMaass.xiOperator_const_mul
#check @MockTheta.HarmonicMaass.xiOperator_slash_clean
#check @MockTheta.SeventeenFunctions.Rab_radial_limit_rational_clean
#check @MockTheta.SeventeenFunctions.seventh_R2_explicit_part1_clean
#check @MockTheta.SeventeenFunctions.RamanujanConditions.addConst_clean
#check @MockTheta.SeventeenFunctions.Theta.extSymbol_eq_one_clean
#check @MockTheta.SeventeenFunctions.R2_unnormalised_clean
