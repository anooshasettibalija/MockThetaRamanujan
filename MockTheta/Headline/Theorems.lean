import MockTheta.Headline.Aliases
import MockTheta.Headline.AliasesUnnormalised
import MockTheta.Headline.AliasesFiniteSums
import MockTheta.HarmonicMaass.RadialBoundTeXReading
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Headline theorems

The main results of the formalisation, one `#check` each, grouped by the Part of the source
document (`mock_theta_unified-6.tex`) they come from. This file declares nothing: it only
displays existing declarations, so each statement shown is the statement proved elsewhere.
The `MockTheta.Headline.*` names are aliases defined in `MockTheta.Headline.Aliases`,
`MockTheta.Headline.AliasesUnnormalised` and `MockTheta.Headline.AliasesFiniteSums`; their
docstrings say in words what each statement means and which reading of Ramanujan's informal
notions ("theta function", "Eulerian") it uses.

The Lean statements are authoritative; the one-line summaries below are not. Known differences
from the TeX are listed in `docs/KNOWN_DIFFERENCES.md`. `MockTheta.Headline.Axioms` prints the
axioms of every declaration shown here.
-/

namespace MockTheta.Headline

/-! ## Ramanujan's three conditions for the seventeen functions

Row 7.10.9: each of the seventeen functions is Eulerian, holomorphic on the unit disc and
satisfies (R1), (R2) and (R3) (`MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock`). -/
#check @cor_7_10_9
#check @isMockThetaFull
#check @series_isMockThetaFull
#check @isMockThetaUnnormalised
#check @isMockThetaFiniteSums

/-! ## Mock modularity, (R1) and (R2)

Row 7.7.3 (master theorem): every normalised function is mock modular of weight `1/2` with an
explicit non-zero shadow. Row 7.8.1: condition (R1). -/
#check @thm_7_7_3
#check @thm_7_8_1
#check @MockTheta.SeventeenFunctions.all_seventeen_R2

/-! ## Condition (R3): harmonic Maass forms

Row 9.5.6 (core theorem), row 9.7.1 (R3 for one function under (P1)–(P3)), row 9.4.4
(Bruinier–Funke pairing), and (R3) for the seventeen functions, also with the TeX reading of
"radially bounded". -/
#check @thm_9_5_6
#check @thm_9_7_1
#check @prop_9_4_4
#check @MockTheta.HarmonicMaass.R3_for_seventeen
#check @MockTheta.HarmonicMaass.R3_for_seventeen_TeX

/-! ## Third order functions: Watson's transformation, row 3.3.1 -/
#check @thm_3_3_1

/-! ## The fifth order mock theta conjectures (Hickerson) -/
#check @MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f0
#check @MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f1

/-! ## Congruence modularity of the vectors

Row 12.4.1: the third order completed vector transforms with the theta multiplier on `Γ(216)`;
the six fifth order forms are modular on `Γ(108000)`. -/
#check @thm_12_4_1
#check @MockTheta.FifthOrderVector.Fifth.six_forms_congruence
#check @MockTheta.ThirdSeventhVectors.allSeventeen_principal

/-! ## Two statements that delimit the definitions

The existential normalisation in `IsMockTheta` does not accept the modular form `1/(q; q)_∞`,
and `f(q) + 1/(q; q)_∞` is not `IsMockTheta`: the class of Definition 7.2.5 is not closed under
adding a modular form. -/
#check @not_isMockTheta_inv_qPochhammerInf
#check @not_isMockTheta_f_add

end MockTheta.Headline
