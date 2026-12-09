import MockTheta.Headline.Theorems
import MockTheta.Headline.Aliases
import MockTheta.Headline.AliasesUnnormalised
import MockTheta.Headline.AliasesFiniteSums
import MockTheta.HarmonicMaass.RadialBoundTeXReading
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Axioms of the headline theorems

`#print axioms` for every declaration displayed in `MockTheta.Headline.Theorems`. Building this
module prints, for each, the axioms it depends on. The expected output is a subset of Lean's
three standard axioms `propext`, `Classical.choice` and `Quot.sound` for every line; no
`sorryAx` and no axiom declared in this repository (there are none).
-/

namespace MockTheta.Headline

#print axioms cor_7_10_9
#print axioms isMockThetaFull
#print axioms series_isMockThetaFull
#print axioms isMockThetaUnnormalised
#print axioms isMockThetaFiniteSums
#print axioms thm_7_7_3
#print axioms thm_7_8_1
#print axioms MockTheta.SeventeenFunctions.all_seventeen_R2
#print axioms thm_9_5_6
#print axioms thm_9_7_1
#print axioms prop_9_4_4
#print axioms MockTheta.HarmonicMaass.R3_for_seventeen
#print axioms MockTheta.HarmonicMaass.R3_for_seventeen_TeX
#print axioms thm_3_3_1
#print axioms MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f0
#print axioms MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f1
#print axioms thm_12_4_1
#print axioms MockTheta.FifthOrderVector.Fifth.six_forms_congruence
#print axioms MockTheta.ThirdSeventhVectors.allSeventeen_principal
#print axioms not_isMockTheta_inv_qPochhammerInf
#print axioms not_isMockTheta_f_add

end MockTheta.Headline
