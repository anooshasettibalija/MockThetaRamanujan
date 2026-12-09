import MockTheta.Kernel.Basic
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.ThirdOrder.MockFull
import MockTheta.IndefiniteTheta.Basic
import MockTheta.SeventhOrder.Basic
import MockTheta.FifthOrder.Basic
import MockTheta.SeventeenFunctions.Basic
import MockTheta.BaileyChain.Basic
import MockTheta.HarmonicMaass.Basic
import MockTheta.MockThetaConjectures.Basic
import MockTheta.SeventeenFunctions.CompanionZero
import MockTheta.HarmonicMaass.Symbols
import MockTheta.HarmonicMaass.R3Full
import MockTheta.MockThetaConjectures.NineThetaPoleFree
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic
import MockTheta.SeventeenFunctions.PrincipalPartStability
import MockTheta.SeventeenFunctions.R2Explicit
import MockTheta.Counterparts.OmittedConjunctsRadialLimits
import MockTheta.Counterparts.OmittedConjunctsLaurentKronecker
import MockTheta.Counterparts.OmittedConjunctsThetaIdentities
import MockTheta.Counterparts.OmittedConjunctsConeSums
import MockTheta.Headline.Aliases
import MockTheta.ThirdOrder.MockUnnormalised
import MockTheta.ThirdOrder.EtaNotMock
import MockTheta.SeventeenFunctions.R2DilatedTwenty
import MockTheta.SeventeenFunctions.CompanionHol
import MockTheta.HarmonicMaass.R3FiniteSums
import MockTheta.HarmonicMaass.EtaPlusMock
import MockTheta.HarmonicMaass.R3FiniteSumsWatson
import MockTheta.HarmonicMaass.EtaPlusMockUnnormalised
import MockTheta.Headline.AliasesUnnormalised
import MockTheta.ThirdOrder.MockFiniteSums
import MockTheta.SeventeenFunctions.ChoiBaileyAnnulus
import MockTheta.HarmonicMaass.XiOperatorSharp
import MockTheta.SeventeenFunctions.RedundantHypothesesDropped
import MockTheta.Headline.AliasesFiniteSums
import MockTheta.SeventeenFunctions.EulerianCountable
import MockTheta.SeventeenFunctions.FullClauses
import MockTheta.HarmonicMaass.FullClauses
import MockTheta.Counterparts.FullClausesLerchToFifthOrder
import MockTheta.Counterparts.FullClausesBaileyToVectors
import MockTheta.Counterparts.UnusedHypothesisFree
import MockTheta.Counterparts.WellDefinedAndFormal
import MockTheta.Counterparts.Index
import MockTheta.SeventhOrder.FormalBaileyLimitCorneredPaths
import MockTheta.Counterparts.LerchBundleEulerianExplicitLevel
import MockTheta.Counterparts.IndexFormalAndExplicitLevel
import MockTheta.HarmonicMaass.DirichletCharacterSpaces
import MockTheta.HarmonicMaass.DirichletCharacterIndex
import MockTheta.HarmonicMaass.RadialBoundTeXReading
import MockTheta.HarmonicMaass.RadialBoundTeXIndex
import MockTheta.Headline.Theorems
import MockTheta.Headline.Axioms

/-!
# MockTheta

Root module: imports the whole library, a Lean formalisation of the TeX document on Ramanujan's
mock theta functions (`mock_theta_unified-6.tex`).

Start with `MockTheta/Headline/Theorems.lean`, which displays the main results with `#check`
(their axioms are printed by `MockTheta/Headline/Axioms.lean`). `README.md` describes each
chapter of the TeX and the folder that formalises it; `docs/KNOWN_DIFFERENCES.md` lists the known
differences between the Lean statements and the TeX.
-/
