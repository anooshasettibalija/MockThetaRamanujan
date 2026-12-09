# Status

Status of the formalization, by chapter and section of the blueprint
([`docs/blueprint/blueprint.pdf`](docs/blueprint/blueprint.pdf)). Chapter 1 of the blueprint is
a status register of the text and is not formalized. For each section the table gives the Lean
files that contain the declarations of its numbered statements and the number of those
statements and their status. `closed` means: proved in Lean without `sorry`, with only the
standard axioms, and the statement checked against the blueprint by AI models (see
[`docs/VERIFICATION.md`](docs/VERIFICATION.md)); the remaining differences are listed in
[`docs/KNOWN_DIFFERENCES.md`](docs/KNOWN_DIFFERENCES.md). The declarations of each numbered
statement are listed in [`docs/STATEMENTS.md`](docs/STATEMENTS.md). Lean files are relative to
`MockTheta/`; a section whose statements restate results of another chapter lists the files
where those results are proved. Sections with no formalized statement are marked —.

| Section | Lean file(s) | Status |
|---|---|---|
| **Chapter 2. Lerch Sums, Appell–Lerch Series and the Mordell Integral** | | |
| 2.1 Conventions and ambient setup | `Kernel/SqrtUHP.lean`, `LerchSums/Ambient.lean` | closed (4 statements) |
| 2.2 The Mordell integral `h` | `LerchSums/Mordell.lean` | closed (16 statements) |
| 2.3 The Jacobi theta function `ϑ` | `LerchSums/Theta.lean` | closed (6 statements) |
| 2.4 The Lerch sum `μ` | `LerchSums/Lerch.lean` | closed (5 statements) |
| 2.5 The correction term `R` | `LerchSums/CorrectionR.lean` | closed (8 statements) |
| 2.6 The completed function `μ̃` | `Kernel/SqrtUHP.lean`, `LerchSums/MuTilde.lean` | closed (5 statements) |
| 2.7 Unary theta functions and period integrals | `LerchSums/Period.lean` | closed (8 statements) |
| 2.8 Bridge to Chapter 4: the series `R_{a,b}` | `LerchSums/Rab.lean` | closed (4 statements) |
| 2.9 Summary: what this chapter delivers, and what Lean still needs | — | — |
| **Chapter 3. The Third Order Mock Theta Functions** | | |
| 3.1 Ramanujan's definition and the seven functions | `Kernel/QPoch.lean`, `ThirdOrder/Defs.lean`, `ThirdOrder/MockDef.lean` | closed (3 statements) |
| 3.2 Hecke-type (Appell–Lerch) representations | `ThirdOrder/Appell.lean`, `ThirdOrder/Defs.lean`, `ThirdOrder/Mu.lean` | closed (16 statements) |
| 3.3 Watson's transformation theorem | `ThirdOrder/Watson.lean` | closed (1 statement) |
| 3.4 The vector `F` and its modularity defect | `ThirdOrder/Vector.lean` | closed (4 statements) |
| 3.5 The unary theta vector and its transformations | `ThirdOrder/Theta.lean` | closed (5 statements) |
| 3.6 The defect as a period integral | `LerchSums/Period.lean`, `ThirdOrder/Vector.lean` | closed (4 statements) |
| 3.7 The Eichler integral `G` | `ThirdOrder/Eichler.lean` | closed (4 statements) |
| 3.8 Main theorem | `ThirdOrder/Eichler.lean` | closed (4 statements) |
| 3.9 All seven functions via the Lerch sum | `ThirdOrder/MuRep.lean` | closed (2 statements) |
| 3.10 Dependencies, Lean order, and gaps | — | — |
| **Chapter 4. Indefinite Theta Series** | | |
| 4.1 Setup: indefinite forms of type `(r-1,1)` | `IndefiniteTheta/Defs.lean`, `IndefiniteTheta/Setup.lean` | closed (5 statements) |
| 4.2 The indefinite theta function | `IndefiniteTheta/Defs.lean`, `IndefiniteTheta/Theta.lean` | closed (3 statements) |
| 4.3 Convergence | `IndefiniteTheta/Convergence.lean` | closed (6 statements) |
| 4.4 Elliptic and modular properties | `IndefiniteTheta/Props.lean` | closed (6 statements) |
| 4.5 The characteristic form | `IndefiniteTheta/CharForm.lean` | closed (1 statement) |
| 4.6 Transformations under `O_A^+(ℤ)` | `IndefiniteTheta/Orthogonal.lean` | closed (3 statements) |
| 4.7 What the seventh and fifth order chapters take from here | — | — |
| 4.8 Summary: Lean order and gaps | — | — |
| **Chapter 5. The Seventh Order Mock Theta Functions** | | |
| 5.1 Ramanujan's three functions | `SeventhOrder/Defs.lean` | closed (2 statements) |
| 5.2 Bailey machinery | `BaileyChain/Bailey.lean`, `BaileyChain/Seventh.lean`, `Kernel/SeventhData.lean`, `SeventhOrder/Bailey.lean` | closed (7 statements) |
| 5.3 From Eulerian series to Hecke-type double sums | `SeventhOrder/Hecke.lean` | closed (4 statements) |
| 5.4 The double sums as indefinite theta functions | `SeventhOrder/Indef.lean` | closed (5 statements) |
| 5.5 Reduction of the `β`-part (Zwegers 4.3) | `SeventhOrder/BetaReduce.lean` | closed (1 statement) |
| 5.6 The explicit evaluations | `SeventhOrder/Eval.lean` | closed (5 statements) |
| 5.7 The vector-valued picture and modularity | `SeventhOrder/Vector.lean` | closed (9 statements) |
| 5.8 The period integral (Zwegers 4.6) | `Kernel/UHPPrimitive.lean`, `SeventhOrder/Period.lean` | closed (7 statements) |
| 5.9 Summary: Lean order and gaps | — | — |
| **Chapter 6. The Fifth Order Mock Theta Functions** | | |
| 6.1 Ramanujan's ten fifth order functions | `FifthOrder/Defs.lean` | closed (1 statement) |
| 6.2 Bailey pairs: the machinery, and the four inputs | `BaileyChain/Hypergeom.lean`, `FifthOrder/Bailey.lean` | closed (4 statements) |
| 6.3 From Bailey pairs to Hecke-type double sums | `BaileyChain/FifthHecke.lean`, `FifthOrder/Hecke.lean` | closed (3 statements) |
| 6.4 The two indefinite quadratic forms | `FifthOrder/Indef.lean` | closed (5 statements) |
| 6.5 Reduction of the `β`-part (Zwegers 4.3) | `SeventhOrder/BetaReduce.lean` | closed (1 statement) |
| 6.6 The completion identities | `FifthOrder/Completion.lean` | closed (8 statements) |
| 6.7 The modular transformations | `FifthOrder/Transform.lean` | closed (9 statements) |
| 6.8 The cancellation, and the mock theta conjectures | `FifthOrder/Cancel.lean` | closed (2 statements) |
| 6.9 The remaining two: `χ_0` and `χ_1` | `BaileyChain/ChiRelations.lean` | closed (1 statement) |
| 6.10 Summary, formalization order, and open inputs | — | — |
| **Chapter 7. All Seventeen Functions: Ramanujan's Three Conditions** | | |
| 7.1 Scope of this chapter, and what it does not do | — | — |
| 7.2 Ramanujan's letter, and the three conditions | `SeventeenFunctions/Defs.lean`, Mathlib (`CongruenceSubgroup`) | closed (4 statements) |
| 7.3 The seventeen functions | `Kernel/FifthOrder.lean`, `SeventeenFunctions/Defs.lean`, `SeventhOrder/Defs.lean`, `ThirdOrder/Defs.lean` | closed (7 statements) |
| 7.4 Watson's relations among the seven third order functions | `SeventeenFunctions/Defs.lean` | closed (4 statements) |
| 7.5 Watson's relations for `φ` and `ψ`: a proof from the Lerch calculus | `SeventeenFunctions/WatsonLerch.lean` | closed (11 statements) |
| 7.6 Watson's `χ`-relations | `BaileyChain/ChiRelations.lean`, `SeventeenFunctions/ChiComp.lean` | closed (2 statements) |
| 7.7 The master theorem | `LerchSums/Period.lean`, `SeventeenFunctions/MockModular.lean` | closed (24 statements) |
| 7.8 Condition (R1): exponential singularities | `SeventeenFunctions/R1AndMainCorollary.lean` | closed (3 statements) |
| 7.9 Condition (R2): radial limits | `SeventeenFunctions/ChoiBailey.lean`, `SeventeenFunctions/ExplicitLimits.lean`, `SeventeenFunctions/FOR.lean`, `SeventeenFunctions/R2Cutter.lean` | closed (29 statements) |
| 7.10 Condition (R3): the Griffin–Ono–Rolen theorem | `HarmonicMaass/Core.lean`, `HarmonicMaass/Defs.lean`, `HarmonicMaass/DilatedCompletionsR3.lean`, `HarmonicMaass/Pairing.lean`, `SeventeenFunctions/R1AndMainCorollary.lean` | closed (6 statements) |
| 7.11 Zwegers' vector-valued third order form | `SeventeenFunctions/R1AndMainCorollary.lean` | closed (1 statement) |
| 7.12 Summary, Lean order, and the state of the series | — | — |
| **Chapter 8. Bailey Pairs, Bailey's Lemma and the Bailey Chain** | | |
| 8.1 What this chapter does | — | — |
| 8.2 Basic hypergeometric series | `BaileyChain/Hypergeom.lean`, `Kernel/QPoch.lean` | closed (6 statements) |
| 8.3 The `q`-binomial theorem and its consequences | `BaileyChain/Hypergeom.lean` | closed (7 statements) |
| 8.4 Jackson's terminating very-well-poised `{}_6φ_5` summation | `BaileyChain/Hypergeom.lean` | closed (1 statement) |
| 8.5 Bailey pairs, Bailey's lemma, and the chain | `BaileyChain/Bailey.lean` | closed (7 statements) |
| 8.6 The machine running: Rogers–Ramanujan | `BaileyChain/Bailey.lean` | closed (2 statements) |
| 8.7 Bailey pairs in a base other than `q` | `BaileyChain/Bailey.lean` | closed (1 statement) |
| 8.8 Why the seed pairs are hard | — | — |
| 8.9 The three seventh order pairs | `BaileyChain/Seventh.lean`, `Kernel/SeventhData.lean` | closed (8 statements) |
| 8.10 The four fifth order pairs | `BaileyChain/FifthPairs.lean` | closed (8 statements) |
| 8.11 Andrews' (A1)–(A4) | `BaileyChain/FifthHecke.lean` | closed (8 statements) |
| 8.12 Watson's `χ`-relations | `BaileyChain/ChiRelations.lean` | closed (8 statements) |
| 8.13 Watson's transformation (not the master relation) | `ThirdOrder/Watson.lean` | closed (1 statement) |
| 8.14 Formalization order | — | — |
| 8.15 Verification log | — | — |
| 8.16 Where the series now stands | — | — |
| **Chapter 9. Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing** | | |
| 9.1 What this chapter does | — | — |
| 9.2 Harmonic Maass forms | `HarmonicMaass/Defs.lean`, `HarmonicMaass/DilatedCompletionsR3.lean`, `HarmonicMaass/Harmonic.lean` | closed (11 statements) |
| 9.3 The `ξ`-operator and shadows | `HarmonicMaass/Defs.lean`, `HarmonicMaass/Harmonic.lean` | closed (4 statements) |
| 9.4 The Bruinier–Funke pairing | `HarmonicMaass/Defs.lean`, `HarmonicMaass/Pairing.lean` | closed (5 statements) |
| 9.5 The core theorem | `HarmonicMaass/Core.lean`, `HarmonicMaass/Defs.lean` | closed (7 statements) |
| 9.6 The weight is forced | `HarmonicMaass/Core.lean` | closed (1 statement) |
| 9.7 Ramanujan's condition (R3) | `HarmonicMaass/Core.lean`, `HarmonicMaass/DilatedCompletionsR3.lean` | closed (2 statements) |
| **Chapter 10. Hickerson's Proof of the Fifth Order Mock Theta Conjectures** | | |
| 10.1 Statement of the result | `MockThetaConjectures/MockThetaConj.lean`, `MockThetaConjectures/PhiPsi.lean` | closed (2 statements) |
| 10.2 The theta quotients `j(x,q)`: elementary toolkit | `MockThetaConjectures/Toolkit.lean` | closed (5 statements) |
| 10.3 A functional equation lemma and four theta identities | `MockThetaConjectures/Functional.lean`, `MockThetaConjectures/Riemann.lean`, `MockThetaConjectures/ThetaIds.lean` | closed (14 statements) |
| 10.4 The function `g(x,q)` and its Appell–Lerch form | `MockThetaConjectures/AFunction.lean`, `MockThetaConjectures/PhiPsi.lean` | closed (6 statements) |
| 10.5 The function `B(z)` and a Hecke-type identity for `f_0,f_1` | `MockThetaConjectures/BExpansion.lean`, `MockThetaConjectures/BFunction.lean` | closed (5 statements) |
| 10.6 The nine-theta decomposition of `B` | `MockThetaConjectures/NineTheta.lean` | closed (5 statements) |
| 10.7 Proof of the mock theta conjectures | — | — |
| 10.8 The other eight identities | `BaileyChain/Hypergeom.lean`, `MockThetaConjectures/TenIdentities.lean`, `MockThetaConjectures/TenWatson.lean` | closed (12 statements) |
| **Chapter 11. The Fifth Order Vector Is Congruence-Modular** | | |
| 11.1 What this chapter does | — | — |
| 11.2 Theta functions with characteristics | `FifthOrderVector/Theta.lean` | closed (3 statements) |
| 11.3 The operators `\|γ` and closure | `FifthOrderVector/Theta.lean` | closed (6 statements) |
| 11.4 The six combinations as sums of theta monomials | `FifthOrderVector/FifthFinite.lean` | closed (3 statements) |
| 11.5 Finite index and finite image | `FifthOrderVector/FifthFinite.lean` | closed (7 statements) |
| 11.6 The classical `θ` law on `Γ_0(4)`, proved | `FifthOrderVector/ThetaLaw.lean` | closed (10 statements) |
| 11.7 The congruence property | `FifthOrderVector/Congruence.lean`, `LerchSums/MuTilde.lean` | closed (12 statements) |
| 11.8 What is not claimed | — | — |
| **Chapter 12. The Third and Seventh Order Vectors Are Congruence-Modular** | | |
| 12.1 What this chapter does | — | — |
| 12.2 The derivative of the theta law | `ThirdSeventhVectors/Duality.lean` | closed (5 statements) |
| 12.3 The duality lemma | `ThirdSeventhVectors/Duality.lean` | closed (4 statements) |
| 12.4 The third order | `ThirdSeventhVectors/Duality.lean` | closed (2 statements) |
| 12.5 The seventh order | `ThirdSeventhVectors/Duality.lean` | closed (2 statements) |
| 12.6 `χ` and `ρ` from `f` and `ω` | `ThirdSeventhVectors/Principal.lean` | closed (2 statements) |
| 12.7 `φ` and `ψ` from `f(-q)` | `ThirdSeventhVectors/Principal.lean` | closed (2 statements) |
| 12.8 Watson's `ν` from `ω(q^2)` | `ThirdSeventhVectors/Principal.lean` | closed (2 statements) |
| 12.9 The harmonic Maass form setting, what is claimed, and what is not | `ThirdSeventhVectors/Principal.lean` | closed (3 statements) |

Total: 487 numbered statements, all closed.
