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

/-!
# Headline aliases

The headline theorems of the formalisation, as aliases with a description in words, followed by
`#check`s of further theorems from all chapters. The aliases add no mathematics.
Statements are authoritative; the descriptions are summaries.

## Main declarations
* `cor_7_10_9` — row 7.10.9: the seventeen functions are Eulerian, holomorphic on the disc and satisfy (R1)–(R3).
* `isMockThetaFull`, `series_isMockThetaFull` — `ThirdOrder.IsMockThetaFull` for the seventeen functions.
* `thm_3_3_1` — row 3.3.1, Watson's transformation.
* `prop_9_4_4` — row 9.4.4, the Bruinier–Funke pairing.
* `thm_9_5_6`, `thm_9_7_1` — rows 9.5.6 and 9.7.1, the core theorem and (R3) for one function.
* `thm_12_4_1` — row 12.4.1, the third order vector on `Γ(216)`.
* `thm_7_7_3`, `thm_7_8_1` — rows 7.7.3 (master theorem) and 7.8.1 ((R1)).

## Numbered statements
None; this file defines aliases of declarations made elsewhere.

Review status: a small number of the mathematical statements were read in full by one person
(see AUTHORS.md). The Lean statements, proofs and docstrings have had no human review. The AI audits are
summarised in `docs/VERIFICATION.md`, and caveats are listed in `docs/KNOWN_DIFFERENCES.md`. Known differences from
the TeX (including the counterpart declarations in `MockTheta/Counterparts/`, the modern
readings of "theta function", "Eulerian", `(R2)` and `(R3)`, and open caveats) are documented in
`docs/KNOWN_DIFFERENCES.md`.
-/

namespace MockTheta.Headline

/-- **Row 7.10.9** (`p6:cor:final`). For each of Ramanujan's seventeen functions `M`, the series
`(TwentyFn.ofSeventeen M).series` (product form for `χ`; it agrees with `M.series` for `‖q‖ < 1`,
`TwentyFn.series_ofSeventeen`) is an Eulerian series, is holomorphic on `‖q‖ < 1`, and satisfies
(R1), (R2) and (R3) with constant `c_M` and with constant `0`, in the normalisations `(γ_M, 1)` and
`(Lγ_M, L)` for every `L > 0` with `K_M ∣ L`.
Reading of "theta function": in (R2) for each root of unity ONE weakly holomorphic form of ONE
half-integral weight `λ` on some `Γ(N')`, `4 ∣ N'`, with multiplier `ν_θ^{2λ}`, compared with the
normalised function `q^γ (M(q^δ) - c)`, with existence of a finite radial limit of the difference
(stronger than Ramanujan's informal bounded-difference phrasing for positive results, a different
predicate as a definition); in (R3) no single form of that class makes the difference radially
bounded at all roots of unity (`SeventeenFunctions.WeaklyHolomorphicCutter`; see `docs/KNOWN_DIFFERENCES.md`,
"Reading of 'theta function'"). For unnormalised, finite-sum, and counterpart statements
see `MockTheta/Headline/AliasesUnnormalised.lean`, `MockTheta/Headline/AliasesFiniteSums.lean`, `MockTheta/Counterparts/Index.lean`, and
`MockTheta/Counterparts/IndexFormalAndExplicitLevel.lean`. -/
alias cor_7_10_9 := MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock

/-- `ThirdOrder.IsMockThetaFull` (Eulerian, holomorphic on the disc, and `RamanujanConditions` for some
`(γ, δ, c)` with `δ > 0`) holds for `(TwentyFn.ofSeventeen M).series`. (R2) and (R3) use ONE weakly
holomorphic form of ONE half-integral weight on `Γ(N')`, `4 ∣ N'`, with multiplier `ν_θ^{2λ}`,
compared with the normalised function (`SeventeenFunctions.WeaklyHolomorphicCutter`), with a finite radial limit
in (R2) and existential normalisation, as in row 7.10.9; see `docs/KNOWN_DIFFERENCES.md`
("Reading of 'theta function'" and row `MockFull.1`) and `MockTheta.Headline.AliasesUnnormalised` /
`MockTheta.Headline.AliasesFiniteSums` for unnormalised and finite-sum predicates. -/
alias isMockThetaFull := MockTheta.ThirdOrder.seventeen_isMockThetaFull

/-- The same for the defining series `SeventeenFn.series` (trinomial form of `χ`). (R2) and (R3) use
ONE weakly holomorphic form of ONE half-integral weight on `Γ(N')`, `4 ∣ N'`, with multiplier
`ν_θ^{2λ}`, compared with the normalised function (`SeventeenFunctions.WeaklyHolomorphicCutter`), with a finite
radial limit in (R2) and existential normalisation; see `docs/KNOWN_DIFFERENCES.md` ("Reading of
'theta function'" and row `MockFull.1`) and `MockTheta.Headline.AliasesUnnormalised` /
`MockTheta.Headline.AliasesFiniteSums` for unnormalised and finite-sum predicates. -/
alias series_isMockThetaFull := MockTheta.ThirdOrder.seventeen_series_isMockThetaFull

/-- **Row 3.3.1** (`p2:thm:watson`). For `Re α > 0` Watson's integral `J₁(α)` converges absolutely and
`e^{α/24} f(e^{-α}) = 2 √(2π/α) e^{-4π²/(3α)} ω(e^{-2π²/α}) + 4 √(3α/(2π)) J₁(α)`, and the same with
`2 √(6α/π) J₁(α)` as the last term. Neither (R2) nor (R3) occurs. -/
alias thm_3_3_1 := MockTheta.ThirdOrder.watson_f_omega

/-- **Row 9.4.4** (`p8:prop:bfcoeff`). For `k = k2/2 ≥ 3/2`, `g ∈ M_k(Γ, λ_g)`, `f ∈ H_{2-k}(Γ, λ_f)` with
`λ_g λ_f = 1` on `Γ` of finite index, and given cusp and coset representatives and singular parts:
the Petersson integrals converge and the Bruinier–Funke pairing `{g, f}` is the finite sum of
products of coefficients at the cusps. Neither (R2) nor (R3) occurs. -/
alias prop_9_4_4 := MockTheta.HarmonicMaass.bruinierFunke_coeff

/-- **Row 9.5.6** (`p8:thm:gor1`). For `F ∈ H_κ(Γ, v)`, `κ = k2/2 ≤ 1/2`, `ξ_κ F ≠ 0`, and `F - h` radially
bounded at every rational: `h - e(c'τ) g` has an exponential singularity in every non-empty open
interval. Reading of "theta function" in (R3): `g` is any weakly holomorphic form of any real
weight, on any subgroup of finite index, with any unitary multiplier (wider than row 7.10.9). -/
alias thm_9_5_6 := MockTheta.HarmonicMaass.R3_core

/-- **Row 12.4.1** (`p14:thm:third`). Each component of the completed third order vector of `ThirdOrder`
transforms with weight `1/2` and exactly the theta multiplier `ν_θ` on `Γ(216)`. Neither (R2) nor
(R3) occurs. -/
alias thm_12_4_1 := MockTheta.ThirdSeventhVectors.Third.vector_principal

/-- **Row 7.7.3** (`p6:thm:master`). Each of the twenty functions has normalised form
`h_M = q^γ (M(q) - c_M)` that is mock modular of weight `1/2` on `Γ(K_M)` with multiplier `ν_θ`; its
completion is `h_M` plus the period integral `g_M^*` of the explicit shadow `g_M = ξ_{1/2} ĥ_M ≠ 0`.
(R1)–(R3) do not occur. -/
alias thm_7_7_3 := MockTheta.SeventeenFunctions.all_seventeen_mockModular

/-- **Row 7.8.1** (`p6:thm:R1`). (R1) for the twenty functions: infinitely many rationals in `(0, 1)` are
exponential singularities of `h_M`; each of them is one of `q^γ M` and of `M`; and infinitely many
rationals are exponential singularities of every dilated form `(Lγ, L)`, `K_M ∣ L`. (For the converse in (b)
see `SeventeenFunctions.R1_singularity_iff`.) No notion of "theta function" occurs. -/
alias thm_7_8_1 := MockTheta.SeventeenFunctions.all_seventeen_R1

/-- **Row 9.7.1** (`p8:thm:gor2`). Despite its name, a theorem about one function `M` under (P1)–(P3)
(some `F ∈ H_{1/2}(Γ, v)`, `ξ F ≠ 0`, `F - h_M` radially bounded): (R3) for `h_M`, `q^γ M`, `M` and `M - c_M`.
Reading of "theta function": any weakly holomorphic form of any real weight, on any subgroup of
finite index, with any unitary multiplier. The seventeen functions: `HarmonicMaass.R3_for_seventeen`,
`HarmonicMaass.R3_full_for_seventeen`, `HarmonicMaass.R3_full_dilated`. The hypothesis `hM` is not used. -/
alias thm_9_7_1 := MockTheta.HarmonicMaass.R3_all_seventeen

#check @cor_7_10_9
#check @isMockThetaFull
#check @series_isMockThetaFull
#check @thm_3_3_1
#check @prop_9_4_4
#check @thm_9_5_6
#check @thm_12_4_1
#check @thm_7_7_3
#check @thm_7_8_1
#check @thm_9_7_1

/-! ## Omitted conjuncts, guarded statements and agreement of total symbols -/

#check @MockTheta.HarmonicMaass.R3_full_for_seventeen
#check @MockTheta.HarmonicMaass.R3_full_for_watson
#check @MockTheta.HarmonicMaass.R3_full_dilated
#check @MockTheta.HarmonicMaass.R3_full_dilated_watson
#check @MockTheta.SeventeenFunctions.R1_singularity_iff
#check @MockTheta.MockThetaConjectures.Hickerson.nine_theta_terms_guarded
#check @MockTheta.MockThetaConjectures.Hickerson.nine_theta_functional_equations_guarded
#check @MockTheta.FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four
#check @MockTheta.HarmonicMaass.slash_of_odd_Gamma0_four
#check @MockTheta.SeventeenFunctions.Fifth.companion_F1_chi1_tendsto_zero

/-! ## Further theorems -/

#check @MockTheta.ThirdOrder.IsMockThetaFull
#check @MockTheta.SeventeenFunctions.all_seventeen_R2
#check @MockTheta.HarmonicMaass.R3_for_seventeen
#check @MockTheta.SeventeenFunctions.R3_unnormalised
#check @MockTheta.HarmonicMaass.dilated_completion_mem_harmonic
#check @MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow
#check @MockTheta.HarmonicMaass.R1_abstract
#check @MockTheta.LerchSums.muTilde_SL2Z
#check @MockTheta.ThirdOrder.thirdOrder_completion
#check @MockTheta.ThirdOrder.thirdOrder_g3_forms
#check @MockTheta.IndefiniteTheta.indefTheta_Slaw
#check @MockTheta.IndefiniteTheta.indefTheta_ab_S
#check @MockTheta.SeventhOrder.H7_modular
#check @MockTheta.SeventhOrder.F7_nonmodularity
#check @MockTheta.FifthOrder.Fifth.G_cancel
#check @MockTheta.FifthOrder.Fifth.F5_modular
#check @MockTheta.FifthOrderVector.Fifth.six_forms_congruence
#check @MockTheta.ThirdSeventhVectors.Seventh.vector_principal
#check @MockTheta.ThirdSeventhVectors.allSeventeen_principal
#check @MockTheta.BaileyChain.rogersRamanujan
#check @MockTheta.BaileyChain.jacobiTripleProduct
#check @MockTheta.FifthOrder.Fifth.hecke_psi0
#check @MockTheta.FifthOrder.Fifth.hecke_psi1
#check @MockTheta.FifthOrder.Fifth.hecke_phi0
#check @MockTheta.FifthOrder.Fifth.hecke_phi1
#check @MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f0
#check @MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f1
#check @MockTheta.MockThetaConjectures.Hickerson.fifth_order_ten_identities
#check @MockTheta.SeventeenFunctions.ramanujan_asymptotic
#check @MockTheta.SeventeenFunctions.FOR.theorem11
#check @MockTheta.SeventeenFunctions.FOR.theorem12

end MockTheta.Headline
