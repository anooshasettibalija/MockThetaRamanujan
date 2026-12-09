# Known differences between the Lean statements and the TeX

This file lists every known difference between the Lean statements and definitions of the
library and the blueprint ([`blueprint/blueprint.pdf`](blueprint/blueprint.pdf)). Read it before
relying on a statement. Lean checks the proofs; nothing checks automatically that a definition or
statement means what the TeX means.

Row numbers such as `9.7.2` are the numbered statements listed in [`STATEMENTS.md`](STATEMENTS.md) (`chapter.section.n`);
labels such as `p8:lem:Fminusradial` are TeX labels; "l. N" is a line of the original TeX (see
[`blueprint/README.md`](blueprint/README.md) for the offset to `blueprint.tex`).

## How the differences were found and handled

* An AI fidelity audit compared the Lean statements with the TeX and flagged 168 of 490 entries.
  Each flagged entry was triaged and re-checked against the TeX and the Lean code.
* **The original statements are unchanged.** Where an original statement is weaker than the TeX,
  has an unused hypothesis, or depends on a junk value, the difference still holds for it.
  Corrections are separate declarations placed next to the originals ("counterparts"). Every one
  of the 168 entries has such declarations.
* The counterparts are in `SeventeenFunctions/FullClauses`, `HarmonicMaass/FullClauses`,
  `Counterparts/FullClausesLerchToFifthOrder`, `Counterparts/FullClausesBaileyToVectors`,
  `Counterparts/UnusedHypothesisFree`, `Counterparts/WellDefinedAndFormal` (all imported by
  `MockTheta/Counterparts/Index.lean`), and `SeventeenFunctions/EulerianCountable`,
  `SeventhOrder/FormalBaileyLimitCorneredPaths` (17 public declarations) and
  `Counterparts/LerchBundleEulerianExplicitLevel` (14 public declarations), imported by
  `MockTheta/Counterparts/IndexFormalAndExplicitLevel.lean`. All of them compile without `sorry`
  and use only `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`).
* A second, independent AI audit, by a model that did not write the code, checked the 142
  counterpart entries added after the first audit. Verdict: **faithful with caveats** — 60
  FAITHFUL, 78 STRONGER (as claimed), 2 WEAKER (`5.2.6`, `9.2.4`), 2 DIFFERENT (`3.1.1`,
  `MockFull.1`), 0 VACUOUS; findings 0 high, 2 medium, 10 low. Every finding is either covered
  by further declarations or documented in the entries below.
* **Review status:** no human review beyond the author's reading in full of a small number of the
  mathematical statements (see [`AUTHORS.md`](../AUTHORS.md)); the audits were done by AI models
  (see [`VERIFICATION.md`](VERIFICATION.md)).

### Classification of the 168 flagged entries

For the original statements:

* 26 entries are fully covered by counterparts and 11 in part (listed under "Covered by added
  declarations" / "Covered in part" in each chapter);
* 76 original statements are weaker than the TeX: a clause is omitted, or an identity of formal
  power series or rational functions is proved for complex numbers (mostly Chapters 5 and 8).
  The missing clause needed a new proof, was hidden inside an unchanged definition, or was not
  attempted in the original statement; the counterparts add it;
* 42 original statements have an unused hypothesis that the TeX also has or implies (harmless);
* 8 are sensitive to Lean's totalised functions (7 junk values, 1 total function), and 5 others
  are a choice of definition or bookkeeping.

All 131 entries of the last three groups have counterparts as described in each entry.

### What "closed" means

A `closed` row of `STATEMENTS.md` means: faithful statement (as far as reviewed by AI models),
compiling proof, standard axioms. It does **not** mean externally verified.

## Cross-cutting conventions

### Lean's total functions

Lean's division, sums and integrals are total: `x / 0 = 0` and `0⁻¹ = 0`; `tsum` (`∑'`) of a
non-summable family is `0`; the Bochner integral `∫` of a non-integrable function is `0`;
`jacobiSym` and the slash operators are defined for all arguments. A statement may therefore be
true outside the TeX domain only through these conventions. Each such case is listed: junk values
in the chapter entries, and the clean counterparts that drop a guard in the tables below.

### Clean counterparts that drop a guard

All clean or strengthened declarations below drop a domain, cone, disc, pole, coprimality,
integrability, or level guard that the TeX assumes. They are valid, formally stronger Lean
theorems, but outside the TeX domain they hold **only as statements about Lean's totalised sums
(`tsum`), Bochner integrals (`∫`), division-by-zero (`0⁻¹ = 0`), Jacobi symbols, and slash
operators**. Every such declaration is listed here. The same applies to all clean statements that
drop `0 < τ.im` (or `0 < z.im`), a cone/domain condition, `‖q‖ < 1`, `x ≠ 0` / `x ∉ q^ℤ`,
`u, v ∉ Λ`, `Nat.Coprime`, `IntegrableOn`, `Odd k2 → γ ∈ Γ₀(4)`, or `Odd k2 → 4 ∣ N`.

**Group A — ten dropped-guard clean statements singled out by the second audit:**

| Row | Declaration | File | Dropped guard & totalisation mechanism |
|---|---|---|---|
| `10.4.3` | `MockThetaConjectures.Hickerson.g_rank_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hq1 : ‖q‖ < 1` as well as `x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k` in conjunct 1 (totalised `tsum`, `0⁻¹ = 0`, division by `0` at poles; `g 0 q = 0` follows). |
| `11.6.4` | `FifthOrderVector.Theta.jacobi_reciprocity_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hcop : Nat.Coprime m n` (totalised `jacobiSym`; both sides are `0` when `gcd(m, n) > 1`). |
| `9.3.2` | `HarmonicMaass.xiOperator_slash_clean` (and standalone `HarmonicMaass.xiOperator_const_mul`) | `MockTheta/HarmonicMaass/XiOperatorSharp.lean` | Conjunct 2 drops `Odd k2 → γ ∈ Γ₀(4)` (totalised `slash`/`slashFactor`); conjunct 4 (`xiOperator_const_mul`) drops `ContDiffOn ℝ ∞ f uhp` and `τ ∈ uhp` (totalised Wirtinger derivative). |
| `2.4.5` | `Extras.Guarded2.lerchMu_tau_add_one_clean` | `MockTheta/Counterparts/WellDefinedAndFormal.lean` | Drops `hu : u ∉ lattice τ` and `hv : v ∉ lattice τ` (totalised division by `0` at lattice points; guarded version `lerchMu_tau_add_one_guarded` also provided). |
| `4.4.1` | `IndefiniteTheta.indefThetaZ_elliptic_clean` | `MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean` | Drops `hc₀ : F.Q c₀ < 0`, `hc₁`, `hc₂` (cone membership), and replaces `hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂` with `hτ : 0 < τ.im` (totalised `tsum` outside cone/domain). |
| `4.4.1` | `IndefiniteTheta.indefThetaZ_neg_clean` | `MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean` | Drops `hc₀`, `hc₁`, `hc₂` (cone membership) and `hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂` (including `0 < τ.im`; totalised `tsum`). |
| `4.4.1` | `IndefiniteTheta.indefThetaZ_T_clean` | `MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean` | Drops `hc₀`, `hc₁`, `hc₂` (cone membership) and `hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂` (including `0 < τ.im`; totalised `tsum`). |
| `4.5.1` | `IndefiniteTheta.indefTheta_ab_add_int_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hc₀`, `hc₁`, `hc₂` (cone membership), `ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂`, and `hτ : 0 < τ.im` (totalised `tsum`). |
| `4.6.2` | `IndefiniteTheta.indefTheta_OA_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hc₁`, `hc₂` (cone membership) and `hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂` (including `0 < τ.im`; totalised `tsum`). |
| `4.6.3` | `IndefiniteTheta.indefTheta_ab_OA_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hc₁`, `hc₂` (cone membership) and `hτ : 0 < τ.im` (totalised `tsum`). |

**Group B — All other clean/strengthened declarations dropping `0 < τ.im` (or `0 < z.im`), `‖q‖ < 1`, `4 ∣ N`, or `IntegrableOn` (totalised outside the TeX domain):**

| Row | Declaration | File | Dropped guard & totalisation mechanism |
|---|---|---|---|
| `2.2.12` | `LerchSums.mordellH_even_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised Bochner integral `∫`). |
| `2.3.4` | `LerchSums.jacobiTheta_add_one_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.3.4` | `LerchSums.jacobiTheta_add_tau_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.3.4` | `LerchSums.jacobiTheta_neg_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.3.4` | `LerchSums.jacobiTheta_tau_add_one_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.4.3` | `LerchSums.theta_eq_altSum_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.5.8` | `LerchSums.correctionR_add_one_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.5.8` | `LerchSums.correctionR_neg_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.5.9` | `LerchSums.correctionR_tau_add_one_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.7.2` | `LerchSums.unaryTheta_add_one_left_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.7.2` | `LerchSums.unaryTheta_add_one_right_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.7.2` | `LerchSums.unaryTheta_neg_neg_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `2.7.2` | `LerchSums.unaryTheta_tau_add_one_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `3.5.2` | `ThirdOrder.thirdOrderTheta_eq_unaryTheta_clean` | `MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean` | Drops `hz : 0 < z.im` (totalised `tsum`). |
| `5.6.4` | `SeventhOrder.sigma_swap_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `0 < τ.im` (totalised `tsum`). |
| `6.6.4` | `FifthOrder.Fifth.inner_theta_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `0 < τ.im` (totalised `tsum`). |
| `6.6.7` | `FifthOrder.R_periodic_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `6.7.1` | `FifthOrder.Fifth.b_shift_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hτ : 0 < τ.im` (totalised `tsum`). |
| `6.7.2` | `FifthOrder.Fifth.T_rule_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `0 < τ.im` (totalised `tsum`). |
| `8.12.9` | `BaileyChain.Fifth.phi1_closing_clean` | `MockTheta/Counterparts/FullClausesBaileyToVectors.lean` | Drops `hq1 : ‖q‖ < 1` (replaces `0 < ‖q‖ ∧ ‖q‖ < 1` with `q ≠ 0`; totalised `tsum` for `‖q‖ ≥ 1`). |
| `9.3.3` | `HarmonicMaass.xi_of_harmonic_summable` | `MockTheta/HarmonicMaass/XiOperatorSharp.lean` | Drops `hN4 : Odd k2 → 4 ∣ N` (totalised `slash` for odd `k2` when `4 ∤ N`). |
| `9.3.3` | `HarmonicMaass.xi_of_harmonic_complete` | `MockTheta/HarmonicMaass/FullClauses.lean` | Drops `hN4 : Odd k2 → 4 ∣ N` (totalised `slash` for odd `k2` when `4 ∤ N`). |
| `9.4.1` | `HarmonicMaass.petersson_props_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hΓ : Γ.FiniteIndex` and the two `IntegrableOn` hypotheses in conjunct 1 (totalised Bochner integral `∫` in `petersson`). |
| `11.7.10` | `FifthOrderVector.Theta.sum_congruence_clean` | `MockTheta/Counterparts/UnusedHypothesisFree.lean` | Drops `hNpos : 0 < N`, `hNeven : Even N`, and `hMpos : 0 < M` (when `r = 0, N = M = 1`, `γ ∈ Γ(2) ⊄ Γ₀(4)` evaluates totalised `nuTheta γ` on `0 = nuTheta γ * sqrtBranch (...) * 0`). |

*(For completeness, nine additional declarations in `MockTheta/Counterparts/UnusedHypothesisFree.lean` drop `hτ : 0 < τ.im` without
relying on totalisation: `LerchSums.residue_mordell_integrand_clean` (row `2.2.5`), `LerchSums.quasiPeriodic_fourierCoeff_rec_clean`,
`LerchSums.quasiPeriodicSpace_eq_zero_of_fourierCoeff_clean`, `LerchSums.quasiPeriodicSpace_finrank_le_clean`,
`LerchSums.quasiPeriodicSpace_one_eq_smul_clean` (row `2.3.3`), and `LerchSums.lerchTerm_simple_pole_clean` (row `2.4.1`) hold
genuinely for all `τ ∈ ℂ`; `LerchSums.lerchSeriesExcept_continuousOn_clean`,
`LerchSums.lerchSeriesExcept_differentiableOn_u_clean`, and `LerchSums.lerchSeriesExcept_differentiableOn_diag_clean` (row `2.4.1`)
already enforce `0 < τ.im` via membership in `lerchDomainExcept n₀`.)*

### Reading of "theta function" and of Ramanujan's conditions

Ramanujan's letter does not define "theta function", "Eulerian series" or the exact strength of
(R2) and (R3). Whether any of the readings below is what Ramanujan meant is not a question Lean
can answer. **A human mathematician must judge the reading.**

- **In (R2) and (R3) of Definition 7.2.5** (`RamanujanConditions`, `WeaklyHolomorphicCutter`) a
  theta function is ONE weakly holomorphic form of ONE half-integral weight, with multiplier
  `ν_θ^{2λ}` on some `Γ(N')`, `4 ∣ N'`, and it is compared with the normalised function
  `q^γ(M(q^δ) - c)`. This is the reading of the paper (l. 16162–16184) and of
  Griffin–Ono–Rolen / BFOR: weakly holomorphic modular forms. (R2) and (R3) are proved for this
  reading. The unnormalised (BFOR) statements are `all_seventeen_R1`(b), `R2_explicit`,
  `R3_unnormalised` / `R3_full_for_seventeen`, and, together,
  `ThirdOrder.seventeen_isMockThetaUnnormalised`.
- **This class is not closed under addition.** `1/(q; q)_∞ = q^{1/24}/η` is a weakly holomorphic
  form up to a power of `q`, and `f(q) + 1/(q; q)_∞` satisfies the conditions in no normalisation
  (`HarmonicMaass.not_isMockTheta_f_add_inv_qPochhammerInf`; for all seventeen functions,
  `HarmonicMaass.not_ramanujanConditions_add_inv_qPochhammerInf`): (R2) fails, because at one
  cusp there are exponential parts of two weights. The same for `IsMockThetaFull` and for the
  unnormalised predicate, all seventeen functions:
  `HarmonicMaass.not_isMockThetaFull_add_inv_qPochhammerInf`,
  `HarmonicMaass.not_isMockThetaUnnormalised_add_inv_qPochhammerInf`. So "mock theta plus theta"
  need not be a mock theta function under this reading.
- **Finite sums of weakly holomorphic forms.** (R3) is also proved against finite sums
  `∑ e(cᵢτ) gᵢ`, `cᵢ ∈ ℝ`, of weakly holomorphic forms of possibly different real weights, on any
  subgroups of finite index, with any unitary multipliers (`HarmonicMaass/R3FiniteSums.lean`,
  `HarmonicMaass/R3FiniteSumsWatson.lean`: `HarmonicMaass.R3_core_finite_sums`,
  `R3_finite_sums_for_seventeen`, `R3_finite_sums_for_watson`, `R3_finite_sums_dilated`,
  `R3_finite_sums_dilated_watson`). This is STRONGER than the TeX (R3).
  `ThirdOrder/MockFiniteSums.lean` adds a predicate in which both clauses use such finite sums:
  `ThirdOrder.R2FiniteSums` (cutters `∑ e(αᵢτ) gᵢ`, `αᵢ ∈ ℚ`, finite radial limit),
  `ThirdOrder.R3FiniteSums`, `ThirdOrder.IsMockThetaFiniteSums` (unnormalised, for `F(q)`
  itself) and `ThirdOrder.RamanujanConditionsFiniteSums` (normalised). Its (R2) is WEAKER than
  the (R2) of Definition 7.2.5 (more cutters: any real weight, non-congruence subgroups, any
  unitary multiplier, sums; the TeX class explicitly excludes non-congruence subgroups, l. 16167),
  and is implied by it (`MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean`:
  `ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm`,
  `ThirdOrder.R2_single_implies_R2FiniteSumsUHP`, the implication itself, and its corollary
  `ThirdOrder.ramanujanConditions_R2_implies_R2FiniteSumsUHP`, which assumes all of
  `RamanujanConditions`); its (R3) is STRONGER. Proved: the seventeen functions satisfy it
  (`seventeen_isMockThetaFiniteSums`; (R2) with one cutter, `R2_finite_sums_for_seventeen`;
  dilated: `R2_finite_sums_dilated` for every `L > 0`,
  `seventeen_dilated_ramanujanConditionsFiniteSums` for `K_M ∣ L`); `1/(q; q)_∞` does not
  (`not_isMockThetaFiniteSums_inv_qPochhammerInf`, via (R3)); and `M(q) + 1/(q; q)_∞` does, for
  each of the seventeen `M` (`seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums`). Closure of
  (R2) and (R3) themselves under adding one form `e(βτ) h(τ)`: `R2FiniteSums.add_whf` (`β ∈ ℚ`),
  `R3FiniteSums.add_whf` (`β ∈ ℝ`), `R2FiniteSums.add`. Closure of the whole predicate under
  adding forms is NOT proved in general (Eulerian shape and (R1) of the sum are not addressed),
  only for the seventeen sums above. Vacuity checks (scratch Lean files, not in the repository):
  constants fail (R3) with `n = 0`; `0` satisfies (R2) with `n = 0`, and so does every `F` with a
  radial limit at every root of unity, so (R2) alone excludes little; no function is proved to
  fail `R2FiniteSums`. This is an extension beyond the TeX and a different reading of "theta
  function"; the single-weight predicates `IsMockTheta`, `IsMockThetaFull` and
  `IsMockThetaUnnormalised` are unchanged.
- **The existential normalisation** in `IsMockTheta` does not accept `1/(q; q)_∞`: no
  `(γ, δ, c)` works (`ThirdOrder.not_isMockTheta_inv_qPochhammerInf`). Nothing is proved about
  other modular forms.
- **Eulerian clause.** `ThirdOrder.IsMockTheta` omits the Eulerian-series clause;
  `ThirdOrder.IsMockThetaFull` restores it, and `seventeen_series_isMockThetaFull` proves it for
  the seventeen defining series. The clause is a shape condition only: `IsEulerian` holds for
  `0`, for `1` and for every natural number `n` (`SeventeenFunctions.isEulerian_zero`,
  `isEulerian_one`, `isEulerian_natCast` in `SeventeenFunctions/EulerianCountable.lean`), as for
  the class of the TeX, so it excludes little. It does not hold for every constant: every Eulerian
  function agrees on `‖q‖ < 1` with one of countably many functions
  (`SeventeenFunctions.eulerian_countable_on_disc`), only countably many constants are Eulerian
  (`SeventeenFunctions.countable_isEulerian_const`), so some constant is not
  (`SeventeenFunctions.exists_const_not_isEulerian`). The reason is that an `EulerianTerm` is fixed
  by integers, natural numbers and roots of unity (`SeventeenFunctions/Defs.lean`,
  `EulerianFactor`, `EulerianTerm`; TeX l. 16090–16118 uses the same data, so the TeX class is
  countable too; that is not a Lean statement). The set of Eulerian functions `ℂ → ℂ` itself is
  not countable, since nothing is required for `‖q‖ ≥ 1`. The module docstring of
  `ThirdOrder/MockDef.lean` ("the requirement ... is not formalized") refers to `IsMockTheta`;
  the clause is formalized in `IsMockThetaFull`.

### Headline theorems

Of the headline rows in `MockTheta/Headline/Aliases.lean`:

- `7.10.9` (`cor_7_10_9`), `isMockThetaFull` and `series_isMockThetaFull` use the single-weight
  normalised reading of (R2)/(R3) (see the reading of "theta function" above; for unnormalised
  and finite-sum predicates see `Headline/AliasesUnnormalised.lean` and
  `Headline/AliasesFiniteSums.lean`);
- `7.7.3` and `9.4.4` are listed in their chapters (omitted remark/secondary clauses; `9.4.4`
  also takes cusp/coset representatives and singular parts as inputs); counterparts:
  `SeventeenFunctions.all_seventeen_mockModular_full`, `HarmonicMaass.bruinierFunke_coeff_exists`;
- `7.8.1` (`all_seventeen_R1`) omits the converse direction in part (b), supplied separately by
  `SeventeenFunctions.R1_singularity_iff`;
- `9.7.1` (`R3_all_seventeen`) keeps its unused hypothesis `hM` (original statement kept
  unchanged); counterpart `HarmonicMaass.R3_abstract_clean`.

Four headline aliases were not compared by the first audit; they were compared by an AI model
reading the Lean and the TeX (not independent of the code's authorship):

- 3.3.1 `watson_f_omega`: MATCH for both equalities (integrand, `q₁^{4/3} = e^{-4β/3}`,
  `ω(q₁²)`, branches); the Lean also proves absolute convergence (STRONGER by that clause).
- 9.4.4 `bruinierFunke_coeff`: WEAKER in form. Cusp representatives, widths, coset
  representatives and singular parts are hypotheses (they exist: used in the proof of 9.4.6),
  `c⁺(ν)` is written as `(P i).coeff ν` (equal by 9.2.12(c)), and the last sentence (weights
  `h_α/m > 0`) is omitted. STRONGER in two points: duality is assumed on `Γ` only, and
  convergence of the integrals is concluded.
- 12.4.1 `Third.vector_principal`: MATCH. The definitions of `𝐇 = 𝐅 - 𝐆`, of `𝐆` and of
  `G₀, G₁, G₂` were compared with the TeX too.
- 7.7.3 `all_seventeen_mockModular`: MATCH for the main sentence (group `Γ(K_M)`, `ν_θ`,
  `ĥ = h + g*`, `ξ ĥ = g`, `g ≠ 0`, `δ = 1`); `γ`, `c_M`, `K_M` and all twenty rows of
  `shadowFn` agree with the TeX (l. 17365–17370, 17673–17718). WEAKER by two sentences proved
  elsewhere: the dilate on `Γ₁(L²)` (7.7.28) and "(R1)–(R3) hold for `h_M` iff for `q^γ M`"
  (7.7.5). `g_M` is a linear combination of unary thetas by definition of `shadowFn`, not by a
  clause of the theorem.

### Definitions re-derived from the TeX

245 definitions were listed for re-derivation from the TeX by an AI model; for 204 of them the
result is 200 MATCH, 2 MISMATCH, 2 UNCLEAR. The two mismatches are
`HarmonicMaass.RadiallyBoundedAt` (Chapter 9) and `SeventhOrder.heckeSum` (Chapter 5, row
`5.3.2`); the two unclear cases are `FifthOrder.Bailey.IsPair` (Chapter 6) and
`HarmonicMaass.IsMockModular` (Chapter 9). Each is described in its chapter.

### Duplicates

- `Extras.Guarded2.isEulerian_zero` and `Extras.Guarded2.isEulerian_one` duplicate
  `SeventeenFunctions.isEulerian_zero` and `SeventeenFunctions.isEulerian_one`
  (`MockTheta/SeventeenFunctions/EulerianCountable.lean`).
- `FifthOrder.Fifth.hecke_psi0_disk`, `hecke_psi1_disk`, `hecke_phi0_disk`, `hecke_phi1_disk`
  (`MockTheta/Counterparts/FullClausesBaileyToVectors.lean`, row `8.11.1`) are exact duplicates
  of `FifthOrder.Fifth.hecke_psi0_disc`, `hecke_psi1_disc`, `hecke_phi0_disc`, `hecke_phi1_disc`
  (`MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean`, row `6.3.6`).
- Not duplicates: `Extras.Guarded2.isEulerian_countable` and
  `SeventeenFunctions.eulerian_countable_on_disc` are **not identical statements**:
  `Guarded2.isEulerian_countable` proves that the set of restrictions
  `{f : {q : ℂ // ‖q‖ < 1} → ℂ | ∃ M, IsEulerian M ∧ ∀ q, f q = M q}` is countable, whereas
  `SeventeenFunctions.eulerian_countable_on_disc` proves
  `∃ S : Set (ℂ → ℂ), S.Countable ∧ ∀ M, IsEulerian M → ∃ F ∈ S, ∀ q, ‖q‖ < 1 → M q = F q`
  (existence of a countable set `S` containing a representative). Both statements are correct.
  `MockTheta/Counterparts/Index.lean` does not import `MockTheta.SeventeenFunctions.EulerianCountable`
  (those `SeventeenFunctions.*` names resolve via `import MockTheta`);
  `MockTheta/Counterparts/IndexFormalAndExplicitLevel.lean` imports it alongside
  `MockTheta.Counterparts.Index`.

### Corrections to statements in the audit material

The audit reports contained some claims that are wrong. The corrections are recorded in the
chapters (rows `6.2.5`, `6.9.2`, `7.9.7`, `9.2.3`/`9.2.4`, `10.6.3`, and the standing hypothesis
of Chapter 8).

## Open items

None of these changes a statement.

- Limits of the independent AI statement audit of `SeventhOrder/FormalBaileyLimitCorneredPaths`,
  `Counterparts/LerchBundleEulerianExplicitLevel`, `HarmonicMaass/DirichletCharacterSpaces` and
  `HarmonicMaass/RadialBoundTeXReading` (verdict faithful with caveats; 0 high, 0 medium, 8 low
  findings, all wording or attribution, addressed in the entries of this file): older definitions
  these modules use were taken at face value, the 52 auxiliary declarations were compared with
  their docstrings only, the proofs of the long theorems were not read line by line (they are
  checked by the kernel), and the numerical counterexamples and paper arguments for rows `4.5.1`
  and `9.2.4` were not re-run. No human has reviewed these modules.
- Human mathematical review of the repository: beyond the author's reading in full of a small
  number of the mathematical statements, no human has reviewed the codebase.
- Questions Lean cannot settle: whether the modern readings of "theta function", "Eulerian
  series", and `(R2)`/`(R3)` are what the TeX and Ramanujan meant.
- The original `HarmonicMaass.RadiallyBoundedAt` and the original 9.5.3 / 9.7.2 statements are
  kept unchanged and are still weaker than the TeX for discontinuous `Φ`; the TeX-strength
  statements are the `…_TeX` declarations in `HarmonicMaass/RadialBoundTeXReading` (Chapter 9).
- Row `4.5.1`: the guards of `indefTheta_ab_add_dual`, `_neg`, `_T` are unnecessary but kept (no
  `_clean` versions); that `indefTheta_ab_S` does not need `hτ` and `hc₀` is a paper argument
  only.
- Row `9.2.4`: "every non-degenerate guarded space is a Dirichlet space" is checked in Lean only
  for `Γ₁(N)`, and only in a scratch file outside the repository; for `Γ₀(N)` it is a paper proof.
- Kernel checkers: the independent kernel checker `nanoda` was not built or run (no Rust
  toolchain on the build machine). `lean4lean` (built from its source repository at the
  `v4.36.0` toolchain) accepted the 144 submodules and crashed on the root re-export module
  `MockTheta` according to the logs of an interrupted run; that full run was not repeated (the
  independent audit ran `lean4lean` on four modules only). The `lean4lean` found in the toolchain's
  `bin` directory fails on these `.olean` files with "incompatible header" (exit 1). Lean's own
  `leanchecker` (not `lean4lean`) was run on every module (see `VERIFICATION.md`).

# Differences by chapter

Each entry names the row, the original Lean declarations (kept unchanged), the kind of difference, and the declarations that add what is missing. `MockFull.1` (the predicate `IsMockThetaFull`) is listed with Chapter 3.

## Chapter 2 — Lerch Sums, Appell–Lerch Series and the Mordell Integral

### Covered by added declarations

- **2.2.4** `MockTheta.LerchSums.cosh_pi_zeros`, `MockTheta.LerchSums.cosh_pi_zeros_simple`, `MockTheta.LerchSums.deriv_cosh_pi_at_half_I`: `LerchSums.cosh_pi_differentiable`

### Junk value at an excluded point

- **2.4.4** `MockTheta.LerchSums.lerchMu_add_one_left`, `MockTheta.LerchSums.lerchMu_add_one_right`, `MockTheta.LerchSums.lerchMu_add_tau_left`, `MockTheta.LerchSums.lerchMu_add_tau_add_tau`, `MockTheta.LerchSums.lerchMu_neg_neg`, `MockTheta.LerchSums.lerchMu_meromorphicOn`, `MockTheta.LerchSums.lerchMu_differentiableOn_u`, `MockTheta.LerchSums.lerchMu_simple_pole`, `MockTheta.LerchSums.lerchMu_residue_zero`, `MockTheta.LerchSums.lerchMu_continuousOn`, `MockTheta.LerchSums.lerchMu_differentiableOn_v`, `MockTheta.LerchSums.lerchMu_differentiableOn_diag`, `MockTheta.LerchSums.lerchMu_add_add_sub`, `MockTheta.LerchSums.lerchMu_symm` (EXACT): Proves all 8 parts of Zwegers Prop. 1.4 for `μ(u, v; τ)`, with several `u, v ∉ Λ` hypotheses unused due to division-by-zero collapse at lattice points. **Added declarations:** `Extras.Guarded2.lerchMuWellDefined`, `Extras.Guarded2.lerchMuWellDefined_of_not_mem`, `Extras.Guarded2.lerchMu_add_one_left_guarded`, `Extras.Guarded2.lerchMu_add_one_right_guarded`, `Extras.Guarded2.lerchMu_neg_neg_guarded`, `Extras.Guarded2.lerchMu_prop14_guarded` (note: `lerchMu_prop14_guarded` omits 4 part-(6) clauses). **Further declarations (`MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean`):** `Extras.Guarded2.lerchMu_prop14_complete` bundles all 8 parts of Zwegers Prop. 1.4 with `lerchMuWellDefined` witnesses and all 4 remaining part-(6) clauses (`lerchMu_simple_pole`, `lerchMu_residue_zero`, `lerchMu_continuousOn`, `lerchMu_differentiableOn_diag`).
- **2.4.5** `MockTheta.LerchSums.lerchMu_tau_add_one`, `MockTheta.LerchSums.lerchMu_S` (EXACT): Proves Zwegers Prop. 1.5 (`T`- and `S`-laws of `μ`), with `hu` and `hv` unused in `lerchMu_tau_add_one`. **Added declarations:** `Extras.Guarded2.lerchMu_tau_add_one_guarded`, `Extras.Guarded2.lerchMu_tau_add_one_clean`, `Extras.Guarded2.lerchMu_S_guarded`. Note: outside the dropped hypothesis the clean statement holds through Lean's totalised values: `lerchMu_tau_add_one_clean` holds at lattice points via totalised values; guarded version also given.

### Unused hypothesis

- **2.2.5** `MockTheta.LerchSums.residue_mordell_integrand`, `MockTheta.LerchSums.two_pi_I_mul_residue_mordell` (EXACT): Proves the simple-pole residue of the Mordell integrand at `x = i/2` and its `2πi` multiple, but hypothesis `hτ : 0 < τ.im` is unused. **Added declarations:** `LerchSums.residue_mordell_integrand_clean`.
- **2.2.6** `MockTheta.LerchSums.rect_integral_inv_sub`, `MockTheta.LerchSums.rect_integral_inv_sub_pv`, `MockTheta.LerchSums.rect_integral_inv_sub_interior` (EXACT): Proves the punctured, principal-value, and interior rectangle boundary integrals of `1/(w - p)`, with redundant unused hypothesis `hab : a < b` in part (a). **Added declarations:** `LerchSums.rect_integral_inv_sub_clean`, `LerchSums.rect_integral_inv_sub_pv_clean`.
- **2.2.12** `MockTheta.LerchSums.mordellH_even` (EXACT): Proves evenness `h(-z; τ) = h(z; τ)`, but hypothesis `hτ : 0 < τ.im` is unused. **Added declarations:** `LerchSums.mordellH_even_clean`.
- **2.3.2** `MockTheta.LerchSums.jacobiTheta_summable`, `MockTheta.LerchSums.jacobiTheta_tendstoUniformlyOn`, `MockTheta.LerchSums.jacobiTheta_differentiable_z`, `MockTheta.LerchSums.jacobiTheta_differentiableOn_tau`, `MockTheta.LerchSums.jacobiTheta_continuousOn` (EXACT): Proves absolute/uniform convergence on strips, holomorphy in `z` and `τ`, and joint continuity, with unused hypothesis `hc : 0 < c` in the strip bounds. **Added declarations:** `LerchSums.jacobiTheta_summable_clean`, `LerchSums.jacobiTheta_tendstoUniformlyOn_clean`.
- **2.3.3** `MockTheta.LerchSums.quasiPeriodic_fourier_rigidity`, `MockTheta.LerchSums.quasiPeriodic_eq_zero_of_fourierCoeff`, `MockTheta.LerchSums.quasiPeriodic_fourierCoeff_rec`, `MockTheta.LerchSums.quasiPeriodicSpace_eq_zero_of_fourierCoeff`, `MockTheta.LerchSums.quasiPeriodicSpace_finrank_le`, `MockTheta.LerchSums.quasiPeriodicSpace_one_eq_smul` (EXACT): Proves all four parts (a)–(d) of quasi-periodic Fourier rigidity (`dim V_m(C) ≤ m`), with unused `hτ : 0 < τ.im` in parts (c)–(d). **Added declarations:** `LerchSums.quasiPeriodic_fourierCoeff_rec_clean`, `LerchSums.quasiPeriodicSpace_eq_zero_of_fourierCoeff_clean`, `LerchSums.quasiPeriodicSpace_finrank_le_clean`, `LerchSums.quasiPeriodicSpace_one_eq_smul_clean`.
- **2.3.4** `MockTheta.LerchSums.jacobiTheta_add_one`, `MockTheta.LerchSums.jacobiTheta_add_tau`, `MockTheta.LerchSums.jacobiTheta_unique`, `MockTheta.LerchSums.jacobiTheta_neg`, `MockTheta.LerchSums.jacobiTheta_eq_zero_iff`, `MockTheta.LerchSums.jacobiTheta_zero_simple`, `MockTheta.LerchSums.jacobiTheta_tau_add_one`, `MockTheta.LerchSums.jacobiTheta_S`, `MockTheta.LerchSums.jacobiTheta_triple_product`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_tau_add_one`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_S`, `MockTheta.LerchSums.deriv_jacobiTheta_zero_eq_eta_cube` (EXACT): Proves all 10 parts of Zwegers Prop. 1.3 for `ϑ(z; τ)`, with `hτ : 0 < τ.im` unused in the elementary `tsum`-reindexing parts (1), (2), (4), (6). **Added declarations:** `LerchSums.jacobiTheta_add_one_clean`, `LerchSums.jacobiTheta_add_tau_clean`, `LerchSums.jacobiTheta_neg_clean`, `LerchSums.jacobiTheta_tau_add_one_clean`.
- **2.3.5** `MockTheta.LerchSums.tprod_one_add_eq_zero_iff`, `MockTheta.LerchSums.multipliableLocallyUniformlyOn_one_add`, `MockTheta.LerchSums.differentiableOn_tprod_one_add`, `MockTheta.LerchSums.tprod_one_add_simple_zero` (EXACT): Proves locally uniform convergence, holomorphy, zero-set characterization, and simple-zero criterion for `∏' n, (1 + a_n(z))`, with `hU` and `ha` unused in `tprod_one_add_eq_zero_iff`. **Added declarations:** `LerchSums.tprod_one_add_eq_zero_iff_clean`.
- **2.4.1** `MockTheta.LerchSums.lerchTerm`, `MockTheta.LerchSums.lerchSeries`, `MockTheta.LerchSums.lerchSeriesExcept`, `MockTheta.LerchSums.lerchDomain`, `MockTheta.LerchSums.lerchDomainExcept`, `MockTheta.LerchSums.lerchSeries_summable`, `MockTheta.LerchSums.lerchSeries_tendstoLocallyUniformlyOn`, `MockTheta.LerchSums.lerchSeries_continuousOn`, `MockTheta.LerchSums.lerchSeries_differentiableOn_u`, `MockTheta.LerchSums.lerchSeries_differentiable_v`, `MockTheta.LerchSums.lerchSeries_differentiableOn_diag`, `MockTheta.LerchSums.lerchSeriesExcept_summable`, `MockTheta.LerchSums.lerchSeriesExcept_tendstoLocallyUniformlyOn`, `MockTheta.LerchSums.lerchDomain_subset_except`, `MockTheta.LerchSums.lerchSeriesExcept_continuousOn`, `MockTheta.LerchSums.lerchSeriesExcept_differentiableOn_u`, `MockTheta.LerchSums.lerchSeriesExcept_differentiable_v`, `MockTheta.LerchSums.lerchSeriesExcept_differentiableOn_diag`, `MockTheta.LerchSums.lerchSeries_eq_term_add_except`, `MockTheta.LerchSums.lerchTerm_simple_pole` (EXACT): Proves all convergence, continuity, holomorphy, and simple-pole claims for `L` and `L^{(n₀)}`, with redundant unused `hτ : 0 < τ.im` in four part-(b) lemmas. **Added declarations:** `LerchSums.lerchSeriesExcept_continuousOn_clean`, `LerchSums.lerchSeriesExcept_differentiableOn_u_clean`, `LerchSums.lerchSeriesExcept_differentiableOn_diag_clean`, `LerchSums.lerchTerm_simple_pole_clean`.
- **2.4.3** `MockTheta.LerchSums.theta_eq_altSum` (EXACT): Proves `i e^{-πiτ/4 + πiv} ϑ(v; τ) = ∑_{n ∈ ℤ} (-1)^n e^{πi(n²-n)τ + 2πinv}`, with `hτ : 0 < τ.im` unused. **Added declarations:** `LerchSums.theta_eq_altSum_clean`.
- **2.5.7** `MockTheta.LerchSums.correctionR_summable`, `MockTheta.LerchSums.correctionR_tendstoUniformlyOn`, `MockTheta.LerchSums.correctionR_contDiffOn`, `MockTheta.LerchSums.wirtingerUBar_correctionR`, `MockTheta.LerchSums.wirtingerUBar_correctionR_tau` (EXACT): Proves absolute/uniform convergence, `C^∞` regularity on `ℂ × ℍ`, and both Wirtinger `∂̄` formulas for `R`, with `hc : 0 < c` unused in the domain bounds. **Added declarations:** `LerchSums.correctionR_summable_clean`, `LerchSums.correctionR_tendstoUniformlyOn_clean`.
- **2.5.8** `MockTheta.LerchSums.correctionR_add_one`, `MockTheta.LerchSums.correctionR_add_tau`, `MockTheta.LerchSums.correctionR_neg` (EXACT): Proves Zwegers Prop. 1.9 elliptic laws for `R`, with `hτ : 0 < τ.im` unused in parts (1) and (3). **Added declarations:** `LerchSums.correctionR_add_one_clean`, `LerchSums.correctionR_neg_clean`.
- **2.5.9** `MockTheta.LerchSums.correctionR_tau_add_one`, `MockTheta.LerchSums.correctionR_S` (EXACT): Proves Zwegers Prop. 1.10 modular laws for `R`, with `hτ : 0 < τ.im` unused in `correctionR_tau_add_one`. **Added declarations:** `LerchSums.correctionR_tau_add_one_clean`.
- **2.7.2** `MockTheta.LerchSums.unaryTheta_add_one_left`, `MockTheta.LerchSums.unaryTheta_add_one_right`, `MockTheta.LerchSums.unaryTheta_neg_neg`, `MockTheta.LerchSums.unaryTheta_tau_add_one`, `MockTheta.LerchSums.unaryTheta_S` (EXACT): Proves all 5 parts of Zwegers Prop. 1.15 for `g_{a,b}`, with `hτ : 0 < τ.im` unused in the reindexing parts (1)–(4). **Added declarations:** `LerchSums.unaryTheta_add_one_left_clean`, `LerchSums.unaryTheta_add_one_right_clean`, `LerchSums.unaryTheta_neg_neg_clean`, `LerchSums.unaryTheta_tau_add_one_clean`.

## Chapter 3 — The Third Order Mock Theta Functions

### Junk value at an excluded point

- **3.2.10** `MockTheta.ThirdOrder.g3`, `MockTheta.ThirdOrder.g3Term`, `MockTheta.ThirdOrder.g3_summable` (EXACT): Defines $g_3(\zeta; q)$ accurately, but in `g3_summable` (`ThirdOrder/Defs.lean`) the pole-avoidance hypothesis `hζ : ∀ n : ℤ, ζ ≠ q ^ n` is completely unused because division by zero sets any pole summand to `0`. **Added declarations:** `Extras.Guarded2.g3_summable_wellDefined`.

### Total function without a guard

- **3.1.3** `MockTheta.BaileyChain.qPochhammer`, `MockTheta.BaileyChain.qPochhammerInf` (EXACT): Restatement pointer to `Kernel/QPoch.lean` (`8.2.1`); `qPochhammerInf` is totalized via `∏'` without a `‖q‖ < 1` guard (convergence and non-vanishing are proved in companion lemmas in `Kernel/QPoch.lean`). **Added declarations:** `Extras.Guarded2.qPochhammerInf_guarded`.

### Weaker than the TeX

- **3.1.1** `MockTheta.ThirdOrder.IsMockTheta` (WEAKER): Omits the TeX requirement that $F$ be given by an Eulerian ($q$-hypergeometric) series on $/q/<1$ (repaired separately in `ThirdOrder.IsMockThetaFull`), and formalizes `(R2)`/`(R3)` via `SeventeenFunctions.RamanujanConditions` on a normalised form $q^\gamma F(q^\delta) - c_M$. **Added declarations:** `ThirdOrder.seventeen_isMockTheta_repaired`. **Status: different predicate, reading question open:** `ThirdOrder.seventeen_isMockTheta_repaired` is a bundling theorem for the seventeen functions, not a new definition of Ramanujan's informal bounded-`(R2)` predicate; the existing predicates `IsMockTheta`/`IsMockThetaFull` (unchanged) ask for a finite radial limit in `(R2)` (stronger for positive results, a different predicate as a definition) and use existential normalisation.
- **3.2.19** `MockTheta.ThirdOrder.g3_collapse_to_mu` (WEAKER): Proves the general collapse identity and both bulleted special cases ($m=0$; $m=1, n$ odd), omitting the closing sentence noting which rows of Table `p2:tab:dict2` satisfy or fail `p2:eq:collapsecond`. **Added declarations:** `ThirdOrder.muDict_collapse_int_iff`, `ThirdOrder.muDict_collapse_iff`.
- **3.5.2** `MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta`, `MockTheta.ThirdOrder.Theta` (WEAKER): Adds hypothesis `hz : 0 < z.im` (`ThirdOrder/Theta.lean`) which is completely unused in the proof (`tsum_congr` holds unconditionally for all `z : ℂ`). **Added declarations:** `ThirdOrder.thirdOrderTheta_eq_unaryTheta_clean` (holds for `z.im ≤ 0` via totalised `tsum`).
- **3.6.1** `MockTheta.LerchSums.gaussian_over_linear` (WEAKER): Restatement pointer to `2.7.5`: generalizes the integral identity from $\tau = it$ ($t > 0$) to all $\tau \in \mathbb{H}$ (with $r \mapsto -r$), but omits the exported ODE clause $(-\partial_t + \pi r^2)F(t) = \pi i r/\sqrt{t}$ and limit $F(t) \to 0$ as $t \to \infty$. **Added declarations:** `LerchSums.gaussian_over_linear_ode`.
- **3.8.3** `MockTheta.ThirdOrder.thirdOrder_shadow`, `MockTheta.ThirdOrder.xiHalf` (WEAKER): Proves `(i)` both $\xi_{1/2}\mathbf{H}$ formulas, `(ii)` $\partial_\tau(\sqrt{y}\partial_{\bar\tau}\mathbf{H}) = 0$, `(iii)` boundedness of $\mathbf{H} - (q^{-1/24},0,0)^T$ on $\mathrm{Im}\,\tau \ge 1$, and `(iv)` cusp bounds of the shadow, omitting the explicit holomorphy conjunct for $\tilde{\mathbf{g}}$ in `(i)` (proved separately in `Theta.lean`) and the $\Delta_{1/2} = -\xi_{3/2}\xi_{1/2}$ operator rewriting in `(ii)`. **Added declarations:** `ThirdOrder.thirdOrderThetaTilde_differentiableOn`, `ThirdOrder.xiOperator_half_eq_xiHalf`, `ThirdOrder.xiOperator_threeHalves_eq_zero_of_holo`, `ThirdOrder.thirdOrder_shadow_full`.
- **3.9.1** `MockTheta.ThirdOrder.thirdOrder_mu_representations_derived`, `MockTheta.ThirdOrder.muDictAlpha`, `MockTheta.ThirdOrder.muDictSigma`, `MockTheta.ThirdOrder.muDictTheta`, `MockTheta.ThirdOrder.muDictB` (WEAKER): Proves $w \notin R^{\mathbb{Z}}$, `p2:eq:murepD`, all seven $\eta$-quotient formulas for $\Theta_F$, and all four collapsed $B_F$ formulas (`f, χ, ω, ρ`), omitting the non-collapse assertion for `φ, ψ, ν` in `(2)` (documented in docstring). **Added declarations:** `ThirdOrder.thirdOrder_mu_representations_derived_full`.

### Other (definition or bookkeeping)

- **MockFull.1** `MockTheta.ThirdOrder.IsMockThetaFull` (DIFFERENT): Conjoins `SeventeenFunctions.IsEulerian F ∧ ThirdOrder.IsMockTheta F`, restoring the Eulerian-series requirement of `p2:def:mock` while replacing `p2:def:mock`'s unnormalised per-root $q^{\alpha_\zeta} M_\zeta$ phrasing with `∃ γ δ cM, 0 < δ ∧ SeventeenFunctions.RamanujanConditions F γ δ cM` (as instructed by `p2:rem:R3`). **Added declarations:** `Extras.Guarded2.isMockThetaFull_and_unnormalised_and_finiteSums_seventeen`. **Status: different predicate, reading question open:** same as row `3.1.1` — `isMockThetaFull_and_unnormalised_and_finiteSums_seventeen` is a bundling theorem for the seventeen functions, not a new definition of Ramanujan's informal bounded-`(R2)` predicate (`IsMockThetaFull` asks for a finite radial limit in `(R2)` and uses existential normalisation; the existing definition is unchanged).

## Chapter 4 — Indefinite Theta Series

### Weaker than the TeX

- **4.4.1** `MockTheta.IndefiniteTheta.indefThetaZ_cocycle`, `MockTheta.IndefiniteTheta.indefThetaZ_elliptic`, `MockTheta.IndefiniteTheta.indefThetaZ_neg`, `MockTheta.IndefiniteTheta.indefThetaZ_continuousOn_cones`, `MockTheta.IndefiniteTheta.indefThetaZ_boundary`, `MockTheta.IndefiniteTheta.indefThetaZ_T` (WEAKER): Proves parts (1)–(6) of Zwegers Prop. 2.7, stating part (4) pointwise in `(z, τ)` and leaving cone/domain hypotheses unused in parts (2), (3), (6). **Added declarations:** `IndefiniteTheta.indefThetaZ_elliptic_clean`, `IndefiniteTheta.indefThetaZ_neg_clean`, `IndefiniteTheta.indefThetaZ_T_clean`, `IndefiniteTheta.indefThetaZ_continuousOn_joint`.

### Unused hypothesis

- **4.1.2** `MockTheta.IndefiniteTheta.perp_posdef` (EXACT): Proves all parts (a)–(d) (`perp_decomp`, `perp_posdef`, `perp_decomp_forms`, `det_neg`, `gram_ineq`, `gram_ineq_plane`), with `clear hlin` discarding redundant `LinearIndependent` in part (d). **Added declarations:** `IndefiniteTheta.gram_ineq_plane_clean`.
- **4.2.5** `MockTheta.IndefiniteTheta.indefWeight_decomp` (EXACT): Proves the three-term `sgn`/`β` decomposition of `ρ(ν; τ)`, with `clear hc₀` discarding unused `hc₀ : F.Q c₀ < 0`. **Added declarations:** `IndefiniteTheta.indefWeight_decomp_clean`.
- **4.3.1** `MockTheta.IndefiniteTheta.Qc_posdef` (EXACT): Defines `quadFormQc` and proves `Qc_posdef`, `Qc_eq_on_perp`, and `Qc_ge`, with `clear hc₀` discarding unused `hc₀` in `Qc_posdef`. **Added declarations:** `IndefiniteTheta.Qc_posdef_clean`.
- **4.3.2** `MockTheta.IndefiniteTheta.Qplus_posdef` (EXACT): Defines `quadFormPlus` and proves `Qplus_posdef`, with hypothesis `hc₀ : F.Q c₀ < 0` unused. **Added declarations:** `IndefiniteTheta.Qplus_posdef_clean`.
- **4.3.4** `MockTheta.IndefiniteTheta.lattice_sum_exp_linear` (EXACT): Proves shell polynomial bound and exponential lattice summability (`latticeShellCount_le`, `lattice_sum_exp_linear`, `summable_exp_neg_norm`), fixing the sup norm on `ℝ^r` and clearing unused `hC : 0 ≤ C`. **Added declarations:** `IndefiniteTheta.lattice_sum_exp_linear_clean`.
- **4.5.1** `MockTheta.IndefiniteTheta.indefTheta_ab_add_int`, `MockTheta.IndefiniteTheta.indefTheta_ab_add_dual`, `MockTheta.IndefiniteTheta.indefTheta_ab_neg`, `MockTheta.IndefiniteTheta.indefTheta_ab_T`, `MockTheta.IndefiniteTheta.indefTheta_ab_S` (EXACT): Proves all 5 characteristic-form laws of Zwegers Cor. 2.9, with `clear hc₀ hc₁ hc₂ ha hτ` discarding all five hypotheses in part (1). **Added declarations:** `IndefiniteTheta.indefTheta_ab_add_int_clean`. **Note (a review outside this repository; statements unchanged):** the guards of `indefTheta_ab_add_dual`, `indefTheta_ab_neg` and `indefTheta_ab_T` are **not needed but kept**: guard-free versions (`add_dual` with only `hμ`; `neg` and `T` with no hypotheses) were proved in a scratch Lean file outside the repository (standard axioms only); `hμ` is needed for `add_dual` (numerical counterexample with `μ = (1/2, 0)`). The guards of `indefTheta_ab_S` **are needed**: `ha`, `hb`, `hc₁`, `hc₂` and `hP` each have a numerical counterexample (non-summable side, Lean `tsum` = 0, other side ≠ 0); `hτ` and `hc₀` are not needed by a paper argument only (not checked in Lean). No `_clean` versions of these four declarations exist.
- **4.6.2** `MockTheta.IndefiniteTheta.indefTheta_OA` (EXACT): Proves `C · C_Q = C_Q`, `C · S_Q = S_Q`, and `ϑ^{Cc₁,Cc₂}(Cz; τ) = ϑ^{c₁,c₂}(z; τ)` for `C ∈ O_A^+(ℤ)`, with `hc₁, hc₂` unused. **Added declarations:** `IndefiniteTheta.indefTheta_OA_clean`.
- **4.6.3** `MockTheta.IndefiniteTheta.indefTheta_ab_OA` (EXACT): Proves `Ca ∈ R(Cc₁) ∩ R(Cc₂)` and `ϑ^{Cc₁,Cc₂}_{Ca,Cb}(τ) = ϑ^{c₁,c₂}_{a,b}(τ)`, with `hc₁`, `hc₂`, and `hτ` unused. **Added declarations:** `IndefiniteTheta.indefTheta_ab_OA_clean`.

## Chapter 5 — The Seventh Order Mock Theta Functions

### Covered by added declarations

- **5.7.6** `MockTheta.SeventhOrder.vth7_basis`: `SeventhOrder.vth7_mod_fourteen`

### Covered in part by added declarations

- **5.1.2** `MockTheta.SeventhOrder.F_eulerian`: `SeventhOrder.F_tendstoLocallyUniformlyOn`. Still not exposed: formal-series remark. **Added declarations:** `SeventhOrder.F_eulerian_PS`.

### Weaker than the TeX

- **5.2.2** `MockTheta.SeventhOrder.euler_expansions` (WEAKER): Proves Euler's two expansions and finite `q`-binomial theorem analytically on `‖q‖ < 1` (`‖z‖ < 1` for the second) rather than in `ℤ[[q, z]]`. **Added declarations:** `SeventhOrder.euler_expansions_PS`.
- **5.2.4** `MockTheta.SeventhOrder.cauchy_durfee` (WEAKER): Proves Cauchy's Durfee-square identity analytically at `z = q^c` (`c : ℕ`, `‖q‖ < 1`) rather than as a two-variable formal identity in `ℤ[[q, zq]]`. **Added declarations:** `SeventhOrder.cauchy_durfee_PS`.
- **5.2.6** `MockTheta.SeventhOrder.bailey_limit` (WEAKER): States the limiting Bailey lemma analytically on `‖q‖ < 1` with an exponential growth bound on `α_n`, and silences unused `hj : j ≤ 2` via `have _ := hj`. **Added declarations:** `SeventhOrder.bailey_limit_clean` (drops unused `hj` only; still analytic). **Further declarations (`MockTheta/SeventhOrder/FormalBaileyLimitCorneredPaths.lean`):** `SeventhOrder.bailey_limit_FPS`, `SeventhOrder.bailey_limit_FPS_cleared`, `SeventhOrder.bailey_limit_FPS_pow`, and witness `SeventhOrder.bailey_limit_FPS_unit_one` — proved over `ℤ[[q]]` only (`PowerSeries ℤ`, through `Guarded2.BaileyPairFPS`), with no analytic growth hypothesis. The TeX (l. 10885–10899) speaks of "sequences of formal power series in `q`" without naming the coefficient ring, so a Bailey pair whose `α_n` have rational or complex coefficients is not covered by these declarations.
- **5.2.9** `MockTheta.SeventhOrder.baileyPair_F0`, `MockTheta.SeventhOrder.baileyPair_F1`, `MockTheta.SeventhOrder.baileyPair_F2` (WEAKER): Proves `(BP_0)`, `(BP_1)`, `(BP_2)` and their Bailey-pair forms for `‖q‖ < 1` in `ℂ` rather than as polynomial identities in `ℤ[q]`. **Added declarations:** `SeventhOrder.baileyPairs_poly`.
- **5.3.2** `MockTheta.SeventhOrder.heckeSum` (WEAKER): Defines `pentagonalP`, `heckeExp`, and `heckeSum q lam`, restricting `lam` from `½ℤ` to `ℤ`. **Added declarations:** `SeventhOrder.heckeSumHalf`, `SeventhOrder.heckeSumHalf_two_mul`.
- **5.3.3** `MockTheta.SeventhOrder.cone_reindex` (WEAKER): Proves `ℰ(r, s) = (3u² + u)/2 + rs` and the `T_n`/`T'_n` reindexing of `D_λ`, restricting `λ` to `ℤ` and adding `0 < ‖q‖`. **Assessment (difference partly valid):** the restriction of λ to ℤ is real; 0<‖q‖ is not an addition (Chapter 5, l. 10658: throughout q = e^{2πiτ}). **Added declarations:** `SeventhOrder.cone_reindex_half`.
- **5.8.6** `MockTheta.SeventhOrder.upperHalfPlane_hasPrimitive` (WEAKER): Proves existence of a holomorphic primitive `F` on `ℍ` and path-integral endpoint formula for `C¹` paths rather than piecewise `C¹` paths. **Added declarations:** `SeventhOrder.PiecewiseC1PathUHP`, `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1` (closed by conjunct 3 `PiecewiseC1PathUHP`; conjunct 4 used two-sided `deriv`, which fails at corners; its docstring describes conjunct 4 with two-sided `deriv` and points to the corner version). **Further declarations (`MockTheta/SeventhOrder/FormalBaileyLimitCorneredPaths.lean`):** `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners` (uses `derivWithin` on each closed subinterval `[t_i, t_{i+1}]` with `Monotone t`, covering polygonal paths with genuine corners), plus witness theorems `SeventhOrder.abs_add_I_satisfies_piecewiseC1_corners` and `SeventhOrder.abs_add_I_integral_corners` for `γ(s) = |s| + i` on `[0, 1]` and `[-1, 1]`. The corner theorem implies conjunct 4 of `upperHalfPlane_hasPrimitive_piecewiseC1` (checked in a scratch Lean file outside the repository: on a non-degenerate piece, continuity of `deriv γ` on the closed piece forces `derivWithin = deriv` there); the converse fails at corners.

### Unused hypothesis

- **5.6.1** `MockTheta.SeventhOrder.P0_c1` (STRONGER): Proves all lattice/projection formulas of `p4:lem:lattice` plus unique strip-coset decomposition, while silencing unused `hkOdd : Odd k` via `have _ := hkOdd`. **Added declarations:** `SeventhOrder.P0_c1_clean`.
- **5.6.4** `MockTheta.SeventhOrder.sigma_swap` (EXACT): Proves `σᵀ A₇ σ = A₇`, `σ e = e`, `σ c₂ = -c₁`, and `Σ^{(2)}_{k,j}(τ) = -Σ^{(1)}_{k,j}(τ)`, with `_hτ : 0 < τ.im` unused in the swap reindexing. **Added declarations:** `SeventhOrder.sigma_swap_clean`.
- **5.5.1** `MockTheta.SeventhOrder.betaSum_reduce` (EXACT): Proves Zwegers Prop. 4.3 (`betaSum_reduce`) in full rank-`r` generality, with hypothesis `hcPrim : IsPrimitive cZ` unused. **Added declarations:** `SeventhOrder.betaSum_reduce_clean`.
- **5.7.4** `MockTheta.SeventhOrder.vth7_T` (EXACT): Proves `vth7_T` and `H7_T`, with `Odd k` and `Odd j` unused in the general shift conjuncts of `vth7_T`. **Added declarations:** `SeventhOrder.vth7_T_clean`.

### Other (definition or bookkeeping)

- **5.2.1** `MockTheta.BaileyChain.BaileyPair` (DIFFERENT): Reuses complex-valued `BaileyChain.BaileyPair (a q : ℂ) (α β : ℕ → ℂ)` rather than defining Bailey pairs over the formal power series ring `ℤ[[q]]` as in `p4:def:bailey`. **Added declarations:** `Extras.Guarded2.qPochhammerFPS`, `Extras.Guarded2.qPochhammerFPS_mul_X_isUnit`, `Extras.Guarded2.BaileyPairFPS`, `Extras.Guarded2.baileyPairFPS_iff_cleared`, `Extras.Guarded2.baileyPairFPS_to_complex`, `Extras.Guarded2.unitBaileyPairFPS_one`. Note: Bailey pair over ℤ[[X]] + bridge to the complex one; a ∈ ℤ[[X]].

### Further notes

- **5.8.6.** The corner version `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners`
  (`SeventhOrder/FormalBaileyLimitCorneredPaths.lean`) uses `derivWithin`, so genuine corners are
  covered; it is witnessed on `γ(s) = |s| + i` by `SeventhOrder.abs_add_I_satisfies_piecewiseC1_corners`
  and `SeventhOrder.abs_add_I_integral_corners`, alongside conjunct 3 (`PiecewiseC1PathUHP`) of
  `upperHalfPlane_hasPrimitive_piecewiseC1`. See the entry for row `5.8.6`.
- **5.2.6 and other identities over `ℤ[X]`, `ℤ[[q]]`, `ℤ[[q]][[z]]`.** Row `5.2.6` is covered by
  `SeventhOrder.bailey_limit_FPS`, `SeventhOrder.bailey_limit_FPS_cleared`,
  `SeventhOrder.bailey_limit_FPS_pow` and `SeventhOrder.bailey_limit_FPS_unit_one` (over `ℤ[[q]]`
  only, with no analytic growth hypothesis; the TeX does not name the coefficient ring, see the
  entry for row `5.2.6`).
- **Definition re-derivation.** `SeventhOrder.heckeSum` takes `λ : ℤ` instead of `λ ∈ ½ℤ` (row
  `5.3.2`; `SeventhOrder.heckeSumHalf` covers half-integers).

## Chapter 6 — The Fifth Order Mock Theta Functions

### Covered by added declarations

- **6.3.1** `MockTheta.FifthOrder.Fifth.cone_summable`: `FifthOrder.Fifth.cone_summable_eight`

### Junk value at an excluded point

- **6.9.2** `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` (WEAKER): Shared with `7.6.1` and `8.12.1`: `chi1_rel` restricts `‖q‖ < 1` to `0 < ‖q‖ < 1` because `q⁻¹ * phi1 (-q)` evaluates via `0⁻¹ = 0` to `0` instead of `1` at `q = 0`. **Assessment (difference partly valid):** the restriction to q ≠ 0 is real; the sign given in the audit is wrong: the removable value of q⁻¹φ₁(-q) is -1, not 1 (proved in a scratch Lean file outside the repository). **Added declarations:** `Extras.Guarded2.chi1_rel_full_disk`, `Extras.Guarded2.phi1NegDivQ_zero`, `Extras.Guarded2.chi0_chi1_rel_full_disk`.

### Weaker than the TeX

- **6.2.5** `MockTheta.FifthOrder.Bailey.limiting_lemma` (WEAKER): Restricts base exponent $s$ to `s = 1 ∨ s = 2`, and leaves both holomorphy hypotheses `hα` and `hβ` (`DifferentiableOn ℂ`) completely unused in the proof (`have _ := hα; have _ := hβ` at `Bailey.lean`). **Assessment (difference partly valid):** hα, hβ are unused (machine check); but "s = 1 ∨ s = 2" is not a restriction: tex Definition p5:def:bailey-pair has s ∈ {1,2}; machine check, unused: FifthOrder.Bailey.limiting_lemma: hα, hβ. **Added declarations:** `FifthOrder.Bailey.limiting_lemma_clean`.
- **6.3.6** `MockTheta.FifthOrder.Fifth.hecke_psi0`, `MockTheta.FifthOrder.Fifth.hecke_psi1`, `MockTheta.FifthOrder.Fifth.hecke_phi0`, `MockTheta.FifthOrder.Fifth.hecke_phi1` (WEAKER): Shared with `8.11.1`: proves Andrews' four Hecke-type identities `(A1)–(A4)` on `0 < ‖q‖ < 1`, adding hypothesis `hq0 : 0 < ‖q‖` even though `(A1)–(A4)` have non-negative exponents and also hold at $q = 0$. **Added declarations:** `FifthOrder.Fifth.hecke_psi0_disc`, `FifthOrder.Fifth.hecke_psi1_disc`, `FifthOrder.Fifth.hecke_phi0_disc`, `FifthOrder.Fifth.hecke_phi1_disc` (`MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean`). **Duplicate note:** exact duplicates of `FifthOrder.Fifth.hecke_psi0_disk`, `hecke_psi1_disk`, `hecke_phi0_disk`, `hecke_phi1_disk` (`MockTheta/Counterparts/FullClausesBaileyToVectors.lean`, row `8.11.1`).
- **6.6.2** `MockTheta.FifthOrder.Psi_even` (WEAKER): Proves absolute and locally uniform convergence of $\Psi$ on $\mathbb{H}$ and $\Psi(k + 1/2;\tau) = 0$ for $k \in \mathbb{Z}$, leaving clauses (1) (parity/anti-periodicity) and (3) ($\Psi(\pm 1/6;\tau) = \eta(\tau)$) in `SeventhOrder.innerTheta_props` (`5.6.2`) rather than bundling them here. **Added declarations:** `FifthOrder.Psi_props_full`.
- **6.6.5** `MockTheta.FifthOrder.Psi2_eval`, `MockTheta.FifthOrder.Phi2_eval` (WEAKER): Proves items `(1)–(4)` of `p5:lem:Psi2-Phi2-eval`, explicitly omitting item `(5)` ($\eta(\tau/2)\eta(\frac{\tau+1}{2})\eta(2\tau) = \zeta_{48}\eta(\tau)^3$, proved only as a `private` lemma inside `6.6.11`). **Added declarations:** `FifthOrder.eta_triple`, `FifthOrder.Psi2_Phi2_eval_full`.
- **6.6.8** `MockTheta.FifthOrder.Fifth.kappa_table` (WEAKER): Proves $2Q_i(c) = -30$, $-B_i(c,b_j) = \text{secondIdx}$, and strip-representative decompositions matching all 60 $(\kappa, \lambda \bmod 1)$ lines of `kappaList`, omitting the concluding prose remarks on which entries die and $\kappa \mapsto 1-\kappa$ symmetry (lines 14605–14615). **Added declarations:** `FifthOrder.Fifth.survivingKappa`, `FifthOrder.Fifth.kappa_table_remarks`.
- **6.6.11** `MockTheta.FifthOrder.Fifth.phase_ledger` (WEAKER): Proves the direct and reflection $R$-rules and evaluates the $\beta$-sum ledger to $G_{5,1}$ and $G_{5,2} = -G_{5,1}$ for all 12 components, without exposing the intermediate constant-product table $m\Xi_\kappa = \epsilon(\lambda)Ke(\lambda\theta)$ in the public theorem statement. **Added declarations:** `FifthOrder.Fifth.phaseLedgerK`, `FifthOrder.Fifth.phaseLedgerEps`, `FifthOrder.Fifth.phase_ledger_const_product`.

### Unused hypothesis

- **6.5.1** `MockTheta.SeventhOrder.betaSum_reduce` (EXACT): Shared with `5.5.1`: matches Zwegers Proposition 4.3 for general signature $(r-1,1)$, but hypothesis `hcPrim : IsPrimitive cZ` (`SeventhOrder/BetaReduce.lean`) is completely unused in the proof. **Added declarations:** `SeventhOrder.betaSum_reduce_clean`.
- **6.6.4** `MockTheta.FifthOrder.Fifth.inner_theta` (EXACT): Proves all four parts ($\langle c\rangle^\perp_{\mathbb{Z}} = \mathbb{Z}g$, $Q_i(tg)$, $2\theta \in \mathbb{Z}$ and parity classification across all 24 cases, and identification of $\Xi_{\mu_0}$ with $e^{2\pi i\lambda\theta}\Psi_3/\Psi_2/\Phi_2$), with `0 < τ.im` (`Completion.lean`) unused in the proof (`_` at line 2153). **Added declarations:** `FifthOrder.Fifth.inner_theta_clean`.
- **6.6.7** `MockTheta.FifthOrder.R_periodic` (EXACT): Proves all four shift/reflection identities for $R_{a,b}(\tau)$, but hypothesis `hτ : 0 < τ.im` (`Completion.lean`) is completely unused in the proof. **Added declarations:** `FifthOrder.R_periodic_clean`.
- **6.7.1** `MockTheta.FifthOrder.Fifth.b_shift` (EXACT): Proves $\vartheta_{a,b+\mu} = e^{2\pi i B(a,\mu)}\vartheta_{a,b}$ and the same for $\Theta$ when $A\mu \in \mathbb{Z}^2$, but hypothesis `hτ : 0 < τ.im` (`Transform.lean`) is completely unused in the proof. **Added declarations:** `FifthOrder.Fifth.b_shift_clean`.
- **6.7.2** `MockTheta.FifthOrder.Fifth.T_rule` (EXACT): Proves the $T$-shift rule under `(7.1)` for both $\vartheta$ and $\Theta$ and the explicit solutions $\delta$ for $A_1, A_2$, with `0 < τ.im` (`Transform.lean`, `_` at line 183) unused in the proof. **Added declarations:** `FifthOrder.Fifth.T_rule_clean`.

### Further notes

- **Definition re-derivation (UNCLEAR, a reading, not a wrong formula).** `FifthOrder.Bailey.IsPair`
  states the Bailey-pair relation at one fixed complex `q`, the TeX for formal power series in `q`.
- **Corrections to audit statements.** 6.2.5: `s ∈ (1, 2)` is the TeX definition, not a
  restriction. 6.9.2: the removable value is `-1`, not `1`.

## Chapter 7 — All Seventeen Functions: Ramanujan's Three Conditions

### Covered by added declarations

- **7.9.2** `MockTheta.SeventeenFunctions.R2.j_facts`: `SeventeenFunctions.j_laurent`
- **7.9.10** `MockTheta.SeventeenFunctions.R2_unnormalised`: `SeventeenFunctions.R2_explicit`
- **7.9.29** `MockTheta.SeventeenFunctions.FOR.theorem11`: `SeventeenFunctions.FOR.U1Finite_mem_adjoin`
- **7.9.35** `MockTheta.SeventeenFunctions.Fifth.companion`: `companion_F1_chi1_tendsto_zero, companion_F1_chi1_eq`
- **7.7.11** `MockTheta.SeventeenFunctions.unaryTheta_linearIndependent`: `SeventeenFunctions.unaryTheta_exponents`
- **7.7.29** `MockTheta.SeventeenFunctions.radial_dilate`: `SeventeenFunctions.radial_mod_one, SeventeenFunctions.normalisedH_norm_add_int`
- **7.7.31** `MockTheta.SeventeenFunctions.exists_nonconstant_principal_part`: `SeventeenFunctions.HasNonconstantPrincipalPartAt.smul_iff, .of_same_cusp`
- **7.7.33** `MockTheta.SeventeenFunctions.normalisation_transfer`: `SeventeenFunctions.R1_normalisation_iff`
- **7.8.1** `MockTheta.SeventeenFunctions.all_seventeen_R1`: `R1_singularity_iff, completion_nonconstantPrincipalPart_stable`
- **7.10.8** `MockTheta.HarmonicMaass.R3_all_seventeen`, `MockTheta.HarmonicMaass.R3_for_seventeen`: `R3_full_dilated, R3_full_dilated_watson`
- **7.10.9** `MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock`: `SeventeenFunctions.seventeen_series_are_RamanujanMock`

### Covered in part by added declarations

- **7.9.3** `MockTheta.SeventeenFunctions.R2.jN_cusps`: `SeventeenFunctions.jN_cusps_explicit`. Still not exposed: first equality of (c). **Added declarations:** `SeventeenFunctions.jN_cusps_key_identity`, `SeventeenFunctions.jN_cusps_full`.
- **7.9.5** `MockTheta.SeventeenFunctions.R2.exists_cutter_with_principal_part`: `SeventeenFunctions.exists_cutter_eventual`. Still not exposed: level N′ = N in (b). **Added declarations:** `SeventeenFunctions.WeaklyHolomorphicCutterAt`, `SeventeenFunctions.WeaklyHolomorphicCutterAt.toCutter`, `SeventeenFunctions.weaklyHolomorphicCutter_iff_exists_at`, `SeventeenFunctions.theta_mul_poly_jN_cutterAt`, `SeventeenFunctions.exists_cutter_explicit_level`.
- **7.9.7** `MockTheta.SeventeenFunctions.all_seventeen_R2`: `SeventeenFunctions.R2_explicit`. The Γ₀(N) form of the dilated cutter in (d), for all twenty functions, is `SeventeenFunctions.R2_dilated_twenty_Gamma0`. Still not exposed: that the level is `N = k²N₀` (it is in `exists_cutter_eventual` and the proofs, not in the statements). **Added declarations:** `SeventeenFunctions.R2_explicit_level`, `SeventeenFunctions.R2_dilated_twenty_explicit_level` (existential in `σ`, `N₀`). **Further declarations (`MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean`):** `SeventeenFunctions.R2_explicit_level_of_principalPart`, `SeventeenFunctions.R2_explicit_level_forall`, `SeventeenFunctions.R2_dilated_twenty_explicit_level_of_principalPart`, `SeventeenFunctions.R2_dilated_twenty_explicit_level_forall` — universally quantified over any `σ ∈ SL(2, ℤ)` with `σ(i∞) = h/k` and any `N₀ > 0` with `4 ∣ N₀` clearing the exponents, matching TeX l. 18574.
- **7.8.2** `MockTheta.SeventeenFunctions.R1_sharp`: `SeventeenFunctions.maxPoleOrder_independent, SeventeenFunctions.completion_nonconstantCusps_iff`. Still not exposed: the sentence |M| = (1+o(1))|h_M| and general δ. **Added declarations:** `SeventeenFunctions.R1_sharp_general_delta`, `SeventeenFunctions.R1_sharp_M_ratio`. **Caveat:** the statement of `SeventeenFunctions.R1_sharp_M_ratio` (`MockTheta/SeventeenFunctions/FullClauses.lean`) has `δ = 1` only, and its docstring says so and points to `R1_sharp_general_delta`. General `δ ≥ 1` is proved in `SeventeenFunctions.R1_sharp_general_delta` (`MockTheta/SeventeenFunctions/FullClauses.lean`) for an abstract `M` under the hypothesis `‖h_M(τ_t)‖ → ∞`, and is not instantiated in `SeventeenFunctions/FullClauses.lean` for the twenty functions with `μ > 0`.

### Junk value at an excluded point

- **7.6.1** `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` (WEAKER): Pointer target `chi1_rel` adds hypothesis `0 < ‖q‖` (excluding $q = 0$ because `q⁻¹ * phi1 (-q)` evaluates to `0` at `q = 0` instead of the removable-singularity power-series value `-1`), whereas TeX states both identities for all $/q/ < 1$. **Added declarations:** `Extras.Guarded2.chi1_rel_full_disk`, `Extras.Guarded2.phi1NegDivQ_eq`, `Extras.Guarded2.chi0_chi1_rel_full_disk`.

### Weaker than the TeX

- **7.2.5** `MockTheta.SeventeenFunctions.RamanujanConditions` (WEAKER): `normalisedH`, `WeaklyHolomorphicCutter`, and `(R1)–(R3)` match TeX verbatim, but the preamble assumptions (`IsEulerian M`, holomorphy on `‖q‖ < 1`, and `0 < δ`) are omitted from the `RamanujanConditions` structure itself and supplied instead at theorem sites `7.10.9` and `IsMockThetaFull`. **Added declarations:** `SeventeenFunctions.RamanujanConditionsStrict`, `SeventeenFunctions.seventeen_ramanujanConditionsStrict`, `SeventeenFunctions.twenty_ramanujanConditionsStrict`. Note: `RamanujanConditionsStrict` = preamble ∧ RamanujanConditions; proved for 17 and 20. **Further declarations (`MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean`):** `ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm` and `ThirdOrder.R2_single_implies_R2FiniteSumsUHP` (the implication (R2) ⇒ finite-sum (R2)); `ThirdOrder.ramanujanConditions_R2_implies_R2FiniteSumsUHP` is its corollary for functions satisfying all of (R1)–(R3) (it assumes the whole `RamanujanConditions` structure).
- **7.3.6** `MockTheta.SeventeenFunctions.all_twenty_eulerian` (WEAKER): Proves `∃ T : EulerianTerm, ∀ q, ‖q‖ < 1 → M q = T.eval q` for all 20 series, existentially hiding the explicit 20-row table of `(e(n), num, den)` data displayed in the TeX lemma statement (and stating analytic `‖q‖ < 1` equality rather than $\mathbb{C}[[q]]$ equality). **Added declarations:** `SeventeenFunctions.mkPosEulerianFactor`, `SeventeenFunctions.mkNegEulerianFactor`, `SeventeenFunctions.twentyEulerianData`, `SeventeenFunctions.twentyEulerianData_eval` (all 20 rows match TeX l. 16353–16372). **Further declarations (`MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean`):** `SeventeenFunctions.twentyEulerianData_isEulerianFPS`, `SeventeenFunctions.twentyEulerianData_fps_hasSum`, `SeventeenFunctions.twentyEulerianData_fps_unique`, `SeventeenFunctions.seventeenEulerianData_isEulerianFPS`, `SeventeenFunctions.seventeenEulerianData_fps_hasSum`, `SeventeenFunctions.seventeenEulerianData_fps_unique` — the row's statement is `…_fps_hasSum` together with `…_isEulerianFPS` (uniqueness: `…_fps_unique`) for all 20 `TwentyFn` and all 17 `SeventeenFn` series (TeX l. 16347). `…_isEulerianFPS` alone is true for any table, since `IsEulerianFPS (eulerianTermToFPS T)` holds for every `T` by definition.
- **7.9.1** `MockTheta.SeventeenFunctions.R2.E4_Delta` (WEAKER): Proves all properties of $\Delta = \eta^{24}$ and Mathlib's `E₄` (holomorphy, $\mathrm{SL}_2(\mathbb{Z})$ laws, $/E_4(z)-1/ \le C_4 y^{-3}$, and $E_4(z) = \epsilon_4(e(z))$ with $\epsilon_4(0)=1$), omitting explicit restatement of absolute/locally uniform convergence of the coprime Eisenstein series sum in (M1). **Added declarations:** `SeventeenFunctions.E4_sum_convergence`, `SeventeenFunctions.E4_Delta_full`.
- **7.9.34** `MockTheta.SeventeenFunctions.two_limit_principles` (WEAKER): Proves the finite-sum radial limits in (A) and in both $P_n$ and $P_{n+1}$ cases of (B), omitting the intermediate infinite-series equalities $\sum_{n\ge 0} w_n(0) P_n(0) = \dots$ and $\sum_{n\ge 0} w_n(0)/P_n(0) = \dots$ at $t = 0$. **Added declarations:** `SeventeenFunctions.two_limit_principles_full`.
- **7.9.40** `MockTheta.SeventeenFunctions.seventh_R2_explicit` (WEAKER): Proves (1) unitary $A_\sigma$ action on $H_7$, (2) explicit $\theta(\tau)p_j(j(168k^2\tau))$ cutters with $F_7(\tau_t) - \theta_\zeta(\tau_t) \to G_7(h/k)$, and (3) unnormalised $\mathcal{F}_j$ limits, omitting the explicit $u e(-w/168)$ no-constant-term principal part and $\varpi_\zeta - \theta_\zeta \to 0$ clauses in (2), carrying redundant `hcop`, and leaving `0 < σ 1 0` unused in part (1) (see `SeventeenFunctions.seventh_R2_explicit_part1_clean` in `SeventeenFunctions/RedundantHypothesesDropped.lean`). **Added declarations:** `SeventeenFunctions.seventh_R2_explicit_full`.
- **7.7.3** `MockTheta.SeventeenFunctions.all_seventeen_mockModular` (WEAKER): Proves full weight-$1/2$ mock modularity on $\Gamma(K_M)$ with multiplier $\nu_\theta$, $\hat h_M = h_M + g_M^*$, $\xi_{1/2}\hat h_M = g_M$, and $g_M \not\equiv 0$ for all 20 functions, omitting only the concluding reminder sentence that `(R1)–(R3)` hold for $h_M$ iff for $q^\gamma M(q^\delta)$ (which is proved separately in row `7.7.5`). **Added declarations:** `SeventeenFunctions.all_seventeen_mockModular_full`.
- **7.7.5** `MockTheta.SeventeenFunctions.RamanujanConditions.addConst` (WEAKER): Omits the non-radial unit-disc neighborhood reading ($\operatorname{Im}\tau \to 0^+, \operatorname{Re}\tau \to h_0/k$) in part (d), keeping only the radial reading, and carries hypotheses `hM : DifferentiableOn ℂ M {q / ‖q‖ < 1}` and `hδ : 0 < δ` which are unused in the proof (see `SeventeenFunctions.RamanujanConditions.addConst_clean` in `SeventeenFunctions/RedundantHypothesesDropped.lean`). **Added declarations:** `SeventeenFunctions.RamanujanConditions.addConst_full`.
- **7.7.13** `MockTheta.SeventeenFunctions.shadow_explicit`, `MockTheta.SeventeenFunctions.shadow_ne_zero` (WEAKER): Proves all 20 brick decompositions $N_M = g_M^*$, shadow formulas $\xi_{1/2}\hat h_M = g_M$, holomorphy, and $g_M \not\equiv 0$, but omits the explicit square-class $q$-expansion $g_M(\tau) = \sum_{n \bmod L_M \in \mathcal{S}_M} \beta_M(n) q^{n^2/D_M}$ ($\beta_M(n) \ne 0$) and $(D_M, L_M, \mathcal{S}_M)$ support table of part (c) (and the translation-free rewrite of $g_\varphi$). **Added declarations:** `SeventeenFunctions.shadow_phi_translation_free`, `SeventeenFunctions.shadow_psi_translation_free`, `SeventeenFunctions.shadowD`, `SeventeenFunctions.shadowMod`, `SeventeenFunctions.shadowResidues`, `SeventeenFunctions.shadow_squareClass_expansion`. Note: table D_M, L_M, S_M checked against tex l.17722–17738: identical; β_M ≠ 0 on the support proved.
- **7.7.26** `MockTheta.SeventeenFunctions.AdmissibleCompletion.nonhol_series` (WEAKER): Proves core parts (a)–(d) (`IsTypeN` & `HasSum` of $\mathfrak{g}^*$, smoothness/holomorphy of $\xi_{1/2}$/harmonicity/vanishing equivalence, splitting uniqueness, and rational upper-triangular closure), omitting from the public statement the explicit $/N/, /s/ \le C e^{-2\pi v/Q}$ decay bounds, termwise $\partial_{\bar\tau} N$ and $\xi_{1/2} N$ series displays, $\xi_{1/2}(\mathfrak{g}^*) = \mathfrak{g}^c$, and explicit $N(\beta\tau)$ series display. **Added declarations:** `SeventeenFunctions.AdmissibleCompletion.nonhol_series_explicit`, `SeventeenFunctions.AdmissibleCompletion.xiHalf_gstar_eq_holoConj`.
- **7.7.27** `MockTheta.SeventeenFunctions.radial_growth_of_principal_part` (WEAKER): Restricts weight from $\lambda \in \mathbb{R}$ to half-integers `k2 : ℤ` (`lam = k2/2`), omits the third equation of `p6:eq:wpoint`, omits the refined $\mu = 0$ expansion and $C(0) = 0 \implies E(\tau_t) \to 0$ clause in (b), and carries redundant hypothesis `hcop`. **Added declarations:** `SeventeenFunctions.slashReal`, `SeventeenFunctions.radial_growth_of_principal_part_real`.
- **7.7.28** `MockTheta.SeventeenFunctions.completion_dilate_mem_H` (WEAKER): Proves $L\gamma \in \mathbb{Z}$, $\hat h_{M,L} \in H_{1/2}(\Gamma_1(L^2))$, $\xi_{1/2}\hat h_{M,L} = \sqrt{L} g_M(L\cdot) \not\equiv 0$, and the cusp-slash formula `p6:eq:dilslash`, omitting the explicit $1/K_M$-support and $1$-periodicity clauses of (a), the explicit $F^+ = h_{M,L}$ / $F^- = N_{M,L}$ Fourier-splitting clause of (c), and the principal-part corollary sentence of (d). **Added declarations:** `SeventeenFunctions.completion_dilate_mem_H_full`.
- **7.7.30** `MockTheta.SeventeenFunctions.cutterClass_closed` (WEAKER): Proves `WeaklyHolomorphicCutter k2` is closed under $\tau \mapsto L\tau$, $\tau \mapsto \tau/L$, and $\tau \mapsto \tau + n$, omitting the explicit output levels $2LN', 2LN', N'$ and equation `p6:eq:cutterslash`. **Added declarations:** `SeventeenFunctions.cutter_slash_affineUHP`, `SeventeenFunctions.cutterClass_closed_explicit_level`.
- **7.10.1** `MockTheta.HarmonicMaass.HarmonicMaassForm` (WEAKER): Pointer to `HarmonicMaass.HarmonicMaassForm` defines the space of weight-$k_2/2$ harmonic Maass forms (allowing real $\nu \le 0$ in `FinExpSum`), while the $F = F^+ + F^-$ splitting stated inside TeX Definition `7.10.1` is proved separately in row `9.2.12` and Precision (ii) ($H_{1/2}(\Gamma(K), \nu_\theta)$) is `HarmonicMaass.harmonicSpace`. **Added declarations:** `SeventeenFunctions.harmonicMaassForm_part6_summary`.
- **7.10.3** `MockTheta.HarmonicMaass.bruinierFunke_coeff`, `MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow` (WEAKER): Pointer targets `9.4.4` and `9.4.6` prove integrability, the Bruinier–Funke pairing formula, and existence of a nonconstant principal part when $\xi_{2-k} F \ne 0$, while omitting from `7.10.3`'s pointer cell the clause that $\xi_{2-k}$ maps $H_{2-k}(\Gamma)$ into $S_k(\Gamma)$ (proved separately in row `9.2.9`) and taking cusp/coset representatives as hypotheses in `bruinierFunke_coeff`. **Added declarations:** `SeventeenFunctions.bruinierFunke_part6_full`.

### Other (definition or bookkeeping)

- **7.2.1** `MockTheta.SeventeenFunctions.IsEulerian` (DIFFERENT): Formalizes TeX's formal-power-series predicate $M(q) \in \mathbb{C}[[q]]$ as pointwise `tsum` equality on `{q : ℂ / ‖q‖ < 1}` for functions `M : ℂ → ℂ` (equivalent on the open unit disc since `he_grow` and `hden_inv` force absolute convergence, but unconstrained on `‖q‖ ≥ 1`). As a shape condition it holds for `0`, `1` and every natural number (`SeventeenFunctions.isEulerian_zero`, `isEulerian_one`, `isEulerian_natCast`), and its restrictions to the disc form a countable class, so not every constant is Eulerian (`SeventeenFunctions.eulerian_countable_on_disc`, `countable_isEulerian_const`, `exists_const_not_isEulerian`; all in `SeventeenFunctions/EulerianCountable.lean`, imported in `MockTheta/Counterparts/IndexFormalAndExplicitLevel.lean`). **Added declarations:** `Extras.Guarded2.isEulerian_zero`, `Extras.Guarded2.isEulerian_one`, `Extras.Guarded2.isEulerian_countable`, `Extras.Guarded2.eulerianTermToFPS`, `Extras.Guarded2.IsEulerianFPS`, `Extras.Guarded2.eulerianTerm_toFPS_hasSum`, `Extras.Guarded2.isEulerianFPS_implies_isEulerian`. **Notes:** (1) `Guarded2.isEulerian_countable` and `SeventeenFunctions.eulerian_countable_on_disc` are **not identical statements** (the former proves the set of restrictions to `{q : ℂ // ‖q‖ < 1}` is countable; the latter proves there exists a countable set `S : Set (ℂ → ℂ)` containing a representative agreeing on the disc); both are correct, and `MockTheta/Counterparts/IndexFormalAndExplicitLevel.lean` imports `MockTheta.SeventeenFunctions.EulerianCountable` alongside `MockTheta.Counterparts.Index`. (2) `MockTheta/Counterparts/LerchBundleEulerianExplicitLevel.lean` instantiates `IsEulerianFPS`, disc `HasSum`, and `ℂ[[q]]` uniqueness for all 20 `TwentyFn` and all 17 `SeventeenFn` series (`SeventeenFunctions.twentyEulerianData_isEulerianFPS`, `twentyEulerianData_fps_hasSum`, `twentyEulerianData_fps_unique`, `seventeenEulerianData_*`).
- **7.3.2** `MockTheta.SeventeenFunctions.Fifth.f0` (EXACT): All ten fifth-order series `f0, f1, F0, F1, psi0, psi1, phi0, phi1, chi0, chi1` are defined term-for-term identically to TeX in `Kernel/FifthOrder.lean`, but the Lean-declaration cell of `STATEMENTS.md` lists only `MockTheta.SeventeenFunctions.Fifth.f0` out of the ten `\lean{}` names. **Added declarations:** `Extras.Guarded2.FifthOrderFn`, `Extras.Guarded2.allTenFifthOrderList`, `Extras.Guarded2.allTenFifthOrder_eq_kernel`, `Extras.Guarded2.allTenFifthOrder_isEulerian_and_differentiableOn`. Note: that cell is not changed; all ten fifth-order series live in `MockTheta/Kernel/FifthOrder.lean` and are explicitly enumerated in `Extras.Guarded2.allTenFifthOrder_eq_kernel` and `allTenFifthOrderList`.

### Further notes

- **7.3.6.** The statement of the row is `SeventeenFunctions.twentyEulerianData_fps_hasSum` together
  with `SeventeenFunctions.twentyEulerianData_isEulerianFPS` (the formal series of the explicit
  table is Eulerian, and its coefficients sum to `M(q)` for `‖q‖ < 1`), with uniqueness
  `twentyEulerianData_fps_unique`, and the same for `seventeenEulerianData_*`
  (`Counterparts/LerchBundleEulerianExplicitLevel.lean`). On its own,
  `twentyEulerianData_isEulerianFPS` says nothing about `M`: `IsEulerianFPS (eulerianTermToFPS T)`
  holds for every `T` by definition.
- **7.3.2.** The Lean-declaration cell of `STATEMENTS.md` lists all ten fifth-order series; they are defined
  in `MockTheta/Kernel/FifthOrder.lean` and enumerated in
  `Extras.Guarded2.allTenFifthOrder_eq_kernel`.
- **7.9.7.** `SeventeenFunctions.R2_explicit_level_forall`,
  `SeventeenFunctions.R2_explicit_level_of_principalPart`,
  `SeventeenFunctions.R2_dilated_twenty_explicit_level_forall` and
  `SeventeenFunctions.R2_dilated_twenty_explicit_level_of_principalPart`
  (`Counterparts/LerchBundleEulerianExplicitLevel.lean`) are universally quantified in `σ` and
  `N₀`. Correction to an audit draft: it said that `all_seventeen_R2` contains the unnormalised
  limit `→ c_M`. It does not. It gives, for each root of unity, a cutter and the existence of the
  radial limits for `h_M` and `q^γ M`, and one for every dilation. The limit values are in
  `SeventeenFunctions.R2_explicit`; the unnormalised limit is `e(-γr)(-L_ζ) + c_M`.
- **7.8.2.** `R1_sharp_M_ratio` is stated for `δ = 1` only; general `δ` is in
  `R1_sharp_general_delta` under `‖h_M(τ_t)‖ → ∞`, not instantiated for the 20 functions with
  `μ > 0` (see the entry for row `7.8.2`).
- **Unused hypotheses (harmless; the conclusions hold without them).** `hr0`, `hr1` in
  `SeventeenFunctions.all_seventeen_R2` and transitively in `SeventeenFunctions.R2_unnormalised`
  (clean version: `SeventeenFunctions.R2_unnormalised_clean`, alongside
  `SeventeenFunctions.R2_explicit`); `hcop` in `SeventeenFunctions.Rab_radial_limit_rational`
  (`SeventeenFunctions.Rab_radial_limit_rational_clean`); `0 < σ 1 0` in
  `SeventeenFunctions.seventh_R2_explicit` part (1)
  (`SeventeenFunctions.seventh_R2_explicit_part1_clean`); `hM` and `hδ : 0 < δ` in
  `SeventeenFunctions.RamanujanConditions.addConst`
  (`SeventeenFunctions.RamanujanConditions.addConst_clean`); `hL : 0 < L` in
  `SeventeenFunctions.Theta.extSymbol_eq_one` (`SeventeenFunctions.Theta.extSymbol_eq_one_clean`).
  All five clean statements are in `SeventeenFunctions/RedundantHypothesesDropped.lean`.
- **Bilateral reversal guards (`7.9.17`, `SeventeenFunctions.qPochhammer_neg_shift`).** Conjuncts
  4–5 of the original `SeventeenFunctions.qPochhammer_neg_shift` state bilateral `₂ψ₂` and `₁ψ₁`
  reversal equalities via raw `tsum` without convergence-annulus hypotheses (outside the
  convergence annulus both sides collapse to `0` by Lean's totalised `tsum`). Guarded versions with
  explicit summability are proved in `SeventeenFunctions/ChoiBaileyAnnulus.lean`:
  `twoPsiTwo_summable`, `onePsiOne_summable`, `twoPsiTwo_reversal_guarded`,
  `onePsiOne_reversal_guarded`, and `qPochhammer_neg_shift_guarded`.
- **7.9.35.** `companion .F1 0 = companion .chi1 0 = 1` (junk, `0⁻¹ = 0`); the paper's power series
  has constant term `2`. Use `SeventeenFunctions.Fifth.companionHol` (`companionHol_eq_companion`
  for `0 < ‖q‖ < 1`, `companionHol_F1_chi1_zero`) for statements that include `q = 0`.
- **Junk value at `0`.** `Guarded2.phi1NegDivQ` has the correct value `-1` at the removable point
  `0` (rows `6.9.2` / `7.6.1` / `8.12.1`).

## Chapter 8 — Bailey Pairs, Bailey's Lemma and the Bailey Chain

### Covered in part by added declarations

- **8.5.7** `MockTheta.BaileyChain.unitBaileyPair`: `BaileyChain.unitAlpha_displays`. Still not exposed: only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.unitBaileyPair_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).

### Junk value at an excluded point

- **8.2.4** `MockTheta.BaileyChain.gaussBinom_succ_left` (WEAKER): Proves both Pascal recurrences (under `(q)_{N+1} ≠ 0`) and polynomial integrality via complex evaluation away from `(q)_N = 0` rather than in `ℤ[q]`/`ℤ[[q]]`. **Added declarations:** `Extras.Guarded2.gaussBinomPoly_succ_left`, `Extras.Guarded2.gaussBinomPoly_succ_right`, `Extras.Guarded2.gaussBinomPoly_zero`, `Extras.Guarded2.gaussBinomPoly_self`, `Extras.Guarded2.gaussBinomPoly_of_gt`, `Extras.Guarded2.gaussBinomPoly_symm`, `Extras.Guarded2.gaussBinomPoly_aeval_pascal`, `Extras.Guarded2.gaussBinomPoly_aeval_eq`.
- **8.12.1** `MockTheta.FifthOrder.Fifth.chi0_rel`, `MockTheta.FifthOrder.Fifth.chi1_rel` (WEAKER): Proves Watson's `χ₀(q) = 2F₀(q) - φ₀(-q)` on `‖q‖ < 1` and `χ₁(q) = 2F₁(q) + q⁻¹ φ₁(-q)` on `0 < ‖q‖ < 1` (`q = 0` excluded in `chi1_rel`). **Added declarations:** `Extras.Guarded2.phi1NegDivQ`, `Extras.Guarded2.phi1NegDivQ_zero`, `Extras.Guarded2.phi1NegDivQ_eq`, `Extras.Guarded2.chi1_rel_full_disk`, `Extras.Guarded2.phi1NegDivQ_eq_sub_companionHol`, `Extras.Guarded2.phi1NegDivQ_differentiableOn`, `Extras.Guarded2.chi0_chi1_rel_full_disk`.

### Weaker than the TeX

- **8.3.3** `MockTheta.BaileyChain.qVandermonde` (WEAKER): Proves terminating `q`-Vandermonde summation, adding the analytic hypothesis `‖q‖ < 1` (and `q ≠ 0`) to a rational identity. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.qVandermonde_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.3.6** `MockTheta.BaileyChain.eulerTransformation` (WEAKER): Proves the analytic Euler transformation (`eulerTransformation`) and pointwise complex coefficient identity (`eulerTransformation_coeff`), rather than formal `ℂ(a,b,c)[[z]]`, with `hq0` unused in `eulerTransformation_coeff`. **Added declarations:** `BaileyChain.eulerTransformation_coeff_clean`, `BaileyChain.Formal.eulerTransformation_coeff_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (`eulerTransformation_coeff_ratFunc` over `RatFunc K` with `q = X` and `a, b, c` constants of `K`, not indeterminates). **Wording:** both `BaileyChain.eulerTransformation_coeff_clean` (`MockTheta/Counterparts/FullClausesBaileyToVectors.lean`, complex `a, b, c, q`) and `BaileyChain.Formal.eulerTransformation_coeff_ratFunc` (`MockTheta/Counterparts/FullClausesBaileyToVectors.lean`) are **coefficient identities** — equivalent in content to the TeX identity in `ℂ(a,b,c)[[z]]`, not literally an identity in a power series ring.
- **8.3.7** `MockTheta.BaileyChain.qPfaffSaalschutz` (WEAKER): Proves terminating balanced `q`-Pfaff–Saalschütz summation, adding `‖q‖ < 1` to a rational identity. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.qPfaffSaalschutz_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.4.1** `MockTheta.BaileyChain.jackson6phi5` (WEAKER): Proves Jackson's terminating very-well-poised `₆φ₅` summation (regular at `a = 1`), adding `‖q‖ < 1` rather than proving it over `ℚ(a,b,c,q)`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.jackson6phi5_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.5.2** `MockTheta.BaileyChain.BaileyPair_alpha_of_beta` (WEAKER): Proves Bailey inversion `BaileyPair_alpha_of_beta`, adding `q ≠ 0` and `‖q‖ < 1` to a finite triangular system. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.BaileyPair_alpha_of_beta_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.5.3** `MockTheta.BaileyChain.BaileyPair_finite` (WEAKER): Proves the finite Gaussian-binomial forms of `BaileyPairBase` for `a = 1, Q, Q^m`, adding `‖Q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.BaileyPair_finite_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.5.4** `MockTheta.BaileyChain.baileyLemma` (WEAKER): Proves Bailey's lemma (`baileyLemma`), adding `q ≠ 0` and `‖q‖ < 1` (plus `aq^{k+1} ≠ 1` from `def:bp`). **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.baileyLemma_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.5.5** `MockTheta.BaileyChain.baileyChain` (WEAKER): Proves the iterated `baileyChain` corollary, inheriting `q ≠ 0` and `‖q‖ < 1` from `baileyLemma`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.baileyChain_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.5.6** `MockTheta.BaileyChain.baileyLemma_limit` (WEAKER): Proves the limiting Bailey lemma (`baileyLemma_limit`), adding `q ≠ 0`, `‖q‖ < 1`, and `a ≠ 0`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered; a ≠ 0 is inherited from the theorem it is the limit of. **Added declarations:** `BaileyChain.Formal.baileyLemma_limit_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.9.2** `MockTheta.SeventhOrder.baileyPair_F0` (WEAKER): Proves `(BP_0)`, `(BP_1)`, `(BP_2)` and their Bailey-pair equivalences for `‖q‖ < 1` rather than unrestricted polynomial `q`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.baileyPair_F0_F1_F2_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.9.3** `MockTheta.BaileyChain.BP0_iff_recurrence` (WEAKER): Proves the first-order recurrence characterizations of `(BP_0)`, `(BP_2)`, `(BP_1)`, adding `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.BP0_iff_recurrence_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.9.6** `MockTheta.BaileyChain.Seventh.V_of_U` (WEAKER): Proves `V_n = (-1)^n 2 q^{C(n+1,2)} - (1 - q^n) q^{2n-2} U_{n-1}` for `n ≥ 1`, adding `q ≠ 0` and `‖q‖ < 1` to a polynomial identity. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.V_of_U_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.9.7** `MockTheta.BaileyChain.Seventh.U_closed` (WEAKER): Proves Andrews' recurrence and closed form `U_n = (-1)^{n-1} q^{C(n,2)} T_{n-1}`, adding `q ≠ 0`, `‖q‖ < 1` and omitting the `U_{2n}`/`U_{2n+1}` parity displays. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered; the parity displays are indeed omitted. **Added declarations:** `BaileyChain.Seventh.U_closed_with_parity`, `BaileyChain.Formal.U_closed_ratFunc`. Note: `U_closed_with_parity` adds the `U_{2n}`/`U_{2n+1}` parity displays over `ℂ` under the chapter's standing `0 < |q| < 1` hypothesis; `U_closed_ratFunc` proves the recurrence, closed form, and parity displays formally over `RatFunc ℚ` (covering the indeterminate reading, not analytic).
- **8.9.8** `MockTheta.BaileyChain.Seventh.three_pairs` (WEAKER): Proves Andrews' Lemma 12 (`Seventh.three_pairs`), adding `q ≠ 0` and `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.three_pairs_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.9.9** `MockTheta.BaileyChain.Seventh.pairs_of_Andrews` (WEAKER): Proves `𝒜_n(i)` identification with `A^{(i)}` and `(BP_0)`–`(BP_2)`, adding `q ≠ 0` and `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.pairs_of_Andrews_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.10.2** `MockTheta.BaileyChain.Fifth.four_pairs` (WEAKER): Proves all four fifth-order Gaussian-binomial identities and Bailey-pair forms (`Fifth.four_pairs`), adding `q ≠ 0` and `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.four_pairs_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.10.4** `MockTheta.BaileyChain.Andrews86.pair_one` (WEAKER): Proves Andrews' first Bailey pair (`Andrews86.pair_one`), adding `‖q‖ < 1` to a finite rational relation. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.pair_one_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.10.5** `MockTheta.BaileyChain.Andrews86.lemma_two` (WEAKER): Proves Andrews' Lemma 2 summation (`Andrews86.lemma_two`), adding `q ≠ 0` and `‖q‖ < 1` and silencing unused `hq0` via `have _ := hq0`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered; machine check, unused: BaileyChain.Andrews86.lemma_two: hq0. **Added declarations:** `BaileyChain.Andrews86.lemma_two_clean`, `BaileyChain.Formal.lemma_two_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (`lemma_two_ratFunc` over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.10.6** `MockTheta.BaileyChain.Andrews86.thm_three` (WEAKER): Proves Andrews' Theorem 3 (`Andrews86.thm_three`), adding `‖q‖ < 1` to a finite rational identity. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered; also `hb` is unused; machine check, unused: BaileyChain.Andrews86.thm_three: hb. **Added declarations:** `BaileyChain.Andrews86.thm_three_clean`, `BaileyChain.Formal.thm_three_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (`thm_three_ratFunc` over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.10.7** `MockTheta.BaileyChain.Andrews86.thm_four` (WEAKER): Proves Andrews' Theorem 4 (`Andrews86.thm_four`, including `b = 0`), adding `q ≠ 0` and `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.thm_four_ratFunc`. Note: **formal, constants of countable `K`, not analytic** (statement over `RatFunc K` for any countable field `K` with `K →+* ℂ`, `q = X`, parameters constants of `K`, not indeterminates).
- **8.10.8** `MockTheta.BaileyChain.Fifth.four_pairs_of_Andrews` (WEAKER): Proves the four specializations of `A'_n(a, b; Q)` (`Fifth.four_pairs_of_Andrews`), adding `‖q‖ < 1` (alongside `q ≠ 0` needed for `b = q⁻¹`). **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.four_pairs_of_Andrews_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.11.1** `MockTheta.FifthOrder.Fifth.hecke_psi0`, `MockTheta.FifthOrder.Fifth.hecke_psi1`, `MockTheta.FifthOrder.Fifth.hecke_phi0`, `MockTheta.FifthOrder.Fifth.hecke_phi1` (WEAKER): Proves `(A1)`–`(A4)` (`hecke_psi0`, `hecke_psi1`, `hecke_phi0`, `hecke_phi1`), excluding `q = 0` (`0 < ‖q‖`). **Assessment (difference partly valid):** chapter 8 has 0<|q|<1 as a standing hypothesis, but the row restates Chapter 6 identities, whose functions are defined for |q|<1 including q = 0. **Added declarations:** `FifthOrder.Fifth.hecke_psi0_disk`, `FifthOrder.Fifth.hecke_psi1_disk`, `FifthOrder.Fifth.hecke_phi0_disk`, `FifthOrder.Fifth.hecke_phi1_disk` (`MockTheta/Counterparts/FullClausesBaileyToVectors.lean`). **Duplicate note:** exact duplicates of `FifthOrder.Fifth.hecke_psi0_disc`, `hecke_psi1_disc`, `hecke_phi0_disc`, `hecke_phi1_disc` (`MockTheta/Counterparts/FullClausesLerchToFifthOrder.lean`, row `6.3.6`).
- **8.11.5** `MockTheta.BaileyChain.Fifth.A1_reduced` (WEAKER): Proves `A1_reduced` (polynomiality of `A'_n(1,0;q)` and `A'_n(q,0;q)` of lowest degree `C(n+1,2)` plus `(A1)`/`(A2)` reductions), adding `0 < ‖q‖` and stating polynomiality via evaluation away from `(z;z)_n = 0`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); polynomiality by evaluation is as stated. **Added declarations:** `BaileyChain.Formal.A1_reduced_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.11.6** `MockTheta.BaileyChain.Fifth.hecke_A_b0` (WEAKER): Proves the Hecke evaluations of `A_n(1, 0, q)` and `A_n(q, 0, q)` (`hecke_A_b0`), adding `‖q‖ < 1` to a finite Laurent identity. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.hecke_A_b0_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.11.7** `MockTheta.BaileyChain.Fifth.A1_A2` (WEAKER): Proves Andrews' `(A1)` and `(A2)` (`Fifth.A1_A2`), excluding `q = 0` (`0 < ‖q‖`). **Assessment (not a real difference):** the TeX statement is under 0<|q|<1 (Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627)); the Lean hypothesis is the TeX one. **Added declarations:** `BaileyChain.Fifth.A1_A2_disk`.
- **8.11.9** `MockTheta.BaileyChain.Fifth.A3_A4` (WEAKER): Proves Andrews' `(A3)` and `(A4)` (`Fifth.A3_A4`), excluding `q = 0` (`0 < ‖q‖`). **Assessment (not a real difference):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627). **Added declarations:** `BaileyChain.Fifth.A3_A4_disk`.
- **8.12.2** `MockTheta.BaileyChain.qPochhammer_neg_index` (WEAKER): Proves negative-index reflection `(q; q²)_{-n} = (-1)^n q^{n²} / (q; q²)_n`, adding `‖q‖ < 1`. **Assessment (difference partly valid):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627); only the reading with q an indeterminate (identity of rational functions) is not covered. **Added declarations:** `BaileyChain.Formal.qPochhammer_neg_index_ratFunc` (formal over `RatFunc ℚ`, not analytic).
- **8.12.3** `MockTheta.BaileyChain.Fifth.bilateral_F0`, `MockTheta.BaileyChain.Fifth.bilateral_F1` (WEAKER): Proves summability and bilateral evaluations `bilateral_F0` and `bilateral_F1`, excluding `q = 0` (`0 < ‖q‖`). **Assessment (difference partly valid):** the identities are under 0<|q|<1 by the standing hypothesis; but the TeX sentence on convergence says |q|<1. **Added declarations:** `BaileyChain.Fifth.bilateral_F0_disk`, `BaileyChain.Fifth.bilateral_F1_disk`.
- **8.12.4** `MockTheta.BaileyChain.Fifth.chi_iff_bilateral` (WEAKER): Proves `chi_iff_bilateral` on `0 < ‖q‖ < 1` (inheriting `0 < ‖q‖` from `bilateral_F0`/`bilateral_F1`). **Assessment (not a real difference):** Chapter 8 of the TeX has the standing hypothesis 0<|q|<1 for complex q (l. 20627). **Added declarations:** `BaileyChain.Fifth.chi_iff_bilateral_disk`.
- **8.12.9** `MockTheta.BaileyChain.Fifth.phi0_closing`, `MockTheta.BaileyChain.Fifth.phi1_closing` (WEAKER): Proves `phi0_closing` (`‖q‖ < 1`) and `phi1_closing` (`0 < ‖q‖ < 1`), adding `0 < ‖q‖` and leaving `hq1 : ‖q‖ < 1` unused in `phi1_closing`. **Assessment (difference partly valid):** hq1 is unused (machine check); 0<‖q‖ is the standing hypothesis of the chapter, not an addition; machine check, unused: BaileyChain.Fifth.phi1_closing: hq1. **Added declarations:** `BaileyChain.Fifth.phi1_closing_clean` (holds for `‖q‖ ≥ 1` via totalised `tsum`).

### Further notes

- **Standing hypothesis of Chapter 8.** Chapter 8 of the TeX has the standing hypothesis
  `0 < |q| < 1` for complex `q` (l. 20627). Reasons of the form "adds ‖q‖ < 1 / q ≠ 0" are
  therefore FALSE for analytic statements and only PARTLY true for finite identities (the reading
  with `q` an indeterminate is covered only by the formal counterparts below).
- **8.3.6.** `BaileyChain.eulerTransformation_coeff_clean` and
  `BaileyChain.Formal.eulerTransformation_coeff_ratFunc` are coefficient identities, equivalent in
  content to the `ℂ(a,b,c)[[z]]` power-series-ring identity.

### Formal `RatFunc` counterparts (25 entries: 14 `RatFunc K` vs 11 `RatFunc ℚ`)

All 25 formal Chapter 8 companions live in `MockTheta/Counterparts/FullClausesBaileyToVectors.lean` and are formal rational-function identities
in `q = X` (not analytic statements; Chapter 8 of the TeX has `0 < |q| < 1` complex, which the original statements already
match). They divide into two distinct groups:

- **14 `RatFunc K` entries — formal, constants of countable `K`, not analytic** (for any countable field `K` with an
  embedding `ι : K →+* ℂ`, with `q = X` and parameters `a, b, c, …` as constants in `K`, **not** additional formal
  indeterminates):
  1. `8.3.3` — `BaileyChain.Formal.qVandermonde_ratFunc`
  2. `8.3.6` — `BaileyChain.Formal.eulerTransformation_coeff_ratFunc` *(coefficient identity; see the note on row `8.3.6`)*
  3. `8.3.7` — `BaileyChain.Formal.qPfaffSaalschutz_ratFunc`
  4. `8.4.1` — `BaileyChain.Formal.jackson6phi5_ratFunc`
  5. `8.5.2` — `BaileyChain.Formal.BaileyPair_alpha_of_beta_ratFunc`
  6. `8.5.3` — `BaileyChain.Formal.BaileyPair_finite_ratFunc`
  7. `8.5.4` — `BaileyChain.Formal.baileyLemma_ratFunc`
  8. `8.5.5` — `BaileyChain.Formal.baileyChain_ratFunc`
  9. `8.5.6` — `BaileyChain.Formal.baileyLemma_limit_ratFunc`
  10. `8.5.7` — `BaileyChain.Formal.unitBaileyPair_ratFunc`
  11. `8.10.4` — `BaileyChain.Formal.pair_one_ratFunc`
  12. `8.10.5` — `BaileyChain.Formal.lemma_two_ratFunc`
  13. `8.10.6` — `BaileyChain.Formal.thm_three_ratFunc`
  14. `8.10.7` — `BaileyChain.Formal.thm_four_ratFunc`
- **11 `RatFunc ℚ` entries — parameter-free formal identities over `RatFunc ℚ`, not analytic:**
  `8.9.2` (`baileyPair_F0_F1_F2_ratFunc`), `8.9.3` (`BP0_iff_recurrence_ratFunc`), `8.9.6` (`V_of_U_ratFunc`),
  `8.9.7` (`U_closed_ratFunc`, alongside complex `BaileyChain.Seventh.U_closed_with_parity`), `8.9.8` (`three_pairs_ratFunc`),
  `8.9.9` (`pairs_of_Andrews_ratFunc`), `8.10.2` (`four_pairs_ratFunc`), `8.10.8` (`four_pairs_of_Andrews_ratFunc`),
  `8.11.5` (`A1_reduced_ratFunc`), `8.11.6` (`hecke_A_b0_ratFunc`), `8.12.2` (`qPochhammer_neg_index_ratFunc`).

## Chapter 9 — Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing

### Covered by added declarations

- **9.2.3** `MockTheta.HarmonicMaass.slash`: `slash_of_odd_Gamma0_four, slash_of_even`
- **9.7.2** `MockTheta.HarmonicMaass.R3_for_seventeen`, `MockTheta.HarmonicMaass.R3Conclusion`, `MockTheta.HarmonicMaass.WatsonFn`: `R3_full_for_seventeen, R3_full_for_watson, R3ConclusionFull.not_bounded`

### Covered in part by added declarations

- **9.7.1** `MockTheta.HarmonicMaass.R3_all_seventeen`: `HarmonicMaass.R3ConclusionFull.not_bounded`. Still not exposed: hM unused (original statement kept unchanged). **Added declarations:** `HarmonicMaass.R3_abstract_clean`. Note: `R3_abstract_clean`: hM dropped, conclusion R3ConclusionFull M γ cM 1 = original conclusion (L = 1) + non-boundedness.

### Weaker than the TeX

- **9.2.12** `MockTheta.HarmonicMaass.HarmonicMaassForm.fourier` (WEAKER): Takes quasi-period parameters $h > 0, \theta \in [0,1)$ as explicit hypotheses rather than asserting existence/uniqueness of $\theta \in [0,1)$ from finite index, and omits the immediate corollary sentence $F^- = O(e^{-\varepsilon v})$ for $\varepsilon < 2\pi m_0$. **Added declarations:** `HarmonicMaass.exists_quasiPeriod_of_finiteIndex`, `HarmonicMaass.fourier_nonhol_exp_decay`, `HarmonicMaass.HarmonicMaassForm.fourier_unconditional`.
- **9.2.14** `MockTheta.HarmonicMaass.dilated_completion_mem_harmonic` (WEAKER): Proves $\hat h_M(L\tau) \in H_{1/2}(\Gamma_1(L^2))$, holomorphic part $q^{L\gamma}(M(q^L)-c_M)$, and square-class support `p8:eq:squaresupport`, omitting the intermediate clause that $f^-$ is the period integral of a weight-$3/2$ unary theta function. **Added declarations:** `HarmonicMaass.periodStar_dilate`, `HarmonicMaass.unaryTheta_phi_no_shift`, `HarmonicMaass.dilated_completion_mem_harmonic_full`.
- **9.3.3** `MockTheta.HarmonicMaass.xi_of_harmonic` (WEAKER): States the kernel equivalence $\xi_{2-k}f = 0 \iff f \in M_{2-k}^!(\Gamma)$ only under the ambient assumption $f \in H_{2-k}(\Gamma,\chi)$ (omitting the standalone inclusion $M_{2-k}^! \subseteq H_{2-k}$ in $\ker\xi_{2-k} = M_{2-k}^!$), writes conjunct 1 with a raw `∑'` without an explicit `Summable` clause, and leaves hypothesis `hN4 : Odd k2 → 4 ∣ N` unused in the proof (for explicit `Summable` and without `hN4`, see `HarmonicMaass.xi_of_harmonic_summable` in `HarmonicMaass/XiOperatorSharp.lean`). **Added declarations:** `HarmonicMaass.weaklyHolomorphicForm_mem_harmonicSpace`, `HarmonicMaass.weaklyHolomorphicForm_mem_HarmonicMaassForm`, `HarmonicMaass.ker_xi_harmonicSpace_eq`, `HarmonicMaass.xi_of_harmonic_complete`.
- **9.3.4** `MockTheta.HarmonicMaass.shadow`, `MockTheta.HarmonicMaass.IsMockModular` (WEAKER): `IsMockModular` hardcodes integer negative exponents $-(n+1)$ at $\infty$ (valid when $T \in \Gamma$ has trivial multiplier, whereas `Γ` and `χ` are unconstrained parameters) and omits the non-triviality remark of TeX line 24839. **Added declarations:** `HarmonicMaass.IsMockModularGeneral`, `HarmonicMaass.IsMockModular.toGeneral`, `HarmonicMaass.harmonicSpace_isMockModularGeneral`, `HarmonicMaass.shadow_ne_zero_iff_not_weaklyHolomorphic`, `HarmonicMaass.IsMockModularGeneral.not_weaklyHolomorphic_of_shadow_ne_zero`.
- **9.4.4** `MockTheta.HarmonicMaass.bruinierFunke_coeff` (WEAKER): Proves absolute convergence and `{g, f} = (1/m) ∑_i h_i ∑_{ν ∈ (P i).exps} c_{g,i}(-ν) (P i).coeff ν` (with weaker `hdual` on `Γ` rather than `hatGamma Γ`), but takes cusp/coset representatives `As, h, γs` and singular parts `P` as inputs, writes `(P i).coeff` instead of $c^+_{f,\alpha}$ directly, and omits the remark $h_\alpha / m > 0$. **Added declarations:** `HarmonicMaass.cuspWeight_pos`, `HarmonicMaass.bruinierFunke_coeff_exists`.
- **9.5.3** `MockTheta.HarmonicMaass.nonholomorphic_part_radially_bounded` (WEAKER): Proves absolute convergence of the integral formula `p8:eq:Fminusint`, equality with the `incGamma` series of `9.2.12(b)`, and radial boundedness at every rational $r \in \mathbb{Q}$, but takes a quasi-period $(h > 0, \theta \in [0,1))$ at $\infty$ as an explicit hypothesis rather than deriving its existence from `Γ.FiniteIndex`. **Added declarations:** `HarmonicMaass.nonholomorphic_part_radially_bounded_unconditional`.

### Unused hypothesis

- **9.2.8** `MockTheta.HarmonicMaass.singularPart_unique_exponents` (EXACT): Formalizes all three parts (a), (b), (c) for `FinExpSum`, but hypothesis `ContinuousOn G uhp` is completely unused in the proof (`_` at `Harmonic.lean`). **Added declarations:** `HarmonicMaass.singularPart_unique_exponents_clean`.
- **9.3.2** `MockTheta.HarmonicMaass.xiOperator_slash` (EXACT): Proves naive-slash intertwining, Shimura-slash intertwining, multiplier conjugation, and antilinearity, but discards `(Odd k2 → γ ∈ CongruenceSubgroup.Gamma0 4)` and, in conjunct 4, both `ContDiffOn ℝ ∞ f uhp` and `τ ∈ uhp` as unused hypotheses (see `HarmonicMaass.xiOperator_const_mul` and `HarmonicMaass.xiOperator_slash_clean` in `HarmonicMaass/XiOperatorSharp.lean`). **Added declarations:** `HarmonicMaass.xiOperator_const_mul`, `HarmonicMaass.xiOperator_slash_clean`. Note: outside the dropped hypothesis the clean statement holds through Lean's totalised values: odd k2, γ ∉ Γ₀(4): statement about the totalised slash.
- **9.4.1** `MockTheta.HarmonicMaass.bruinierFunkePairing`, `MockTheta.HarmonicMaass.petersson`, `MockTheta.HarmonicMaass.petersson_props` (EXACT): Formalizes the coset-averaged Petersson product, Bruinier–Funke pairing, representative-independence, and strict positivity for continuous $S \not\equiv 0$, but `hΓ : Γ.FiniteIndex` (and the two `IntegrableOn` hypotheses in conjunct 1) are unused in the proof of `petersson_props`. **Added declarations:** `HarmonicMaass.petersson_props_clean`.
- **9.4.3** `MockTheta.HarmonicMaass.coset_T_orbits` (EXACT): Proves the coset-orbit bijection $\hat\Gamma \cdot A_i \cdot T^r$ ($0 \le r < h_i$) and index identity $m = \sum_i h_i$ for a subgroup $G \ni -1$, with `hG : G.FiniteIndex` unused in the proof (implied by finite `As` and `hh`). **Added declarations:** `HarmonicMaass.coset_T_orbits_clean`.

### Other (definition or bookkeeping)

- **9.2.4** `MockTheta.HarmonicMaass.HarmonicMaassForm`, `MockTheta.HarmonicMaass.HarmonicMaassFormMG`, `MockTheta.HarmonicMaass.harmonicSpace` (DIFFERENT): `HarmonicMaassForm`/`HarmonicMaassFormMG` omit the TeX group/character domain constraints ($\Gamma \in \{\Gamma_0(N), \Gamma_1(N)\}$, $4 \mid N$ for half-integral weight, $\chi \bmod N$) and `harmonicSpace` omits `Γ.FiniteIndex` from the set predicate itself (passed separately in theorems). **Added declarations:** `Extras.Guarded2.HarmonicMaassFormGuarded`, `Extras.Guarded2.HarmonicMaassFormMGGuarded`, `Extras.Guarded2.harmonicSpaceGuarded`, `Extras.Guarded2.HarmonicMaassFormGuarded_eq`, `Extras.Guarded2.HarmonicMaassFormMGGuarded_eq`, `Extras.Guarded2.harmonicSpaceGuarded_eq`, `Extras.Guarded2.HarmonicMaassFormGuarded_domain_props`. **Note:** the guarded sets are `rfl`-equal to the originals (`_eq` theorems; the constraints are unused proof arguments), and the `χ` guard is **unitarity on units mod `N` only** (`∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1`), **NOT** periodicity or multiplicativity — a non-periodic, non-multiplicative `χ` passes (it is not a `DirichletCharacter ℂ N`; the docstring in `Counterparts/WellDefinedAndFormal.lean` says so and does not claim the exact TeX group and character constraints). **Further declarations (`MockTheta/HarmonicMaass/DirichletCharacterSpaces.lean`):** `HarmonicMaass.HarmonicMaassFormNebentypus`, `HarmonicMaass.HarmonicMaassFormMGNebentypus`, `HarmonicMaass.HarmonicMaassFormDirichlet`, `HarmonicMaass.HarmonicMaassFormMGDirichlet` take `χ : DirichletCharacter ℂ N` (`[NeZero N]`, `Odd k2 → 4 ∣ N`, `Γ ∈ {Γ₀(N), Γ₁(N)}`), matching TeX l. 24529–24544; for fixed `χ` they are `rfl`-equal to `HarmonicMaassForm k2 Γ (dirichletToInt χ)`. Non-vacuity: `θ` (`Γ₀(4)`, `χ = 1`), `θ(2τ)` (`Γ₀(8)`, `chi8C ≠ 1`), the completions on `Γ₁(L²)`. Caveat: `exists_guarded_space_ne_all_dirichlet_gamma1` separates the old guard from the Dirichlet family only through a space whose members all vanish on `ℍ`. **Note (a review outside this repository):** the separation cannot be made non-degenerate: every guarded space with a member that is non-zero somewhere on `ℍ` equals a Dirichlet space (same `k2`, `N`, `Γ`). For `Γ₁(N)` this is machine-checked in a scratch Lean file outside the repository (`guarded_gamma1_eq_dirichlet`, standard axioms only; then the space equals every Dirichlet space). For `Γ₀(N)` it is a paper proof only (not checked in Lean; it uses that `θ` has no zeros on `ℍ`). Not added to the repository.

### Further notes

- **`HarmonicMaass.RadiallyBoundedAt` differs from the TeX** (`MockTheta/HarmonicMaass/Defs.lean`,
  TeX l. 25042): the TeX asks for `sup_{0<t≤1} |Φ(r+it)| < ∞`; the Lean predicate only asks for a
  bound on some interval `0 < t < t₀`, so it is strictly weaker in general
  (`HarmonicMaass.exists_radiallyBoundedAt_not_TeX`: `Φ(τ) = 1/(Im τ - 1/2)` at `r = 0`).
  `MockTheta/HarmonicMaass/RadialBoundTeXReading.lean` adds new declarations (the original
  definition and all original statements are unchanged): `HarmonicMaass.RadiallyBoundedAtTeX` is
  the TeX reading; `HarmonicMaass.radiallyBoundedAt_iff_TeX` proves the two agree for `Φ`
  continuous on `ℍ`. Every public theorem with a positive `RadiallyBoundedAt` conclusion has a TeX
  version: for row `9.5.3` the statement of TeX strength is
  `HarmonicMaass.nonholomorphic_part_radially_bounded_unconditional_TeX` (proved without a
  continuity hypothesis, by bounding `F⁻` on `{t ≥ t₀}` from the expansion of `ξ_κ F`);
  `HarmonicMaass.nonholomorphic_part_radially_bounded_TeX` keeps the extra hypotheses of the
  conditional theorem `HarmonicMaass.nonholomorphic_part_radially_bounded` (`h`, `θ`, `0 < h`,
  `0 ≤ θ < 1`, `QuasiPeriodic F h θ`), which the TeX lemma does not have; and
  `HarmonicMaass.R3_for_seventeen_TeX` (row `9.7.2`, `(P3)`; continuity of `F - q^γ (M - c_M)` on
  `ℍ` is proved there). All other uses are hypotheses (Lean theorem stronger) or negated
  conclusions such as `R3Conclusion`, `R3FiniteSums`, `¬ ∀ r, RadiallyBoundedAt …` (Lean
  conclusion stronger, since `¬ RadiallyBoundedAt ⇒ ¬ RadiallyBoundedAtTeX`), except theorems that
  refute a predicate containing `¬ RadiallyBoundedAt`, such as
  `ThirdOrder.not_isMockThetaFiniteSums_inv_qPochhammerInf` (`ThirdOrder/MockFiniteSums.lean`);
  there the difference in question is identically `0`, so the TeX reading gives the same result.
- **Definition re-derivation (UNCLEAR, a reading).** `HarmonicMaass.IsMockModular` is exact for
  `Γ₀(N)`/`Γ₁(N)` but narrower than a general finite-index reading (see row `9.3.4`,
  `IsMockModularGeneral`).
- **9.2.4.** `HarmonicMaassFormGuarded`, `HarmonicMaassFormMGGuarded`, and `harmonicSpaceGuarded`
  are `rfl`-equal to the originals (constraints are unused proof arguments), and the `χ` guard is
  **unitarity on units mod `N` only** (`∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1`), NOT
  periodicity or multiplicativity (a non-periodic, non-multiplicative `χ` passes; it is not a
  `DirichletCharacter ℂ N`); their docstrings say so.
  `MockTheta/HarmonicMaass/DirichletCharacterSpaces.lean` adds
  `HarmonicMaass.HarmonicMaassFormNebentypus` (`Γ₀(N)`) and `HarmonicMaass.HarmonicMaassFormDirichlet`
  (`Γ ∈ {Γ₀(N), Γ₁(N)}`), with manageable-growth versions, indexed by a genuine
  `χ : DirichletCharacter ℂ N`, with `[NeZero N]` and `Odd k2 → 4 ∣ N`; the law is
  `f |_k γ = χ(d) f` with `d = γ 1 1` (matching `jAut γ τ = cτ + d`). For a fixed `χ` the set of
  functions is the same as the existing `HarmonicMaassForm k2 Γ (dirichletToInt χ)` (`rfl`); what
  changes is the parameter class (`range_dirichletToInt_ssubset_unitNorm`). Non-zero members
  exist: `θ` on `Γ₀(4)` (`χ = 1`), `θ(2τ)` on `Γ₀(8)` with the nontrivial character `chi8C`, and
  the non-holomorphic completions on `Γ₁(L²)`. Caveat: the space-level separation
  `exists_guarded_space_ne_all_dirichlet_gamma1` is witnessed only by a guarded space all of whose
  members vanish on `ℍ` (checked in Lean), so it shows a different set-valued family, not a
  non-zero form that the unitarity guard admits and no Dirichlet character reproduces. The module
  docstring and the docstring of `exists_guarded_space_ne_all_dirichlet_gamma1` in
  `HarmonicMaass/DirichletCharacterSpaces.lean` say this. A guarded space with a member non-zero
  somewhere on `ℍ` always equals a Dirichlet space; machine-checked (scratch file, outside the
  repository) for `Γ₁(N)`, paper proof only for `Γ₀(N)`.
- **9.2.3 / 9.2.4, correction to an audit statement.** One audit said that `slash 1 f S` vanishes
  identically because `extJacobiSym 1 0 = 0`, so that `HarmonicMaassForm 1 ⊤ 1` would force
  `f = 0`. This consequence is false: `extJacobiSym 1 0 = 1` and `slashFactor 1 S ≠ 0` (checked in
  a scratch Lean file). A re-check marked row 9.2.4 "TRUE"; that verdict is wrong for this part of
  the reason. The decision for the row (a note; the symbols are the paper's on Γ₀(4),
  `HarmonicMaass/Symbols.lean`) is unaffected.
- **Unused hypotheses.** `hM` in `HarmonicMaass.R3_all_seventeen` (original statement kept
  unchanged); `τ ∈ uhp` in conjunct 4 alongside `ContDiffOn ℝ ∞ f uhp` and `Odd k2 → γ ∈ Γ₀(4)` in
  `HarmonicMaass.xiOperator_slash` (clean versions: `HarmonicMaass.xiOperator_const_mul` and
  `HarmonicMaass.xiOperator_slash_clean`); `hN4 : Odd k2 → 4 ∣ N` in `HarmonicMaass.xi_of_harmonic`
  (`HarmonicMaass.xi_of_harmonic_summable`). The clean statements are in
  `HarmonicMaass/XiOperatorSharp.lean`.
- **Summability of `f⁻` in `HarmonicMaass.xi_of_harmonic` (`9.3.3`).** Conjunct 1 of the original
  `HarmonicMaass.xi_of_harmonic` writes the non-holomorphic part `f⁻` inside `f τ - ∑' n, ...` as a
  raw `∑'` without stating `Summable` (and carries unused `hN4`).
  `HarmonicMaass.xi_of_harmonic_summable` in `HarmonicMaass/XiOperatorSharp.lean` supplies
  explicit `Summable` for `f⁻` and drops `hN4`.
- **9.7.1.** `HarmonicMaass.R3_abstract` is a clearer alias of `R3_all_seventeen`, a theorem about
  one function `M`.
- **Definitions compared by reading.** `IsCuspReps`, `petersson`, `completion`, `harmonicSpace`,
  `CuspCondAt`, `qperCoeff` were compared with the TeX by one AI model, all six MATCH; a second AI
  model read that report and the `IsCuspReps` argument, not the other five in full.

## Chapter 10 — Hickerson's Proof of the Fifth Order Mock Theta Conjectures

### Covered by added declarations

- **10.3.2** `MockTheta.MockThetaConjectures.Hickerson.quasi_periodic_rigidity`: `MockThetaConjectures.Hickerson.quasi_periodic_zero_free`
- **10.3.14** `MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12`: `MockThetaConjectures.Hickerson.theta_identities_level12_theta4 (0<|q|<1)`
- **10.6.1** `MockTheta.MockThetaConjectures.Hickerson.nine_theta_terms`: `nine_theta_terms_guarded`
- **10.6.3** `MockTheta.MockThetaConjectures.Hickerson.nine_theta_functional_equations`: `nine_theta_functional_equations_guarded`
- **10.8.9** `MockTheta.MockThetaConjectures.Hickerson.kronecker_dictionary`: `MockThetaConjectures.Hickerson.kronecker_dictionary_quotients`
- **10.8.10** `MockTheta.MockThetaConjectures.Hickerson.kronecker_relations`: `MockThetaConjectures.Hickerson.kronecker_sigma_relations`

### Covered in part by added declarations

- **10.3.1** `MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_annulus`: `MockThetaConjectures.Hickerson.eq_zero_of_laurentCoeff_eq_zero, laurent_rules_differentiableOn, laurent_expansion_unbounded`. Still not exposed: uniform convergence and (b), (d) for r₂ = ∞. **Added declarations:** `MockThetaConjectures.Hickerson.laurent_expansion_annulus_unbounded`.

### Weaker than the TeX

- **10.2.4** `MockTheta.MockThetaConjectures.Hickerson.exponent_function_principle` (WEAKER): Generalizes signs $\varepsilon_i \in \{\pm 1\}$ to arbitrary integers in `ℤ`, but proves periodicity of $e(n) \bmod M$ in separate helper `expFun_mod_eq` (`Toolkit.lean`) rather than as a conjunct of `exponent_function_principle` and leaves the concluding closure remark informal. **Added declarations:** `MockThetaConjectures.Hickerson.exponent_function_principle_full`.
- **10.3.3** `MockTheta.MockThetaConjectures.Hickerson.coef_functional_equation` (WEAKER): Proves all Laurent recurrence and theta-basis formulas in `(a)` and `(b)`, omitting the concluding sentence in `(a)` that the space of solutions has dimension $\le n$. **Added declarations:** `MockThetaConjectures.Hickerson.coef_functional_equation_finrank`.
- **10.8.3** `MockTheta.BaileyChain.euler_one`, `MockTheta.BaileyChain.euler_two` (WEAKER): Restatement pointer to `8.3.2`: `euler_two` proves `(E1)` for all $z \in \mathbb{C}$ (stronger) and `euler_one` proves `(E2)` for $\/z\/ < 1$, while `(E1')` ($z \mapsto -z$) is in `TenWatson.euler_E1'` (`TenWatson.lean`) rather than in the `STATEMENTS.md` cell. **Added declarations:** `MockThetaConjectures.Hickerson.euler_identities_full`.
- **10.8.5** `MockTheta.MockThetaConjectures.Hickerson.psi_reduction` (WEAKER): Proves $\Psi_\delta = q^\delta(E_\delta + O_\delta)$, the four evaluations of $E_\delta, O_\delta$, `(W4)`, and `(W1)`, while placing $\Psi_0 = \psi_1$, $\Psi_1 = \psi_0$, and $\Psi_\delta = q^\delta \sum_n q^{n^2+2\delta n} R_n$ in separate lemmas `Psi_watson_zero/one` and `Psi_watson_eq_sum_R` (`TenWatson.lean`). **Added declarations:** `MockThetaConjectures.Hickerson.psi_reduction_full`.

### Unused hypothesis

- **10.4.3** `MockTheta.MockThetaConjectures.Hickerson.g_rank` (EXACT): Proves the Dyson rank formulas for $g, \Phi, \Psi$, but leaves `hq1 : ‖q‖ < 1` (`AFunction.lean`) and both `x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k` in conjunct 1 (`AFunction.lean`) completely unused in the proof. **Added declarations:** `MockThetaConjectures.Hickerson.g_rank_clean`. Note: drops `hq1 : ‖q‖ < 1` as well as `x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k` in conjunct 1; outside the dropped guards (`‖q‖ ≥ 1`, `x = 0`, `x ∈ q^ℤ`) it holds only through Lean's totalised values (`tsum`, `0⁻¹ = 0`, division by `0`; `g 0 q = 0` follows).

### Further notes

- **10.6.1 and 10.6.3.** The statements of these rows are `nine_theta_terms_guarded` and
  `nine_theta_functional_equations_guarded` (`MockThetaConjectures/NineThetaPoleFree.lean`). The
  unguarded original `nine_theta_terms` and `nine_theta_functional_equations` are also true at the
  poles, but only through `x / 0 = 0`.
- **10.6.3, correction to an audit statement.** The guard `z⁵ ∉ (q¹⁰)^ℤ` alone excludes all poles;
  the audit's second guard `z⁵ ∉ (q⁶)^ℤ` is not needed (`nine_theta_functional_equations_guarded`).

## Chapter 11 — The Fifth Order Vector Is Congruence-Modular

### Covered by added declarations

- **11.6.1** `MockTheta.FifthOrderVector.Theta.jacobi_basic`: `FifthOrderVector.Theta.jacobi_supplements, FifthOrderVector.Theta.jacobiSym_generator`
- **11.6.5** `MockTheta.FifthOrderVector.Theta.nuTheta`: `nuTheta_of_mem_Gamma0_four, epsD_of_odd, extJacobiSym_cases`
- **11.6.10** `MockTheta.FifthOrderVector.Theta.theta_gamma0_four`: `FifthOrderVector.Theta.theta_law_of_c_eq_zero`
- **11.7.9** `MockTheta.FifthOrderVector.Theta.monomial_principal`: `FifthOrderVector.Theta.monomial_principal_symbol`

### Weaker than the TeX

- **11.5.2** `MockTheta.FifthOrderVector.Theta.slash_half_variable` (WEAKER): States an existential finite-index subgroup $\Gamma_B$ contained in $\{b \text{ even},\, \gamma'' \in \Gamma_A\}$ (rather than equality) and an existential finite-image multiplier $\varepsilon_{BT}$ for $B/T$ (rather than $\kappa \cdot \varepsilon$ with $\kappa \in \{\pm 1\}$, documented omission G4). **Added declarations:** `FifthOrderVector.Theta.slash_half_variable_exact`.

### Unused hypothesis

- **11.6.4** `MockTheta.FifthOrderVector.Theta.jacobi_reciprocity` (EXACT): Proves quadratic reciprocity for odd positive integers, with hypothesis `hcop : Nat.Coprime m n` (`ThetaLaw.lean`) completely unused in the proof (`0 = 0` when not coprime). **Added declarations:** `FifthOrderVector.Theta.jacobi_reciprocity_clean`. Note: outside the dropped hypothesis the clean statement holds through Lean's totalised values: non-coprime m, n: both sides 0 (totalised Jacobi symbol).
- **11.7.5** `MockTheta.FifthOrderVector.Theta.phase_integral` (EXACT): Proves $m, n \in 2Nt\mathbb{Z}$ and integrality of $E$ on $\Gamma(2N^2 t)$ for $w \in (\frac1N\mathbb{Z})^2$, with hypothesis `ht : 0 < t` (`Congruence.lean`) completely unused in the proof. **Added declarations:** `FifthOrderVector.Theta.phase_integral_clean`.
- **11.7.10** `MockTheta.FifthOrderVector.Theta.sum_congruence` (EXACT): Proves $F(\gamma\tau) = \nu_\theta(\gamma)\sqrt{c\tau+d}\,F(\tau)$ on $\Gamma(2N^2 M)$ for sums of theta monomials, with hypotheses `hNpos`, `hNeven`, `hMpos` (`Congruence.lean`) completely unused in the proof (already carried in `ThetaMonomial`). **Added declarations:** `FifthOrderVector.Theta.sum_congruence_clean`. Note: when the sum is empty (`r = 0`) and `N = M = 1`, `γ ∈ Γ(2) ⊄ Γ₀(4)` evaluates totalised `nuTheta γ` on `0 = nuTheta γ * sqrtBranch (...) * 0`.

### Further notes

- **`ν_θ` in Chapters 11 and 12.** All 25 declarations whose statement contains `nuTheta` were
  read. 23 are restricted to `Γ(N)` or `Γ₁(N)` with `4 ∣ N`, by a numeral, by `N` even in
  `Γ(2N²M)`, or by a hypothesis `4 ∣ L` / `8 ∣ L`. The other two are the definition itself and the
  private algebraic lemma `sc_slash`. `thetaLawProp` (a definition on all of SL₂(ℤ)) is asserted
  in four theorems (rows 11.6.6, 11.6.8, 11.6.9, 11.6.10), all for elements of `Γ₀(4)`. The
  occurrences inside proofs were audited by a second AI model (238 lines in 9 files; every
  evaluation guarded, two local `have`s inside `nu_theta_periodic` quantify without `Odd x` but
  are used only at odd arguments), which added `Guarded2.sc_slash_guarded` and
  `Guarded2.thetaLawProp_guarded`; that report was read, not every proof line.

## Chapter 12 — The Third and Seventh Order Vectors Are Congruence-Modular

### Covered in part by added declarations

- **12.6.2** `MockTheta.ThirdSeventhVectors.Third.chi_rho_principal`: `ThirdSeventhVectors.Third.chi_rho_phi_psi_nu_principal (laws)`. Still not exposed: unconditional holomorphic-part clause for ρ. **Added declarations:** `ThirdSeventhVectors.Third.chi_rho_principal_unconditional`.
- **12.7.2** `MockTheta.ThirdSeventhVectors.Third.phi_psi_principal`: `ThirdSeventhVectors.Third.chi_rho_phi_psi_nu_principal (laws)`. Still not exposed: holomorphic parts are in 12.9.3. **Added declarations:** `ThirdSeventhVectors.Third.phi_psi_principal_unconditional`.
- **12.8.3** `MockTheta.ThirdSeventhVectors.Third.nu_principal`: `ThirdSeventhVectors.Third.chi_rho_phi_psi_nu_principal (laws)`. Still not exposed: unconditional holomorphic-part clause for ν. **Added declarations:** `ThirdSeventhVectors.Third.nu_principal_unconditional`.

### Weaker than the TeX

- **12.9.4** `MockTheta.ThirdSeventhVectors.allSeventeen_gamma1` (WEAKER): Stated as a generic conditional implication from $\Gamma(K)$-modularity (`K ∈ [216, 432, 1296, 864, 74088, 108000, 216000]`) to $\Gamma_1(K^2)$-modularity of $g(\tau) = \hat h(K\tau)$, rather than naming the 20 concrete completions directly (the concrete $\Gamma_1(L^2)$ statement is proved in `7.7.28` and `9.2.14`). **Added declarations:** `ThirdSeventhVectors.allTwenty_gamma1_concrete`, `ThirdSeventhVectors.allSeventeen_gamma1_concrete`.

### Unused hypothesis

- **12.8.1** `MockTheta.ThirdSeventhVectors.Third.dilate2_principal` (EXACT): Proves that $G/\gamma = \nu_\theta(\gamma)G$ on $\Gamma(L)$ ($4 \mid L$) implies $G(2\,\cdot)/\gamma = \nu_\theta(\gamma)G(2\,\cdot)$ on $\Gamma(2L)$, with hypothesis `hLpos : 0 < L` (`Principal.lean`) completely unused in the proof. **Added declarations:** `ThirdSeventhVectors.Third.dilate2_principal_clean`.
- **12.2.2** `MockTheta.ThirdSeventhVectors.Theta.phase_principal` (EXACT): Delegates directly to `phase_integral` (`11.7.5`), inheriting the unused hypothesis `ht : 0 < t` (`Duality.lean`). **Added declarations:** `ThirdSeventhVectors.Theta.phase_principal_clean`.
- **12.3.2** `MockTheta.ThirdSeventhVectors.vector_multiplier_from_shadow` (EXACT): Proves $H/\gamma = \nu_\theta(\gamma)H$ on $\Gamma(L)$ ($8 \mid L$) from shadow linear independence and weight-$3/2$ transformation, leaving four hypotheses (`hρT`, `hρS`, `hGhat_hol`, `hLpos` at `Duality.lean`) completely unused in the proof. **Added declarations:** `ThirdSeventhVectors.vector_multiplier_from_shadow_clean`.
- **12.3.5** `MockTheta.ThirdSeventhVectors.nonvanishing_of_leading_term` (EXACT): Proves absolute convergence for $\mathrm{Im}\,\tau \ge 1$ and non-vanishing for $\mathrm{Im}\,\tau \ge y_0$ (hence $u \not\equiv 0$), with hypothesis `hΛ_cnt : Λ.Countable` (`Duality.lean`) completely unused in the proof. **Added declarations:** `ThirdSeventhVectors.nonvanishing_of_leading_term_clean`.

### Further notes

- See the note on `ν_θ` in Chapter 11, which covers Chapters 11 and 12.
