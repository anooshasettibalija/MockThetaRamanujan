# Appendix: Verification

This appendix records how the library was checked: what was checked, how, by what, the results,
and what is still open. It has two parts. The **machine checks** (build, absence of `sorry`,
axioms, kernel re-check, numeric tests) can be repeated by anyone with the commands in §A.6.
The **statement-fidelity checks** compare the Lean statements and definitions with the
blueprint ([`blueprint/blueprint.pdf`](blueprint/blueprint.pdf)). Lean cannot do this
comparison, so it was done by reading. All of that reading was done by AI models. A small number
of the mathematical statements were also read in full by the author named in
[`../AUTHORS.md`](../AUTHORS.md). No human has reviewed the proofs.

Row numbers such as `9.5.3` are the numbers of the blueprint's numbered statements (chapter,
section and counter), as listed in [`STATEMENTS.md`](STATEMENTS.md) with their Lean declarations. The differences that remain between the Lean
statements and the blueprint are listed one by one in
[`KNOWN_DIFFERENCES.md`](KNOWN_DIFFERENCES.md). This appendix summarises them by topic.

## A.1 What a `closed` row means

A numbered statement (row) marked `closed` in [`STATEMENTS.md`](STATEMENTS.md) and
[`../STATUS.md`](../STATUS.md) has:

- a Lean statement that passed at least one AI fidelity review against the blueprint, up to the
  differences and caveats listed in `KNOWN_DIFFERENCES.md`;
- a proof that compiles, without `sorry`, `admit` or `sorryAx`;
- no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

It does **not** mean that a human expert, or anyone outside the project, has verified the row.
Lean also cannot decide whether the modern readings of "theta function", "Eulerian series" and
conditions (R2)/(R3) are what Ramanujan meant (§A.4). All 487 rows are `closed`.

## A.2 Machine checks

**Toolchain.** Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`),
pinned in `lean-toolchain` and `lake-manifest.json`.

**Build.** `lake build` compiles every module of the library from source, with Mathlib prebuilt
by `lake exe cache get`. Builds from scratch were repeated in fresh clones with no build
artifacts of the library present.

**Absence of `sorry` and of axioms.** `scripts/check.sh` builds the library and then scans
`MockTheta/` for `sorry`, `admit`, `sorryAx` and `axiom` declarations.

**Axioms.** `#print axioms` was run on the headline theorems and on every Lean name cited in the
closed rows. [`../MockTheta/Headline/Axioms.lean`](../MockTheta/Headline/Axioms.lean)
prints the axioms of every headline theorem; each line must name a subset of `propext`,
`Classical.choice`, `Quot.sound`. In addition, a dump of every constant of the library (14118
constants) computes the axioms of each constant by the same traversal as `Lean.collectAxioms`,
cross-checked against `Lean.collectAxioms` on a sample.

**Kernel re-check.** Lean's own kernel checks every declaration when a file is compiled. As an
independent replay, the toolchain's `leanchecker` re-checks each compiled module against the
kernel, one process per module. (On the root module `MockTheta`, which only imports the others
and declares nothing, `leanchecker` crashes with a segmentation fault when all modules are
replayed in one process; per-module runs do not have this problem.) Further kernel replays were
run during development:

- a replay of all modules with counts (14,128 constants, 14,121 kernel-checked, 7 unsafe or
  partial constants skipped as `leanchecker` does, 0 rejected);
- `leanchecker --fresh`, which replays the library together with Mathlib and core into an
  empty environment (exit 0);
- `lean4lean`, an independent kernel written in Lean, built from its source repository for the
  `v4.36.0` toolchain. It accepted every submodule (14,048 declarations) and crashed on the root
  module. These numbers come from the logs of an earlier run that was not repeated. The
  `lean4lean` binary in the toolchain's `bin` directory does not work for this check: it
  rejects these `.olean` files with "incompatible header".

Negative controls: a module containing `bogus : False := True.intro`, added without kernel
checking, was rejected by both `leanchecker` and `lean4lean`; a positive control was accepted.

**Numeric tests.** `tests/numeric/` contains independent Python scripts with no dependencies.
`coeff_tests.py` computes the first 30 coefficients of all twenty mock theta functions (seven
third order, ten fifth order, three seventh order) and compares them with the 12-term table of
the blueprint and with published formulas and sequences. `identity_tests.py` evaluates 59
identities at random complex points of the unit disc, at exact rationals, and as exact power
series truncated at `q^32`. These tests check the mathematics numerically; they do not check
the Lean code.

**Mathlib names.** Before formalization began, 121 Mathlib names the blueprint relies on were
checked against the pinned Mathlib: 88 exist, 33 do not (mostly guesses at names that Mathlib has
under another name). The existing ones are `#check`ed in `MockTheta/Kernel/MathlibCheck.lean`,
which is not part of the default build target (`lake build MockTheta.Kernel.MathlibCheck`).

### Results for this version

- Build: `lake build` from scratch (library build outputs removed, Mathlib prebuilt) completed successfully, 18,542 jobs, no `sorry` warnings, in 26 min 10 s on an 8-core machine with 32 GB of RAM (peak memory about 9.8 GB). A dump of all 14,118 constants (names, kinds, types, proof terms, axioms) is identical to that of the previous version up to the renaming of the chapter namespaces.
- `scripts/check.sh`: no `sorry`, `admit`, `sorryAx` or `axiom` declaration.
- Axioms: all 21 lines printed by `MockTheta/Headline/Axioms.lean` read `[propext, Classical.choice, Quot.sound]`; over all 14,118 constants, the axioms used are a subset of these three.
- Kernel re-check: `lake env leanchecker <Module>`, one process per module, 147 modules (including `Kernel.MathlibCheck`): 146 exit 0; the root `MockTheta` (imports only, no constants) exits with the known segmentation fault (139).
- Numeric tests: `coeff_tests.py` 20 of 20 functions match both the blueprint table and the independent 30-term formulas; `identity_tests.py` 59 of 59 identities pass (tolerance `1e-11`). Both exit 0.

## A.3 Statement fidelity

### Method

Each check took the statement of a numbered environment of the blueprint and the Lean statement
cited for it in `STATEMENTS.md`, and compared them clause by clause. The checks also unfolded the
definitions involved where the statement depends on them, searched for unused or contradictory
hypotheses, and looked for statements that are true only because of Lean's conventions for
total functions (`x / 0 = 0`, `0⁻¹ = 0`, the sum of a non-summable series is `0`, `Real.sqrt` of a
negative number is `0`). Where a reviewer was unsure, it tested the claim in a scratch Lean file:
satisfiability of the hypotheses, a counterexample, or a proof that a hypothesis is not needed.

All reviews were carried out by AI models. Some were done by a model that did not write the
audited code. Others were done by the same model that wrote the code, or that wrote the fixes;
those are not independent, and this appendix says so where it matters.

### Coverage and counts

- **All closed rows.** An independent AI audit reviewed every closed row (490 rows at the time)
  and flagged 168 of them. A second reading (by the model that also wrote the fixes, so not
  independent) confirmed six flagged claims in Lean and re-read the other 161 against the
  blueprint: the audit's reason was true for 128, partly true for 30 and false for 3. The 322
  rows the audit passed were not re-read in full.
- **Remediation.** Every one of the 168 flagged entries now has new declarations stating the
  missing clause, dropping the unused hypothesis, or adding the formal version. The original
  statements were **not changed**; the new declarations sit next to them, mostly in
  `MockTheta/Counterparts/`, and each entry is listed in `KNOWN_DIFFERENCES.md`.
- **Audit of the remediation.** An AI model that did not write the audited code reviewed the
  142 entries added in bulk: 60 faithful, 78 stronger than the blueprint as claimed, 2 weaker,
  2 different, 0 vacuous; 0 high-, 2 medium- and 10 low-severity findings. It checked axioms on
  all 389 new public declarations, compared every one of the 74 "clean" declarations token by
  token with its original (only hypotheses were deleted), checked several tables of the
  blueprint entry by entry, and read 60 proofs in full. All twelve findings were then addressed,
  either by new declarations or by documentation.
- **Audit of the later additions.** The same reviewer then reviewed the 84 public declarations
  added afterwards: 22 faithful, 10 stronger, 0 weaker, 0 different, 0 vacuous, and 52 auxiliary
  lemmas with no counterpart in the blueprint (statement compared with its docstring). It made
  8 findings, all low severity: wording of docstrings and documentation, none affecting what is
  proved.
- **Definitions.** 204 of the 245 numbered definitions were re-derived from the blueprint
  (the remaining 41 had been checked before): 200 match, 2 differ, 2 are unclear (see below).
- **Unused-hypothesis rows.** For all 42 rows whose clean version drops an unused hypothesis,
  the independent reviewer compared the clean statement with the original token by token. For 32
  of them, a model that did not write them also checked line by line that the original proof
  does not use the hypothesis: all correct. Six long proofs were read in full: all correct.

Across all of these reviews, no statement was found to be vacuous, false, or dependent on an
axiom other than the standard three.

### Findings by topic

**Radial boundedness.** The Lean predicate `MockTheta.HarmonicMaass.RadiallyBoundedAt` asks for a
bound on `Φ(r + it)` for `t` in some interval `(0, t₀)`; the blueprint asks for a bound on
`0 < t ≤ 1`. For `Φ` continuous on `ℍ` they agree (`radiallyBoundedAt_iff_TeX`); in general the
Lean predicate is weaker (`exists_radiallyBoundedAt_not_TeX`). The blueprint's reading was added
as `RadiallyBoundedAtTeX` in `MockTheta/HarmonicMaass/RadialBoundTeXReading.lean`, and every
public theorem with a positive radial-boundedness conclusion has a version with it, without a
continuity hypothesis. For row `9.5.3` the statement of blueprint strength is
`nonholomorphic_part_radially_bounded_unconditional_TeX`. The old predicate and statements are
unchanged and remain weaker for discontinuous `Φ`.

**Formal versus analytic identities.** Many identities of the Bailey chain chapter (Chapter 8)
and of the seventh order chapter (Chapter 5) are stated in the blueprint as identities of formal
power series or rational functions, but were first proved for complex `q` with `0 < |q| < 1`.
Formal companions were added: 25 statements over `RatFunc K` or `RatFunc ℚ` (parameters are
constants of `K`, `q = X`), and the limiting Bailey lemma (row `5.2.6`) in `ℤ[[q]]`. The latter is
stated over integer coefficients only; the blueprint does not name the coefficient ring.

**Unused hypotheses and dropped guards.** 42 statements carry a hypothesis that the proof does not
use; clean versions without it were added. Some clean versions drop a domain guard of the
blueprint (`0 < Im τ`, `‖q‖ < 1`, cone membership). They are true Lean theorems, but outside the
blueprint's domain they are statements about Lean's totalised values (sums, products, symbols),
not about convergent objects. `KNOWN_DIFFERENCES.md` lists them all.

**Totalised functions.** A few statements are weaker only to avoid Lean's convention at a
removable singularity, for example Watson's `χ₁` relation excludes `q = 0` because
`q⁻¹ · φ₁(-q)` evaluates to `0` there. These are listed under "junk value" in
`KNOWN_DIFFERENCES.md`.

**Omitted clauses.** Several statements omitted a clause of the blueprint: parts of Zwegers'
properties of `μ` (row `2.4.4`), the universal quantification over `σ` and `N₀` of the explicit
level of the (R2) cutter (row `7.9.7`), the Eulerian table as an identity in `ℂ[[q]]` (row `7.3.6`),
and primitives along paths with corners (row `5.8.6`). Each now has a declaration stating it.
`R1_sharp_M_ratio` (row `7.8.2`) is still stated for dilation `δ = 1` only; general `δ` is stated
under an extra hypothesis and not instantiated for the twenty functions.

**Harmonic Maass form spaces and characters.** The "guarded" spaces of row `9.2.4` are equal by
definition to the originals; their character guard asks only for values of modulus one, not for a
Dirichlet character. Spaces indexed by a genuine `DirichletCharacter ℂ N` were added
(`MockTheta/HarmonicMaass/DirichletCharacterSpaces.lean`). The separation shown between guarded and
Dirichlet spaces is degenerate (the guarded space used vanishes on `ℍ`); that every non-degenerate
guarded space is a Dirichlet space was checked in Lean for `Γ₁(N)` in a scratch file outside the
repository, and is a paper argument for `Γ₀(N)`.

**Definitions that are readings, not errors.** `MockTheta.SeventhOrder.heckeSum` takes integer
`λ` where the blueprint allows half-integers (`heckeSumHalf` covers those);
`MockTheta.FifthOrder.Bailey.IsPair` states the Bailey-pair relation at one complex `q`;
`MockTheta.HarmonicMaass.IsMockModular` is exact for `Γ₀(N)` and `Γ₁(N)` but narrower under a
general finite-index reading (`IsMockModularGeneral`).

**Errors in the review material.** Some audit claims were themselves wrong and were not acted on,
for example the claim that the slash operator of weight 1 forces a form to vanish (row `9.2.3`),
and a second, unnecessary pole guard proposed for row `10.6.3`. `KNOWN_DIFFERENCES.md` records these
under "Corrections of the audit material".

## A.4 Open items

- **No human review of the proofs or of the formalization** beyond the author's reading in full of
  a small number of the mathematical statements. The scope of that reading and testing was not
  recorded beyond this.
- **Readings of Ramanujan's notions.** The headline theorems use the modern reading of (R2)/(R3):
  one weakly holomorphic modular form of one half-integral weight as the "cutter", and a finite
  radial limit in (R2). Unnormalised and finite-sum variants are also formalized. Lean cannot
  decide whether any of these is what Ramanujan meant.
- **Modules without independent statement review.** Some modules added early had no review by a
  model other than the one that wrote them: `Counterparts/OmittedConjunctsLaurentKronecker`,
  `Counterparts/OmittedConjunctsThetaIdentities`, `Counterparts/OmittedConjunctsConeSums`, some
  theorems of `Counterparts/OmittedConjunctsRadialLimits`,
  `SeventeenFunctions/PrincipalPartStability` and `SeventeenFunctions/R2Explicit` (their axioms
  were checked), and `ThirdOrder/MockUnnormalised`, `ThirdOrder/EtaNotMock`,
  `SeventeenFunctions/R2DilatedTwenty`, `SeventeenFunctions/CompanionHol`,
  `HarmonicMaass/R3FiniteSums`, `HarmonicMaass/R3FiniteSumsWatson`, `HarmonicMaass/EtaPlusMock`,
  `HarmonicMaass/EtaPlusMockUnnormalised`. The later modules
  (`SeventhOrder/FormalBaileyLimitCorneredPaths`, `Counterparts/LerchBundleEulerianExplicitLevel`,
  `HarmonicMaass/DirichletCharacterSpaces`, `HarmonicMaass/RadialBoundTeXReading`) were covered by
  the independent audit of the later additions; it took older definitions at face value and did
  not read every long proof.
- **Limits of the reviews.** Proofs not read in full are checked by the kernel only. Older
  definitions used by new statements were taken from earlier checks and not re-derived each time.
  The twelve tables after the proof of Lemma 6.6.11 were not compared with the blueprint.
- **Row `4.5.1`.** The guards of `indefTheta_ab_add_dual`, `_neg` and `_T` are not needed (shown in
  a scratch file) but are kept; that `indefTheta_ab_S` does not need `hτ` and `hc₀` is a paper
  argument only.
- **Row `9.2.4`.** The `Γ₀(N)` case of "every non-degenerate guarded space is a Dirichlet space" is
  not proved in Lean.
- **Other kernel checkers.** `nanoda` was not built or run; `lean4lean` was not re-run on this
  version (see §A.2).
- **The blueprint itself** is outside the scope of the Lean check, except where Lean proves the
  same statement.

## A.5 Who did what

The mathematical text, the Lean code, the docstrings and the documentation were produced with AI
models (see [`../AUTHORS.md`](../AUTHORS.md)). All statement-fidelity reviews described above
were carried out by AI models. A small number of the mathematical statements were read in full by
the author, who also tested the formalization. No human has reviewed the proofs.

## A.6 How to repeat the machine checks

```bash
lake exe cache get                               # prebuilt Mathlib
lake build                                       # build the library
./scripts/check.sh                               # build, then scan for sorry / admit / axiom
lake env lean MockTheta/Headline/Axioms.lean     # axioms of the headline theorems
lake env leanchecker MockTheta.HarmonicMaass.Core   # kernel replay of one module (one per process)
python3 tests/numeric/coeff_tests.py             # numeric checks of q-series coefficients
python3 tests/numeric/identity_tests.py          # numeric checks of identities
```

For any other declaration, write a file with `import MockTheta` and
`#print axioms <name>`, and run it with `lake env lean <file>`.
