# Ramanujan's Mock Theta Functions in Lean 4

A Lean 4 / Mathlib formalization of Ramanujan's mock theta functions. It follows a
blueprint-style text ([`docs/blueprint/blueprint.pdf`](docs/blueprint/blueprint.pdf)) from
Zwegers' Appell–Lerch sums and indefinite theta series, through the third, fifth and seventh
order functions, the Bailey chain, Hickerson's proof of the mock theta conjectures, harmonic Maass
forms and the Bruinier–Funke pairing, to Ramanujan's three conditions (R1)–(R3) for all seventeen
functions of his 1920 letter (twenty series, counting Watson's three further third order
functions).

All 487 numbered statements of the blueprint are closed: built from scratch, standard
axioms only, and audited by AI models. A small number of the mathematical statements were read in
full by one person (see [`AUTHORS.md`](AUTHORS.md)). That the Lean statements match the blueprint
has been checked by AI models only, the proofs have had no human review, and some definitions are
open to reading questions.

The library has 147 Lean files with 148,977 lines (counting `MockTheta.lean` and `MockTheta/Kernel/MathlibCheck.lean`, which is not part of the default build).

## Chapters

The blueprint has twelve chapters. Chapter 1 is a status register of the text; Chapters 2–12 are
formalized, one folder of `MockTheta/` per chapter. The Lean namespace of each chapter is the
folder name (`MockTheta.LerchSums`, `MockTheta.ThirdOrder`, …).

| Chapter | Folder | Statements | Content |
|---|---|---|---|
| 2 | [`LerchSums/`](MockTheta/LerchSums) | 56 | The Mordell integral, Jacobi theta, the Lerch sum `μ` and its completion `μ̃`, unary theta functions and period integrals. |
| 3 | [`ThirdOrder/`](MockTheta/ThirdOrder) | 43 | The seven third order functions, their Appell–Lerch representations, Watson's transformation and the completed vector; the predicates "mock theta function" used by the headline theorems. |
| 4 | [`IndefiniteTheta/`](MockTheta/IndefiniteTheta) | 24 | Zwegers' indefinite theta series of type `(r-1, 1)`: convergence, elliptic and modular transformations. |
| 5 | [`SeventhOrder/`](MockTheta/SeventhOrder) | 40 | The three seventh order functions: Bailey pairs, Hecke-type double sums, indefinite theta form, vector-valued transformation and period integral. |
| 6 | [`FifthOrder/`](MockTheta/FifthOrder) | 34 | The ten fifth order functions: Hecke-type double sums, completions, modular transformations, `χ₀` and `χ₁`. |
| 7 | [`SeventeenFunctions/`](MockTheta/SeventeenFunctions) | 91 | All seventeen functions: Watson's relations, mock modularity with explicit shadows, and conditions (R1) and (R2). |
| 8 | [`BaileyChain/`](MockTheta/BaileyChain) | 57 | Basic hypergeometric series, Bailey pairs, Bailey's lemma and chain, and the Bailey-pair identities used in Chapters 5 and 6. |
| 9 | [`HarmonicMaass/`](MockTheta/HarmonicMaass) | 30 | Harmonic Maass forms, the `ξ`-operator, the Bruinier–Funke pairing, and condition (R3) for all seventeen functions. |
| 10 | [`MockThetaConjectures/`](MockTheta/MockThetaConjectures) | 49 | Hickerson's proof of the fifth order mock theta conjectures and the other eight identities. |
| 11 | [`FifthOrderVector/`](MockTheta/FifthOrderVector) | 41 | The fifth order vector is modular on a congruence subgroup. |
| 12 | [`ThirdSeventhVectors/`](MockTheta/ThirdSeventhVectors) | 22 | The same for the third and seventh order vectors. |

Three further folders: [`Kernel/`](MockTheta/Kernel) holds definitions shared by several
chapters (`q`-Pochhammer symbols, the principal square root on `ℍ`, Wirtinger derivatives, …);
[`Counterparts/`](MockTheta/Counterparts) holds the declarations, spanning several chapters, that
state a clause of the blueprint omitted by an original statement, drop an unused hypothesis, or
add a well-definedness guard (each listed in `docs/KNOWN_DIFFERENCES.md`);
[`Headline/`](MockTheta/Headline) holds the headline theorems. [`STATUS.md`](STATUS.md) gives the
status of every section, and [`docs/STATEMENTS.md`](docs/STATEMENTS.md) the Lean declarations of
every numbered statement.

## How to read

Read the blueprint ([`docs/blueprint/blueprint.pdf`](docs/blueprint/blueprint.pdf), source
[`docs/blueprint/blueprint.tex`](docs/blueprint/blueprint.tex); see
[`docs/blueprint/README.md`](docs/blueprint/README.md)) alongside the Lean code. Numbered
statements of the blueprint (for example Theorem 9.7.2) carry the same number in the Lean
docstrings ("Row 9.7.2") and in `docs/STATEMENTS.md`. Start with
[`MockTheta/Headline/Theorems.lean`](MockTheta/Headline/Theorems.lean), which displays the main
results with a one-line summary each; the Lean statements are authoritative, not the summaries.

## Building

Requirements: [elan](https://github.com/leanprover/elan) (it installs the Lean version pinned in
`lean-toolchain`) and `git`.

```bash
git clone https://github.com/anooshasettibalija/MockThetaRamanujan.git
cd MockThetaRamanujan
lake exe cache get   # download prebuilt Mathlib
lake build           # build this library
```

With Mathlib prebuilt, `lake build` of this library from scratch took 26 minutes (26 min 10 s measured; 18,542 jobs, peak memory about 10 GB) on an 8-core
machine with 32 GB of RAM. Without `lake exe cache get`, Mathlib itself is compiled first, which
takes several hours.

Further checks:

```bash
./scripts/check.sh                              # build, then scan for sorry / admit / axiom
lake env lean MockTheta/Headline/Axioms.lean    # print the axioms of the headline theorems
python3 tests/numeric/coeff_tests.py            # independent numeric checks of q-series
python3 tests/numeric/identity_tests.py
```

Every line printed by `lake env lean MockTheta/Headline/Axioms.lean` must read
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]` or name a subset of these.
For any other declaration, create a file containing

```lean
import MockTheta
#print axioms MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock   -- or any other name
```

and run `lake env lean <file>`. To replay a compiled module in Lean's kernel, run
`lake env leanchecker <Module>`, for example `lake env leanchecker MockTheta.HarmonicMaass.Core`
(one module per process; on the root file `MockTheta`, which only imports the others,
`leanchecker` crashes).

## Verification

**Checked by machine** (anyone can repeat these checks):

* the whole library builds with Lean `v4.36.0` and Mathlib `fc4f59e5` (tag `v4.36.0`);
* no `sorry`, `admit` or `sorryAx` and no `axiom` declaration anywhere in `MockTheta/`
  (`scripts/check.sh`);
* every constant of the library depends only on a subset of `propext`, `Classical.choice`,
  `Quot.sound` (`#print axioms`; [`MockTheta/Headline/Axioms.lean`](MockTheta/Headline/Axioms.lean)
  prints them for the headline theorems);
* every module was replayed by Lean's kernel checker `leanchecker`, one process per module
  (except the root file `MockTheta.lean`, which only imports the others; see below).

**Not checked by machine:**

* **Fidelity of statements and definitions to the blueprint.** Lean proves the statements as
  written; whether they match the blueprint was checked by AI models only (several independent
  audits). A small number of the mathematical statements were read in full by one person, the
  author named in [`AUTHORS.md`](AUTHORS.md); beyond that, no human has reviewed the
  formalization, and the proofs have had no human review.
* **Readings of Ramanujan's informal notions.** Ramanujan did not define "theta function",
  "Eulerian series" or the exact strength of (R2)/(R3). The headline theorems use the modern
  reading (one weakly holomorphic modular form of one half-integral weight as the "cutter", a
  finite radial limit in (R2)); unnormalised and finite-sum variants are also formalized. Lean
  cannot decide whether any reading is what Ramanujan meant.
* **The blueprint itself.** Nothing here claims that the blueprint is correct or complete; only
  that the Lean statements listed in `docs/STATEMENTS.md` are proved.

[`docs/VERIFICATION.md`](docs/VERIFICATION.md) describes what was checked, how and by what, the
results, and the open items.

## Known differences

Remaining differences between the Lean statements and the blueprint (omitted clauses, extra or
unused hypotheses, statements that hold outside the blueprint's domain only through Lean's total
`x / 0 = 0`, `tsum` of a non-summable series `= 0`, and so on) are listed by chapter in
[`docs/KNOWN_DIFFERENCES.md`](docs/KNOWN_DIFFERENCES.md). Where a statement was found weaker than
the blueprint, the original statement was kept unchanged and a separate declaration with the
missing clause was added next to it (mostly in `MockTheta/Counterparts/`). Read
`docs/KNOWN_DIFFERENCES.md` before relying on a statement.

## Repository map

| Path | Contents |
|---|---|
| [`MockTheta.lean`](MockTheta.lean) | Root file; imports every module of the library. |
| `MockTheta/<chapter folder>/` | One folder per chapter of the blueprint (table above). |
| [`MockTheta/Kernel/`](MockTheta/Kernel), [`MockTheta/Counterparts/`](MockTheta/Counterparts), [`MockTheta/Headline/`](MockTheta/Headline) | Shared definitions, counterpart declarations, headline theorems. |
| [`STATUS.md`](STATUS.md) | Status of every section of the blueprint, with its Lean files. |
| [`docs/STATEMENTS.md`](docs/STATEMENTS.md) | Lean declarations of every numbered statement. |
| [`docs/VERIFICATION.md`](docs/VERIFICATION.md) | What was verified, how, and the results. |
| [`docs/KNOWN_DIFFERENCES.md`](docs/KNOWN_DIFFERENCES.md) | Known differences between Lean statements and the blueprint. |
| [`docs/blueprint/`](docs/blueprint) | The blueprint (PDF and TeX source). |
| [`paper/README.md`](paper/README.md) | The source document and its hash. |
| [`scripts/`](scripts) | `check.sh` (build and scan), `junk_lint.py` (heuristic scan for junk-value patterns). |
| [`tests/numeric/`](tests/numeric) | Independent Python checks of `q`-series coefficients and identities. |

## AI-use disclosure

The mathematical text and the Lean code were produced with AI models: Claude (Anthropic) and
Antigravity (Google). The docstrings and the documentation were also written by AI models. The
statement audits were carried out by an AI model that did not write the audited code; the
verification passes and reviews were carried out by AI models, in some cases by the same model
that wrote the code. Lean's kernel checks the proofs; nothing checks automatically that a
definition or statement means what the blueprint means, so read `docs/KNOWN_DIFFERENCES.md`
before relying on a statement.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).

## Authors

Anoosha Settibalija (author; QA architect for the project) read a small number of the mathematical
statements in full and tested the formalization; the scope of that reading and testing was not
recorded beyond this. See [`AUTHORS.md`](AUTHORS.md).

## Citation

See [`CITATION.cff`](CITATION.cff).
