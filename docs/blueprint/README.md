# Formalization blueprint

[`blueprint.tex`](blueprint.tex) is the informal mathematical text from which the Lean code in
this repository was written: Ramanujan's mock theta functions, from Appell–Lerch sums and
indefinite theta series through the third, fifth and seventh order functions, the Bailey chain,
harmonic Maass forms and Hickerson's proof of the mock theta conjectures, to Ramanujan's
conditions (R1)–(R3) for all seventeen functions. Chapter 1 is a status register for the text;
Chapters 2–12 are the mathematics. The chapter list is in the top-level
[`README.md`](../../README.md).

## What the text claims, and what it does not

The text is a blueprint: it states every definition and result and writes out the proofs, but
it is not a published or refereed document. Its status chapter (Chapter 1), its "Lean todo"
notes and its remarks that Mathlib names were "not checked" describe the text as it was written,
before the Lean code existed; they are not the current state of the formalization. For that, see
[`../../STATUS.md`](../../STATUS.md), [`../KNOWN_DIFFERENCES.md`](../KNOWN_DIFFERENCES.md) and
[`../VERIFICATION.md`](../VERIFICATION.md).

## Relation to the earlier text

`blueprint.tex` is the original document `mock_theta_unified-6.tex` with changes to the title
page, metadata, chapter and section titles, cross-reference wording and notes about how the
text was written. The source files of the text were called "Parts"; the titles and
cross-references now name chapters or topics instead. Every theorem, lemma, proposition,
corollary and definition body and every displayed formula is unchanged, apart from the wording
of cross-references inside them. This was checked by a script that compares, between the two
versions, the list of theorem-like environments, every protected body and every display-math
block, and allows only listed lines whose change is cross-reference wording.

Six lines inside theorem-like bodies still carry a date or the word "re-audit" in a `\source`
or `\verified` note (lines 6876, 13043, 14792, 18916, 20082, 26803); they were left unchanged
because edits inside theorem-like bodies are limited to cross-reference wording.

Line numbers: the TeX line numbers ("tex l. N") in the Lean docstrings and in `docs/` refer
to the original file. The edits keep every line at its place, so the mapping is unchanged: for
N ≥ 112, line N of the original is line N + 9 of `blueprint.tex`; for 8 ≤ N ≤ 38, it is line
N + 1.

## The PDF

[`blueprint.pdf`](blueprint.pdf) (430 pages) was compiled from the current `blueprint.tex`.
To rebuild it, you need a TeX distribution with `pdflatex`. Run it three times so that the
cross-references and the table of contents resolve:

```bash
cd docs/blueprint
pdflatex blueprint.tex
pdflatex blueprint.tex
pdflatex blueprint.tex
```

A rebuilt PDF will not be byte-identical to another build, because the creation date and the
TeX version are embedded in the file.

SHA-256 hashes:

```
772930cb7c7762fe8f6f8a92147fd09b1d065718eda61db80ff8756de305434d  mock_theta_unified-6.tex (original, not in this repository)
7f5997c9abc88aab4b2d46ac07f67a18b5065d5e8915f765948bddccab99c3db  blueprint.tex
a8f8289844dcfe8b4d1a2d8105ed1b29eb02b5ad2021bb2ba593e52068099076  blueprint.pdf
```

## AI assistance and authorship

The mathematical text and the Lean code were produced with AI models: Claude (Anthropic) and
Antigravity (Google). The checks of the text, including the comparison of the Lean statements
with it, were also done by AI models.

Anoosha Settibalija is the author (QA architect for the project). She read a small number of the
mathematical statements in full and tested the formalization; the scope of that reading and
testing was not recorded beyond this. Beyond that work, no human has reviewed the repository,
and the proofs have had no human review. See [`../../AUTHORS.md`](../../AUTHORS.md).
