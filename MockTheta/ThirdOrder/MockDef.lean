import Mathlib
import MockTheta.SeventeenFunctions.Defs

/-!
# Ramanujan's definition of a mock theta function

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions (Definition `p2:def:mock`).

`F` is a mock theta function if it is holomorphic on `|q| < 1` and, for some normalisation
`q^γ F(q^δ) - c` (`γ ∈ ℚ`, `δ ≥ 1`, `c ∈ ℂ`), satisfies Ramanujan's conditions (R1)–(R3) in the
precise form of `SeventeenFunctions`.

## Main declarations
* `MockTheta.ThirdOrder.IsMockTheta` — Definition `p2:def:mock`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.1.1`.

Remark `p2:rem:R3` of the TeX leaves "theta function", "Eulerian series" and "exponential
singularity" informal. The precise readings are those of `SeventeenFunctions`, Definition `p6:def:R123` (row 7.2.5,
`SeventeenFunctions.RamanujanConditions`): exponential singularities along radii, cutters that are weakly
holomorphic modular forms of half-integral weight, and the normalisation `q^γ M(q^δ) - c_M` of
Griffin–Ono–Rolen. This definition uses them; the requirement that `F` be given by an Eulerian series
is not formalised here (it is not used by any statement; see `MockTheta.ThirdOrder.MockFull`).
-/

namespace MockTheta.ThirdOrder

/-- **Definition 3.1.1** (`p2:def:mock`). `F` is a mock theta function: `F` is holomorphic on
`|q| < 1` and satisfies Ramanujan's conditions (R1)–(R3) in the precise form of `SeventeenFunctions`,
Definition `p6:def:R123` (row 7.2.5), for some normalisation `q^γ F(q^δ) - c` with `γ ∈ ℚ`,
`δ ≥ 1` and `c ∈ ℂ`. -/
def IsMockTheta (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧
    ∃ (γ : ℚ) (δ : ℕ) (cM : ℂ), 0 < δ ∧ SeventeenFunctions.RamanujanConditions F γ δ cM

end MockTheta.ThirdOrder
