import MockTheta.SeventeenFunctions.CompanionZero

/-!
# Holomorphic companions of the fifth order functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (Definition 7.9.35, `p6:def:BM`, TeX l. 19748–19753).

`companionHol` is the companion `B(M)` of row 7.9.35 without the junk value `0⁻¹ = 0`. For `F₁` and `χ₁` it is `3 F₁ - χ₁`; for the other eight
functions it is `companion`.

## Main declarations
* `MockTheta.SeventeenFunctions.Fifth.companionHol` — the holomorphic companion.
* `companionHol_eq_companion`, `companionHol_eq_companion_of_ne` — agreement with `companion`
  for `0 < |q| < 1`, and everywhere for the other eight functions.
* `companionHol_F1_chi1_zero` — the value `2` at `q = 0` for `F₁`, `χ₁`.
* `companionHol_F1_chi1_differentiableOn` — holomorphy on `|q| < 1`.

## Numbered statements
None; this file adds a counterpart of row `7.9.35` (declared in
`MockTheta.SeventeenFunctions.ExplicitLimits`), whose statement is unchanged.

Comparison with the TeX: `B(F₁) = F₁(q) - q⁻¹φ₁(-q)` and `B(χ₁) = B(F₁)` are power series for
`|q| < 1`, with constant term `2`. `companionHol` equals the TeX expression for `0 < |q| < 1`,
is holomorphic on `|q| < 1`, and has the value `2` at `0`. The other eight companions have no
division in the TeX, and there `companionHol` is `companion` by definition.
-/

open Complex Filter Topology

namespace MockTheta.SeventeenFunctions.Fifth

/-- The companion of a fifth order function, with `3 F₁ - χ₁` for `F₁` and `χ₁` (the holomorphic extension of
`F₁(q) - q⁻¹ φ₁(-q)`). -/
noncomputable def companionHol : FifthFn → ℂ → ℂ
  | .F1, q => 3 * F1 q - chi1 q
  | .chi1, q => 3 * F1 q - chi1 q
  | M, q => companion M q

/-- `companionHol` agrees with `companion` for `0 < ‖q‖ < 1`. -/
theorem companionHol_eq_companion (M : FifthFn) {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    companionHol M q = companion M q := by
  have h := companion_F1_chi1_eq hq0 hq1
  cases M <;> first | rfl | exact h.2.1.symm | exact h.2.2.symm

/-- For the functions other than `F₁`, `χ₁` there is no division, and the two agree everywhere. -/
theorem companionHol_eq_companion_of_ne (M : FifthFn) (h1 : M ≠ .F1) (h2 : M ≠ .chi1) :
    companionHol M = companion M := by
  funext q
  cases M <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- The value at `q = 0` is `2`, the constant term of the power series `F₁(q) - q⁻¹ φ₁(-q)`. -/
theorem companionHol_F1_chi1_zero : companionHol .F1 0 = 2 ∧ companionHol .chi1 0 = 2 :=
  ⟨companion_F1_chi1_extension.2, companion_F1_chi1_extension.2⟩

/-- `companionHol .F1` and `companionHol .chi1` are holomorphic on the whole disc. -/
theorem companionHol_F1_chi1_differentiableOn :
    DifferentiableOn ℂ (companionHol .F1) {q : ℂ | ‖q‖ < 1} ∧
      DifferentiableOn ℂ (companionHol .chi1) {q : ℂ | ‖q‖ < 1} :=
  ⟨companion_F1_chi1_extension.1, companion_F1_chi1_extension.1⟩

end MockTheta.SeventeenFunctions.Fifth
