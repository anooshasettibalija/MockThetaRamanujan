import Mathlib

/-!
# Weight-4 law of `E₄` for `SL(2, ℤ)`

Shared definitions (used by `SeventeenFunctions`).
TeX: input (M1) of Lemma `p6:lem:E4Delta`(b) (Chapter 7, §7.9 Condition (R2): radial limits).

The weight-4 law of Mathlib's `ModularForm.E₄` for `γ ∈ SL(2, ℤ)`:
`E₄ (γ • z) = (c z + d)⁴ E₄ z` for `γ = !![a, b; c, d] ∈ SL(2, ℤ)` and `z ∈ ℍ`.
Mathlib states the law (`SlashInvariantForm.slash_action_eqn'`) for elements of the level group
`𝒮ℒ`, the image of `SL(2, ℤ)` in `GL(2, ℝ)`; this file is the bridge from `SL(2, ℤ)` to `𝒮ℒ`.

## Main declarations
* `E4_SL2Z_smul` — `E₄ (γ • z) = (c z + d)⁴ E₄ z`.

## Numbered statements
None; this file contains a helper lemma only. It is used for row 7.9.1
`MockTheta.SeventeenFunctions.R2.E4_Delta` (input (M1)) and does not by itself close that row.

Mathlib's `E₄` is `½ ∑_{gcd(c,d)=1} (c z + d)⁻⁴`, which is the function of (M1) (see the comments
in `MockTheta.Kernel.MathlibCheck`).
-/

namespace MockTheta.Kernel

open UpperHalfPlane ModularForm
open scoped MatrixGroups

/-- (M1), weight-4 law: `E₄ (γ • z) = (c z + d)⁴ E₄ z` for `γ ∈ SL(2, ℤ)`. -/
theorem E4_SL2Z_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E₄ (γ • z) = ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ 4 * E₄ z := by
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  rw [ModularGroup.sl_moeb, SlashInvariantForm.slash_action_eqn' E₄ hγ z]
  simp

end MockTheta.Kernel
