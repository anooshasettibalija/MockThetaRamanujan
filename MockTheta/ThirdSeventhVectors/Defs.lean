import Mathlib
import MockTheta.LerchSums.Ambient

/-!
# Eta quotients for the third order functions

Chapter 12 of the TeX: The Third and Seventh Order Vectors Are Congruence-Modular.
TeX sections: §12.6 `χ` and `ρ` from `f` and `ω`; §12.8 Watson's `ν` from `ω(q²)`.

Shared helper and eta-quotient definitions in the namespace `MockTheta.ThirdSeventhVectors.Third`
(`addHalfUHP`, `E_chi`, `E_rho`, `E_b`, `E_nu`), placed in a separate file so that
`MockTheta.SeventeenFunctions.WatsonLerch` can use `E_nu` without an import cycle with
`MockTheta.ThirdSeventhVectors.Principal`.

## Main declarations
* `MockTheta.ThirdSeventhVectors.Third.addHalfUHP` — translation by `1/2` on `ℍ`.
* `MockTheta.ThirdSeventhVectors.Third.E_chi`, `E_rho`, `E_b`, `E_nu` — the eta quotients.

## Numbered statements
None; this file contains only definitions used by other files.
-/

open scoped UpperHalfPlane

namespace MockTheta.ThirdSeventhVectors.Third

/-- Helper: `τ ↦ τ + 1/2` on `ℍ`. -/
noncomputable def addHalfUHP (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) + 1 / 2, by simpa using τ.im_pos⟩

/-- Eta quotient `E_χ(τ) = η(3τ)⁴ / (η(τ) η(6τ)²)` of Theorem `12.6.2`. -/
noncomputable def E_chi (τ : ℍ) : ℂ :=
  LerchSums.eta (3 * (τ : ℂ)) ^ 4 / (LerchSums.eta (τ : ℂ) * LerchSums.eta (6 * (τ : ℂ)) ^ 2)

/-- Eta quotient `E_ρ(τ) = η(6τ)⁴ / (η(2τ) η(3τ)²)` of Theorem `12.6.2`. -/
noncomputable def E_rho (τ : ℍ) : ℂ :=
  LerchSums.eta (6 * (τ : ℂ)) ^ 4 / (LerchSums.eta (2 * (τ : ℂ)) * LerchSums.eta (3 * (τ : ℂ)) ^ 2)

/-- Eta quotient `E_b(τ) = η(2τ)⁷ η(τ)^{-3} η(4τ)^{-3}` of Theorem `12.7.2`. -/
noncomputable def E_b (τ : ℍ) : ℂ :=
  LerchSums.eta (2 * (τ : ℂ)) ^ 7 * LerchSums.eta (τ : ℂ) ^ (-3 : ℤ) * LerchSums.eta (4 * (τ : ℂ)) ^ (-3 : ℤ)

/-- Eta quotient `E_ν(τ) = η(4τ)³ η(2τ)^{-2}` of Theorem `12.8.3`. -/
noncomputable def E_nu (τ : ℍ) : ℂ :=
  LerchSums.eta (4 * (τ : ℂ)) ^ 3 * LerchSums.eta (2 * (τ : ℂ)) ^ (-2 : ℤ)

end MockTheta.ThirdSeventhVectors.Third
