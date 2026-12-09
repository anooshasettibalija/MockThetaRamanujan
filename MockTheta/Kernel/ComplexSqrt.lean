import Mathlib

/-!
# Principal complex square root: two basic identities

Shared definitions (used by `BaileyChain` directly, and by `LerchSums`, `ThirdOrder`, `IndefiniteTheta`, `SeventhOrder`, `FifthOrder`, `SeventeenFunctions`, `HarmonicMaass`, `FifthOrderVector` and `ThirdSeventhVectors` through
`MockTheta.Kernel.SqrtUHP`).

Two basic facts about Mathlib's principal square root `Complex.sqrt a = a ^ (2⁻¹ : ℂ)`
(branch cut on `(-∞, 0)`), which Mathlib does not state.

## Main declarations
* `sq_sqrt` — `(√a)² = a` for every `a : ℂ`.
* `sqrt_sq` — `√(a²) = a` when `-π/2 < arg a ≤ π/2`, i.e. when `a` lies in the closed right half
  plane with the negative imaginary axis removed. Without this hypothesis it is false (e.g. `a = -1`).

## Numbered statements
None; this file contains helper lemmas only.
-/

namespace MockTheta.Kernel

open Complex Real

/-- The square of the principal square root is the number itself. -/
theorem sq_sqrt (a : ℂ) : Complex.sqrt a ^ 2 = a := by
  simp [Complex.sqrt]

/-- The principal square root of `a²` is `a`, provided `-π/2 < arg a ≤ π/2`. -/
theorem sqrt_sq {a : ℂ} (hlt : -(π / 2) < a.arg) (hle : a.arg ≤ π / 2) :
    Complex.sqrt (a ^ 2) = a := by
  simpa [Complex.sqrt] using Complex.pow_cpow_ofNat_inv (n := 2) hlt hle

end MockTheta.Kernel
