import Mathlib

/-!
# Holomorphy of `jacobiTheta` on the upper half plane

Shared definitions (not currently used by any Part; kept as a helper).

Mathlib's `jacobiTheta τ = ∑' n : ℤ, exp (π i n² τ)` is holomorphic on the upper half plane.
Mathlib states this pointwise (`differentiableAt_jacobiTheta`); here it is packaged on the set
`{τ | 0 < im τ}`. It is not differentiable on all of `ℂ`: the series diverges for `im τ ≤ 0`,
where `tsum` takes the junk value `0`.

## Main declarations
* `differentiableOn_jacobiTheta` — `jacobiTheta` is differentiable on `{τ | 0 < im τ}`.

## Numbered statements
None; this file contains a helper lemma only.
-/

namespace MockTheta.Kernel

open Complex

/-- `jacobiTheta` is holomorphic on the upper half plane `{τ | 0 < im τ}`. -/
theorem differentiableOn_jacobiTheta : DifferentiableOn ℂ jacobiTheta {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_jacobiTheta hτ).differentiableWithinAt

end MockTheta.Kernel
