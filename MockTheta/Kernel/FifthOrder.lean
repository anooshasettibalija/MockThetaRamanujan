import Mathlib
import MockTheta.Kernel.QPoch

/-!
# The ten fifth-order mock theta functions

Shared definitions (used by `FifthOrder`, `SeventeenFunctions`, `BaileyChain`, `MockThetaConjectures`, `FifthOrderVector` and `ThirdSeventhVectors`).
TeX: Definition `p6:def:fifth` (Chapter 7, §7.3 The seventeen functions), restated in `FifthOrder` as
`p5:def:fifth-order` (Chapter 6, §6.1 Ramanujan's ten fifth order functions).

Ramanujan's ten fifth-order mock theta functions as `q`-series over `ℂ`.

## Main declarations
* `MockTheta.SeventeenFunctions.Fifth.f0` — `f₀(q) = ∑_{n ≥ 0} q^{n^2} / (-q; q)_n`.
* `MockTheta.SeventeenFunctions.Fifth.f1` — `f₁(q) = ∑_{n ≥ 0} q^{n^2 + n} / (-q; q)_n`.
* `MockTheta.SeventeenFunctions.Fifth.F0` — `F₀(q) = ∑_{n ≥ 0} q^{2n^2} / (q; q^2)_n`.
* `MockTheta.SeventeenFunctions.Fifth.F1` — `F₁(q) = ∑_{n ≥ 0} q^{2n^2 + 2n} / (q; q^2)_{n+1}`.
* `MockTheta.SeventeenFunctions.Fifth.psi0` — `ψ₀(q) = ∑_{n ≥ 0} q^{(n+1)(n+2)/2} (-q; q)_n`.
* `MockTheta.SeventeenFunctions.Fifth.psi1` — `ψ₁(q) = ∑_{n ≥ 0} q^{n(n+1)/2} (-q; q)_n`.
* `MockTheta.SeventeenFunctions.Fifth.phi0` — `φ₀(q) = ∑_{n ≥ 0} q^{n^2} (-q; q^2)_n`.
* `MockTheta.SeventeenFunctions.Fifth.phi1` — `φ₁(q) = ∑_{n ≥ 0} q^{(n+1)^2} (-q; q^2)_n`.
* `MockTheta.SeventeenFunctions.Fifth.chi0` — `χ₀(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_n`.
* `MockTheta.SeventeenFunctions.Fifth.chi1` — `χ₁(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_{n+1}`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.3.2`.
-/

namespace MockTheta.SeventeenFunctions.Fifth

open MockTheta.BaileyChain

/-- Fifth-order mock theta function `f₀(q) = ∑_{n ≥ 0} q^{n^2} / (-q; q)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def f0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (-q) q n

/-- Fifth-order mock theta function `f₁(q) = ∑_{n ≥ 0} q^{n^2 + n} / (-q; q)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def f1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer (-q) q n

/-- Fifth-order mock theta function `F₀(q) = ∑_{n ≥ 0} q^{2n^2} / (q; q^2)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def F0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n

/-- Fifth-order mock theta function `F₁(q) = ∑_{n ≥ 0} q^{2n^2 + 2n} / (q; q^2)_{n+1}`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def F1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1)

/-- Fifth-order mock theta function `ψ₀(q) = ∑_{n ≥ 1} q^{n(n+1)/2} (-q; q)_{n-1}`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def psi0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n

/-- Fifth-order mock theta function `ψ₁(q) = ∑_{n ≥ 0} q^{n(n+1)/2} (-q; q)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def psi1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n

/-- Fifth-order mock theta function `φ₀(q) = ∑_{n ≥ 0} q^{n^2} (-q; q^2)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def phi0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n

/-- Fifth-order mock theta function `φ₁(q) = ∑_{n ≥ 0} q^{(n+1)^2} (-q; q^2)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def phi1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n

/-- Fifth-order mock theta function `χ₀(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_n`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def chi0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ n / qPochhammer (q ^ (n + 1)) q n

/-- Fifth-order mock theta function `χ₁(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_{n+1}`
(`p6:def:fifth`, `p5:def:fifth-order`). -/
noncomputable def chi1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1)

end MockTheta.SeventeenFunctions.Fifth
