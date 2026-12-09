import Mathlib
import MockTheta.LerchSums.CorrectionR

/-!
# Definitions for indefinite theta series

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.1 Setup: indefinite forms of type `(r-1,1)`; §4.2 The indefinite theta function
(Definitions `p3:def:Q`, `p3:def:cone`, `p3:def:rho`, `p3:def:theta`).

The quadratic and bilinear forms of an integer symmetric matrix `A` of type `(r - 1, 1)`, the cone
`C_Q`, the cusp set `S_Q`, the admissible set `R(c)`, the weights `ρ` built from `E` and `sgn`, and the
indefinite theta functions `ϑ_{a,b}(τ)` and `ϑ(z; τ)`, together with the complex forms, the
characteristics `a`, `b` of `z = aτ + b`, the domain `D(c)` and the dual lattice `A⁻¹ℤ^r`.
These definitions are used by `IndefiniteTheta`, `SeventhOrder` and `FifthOrder`.

## Main declarations
* `MockTheta.IndefiniteTheta.quadForm`, `MockTheta.IndefiniteTheta.bilinForm`, `MockTheta.IndefiniteTheta.IndefForm` — `Q`, `B` and the
  structure of an indefinite form (Definition `p3:def:Q`).
* `MockTheta.IndefiniteTheta.coneCQ`, `MockTheta.IndefiniteTheta.cuspSQ`, `MockTheta.IndefiniteTheta.coneCQbar`,
  `MockTheta.IndefiniteTheta.admissibleR` — Definition `p3:def:cone`.
* `MockTheta.IndefiniteTheta.indefWeightSingle`, `MockTheta.IndefiniteTheta.indefWeight` — Definition `p3:def:rho`.
* `MockTheta.IndefiniteTheta.indefTheta` — `ϑ_{a,b}(τ)` (Definition `p3:def:theta`).
* `MockTheta.IndefiniteTheta.quadFormC`, `MockTheta.IndefiniteTheta.bilinFormC` — `Q`, `B` on `ℂ^r` (complex bilinear, not
  Hermitian).
* `MockTheta.IndefiniteTheta.domainD` — `D(c) = {(z, τ) ∈ ℂ^r × ℍ : Im z / Im τ ∈ R(c)}`.
* `MockTheta.IndefiniteTheta.charA`, `MockTheta.IndefiniteTheta.charB` — `a = Im z / Im τ`, `b = Im(z̄ τ) / Im τ`.
* `MockTheta.IndefiniteTheta.indefThetaZ` — `ϑ(z; τ) = ∑_{n ∈ ℤ^r} ρ(n + a; τ) e^{2πi Q(n) τ + 2πi B(n, z)}`.
* `MockTheta.IndefiniteTheta.dualLattice`, `MockTheta.IndefiniteTheta.IsDualReps` — `A⁻¹ ℤ^r` and finite sets of
  representatives of `A⁻¹ ℤ^r / ℤ^r` (for the sums in `p3:prop:Slaw`, `p3:cor:ab`);
  `diagVec` is `A* = (A₁₁, …, A_rr)ᵀ`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.1.1`, `4.1.4`, `4.2.1`,
`4.2.2`.

The file is part of `IndefiniteTheta` rather than of the Kernel because it needs `MockTheta.LerchSums.errE`, and
`LerchSums` imports the Kernel.
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix

/-- Quadratic form `Q(x) = ½ ⟨x, A x⟩` associated to an integer matrix `A`. -/
noncomputable def quadForm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x ((A.map (Int.cast : ℤ → ℝ)).mulVec x)

/-- Symmetric bilinear form `B(x, y) = ⟨x, A y⟩` associated to an integer matrix `A`. -/
noncomputable def bilinForm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) : ℝ :=
  dotProduct x ((A.map (Int.cast : ℤ → ℝ)).mulVec y)

/-- **Definition 4.1.1** (`p3:def:Q`). A non-degenerate symmetric `r × r` integer matrix `A`
whose quadratic form `Q(x) = ½ ⟨x, A x⟩` has type `(r - 1, 1)` (largest negative-definite
subspace of `ℝ^r` has dimension `1`). -/
structure IndefForm (r : ℕ) where
  A : Matrix (Fin r) (Fin r) ℤ
  isSymm : A.IsSymm
  det_ne_zero : A.det ≠ 0
  exists_neg : ∃ c : Fin r → ℝ, quadForm A c < 0
  max_neg_dim : ∀ V : Submodule ℝ (Fin r → ℝ),
    (∀ v ∈ V, v ≠ 0 → quadForm A v < 0) → Module.finrank ℝ V ≤ 1

/-- The quadratic form `Q` of an `IndefForm`. -/
noncomputable def IndefForm.Q {r : ℕ} (F : IndefForm r) (x : Fin r → ℝ) : ℝ :=
  quadForm F.A x

/-- The bilinear form `B` of an `IndefForm`. -/
noncomputable def IndefForm.B {r : ℕ} (F : IndefForm r) (x y : Fin r → ℝ) : ℝ :=
  bilinForm F.A x y

/-- **Definition 4.1.4** (`p3:def:cone`). The cone component
`C_Q = {c ∈ ℝ^r : Q(c) < 0, B(c, c₀) < 0}` determined by a reference vector `c₀`. -/
def coneCQ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c₀ : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {c | quadForm A c < 0 ∧ bilinForm A c c₀ < 0}

/-- Primitivity of an integer vector `v : Fin r → ℤ`: the gcd of its entries is `1`. -/
def IsPrimitive {r : ℕ} (v : Fin r → ℤ) : Prop :=
  Finset.univ.gcd (fun i ↦ (v i).natAbs) = 1

/-- The set of cusps `S_Q = {c ∈ ℤ^r primitive : Q(c) = 0, B(c, c₀) < 0}` (`p3:def:cone`). -/
def cuspSQ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c₀ : Fin r → ℝ) : Set (Fin r → ℝ) :=
  {c | ∃ v : Fin r → ℤ, (∀ i, c i = (v i : ℝ)) ∧ IsPrimitive v ∧
    quadForm A c = 0 ∧ bilinForm A c c₀ < 0}

/-- The extended cone `C̄_Q = C_Q ∪ S_Q` (`p3:def:cone`). -/
def coneCQbar {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c₀ : Fin r → ℝ) : Set (Fin r → ℝ) :=
  coneCQ A c₀ ∪ cuspSQ A c₀

/-- Admissible characteristic set `R(c)` (`p3:def:cone`): `ℝ^r` if `Q(c) < 0`, and
`{a ∈ ℝ^r : B(c, a) ∉ ℤ}` otherwise (for cusps `c ∈ S_Q`). -/
noncomputable def admissibleR {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℝ) :
    Set (Fin r → ℝ) :=
  if quadForm A c < 0 then Set.univ else {a | ∀ n : ℤ, bilinForm A c a ≠ n}

/-- Single-vector weight `ρ_c(ν; τ)` (`p3:def:rho`, Zwegers Def. 2.1). -/
noncomputable def indefWeightSingle {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c ν : Fin r → ℝ) (τ : ℂ) : ℂ :=
  if quadForm A c < 0 then
    MockTheta.LerchSums.errE (((bilinForm A c ν / Real.sqrt (-quadForm A c)) * Real.sqrt τ.im : ℝ))
  else
    ((Real.sign (bilinForm A c ν) : ℝ) : ℂ)

/-- **Definition 4.2.1** (`p3:def:rho`, Zwegers Def. 2.1). The indefinite theta weight
`ρ^{c₁, c₂}_A(ν; τ) = ρ_{c₁}(ν; τ) - ρ_{c₂}(ν; τ)`. -/
noncomputable def indefWeight {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c₁ c₂ ν : Fin r → ℝ) (τ : ℂ) : ℂ :=
  indefWeightSingle A c₁ ν τ - indefWeightSingle A c₂ ν τ

/-- **Definition 4.2.2** (`p3:def:theta`, Zwegers Def. 2.1). The indefinite theta function
`ϑ^{c₁, c₂}_{a, b}(τ) = ∑_{ν ∈ a + ℤ^r} ρ(ν; τ) e^{2πi Q(ν) τ + 2πi B(ν, b)}`. -/
noncomputable def indefTheta {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c₁ c₂ a b : Fin r → ℝ) (τ : ℂ) : ℂ :=
  ∑' n : Fin r → ℤ,
    indefWeight A c₁ c₂ (a + fun i ↦ (n i : ℝ)) τ *
      cexp (2 * π * I * (quadForm A (a + fun i ↦ (n i : ℝ)) : ℂ) * τ +
        2 * π * I * (bilinForm A (a + fun i ↦ (n i : ℝ)) b : ℂ))

/-! ## Complex forms, characteristics, the domain `D(c)` and the dual lattice -/

/-- Symmetric bilinear form `B(x, y) = ⟨x, A y⟩` on `ℂ^r` (`p3:def:Q`; complex bilinear). -/
noncomputable def bilinFormC {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℂ) : ℂ :=
  dotProduct x ((A.map (Int.cast : ℤ → ℂ)).mulVec y)

/-- Quadratic form `Q(x) = ½ ⟨x, A x⟩` on `ℂ^r` (`p3:def:Q`). -/
noncomputable def quadFormC {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℂ) : ℂ :=
  (1 / 2 : ℂ) * bilinFormC A x x

/-- The first characteristic `a = Im z / Im τ` of `z = a τ + b` (`p3:def:theta`). -/
noncomputable def charA {r : ℕ} (z : Fin r → ℂ) (τ : ℂ) : Fin r → ℝ :=
  fun i ↦ (z i).im / τ.im

/-- The second characteristic `b = Im(z̄ τ) / Im τ` of `z = a τ + b` (`p3:def:theta`). -/
noncomputable def charB {r : ℕ} (z : Fin r → ℂ) (τ : ℂ) : Fin r → ℝ :=
  fun i ↦ (starRingEnd ℂ (z i) * τ).im / τ.im

/-- **Definition 4.1.4** (`p3:def:cone`), the domain
`D(c) = {(z, τ) ∈ ℂ^r × ℍ : Im z / Im τ ∈ R(c)}`. -/
def domainD {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℝ) :
    Set ((Fin r → ℂ) × ℂ) :=
  {p | 0 < p.2.im ∧ charA p.1 p.2 ∈ admissibleR A c}

/-- The `n`-th term of `ϑ(z; τ)`: `ρ(n + a; τ) e^{2πi Q(n) τ + 2πi B(n, z)}`, `a = Im z / Im τ`. -/
noncomputable def indefThetaZTerm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) (n : Fin r → ℤ) : ℂ :=
  indefWeight A c₁ c₂ ((fun i ↦ (n i : ℝ)) + charA z τ) τ *
    cexp (2 * π * I * quadFormC A (fun i ↦ (n i : ℂ)) * τ +
      2 * π * I * bilinFormC A (fun i ↦ (n i : ℂ)) z)

/-- **Definition 4.2.2** (`p3:def:theta`, Zwegers Def. 2.1), the Jacobi form
`ϑ(z; τ) = ϑ^{c₁, c₂}_A(z; τ) = ∑_{n ∈ ℤ^r} ρ(n + a; τ) e^{2πi Q(n) τ + 2πi B(n, z)}`
with `a = Im z / Im τ`. (The equality with `e^{-2πi Q(a) τ - 2πi B(a, b)} ϑ_{a,b}(τ)` is
`indefThetaZ_eq` in `MockTheta/IndefiniteTheta/Theta.lean`.) -/
noncomputable def indefThetaZ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) : ℂ :=
  ∑' n : Fin r → ℤ, indefThetaZTerm A c₁ c₂ z τ n

/-- The `n`-th term of `ϑ_{a,b}(τ)`, at `ν = a + n` (`p3:def:theta`). -/
noncomputable def indefThetaTerm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c₁ c₂ a b : Fin r → ℝ) (τ : ℂ) (n : Fin r → ℤ) : ℂ :=
  indefWeight A c₁ c₂ (a + fun i ↦ (n i : ℝ)) τ *
    cexp (2 * π * I * (quadForm A (a + fun i ↦ (n i : ℝ)) : ℂ) * τ +
      2 * π * I * (bilinForm A (a + fun i ↦ (n i : ℝ)) b : ℂ))

/-- `indefTheta` is the sum of `indefThetaTerm` (by definition). -/
theorem indefTheta_eq_tsum {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ a b : Fin r → ℝ)
    (τ : ℂ) : indefTheta A c₁ c₂ a b τ = ∑' n : Fin r → ℤ, indefThetaTerm A c₁ c₂ a b τ n :=
  rfl

/-- The dual lattice `A⁻¹ ℤ^r = {μ ∈ ℝ^r : A μ ∈ ℤ^r}`. -/
def dualLattice {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Set (Fin r → ℝ) :=
  {μ | ∃ m : Fin r → ℤ, (A.map (Int.cast : ℤ → ℝ)).mulVec μ = fun i ↦ (m i : ℝ)}

/-- `P` is a set of representatives of `A⁻¹ ℤ^r / ℤ^r`: `P ⊆ A⁻¹ ℤ^r`, and every
`μ ∈ A⁻¹ ℤ^r` is `p + n` for exactly one `p ∈ P` and `n ∈ ℤ^r`. -/
def IsDualReps {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (P : Finset (Fin r → ℝ)) : Prop :=
  (∀ p ∈ P, p ∈ dualLattice A) ∧
    ∀ μ ∈ dualLattice A, ∃! p : P × (Fin r → ℤ), μ = p.1.1 + fun i ↦ (p.2 i : ℝ)

/-- The vector of diagonal entries `A* = (A₁₁, …, A_rr)ᵀ` (`p3:prop:props`(6)). -/
def diagVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Fin r → ℝ :=
  fun i ↦ (A i i : ℝ)

end MockTheta.IndefiniteTheta
