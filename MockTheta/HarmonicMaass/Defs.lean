import Mathlib
import MockTheta.Kernel.Wirtinger
import MockTheta.FifthOrderVector.Theta
import MockTheta.FifthOrderVector.ThetaLaw

/-!
# Definitions for harmonic Maass forms and condition (R3)

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms, §9.3 The ξ-operator and shadows, §9.4 The Bruinier–Funke
pairing, §9.5 The core theorem (definitions only; TeX lines 24428–25300), together with the
conventions of `p8:rem:cuspconv`.

Defines the slash operators, harmonic Maass forms (with and without manageable growth), the
hyperbolic Laplacian, the operators `ξ`, `L`, `R`, the incomplete Gamma function, weakly
holomorphic forms, exponential singularities and radial boundedness, the Petersson product and
the Bruinier–Funke pairing, shadows and mock modular forms.

## Main declarations
* `slash` — the slash operator of Definition 9.2.3 (`p8:def:slash`), integral and half-integral weight.
* `HarmonicMaassForm`, `HarmonicMaassFormMG` — the spaces `H_k(Γ, χ)` and `𝓗_k(Γ, χ)` of Definition 9.2.4.
* `harmonicSpace` — harmonic Maass forms on any subgroup with a multiplier, for the naive slash `slashR`.
* `hyperbolicLaplacian`, `xiOperator`, `loweringOp`, `raisingOp` — `Δ_k`, `ξ_κ`, `L_κ`, `R_κ`.
* `incGamma` — the incomplete Gamma function `Γ(s, x)`.
* `WeaklyHolomorphicForm` — weakly holomorphic forms of real weight.
* `HasExpSingAt`, `RadiallyBoundedAt` — exponential singularity and radial boundedness at a rational.
* `petersson`, `bruinierFunkePairing` — the pairings of Definition 9.4.1.
* `shadow`, `IsMockModular` — shadows and mock modular forms (Definition 9.3.4).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.10.1`, `9.2.1`, `9.2.3`,
`9.2.4`, `9.2.11`, `9.3.1`, `9.3.4`, `9.4.1`, `9.5.1`.

Conventions.
* Functions on `ℍ` are functions `ℂ → ℂ` whose values off `uhp = {τ | 0 < Im τ}` are irrelevant
  (as in `LerchSums`, `ThirdOrder`, `SeventhOrder` and `FifthOrder`); real partial derivatives are `fderiv ℝ f τ 1` (`∂_u`) and
  `fderiv ℝ f τ I` (`∂_v`); `∂_τ`, `∂_τ̄` are `LerchSums.wirtingerU`, `LerchSums.wirtingerUBar`.
* `e(x) = exp(2πix)` is `MockTheta.FifthOrderVector.Theta.ee`.
* A weight is a real number `w`; a weight `k ∈ ½ℤ` is written `k2 / 2` with `k2 : ℤ`.
* The naive slash of `p8:rem:cuspconv` is `slashR w F A τ = j(A,τ)^{-w} F(Aτ)` with the principal
  branch (`Complex.cpow`, `-π < arg ≤ π`).
* A cusp is represented by a matrix `A ∈ SL₂(ℤ)` (the cusp `A∞`); condition (iii) at a cusp is
  imposed at every `A` (equation `p8:eq:cuspanyA`, which the tex derives from the condition at a
  set of representatives).
* `RadiallyBoundedAt` asks for a bound on some interval `0 < t < t₀`; the TeX reading
  (`sup_{0<t≤1}`) is `RadiallyBoundedAtTeX` in `HarmonicMaass/RadialBoundTeXReading.lean`.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee)

/-! ### Basic conventions (`p8:rem:cuspconv`) -/

/-- The upper half-plane as a subset of `ℂ`. -/
def uhp : Set ℂ := {τ : ℂ | 0 < τ.im}

/-- The automorphy factor `j(A, τ) = c τ + d`. -/
noncomputable def jAut (A : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  (A 1 0 : ℂ) * τ + (A 1 1 : ℂ)

/-- The Möbius action `A τ = (a τ + b)/(c τ + d)` on `ℂ`. -/
noncomputable def mob (A : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ((A 0 0 : ℂ) * τ + (A 0 1 : ℂ)) / jAut A τ

/-- The naive slash of real weight `w` (`p8:rem:cuspconv`): `(F ‖_w A)(τ) = j(A,τ)^{-w} F(Aτ)`,
principal branch. -/
noncomputable def slashR (w : ℝ) (F : ℂ → ℂ) (A : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  jAut A τ ^ (-(w : ℂ)) * F (mob A τ)

/-- `Γ̂ = Γ ∪ (-Γ)` (`p8:rem:cuspconv`). -/
def hatGamma (Γ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ) :=
  {g | g ∈ Γ ∨ -g ∈ Γ}

/-- `F` has weight `w` on `Γ` with multiplier `λ` of modulus one (`p8:rem:cuspconv`). -/
def HasWeightMultiplier (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) (F : ℂ → ℂ) :
    Prop :=
  ∀ γ ∈ Γ, ‖lam γ‖ = 1 ∧ ∀ τ ∈ uhp, slashR w F γ τ = lam γ * F τ

/-- A finite exponential sum `P(τ) = ∑_{ν ∈ exps} coeff(ν) e(ν τ)` with real exponents `ν ≤ 0`
(`p8:lem:Pexps`, `p8:eq:cuspiii`); the exponents are distinct because they form a `Finset`. -/
structure FinExpSum where
  exps : Finset ℝ
  coeff : ℝ → ℂ
  exps_nonpos : ∀ ν ∈ exps, ν ≤ 0

/-- Evaluation of a finite exponential sum. -/
noncomputable def FinExpSum.eval (P : FinExpSum) (τ : ℂ) : ℂ :=
  ∑ ν ∈ P.exps, P.coeff ν * ee ((ν : ℂ) * τ)

/-- The coefficient of `e(ν τ)` in `P` (`0` if `ν` is not an exponent). -/
noncomputable def FinExpSum.c (P : FinExpSum) (ν : ℝ) : ℂ :=
  if ν ∈ P.exps then P.coeff ν else 0

/-- Condition (iii) of `p8:def:hmf` at the cusp `A∞`, in the uniform form `p8:eq:cuspiii`:
`|F‖_w A - P| ≤ C e^{-ε v}` for all `u` and all `v ≥ y₀`, for a finite exponential sum `P`
with exponents `≤ 0`. -/
def CuspCondAt (w : ℝ) (F : ℂ → ℂ) (A : SL(2, ℤ)) (P : FinExpSum) : Prop :=
  ∃ C ε y₀ : ℝ, 0 < ε ∧ 1 ≤ y₀ ∧
    ∀ τ : ℂ, y₀ ≤ τ.im → ‖slashR w F A τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im)

/-- The manageable-growth condition at `A∞` (`p8:def:hmf`): `F‖_w A = O(e^{ε v})`. -/
def GrowthCondAt (w : ℝ) (F : ℂ → ℂ) (A : SL(2, ℤ)) : Prop :=
  ∃ C ε y₀ : ℝ, 0 < ε ∧ 1 ≤ y₀ ∧
    ∀ τ : ℂ, y₀ ≤ τ.im → ‖slashR w F A τ‖ ≤ C * Real.exp (ε * τ.im)

/-! ### Row 9.2.1: the hyperbolic Laplacian (`p8:def:lap`) -/

/-- `∂_u f` for `τ = u + iv`. -/
noncomputable def partialU (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ 1

/-- `∂_v f` for `τ = u + iv`. -/
noncomputable def partialV (f : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ f τ I

/-- **Definition 9.2.1** (`p8:def:lap`). The weight `k` hyperbolic Laplacian
`Δ_k = -v² (∂²_u + ∂²_v) + i k v (∂_u + i ∂_v)` (first form of the tex; the second form is
row 9.2.2). Defined for every real `k` (the tex uses `k ∈ ½ℤ`). -/
noncomputable def hyperbolicLaplacian (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -((τ.im : ℂ) ^ 2) * (partialU (partialU f) τ + partialV (partialV f) τ) +
    I * (k : ℂ) * (τ.im : ℂ) * (partialU f τ + I * partialV f τ)

/-! ### Row 9.2.3: the slash operator (`p8:def:slash`) -/

/-- The factor `1` (`k ∈ ℤ`) or `(c/d) ε_d^{2k}` (`k ∈ ½ + ℤ`) by which the slash of row 9.2.3
differs from the naive slash `slashR (k2/2)`. -/
noncomputable def slashFactor (k2 : ℤ) (γ : SL(2, ℤ)) : ℂ :=
  if Even k2 then (1 : ℂ) else (FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) *
    FifthOrderVector.Theta.epsD (γ 1 1) ^ k2

/-- **Definition 9.2.3** (`p8:def:slash`). For weight `k = k2/2`:
`(f |_k γ)(τ) = (cτ+d)^{-k} f(γτ)` if `k ∈ ℤ`, and
`(c/d) ε_d^{2k} (cτ+d)^{-k} f(γτ)` if `k ∈ ½ + ℤ` (meaningful for `γ ∈ Γ₀(4)`, `d` odd);
principal branch of the power. `ε_d` and `(c/d)` are the `FifthOrderVector` declarations
`MockTheta.FifthOrderVector.Theta.epsD` and `MockTheta.FifthOrderVector.Theta.extJacobiSym` (`p13:def:extsymbol`). -/
noncomputable def slash (k2 : ℤ) (f : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  slashFactor k2 γ * (jAut γ τ ^ (-((k2 : ℂ) / 2)) * f (mob γ τ))

/-! ### Row 9.2.4: harmonic Maass forms (`p8:def:hmf`, `p8:rem:cuspconv`) -/

/-- **Definition 9.2.4** (`p8:def:hmf`). Weight `k2/2` harmonic Maass forms on `Γ` with
Nebentypus `χ` (applied to the lower-right entry `d`): smooth on `ℍ`, `f |_k γ = χ(d) f` for
`γ ∈ Γ`, `Δ_k f = 0`, and condition (iii) at every cusp. The tex takes `Γ = Γ₀(N)` or `Γ₁(N)`
(`4 ∣ N` when `k ∉ ℤ`) and `χ` a character modulo `N`; take `χ = 1` for no Nebentypus. -/
def HarmonicMaassForm (k2 : ℤ) (Γ : Subgroup SL(2, ℤ)) (χ : ℤ → ℂ) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ Γ, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt ((k2 : ℝ) / 2) f A P)}

/-- The larger space of harmonic Maass forms of manageable growth (`p8:def:hmf`). -/
def HarmonicMaassFormMG (k2 : ℤ) (Γ : Subgroup SL(2, ℤ)) (χ : ℤ → ℂ) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ Γ, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), GrowthCondAt ((k2 : ℝ) / 2) f A)}

/-- The space `H_κ(Γ, λ)` of `p8:rem:cuspconv`: smooth `F` of real weight `κ` on a subgroup `Γ`
(of finite index in all uses) with unitary multiplier `λ`, `Δ_κ F = 0`, and condition (iii) at
every cusp. -/
def harmonicSpace (κ : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) : Set (ℂ → ℂ) :=
  {F | ContDiffOn ℝ ∞ F uhp ∧ HasWeightMultiplier κ Γ lam F ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian κ F τ = 0) ∧
    (∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt κ F A P)}

/-! ### Coefficients of quasi-periodic functions (`p8:lem:qperexp`) -/

/-- `c(ν) = e^{2πνv} (1/h) ∫₀^h G(u + iv) e(-νu) du` (`p8:lem:qperexp`), at height `v`. -/
noncomputable def qperCoeff (G : ℂ → ℂ) (h ν v : ℝ) : ℂ :=
  (Real.exp (2 * π * ν * v) : ℂ) * ((1 / h : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..h, G ((u : ℂ) + (v : ℂ) * I) * ee (-((ν : ℂ) * (u : ℂ)))

/-- `G(τ + h) = e(θ) G(τ)` on `ℍ`. -/
def QuasiPeriodic (G : ℂ → ℂ) (h θ : ℝ) : Prop :=
  ∀ τ ∈ uhp, G (τ + h) = ee θ * G τ

/-- At the cusp `A∞`, `F‖_w A` is `(h, θ)`-quasi-periodic and its expansion coefficients
(`qperCoeff`, at height `1`) vanish for all exponents `ν = (n + θ)/h < 0` (`strict = false`) or
`≤ 0` (`strict = true`). -/
def CoeffsVanishAt (w : ℝ) (F : ℂ → ℂ) (A : SL(2, ℤ)) (strict : Bool) : Prop :=
  ∃ h θ : ℝ, 0 < h ∧ QuasiPeriodic (slashR w F A) h θ ∧
    ∀ n : ℤ, (if strict then ((n : ℝ) + θ) / h ≤ 0 else ((n : ℝ) + θ) / h < 0) →
      qperCoeff (slashR w F A) h (((n : ℝ) + θ) / h) 1 = 0

/-- `M_w(Γ, λ)` (`p8:rem:cuspconv`): holomorphic `F` of weight `w` on `Γ` with unitary multiplier
`λ` whose expansion at every cusp has no negative exponent. -/
def holoForms (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) : Set (ℂ → ℂ) :=
  {F | DifferentiableOn ℂ F uhp ∧ HasWeightMultiplier w Γ lam F ∧
    ∀ A : SL(2, ℤ), CoeffsVanishAt w F A false}

/-- `S_w(Γ, λ)` (`p8:rem:cuspconv`): as `holoForms`, with all exponents positive. -/
def cuspForms (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) : Set (ℂ → ℂ) :=
  {F | DifferentiableOn ℂ F uhp ∧ HasWeightMultiplier w Γ lam F ∧
    ∀ A : SL(2, ℤ), CoeffsVanishAt w F A true}

/-! ### Row 9.3.1: the `ξ`-operator (`p8:def:xi`) -/

/-- **Definition 9.3.1** (`p8:def:xi`). `ξ_κ f = 2 i v^κ \overline{∂f/∂τ̄}` (real `κ`; the tex
uses `κ ∈ ½ℤ`). -/
noncomputable def xiOperator (κ : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * ((τ.im ^ κ : ℝ) : ℂ) * conj (LerchSums.wirtingerUBar f τ)

/-- The lowering operator `L_κ = -2 i v² ∂_τ̄` (`p8:lem:factor`). -/
noncomputable def loweringOp (_κ : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -2 * I * (τ.im : ℂ) ^ 2 * LerchSums.wirtingerUBar f τ

/-- The raising operator `R_κ = 2 i ∂_τ + κ / v` (`p8:lem:factor`). -/
noncomputable def raisingOp (κ : ℝ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * LerchSums.wirtingerU f τ + (κ : ℂ) / (τ.im : ℂ) * f τ

/-! ### The incomplete Gamma function (`p8:lem:incgamma`) -/

/-- `Γ(s, x) = ∫_x^∞ t^{s-1} e^{-t} dt` (`p8:lem:incgamma`). -/
noncomputable def incGamma (s x : ℝ) : ℝ :=
  ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t)

/-! ### Row 9.5.1: weakly holomorphic forms of real weight (`p8:def:whform`) -/

/-- **Definition 9.5.1** (`p8:def:whform`). A weakly holomorphic form of real weight `λ` on a
subgroup `Γ'` of finite index with unitary multiplier `v_g`: `g` holomorphic on `ℍ`,
`g ‖_λ γ = v_g(γ) g` with `|v_g(γ)| = 1` for `γ ∈ Γ'`, and for every `A ∈ SL₂(ℤ)` the expansion of
`g ‖_λ A` (with respect to some quasi-period `(h, θ)`) has only finitely many non-zero terms with
negative exponent. `g = 0` is allowed. -/
def WeaklyHolomorphicForm (lam : ℝ) (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ) (g : ℂ → ℂ) :
    Prop :=
  Γ'.FiniteIndex ∧ DifferentiableOn ℂ g uhp ∧ HasWeightMultiplier lam Γ' vg g ∧
    ∀ A : SL(2, ℤ), ∃ h θ : ℝ, 0 < h ∧ QuasiPeriodic (slashR lam g A) h θ ∧
      {n : ℤ | ((n : ℝ) + θ) / h < 0 ∧
        qperCoeff (slashR lam g A) h (((n : ℝ) + θ) / h) 1 ≠ 0}.Finite

/-! ### Radial behaviour (`p6:def:radial`, `p8:thm:gor1`) -/

/-- `D` has an exponential singularity at the real point `r`: `|D(r + it)| ≥ e^{η/t}` for
`0 < t < t₀`, some `η, t₀ > 0` (`p8:thm:gor1`). -/
def HasExpSingAt (D : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ η t₀ : ℝ, 0 < η ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → Real.exp (η / t) ≤ ‖D ((r : ℂ) + (t : ℂ) * I)‖

/-- `D` is radially bounded at `r`: `D(r + it)` stays bounded as `t → 0⁺`. -/
def RadiallyBoundedAt (D : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ‖D ((r : ℂ) + (t : ℂ) * I)‖ ≤ C

/-! ### Row 9.4.1: the Petersson product and the Bruinier–Funke pairing (`p8:def:bfpair`) -/

/-- The standard fundamental domain `𝓕 = {|u| ≤ 1/2, |τ| ≥ 1, v > 0}` as a subset of `ℂ`. -/
def fdSet : Set ℂ := {τ : ℂ | 0 < τ.im ∧ |τ.re| ≤ 1 / 2 ∧ 1 ≤ ‖τ‖}

/-- `γs` is a system of representatives of `Γ̂ \ SL₂(ℤ)`. -/
def IsCosetReps (Γ : Subgroup SL(2, ℤ)) {m : ℕ} (γs : Fin m → SL(2, ℤ)) : Prop :=
  ∀ A : SL(2, ℤ), ∃! j : Fin m, ∃ g ∈ hatGamma Γ, A = g * γs j

/-- The `j`-th integrand `(g₁ ‖_k γ_j) \overline{(g₂ ‖_k γ_j)} v^k` against `dμ = du dv / v²`. -/
noncomputable def peterssonIntegrand (k : ℝ) (g₁ g₂ : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  slashR k g₁ γ τ * conj (slashR k g₂ γ τ) * ((τ.im ^ k / τ.im ^ 2 : ℝ) : ℂ)

/-- The Petersson product `⟨g₁, g₂⟩_k = (1/m) ∑_j ∬_𝓕 (g₁‖γ_j) \overline{(g₂‖γ_j)} v^k dμ`
(`p8:def:bfpair`), for a system of representatives `γs` of `Γ̂ \ SL₂(ℤ)`. -/
noncomputable def petersson (k : ℝ) {m : ℕ} (γs : Fin m → SL(2, ℤ)) (g₁ g₂ : ℂ → ℂ) : ℂ :=
  ((1 / m : ℝ) : ℂ) * ∑ j : Fin m, ∫ τ in fdSet, peterssonIntegrand k g₁ g₂ (γs j) τ

/-- **Definition 9.4.1** (`p8:def:bfpair`). The Bruinier–Funke pairing
`{g, f} = ⟨g, ξ_{2-k} f⟩_k`. -/
noncomputable def bruinierFunkePairing (k : ℝ) {m : ℕ} (γs : Fin m → SL(2, ℤ))
    (g f : ℂ → ℂ) : ℂ :=
  petersson k γs g (xiOperator (2 - k) f)

/-! ### Row 9.3.4: shadows and mock modular forms (`p8:def:shadow`) -/

/-- **Definition 9.3.4** (`p8:def:shadow`). The shadow of `f ∈ H_{2-k}` is `ξ_{2-k} f`. -/
noncomputable def shadow (k : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  xiOperator (2 - k) f

/-- **Definition 9.3.4** (`p8:def:shadow`). `g` is a mock modular form of weight `2 - k2/2` on
`Γ` (Nebentypus `χ`) with shadow `S`: `g = f⁺` for some `f ∈ H_{2-k}(Γ)` with `ξ_{2-k} f = S`,
where `f⁺` is the holomorphic part, i.e. `g` is holomorphic and
`f - g = ∑_{n<0} c⁻(n) Γ(k-1, -4πnv) qⁿ` (expansion at `∞`, `p8:prop:xishadow`). -/
def IsMockModular (k2 : ℤ) (Γ : Subgroup SL(2, ℤ)) (χ : ℤ → ℂ) (g S : ℂ → ℂ) : Prop :=
  ∃ f ∈ HarmonicMaassForm (4 - k2) Γ χ,
    (∀ τ ∈ uhp, shadow ((k2 : ℝ) / 2) f τ = S τ) ∧ DifferentiableOn ℂ g uhp ∧
    ∃ cm : ℕ → ℂ, ∀ τ ∈ uhp,
      HasSum (fun n : ℕ ↦ cm n * (incGamma ((k2 : ℝ) / 2 - 1) (4 * π * (n + 1) * τ.im) : ℂ) *
        ee (-((n : ℂ) + 1) * τ)) (f τ - g τ)

end MockTheta.HarmonicMaass
