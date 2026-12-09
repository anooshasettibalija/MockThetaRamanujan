import Mathlib
import MockTheta.Kernel.FifthOrder
import MockTheta.LerchSums.Ambient
import MockTheta.ThirdOrder.Appell
import MockTheta.ThirdOrder.Mu
import MockTheta.SeventhOrder.Defs
import MockTheta.Kernel.QPoch
import MockTheta.MockThetaConjectures.Toolkit
import MockTheta.FifthOrderVector.Basic

/-!
# The seventeen functions and Ramanujan's conditions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.2 Ramanujan's letter, and the three conditions; §7.3 The seventeen functions;
§7.4 Watson's relations among the seven third order functions.

Defines Eulerian series (`p6:def:eulerian`), radial limits and exponential singularities,
Ramanujan's conditions (R1)–(R3) (`p6:def:R123`), the enumeration `SeventeenFn` of Ramanujan's
seventeen functions with their exponents, constants and levels, and the twenty `q`-series
(the seventeen plus Watson's `ω, ρ, ν`). Proves the product forms of `χ` and `ρ`, that all
twenty series are Eulerian and converge on the unit disc, the eta-quotient form of `b`, and
Watson's relations among the third order functions.

## Main declarations
* `MockTheta.SeventeenFunctions.IsEulerian` — Eulerian series (`p6:def:eulerian`).
* `MockTheta.SeventeenFunctions.RamanujanConditions` — conditions (R1)–(R3) (`p6:def:R123`).
* `MockTheta.SeventeenFunctions.WeaklyHolomorphicCutter` — the cutters of condition (R2).
* `MockTheta.SeventeenFunctions.SeventeenFn` — the seventeen functions with `series`, `gammaExp`,
  `constShift`, `levelK`.
* `MockTheta.SeventeenFunctions.allTwentySeries` — the twenty `q`-series.
* `MockTheta.SeventeenFunctions.all_twenty_eulerian`, `all_converge` — Eulerian shape and convergence
  (`p6:lem:eulerall`, `p6:lem:conv`).
* `MockTheta.SeventeenFunctions.b_eq_eta_quotient` — `b` as an eta quotient (`p6:lem:bforms`).
* `MockTheta.SeventeenFunctions.watson_relations_third` — Watson's third order relations (`p6:thm:watsonrel`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.2.1`, `7.2.3`, `7.2.5`,
`7.3.5`, `7.3.6`, `7.3.7`, `7.4.1`, `7.4.2`, `7.4.3`, `7.4.4`.

Notes on rows that are not declared here:
* `7.2.4` (`p6:def:congsub`) uses Mathlib's `CongruenceSubgroup.Gamma`, `Gamma0`, `Gamma1`
  directly.
* `7.3.1` and `7.3.4` restate row `3.1.4` (`MockTheta.ThirdOrder.thirdOrder`); the local series
  formulas used here live in the namespace `MockTheta.SeventeenFunctions.ThirdLocal`, and
  `MockTheta.SeventeenFunctions.WatsonLerch` proves that they agree with `MockTheta.ThirdOrder.thirdOrder`.
* `7.3.2` (`MockTheta.SeventeenFunctions.Fifth.f0`..`chi1`) is declared in `MockTheta/Kernel/FifthOrder.lean`.
* `7.3.3` restates row `5.1.1` (`MockTheta.SeventhOrder.F0`, `F1`, `F2`).
-/

open Complex Real Filter Topology
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)
open MockTheta.MockThetaConjectures.Hickerson (Jprod)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta)

namespace MockTheta.SeventeenFunctions

/-! ### Local third-order series helpers (matching `p6:def:third`, `p6:def:watson3`) -/

namespace ThirdLocal

/-- Third-order mock theta function `f(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n²`. -/
noncomputable def thirdF (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (-q) q n ^ 2

/-- Third-order mock theta function `φ(q) = ∑_{n ≥ 0} q^{n²} / (-q²; q²)_n`. -/
noncomputable def thirdPhi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) n

/-- Third-order mock theta function `ψ(q) = ∑_{n ≥ 1} q^{n²} / (q; q²)_n`. -/
noncomputable def thirdPsi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((n + 1) ^ 2) / qPochhammer q (q ^ 2) (n + 1)

/-- Third-order mock theta function `χ(q) = ∑_{n ≥ 0} q^{n²} ∏_{r=1}^n (1 - q^r + q^{2r})⁻¹`. -/
noncomputable def thirdChi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) * ∏ r ∈ Finset.Icc 1 n, (1 - q ^ r + q ^ (2 * r))⁻¹

/-- Product form of `χ(q) = ∑_{n ≥ 0} q^{n²} (-q; q)_n / (-q³; q³)_n`. -/
noncomputable def thirdChiProd (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) * qPochhammer (-q) q n / qPochhammer (-q ^ 3) (q ^ 3) n

/-- Watson's third-order function `ω(q) = ∑_{n ≥ 0} q^{2n² + 2n} / (q; q²)_{n+1}²`. -/
noncomputable def thirdOmega (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1) ^ 2

/-- Watson's third-order function `ν(q) = ∑_{n ≥ 0} q^{n² + n} / (-q; q²)_{n+1}`. -/
noncomputable def thirdNu (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer (-q) (q ^ 2) (n + 1)

/-- Watson's third-order function `ρ(q) = ∑_{n ≥ 0} q^{2n² + 2n} ∏_{r=0}^n (1 + q^{2r+1} + q^{4r+2})⁻¹`. -/
noncomputable def thirdRho (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) * ∏ r ∈ Finset.range (n + 1),
    (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹

/-- Product form of `ρ(q) = ∑_{n ≥ 0} q^{2n² + 2n} (q; q²)_{n+1} / (q³; q⁶)_{n+1}`. -/
noncomputable def thirdRhoProd (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) * qPochhammer q (q ^ 2) (n + 1) /
    qPochhammer (q ^ 3) (q ^ 6) (n + 1)

end ThirdLocal

open ThirdLocal

/-! ### Row 7.2.1: Eulerian series (`p6:def:eulerian`) -/

/-- A single Pochhammer factor `(c q^u; q^m)_{n + s}` inside an Eulerian term. -/
structure EulerianFactor where
  c : ℂ
  hc_root : ∃ N : ℕ, 0 < N ∧ c ^ N = 1
  u : ℕ
  m : ℕ
  hm_pos : 0 < m
  s : ℕ

/-- An Eulerian term `∑_{n ≥ 0} q^{e(n)} ∏ (a_i; q^{m_i})_{n + s_i} / ∏ (b_j; q^{ℓ_j})_{n + t_j}`
satisfying conditions (i)–(iii) of Definition `7.2.1` (`p6:def:eulerian`). -/
structure EulerianTerm where
  α_num : ℕ
  β_num : ℤ
  γ_num : ℤ
  he_nat : ∀ n : ℕ, ∃ k : ℕ,
    (α_num : ℚ) / 2 * (n : ℚ) ^ 2 + (β_num : ℚ) / 2 * (n : ℚ) + (γ_num : ℚ) / 2 = (k : ℚ)
  he_grow : 0 < α_num ∨ 0 < β_num
  num : List EulerianFactor
  den : List EulerianFactor
  hden_inv : ∀ f ∈ den, ¬(f.c = 1 ∧ f.u = 0)

/-- The integer exponent `e(n) ∈ ℕ` of an `EulerianTerm`. -/
noncomputable def EulerianTerm.expNat (T : EulerianTerm) (n : ℕ) : ℕ :=
  Classical.choose (T.he_nat n)

/-- Evaluation of an `EulerianTerm` on the open unit disc `‖q‖ < 1`. -/
noncomputable def EulerianTerm.eval (T : EulerianTerm) (q : ℂ) : ℂ :=
  ∑' n : ℕ,
    q ^ (T.expNat n) *
      (T.num.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod /
      (T.den.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod

/-- **Definition 7.2.1** (`p6:def:eulerian`). A function `M` on the open unit disc is Eulerian if
it is a finite sum of `EulerianTerm`s. -/
def IsEulerian (M : ℂ → ℂ) : Prop :=
  ∃ L : List EulerianTerm, ∀ q : ℂ, ‖q‖ < 1 → M q = (L.map (fun T ↦ T.eval q)).sum

/-! ### Row 7.2.3: Radial limit and exponential singularity (`p6:def:radial`) -/

/-- **Definition 7.2.3 (1)** (`p6:def:radial`). `L` is the radial limit of `M` at `ζ` if
`M(ζ e^{-t}) → L` as `t → 0⁺`. -/
def radialLimit (M : ℂ → ℂ) (ζ L : ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ M (ζ * cexp (-(t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- **Definition 7.2.3 (2)** (`p6:def:radial`). `ζ` is an exponential singularity of `M` if there
are `c, t₀ > 0` with `|M(ζ e^{-t})| ≥ e^{c / t}` for all `0 < t < t₀`. -/
def IsExponentialSingularity (M : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → Real.exp (c / t) ≤ ‖M (ζ * cexp (-(t : ℂ)))‖

/-- Radial point `τ_t = r + i t / (2π) ∈ ℍ` for `r ∈ ℚ` and `t > 0`. -/
noncomputable def radialTau (r : ℚ) {t : ℝ} (ht : 0 < t) : ℍ :=
  ⟨(r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I, by
    simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact div_pos ht (by positivity)⟩

/-- Exponential singularity at `r ∈ ℚ` for a function `u : ℍ → ℂ` along `τ_t = r + i t / (2π)`. -/
def IsExponentialSingularityUHP (u : ℍ → ℂ) (r : ℚ) : Prop :=
  ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
    ∀ (t : ℝ) (ht : 0 < t), t < t₀ → Real.exp (c / t) ≤ ‖u (radialTau r ht)‖

/-! ### Row 7.2.5: Ramanujan's three conditions (`p6:def:R123`) -/

/-- The normalisation `h_M(τ) = e^{2πi γ τ} (M(e^{2πi δ τ}) - c_M)` of Definition `7.2.5`. -/
noncomputable def normalisedH (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (cM : ℂ) (τ : ℍ) : ℂ :=
  ee ((γ : ℂ) * (τ : ℂ)) * (M (ee ((δ : ℂ) * (τ : ℂ))) - cM)

/-- Weight-`k₂/2` slash `(g |_{k₂/2} σ)(w) = (√(c w + d))^{-k₂} g(σ • w)` (principal root). -/
noncomputable def slashHalfInt (k2 : ℤ) (g : ℍ → ℂ) (σ : SL(2, ℤ)) (w : ℍ) : ℂ :=
  (sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) ^ (-k2) * g (σ • w)

/-- The class of cutters of Definition `7.2.5` (`p6:def:R123`): weakly holomorphic modular forms of
weight `λ = k₂ / 2 ∈ ½ ℤ` on a congruence subgroup `Γ(N')` (`4 ∣ N'`), satisfying `(W1)` and `(W2)`. -/
def WeaklyHolomorphicCutter (k2 : ℤ) (g : ℍ → ℂ) : Prop :=
  DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) {z : ℂ | 0 < z.im} ∧
  ∃ N' : ℕ, 0 < N' ∧ 4 ∣ N' ∧
    (∀ A ∈ CongruenceSubgroup.Gamma N', ∀ τ : ℍ,
      g (A • τ) = nuTheta A ^ k2 * (sqrtBranch ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ^ k2 *
        g τ) ∧
    (∀ σ : SL(2, ℤ), ∃ (rσ : ℚ) (b : ℕ → ℂ),
      ∀ w : ℍ,
        HasSum (fun n : ℕ ↦ b n * ee ((rσ + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ)))
          (slashHalfInt k2 g σ w))

/-- **Definition 7.2.5** (`p6:def:R123`). Ramanujan's three conditions `(R1)`–`(R3)` for `M` in
the Griffin–Ono–Rolen normalisation `(γ, δ)` with optional additive constant `c_M`. -/
structure RamanujanConditions (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (cM : ℂ) : Prop where
  R1 : Set.Infinite { r : ℚ | 0 ≤ r ∧ r < 1 ∧
    IsExponentialSingularityUHP (normalisedH M γ δ cM) r }
  R2 : ∀ r : ℚ, 0 ≤ r → r < 1 →
    ∃ (k2 : ℤ) (θζ : ℍ → ℂ) (L : ℂ),
      WeaklyHolomorphicCutter k2 θζ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH M γ δ cM (radialTau r ht) - θζ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L)
  R3 : ∀ (k2 : ℤ) (g : ℍ → ℂ), WeaklyHolomorphicCutter k2 g →
    ¬∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖normalisedH M γ δ cM (radialTau r ht) - g (radialTau r ht)‖ ≤ C

/-! ### Table of Ramanujan's 17 (and Watson's 3 extra) functions -/

/-- Enumeration of Ramanujan's 17 mock theta functions. -/
inductive SeventeenFn where
  | f | phi | psi | chi
  | f0 | f1 | F0 | F1 | phi0 | phi1 | psi0 | psi1 | chi0 | chi1
  | sevF0 | sevF1 | sevF2
  deriving DecidableEq

/-- The Eulerian series `M(q)` for each of Ramanujan's 17 functions. -/
noncomputable def SeventeenFn.series : SeventeenFn → ℂ → ℂ
  | .f => thirdF
  | .phi => thirdPhi
  | .psi => thirdPsi
  | .chi => thirdChi
  | .f0 => Fifth.f0
  | .f1 => Fifth.f1
  | .F0 => Fifth.F0
  | .F1 => Fifth.F1
  | .phi0 => Fifth.phi0
  | .phi1 => Fifth.phi1
  | .psi0 => Fifth.psi0
  | .psi1 => Fifth.psi1
  | .chi0 => Fifth.chi0
  | .chi1 => Fifth.chi1
  | .sevF0 => MockTheta.SeventhOrder.F0
  | .sevF1 => MockTheta.SeventhOrder.F1
  | .sevF2 => MockTheta.SeventhOrder.F2

/-- Normalisation exponent `γ ∈ ℚ` in the table of `SeventeenFunctions` (§7.7) for each of the 17 functions. -/
def SeventeenFn.gammaExp : SeventeenFn → ℚ
  | .f | .phi | .psi | .chi => -(1 / 24)
  | .f0 | .psi0 => -(1 / 60)
  | .f1 | .psi1 => 11 / 60
  | .F0 | .phi0 | .chi0 => -(1 / 120)
  | .F1 | .chi1 => 71 / 120
  | .phi1 => -(49 / 120)
  | .sevF0 => -(1 / 168)
  | .sevF1 => -(25 / 168)
  | .sevF2 => 47 / 168

/-- Additive constant `c_M ∈ {0, 1, 2}` for each of the 17 functions (`1` for `F₀`, `2` for `χ₀`). -/
def SeventeenFn.constShift : SeventeenFn → ℂ
  | .F0 => 1
  | .chi0 => 2
  | _ => 0

/-- Congruence level `K_M` of the completion `ĥ_M` for each of the 17 functions. -/
def SeventeenFn.levelK : SeventeenFn → ℕ
  | .f => 216
  | .phi | .psi => 864
  | .chi => 1296
  | .f0 | .f1 | .psi0 | .psi1 => 108000
  | .F0 | .F1 | .phi0 | .phi1 | .chi0 | .chi1 => 216000
  | .sevF0 | .sevF1 | .sevF2 => 74088

/-- Term functions `n ↦ q ↦ a_n(q)` of all 20 series (matching `allTwentySeries` in order). -/
noncomputable def allTwentyTerms : List (ℕ → ℂ → ℂ) :=
  [fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q) q n ^ 2,
   fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) n,
   fun n q ↦ q ^ ((n + 1) ^ 2) / qPochhammer q (q ^ 2) (n + 1),
   fun n q ↦ q ^ (n ^ 2) * qPochhammer (-q) q n / qPochhammer (-q ^ 3) (q ^ 3) n,
   fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1) ^ 2,
   fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (-q) (q ^ 2) (n + 1),
   fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) * qPochhammer q (q ^ 2) (n + 1) /
     qPochhammer (q ^ 3) (q ^ 6) (n + 1),
   fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q) q n,
   fun n q ↦ q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n,
   fun n q ↦ q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n,
   fun n q ↦ q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n,
   fun n q ↦ q ^ n / qPochhammer (q ^ (n + 1)) q n,
   fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (-q) q n,
   fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1),
   fun n q ↦ q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n,
   fun n q ↦ q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n,
   fun n q ↦ q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1),
   fun n q ↦ q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n,
   fun n q ↦ q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1),
   fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)]

/-- All 20 functions (Ramanujan's 17 plus Watson's `ω, ν, ρ`). -/
noncomputable def allTwentySeries : List (ℂ → ℂ) :=
  [thirdF, thirdPhi, thirdPsi, thirdChiProd, thirdOmega, thirdNu, thirdRhoProd,
   Fifth.f0, Fifth.F0, Fifth.phi0, Fifth.psi0, Fifth.chi0,
   Fifth.f1, Fifth.F1, Fifth.phi1, Fifth.psi1, Fifth.chi1,
   MockTheta.SeventhOrder.F0, MockTheta.SeventhOrder.F1, MockTheta.SeventhOrder.F2]

/-! ### Helper lemmas for rows 7.3.5–7.3.7 and 7.4.2 -/

private lemma one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 + q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by
    have : q ^ k = -1 := by linear_combination h
    simp [this]
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by
    have : q ^ k = 1 := by linear_combination -h
    simp [this]
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private lemma qPochhammer_neg_pow_eq_prod_Icc (q : ℂ) (m n : ℕ) :
    qPochhammer (-(q ^ m)) (q ^ m) n = ∏ r ∈ Finset.Icc 1 n, (1 + q ^ (m * r)) := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [MockTheta.BaileyChain.qPochhammer_succ_right, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [mul_comm]
    congr 1
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add, show m + m * n = m * (n + 1) by ring]

private lemma qPochhammer_pow_step_eq_prod_range (q : ℂ) (u m n : ℕ) :
    qPochhammer (q ^ u) (q ^ m) n = ∏ r ∈ Finset.range n, (1 - q ^ (m * r + u)) := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [MockTheta.BaileyChain.qPochhammer_succ_right, Finset.prod_range_succ, ih]
    congr 1
    rw [← pow_mul, ← pow_add, add_comm]

/-! ### Rows 7.3.5–7.3.7: Product forms, Eulerianity, and convergence -/

/-- **Lemma 7.3.5 (first part)** (`p6:lem:prodforms`). For `‖q‖ < 1` and `r ≥ 1`,
`(1 - q^r + q^{2r})⁻¹ = (1 + q^r) / (1 + q^{3r})`, and `thirdChi q = thirdChiProd q`. -/
theorem chi_product_form {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ r : ℕ, 1 ≤ r →
      1 - q ^ r + q ^ (2 * r) ≠ 0 ∧ 1 + q ^ (3 * r) ≠ 0 ∧
      (1 - q ^ r + q ^ (2 * r))⁻¹ = (1 + q ^ r) / (1 + q ^ (3 * r))) ∧
    thirdChi q = thirdChiProd q := by
  have hfac : ∀ r : ℕ, 1 ≤ r →
      1 - q ^ r + q ^ (2 * r) ≠ 0 ∧ 1 + q ^ (3 * r) ≠ 0 ∧
      (1 - q ^ r + q ^ (2 * r))⁻¹ = (1 + q ^ r) / (1 + q ^ (3 * r)) := by
    intro r hr
    have h3 : 1 + q ^ (3 * r) ≠ 0 := one_add_pow_ne_zero hq (by omega)
    have hmul : (1 + q ^ r) * (1 - q ^ r + q ^ (2 * r)) = 1 + q ^ (3 * r) := by
      have h2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [← pow_add, two_mul]
      have h3p : q ^ (3 * r) = q ^ r * q ^ r * q ^ r := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h2, h3p]; ring
    have h1 : 1 - q ^ r + q ^ (2 * r) ≠ 0 := fun h ↦ h3 (by rw [← hmul, h, mul_zero])
    refine ⟨h1, h3, ?_⟩
    rw [inv_eq_iff_eq_inv, inv_div,
      eq_div_iff (by intro h; exact h3 (by rw [← hmul, h, zero_mul]))]
    linear_combination hmul
  refine ⟨hfac, ?_⟩
  unfold thirdChi thirdChiProd
  refine tsum_congr fun n ↦ ?_
  have hprod : ∏ r ∈ Finset.Icc 1 n, (1 - q ^ r + q ^ (2 * r))⁻¹ =
      qPochhammer (-q) q n / qPochhammer (-q ^ 3) (q ^ 3) n := by
    have h1 : ∏ r ∈ Finset.Icc 1 n, (1 - q ^ r + q ^ (2 * r))⁻¹ =
        ∏ r ∈ Finset.Icc 1 n, ((1 + q ^ r) / (1 + q ^ (3 * r))) :=
      Finset.prod_congr rfl fun r hr ↦ (hfac r (Finset.mem_Icc.mp hr).1).2.2
    rw [h1, Finset.prod_div_distrib]
    have hnum := qPochhammer_neg_pow_eq_prod_Icc q 1 n
    have hden := qPochhammer_neg_pow_eq_prod_Icc q 3 n
    simp only [pow_one, one_mul] at hnum
    rw [hnum, hden]
  rw [hprod, mul_div_assoc]

/-- **Lemma 7.3.5 (second part)** (`p6:lem:prodforms`). For `‖q‖ < 1` and `r ≥ 0`,
`(1 + q^{2r+1} + q^{4r+2})⁻¹ = (1 - q^{2r+1}) / (1 - q^{6r+3})`, and `thirdRho q = thirdRhoProd q`. -/
theorem rho_product_form {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ r : ℕ,
      1 + q ^ (2 * r + 1) + q ^ (4 * r + 2) ≠ 0 ∧ 1 - q ^ (6 * r + 3) ≠ 0 ∧
      (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹ =
        (1 - q ^ (2 * r + 1)) / (1 - q ^ (6 * r + 3))) ∧
    thirdRho q = thirdRhoProd q := by
  have hfac : ∀ r : ℕ,
      1 + q ^ (2 * r + 1) + q ^ (4 * r + 2) ≠ 0 ∧ 1 - q ^ (6 * r + 3) ≠ 0 ∧
      (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹ =
        (1 - q ^ (2 * r + 1)) / (1 - q ^ (6 * r + 3)) := by
    intro r
    have h6 : 1 - q ^ (6 * r + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have hmul : (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2)) =
        1 - q ^ (6 * r + 3) := by
      have h4 : q ^ (4 * r + 2) = q ^ (2 * r + 1) * q ^ (2 * r + 1) := by
        rw [← pow_add]; congr 1; omega
      have h6p : q ^ (6 * r + 3) = q ^ (2 * r + 1) * q ^ (2 * r + 1) * q ^ (2 * r + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h4, h6p]; ring
    have h1 : 1 + q ^ (2 * r + 1) + q ^ (4 * r + 2) ≠ 0 := fun h ↦
      h6 (by rw [← hmul, h, mul_zero])
    refine ⟨h1, h6, ?_⟩
    rw [inv_eq_iff_eq_inv, inv_div,
      eq_div_iff (by intro h; exact h6 (by rw [← hmul, h, zero_mul]))]
    linear_combination hmul
  refine ⟨hfac, ?_⟩
  unfold thirdRho thirdRhoProd
  refine tsum_congr fun n ↦ ?_
  have hprod : ∏ r ∈ Finset.range (n + 1), (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹ =
      qPochhammer q (q ^ 2) (n + 1) / qPochhammer (q ^ 3) (q ^ 6) (n + 1) := by
    have h1 : ∏ r ∈ Finset.range (n + 1), (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹ =
        ∏ r ∈ Finset.range (n + 1), ((1 - q ^ (2 * r + 1)) / (1 - q ^ (6 * r + 3))) :=
      Finset.prod_congr rfl fun r _ ↦ (hfac r).2.2
    rw [h1, Finset.prod_div_distrib]
    have hnum := qPochhammer_pow_step_eq_prod_range q 1 2 (n + 1)
    have hden := qPochhammer_pow_step_eq_prod_range q 3 6 (n + 1)
    simp only [pow_one] at hnum
    rw [hnum, hden]
  rw [hprod, mul_div_assoc]

/-! ### Helper lemmas for `all_twenty_eulerian` (row 7.3.6) -/

private lemma eulerian_expNat_eq (T : EulerianTerm) (n k : ℕ)
    (hk : (T.α_num : ℚ) / 2 * (n : ℚ) ^ 2 + (T.β_num : ℚ) / 2 * (n : ℚ) +
      (T.γ_num : ℚ) / 2 = (k : ℚ)) :
    T.expNat n = k := by
  have hspec := Classical.choose_spec (T.he_nat n)
  exact Nat.cast_injective (R := ℚ) (hspec.symm.trans hk)

private lemma qPochhammer_two_mul_split (q : ℂ) (n : ℕ) :
    qPochhammer q q (2 * n) = qPochhammer q (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right, ih,
      MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right]
    have h1 : q * (q ^ 2) ^ n = q * q ^ (2 * n) := by rw [← pow_mul]
    have h2 : q ^ 2 * (q ^ 2) ^ n = q * q ^ (2 * n + 1) := by
      rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
    rw [h1, h2]; ring

private lemma qPochhammer_two_mul_succ_split (q : ℂ) (n : ℕ) :
    qPochhammer q q (2 * n + 1) = qPochhammer q (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [MockTheta.BaileyChain.qPochhammer_succ_right, qPochhammer_two_mul_split,
    MockTheta.BaileyChain.qPochhammer_succ_right]
  have h1 : q * (q ^ 2) ^ n = q * q ^ (2 * n) := by rw [← pow_mul]
  rw [h1]; ring

private lemma inv_qPochhammer_moving_even {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 / qPochhammer (q ^ (n + 1)) q n =
      qPochhammer q q n / (qPochhammer q (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) n) := by
  have hsp := MockTheta.BaileyChain.qPochhammer_add q q n n
  rw [show n + n = 2 * n by omega, ← pow_succ', qPochhammer_two_mul_split] at hsp
  have hne1 : qPochhammer (q ^ (n + 1)) q n ≠ 0 := by
    apply MockTheta.BaileyChain.qPochhammer_ne_zero
    intro j _ hj
    have h1 : ‖q ^ (n + 1) * q ^ j‖ = 1 := by rw [hj, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_add] at h1
    have hlt : ‖q‖ ^ (n + 1 + j) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hne2 : qPochhammer q (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
    rw [← qPochhammer_two_mul_split]
    exact MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n)
  rw [div_eq_div_iff hne1 hne2, one_mul, hsp, mul_comm]

private lemma inv_qPochhammer_moving_odd {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 / qPochhammer (q ^ (n + 1)) q (n + 1) =
      qPochhammer q q n / (qPochhammer q (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) n) := by
  have hsp := MockTheta.BaileyChain.qPochhammer_add q q n (n + 1)
  rw [show n + (n + 1) = 2 * n + 1 by omega, ← pow_succ', qPochhammer_two_mul_succ_split] at hsp
  have hne1 : qPochhammer (q ^ (n + 1)) q (n + 1) ≠ 0 := by
    apply MockTheta.BaileyChain.qPochhammer_ne_zero
    intro j _ hj
    have h1 : ‖q ^ (n + 1) * q ^ j‖ = 1 := by rw [hj, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_add] at h1
    have hlt : ‖q‖ ^ (n + 1 + j) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hne2 : qPochhammer q (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
    rw [← qPochhammer_two_mul_succ_split]
    exact MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n + 1)
  rw [div_eq_div_iff hne1 hne2, one_mul, hsp, mul_comm]

private def mkPosFactor (u m s : ℕ) (hm : 0 < m) : EulerianFactor :=
  { c := 1, hc_root := ⟨1, Nat.one_pos, one_pow 1⟩, u := u, m := m, hm_pos := hm, s := s }

private def mkNegFactor (u m s : ℕ) (hm : 0 < m) : EulerianFactor :=
  { c := -1, hc_root := ⟨2, by norm_num, by norm_num⟩, u := u, m := m, hm_pos := hm, s := s }

private lemma hden_of_pos {f : EulerianFactor} {u m s : ℕ} {hm : 0 < m} (hu : u ≠ 0)
    (hf : f = mkPosFactor u m s hm) : ¬(f.c = 1 ∧ f.u = 0) := by
  subst hf; simp [mkPosFactor, hu]

private lemma hden_of_neg {f : EulerianFactor} {u m s : ℕ} {hm : 0 < m}
    (hf : f = mkNegFactor u m s hm) : ¬(f.c = 1 ∧ f.u = 0) := by
  subst hf; norm_num [mkNegFactor]

/-- **Lemma 7.3.6** (`p6:lem:eulerall`). Each of the twenty series is a single Eulerian term
in the sense of Definition `7.2.1`. -/
theorem all_twenty_eulerian :
    ∀ M ∈ allTwentySeries, ∃ T : EulerianTerm, ∀ q : ℂ, ‖q‖ < 1 → M q = T.eval q := by
  intro M hM
  simp only [allTwentySeries, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. thirdF: q^{n^2} / (-q; q)_n^2
    let f1 := mkNegFactor 1 1 0 Nat.one_pos
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1, f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact hden_of_neg rfl⟩, fun q _ ↦ ?_⟩
    unfold thirdF EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [f1, mkNegFactor, sq]
  · -- 2. thirdPhi: q^{n^2} / (-q^2; q^2)_n
    let f1 := mkNegFactor 2 2 0 (by norm_num)
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_neg hf⟩, fun q _ ↦ ?_⟩
    unfold thirdPhi EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 3. thirdPsi: q^{(n+1)^2} / (q; q^2)_{n+1}
    let f1 := mkPosFactor 1 2 1 (by norm_num)
    refine ⟨⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_pos one_ne_zero hf⟩, fun q _ ↦ ?_⟩
    unfold thirdPsi EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp [f1, mkPosFactor]
  · -- 4. thirdChiProd: q^{n^2} (-q; q)_n / (-q^3; q^3)_n
    let fn := mkNegFactor 1 1 0 Nat.one_pos
    let fd := mkNegFactor 3 3 0 (by norm_num)
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [fn], [fd],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_neg hf⟩, fun q _ ↦ ?_⟩
    unfold thirdChiProd EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [fn, fd, mkNegFactor]
  · -- 5. thirdOmega: q^{2n^2 + 2n} / (q; q^2)_{n+1}^2
    let f1 := mkPosFactor 1 2 1 (by norm_num)
    refine ⟨⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
      [], [f1, f1], fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact hden_of_pos one_ne_zero rfl⟩, fun q _ ↦ ?_⟩
    unfold thirdOmega EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [f1, mkPosFactor, sq]
  · -- 6. thirdNu: q^{n^2 + n} / (-q; q^2)_{n+1}
    let f1 := mkNegFactor 1 2 1 (by norm_num)
    refine ⟨⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_neg hf⟩, fun q _ ↦ ?_⟩
    unfold thirdNu EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 7. thirdRhoProd: q^{2n^2 + 2n} (q; q^2)_{n+1} / (q^3; q^6)_{n+1}
    let fn := mkPosFactor 1 2 1 (by norm_num)
    let fd := mkPosFactor 3 6 1 (by norm_num)
    refine ⟨⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
      [fn], [fd], fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_pos (by norm_num) hf⟩, fun q _ ↦ ?_⟩
    unfold thirdRhoProd EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [fn, fd, mkPosFactor]
  · -- 8. Fifth.f0: q^{n^2} / (-q; q)_n
    let f1 := mkNegFactor 1 1 0 Nat.one_pos
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_neg hf⟩, fun q _ ↦ ?_⟩
    unfold Fifth.f0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 9. Fifth.F0: q^{2n^2} / (q; q^2)_n
    let f1 := mkPosFactor 1 2 0 (by norm_num)
    refine ⟨⟨4, 0, 0, fun n ↦ ⟨2 * n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_pos one_ne_zero hf⟩, fun q _ ↦ ?_⟩
    unfold Fifth.F0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2) (by push_cast; ring)]
    simp [f1, mkPosFactor]
  · -- 10. Fifth.phi0: q^{n^2} (-q; q^2)_n
    let f1 := mkNegFactor 1 2 0 (by norm_num)
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [f1], [],
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩, fun q _ ↦ ?_⟩
    unfold Fifth.phi0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 11. Fifth.psi0: q^{(n+1)(n+2)/2} (-q; q)_n
    let f1 := mkNegFactor 1 1 0 Nat.one_pos
    have htri : ∀ n : ℕ, (1 : ℚ) / 2 * (n : ℚ) ^ 2 + (3 : ℚ) / 2 * (n : ℚ) + (2 : ℚ) / 2 =
        (((n + 1) * (n + 2) / 2 : ℕ) : ℚ) := by
      intro n
      have hev : 2 ∣ (n + 1) * (n + 2) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
      have hcast : (((n + 1) * (n + 2) / 2 : ℕ) : ℚ) * 2 =
          ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hev
      push_cast at hcast ⊢; linarith
    refine ⟨⟨1, 3, 2, fun n ↦ ⟨(n + 1) * (n + 2) / 2, htri n⟩, Or.inl (by norm_num), [f1], [],
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩, fun q _ ↦ ?_⟩
    unfold Fifth.psi0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) * (n + 2) / 2) (htri n)]
    simp [f1, mkNegFactor]
  · -- 12. Fifth.chi0: q^n / (q^{n+1}; q)_n = q^n (q; q)_n / ((q; q^2)_n (q^2; q^2)_n)
    let fn := mkPosFactor 1 1 0 Nat.one_pos
    let fd1 := mkPosFactor 1 2 0 (by norm_num)
    let fd2 := mkPosFactor 2 2 0 (by norm_num)
    refine ⟨⟨0, 2, 0, fun n ↦ ⟨n, by push_cast; ring⟩, Or.inr (by norm_num), [fn], [fd1, fd2],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hden_of_pos one_ne_zero rfl
        · exact hden_of_pos two_ne_zero rfl⟩, fun q hq ↦ ?_⟩
    unfold Fifth.chi0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n n (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      fn, fd1, fd2, mkPosFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_even hq n, mul_div_assoc]
  · -- 13. Fifth.f1: q^{n^2 + n} / (-q; q)_n
    let f1 := mkNegFactor 1 1 0 Nat.one_pos
    refine ⟨⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_neg hf⟩, fun q _ ↦ ?_⟩
    unfold Fifth.f1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 14. Fifth.F1: q^{2n^2 + 2n} / (q; q^2)_{n+1}
    let f1 := mkPosFactor 1 2 1 (by norm_num)
    refine ⟨⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
      [], [f1], fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        exact hden_of_pos one_ne_zero hf⟩, fun q _ ↦ ?_⟩
    unfold Fifth.F1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [f1, mkPosFactor]
  · -- 15. Fifth.phi1: q^{(n+1)^2} (-q; q^2)_n
    let f1 := mkNegFactor 1 2 0 (by norm_num)
    refine ⟨⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [f1], [],
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩, fun q _ ↦ ?_⟩
    unfold Fifth.phi1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp [f1, mkNegFactor]
  · -- 16. Fifth.psi1: q^{n(n+1)/2} (-q; q)_n
    let f1 := mkNegFactor 1 1 0 Nat.one_pos
    have htri : ∀ n : ℕ, (1 : ℚ) / 2 * (n : ℚ) ^ 2 + (1 : ℚ) / 2 * (n : ℚ) + (0 : ℚ) / 2 =
        ((n * (n + 1) / 2 : ℕ) : ℚ) := by
      intro n
      have hev : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have hcast : ((n * (n + 1) / 2 : ℕ) : ℚ) * 2 = (n : ℚ) * ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hev
      push_cast at hcast ⊢; linarith
    refine ⟨⟨1, 1, 0, fun n ↦ ⟨n * (n + 1) / 2, htri n⟩, Or.inl (by norm_num), [f1], [],
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩, fun q _ ↦ ?_⟩
    unfold Fifth.psi1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n * (n + 1) / 2) (htri n)]
    simp [f1, mkNegFactor]
  · -- 17. Fifth.chi1: q^n / (q^{n+1}; q)_{n+1} = q^n (q; q)_n / ((q; q^2)_{n+1} (q^2; q^2)_n)
    let fn := mkPosFactor 1 1 0 Nat.one_pos
    let fd1 := mkPosFactor 1 2 1 (by norm_num)
    let fd2 := mkPosFactor 2 2 0 (by norm_num)
    refine ⟨⟨0, 2, 0, fun n ↦ ⟨n, by push_cast; ring⟩, Or.inr (by norm_num), [fn], [fd1, fd2],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hden_of_pos one_ne_zero rfl
        · exact hden_of_pos two_ne_zero rfl⟩, fun q hq ↦ ?_⟩
    unfold Fifth.chi1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n n (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      fn, fd1, fd2, mkPosFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]
  · -- 18. SeventhOrder.F0: q^{n^2} / (q^{n+1}; q)_n
    let fn := mkPosFactor 1 1 0 Nat.one_pos
    let fd1 := mkPosFactor 1 2 0 (by norm_num)
    let fd2 := mkPosFactor 2 2 0 (by norm_num)
    refine ⟨⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [fn], [fd1, fd2],
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hden_of_pos one_ne_zero rfl
        · exact hden_of_pos two_ne_zero rfl⟩, fun q hq ↦ ?_⟩
    unfold MockTheta.SeventhOrder.F0 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      fn, fd1, fd2, mkPosFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_even hq n, mul_div_assoc]
  · -- 19. SeventhOrder.F1: q^{(n+1)^2} / (q^{n+1}; q)_{n+1}
    let fn := mkPosFactor 1 1 0 Nat.one_pos
    let fd1 := mkPosFactor 1 2 1 (by norm_num)
    let fd2 := mkPosFactor 2 2 0 (by norm_num)
    refine ⟨⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num),
      [fn], [fd1, fd2], fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hden_of_pos one_ne_zero rfl
        · exact hden_of_pos two_ne_zero rfl⟩, fun q hq ↦ ?_⟩
    unfold MockTheta.SeventhOrder.F1 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      fn, fd1, fd2, mkPosFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]
  · -- 20. SeventhOrder.F2: q^{n^2 + n} / (q^{n+1}; q)_{n+1}
    let fn := mkPosFactor 1 1 0 Nat.one_pos
    let fd1 := mkPosFactor 1 2 1 (by norm_num)
    let fd2 := mkPosFactor 2 2 0 (by norm_num)
    refine ⟨⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num),
      [fn], [fd1, fd2], fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hden_of_pos one_ne_zero rfl
        · exact hden_of_pos two_ne_zero rfl⟩, fun q hq ↦ ?_⟩
    unfold MockTheta.SeventhOrder.F2 EulerianTerm.eval
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      fn, fd1, fd2, mkPosFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]

/-! ### Helper lemmas for `all_converge` (row 7.3.7) -/

private lemma qPochhammer_factor_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (q : ℂ), ‖q‖ ≤ r → ∀ (c : ℂ), ‖c‖ = 1 →
      ∀ (u m k : ℕ), 1 ≤ u → 1 ≤ m → ‖qPochhammer (c * q ^ u) (q ^ m) k‖ ≤ C1 := by
  let f : ℕ → ℝ := fun j ↦ 1 + r ^ (j + 1)
  have hf_ge1 : ∀ j : ℕ, 1 ≤ f j := fun j ↦ by
    simp only [f]; linarith [pow_nonneg hr0 (j + 1)]
  have hsum : Summable (fun j : ℕ ↦ r ^ (j + 1)) := by
    have hgeom : Summable (fun j : ℕ ↦ r * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left r
    exact hgeom.congr fun j ↦ by rw [pow_succ']
  have hmult : Multipliable f :=
    multipliable_one_add_of_summable (f := fun j ↦ r ^ (j + 1)) (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hsum)
  have hmono : Monotone (fun k : ℕ ↦ ∏ j ∈ Finset.range k, f j) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ ↦ by linarith [hf_ge1 j]) (hf_ge1 k)
  have hle_tprod : ∀ k : ℕ, ∏ j ∈ Finset.range k, f j ≤ ∏' j : ℕ, f j := fun k ↦
    hmono.ge_of_tendsto hmult.hasProd.tendsto_prod_nat k
  have hC1_pos : 0 < ∏' j : ℕ, f j := lt_of_lt_of_le zero_lt_one (by simpa using hle_tprod 0)
  refine ⟨∏' j : ℕ, f j, hC1_pos, fun q hqr c hc u m k hu hm ↦ ?_⟩
  refine le_trans ?_ (hle_tprod k)
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    rw [MockTheta.BaileyChain.qPochhammer_succ_right, Finset.prod_range_succ, norm_mul]
    have hfac : ‖(1 : ℂ) - c * q ^ u * (q ^ m) ^ k‖ ≤ f k := by
      have hterm : ‖c * q ^ u * (q ^ m) ^ k‖ ≤ r ^ (k + 1) := by
        rw [norm_mul, norm_mul, hc, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
        have hle1 : ‖q‖ ^ (u + m * k) ≤ r ^ (u + m * k) :=
          pow_le_pow_left₀ (norm_nonneg q) hqr _
        have hexp : k + 1 ≤ u + m * k := by nlinarith
        exact hle1.trans (pow_le_pow_of_le_one hr0 hr1.le hexp)
      calc ‖(1 : ℂ) - c * q ^ u * (q ^ m) ^ k‖
          ≤ ‖(1 : ℂ)‖ + ‖c * q ^ u * (q ^ m) ^ k‖ := norm_sub_le _ _
        _ ≤ 1 + r ^ (k + 1) := by rw [norm_one]; linarith
    exact mul_le_mul ih hfac (norm_nonneg _) (Finset.prod_nonneg fun j _ ↦ by linarith [hf_ge1 j])

private lemma qPochhammer_factor_inv_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (q : ℂ), ‖q‖ ≤ r → ∀ (c : ℂ), ‖c‖ = 1 →
      ∀ (u m k : ℕ), 1 ≤ u → 1 ≤ m → ‖(qPochhammer (c * q ^ u) (q ^ m) k)⁻¹‖ ≤ C2 := by
  let f : ℕ → ℝ := fun j ↦ 1 - r ^ (j + 1)
  have hf_pos : ∀ j : ℕ, 0 < f j := fun j ↦ by
    simp only [f]
    have hlt : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero j)
    linarith
  have hf_le1 : ∀ j : ℕ, f j ≤ 1 := fun j ↦ by
    simp only [f]; linarith [pow_nonneg hr0 (j + 1)]
  have hsum : Summable (fun j : ℕ ↦ ‖-(r ^ (j + 1))‖) := by
    have hgeom : Summable (fun j : ℕ ↦ r * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left r
    exact hgeom.congr fun j ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _), pow_succ']
  have hmult : Multipliable f :=
    multipliable_one_sub_of_summable (f := fun j ↦ r ^ (j + 1)) (by
      simpa only [norm_neg] using hsum)
  have hP_ne : (∏' j : ℕ, f j) ≠ 0 := by
    have hterm : ∀ j : ℕ, 1 + -(r ^ (j + 1)) ≠ 0 := fun j ↦ by
      have hj := hf_pos j; simp only [f] at hj; exact ne_of_gt (by linarith)
    simpa only [f, sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hterm hsum
  have hP_pos : 0 < ∏' j : ℕ, f j :=
    lt_of_le_of_ne (tprod_nonneg fun j ↦ (hf_pos j).le) (Ne.symm hP_ne)
  have hanti : Antitone (fun k : ℕ ↦ ∏ j ∈ Finset.range k, f j) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hf_pos j).le) (hf_le1 k)
  have hP_le : ∀ k : ℕ, ∏' j : ℕ, f j ≤ ∏ j ∈ Finset.range k, f j := fun k ↦
    hanti.le_of_tendsto hmult.hasProd.tendsto_prod_nat k
  refine ⟨(∏' j : ℕ, f j)⁻¹, inv_pos.mpr hP_pos, fun q hqr c hc u m k hu hm ↦ ?_⟩
  have hlow : ∏' j : ℕ, f j ≤ ‖qPochhammer (c * q ^ u) (q ^ m) k‖ := by
    refine (hP_le k).trans ?_
    induction k with
    | zero => simp [qPochhammer]
    | succ k ih =>
      rw [Finset.prod_range_succ, MockTheta.BaileyChain.qPochhammer_succ_right, norm_mul]
      have hfac : f k ≤ ‖(1 : ℂ) - c * q ^ u * (q ^ m) ^ k‖ := by
        have hterm : ‖c * q ^ u * (q ^ m) ^ k‖ ≤ r ^ (k + 1) := by
          rw [norm_mul, norm_mul, hc, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
          have hle1 : ‖q‖ ^ (u + m * k) ≤ r ^ (u + m * k) :=
            pow_le_pow_left₀ (norm_nonneg q) hqr _
          have hexp : k + 1 ≤ u + m * k := by nlinarith
          exact hle1.trans (pow_le_pow_of_le_one hr0 hr1.le hexp)
        have htri := norm_sub_norm_le (1 : ℂ) (c * q ^ u * (q ^ m) ^ k)
        simp only [norm_one, f] at htri ⊢; linarith
      exact mul_le_mul ih hfac (hf_pos k).le (norm_nonneg _)
  rw [norm_inv]
  exact inv_anti₀ hP_pos hlow

private lemma qPochhammer_factor_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ} (hc : ‖c‖ = 1)
    {u m : ℕ} (hu : 1 ≤ u) (hm : 1 ≤ m) (k : ℕ) :
    qPochhammer (c * q ^ u) (q ^ m) k ≠ 0 := by
  apply MockTheta.BaileyChain.qPochhammer_ne_zero
  intro j _ hj
  have h1 : ‖c * q ^ u * (q ^ m) ^ j‖ = 1 := by rw [hj, norm_one]
  rw [norm_mul, norm_mul, hc, one_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (u + m * j) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private lemma differentiable_qPochhammer_factor (c : ℂ) (u m k : ℕ) :
    Differentiable ℂ (fun q : ℂ ↦ qPochhammer (c * q ^ u) (q ^ m) k) := by
  induction k with
  | zero => simp only [MockTheta.BaileyChain.qPochhammer_zero]; exact differentiable_const 1
  | succ k ih =>
    simp_rw [MockTheta.BaileyChain.qPochhammer_succ_right]
    exact ih.mul (by fun_prop)

private lemma weierstrass_disc {a : ℕ → ℂ → ℂ}
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (a n) {q : ℂ | ‖q‖ < 1})
    (hbound : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ q : ℂ, ‖q‖ ≤ r → ‖a n q‖ ≤ M * r ^ n) :
    ((∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖)) ∧
      TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
        (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1}) ∧
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n q) {q : ℂ | ‖q‖ < 1} := by
  have hsum_pt : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖) := by
    intro q hq
    obtain ⟨M, _, hM⟩ := hbound ‖q‖ (norm_nonneg q) hq
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hM n q le_rfl)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M)
  have hloc : TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
      (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (by
      simpa only [Metric.ball, dist_zero_right] using Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))]
    intro K hK hKc
    by_cases hKne : K.Nonempty
    · obtain ⟨q₀, hq₀K, hq₀max⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      set r := ‖q₀‖
      have hr0 : 0 ≤ r := norm_nonneg q₀
      have hr1 : r < 1 := hK hq₀K
      obtain ⟨M, _, hM⟩ := hbound r hr0 hr1
      have hu : Summable (fun n : ℕ ↦ M * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left M
      have hunif := tendstoUniformlyOn_tsum hu (f := a) (s := K) fun n q hq ↦
        hM n q (hq₀max hq)
      have hrange : Tendsto Finset.range atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun N hN x hx ↦
          Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hN)⟩
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      exact (hrange.eventually (hunif ε hε))
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  have hdiff_sum : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n q) {q : ℂ | ‖q‖ < 1} := by
    refine hloc.differentiableOn (Eventually.of_forall fun N ↦ ?_) (by
      simpa only [Metric.ball, dist_zero_right] using Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    exact DifferentiableOn.fun_sum fun n _ ↦ hdiff n
  exact ⟨⟨hsum_pt, hloc⟩, hdiff_sum⟩

private lemma term_weierstrass_div1 {e : ℕ → ℕ} (he : ∀ n, n ≤ e n)
    (c : ℂ) (hc : ‖c‖ = 1) (u : ℕ → ℕ) (hu : ∀ n, 1 ≤ u n) (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℕ) :
    let a : ℕ → ℂ → ℂ := fun n q ↦ q ^ (e n) / qPochhammer (c * q ^ (u n)) (q ^ m) (k n)
    ((∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖)) ∧
      TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
        (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1}) ∧
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n q) {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · exact (differentiable_pow (e n)).differentiableOn.div
      (differentiable_qPochhammer_factor c (u n) m (k n)).differentiableOn
      fun q hq ↦ qPochhammer_factor_ne_zero hq hc (hu n) hm (k n)
  · obtain ⟨C2, hC2, hinv⟩ := qPochhammer_factor_inv_norm_le hr0 hr1
    refine ⟨C2, hC2, fun n q hqr ↦ ?_⟩
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
    have hpow : ‖q‖ ^ e n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr (e n)).trans (pow_le_pow_of_le_one hr0 hr1.le (he n))
    exact mul_le_mul (hinv q hqr c hc (u n) m (k n) (hu n) hm) hpow (pow_nonneg (norm_nonneg q) _) hC2.le

private lemma term_weierstrass_div2 {e : ℕ → ℕ} (he : ∀ n, n ≤ e n)
    (c : ℂ) (hc : ‖c‖ = 1) (u m : ℕ) (hu : 1 ≤ u) (hm : 1 ≤ m) (k : ℕ → ℕ) :
    ((∀ q : ℂ, ‖q‖ < 1 →
        Summable (fun n : ℕ ↦ ‖q ^ (e n) / qPochhammer (c * q ^ u) (q ^ m) (k n) ^ 2‖)) ∧
      TendstoLocallyUniformlyOn
        (fun (N : ℕ) (q : ℂ) ↦
          ∑ n ∈ Finset.range N, q ^ (e n) / qPochhammer (c * q ^ u) (q ^ m) (k n) ^ 2)
        (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) / qPochhammer (c * q ^ u) (q ^ m) (k n) ^ 2)
        atTop {q : ℂ | ‖q‖ < 1}) ∧
    DifferentiableOn ℂ
      (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) / qPochhammer (c * q ^ u) (q ^ m) (k n) ^ 2)
      {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · have hd := (differentiable_qPochhammer_factor c u m (k n)).differentiableOn
      (s := {q : ℂ | ‖q‖ < 1})
    have hsq : DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammer (c * q ^ u) (q ^ m) (k n) ^ 2)
        {q : ℂ | ‖q‖ < 1} := by
      simpa only [sq] using hd.fun_mul hd
    exact (differentiable_pow (e n)).differentiableOn.fun_div hsq
      fun q hq ↦ pow_ne_zero 2 (qPochhammer_factor_ne_zero hq hc hu hm (k n))
  · obtain ⟨C2, hC2, hinv⟩ := qPochhammer_factor_inv_norm_le hr0 hr1
    refine ⟨C2 ^ 2, pow_pos hC2 2, fun n q hqr ↦ ?_⟩
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm, ← inv_pow, norm_pow]
    have hpow : ‖q‖ ^ e n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr (e n)).trans (pow_le_pow_of_le_one hr0 hr1.le (he n))
    have hinv2 : ‖(qPochhammer (c * q ^ u) (q ^ m) (k n))⁻¹‖ ^ 2 ≤ C2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hinv q hqr c hc u m (k n) hu hm) 2
    exact mul_le_mul hinv2 hpow (pow_nonneg (norm_nonneg q) _) (pow_nonneg hC2.le 2)

private lemma term_weierstrass_mul1 {e : ℕ → ℕ} (he : ∀ n, n ≤ e n)
    (c : ℂ) (hc : ‖c‖ = 1) (u m : ℕ) (hu : 1 ≤ u) (hm : 1 ≤ m) (k : ℕ → ℕ) :
    let a : ℕ → ℂ → ℂ := fun n q ↦ q ^ (e n) * qPochhammer (c * q ^ u) (q ^ m) (k n)
    ((∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖)) ∧
      TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
        (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1}) ∧
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n q) {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · exact ((differentiable_pow (e n)).mul
      (differentiable_qPochhammer_factor c u m (k n))).differentiableOn
  · obtain ⟨C1, hC1, hmul⟩ := qPochhammer_factor_norm_le hr0 hr1
    refine ⟨C1, hC1, fun n q hqr ↦ ?_⟩
    rw [norm_mul, norm_pow, mul_comm]
    have hpow : ‖q‖ ^ e n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr (e n)).trans (pow_le_pow_of_le_one hr0 hr1.le (he n))
    exact mul_le_mul (hmul q hqr c hc u m (k n) hu hm) hpow (pow_nonneg (norm_nonneg q) _) hC1.le

private lemma term_weierstrass_mul_div {e : ℕ → ℕ} (he : ∀ n, n ≤ e n)
    (c1 c2 : ℂ) (hc1 : ‖c1‖ = 1) (hc2 : ‖c2‖ = 1)
    (u1 m1 u2 m2 : ℕ) (hu1 : 1 ≤ u1) (hm1 : 1 ≤ m1) (hu2 : 1 ≤ u2) (hm2 : 1 ≤ m2) (k : ℕ → ℕ) :
    let a : ℕ → ℂ → ℂ := fun n q ↦
      q ^ (e n) * qPochhammer (c1 * q ^ u1) (q ^ m1) (k n) /
        qPochhammer (c2 * q ^ u2) (q ^ m2) (k n)
    ((∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖)) ∧
      TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
        (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1}) ∧
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, a n q) {q : ℂ | ‖q‖ < 1} := by
  refine weierstrass_disc (fun n ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · exact (((differentiable_pow (e n)).mul
      (differentiable_qPochhammer_factor c1 u1 m1 (k n))).differentiableOn).div
      (differentiable_qPochhammer_factor c2 u2 m2 (k n)).differentiableOn
      fun q hq ↦ qPochhammer_factor_ne_zero hq hc2 hu2 hm2 (k n)
  · obtain ⟨C1, hC1, hmul⟩ := qPochhammer_factor_norm_le hr0 hr1
    obtain ⟨C2, hC2, hinv⟩ := qPochhammer_factor_inv_norm_le hr0 hr1
    refine ⟨C1 * C2, mul_pos hC1 hC2, fun n q hqr ↦ ?_⟩
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have hpow : ‖q‖ ^ e n ≤ r ^ n :=
      (pow_le_pow_left₀ (norm_nonneg q) hqr (e n)).trans (pow_le_pow_of_le_one hr0 hr1.le (he n))
    have h1 := hmul q hqr c1 hc1 u1 m1 (k n) hu1 hm1
    have h2 := hinv q hqr c2 hc2 u2 m2 (k n) hu2 hm2
    calc ‖q‖ ^ e n * ‖qPochhammer (c1 * q ^ u1) (q ^ m1) (k n)‖ *
          ‖(qPochhammer (c2 * q ^ u2) (q ^ m2) (k n))⁻¹‖
        ≤ r ^ n * C1 * C2 := by
          gcongr
      _ = C1 * C2 * r ^ n := by ring

/-- **Lemma 7.3.7** (`p6:lem:conv`). Each of the twenty series converges absolutely and locally
uniformly on `{q : ℂ | ‖q‖ < 1}` and defines a holomorphic function there. -/
theorem all_converge :
    (∀ a ∈ allTwentyTerms,
      (∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ ‖a n q‖)) ∧
      TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦ ∑ n ∈ Finset.range N, a n q)
        (fun q : ℂ ↦ ∑' n : ℕ, a n q) atTop {q : ℂ | ‖q‖ < 1}) ∧
    (∀ M ∈ allTwentySeries, DifferentiableOn ℂ M {q : ℂ | ‖q‖ < 1}) := by
  have h1 := term_weierstrass_div2 (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (-1) (by simp) 1 1 le_rfl le_rfl id
  have h2 := term_weierstrass_div1 (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (-1) (by simp) (fun _ ↦ 2) (fun _ ↦ by norm_num) 2 (by norm_num) id
  have h3 := term_weierstrass_div1 (e := fun n ↦ (n + 1) ^ 2) (fun n ↦ by nlinarith)
    1 (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 2 (by norm_num) (fun n ↦ n + 1)
  have h4 := term_weierstrass_mul_div (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (-1) (-1) (by simp) (by simp) 1 1 3 3 le_rfl le_rfl (by norm_num) (by norm_num) id
  have h5 := term_weierstrass_div2 (e := fun n ↦ 2 * n ^ 2 + 2 * n) (fun n ↦ by nlinarith)
    1 (by simp) 1 2 le_rfl (by norm_num) (fun n ↦ n + 1)
  have h6 := term_weierstrass_div1 (e := fun n ↦ n ^ 2 + n) (fun n ↦ by nlinarith)
    (-1) (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 2 (by norm_num) (fun n ↦ n + 1)
  have h7 := term_weierstrass_mul_div (e := fun n ↦ 2 * n ^ 2 + 2 * n) (fun n ↦ by nlinarith)
    1 1 (by simp) (by simp) 1 2 3 6 le_rfl (by norm_num) (by norm_num) (by norm_num) (fun n ↦ n + 1)
  have h8 := term_weierstrass_div1 (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (-1) (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 1 le_rfl id
  have h9 := term_weierstrass_div1 (e := fun n ↦ 2 * n ^ 2) (fun n ↦ by nlinarith)
    1 (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 2 (by norm_num) id
  have h10 := term_weierstrass_mul1 (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (-1) (by simp) 1 2 le_rfl (by norm_num) id
  have h11 := term_weierstrass_mul1 (e := fun n ↦ (n + 1) * (n + 2) / 2)
    (fun n ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith))
    (-1) (by simp) 1 1 le_rfl le_rfl id
  have h12 := term_weierstrass_div1 (e := fun n ↦ n) (fun _ ↦ le_rfl)
    1 (by simp) (fun n ↦ n + 1) (fun _ ↦ by omega) 1 le_rfl id
  have h13 := term_weierstrass_div1 (e := fun n ↦ n ^ 2 + n) (fun n ↦ by nlinarith)
    (-1) (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 1 le_rfl id
  have h14 := term_weierstrass_div1 (e := fun n ↦ 2 * n ^ 2 + 2 * n) (fun n ↦ by nlinarith)
    1 (by simp) (fun _ ↦ 1) (fun _ ↦ le_rfl) 2 (by norm_num) (fun n ↦ n + 1)
  have h15 := term_weierstrass_mul1 (e := fun n ↦ (n + 1) ^ 2) (fun n ↦ by nlinarith)
    (-1) (by simp) 1 2 le_rfl (by norm_num) id
  have h16 := term_weierstrass_mul1 (e := fun n ↦ n * (n + 1) / 2)
    (fun n ↦ by
      rcases n with _ | n
      · simp
      · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith))
    (-1) (by simp) 1 1 le_rfl le_rfl id
  have h17 := term_weierstrass_div1 (e := fun n ↦ n) (fun _ ↦ le_rfl)
    1 (by simp) (fun n ↦ n + 1) (fun _ ↦ by omega) 1 le_rfl (fun n ↦ n + 1)
  have h18 := term_weierstrass_div1 (e := fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    1 (by simp) (fun n ↦ n + 1) (fun _ ↦ by omega) 1 le_rfl id
  have h19 := term_weierstrass_div1 (e := fun n ↦ (n + 1) ^ 2) (fun n ↦ by nlinarith)
    1 (by simp) (fun n ↦ n + 1) (fun _ ↦ by omega) 1 le_rfl (fun n ↦ n + 1)
  have h20 := term_weierstrass_div1 (e := fun n ↦ n ^ 2 + n) (fun n ↦ by nlinarith)
    1 (by simp) (fun n ↦ n + 1) (fun _ ↦ by omega) 1 le_rfl (fun n ↦ n + 1)
  simp only [neg_mul, one_mul, pow_one, id_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  constructor
  · intro a ha
    simp only [allTwentyTerms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
    · exact h10.1
    · exact h11.1
    · exact h12.1
    · exact h13.1
    · exact h14.1
    · exact h15.1
    · exact h16.1
    · exact h17.1
    · exact h18.1
    · exact h19.1
    · exact h20.1
  · intro M hM
    simp only [allTwentySeries, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
    · exact h5.2
    · exact h6.2
    · exact h7.2
    · exact h8.2
    · exact h9.2
    · exact h10.2
    · exact h11.2
    · exact h12.2
    · exact h13.2
    · exact h14.2
    · exact h15.2
    · exact h16.2
    · exact h17.2
    · exact h18.2
    · exact h19.2
    · exact h20.2

/-! ### Rows 7.4.1–7.4.4: Ramanujan's `b`, `g₃`-master relation, and Watson's third-order relations -/

/-- **Definition 7.4.1** (`p6:def:b`). Ramanujan's function
`b(q) = (q; q)_∞³ / (q²; q²)_∞²`. -/
noncomputable def b (q : ℂ) : ℂ :=
  qPochhammerInf q q ^ 3 / qPochhammerInf (q ^ 2) (q ^ 2) ^ 2

/-- **Lemma 7.4.2** (`p6:lem:bforms`). The three forms of `b` agree, and
`q^{1/24} η(τ)³ / η(2τ)² = b(q)`. -/
theorem b_eq_eta_quotient :
    (∀ q : ℂ, ‖q‖ < 1 →
      qPochhammerInf q (q ^ 2) = qPochhammerInf q q / qPochhammerInf (q ^ 2) (q ^ 2) ∧
      (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)) =
        qPochhammerInf q q ^ 2 / qPochhammerInf (q ^ 2) (q ^ 2) ∧
      b q = qPochhammerInf q (q ^ 2) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)) ∧
    ∀ τ : ℍ, ee ((1 / 24 : ℂ) * (τ : ℂ)) * LerchSums.eta (τ : ℂ) ^ 3 / LerchSums.eta (2 * (τ : ℂ)) ^ 2 =
      b (ee (τ : ℂ)) := by
  constructor
  · intro q hq
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hP2_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq2
    have heo := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q) hq
    rw [show q * q = q ^ 2 by ring] at heo
    have h1 : qPochhammerInf q (q ^ 2) = qPochhammerInf q q / qPochhammerInf (q ^ 2) (q ^ 2) := by
      rw [eq_div_iff hP2_ne]; exact heo.symm
    have h2 : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)) =
        qPochhammerInf q q ^ 2 / qPochhammerInf (q ^ 2) (q ^ 2) := by
      by_cases hq0 : q = 0
      · subst hq0
        have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n * (0 : ℂ) ^ (n ^ 2)) = 1 := by
          rw [tsum_eq_single (0 : ℤ)]
          · simp
          · intro n hn
            have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
            simp [zero_zpow _ hn2]
        rw [hsum]
        simp [qPochhammerInf]
      · have hjtp := MockTheta.BaileyChain.jacobiTripleProduct (q := q ^ 2) (z := q) hq0 hq2
        have hdiv : q ^ 2 / q = q := by rw [sq, mul_div_cancel_right₀ _ hq0]
        rw [hdiv, h1] at hjtp
        have hlhs : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n - 1) / 2).toNat * q ^ n) =
            ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
          refine tsum_congr fun n ↦ ?_
          rw [mul_assoc]
          congr 1
          have hnn : 0 ≤ n * (n - 1) / 2 := by
            apply Int.ediv_nonneg _ (by norm_num)
            rcases le_or_gt n 0 with h | h <;> nlinarith
          have hev : (2 : ℤ) ∣ n * (n - 1) := by
            rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (2 * k - 1), by ring⟩
            · exact ⟨(2 * k + 1) * k, by ring⟩
          rw [← zpow_natCast (q ^ 2), Int.toNat_of_nonneg hnn, ← zpow_natCast q 2, ← zpow_mul,
            ← zpow_add₀ hq0]
          congr 1
          have hmul : (2 : ℤ) * (n * (n - 1) / 2) = n * (n - 1) := Int.mul_ediv_cancel' hev
          push_cast
          linarith [show n * (n - 1) + n = n ^ 2 by ring]
        rw [← hlhs, hjtp]
        field_simp [hP2_ne]
    refine ⟨h1, h2, ?_⟩
    unfold b
    rw [h1, h2]
    field_simp [hP2_ne]
  · intro τ
    unfold b LerchSums.eta ee qPochhammerInf
    have hprod1 : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) =
        ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) * cexp (2 * π * I * (τ : ℂ)) ^ n) := by
      congr 1; funext n; rw [pow_succ']
    have hq2 : cexp (2 * π * I * (2 * (τ : ℂ))) = cexp (2 * π * I * (τ : ℂ)) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hprod2 : (∏' n : ℕ, (1 - cexp (2 * π * I * (2 * (τ : ℂ))) ^ (n + 1))) =
        ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ 2 * (cexp (2 * π * I * (τ : ℂ)) ^ 2) ^ n) := by
      congr 1; funext n; rw [hq2, pow_succ']
    rw [hprod1, hprod2, mul_pow, mul_pow]
    have hexp_ne : cexp (2 * π * I * (2 * (τ : ℂ)) / 24) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.exp_ne_zero _)
    have hexp_eq : cexp (2 * π * I * (1 / 24 * (τ : ℂ))) *
        cexp (2 * π * I * (τ : ℂ) / 24) ^ 3 = cexp (2 * π * I * (2 * (τ : ℂ)) / 24) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc cexp (2 * π * I * (1 / 24 * (τ : ℂ))) *
          (cexp (2 * π * I * (τ : ℂ) / 24) ^ 3 *
            (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) * cexp (2 * π * I * (τ : ℂ)) ^ n)) ^ 3) /
          (cexp (2 * π * I * (2 * (τ : ℂ)) / 24) ^ 2 *
            (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ 2 *
              (cexp (2 * π * I * (τ : ℂ)) ^ 2) ^ n)) ^ 2)
        = (cexp (2 * π * I * (1 / 24 * (τ : ℂ))) * cexp (2 * π * I * (τ : ℂ) / 24) ^ 3) *
            (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) * cexp (2 * π * I * (τ : ℂ)) ^ n)) ^ 3 /
          (cexp (2 * π * I * (2 * (τ : ℂ)) / 24) ^ 2 *
            (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ 2 *
              (cexp (2 * π * I * (τ : ℂ)) ^ 2) ^ n)) ^ 2) := by ring
      _ = (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) * cexp (2 * π * I * (τ : ℂ)) ^ n)) ^ 3 /
            (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ 2 *
              (cexp (2 * π * I * (τ : ℂ)) ^ 2) ^ n)) ^ 2 := by
          rw [hexp_eq, mul_div_mul_left _ _ hexp_ne]

/-- The Appell–Lerch normalisation `g₃(x; q) = (q; q)_∞⁻¹ ∑_{n ∈ ℤ} (-1)^n q^{3n(n+1)/2} / (1 - x q^n)`
of Lemma `7.4.3` (`p6:lem:starid`). -/
noncomputable def g3Fn (x q : ℂ) : ℂ :=
  (qPochhammerInf q q)⁻¹ *
    ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n)

/-- **Lemma 7.4.3** (`p6:lem:starid`). The master relation in `g₃`-form: for `0 < ‖q‖ < 1` and
`x ∈ ℂˣ \ q^ℤ`, `∑_{n ≥ 0} q^{n²} / ((xq; q)_n (q/x; q)_n) = (1 - x)(1 + x g₃(x; q))`. -/
theorem master_g3_form {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ m : ℤ, x ≠ q ^ m) :
    (∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (x * q) q n * qPochhammer (q / x) q n)) =
      (1 - x) * (1 + x * g3Fn x q) := by
  have hq : q ≠ 0 := norm_pos_iff.mp hq0
  have hP_ne : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq1
  have hd1 : ∀ n : ℤ, 1 - x * q ^ n ≠ 0 := fun n h ↦ by
    apply hx (-n)
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have hd2 : ∀ n : ℤ, 1 - x⁻¹ * q ^ n ≠ 0 := fun n h ↦ by
    apply hx n
    field_simp [hx0] at h
    linear_combination h
  have hwm := (MockTheta.ThirdOrder.watson_master hq0 hq1 hx0 hx).2.2
  have hcomm : (∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (x * q) q n * qPochhammer (q / x) q n)) =
      ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (q * x) q n * qPochhammer (q / x) q n) := by
    refine tsum_congr fun n ↦ ?_; rw [mul_comm x q]
  let f1 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2)
  let f2 : ℤ → ℂ := fun n ↦ x * ((-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n))
  let a : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - x * q ^ n)
  have hsum1 : HasSum f1 (qPochhammerInf q q) := MockTheta.ThirdOrder.pentagonal.1 q hq1
  have hsum2 : Summable f2 :=
    (MockTheta.ThirdOrder.g3_summable hq0 hq1 hx0 hx).of_norm.mul_left x
  have hadd : ∀ n : ℤ, f1 n + f2 n = a n := fun n ↦ by
    have hexp : 3 * n * (n + 1) / 2 = n * (3 * n + 1) / 2 + n := by
      rw [show 3 * n * (n + 1) = n * (3 * n + 1) + n * 2 by ring,
        Int.add_mul_ediv_right _ _ (by norm_num)]
    simp only [f1, f2, a, hexp, zpow_add₀ hq]
    have h1 := hd1 n
    field_simp [h1]
    ring
  have hsa : Summable a := (hsum1.summable.add hsum2).congr hadd
  have hsum_a : qPochhammerInf q q +
      x * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n) =
      ∑' n : ℤ, a n := by
    rw [← hsum1.tsum_eq, ← tsum_mul_left, ← hsum1.summable.tsum_add hsum2]
    exact tsum_congr hadd
  have hsa_neg : Summable (fun n : ℤ ↦ a (-n)) := hsa.comp_injective neg_injective
  have hneg : ∑' n : ℤ, a (-n) = ∑' n : ℤ, a n := (Equiv.neg ℤ).tsum_eq a
  have htwo_a : 2 * ∑' n : ℤ, a n = ∑' n : ℤ, (a n + a (-n)) := by
    rw [two_mul, hsa.tsum_add hsa_neg, hneg]
  have hsym : ∀ n : ℤ, a n + a (-n) = (1 - x⁻¹) *
      ((-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
        ((1 - x * q ^ n) * (1 - x⁻¹ * q ^ n))) := fun n ↦ by
    have hexp_neg : (-n) * (3 * (-n) + 1) / 2 = n * (3 * n + 1) / 2 + (-n) := by
      rw [show (-n) * (3 * (-n) + 1) = n * (3 * n + 1) + (-n) * 2 by ring,
        Int.add_mul_ediv_right _ _ (by norm_num)]
    have hneg1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hqn_ne : q ^ n ≠ 0 := zpow_ne_zero n hq
    have hden_neg : 1 - x * q ^ (-n) ≠ 0 := hd1 (-n)
    simp only [a, hexp_neg, hneg1, zpow_add₀ hq, zpow_neg]
    have h1 := hd1 n
    have h2 := hd2 n
    rw [zpow_neg] at hden_neg
    have hq_inv : (q ^ n)⁻¹ / (1 - x * (q ^ n)⁻¹) = -x⁻¹ / (1 - x⁻¹ * q ^ n) := by
      rw [div_eq_div_iff hden_neg h2]
      have hmul : (q ^ n)⁻¹ * (1 - x⁻¹ * q ^ n) = (q ^ n)⁻¹ - x⁻¹ := by
        rw [mul_sub, mul_one, mul_comm x⁻¹, ← mul_assoc, inv_mul_cancel₀ hqn_ne, one_mul]
      have hmul2 : -x⁻¹ * (1 - x * (q ^ n)⁻¹) = (q ^ n)⁻¹ - x⁻¹ := by
        rw [mul_sub, mul_one, ← mul_assoc, neg_mul, inv_mul_cancel₀ hx0]; ring
      rw [hmul, hmul2]
    have hterm2 : (-1 : ℂ) ^ n * (q ^ (n * (3 * n + 1) / 2) * (q ^ n)⁻¹) / (1 - x * (q ^ n)⁻¹) =
        (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (-x⁻¹ / (1 - x⁻¹ * q ^ n)) := by
      rw [← hq_inv]; ring
    rw [hterm2]
    have hxq : x - q ^ n ≠ 0 := sub_ne_zero.mpr (hx n)
    field_simp [h1, h2, hx0, hxq]
    ring
  have hsym_sum : ∑' n : ℤ, (a n + a (-n)) = (1 - x⁻¹) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 + q ^ n) /
        ((1 - x * q ^ n) * (1 - x⁻¹ * q ^ n)) := by
    rw [← tsum_mul_left]
    exact tsum_congr hsym
  apply mul_left_cancel₀ hP_ne
  rw [hcomm, hwm]
  have hrhs : qPochhammerInf q q * ((1 - x) * (1 + x * g3Fn x q)) =
      (1 - x) * ∑' n : ℤ, a n := by
    unfold g3Fn
    have h1 : qPochhammerInf q q * ((1 - x) * (1 + x * ((qPochhammerInf q q)⁻¹ *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n)))) =
      (1 - x) * (qPochhammerInf q q + x * ((qPochhammerInf q q * (qPochhammerInf q q)⁻¹) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - x * q ^ n))) := by ring
    rw [h1, mul_inv_cancel₀ hP_ne, one_mul, hsum_a]
  rw [hrhs]
  have hhalf : ∑' n : ℤ, a n = (1 / 2 : ℂ) * ∑' n : ℤ, (a n + a (-n)) := by
    linear_combination (1 / 2 : ℂ) * htwo_a
  rw [hhalf, hsym_sum]
  ring

/-- **Theorem 7.4.4** (`p6:thm:watsonrel`). Two of Watson's third-order relations: for `‖q‖ < 1`,
`4 χ(q) - f(q) = 3 J₃⁴ / (J₁ J₆²)` and `2 ρ(q) + ω(q) = 3 J₆⁴ / (J₂ J₃²)`. -/
theorem watson_relations_third {q : ℂ} (hq : ‖q‖ < 1) :
    4 * thirdChi q - thirdF q = 3 * Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2) ∧
    2 * thirdRho q + thirdOmega q = 3 * Jprod 6 q ^ 4 / (Jprod 2 q * Jprod 3 q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hJ : ∀ m : ℕ, 1 ≤ m → Jprod m 0 = 1 := fun m hm ↦ by
      unfold Jprod qPochhammerInf
      have hm0 : m ≠ 0 := by omega
      simp [zero_pow hm0]
    have hF0 : thirdF 0 = 1 := by
      unfold thirdF
      rw [tsum_eq_single 0]
      · simp [qPochhammer]
      · intro n hn; simp [zero_pow (pow_ne_zero 2 hn)]
    have hChi0 : thirdChi 0 = 1 := by
      unfold thirdChi
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow (pow_ne_zero 2 hn)]
    have hOm0 : thirdOmega 0 = 1 := by
      unfold thirdOmega
      rw [tsum_eq_single 0]
      · simp [qPochhammer]
      · intro n hn
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        have he : 2 * n ^ 2 + 2 * n ≠ 0 := by positivity
        simp [zero_pow he]
    have hRho0 : thirdRho 0 = 1 := by
      unfold thirdRho
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        have he : 2 * n ^ 2 + 2 * n ≠ 0 := by positivity
        simp [zero_pow he]
    rw [hF0, hChi0, hOm0, hRho0, hJ 1 (by norm_num), hJ 2 (by norm_num),
      hJ 3 (by norm_num), hJ 6 (by norm_num)]
    norm_num
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hq_pow_lt : ∀ m : ℕ, 1 ≤ m → ‖q ^ m‖ < 1 := fun m hm ↦ by
      rw [norm_pow]; exact pow_lt_one₀ hq_pos.le hq (by omega)
    have hq_pow_pos : ∀ m : ℕ, 0 < ‖q ^ m‖ := fun m ↦ by
      rw [norm_pow]; exact pow_pos hq_pos m
    have hq2_lt : ‖q ^ 2‖ < 1 := hq_pow_lt 2 (by norm_num)
    have hq3_lt : ‖q ^ 3‖ < 1 := hq_pow_lt 3 (by norm_num)
    have hq6_lt : ‖q ^ 6‖ < 1 := hq_pow_lt 6 (by norm_num)
    -- Primitive cube root of unity `ζ = e^{2πi/3}`
    set ζ : ℂ := cexp (2 * π * I / 3) with hζ_def
    have hζ3 : ζ ^ 3 = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have : ((3 : ℕ) : ℂ) * (2 * π * I / 3) = 2 * π * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h
      rw [hζ_def, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have h2pi : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have h13 : (1 / 3 : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi (by linear_combination hk)
      have h3k : (3 : ℤ) * k = 1 := by
        have : (3 : ℂ) * (k : ℂ) = 1 := by linear_combination -3 * h13
        exact_mod_cast this
      omega
    have hζ_sum : 1 + ζ + ζ ^ 2 = 0 := by
      have hprod : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination hζ3
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hζ_ne1)
    have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [hζ_def, Complex.norm_exp]
      have hre : (2 * (π : ℂ) * I / 3).re = 0 := by
        rw [show (2 * (π : ℂ) * I / 3) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring]
        simp
      rw [hre, Real.exp_zero]
    have hζ_ne_neg1 : ζ ≠ -1 := by
      intro h; rw [h] at hζ3; norm_num at hζ3
    have hζ2_ne_neg1 : ζ ^ 2 ≠ -1 := by
      intro h
      have : ζ ^ 2 * ζ = (-1) * ζ := by rw [h]
      rw [← pow_succ, hζ3] at this
      exact hζ_ne_neg1 (by linear_combination this)
    -- Elementary cube-root partial fraction: `∑_{k=0}^2 1/(1 - ζ^k y) = 3/(1 - y^3)`
    have hcuberoots : ∀ y : ℂ, y ^ 3 ≠ 1 →
        1 / (1 - y) + 1 / (1 - ζ * y) + 1 / (1 - ζ ^ 2 * y) = 3 / (1 - y ^ 3) := by
      intro y hy3
      have hfac : 1 - y ^ 3 = (1 - y) * (1 - ζ * y) * (1 - ζ ^ 2 * y) := by
        linear_combination y * hζ_sum - y ^ 2 * hζ_sum - y ^ 2 * hζ3 + y ^ 3 * hζ3
      have hne0 : 1 - y ^ 3 ≠ 0 := sub_ne_zero.mpr hy3.symm
      have hne1 : 1 - y ≠ 0 := fun h ↦ hne0 (by rw [hfac, h, zero_mul, zero_mul])
      have hne2 : 1 - ζ * y ≠ 0 := fun h ↦ hne0 (by rw [hfac, h, mul_zero, zero_mul])
      have hne3 : 1 - ζ ^ 2 * y ≠ 0 := fun h ↦ hne0 (by rw [hfac, h, mul_zero])
      rw [div_add_div _ _ hne1 hne2, div_add_div _ _ (mul_ne_zero hne1 hne2) hne3, hfac,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
          (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)]
      congr 1
      linear_combination -2 * y * hζ_sum + y ^ 2 * hζ_sum + y ^ 2 * hζ3
    -- Non-membership helper for `‖u‖ = 1, u ≠ 1` vs `R^ℤ`
    have hnot_pow_unit : ∀ (u R : ℂ), ‖u‖ = 1 → u ≠ 1 → 0 < ‖R‖ → ‖R‖ < 1 →
        ∀ m : ℤ, u ≠ R ^ m := by
      intro u R hu hu1 hR0 hR1 m hm
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · have hnorm : (1 : ℝ) = ‖R‖ ^ m := by rw [← hu, hm, norm_zpow]
        have hm' : 0 < (-m).toNat := by omega
        have hlt1 : ‖R‖ ^ (-m).toNat < 1 := pow_lt_one₀ hR0.le hR1 hm'.ne'
        have hinv : ‖R‖ ^ m = (‖R‖ ^ (-m).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
        rw [hinv] at hnorm
        have : ‖R‖ ^ (-m).toNat = 1 := inv_eq_one.mp hnorm.symm
        linarith
      · rw [zpow_zero] at hm; exact hu1 hm
      · have hnorm : (1 : ℝ) = ‖R‖ ^ m := by rw [← hu, hm, norm_zpow]
        have hm' : 0 < m.toNat := by omega
        have hlt1 : ‖R‖ ^ m.toNat < 1 := pow_lt_one₀ hR0.le hR1 hm'.ne'
        have hcast : ‖R‖ ^ m = ‖R‖ ^ m.toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hcast] at hnorm; linarith
    -- Non-membership helper for `‖u‖ = 1` and `u * q^a` vs `(q^b)^ℤ` when `b ∤ a`
    have hnot_pow_mod : ∀ (u : ℂ), ‖u‖ = 1 → ∀ (a b : ℕ), 0 < a → a < b →
        ∀ m : ℤ, u * q ^ a ≠ (q ^ b) ^ m := by
      intro u hu a b ha hab m hm
      have hnorm : ‖q‖ ^ (a : ℤ) = ‖q‖ ^ ((b : ℤ) * m) := by
        have := congrArg norm hm
        rw [norm_mul, hu, one_mul, norm_pow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ a,
          ← zpow_natCast ‖q‖ b, ← zpow_mul] at this
        exact this
      have hne : (a : ℤ) ≠ (b : ℤ) * m := by
        intro heq
        have hdvd : (b : ℤ) ∣ (a : ℤ) := ⟨m, heq⟩
        have hnat : b ∣ a := Int.natCast_dvd_natCast.mp hdvd
        have hle : b ≤ a := Nat.le_of_dvd ha hnat
        omega
      have h1 : ‖q‖ ^ ((b : ℤ) * m - (a : ℤ)) = 1 := by
        rw [zpow_sub₀ hq_pos.ne', ← hnorm, div_self (zpow_ne_zero _ hq_pos.ne')]
      have hnz : (b : ℤ) * m - (a : ℤ) ≠ 0 := sub_ne_zero.mpr hne.symm
      rcases lt_or_gt_of_ne hnz with hlt | hgt
      · have hm' : 0 < (-((b : ℤ) * m - (a : ℤ))).toNat := by omega
        have hlt1 : ‖q‖ ^ (-((b : ℤ) * m - (a : ℤ))).toNat < 1 := pow_lt_one₀ hq_pos.le hq hm'.ne'
        have hinv : ‖q‖ ^ ((b : ℤ) * m - (a : ℤ)) =
            (‖q‖ ^ (-((b : ℤ) * m - (a : ℤ))).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
        rw [hinv, inv_eq_one] at h1; linarith
      · have hm' : 0 < ((b : ℤ) * m - (a : ℤ)).toNat := by omega
        have hlt1 : ‖q‖ ^ ((b : ℤ) * m - (a : ℤ)).toNat < 1 := pow_lt_one₀ hq_pos.le hq hm'.ne'
        have hcast : ‖q‖ ^ ((b : ℤ) * m - (a : ℤ)) = ‖q‖ ^ ((b : ℤ) * m - (a : ℤ)).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hcast] at h1; linarith
    have hm1 : ∀ m : ℤ, (-1 : ℂ) ≠ q ^ m :=
      hnot_pow_unit (-1) q (by simp) (by norm_num) hq_pos hq
    have hmζ : ∀ m : ℤ, (-ζ) ≠ q ^ m :=
      hnot_pow_unit (-ζ) q (by rw [norm_neg, hζ_norm])
        (fun h ↦ hζ_ne_neg1 (by linear_combination -h)) hq_pos hq
    have hmζ2 : ∀ m : ℤ, (-(ζ ^ 2)) ≠ q ^ m :=
      hnot_pow_unit (-(ζ ^ 2)) q (by rw [norm_neg, norm_pow, hζ_norm, one_pow])
        (fun h ↦ hζ2_ne_neg1 (by linear_combination -h)) hq_pos hq
    -- Part (1): `4 χ(q) - f(q) = 3 J₃⁴ / (J₁ J₆²)`
    have hW2 : 4 * thirdChi q - thirdF q = 3 * Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2) := by
      have hF_g3 : thirdF q = 2 - 2 * g3Fn (-1) q := by
        have hm := master_g3_form hq_pos hq (by norm_num : (-1 : ℂ) ≠ 0) hm1
        have hlhs : thirdF q =
            ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer ((-1) * q) q n * qPochhammer (q / (-1)) q n) := by
          unfold thirdF
          refine tsum_congr fun n ↦ ?_
          rw [neg_one_mul, div_neg, div_one, sq (qPochhammer (-q) q n)]
        rw [hlhs, hm]; ring
      have hchi_poch : ∀ n : ℕ,
          qPochhammer (-ζ * q) q n * qPochhammer (-(ζ ^ 2) * q) q n =
            ∏ r ∈ Finset.Icc 1 n, (1 - q ^ r + q ^ (2 * r)) := fun n ↦ by
        induction n with
        | zero => simp [qPochhammer]
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp; omega
          have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
            hIcc, Finset.prod_insert hnotmem, ← ih]
          have hfac : (1 - (-ζ * q) * q ^ n) * (1 - (-(ζ ^ 2) * q) * q ^ n) =
              1 - q ^ (n + 1) + q ^ (2 * (n + 1)) := by
            have hq2n : q ^ (2 * (n + 1)) = (q ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
            rw [hq2n, pow_succ']
            linear_combination q * q ^ n * hζ_sum + (q * q ^ n) ^ 2 * hζ3
          calc (qPochhammer (-ζ * q) q n * (1 - (-ζ * q) * q ^ n)) *
                (qPochhammer (-(ζ ^ 2) * q) q n * (1 - (-(ζ ^ 2) * q) * q ^ n))
              = (1 - (-ζ * q) * q ^ n) * (1 - (-(ζ ^ 2) * q) * q ^ n) *
                  (qPochhammer (-ζ * q) q n * qPochhammer (-(ζ ^ 2) * q) q n) := by ring
            _ = _ := by rw [hfac]
      have hdiv_ζ : q / (-ζ) = -(ζ ^ 2) * q := by
        rw [div_eq_iff (neg_ne_zero.mpr hζ_ne0)]
        linear_combination -q * hζ3
      have hdiv_ζ2 : q / (-(ζ ^ 2)) = -ζ * q := by
        rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 2 hζ_ne0))]
        linear_combination -q * hζ3
      have hchi_eq : thirdChi q =
          ∑' n : ℕ, q ^ (n ^ 2) / (qPochhammer (-ζ * q) q n * qPochhammer (q / (-ζ)) q n) := by
        unfold thirdChi
        refine tsum_congr fun n ↦ ?_
        rw [hdiv_ζ, hchi_poch n, Finset.prod_inv_distrib, div_eq_mul_inv]
      have hchi_eq2 : thirdChi q =
          ∑' n : ℕ, q ^ (n ^ 2) /
            (qPochhammer (-(ζ ^ 2) * q) q n * qPochhammer (q / (-(ζ ^ 2))) q n) := by
        rw [hchi_eq]
        refine tsum_congr fun n ↦ ?_
        rw [hdiv_ζ, hdiv_ζ2, mul_comm (qPochhammer (-ζ * q) q n)]
      have hchi1 : thirdChi q = g3Fn (-ζ) q - ζ ^ 2 := by
        rw [hchi_eq, master_g3_form hq_pos hq (neg_ne_zero.mpr hζ_ne0) hmζ]
        have h1 : (1 - -ζ) = -(ζ ^ 2) := by linear_combination hζ_sum
        have h2 : (-(ζ ^ 2)) * (-ζ) = 1 := by linear_combination hζ3
        rw [h1]; linear_combination g3Fn (-ζ) q * h2
      have hchi2 : thirdChi q = g3Fn (-(ζ ^ 2)) q - ζ := by
        rw [hchi_eq2, master_g3_form hq_pos hq (neg_ne_zero.mpr (pow_ne_zero 2 hζ_ne0)) hmζ2]
        have h1 : (1 - -(ζ ^ 2)) = -ζ := by linear_combination hζ_sum
        have h2 : (-ζ) * (-(ζ ^ 2)) = 1 := by linear_combination hζ3
        rw [h1]; linear_combination g3Fn (-(ζ ^ 2)) q * h2
      have hcomb : 4 * thirdChi q - thirdF q =
          2 * (g3Fn (-1) q + g3Fn (-ζ) q + g3Fn (-(ζ ^ 2)) q) := by
        linear_combination 2 * hchi1 + 2 * hchi2 - hF_g3 - 2 * hζ_sum
      -- Sum the three `g3Fn` series
      have hs1 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term (-1) q n) :=
        (MockTheta.ThirdOrder.g3_summable hq_pos hq (by norm_num) hm1).of_norm
      have hs2 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term (-ζ) q n) :=
        (MockTheta.ThirdOrder.g3_summable hq_pos hq (neg_ne_zero.mpr hζ_ne0) hmζ).of_norm
      have hs3 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term (-(ζ ^ 2)) q n) :=
        (MockTheta.ThirdOrder.g3_summable hq_pos hq (neg_ne_zero.mpr (pow_ne_zero 2 hζ_ne0)) hmζ2).of_norm
      have hsum_g3 : g3Fn (-1) q + g3Fn (-ζ) q + g3Fn (-(ζ ^ 2)) q =
          (qPochhammerInf q q)⁻¹ *
            (3 * ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - (-1) * (q ^ 3) ^ n)) := by
        unfold g3Fn
        have hpull : (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-1) q n) +
            (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-ζ) q n) +
            (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-(ζ ^ 2)) q n) =
            (qPochhammerInf q q)⁻¹ *
              (∑' n : ℤ, (MockTheta.ThirdOrder.g3Term (-1) q n + MockTheta.ThirdOrder.g3Term (-ζ) q n +
                MockTheta.ThirdOrder.g3Term (-(ζ ^ 2)) q n)) := by
          rw [← mul_add, ← mul_add, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
        change (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-1) q n) +
            (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-ζ) q n) +
            (qPochhammerInf q q)⁻¹ * (∑' n : ℤ, MockTheta.ThirdOrder.g3Term (-(ζ ^ 2)) q n) = _
        rw [hpull]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        unfold MockTheta.ThirdOrder.g3Term
        have hy3 : (-(q ^ n)) ^ 3 ≠ 1 := by
          intro h
          have h1 : (-1 : ℂ) = (q ^ 3) ^ n := by
            have hpow : (-(q ^ n)) ^ 3 = -(q ^ 3) ^ n := by
              rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_mul]
              congr 1; rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_natCast (q ^ n) 3, ← zpow_mul,
                mul_comm]
            rw [hpow] at h; linear_combination h
          exact hnot_pow_unit (-1) (q ^ 3) (by simp) (by norm_num)
            (hq_pow_pos 3) hq3_lt n h1
        have hcr := hcuberoots (-(q ^ n)) hy3
        have hq3exp : q ^ (3 * n * (n + 1) / 2) = (q ^ 3) ^ (n * (n + 1) / 2) := by
          have h2 : (2 : ℤ) ∣ n * (n + 1) := by
            rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (2 * k + 1), by ring⟩
            · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
          rw [← zpow_natCast q 3, ← zpow_mul, mul_assoc, Int.mul_ediv_assoc 3 h2]; rfl
        have hpow_neg : 1 - (-(q ^ n)) ^ 3 = 1 - (-1 : ℂ) * (q ^ 3) ^ n := by
          rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_mul]
          congr 1
          rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_natCast (q ^ n) 3, ← zpow_mul, mul_comm]
          ring
        rw [hpow_neg] at hcr
        rw [hq3exp]
        have hcr' : 1 / (1 - (-1 : ℂ) * q ^ n) + 1 / (1 - (-ζ) * q ^ n) +
            1 / (1 - (-(ζ ^ 2)) * q ^ n) = 3 / (1 - (-1 : ℂ) * (q ^ 3) ^ n) := by
          convert hcr using 3 <;> ring
        calc (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - (-1) * q ^ n) +
              (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - (-ζ) * q ^ n) +
              (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - (-(ζ ^ 2)) * q ^ n)
            = (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) *
                (1 / (1 - (-1) * q ^ n) + 1 / (1 - (-ζ) * q ^ n) +
                  1 / (1 - (-(ζ ^ 2)) * q ^ n)) := by ring
          _ = (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * (3 / (1 - (-1) * (q ^ 3) ^ n)) := by
                rw [hcr']
          _ = 3 * ((-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - (-1) * (q ^ 3) ^ n)) := by ring
      -- Apply `ThirdOrder.appell_partialFraction` at `R = q^3, w = -1`
      have hpf := (MockTheta.ThirdOrder.appell_partialFraction (R := q ^ 3) (w := -1)
        (hq_pow_pos 3) hq3_lt (by norm_num)
        (hnot_pow_unit (-1) (q ^ 3) (by simp) (by norm_num) (hq_pow_pos 3) hq3_lt)).tsum_eq
      rw [div_neg, div_one] at hpf
      have hshift : qPochhammerInf (-1) (q ^ 3) = 2 * qPochhammerInf (-(q ^ 3)) (q ^ 3) := by
        have h := MockTheta.BaileyChain.qPochhammerInf_shift (-1) hq3_lt
        rw [neg_one_mul] at h
        linear_combination h
      have hmul_neg : qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-(q ^ 3)) (q ^ 3) =
          qPochhammerInf (q ^ 6) (q ^ 6) := by
        have h := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := q ^ 3) (p := q ^ 3) hq3_lt
        rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
        exact h
      have hP1 : qPochhammerInf q q ≠ 0 := MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq
      have hP3 : qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq3_lt
      have hP6 : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq6_lt
      have hP3n : qPochhammerInf (-(q ^ 3)) (q ^ 3) ≠ 0 := fun h ↦
        hP6 (by rw [← hmul_neg, h, mul_zero])
      have hP3n_eq : qPochhammerInf (-(q ^ 3)) (q ^ 3) =
          qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 3) (q ^ 3) := by
        rw [eq_div_iff hP3, mul_comm]; exact hmul_neg
      rw [hcomb, hsum_g3, hpf, hshift, hP3n_eq]
      unfold Jprod
      simp only [pow_one]
      field_simp [hP1, hP3, hP6]
    -- Part (2): `2 ρ(q) + ω(q) = 3 J₆⁴ / (J₂ J₃²)`
    have hW3 : 2 * thirdRho q + thirdOmega q = 3 * Jprod 6 q ^ 4 / (Jprod 2 q * Jprod 3 q ^ 2) := by
      have hq2_pos : 0 < ‖q ^ 2‖ := hq_pow_pos 2
      have hnot_q : ∀ m : ℤ, q ≠ (q ^ 2) ^ m := by
        simpa using hnot_pow_mod 1 (by simp) 1 2 (by norm_num) (by norm_num)
      have hnot_ζq : ∀ m : ℤ, ζ * q ≠ (q ^ 2) ^ m := by
        simpa using hnot_pow_mod ζ hζ_norm 1 2 (by norm_num) (by norm_num)
      have hnot_ζ2q : ∀ m : ℤ, ζ ^ 2 * q ≠ (q ^ 2) ^ m := by
        simpa using hnot_pow_mod (ζ ^ 2) (by rw [norm_pow, hζ_norm, one_pow]) 1 2
          (by norm_num) (by norm_num)
      have hOm_g3 : thirdOmega q = MockTheta.ThirdOrder.g3 q (q ^ 2) := by
        have h := (MockTheta.ThirdOrder.g3_series_eq_appellLerch hq2_pos hq2_lt hq0 hnot_q).2.2
        rw [← h]
        unfold thirdOmega MockTheta.ThirdOrder.g3Series
        refine tsum_congr fun n ↦ ?_
        rw [← pow_mul, show 2 * (n * (n + 1)) = 2 * n ^ 2 + 2 * n by ring,
          show q ^ 2 / q = q by rw [sq, mul_div_cancel_right₀ _ hq0],
          sq (qPochhammer q (q ^ 2) (n + 1))]
      have hrho_poch : ∀ m : ℕ,
          qPochhammer (ζ * q) (q ^ 2) m * qPochhammer (ζ ^ 2 * q) (q ^ 2) m =
            ∏ r ∈ Finset.range m, (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2)) := fun m ↦ by
        induction m with
        | zero => simp [qPochhammer]
        | succ m ih =>
          rw [MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
            Finset.prod_range_succ, ← ih]
          have hfac : (1 - (ζ * q) * (q ^ 2) ^ m) * (1 - (ζ ^ 2 * q) * (q ^ 2) ^ m) =
              1 + q ^ (2 * m + 1) + q ^ (4 * m + 2) := by
            have h1 : q * (q ^ 2) ^ m = q ^ (2 * m + 1) := by
              rw [← pow_mul, pow_add, pow_one]; ring
            have h2 : (q ^ (2 * m + 1)) ^ 2 = q ^ (4 * m + 2) := by
              rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
            rw [mul_assoc, mul_assoc, h1, ← h2]
            linear_combination -q ^ (2 * m + 1) * hζ_sum + (q ^ (2 * m + 1)) ^ 2 * hζ3
          calc (qPochhammer (ζ * q) (q ^ 2) m * (1 - ζ * q * (q ^ 2) ^ m)) *
                (qPochhammer (ζ ^ 2 * q) (q ^ 2) m * (1 - ζ ^ 2 * q * (q ^ 2) ^ m))
              = (qPochhammer (ζ * q) (q ^ 2) m * qPochhammer (ζ ^ 2 * q) (q ^ 2) m) *
                  ((1 - ζ * q * (q ^ 2) ^ m) * (1 - ζ ^ 2 * q * (q ^ 2) ^ m)) := by ring
            _ = _ := by rw [hfac]
      have hdiv_qζ : q ^ 2 / (ζ * q) = ζ ^ 2 * q := by
        rw [div_eq_iff (mul_ne_zero hζ_ne0 hq0)]
        linear_combination -(q ^ 2) * hζ3
      have hdiv_qζ2 : q ^ 2 / (ζ ^ 2 * q) = ζ * q := by
        rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hζ_ne0) hq0)]
        linear_combination -(q ^ 2) * hζ3
      have hRho_g3_1 : thirdRho q = MockTheta.ThirdOrder.g3 (ζ * q) (q ^ 2) := by
        have h := (MockTheta.ThirdOrder.g3_series_eq_appellLerch hq2_pos hq2_lt
          (mul_ne_zero hζ_ne0 hq0) hnot_ζq).2.2
        rw [← h]
        unfold thirdRho MockTheta.ThirdOrder.g3Series
        refine tsum_congr fun n ↦ ?_
        rw [← pow_mul, show 2 * (n * (n + 1)) = 2 * n ^ 2 + 2 * n by ring,
          hdiv_qζ, hrho_poch (n + 1), Finset.prod_inv_distrib, div_eq_mul_inv]
      have hRho_g3_2 : thirdRho q = MockTheta.ThirdOrder.g3 (ζ ^ 2 * q) (q ^ 2) := by
        have h := (MockTheta.ThirdOrder.g3_series_eq_appellLerch hq2_pos hq2_lt
          (mul_ne_zero (pow_ne_zero 2 hζ_ne0) hq0) hnot_ζ2q).2.2
        rw [← h]
        unfold thirdRho MockTheta.ThirdOrder.g3Series
        refine tsum_congr fun n ↦ ?_
        rw [← pow_mul, show 2 * (n * (n + 1)) = 2 * n ^ 2 + 2 * n by ring,
          hdiv_qζ2, mul_comm (qPochhammer (ζ ^ 2 * q) (q ^ 2) (n + 1)),
          hrho_poch (n + 1), Finset.prod_inv_distrib, div_eq_mul_inv]
      have hcomb2 : 2 * thirdRho q + thirdOmega q =
          MockTheta.ThirdOrder.g3 q (q ^ 2) + MockTheta.ThirdOrder.g3 (ζ * q) (q ^ 2) +
            MockTheta.ThirdOrder.g3 (ζ ^ 2 * q) (q ^ 2) := by
        linear_combination hRho_g3_1 + hRho_g3_2 + hOm_g3
      have hs1 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term q (q ^ 2) n) :=
        (MockTheta.ThirdOrder.g3_summable hq2_pos hq2_lt hq0 hnot_q).of_norm
      have hs2 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term (ζ * q) (q ^ 2) n) :=
        (MockTheta.ThirdOrder.g3_summable hq2_pos hq2_lt (mul_ne_zero hζ_ne0 hq0) hnot_ζq).of_norm
      have hs3 : Summable (fun n : ℤ ↦ MockTheta.ThirdOrder.g3Term (ζ ^ 2 * q) (q ^ 2) n) :=
        (MockTheta.ThirdOrder.g3_summable hq2_pos hq2_lt
          (mul_ne_zero (pow_ne_zero 2 hζ_ne0) hq0) hnot_ζ2q).of_norm
      have hsum_g3 : MockTheta.ThirdOrder.g3 q (q ^ 2) + MockTheta.ThirdOrder.g3 (ζ * q) (q ^ 2) +
          MockTheta.ThirdOrder.g3 (ζ ^ 2 * q) (q ^ 2) =
          1 / qPochhammerInf (q ^ 2) (q ^ 2) *
            (3 * ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) /
              (1 - q ^ 3 * (q ^ 6) ^ n)) := by
        unfold MockTheta.ThirdOrder.g3
        rw [← mul_add, ← mul_add, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        unfold MockTheta.ThirdOrder.g3Term
        have hpow3 : (q * (q ^ 2) ^ n) ^ 3 = q ^ 3 * (q ^ 6) ^ n := by
          rw [mul_pow]
          congr 1
          rw [← zpow_natCast ((q ^ 2) ^ n) 3, ← zpow_mul, ← zpow_natCast q 2, ← zpow_mul,
            ← zpow_natCast q 6, ← zpow_mul]
          congr 1; ring
        have hnot36 : ∀ m : ℤ, q ^ 3 ≠ (q ^ 6) ^ m := by
          simpa using hnot_pow_mod 1 (by simp) 3 6 (by norm_num) (by norm_num)
        have hy3 : (q * (q ^ 2) ^ n) ^ 3 ≠ 1 := by
          intro h
          rw [hpow3] at h
          have hq6n : q ^ 3 = (q ^ 6) ^ (-n) := by
            rw [zpow_neg]
            exact eq_inv_of_mul_eq_one_left (by linear_combination h)
          exact hnot36 (-n) hq6n
        have hcr := hcuberoots (q * (q ^ 2) ^ n) hy3
        have hq6exp : (q ^ 2) ^ (3 * n * (n + 1) / 2) = (q ^ 6) ^ (n * (n + 1) / 2) := by
          have h2 : (2 : ℤ) ∣ n * (n + 1) := by
            rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (2 * k + 1), by ring⟩
            · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
          rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast q 6, ← zpow_mul,
            mul_assoc 3 n (n + 1), Int.mul_ediv_assoc 3 h2]
          congr 1; ring
        rw [hpow3] at hcr
        rw [hq6exp]
        have hcr' : 1 / (1 - q * (q ^ 2) ^ n) + 1 / (1 - ζ * q * (q ^ 2) ^ n) +
            1 / (1 - ζ ^ 2 * q * (q ^ 2) ^ n) = 3 / (1 - q ^ 3 * (q ^ 6) ^ n) := by
          convert hcr using 3 <;> ring
        calc (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) / (1 - q * (q ^ 2) ^ n) +
              (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) / (1 - ζ * q * (q ^ 2) ^ n) +
              (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) / (1 - ζ ^ 2 * q * (q ^ 2) ^ n)
            = (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) *
                (1 / (1 - q * (q ^ 2) ^ n) + 1 / (1 - ζ * q * (q ^ 2) ^ n) +
                  1 / (1 - ζ ^ 2 * q * (q ^ 2) ^ n)) := by ring
          _ = (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) * (3 / (1 - q ^ 3 * (q ^ 6) ^ n)) := by
                rw [hcr']
          _ = 3 * ((-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) / (1 - q ^ 3 * (q ^ 6) ^ n)) := by ring
      have hpf := (MockTheta.ThirdOrder.appell_partialFraction (R := q ^ 6) (w := q ^ 3)
        (hq_pow_pos 6) hq6_lt (pow_ne_zero 3 hq0)
        (by simpa using hnot_pow_mod 1 (by simp) 3 6 (by norm_num) (by norm_num))).tsum_eq
      have hq6div3 : q ^ 6 / q ^ 3 = q ^ 3 := by
        rw [div_eq_iff (pow_ne_zero 3 hq0)]; ring
      rw [hq6div3] at hpf
      have heo := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q ^ 3) (p := q ^ 3) hq3_lt
      rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q ^ 3 * q ^ 3 = q ^ 6 by ring] at heo
      have hP2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq2_lt
      have hP3 : qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq3_lt
      have hP6 : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
        MockTheta.BaileyChain.qPochhammerInf_self_ne_zero hq6_lt
      have hP36 : qPochhammerInf (q ^ 3) (q ^ 6) =
          qPochhammerInf (q ^ 3) (q ^ 3) / qPochhammerInf (q ^ 6) (q ^ 6) := by
        rw [eq_div_iff hP6]; exact heo.symm
      rw [hcomb2, hsum_g3, hpf, hP36]
      unfold Jprod
      field_simp [hP2, hP3, hP6]
    exact ⟨hW2, hW3⟩

end MockTheta.SeventeenFunctions
