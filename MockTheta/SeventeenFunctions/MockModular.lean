import Mathlib
import MockTheta.Kernel.FifthOrder
import MockTheta.Kernel.Wirtinger
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.SeventhOrder.Vector
import MockTheta.FifthOrder.Completion
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.ChiComp
import MockTheta.SeventeenFunctions.WatsonLerch
import MockTheta.HarmonicMaass.Defs
import MockTheta.HarmonicMaass.Harmonic
import MockTheta.HarmonicMaass.Pairing
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Mock modularity of all twenty functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.7 The master theorem (`p6:thm:master`).

Defines mock modular forms (`p6:def:mockmodular`) and the twenty functions `TwentyFn` (the
seventeen plus Watson's `ω, ρ, ν`) with their completions, non-holomorphic parts and shadows.
Proves that the shadows are explicit non-zero unary theta functions, that the completions are
harmonic with finite principal parts at all cusps, the type-(N) form of the non-holomorphic
parts, the levels `K_M`, the dilation to `Γ₁(L²)`, radial growth, cutter closure, existence of
a non-constant principal part, normalisation transfer, and the master theorem.

## Main declarations
* `MockTheta.SeventeenFunctions.IsMockModular` — mock modular forms (`p6:def:mockmodular`).
* `MockTheta.SeventeenFunctions.TwentyFn` — the twenty functions; `completion`, `nonholPart`, `shadowFn`.
* `MockTheta.SeventeenFunctions.shadow_explicit`, `shadow_ne_zero` — explicit non-zero shadows (`p6:thm:shadows`).
* `MockTheta.SeventeenFunctions.unaryTheta_linearIndependent` — linear independence of unary thetas.
* `MockTheta.SeventeenFunctions.completion_harmonic`, `completion_hasFinitePrincipalParts` — harmonicity and
  finite principal parts.
* `MockTheta.SeventeenFunctions.completion_level`, `completion_dilate_mem_H` — levels and dilation (`p6:prop:dilate`).
* `MockTheta.SeventeenFunctions.cutterClass_closed` — closure of the cutter class (`p6:lem:cutterclosed`).
* `MockTheta.SeventeenFunctions.normalisation_transfer` — normalisation transfer (`p6:cor:normtransfer`).
* `MockTheta.SeventeenFunctions.all_seventeen_mockModular` — the master theorem (`p6:thm:master`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.7.2`, `7.7.3`, `7.7.5`,
`7.7.10`, `7.7.11`, `7.7.12`, `7.7.13`, `7.7.14`, `7.7.16`, `7.7.17`, `7.7.18`, `7.7.19`,
`7.7.21`, `7.7.22`, `7.7.24`, `7.7.25`, `7.7.26`, `7.7.27`, `7.7.28`, `7.7.29`, `7.7.30`,
`7.7.31`, `7.7.33`.

Row `7.7.1` (`p6:def:unary`) restates `MockTheta.LerchSums.unaryTheta` and is not redeclared.
Third order series and completions reuse `MockTheta.ThirdOrder.thirdOrder` and
`MockTheta.ThirdOrder.thirdOrderCompletion`. Some statements omit or weaken clauses of the TeX;
counterparts with the full clauses are in `MockTheta.SeventeenFunctions.FullClauses`
(see `docs/KNOWN_DIFFERENCES.md`).
-/

open Complex Real Filter Topology Matrix Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch unaryTheta Rab verticalRayIntegral casimirHalf wirtingerUBar)
open MockTheta.ThirdOrder (xiHalf thirdOrder thirdOrderCompletion thirdOrderEichler)
open MockTheta.SeventhOrder (zeta F7 H7 G7)
open MockTheta.FifthOrder.Fifth (H51 H52 G51 G52)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP extJacobiSym)
open MockTheta.ThirdSeventhVectors.Third (addHalfUHP E_chi E_rho E_b E_nu hHat_f hHat_omega)
open MockTheta.ThirdSeventhVectors.Fifth
  (hHat_f0 hHat_f1 hHat_F0 hHat_F1 hHat_phi0 hHat_phi1 hHat_psi0 hHat_psi1 hHat_chi0 hHat_chi1)

namespace MockTheta.SeventeenFunctions

/-! ### Period integral `g*` (weight-`1/2` Laplacian and `Γ(1/2, x)` come from `MockTheta.HarmonicMaass`) -/

/-- Holomorphic reflection `g^c(z) = conj(g(-conj z))` (Definition `7.7.2`). -/
noncomputable def holoConj (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (g (-conj z))

/-- Non-holomorphic period integral `g*(τ) = (i / √2) ∫_{-τ̄}^{i∞} g^c(z) / √(-i(z + τ)) dz`
along the vertical ray `z = -τ̄ + i s`, `s > 0` (Definition `7.7.2`, `p6:eq:gstardef`). -/
noncomputable def periodStar (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (I / (Real.sqrt 2 : ℂ)) *
    verticalRayIntegral (fun z ↦ holoConj g z / sqrtBranch (-I * (z + τ))) (-conj τ)

/-! ### Row 7.7.2: Mock modular of weight `1/2` with shadow `g` (`p6:def:mockmodular`) -/

/-- **Definition 7.7.2** (`p6:def:mockmodular`). A holomorphic function `h : ℍ → ℂ` is mock
modular of weight `1/2` on `Γ ≤ SL(2, ℤ)` with shadow `g : ℂ → ℂ` (holomorphic on `ℍ`) and
multiplier `v : Γ → ℂ` if `g*` converges absolutely on `ℍ` and `ĥ = h + g*` transforms as
`ĥ(γ • τ) = v(γ) √(c τ + d) ĥ(τ)` for all `γ ∈ Γ`, `τ ∈ ℍ`. -/
def IsMockModular (Γ : Subgroup SL(2, ℤ)) (v : Γ → ℂ) (g : ℂ → ℂ) (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h {z : ℂ | 0 < z.im} ∧
  DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
  (∀ τ : ℍ, IntegrableOn (fun s : ℝ ↦
    holoConj g (-conj (τ : ℂ) + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi 0)) ∧
  (∀ (γ : Γ) (τ : ℍ),
    let hHat : ℂ → ℂ := fun w ↦ h w + periodStar g w
    hHat ((γ.1 • τ : ℍ) : ℂ) =
      v γ * sqrtBranch ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) * hHat (τ : ℂ))

/-! ### Row 7.7.5: Bounded additive constants (`p6:lem:addconst`) -/

/-- **Lemma 7.7.5** (`p6:lem:addconst`). Adding a constant `c` to `M` (before multiplying by
`q^γ`) preserves `(R1)`, `(R2)`, and `(R3)` in Definition `7.2.5`, shifting radial limits in
`(R2)` by `c e(γ r)`. -/
theorem RamanujanConditions.addConst {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {q : ℂ | ‖q‖ < 1})
    (γ : ℚ) {δ : ℕ} (hδ : 0 < δ) (c : ℂ) :
    let h : ℍ → ℂ := normalisedH M γ δ c
    let h' : ℍ → ℂ := normalisedH M γ δ 0
    let D : ℍ → ℂ := fun τ ↦ c * ee ((γ : ℂ) * (τ : ℂ))
    (∀ τ : ℍ, (τ : ℂ).im ≤ 1 → ‖D τ‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)) ∧
    (∀ r : ℚ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then D (radialTau r ht) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ r : ℚ, IsExponentialSingularityUHP h r ↔ IsExponentialSingularityUHP h' r) ∧
    (∀ (θ : ℍ → ℂ) (r : ℚ) (L : ℂ),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h' (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C) ↔
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C)) ∧
    (RamanujanConditions M γ δ c ↔ RamanujanConditions M γ δ 0) := by
  intro h h' D
  have hdiff : ∀ τ : ℍ, h τ = h' τ - D τ := fun τ ↦ by
    simp only [h, h', D, normalisedH]; ring
  have hD_bound : ∀ τ : ℍ, (τ : ℂ).im ≤ 1 →
      ‖D τ‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|) := by
    intro τ hτ1
    dsimp only [D]
    rw [norm_mul]
    gcongr
    unfold ee
    rw [Complex.norm_exp]
    have hre : (2 * π * I * ((γ : ℂ) * (τ : ℂ))).re = -2 * π * (γ : ℝ) * (τ : ℂ).im := by
      have hγc : ((γ : ℂ) : ℂ) = ((γ : ℝ) : ℂ) := by norm_cast
      rw [hγc]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
      ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hτpos : 0 < (τ : ℂ).im := τ.im_pos
    have h1 : -((γ : ℝ)) ≤ |(γ : ℝ)| := neg_le_abs _
    have h2 : 2 * π * (τ : ℂ).im * (-(γ : ℝ)) ≤ 2 * π * (τ : ℂ).im * |(γ : ℝ)| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * π * (τ : ℂ).im * |(γ : ℝ)| ≤ 2 * π * 1 * |(γ : ℝ)| := by
      have : 0 ≤ 2 * π * |(γ : ℝ)| := by positivity
      nlinarith
    linarith
  have hD_tendsto : ∀ r : ℚ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then D (radialTau r ht) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ)))) := by
    intro r
    let f : ℝ → ℂ := fun t ↦ c * ee ((γ : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))
    have hcont : Continuous f := by
      dsimp only [f, ee]
      fun_prop
    have hf0 : f 0 = c * ee ((γ : ℂ) * (r : ℂ)) := by simp [f]
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ)))) := by
      rw [← hf0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht, D, radialTau, f]
  have hD_rad_bound : ∀ (r : ℚ) (t : ℝ) (ht : 0 < t), t < 2 * π →
      ‖D (radialTau r ht)‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|) := by
    intro r t ht hlt
    apply hD_bound
    change ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I).im ≤ 1
    simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [div_le_one (by positivity)]
    exact le_of_lt hlt
  have hExp_step : ∀ (u v : ℍ → ℂ) (r : ℚ),
      (∀ (t : ℝ) (ht : 0 < t), t < 2 * π →
        ‖u (radialTau r ht) - v (radialTau r ht)‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)) →
      IsExponentialSingularityUHP u r → IsExponentialSingularityUHP v r := by
    intro u v r hbd ⟨c₀, t₀, hc₀, ht₀, hu⟩
    let K : ℝ := ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)
    let M : ℝ := max 2 K
    have hM2 : 2 ≤ M := le_max_left 2 K
    have hMK : K ≤ M := le_max_right 2 K
    have hMpos : 0 < M := by linarith
    have hlog_pos : 0 < Real.log M + 1 := by
      have : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
      linarith
    let t₁ : ℝ := min t₀ (min (2 * π) (c₀ / (2 * (Real.log M + 1))))
    have ht₁_pos : 0 < t₁ := lt_min ht₀ (lt_min (by positivity) (by positivity))
    refine ⟨c₀ / 2, t₁, by linarith, ht₁_pos, fun t ht hlt ↦ ?_⟩
    have hlt0 : t < t₀ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2π : t < 2 * π := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hltM : t < c₀ / (2 * (Real.log M + 1)) :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hratio : Real.log M < c₀ / (2 * t) := by
      have h1 : 2 * (Real.log M + 1) * t < c₀ := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (Real.log M + 1) by positivity)).mp hltM
        linarith
      have h2 : Real.log M + 1 < c₀ / (2 * t) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hxM : M ≤ Real.exp (c₀ / (2 * t)) := by
      rw [← Real.exp_log hMpos]
      exact Real.exp_le_exp.mpr (le_of_lt hratio)
    have hsq : Real.exp (c₀ / t) = Real.exp (c₀ / (2 * t)) * Real.exp (c₀ / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu_ge : Real.exp (c₀ / t) ≤ ‖u (radialTau r ht)‖ := hu t ht hlt0
    have hsub_le : ‖u (radialTau r ht)‖ - ‖v (radialTau r ht)‖ ≤ K :=
      le_trans (norm_sub_norm_le _ _) (hbd t ht hlt2π)
    have hquad : Real.exp (c₀ / 2 / t) + K ≤ Real.exp (c₀ / t) := by
      rw [show c₀ / 2 / t = c₀ / (2 * t) by ring, hsq]
      nlinarith
    linarith
  have hExp : ∀ r : ℚ, IsExponentialSingularityUHP h r ↔ IsExponentialSingularityUHP h' r := by
    intro r
    refine ⟨hExp_step h h' r (fun t ht hlt ↦ ?_), hExp_step h' h r (fun t ht hlt ↦ ?_)⟩
    · rw [show h (radialTau r ht) - h' (radialTau r ht) = -D (radialTau r ht) by
        rw [hdiff]; ring, norm_neg]
      exact hD_rad_bound r t ht hlt
    · rw [show h' (radialTau r ht) - h (radialTau r ht) = D (radialTau r ht) by
        rw [hdiff]; ring]
      exact hD_rad_bound r t ht hlt
  have hR2_iff : ∀ (θ : ℍ → ℂ) (r : ℚ) (L : ℂ),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h' (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + c * ee ((γ : ℂ) * (r : ℂ)))) := by
    intro θ r L
    constructor
    · intro hL
      refine (hL.add (hD_tendsto r)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dif_pos ht, hdiff]; ring
    · intro hL'
      have := hL'.sub (hD_tendsto r)
      rw [add_sub_cancel_right] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dif_pos ht, hdiff]; ring
  have hBdd_iff : ∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C) ↔
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C) := by
    intro g r
    let K : ℝ := ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)
    constructor
    · rintro ⟨C, t₀, ht₀, hC⟩
      refine ⟨C + K, min t₀ (2 * π), lt_min ht₀ (by positivity), fun t ht hlt ↦ ?_⟩
      have h1 : ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C :=
        hC t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 : ‖D (radialTau r ht)‖ ≤ K :=
        hD_rad_bound r t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      have heq : h' (radialTau r ht) - g (radialTau r ht) =
          (h (radialTau r ht) - g (radialTau r ht)) + D (radialTau r ht) := by
        rw [hdiff]; ring
      rw [heq]
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    · rintro ⟨C, t₀, ht₀, hC⟩
      refine ⟨C + K, min t₀ (2 * π), lt_min ht₀ (by positivity), fun t ht hlt ↦ ?_⟩
      have h1 : ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C :=
        hC t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 : ‖D (radialTau r ht)‖ ≤ K :=
        hD_rad_bound r t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      have heq : h (radialTau r ht) - g (radialTau r ht) =
          (h' (radialTau r ht) - g (radialTau r ht)) - D (radialTau r ht) := by
        rw [hdiff]; ring
      rw [heq]
      exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  refine ⟨hD_bound, hD_tendsto, hExp, hR2_iff, hBdd_iff, ?_⟩
  constructor
  · intro ⟨hR1, hR2, hR3⟩
    refine ⟨?_, ?_, ?_⟩
    · convert hR1 using 1; ext r; simp only [mem_setOf_eq]; rw [hExp r]
    · intro r hr0 hr1
      obtain ⟨k2, θζ, L, hcut, hlim⟩ := hR2 r hr0 hr1
      exact ⟨k2, θζ, L + c * ee ((γ : ℂ) * (r : ℂ)), hcut, (hR2_iff θζ r L).mp hlim⟩
    · intro k2 g hcut hall
      exact hR3 k2 g hcut fun r hr0 hr1 ↦ (hBdd_iff g r).mpr (hall r hr0 hr1)
  · intro ⟨hR1, hR2, hR3⟩
    refine ⟨?_, ?_, ?_⟩
    · convert hR1 using 1; ext r; simp only [mem_setOf_eq]; rw [hExp r]
    · intro r hr0 hr1
      obtain ⟨k2, θζ, L', hcut, hlim⟩ := hR2 r hr0 hr1
      refine ⟨k2, θζ, L' - c * ee ((γ : ℂ) * (r : ℂ)), hcut, (hR2_iff θζ r _).mpr ?_⟩
      rwa [sub_add_cancel]
    · intro k2 g hcut hall
      exact hR3 k2 g hcut fun r hr0 hr1 ↦ (hBdd_iff g r).mp (hall r hr0 hr1)

/-! ### Row 7.7.10: One brick `c R_{a, b}(m τ + r)` (`p6:lem:xiRab`) -/

/-- **Lemma 7.7.10 (1)** (`p6:lem:xiRab`, decay at `i∞`). -/
theorem Rab_scaled_decay {a b m r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hm : 0 < m) (c : ℂ) :
    let aStar : ℝ := min a (1 - a)
    let Ca : ℝ := ∑' n : ℤ, Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2))
    Summable (fun n : ℤ ↦ Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2))) ∧
    ∀ τ : ℍ, 1 ≤ m * (τ : ℂ).im →
      ‖c * Rab a b ((m : ℂ) * (τ : ℂ) + (r : ℂ))‖ ≤
        ‖c‖ * Ca * Real.exp (-π * aStar ^ 2 * m * (τ : ℂ).im) := by
  intro aStar Ca
  have haStar_pos : 0 < aStar := lt_min ha0 (sub_pos.mpr ha1)
  have haStar_le : ∀ n : ℤ, aStar ≤ |(n : ℝ) + a| := fun n ↦ by
    rcases le_or_gt 0 n with h | h
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      exact le_trans (min_le_left _ _) (by linarith)
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_right _ _) (by linarith)
  have hsq_ge : ∀ n : ℤ, aStar ^ 2 ≤ ((n : ℝ) + a) ^ 2 := fun n ↦ by
    have h1 := haStar_le n
    rw [← sq_abs ((n : ℝ) + a)]
    nlinarith
  have hbase_sum : Summable (fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + a) ^ 2)) := by
    have h1 := MockTheta.LerchSums.unaryTheta_summable a 0 (τ := I) (by simp)
    have hge_one : ∀ n : ℤ, aStar * Real.exp (-π * ((n : ℝ) + a) ^ 2) ≤
        ‖MockTheta.LerchSums.unaryThetaTerm a 0 n I‖ := fun n ↦ by
      unfold MockTheta.LerchSums.unaryThetaTerm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * I +
          2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * ((0 : ℝ) : ℂ)).re = -π * ((n : ℝ) + a) ^ 2 := by
        have hsq : (((n : ℝ) + a : ℝ) : ℂ) ^ 2 = ((((n : ℝ) + a) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hsq]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
          mul_zero, mul_one, sub_zero, zero_mul, add_zero]
        ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (haStar_le n) (Real.exp_pos _).le
    have hmul : Summable (fun n : ℤ ↦ aStar * Real.exp (-π * ((n : ℝ) + a) ^ 2)) :=
      h1.of_nonneg_of_le (fun _ ↦ by positivity) hge_one
    simpa [haStar_pos.ne'] using hmul.mul_left aStar⁻¹
  have hCa_sum : Summable (fun n : ℤ ↦ Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2))) := by
    have h1 := hbase_sum.mul_left (Real.exp (π * aStar ^ 2))
    refine h1.congr fun n ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨hCa_sum, fun τ hmy ↦ ?_⟩
  let z : ℂ := (m : ℂ) * (τ : ℂ) + (r : ℂ)
  have hz_im : z.im = m * (τ : ℂ).im := by
    dsimp only [z]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact mul_pos hm τ.im_pos
  have hterm_le : ∀ n : ℤ,
      ‖MockTheta.LerchSums.RabTerm a b n z‖ ≤
        Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2)) *
          Real.exp (-π * aStar ^ 2 * m * (τ : ℂ).im) := fun n ↦ by
    unfold MockTheta.LerchSums.RabTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
    have hsign : |Real.sign ((n : ℝ) + a)| ≤ 1 := by
      rcases lt_trichotomy ((n : ℝ) + a) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have hx_nn : 0 ≤ 2 * ((n : ℝ) + a) ^ 2 * z.im := by positivity
    have hbeta_nn : 0 ≤ MockTheta.LerchSums.betaFn (2 * ((n : ℝ) + a) ^ 2 * z.im) :=
      MockTheta.LerchSums.betaFn_nonneg hx_nn
    have hbeta_le : |MockTheta.LerchSums.betaFn (2 * ((n : ℝ) + a) ^ 2 * z.im)| ≤
        Real.exp (-π * (2 * ((n : ℝ) + a) ^ 2 * z.im)) := by
      rw [abs_of_nonneg hbeta_nn]
      exact MockTheta.LerchSums.betaFn_le_exp hx_nn
    have hre : (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * z -
        2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * (b : ℂ)).re = π * ((n : ℝ) + a) ^ 2 * z.im := by
      have hsq : (((n : ℝ) + a : ℝ) : ℂ) ^ 2 = ((((n : ℝ) + a) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
      ring
    rw [hre, ← Real.exp_add]
    calc |Real.sign ((n : ℝ) + a)| * |MockTheta.LerchSums.betaFn (2 * ((n : ℝ) + a) ^ 2 * z.im)| *
          Real.exp (π * ((n : ℝ) + a) ^ 2 * z.im)
        ≤ 1 * Real.exp (-π * (2 * ((n : ℝ) + a) ^ 2 * z.im)) *
          Real.exp (π * ((n : ℝ) + a) ^ 2 * z.im) := by
            gcongr
      _ = Real.exp (-π * ((n : ℝ) + a) ^ 2 * z.im) := by
            rw [one_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2) + -π * aStar ^ 2 * m * (τ : ℂ).im) := by
            apply Real.exp_le_exp.mpr
            rw [hz_im]
            have hdiff : 0 ≤ ((n : ℝ) + a) ^ 2 - aStar ^ 2 := sub_nonneg.mpr (hsq_ge n)
            have h1 : 0 ≤ π * (((n : ℝ) + a) ^ 2 - aStar ^ 2) * (m * (τ : ℂ).im - 1) :=
              mul_nonneg (mul_nonneg Real.pi_pos.le hdiff) (sub_nonneg.mpr hmy)
            linarith
  have hRab_sum := MockTheta.LerchSums.Rab_summable a b hz_pos
  have hRab_le : ‖Rab a b z‖ ≤ Ca * Real.exp (-π * aStar ^ 2 * m * (τ : ℂ).im) := by
    calc ‖Rab a b z‖
        ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.RabTerm a b n z‖ := norm_tsum_le_tsum_norm hRab_sum
      _ ≤ ∑' n : ℤ, Real.exp (-π * (((n : ℝ) + a) ^ 2 - aStar ^ 2)) *
            Real.exp (-π * aStar ^ 2 * m * (τ : ℂ).im) :=
          hRab_sum.tsum_le_tsum hterm_le (hCa_sum.mul_right _)
      _ = Ca * Real.exp (-π * aStar ^ 2 * m * (τ : ℂ).im) := by
          rw [tsum_mul_right]
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hRab_le (norm_nonneg c)

/-- **Lemma 7.7.10 (2)–(3)** (`p6:lem:xiRab`, `ξ_{1/2}` and period integral).
For `R(τ) = c R_{a, b}(m τ + r)` and `θ(τ) = -√(2m) c̄ g_{a, b}(m τ + r)`,
`R` is `C^∞` on `ℍ`, `ξ_{1/2} R = θ`, and `R = θ*`. -/
theorem Rab_scaled_xi {a b m r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hm : 0 < m) (c : ℂ) :
    let Rfn : ℂ → ℂ := fun τ ↦ c * Rab a b ((m : ℂ) * τ + (r : ℂ))
    let th : ℂ → ℂ := fun τ ↦ -((Real.sqrt (2 * m) : ℝ) : ℂ) * conj c *
      unaryTheta a b ((m : ℂ) * τ + (r : ℂ))
    ContDiffOn ℝ ∞ Rfn {z : ℂ | 0 < z.im} ∧
    DifferentiableOn ℂ th {z : ℂ | 0 < z.im} ∧
    (∀ τ : ℍ, xiHalf Rfn (τ : ℂ) = th (τ : ℂ)) ∧
    (∀ τ : ℍ, Rfn (τ : ℂ) = periodStar th (τ : ℂ)) := by
  intro Rfn th
  let φ : ℂ → ℂ := fun z ↦ (m : ℂ) * z + (r : ℂ)
  have hφ_maps : MapsTo φ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
    change 0 < ((m : ℂ) * z + (r : ℂ)).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_pos hm hz
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hR_cd : ContDiffOn ℝ ∞ Rfn {z : ℂ | 0 < z.im} := by
    have hRab_cd := (MockTheta.LerchSums.Rab_casimir_eigen ⟨ha0, ha1⟩ b).1
    exact contDiffOn_const.mul (hRab_cd.comp hφ_cd.contDiffOn hφ_maps)
  have hth_diff : DifferentiableOn ℂ th {z : ℂ | 0 < z.im} := by
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const _).mul differentiable_id |>.add (differentiable_const _)
    exact (differentiableOn_const _).mul
      ((MockTheta.LerchSums.unaryTheta_differentiableOn a b).comp hφ_diff.differentiableOn hφ_maps)
  have hconj_g : ∀ (β : ℝ) (z : ℂ),
      conj (unaryTheta a β (-conj z)) = unaryTheta a (-β) z := fun β z ↦ by
    unfold unaryTheta
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    unfold MockTheta.LerchSums.unaryThetaTerm
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, map_neg, starRingEnd_self_apply]
    push_cast; ring
  have hxi : ∀ τ : ℍ, xiHalf Rfn (τ : ℂ) = th (τ : ℂ) := by
    intro τ
    have hRab_cd := (MockTheta.LerchSums.Rab_casimir_eigen ⟨ha0, ha1⟩ b).1
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hRab_diffAt : DifferentiableAt ℝ (Rab a b) (φ (τ : ℂ)) :=
      (hRab_cd.contDiffAt (hopen.mem_nhds (hφ_maps τ.im_pos))).differentiableAt (by simp)
    have hφ_hd : HasFDerivAt φ ((m : ℝ) • ContinuousLinearMap.id ℝ ℂ) (τ : ℂ) := by
      have h1 : HasFDerivAt (fun z : ℂ ↦ (m : ℝ) • z) ((m : ℝ) • ContinuousLinearMap.id ℝ ℂ) (τ : ℂ) :=
        (hasFDerivAt_id (τ : ℂ)).const_smul m
      have h2 : HasFDerivAt (fun z : ℂ ↦ (m : ℝ) • z + (r : ℂ))
          ((m : ℝ) • ContinuousLinearMap.id ℝ ℂ) (τ : ℂ) := h1.add_const (r : ℂ)
      have hfn : (fun z : ℂ ↦ (m : ℝ) • z + (r : ℂ)) = φ := by
        funext z; simp [φ, Complex.real_smul]
      rwa [hfn] at h2
    have hcomp_hd : HasFDerivAt (fun z ↦ Rab a b (φ z))
        ((fderiv ℝ (Rab a b) (φ (τ : ℂ))).comp ((m : ℝ) • ContinuousLinearMap.id ℝ ℂ)) (τ : ℂ) :=
      hRab_diffAt.hasFDerivAt.comp (τ : ℂ) hφ_hd
    have hR_hd : HasFDerivAt Rfn
        (c • ((fderiv ℝ (Rab a b) (φ (τ : ℂ))).comp ((m : ℝ) • ContinuousLinearMap.id ℝ ℂ))) (τ : ℂ) :=
      hcomp_hd.const_mul c
    have hfderiv_apply : ∀ v : ℂ, fderiv ℝ Rfn (τ : ℂ) v = c * (m : ℂ) * fderiv ℝ (Rab a b) (φ (τ : ℂ)) v := by
      intro v
      rw [hR_hd.fderiv]
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      simp only [Complex.real_smul]
      ring
    have hwbar : wirtingerUBar Rfn (τ : ℂ) = c * (m : ℂ) * wirtingerUBar (Rab a b) (φ (τ : ℂ)) := by
      unfold wirtingerUBar
      rw [hfderiv_apply 1, hfderiv_apply I]; ring
    unfold xiHalf
    rw [hwbar, MockTheta.LerchSums.wirtingerUBar_Rab ⟨ha0, ha1⟩ b (hφ_maps τ.im_pos)]
    have him : (φ (τ : ℂ)).im = m * (τ : ℂ).im := by
      simp [φ, Complex.add_im, Complex.mul_im]
    rw [him]
    simp only [map_mul, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have hcg : conj (unaryTheta a (-b) (-conj (φ (τ : ℂ)))) = unaryTheta a b (φ (τ : ℂ)) := by
      simpa using hconj_g (-b) (φ (τ : ℂ))
    rw [hcg]
    dsimp only [th, φ]
    have hsq_split : Real.sqrt (2 * (m * (τ : ℂ).im)) =
        Real.sqrt (2 * m) * Real.sqrt (τ : ℂ).im := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h2m_sq : ((Real.sqrt (2 * m) : ℝ) : ℂ) ^ 2 = 2 * (m : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    have hy_ne : ((Real.sqrt (τ : ℂ).im : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr τ.im_pos).ne'
    have h2m_ne : ((Real.sqrt (2 * m) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsq_split, Complex.ofReal_mul]
    field_simp [hy_ne, h2m_ne]
    ring_nf
    rw [mul_comm m 2]
    simp only [I_sq, h2m_sq]
    ring
  have hper : ∀ τ : ℍ, Rfn (τ : ℂ) = periodStar th (τ : ℂ) := by
    intro τ
    dsimp only [Rfn, periodStar]
    rw [MockTheta.LerchSums.Rab_eq_periodIntegral ⟨ha0, ha1⟩ b (hφ_maps τ.im_pos)]
    unfold verticalRayIntegral
    -- Substitute `t = m * s` in the integral on `Ioi 0`
    have hcomp :
        (∫ t in Ioi (0 : ℝ),
          unaryTheta a (-b) (-conj (φ (τ : ℂ)) + (t : ℂ) * I) /
            sqrtBranch (-I * (-conj (φ (τ : ℂ)) + (t : ℂ) * I + φ (τ : ℂ)))) =
        (m : ℂ) * ∫ s in Ioi (0 : ℝ),
          unaryTheta a (-b) (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I) /
            sqrtBranch (-I * (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I + φ (τ : ℂ))) := by
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ unaryTheta a (-b) (-conj (φ (τ : ℂ)) + (t : ℂ) * I) /
          sqrtBranch (-I * (-conj (φ (τ : ℂ)) + (t : ℂ) * I + φ (τ : ℂ)))) 0 hm
      simp only [mul_zero] at h1
      have h2 := congrArg ((m : ℂ) * ·) h1
      simp only [Complex.real_smul, Complex.ofReal_inv] at h2
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_mul] at h2
      exact h2.symm
    rw [hcomp]
    have hint_eq :
        (∫ s in Ioi (0 : ℝ),
          holoConj th (-conj (τ : ℂ) + (s : ℂ) * I) /
            sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) =
        (-((Real.sqrt (2 * m) : ℝ) : ℂ) * c * ((Real.sqrt m : ℝ) : ℂ)) *
          ∫ s in Ioi (0 : ℝ),
            unaryTheta a (-b) (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I) /
              sqrtBranch (-I * (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I + φ (τ : ℂ))) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs' : 0 < s := hs
      have harg_z : (m : ℂ) * (-conj (-conj (τ : ℂ) + (s : ℂ) * I)) + (r : ℂ) =
          -conj (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I) := by
        simp only [φ, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
          starRingEnd_self_apply]
        push_cast; ring
      have hhc : holoConj th (-conj (τ : ℂ) + (s : ℂ) * I) =
          -((Real.sqrt (2 * m) : ℝ) : ℂ) * c *
            unaryTheta a (-b) (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I) := by
        unfold holoConj
        dsimp only [th]
        rw [harg_z, map_mul, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply,
          hconj_g b]
      have hτim : 0 < (τ : ℂ).im := τ.im_pos
      have hpos1 : 0 < 2 * (τ : ℂ).im + s := by linarith
      have hden1 : -I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)) = ((2 * (τ : ℂ).im + s : ℝ) : ℂ) := by
        have hsub := Complex.sub_conj (τ : ℂ)
        push_cast at hsub ⊢
        linear_combination (-I) * hsub - (2 * ((τ : ℂ).im : ℂ) + (s : ℂ)) * I_sq
      have hden2 : -I * (-conj (φ (τ : ℂ)) + ((m * s : ℝ) : ℂ) * I + φ (τ : ℂ)) =
          ((m * (2 * (τ : ℂ).im + s) : ℝ) : ℂ) := by
        have hsub := Complex.sub_conj (φ (τ : ℂ))
        have him : (φ (τ : ℂ)).im = m * (τ : ℂ).im := by simp [φ, Complex.add_im, Complex.mul_im]
        rw [him] at hsub
        push_cast at hsub ⊢
        linear_combination (-I) * hsub - ((m : ℂ) * (2 * ((τ : ℂ).im : ℂ) + (s : ℂ))) * I_sq
      have hsq_posReal : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := fun x hx ↦ by
        apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
        · simp [Real.sqrt_pos.mpr hx]
        · rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
      have hden2_sq : ((Real.sqrt (m * (2 * (τ : ℂ).im + s)) : ℝ) : ℂ) =
          ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt (2 * (τ : ℂ).im + s) : ℝ) : ℂ) := by
        rw [Real.sqrt_mul hm.le, Complex.ofReal_mul]
      rw [hhc, hden1, hden2, hsq_posReal _ hpos1, hsq_posReal _ (mul_pos hm hpos1), hden2_sq]
      have hsm_ne : ((Real.sqrt m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hm).ne'
      have hsx_ne : ((Real.sqrt (2 * (τ : ℂ).im + s) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos1).ne'
      field_simp [hsm_ne, hsx_ne]
    rw [hint_eq]
    have hsq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
    have h2m : ((Real.sqrt (2 * m) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    have hm_sq : ((Real.sqrt m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm.le]
    rw [h2m]
    field_simp [hsq2_ne]
    ring_nf
    simp only [I_sq, hm_sq]
    ring
  exact ⟨hR_cd, hth_diff, hxi, hper⟩

/-- **Lemma 7.7.10 (4)** (`p6:lem:xiRab`, radial limits at rationals). -/
theorem Rab_scaled_radial {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {m r : ℚ} (hm : 0 < m) (c : ℂ) (x₀ : ℚ) :
    (∃ L : ℂ, Tendsto (fun t : ℝ ↦
      c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))‖ ≤ B) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have harg : ∀ t : ℝ,
      (m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ) =
        (((m * x₀ + r : ℚ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I) := fun t ↦ by
    push_cast; ring
  have hmul_tend : Tendsto (fun t : ℝ ↦ (m : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ ↦ (m : ℝ) * t) (𝓝 (0 : ℝ)) (𝓝 ((m : ℝ) * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hmR ht
  obtain ⟨L₀, hL₀⟩ := MockTheta.LerchSums.Rab_tendsto_at_cusp ⟨ha0, ha1⟩ b (m * x₀ + r)
  have hlim : Tendsto (fun t : ℝ ↦ c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c * L₀)) := by
    have h1 := (hL₀.comp hmul_tend).const_mul c
    refine h1.congr fun t ↦ ?_
    simp only [Function.comp_apply, harg t]
  refine ⟨⟨c * L₀, hlim⟩, ?_⟩
  -- Boundedness on `(0, 1]`: near `0` from `hlim`, on `[δ, 1]` from compactness + continuity
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))‖ ≤ ‖c * L₀‖ + 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds (c * L₀) one_pos)] with t ht
    rw [dist_eq_norm] at ht
    have htri := norm_sub_norm_le (c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))) (c * L₀)
    linarith
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let δ' : ℝ := min (δ / 2) 1
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) one_pos
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ‖c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))‖) (Icc δ' 1) := by
    have hRab_cont := (MockTheta.LerchSums.Rab_casimir_eigen ⟨ha0, ha1⟩ b).1.continuousOn
    have hpath_cont : Continuous (fun t : ℝ ↦ (m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ)) := by
      fun_prop
    have hmaps : MapsTo (fun t : ℝ ↦ (m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ))
        (Icc δ' 1) {z : ℂ | 0 < z.im} := fun t ht ↦ by
      change 0 < ((m : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (r : ℂ)).im
      rw [harg t]
      simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact mul_pos hmR (lt_of_lt_of_le hδ'_pos ht.1)
    exact (continuous_norm.comp_continuousOn
      (continuousOn_const.mul (hRab_cont.comp hpath_cont.continuousOn hmaps)))
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδ'_le1) hcont
  refine ⟨max (‖c * L₀‖ + 1)
      ‖c * Rab a b ((m : ℂ) * ((x₀ : ℂ) + (t_max : ℂ) * I) + (r : ℂ))‖, fun t ht0 ht1 ↦ ?_⟩
  rcases lt_or_ge t δ' with hlt | hge
  · refine le_trans ?_ (le_max_left _ _)
    have hdist : dist t (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith [min_le_left (δ / 2) 1]
    exact hδ_bd hdist ht0
  · exact le_trans (ht_max ⟨hge, ht1⟩) (le_max_right _ _)

/-! ### Row 7.7.11: Unary thetas on disjoint supports (`p6:lem:unaryindep`) -/

/-- **Lemma 7.7.11** (`p6:lem:unaryindep`). Unary theta functions `g_{a_i, b_i}(m τ)` whose
characteristics satisfy `2 a_i ∉ ℤ` and `a_i ± a_j ∉ ℤ` (`i ≠ j`) are `ℂ`-linearly independent
on `ℍ`, and each is not identically zero. -/
theorem unaryTheta_linearIndependent {s : ℕ} {m : ℝ} (hm : 0 < m)
    (a b : Fin s → ℝ)
    (ha2 : ∀ i : Fin s, ∀ k : ℤ, 2 * a i ≠ (k : ℝ))
    (ha_pm : ∀ i j : Fin s, i ≠ j →
      (∀ k : ℤ, a i + a j ≠ (k : ℝ)) ∧ (∀ k : ℤ, a i - a j ≠ (k : ℝ))) :
    LinearIndependent ℂ (fun i : Fin s ↦ fun τ : ℍ ↦ unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))) ∧
    ∀ i : Fin s, ∃ τ : ℍ, unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)) ≠ 0 := by
  classical
  -- For each `i`, pick the unique `n₀ i : ℤ` with `|n₀ i + a i| < 1/2` (minimizing `|n + a i|`)
  let n0 : Fin s → ℤ := fun i ↦ -⌊a i + 1 / 2⌋
  have hdist_lt : ∀ i : Fin s, |(n0 i : ℝ) + a i| < 1 / 2 := by
    intro i
    dsimp only [n0]
    have hfl1 : (⌊a i + 1 / 2⌋ : ℝ) ≤ a i + 1 / 2 := Int.floor_le _
    have hfl2 : a i + 1 / 2 < (⌊a i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hne : (-(⌊a i + 1 / 2⌋ : ℝ)) + a i ≠ -(1 / 2 : ℝ) := by
      intro h
      apply ha2 i (2 * ⌊a i + 1 / 2⌋ - 1)
      push_cast; linarith
    rw [Int.cast_neg, abs_lt]
    constructor <;> [exact lt_of_le_of_ne (by linarith) hne.symm; linarith]
  have hdist_pos : ∀ i : Fin s, 0 < |(n0 i : ℝ) + a i| := by
    intro i
    rw [abs_pos]
    intro h
    apply ha2 i (-2 * n0 i)
    push_cast; linarith
  have hmin_self : ∀ (i : Fin s) (n : ℤ), n ≠ n0 i →
      ((n0 i : ℝ) + a i) ^ 2 < ((n : ℝ) + a i) ^ 2 := by
    intro i n hn
    have hlt := hdist_lt i
    have habs_lt : |(n0 i : ℝ) + a i| < |(n : ℝ) + a i| := by
      have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (n0 i : ℝ)| := by
        have hneZ : n - n0 i ≠ 0 := sub_ne_zero.mpr hn
        have h1 : (1 : ℤ) ≤ |n - n0 i| := Int.one_le_abs hneZ
        exact_mod_cast h1
      have htri : |(n : ℝ) - (n0 i : ℝ)| ≤ |(n : ℝ) + a i| + |(n0 i : ℝ) + a i| := by
        have heq : (n : ℝ) - (n0 i : ℝ) = ((n : ℝ) + a i) - ((n0 i : ℝ) + a i) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    exact sq_lt_sq.mpr habs_lt
  have hmin_other : ∀ (i j : Fin s) (n : ℤ), i ≠ j →
      ((n0 i : ℝ) + a i) ^ 2 ≠ ((n : ℝ) + a j) ^ 2 := by
    intro i j n hij heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact (ha_pm i j hij).2 (n - n0 i) (by push_cast; linarith)
    · exact (ha_pm i j hij).1 (-(n + n0 i)) (by push_cast; linarith)
  -- Norm of `unaryThetaTerm` at `m * (y * I)`
  have hnorm_term : ∀ (α β : ℝ) (n : ℤ) (y : ℝ),
      ‖MockTheta.LerchSums.unaryThetaTerm α β n ((m : ℂ) * ((y : ℂ) * I))‖ =
        |(n : ℝ) + α| * Real.exp (-π * m * ((n : ℝ) + α) ^ 2 * y) := by
    intro α β n y
    unfold MockTheta.LerchSums.unaryThetaTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    have hsq : (((n : ℝ) + α : ℝ) : ℂ) ^ 2 = ((((n : ℝ) + α) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
    ring
  -- Tail of `unaryTheta` decays faster than `exp (-π m δ² y)` whenever `∀ n ∈ S, δ² + gap ≤ (n + α)²`
  have htail_bound : ∀ (α β δ gap : ℝ) (hgap : 0 < gap),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ), 1 ≤ y →
        ∀ (p : ℤ → Prop) [DecidablePred p],
          (∀ n : ℤ, p n → δ ^ 2 + gap ≤ ((n : ℝ) + α) ^ 2) →
          ∑' n : ℤ, (if p n then ‖MockTheta.LerchSums.unaryThetaTerm α β n ((m : ℂ) * ((y : ℂ) * I))‖
              else 0) ≤
            C * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
    intro α β δ gap hgap
    have hbase_sum : Summable (fun n : ℤ ↦
        |(n : ℝ) + α| * Real.exp (-π * m * (((n : ℝ) + α) ^ 2) / 2)) := by
      have h1 := MockTheta.LerchSums.unaryTheta_summable α β (τ := (m / 2 : ℂ) * I)
        (by simp [hm])
      refine h1.congr fun n ↦ ?_
      have h2 := hnorm_term α β n (1 / 2)
      have harg : (m : ℂ) * (((1 / 2 : ℝ) : ℂ) * I) = (m / 2 : ℂ) * I := by push_cast; ring
      rw [harg] at h2
      rw [h2]; congr 2; ring
    let C : ℝ := (∑' n : ℤ, |(n : ℝ) + α| * Real.exp (-π * m * (((n : ℝ) + α) ^ 2) / 2)) *
      Real.exp (π * m * (δ ^ 2 + gap / 2))
    refine ⟨C, mul_nonneg (tsum_nonneg fun n ↦ by positivity) (Real.exp_pos _).le, ?_⟩
    intro y hy p _ hp
    have hpt : ∀ n : ℤ,
        (if p n then ‖MockTheta.LerchSums.unaryThetaTerm α β n ((m : ℂ) * ((y : ℂ) * I))‖ else 0) ≤
          (|(n : ℝ) + α| * Real.exp (-π * m * (((n : ℝ) + α) ^ 2) / 2)) *
            (Real.exp (π * m * (δ ^ 2 + gap / 2)) * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y)) := by
      intro n
      split_ifs with hn
      · rw [hnorm_term, ← Real.exp_add]
        rw [show |(n : ℝ) + α| * Real.exp (-π * m * ((n : ℝ) + α) ^ 2 / 2) *
            Real.exp (π * m * (δ ^ 2 + gap / 2) + -π * m * (δ ^ 2 + gap / 2) * y) =
            |(n : ℝ) + α| * (Real.exp (-π * m * ((n : ℝ) + α) ^ 2 / 2) *
              Real.exp (π * m * (δ ^ 2 + gap / 2) + -π * m * (δ ^ 2 + gap / 2) * y)) by ring,
          ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        have hsq := hp n hn
        have hpi : 0 < π * m := mul_pos Real.pi_pos hm
        have h1 : (δ ^ 2 + gap / 2) * (y - 1) ≤ ((n : ℝ) + α) ^ 2 * (y - 1 / 2) := by
          have : (δ ^ 2 + gap / 2) ≤ ((n : ℝ) + α) ^ 2 := by linarith
          nlinarith [sq_nonneg ((n : ℝ) + α)]
        nlinarith
      · positivity
    have hsum_lhs : Summable (fun n : ℤ ↦
        if p n then ‖MockTheta.LerchSums.unaryThetaTerm α β n ((m : ℂ) * ((y : ℂ) * I))‖ else 0) :=
      (hbase_sum.mul_right _).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hpt
    calc ∑' n : ℤ, (if p n then
            ‖MockTheta.LerchSums.unaryThetaTerm α β n ((m : ℂ) * ((y : ℂ) * I))‖ else 0)
        ≤ ∑' n : ℤ, (|(n : ℝ) + α| * Real.exp (-π * m * (((n : ℝ) + α) ^ 2) / 2)) *
            (Real.exp (π * m * (δ ^ 2 + gap / 2)) * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y)) :=
          hsum_lhs.tsum_le_tsum hpt (hbase_sum.mul_right _)
      _ = C * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
          rw [tsum_mul_right]; dsimp only [C]; ring
  -- Main claim: any non-zero linear combination is non-zero at some `τ = i y`
  have hmain : ∀ (c : Fin s → ℂ), (∃ i, c i ≠ 0) →
      ∃ τ : ℍ, (∑ i : Fin s, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))) ≠ 0 := by
    intro c hc
    let S : Finset (Fin s) := Finset.univ.filter (fun i ↦ c i ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hc
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀S, hi₀_min⟩ :=
      Finset.exists_min_image S (fun i ↦ ((n0 i : ℝ) + a i) ^ 2) hS
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    let δ : ℝ := (n0 i₀ : ℝ) + a i₀
    have hδ_ne : δ ≠ 0 := abs_pos.mp (hdist_pos i₀)
    -- Uniform positive gap for every `(i, n) ≠ (i₀, n0 i₀)` with `i ∈ S`
    have hgap_each : ∀ i : Fin s, ∃ g : ℝ, i ∈ S → 0 < g ∧
        ∀ n : ℤ, (i ≠ i₀ ∨ n ≠ n0 i₀) → δ ^ 2 + g ≤ ((n : ℝ) + a i) ^ 2 := by
      intro i
      by_cases hiS : i ∈ S
      · by_cases hii : i = i₀
        · subst i
          let g : ℝ := min ((((n0 i₀ - 1 : ℤ) : ℝ) + a i₀) ^ 2)
              ((((n0 i₀ + 1 : ℤ) : ℝ) + a i₀) ^ 2) - δ ^ 2
          have hg_pos : 0 < g := by
            dsimp only [g, δ]
            have h1 := hmin_self i₀ (n0 i₀ - 1) (by omega)
            have h2 := hmin_self i₀ (n0 i₀ + 1) (by omega)
            exact sub_pos.mpr (lt_min h1 h2)
          refine ⟨g, fun _ ↦ ⟨hg_pos, fun n hn ↦ ?_⟩⟩
          have hne : n ≠ n0 i₀ := hn.resolve_left (not_not.mpr rfl)
          have hlt := hdist_lt i₀
          dsimp only [g, δ]
          rcases lt_or_gt_of_ne hne with h | h
          · have hle : (n : ℝ) ≤ (n0 i₀ - 1 : ℤ) := by exact_mod_cast (show n ≤ n0 i₀ - 1 by omega)
            have hneg : ((n0 i₀ - 1 : ℤ) : ℝ) + a i₀ < 0 := by
              push_cast; rw [abs_lt] at hlt; linarith
            have hsq : (((n0 i₀ - 1 : ℤ) : ℝ) + a i₀) ^ 2 ≤ ((n : ℝ) + a i₀) ^ 2 := by nlinarith
            have := min_le_left ((((n0 i₀ - 1 : ℤ) : ℝ) + a i₀) ^ 2)
              ((((n0 i₀ + 1 : ℤ) : ℝ) + a i₀) ^ 2)
            linarith
          · have hge : ((n0 i₀ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (show n0 i₀ + 1 ≤ n by omega)
            have hpos' : 0 < ((n0 i₀ + 1 : ℤ) : ℝ) + a i₀ := by
              push_cast; rw [abs_lt] at hlt; linarith
            have hsq : (((n0 i₀ + 1 : ℤ) : ℝ) + a i₀) ^ 2 ≤ ((n : ℝ) + a i₀) ^ 2 := by nlinarith
            have := min_le_right ((((n0 i₀ - 1 : ℤ) : ℝ) + a i₀) ^ 2)
              ((((n0 i₀ + 1 : ℤ) : ℝ) + a i₀) ^ 2)
            linarith
        · have hle := hi₀_min i hiS
          have hne_sq := hmin_other i₀ i (n0 i) (Ne.symm hii)
          have hlt_sq : δ ^ 2 < ((n0 i : ℝ) + a i) ^ 2 := lt_of_le_of_ne hle hne_sq
          refine ⟨((n0 i : ℝ) + a i) ^ 2 - δ ^ 2, fun _ ↦ ⟨sub_pos.mpr hlt_sq, fun n _ ↦ ?_⟩⟩
          by_cases hnn : n = n0 i
          · subst hnn; linarith
          · linarith [hmin_self i n hnn]
      · exact ⟨1, fun h ↦ absurd h hiS⟩
    choose g hg using hgap_each
    -- Take uniform `gap > 0` across `S`
    let gap : ℝ := (S.image g).min' (hS.image g)
    have hgap_pos : 0 < gap := by
      have hmem := Finset.min'_mem (S.image g) (hS.image g)
      obtain ⟨i, hiS, hgi_eq⟩ := Finset.mem_image.mp hmem
      change 0 < (S.image g).min' (hS.image g)
      rw [← hgi_eq]
      exact (hg i hiS).1
    have hgap_le : ∀ i ∈ S, gap ≤ g i := fun i hiS ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem g hiS)
    -- Bound each tail
    choose Ci hCi_nn hCi_bd using fun i : Fin s ↦ htail_bound (a i) (b i) δ gap hgap_pos
    let Ctot : ℝ := ∑ i ∈ S, ‖c i‖ * Ci i
    let L₀ : ℝ := ‖c i₀‖ * |δ|
    have hL₀_pos : 0 < L₀ := mul_pos (norm_pos_iff.mpr hci₀) (abs_pos.mpr hδ_ne)
    -- Pick `y ≥ 1` large enough that `Ctot * exp (-π m (gap / 2) y) < L₀`
    have hlim : Tendsto (fun y : ℝ ↦ Ctot * Real.exp (-π * m * (gap / 2) * y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ -(π * m * (gap / 2)) * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_id
      have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-π * m * (gap / 2) * y)) atTop (𝓝 0) := by
        convert Real.tendsto_exp_atBot.comp h1 using 1
        ext y; simp only [Function.comp_apply]; congr 1; ring
      simpa using h2.const_mul Ctot
    obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hL₀_pos))
    let y : ℝ := max 1 y₁
    have hy1 : 1 ≤ y := le_max_left _ _
    have hy_ge : y₁ ≤ y := le_max_right _ _
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    let τ : ℍ := ⟨(y : ℂ) * I, by simp [hy_pos]⟩
    refine ⟨τ, ?_⟩
    -- Separate the leading term `(i₀, n0 i₀)` from the rest
    have hlead_norm : ‖c i₀ * MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀)
        ((m : ℂ) * (τ : ℂ))‖ = L₀ * Real.exp (-π * m * δ ^ 2 * y) := by
      rw [norm_mul, show (τ : ℂ) = (y : ℂ) * I from rfl, hnorm_term]
      dsimp only [L₀, δ]; ring
    have hsum_split : ∑ i : Fin s, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)) =
        c i₀ * MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀) ((m : ℂ) * (τ : ℂ)) +
        (c i₀ * (∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) +
          ∑ i ∈ S.erase i₀, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))) := by
      have hS_eq : ∑ i : Fin s, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)) =
          ∑ i ∈ S, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiS ↦ ?_
        have hc0 : c i = 0 := by
          by_contra h; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [hc0, zero_mul]
      rw [hS_eq, ← Finset.add_sum_erase _ _ hi₀S]
      have htsum_i₀ : unaryTheta (a i₀) (b i₀) ((m : ℂ) * (τ : ℂ)) =
          MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀) ((m : ℂ) * (τ : ℂ)) +
          ∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0 := by
        unfold unaryTheta
        have hsumm := MockTheta.LerchSums.unaryTheta_summable (a i₀) (b i₀)
          (τ := (m : ℂ) * (τ : ℂ)) (by simp [τ, mul_pos hm hy_pos])
        have hsing : (∑' n : ℤ, if n = n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) =
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀) ((m : ℂ) * (τ : ℂ)) := by
          rw [tsum_ite_eq]
        rw [← hsing]
        have hs1 : Summable (fun n : ℤ ↦ if n = n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) :=
          summable_of_ne_finset_zero (s := {n0 i₀}) fun n hn ↦ by
            rw [Finset.mem_singleton] at hn; simp [hn]
        have hs2 : Summable (fun n : ℤ ↦ if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) :=
          hsumm.of_norm_bounded fun n ↦ by split_ifs <;> simp
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n = n0 i₀ <;> simp [hn]
      rw [htsum_i₀]; ring
    -- Bound the remainder norm by `Ctot * exp (-π m (δ^2 + gap/2) y)`
    have hrem_bd : ‖c i₀ * (∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) +
          ∑ i ∈ S.erase i₀, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖ ≤
        Ctot * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
      have hbi₀ : ‖∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0‖ ≤
          Ci i₀ * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
        have hsumm := MockTheta.LerchSums.unaryTheta_summable (a i₀) (b i₀)
          (τ := (m : ℂ) * (τ : ℂ)) (by simp [τ, mul_pos hm hy_pos])
        have hsn : Summable (fun n : ℤ ↦ ‖if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0‖) :=
          hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun n ↦ by split_ifs <;> simp)
        calc ‖∑' n : ℤ, if n ≠ n0 i₀ then
                MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0‖
            ≤ ∑' n : ℤ, ‖if n ≠ n0 i₀ then
                MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0‖ :=
              norm_tsum_le_tsum_norm hsn
          _ = ∑' n : ℤ, if n ≠ n0 i₀ then
                ‖MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * ((y : ℂ) * I))‖ else 0 := by
              refine tsum_congr fun n ↦ ?_; split_ifs <;> simp [τ]
          _ ≤ Ci i₀ * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
              refine hCi_bd i₀ y hy1 (fun n ↦ n ≠ n0 i₀) fun n hn ↦ ?_
              linarith [(hg i₀ hi₀S).2 n (Or.inr hn), hgap_le i₀ hi₀S]
      have hbi : ∀ i ∈ S.erase i₀,
          ‖unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖ ≤
            Ci i * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
        intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hii : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hsumm := MockTheta.LerchSums.unaryTheta_summable (a i) (b i)
          (τ := (m : ℂ) * (τ : ℂ)) (by simp [τ, mul_pos hm hy_pos])
        calc ‖unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖
            ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.unaryThetaTerm (a i) (b i) n ((m : ℂ) * (τ : ℂ))‖ :=
              norm_tsum_le_tsum_norm hsumm
          _ = ∑' n : ℤ, if True then
                ‖MockTheta.LerchSums.unaryThetaTerm (a i) (b i) n ((m : ℂ) * ((y : ℂ) * I))‖ else 0 := by
              simp [τ]
          _ ≤ Ci i * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
              refine hCi_bd i y hy1 (fun _ ↦ True) fun n _ ↦ ?_
              linarith [(hg i hiS).2 n (Or.inl hii), hgap_le i hiS]
      calc ‖c i₀ * (∑' n : ℤ, if n ≠ n0 i₀ then
              MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) +
            ∑ i ∈ S.erase i₀, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖
          ≤ ‖c i₀‖ * ‖∑' n : ℤ, if n ≠ n0 i₀ then
              MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0‖ +
            ∑ i ∈ S.erase i₀, ‖c i‖ * ‖unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖ := by
              refine le_trans (norm_add_le _ _) (add_le_add (by rw [norm_mul]) ?_)
              simpa [norm_mul] using norm_sum_le (S.erase i₀)
                (fun i ↦ c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)))
        _ ≤ ‖c i₀‖ * (Ci i₀ * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y)) +
            ∑ i ∈ S.erase i₀, ‖c i‖ * (Ci i * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y)) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hbi₀ (norm_nonneg _)) ?_
              exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hbi i hi) (norm_nonneg _)
        _ = Ctot * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) := by
              dsimp only [Ctot]
              rw [← Finset.add_sum_erase _ _ hi₀S, add_mul, Finset.sum_mul]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun i _ ↦ by ring
    -- Since `Ctot * exp (-π m (gap / 2) y) < L₀`, the sum is non-zero!
    have hstrict : Ctot * Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) <
        L₀ * Real.exp (-π * m * δ ^ 2 * y) := by
      have hexp : Real.exp (-π * m * (δ ^ 2 + gap / 2) * y) =
          Real.exp (-π * m * (gap / 2) * y) * Real.exp (-π * m * δ ^ 2 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (hy₁ y hy_ge) (Real.exp_pos _)
    intro hzero
    rw [hsum_split] at hzero
    have heq : ‖c i₀ * MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀)
        ((m : ℂ) * (τ : ℂ))‖ =
        ‖c i₀ * (∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) +
          ∑ i ∈ S.erase i₀, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))‖ := by
      have : c i₀ * MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) (n0 i₀) ((m : ℂ) * (τ : ℂ)) =
          -(c i₀ * (∑' n : ℤ, if n ≠ n0 i₀ then
            MockTheta.LerchSums.unaryThetaTerm (a i₀) (b i₀) n ((m : ℂ) * (τ : ℂ)) else 0) +
          ∑ i ∈ S.erase i₀, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))) :=
        eq_neg_of_add_eq_zero_left hzero
      rw [this, norm_neg]
    linarith
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    obtain ⟨τ, hτ⟩ := hmain c ⟨i, hci⟩
    have h0 := congrFun hc τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    exact hτ h0
  · intro i
    obtain ⟨τ, hτ⟩ := hmain (fun j ↦ if j = i then 1 else 0) ⟨i, by simp⟩
    refine ⟨τ, ?_⟩
    simpa [Finset.sum_ite_eq'] using hτ

/-! ### Row 7.7.12: The 20 completions `ĥ_M` (`p6:def:completions`) -/

/-- All 20 mock theta functions of `SeventeenFunctions`: Ramanujan's 17 plus Watson's `ω, ρ, ν`. -/
inductive TwentyFn where
  | f | phi | psi | chi
  | f0 | f1 | F0 | F1 | phi0 | phi1 | psi0 | psi1 | chi0 | chi1
  | sevF0 | sevF1 | sevF2
  | omega | rho | nu
  deriving DecidableEq

/-- Embedding of `SeventeenFn` into `TwentyFn`. -/
def TwentyFn.ofSeventeen : SeventeenFn → TwentyFn
  | .f => .f | .phi => .phi | .psi => .psi | .chi => .chi
  | .f0 => .f0 | .f1 => .f1 | .F0 => .F0 | .F1 => .F1
  | .phi0 => .phi0 | .phi1 => .phi1 | .psi0 => .psi0 | .psi1 => .psi1
  | .chi0 => .chi0 | .chi1 => .chi1
  | .sevF0 => .sevF0 | .sevF1 => .sevF1 | .sevF2 => .sevF2

/-- Defining `q`-series of each of the 20 functions, reusing `ThirdOrder.thirdOrder`, `Fifth.*`,
and `SeventhOrder.F0..F2`. -/
noncomputable def TwentyFn.series : TwentyFn → ℂ → ℂ
  | .f => thirdOrder .f
  | .phi => thirdOrder .phi
  | .psi => thirdOrder .psi
  | .chi => thirdOrder .chi
  | .omega => thirdOrder .omega
  | .rho => thirdOrder .rho
  | .nu => thirdOrder .nu
  | .f0 => Fifth.f0 | .f1 => Fifth.f1 | .F0 => Fifth.F0 | .F1 => Fifth.F1
  | .phi0 => Fifth.phi0 | .phi1 => Fifth.phi1
  | .psi0 => Fifth.psi0 | .psi1 => Fifth.psi1
  | .chi0 => Fifth.chi0 | .chi1 => Fifth.chi1
  | .sevF0 => MockTheta.SeventhOrder.F0
  | .sevF1 => MockTheta.SeventhOrder.F1
  | .sevF2 => MockTheta.SeventhOrder.F2

/-- Bridge between `TwentyFn.series (ofSeventeen M)` and `SeventeenFn.series` on `|q| < 1`. -/
theorem TwentyFn.series_ofSeventeen (M : SeventeenFn) {q : ℂ} (hq : ‖q‖ < 1) :
    (TwentyFn.ofSeventeen M).series q = M.series q := by
  cases M with
  | f => rfl
  | phi => rfl
  | psi => rfl
  | chi => exact thirdOrder_chi_eq_thirdChi hq
  | f0 | f1 | F0 | F1 | phi0 | phi1 | psi0 | psi1 | chi0 | chi1 | sevF0 | sevF1 | sevF2 => rfl

/-- Normalisation exponent `γ ∈ ℚ` in the table of §7.7 for all 20 functions. -/
def TwentyFn.gammaExp : TwentyFn → ℚ
  | .f | .phi | .psi | .chi => -(1 / 24)
  | .omega | .rho => 2 / 3
  | .nu => 1 / 3
  | .f0 | .psi0 => -(1 / 60)
  | .f1 | .psi1 => 11 / 60
  | .F0 | .phi0 | .chi0 => -(1 / 120)
  | .F1 | .chi1 => 71 / 120
  | .phi1 => -(49 / 120)
  | .sevF0 => -(1 / 168)
  | .sevF1 => -(25 / 168)
  | .sevF2 => 47 / 168

/-- Additive constant `c_M ∈ {0, 1, 2}` (`1` for `F₀`, `2` for `χ₀`, `0` otherwise). -/
def TwentyFn.constShift : TwentyFn → ℂ
  | .F0 => 1
  | .chi0 => 2
  | _ => 0

/-- Principal congruence level `K_M` of Proposition `7.7.22` (`p6:prop:levels`) for all 20 functions. -/
def TwentyFn.levelK : TwentyFn → ℕ
  | .f => 216
  | .phi | .psi | .nu => 864
  | .chi | .rho => 1296
  | .omega => 432
  | .f0 | .f1 | .psi0 | .psi1 => 108000
  | .F0 | .F1 | .phi0 | .phi1 | .chi0 | .chi1 => 216000
  | .sevF0 | .sevF1 | .sevF2 => 74088

/-- Normalised holomorphic function `h_M(τ) = q^γ (M(q) - c_M)` on `ℂ` (for `τ ∈ ℍ`). -/
noncomputable def TwentyFn.holoPart (M : TwentyFn) (τ : ℂ) : ℂ :=
  ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift)

/-- **Definition 7.7.12** (`p6:def:completions`). The explicit modular completion `ĥ_M : ℍ → ℂ`
for each of Ramanujan's 17 functions and Watson's `ω, ρ, ν`, built from `ThirdOrder.thirdOrderCompletion`,
`SeventhOrder.H7`, `ThirdSeventhVectors.Fifth.hHat_*`, and `E_chi, E_rho, E_b, E_nu`. -/
noncomputable def completion : TwentyFn → ℍ → ℂ
  | .f, τ => hHat_f τ
  | .phi, τ => (1 / 2 : ℂ) * (ee (1 / 48) * hHat_f (addHalfUHP τ) + E_b τ)
  | .psi, τ => (1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * hHat_f (addHalfUHP τ))
  | .chi, τ => (1 / 4 : ℂ) * hHat_f τ + (3 / 4 : ℂ) * E_chi τ
  | .f0, τ => hHat_f0 τ
  | .f1, τ => hHat_f1 τ
  | .F0, τ => hHat_F0 τ
  | .F1, τ => hHat_F1 τ
  | .phi0, τ => hHat_phi0 τ
  | .phi1, τ => hHat_phi1 τ
  | .psi0, τ => hHat_psi0 τ
  | .psi1, τ => hHat_psi1 τ
  | .chi0, τ => hHat_chi0 τ
  | .chi1, τ => hHat_chi1 τ
  | .sevF0, τ => H7 (τ : ℂ) 0
  | .sevF1, τ => H7 (τ : ℂ) 2
  | .sevF2, τ => H7 (τ : ℂ) 1
  | .omega, τ => hHat_omega τ
  | .rho, τ => (3 / 2 : ℂ) * E_rho τ - (1 / 2 : ℂ) * hHat_omega τ
  | .nu, τ => E_nu τ - hHat_omega (scaleUHP 2 (by norm_num) τ)

/-- Extension of `completion M` to `ℂ → ℂ` (value `0` off `ℍ`), for `Wirtinger`/`xiHalf`. -/
noncomputable def completionC (M : TwentyFn) (τ : ℂ) : ℂ :=
  if hτ : 0 < τ.im then completion M ⟨τ, hτ⟩ else 0

/-- Non-holomorphic part `N_M(τ) = ĥ_M(τ) - h_M(τ)` of Definition `7.7.12`. -/
noncomputable def nonholPart (M : TwentyFn) (τ : ℂ) : ℂ :=
  completionC M τ - M.holoPart τ

/-! ### Row 7.7.13: Explicit shadow table and non-vanishing (`p6:thm:shadows`) -/

/-- Explicit brick decomposition `N_M` from `p6:eq:sh3`, `p6:eq:sh5`, `p6:eq:sh7`. -/
noncomputable def nonholBricks : TwentyFn → ℂ → ℂ
  | .f, τ => -2 * Rab (1 / 6) 0 (3 * τ)
  | .chi, τ => -(1 / 2 : ℂ) * Rab (1 / 6) 0 (3 * τ)
  | .phi, τ => -ee (1 / 48) * Rab (1 / 6) 0 (3 * τ + 3 / 2)
  | .psi, τ => (1 / 2 : ℂ) * ee (1 / 48) * Rab (1 / 6) 0 (3 * τ + 3 / 2)
  | .omega, τ => (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * τ)
  | .rho, τ => -(1 / 2 : ℂ) * (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * τ)
  | .nu, τ => -(zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (12 * τ)
  | .f0, τ => -zeta 12 * Rab (1 / 30) (5 / 2) (30 * τ) -
      (zeta 12)⁻¹ * Rab (11 / 30) (5 / 2) (30 * τ)
  | .f1, τ => -zeta 12 * Rab (13 / 30) (5 / 2) (30 * τ) -
      (zeta 12)⁻¹ * Rab (23 / 30) (5 / 2) (30 * τ)
  | .psi0, τ => (1 / 2 : ℂ) * (zeta 12 * Rab (1 / 30) (5 / 2) (30 * τ) +
      (zeta 12)⁻¹ * Rab (11 / 30) (5 / 2) (30 * τ))
  | .psi1, τ => (1 / 2 : ℂ) * (zeta 12 * Rab (13 / 30) (5 / 2) (30 * τ) +
      (zeta 12)⁻¹ * Rab (23 / 30) (5 / 2) (30 * τ))
  | .F0, τ => (1 / 2 : ℂ) * (Rab (19 / 60) 0 (60 * τ) + Rab (29 / 60) 0 (60 * τ) -
      Rab (49 / 60) 0 (60 * τ) - Rab (59 / 60) 0 (60 * τ))
  | .F1, τ => (1 / 2 : ℂ) * (Rab (13 / 60) 0 (60 * τ) + Rab (23 / 60) 0 (60 * τ) -
      Rab (43 / 60) 0 (60 * τ) - Rab (53 / 60) 0 (60 * τ))
  | .chi0, τ => (3 / 2 : ℂ) * (Rab (19 / 60) 0 (60 * τ) + Rab (29 / 60) 0 (60 * τ) -
      Rab (49 / 60) 0 (60 * τ) - Rab (59 / 60) 0 (60 * τ))
  | .chi1, τ => (3 / 2 : ℂ) * (Rab (13 / 60) 0 (60 * τ) + Rab (23 / 60) 0 (60 * τ) -
      Rab (43 / 60) 0 (60 * τ) - Rab (53 / 60) 0 (60 * τ))
  | .phi0, τ => (1 / 2 : ℂ) * (zeta 24 ^ (-5 : ℤ) * Rab (19 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (5 : ℤ) * Rab (29 / 60) (5 / 2) (60 * τ) +
      zeta 24 * Rab (49 / 60) (5 / 2) (60 * τ) +
      (zeta 24)⁻¹ * Rab (59 / 60) (5 / 2) (60 * τ))
  | .phi1, τ => (1 / 2 : ℂ) * (zeta 24 * Rab (13 / 60) (5 / 2) (60 * τ) +
      (zeta 24)⁻¹ * Rab (23 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (-5 : ℤ) * Rab (43 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (5 : ℤ) * Rab (53 / 60) (5 / 2) (60 * τ))
  | .sevF0, τ => zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
      zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * τ)
  | .sevF2, τ => zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
      zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ)
  | .sevF1, τ => zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
      zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ)

/-- Explicit shadow `g_M = ξ_{1/2} ĥ_M` from `p6:eq:sh3`, `p6:eq:sh5`, `p6:eq:sh7`. -/
noncomputable def shadowFn : TwentyFn → ℂ → ℂ
  | .f, τ => 2 * (Real.sqrt 6 : ℂ) * unaryTheta (1 / 6) 0 (3 * τ)
  | .chi, τ => (1 / 2 : ℂ) * (Real.sqrt 6 : ℂ) * unaryTheta (1 / 6) 0 (3 * τ)
  | .phi, τ => (Real.sqrt 6 : ℂ) * ee (-(1 / 48)) * unaryTheta (1 / 6) 0 (3 * τ + 3 / 2)
  | .psi, τ => -(1 / 2 : ℂ) * (Real.sqrt 6 : ℂ) * ee (-(1 / 48)) *
      unaryTheta (1 / 6) 0 (3 * τ + 3 / 2)
  | .omega, τ => -2 * (Real.sqrt 3 : ℂ) * zeta 6 * unaryTheta (1 / 3) (-(1 / 2)) (6 * τ)
  | .rho, τ => (Real.sqrt 3 : ℂ) * zeta 6 * unaryTheta (1 / 3) (-(1 / 2)) (6 * τ)
  | .nu, τ => 2 * (Real.sqrt 6 : ℂ) * zeta 6 * unaryTheta (1 / 3) (-(1 / 2)) (12 * τ)
  | .f0, τ => 2 * (Real.sqrt 15 : ℂ) * ((zeta 12)⁻¹ * unaryTheta (1 / 30) (5 / 2) (30 * τ) +
      zeta 12 * unaryTheta (11 / 30) (5 / 2) (30 * τ))
  | .f1, τ => 2 * (Real.sqrt 15 : ℂ) * ((zeta 12)⁻¹ * unaryTheta (13 / 30) (5 / 2) (30 * τ) +
      zeta 12 * unaryTheta (23 / 30) (5 / 2) (30 * τ))
  | .psi0, τ => -(Real.sqrt 15 : ℂ) * ((zeta 12)⁻¹ * unaryTheta (1 / 30) (5 / 2) (30 * τ) +
      zeta 12 * unaryTheta (11 / 30) (5 / 2) (30 * τ))
  | .psi1, τ => -(Real.sqrt 15 : ℂ) * ((zeta 12)⁻¹ * unaryTheta (13 / 30) (5 / 2) (30 * τ) +
      zeta 12 * unaryTheta (23 / 30) (5 / 2) (30 * τ))
  | .F0, τ => (Real.sqrt 30 : ℂ) * (-unaryTheta (19 / 60) 0 (60 * τ) -
      unaryTheta (29 / 60) 0 (60 * τ) + unaryTheta (49 / 60) 0 (60 * τ) +
      unaryTheta (59 / 60) 0 (60 * τ))
  | .F1, τ => (Real.sqrt 30 : ℂ) * (-unaryTheta (13 / 60) 0 (60 * τ) -
      unaryTheta (23 / 60) 0 (60 * τ) + unaryTheta (43 / 60) 0 (60 * τ) +
      unaryTheta (53 / 60) 0 (60 * τ))
  | .chi0, τ => 3 * (Real.sqrt 30 : ℂ) * (-unaryTheta (19 / 60) 0 (60 * τ) -
      unaryTheta (29 / 60) 0 (60 * τ) + unaryTheta (49 / 60) 0 (60 * τ) +
      unaryTheta (59 / 60) 0 (60 * τ))
  | .chi1, τ => 3 * (Real.sqrt 30 : ℂ) * (-unaryTheta (13 / 60) 0 (60 * τ) -
      unaryTheta (23 / 60) 0 (60 * τ) + unaryTheta (43 / 60) 0 (60 * τ) +
      unaryTheta (53 / 60) 0 (60 * τ))
  | .phi0, τ => -(Real.sqrt 30 : ℂ) * (zeta 24 ^ (5 : ℤ) * unaryTheta (19 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (-5 : ℤ) * unaryTheta (29 / 60) (5 / 2) (60 * τ) +
      (zeta 24)⁻¹ * unaryTheta (49 / 60) (5 / 2) (60 * τ) +
      zeta 24 * unaryTheta (59 / 60) (5 / 2) (60 * τ))
  | .phi1, τ => -(Real.sqrt 30 : ℂ) * ((zeta 24)⁻¹ * unaryTheta (13 / 60) (5 / 2) (60 * τ) +
      zeta 24 * unaryTheta (23 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (5 : ℤ) * unaryTheta (43 / 60) (5 / 2) (60 * τ) +
      zeta 24 ^ (-5 : ℤ) * unaryTheta (53 / 60) (5 / 2) (60 * τ))
  | .sevF0, τ => -(Real.sqrt 42 : ℂ) * (zeta 84 ^ (13 : ℤ) * unaryTheta (13 / 42) (-(1 / 2)) (21 * τ) +
      (zeta 84)⁻¹ * unaryTheta (41 / 42) (-(1 / 2)) (21 * τ))
  | .sevF2, τ => -(Real.sqrt 42 : ℂ) * (zeta 84 ^ (-29 : ℤ) * unaryTheta (11 / 42) (-(5 / 2)) (21 * τ) +
      zeta 84 ^ (41 : ℤ) * unaryTheta (25 / 42) (-(5 / 2)) (21 * τ))
  | .sevF1, τ => -(Real.sqrt 42 : ℂ) * (zeta 28 ^ (-5 : ℤ) * unaryTheta (23 / 42) (-(3 / 2)) (21 * τ) +
      zeta 28 ^ (9 : ℤ) * unaryTheta (37 / 42) (-(3 / 2)) (21 * τ))

private structure Brick where
  c : ℂ
  a : ℝ
  b : ℝ
  m : ℚ
  r : ℚ
  ha0 : 0 < a
  ha1 : a < 1
  hm : 0 < m

private noncomputable def Brick.evalR (B : Brick) (τ : ℂ) : ℂ :=
  B.c * Rab B.a B.b ((B.m : ℂ) * τ + (B.r : ℂ))

private noncomputable def Brick.evalTh (B : Brick) (τ : ℂ) : ℂ :=
  -((Real.sqrt (2 * (B.m : ℝ)) : ℝ) : ℂ) * conj B.c *
    unaryTheta B.a B.b ((B.m : ℂ) * τ + (B.r : ℂ))

private lemma brick_evalR_eq (B : Brick) :
    B.evalR = fun τ ↦ B.c * Rab B.a B.b (((B.m : ℝ) : ℂ) * τ + ((B.r : ℝ) : ℂ)) := by
  funext τ; simp only [Brick.evalR, Complex.ofReal_ratCast]

private lemma brick_evalTh_eq (B : Brick) :
    B.evalTh = fun τ ↦ -((Real.sqrt (2 * (B.m : ℝ)) : ℝ) : ℂ) * conj B.c *
      unaryTheta B.a B.b (((B.m : ℝ) : ℂ) * τ + ((B.r : ℝ) : ℂ)) := by
  funext τ; simp only [Brick.evalTh, Complex.ofReal_ratCast]

private lemma brick_integrableOn (B : Brick) (τ : ℍ) :
    IntegrableOn (fun s : ℝ ↦
      holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I) /
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi (0 : ℝ)) := by
  have hmR : (0 : ℝ) < (B.m : ℝ) := by exact_mod_cast B.hm
  have hτim : 0 < (τ : ℂ).im := τ.im_pos
  set y₀ : ℝ := (B.m : ℝ) * (τ : ℂ).im
  have hy₀ : 0 < y₀ := mul_pos hmR hτim
  set δ : ℝ := min B.a (1 - B.a)
  have hδ : 0 < δ := lt_min B.ha0 (sub_pos.mpr B.ha1)
  have hδ_le : ∀ n : ℤ, δ ≤ |(n : ℝ) + B.a| := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith [B.ha0])]
      exact le_trans (min_le_left _ _) (by linarith)
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      rw [abs_of_nonpos (by linarith [B.ha1])]
      exact le_trans (min_le_right _ _) (by linarith)
  -- Exponential decay of `unaryTheta B.a (-B.b) w` for `w.im ≥ y₀`
  have hsumm0 : Summable (fun n : ℤ ↦
      ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n (((y₀ / 2 : ℝ) : ℂ) * I)‖) := by
    have hy2 : 0 < ((((y₀ / 2 : ℝ) : ℂ) * I)).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact half_pos hy₀
    exact MockTheta.LerchSums.unaryTheta_summable B.a (-B.b) hy2
  set C₀ : ℝ := ∑' n : ℤ, ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n (((y₀ / 2 : ℝ) : ℂ) * I)‖
  have hθ_bd : ∀ w : ℂ, y₀ ≤ w.im →
      ‖unaryTheta B.a (-B.b) w‖ ≤ C₀ * Real.exp (-π * δ ^ 2 * (w.im - y₀ / 2)) := by
    intro w hw
    have hw0 : 0 < w.im := lt_of_lt_of_le hy₀ hw
    have hterm : ∀ n : ℤ, ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n w‖ ≤
        ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n (((y₀ / 2 : ℝ) : ℂ) * I)‖ *
          Real.exp (-π * δ ^ 2 * (w.im - y₀ / 2)) := fun n ↦ by
      have hnorm : ∀ z : ℂ, ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n z‖ =
          |(n : ℝ) + B.a| * Real.exp (-π * ((n : ℝ) + B.a) ^ 2 * z.im) := fun z ↦ by
        unfold MockTheta.LerchSums.unaryThetaTerm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        congr 2
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, pow_two, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hnorm w, hnorm (((y₀ / 2 : ℝ) : ℂ) * I)]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      rw [mul_assoc |(n : ℝ) + B.a|, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have hsq : δ ^ 2 ≤ ((n : ℝ) + B.a) ^ 2 := by
        rw [← sq_abs ((n : ℝ) + B.a)]
        exact pow_le_pow_left₀ hδ.le (hδ_le n) 2
      have hw_diff : 0 ≤ w.im - y₀ / 2 := by linarith
      have hmul_le : δ ^ 2 * (w.im - y₀ / 2) ≤ ((n : ℝ) + B.a) ^ 2 * (w.im - y₀ / 2) :=
        mul_le_mul_of_nonneg_right hsq hw_diff
      nlinarith [Real.pi_pos]
    calc ‖unaryTheta B.a (-B.b) w‖
        ≤ ∑' n : ℤ, ‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n w‖ :=
          norm_tsum_le_tsum_norm (MockTheta.LerchSums.unaryTheta_summable B.a (-B.b) hw0)
      _ ≤ ∑' n : ℤ, (‖MockTheta.LerchSums.unaryThetaTerm B.a (-B.b) n (((y₀ / 2 : ℝ) : ℂ) * I)‖ *
            Real.exp (-π * δ ^ 2 * (w.im - y₀ / 2))) :=
          (MockTheta.LerchSums.unaryTheta_summable B.a (-B.b) hw0).tsum_le_tsum hterm
            (hsumm0.mul_right _)
      _ = C₀ * Real.exp (-π * δ ^ 2 * (w.im - y₀ / 2)) := by rw [tsum_mul_right]
  -- Continuity of the integrand on `Ioi 0`
  have hcont : ContinuousOn (fun s : ℝ ↦
      holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I) /
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi (0 : ℝ)) := by
    have hth_cont : ContinuousOn B.evalTh {z : ℂ | 0 < z.im} := by
      rw [brick_evalTh_eq]
      exact (Rab_scaled_xi B.ha0 B.ha1 hmR B.c).2.1.continuousOn
    have hnum_cont : ContinuousOn (fun s : ℝ ↦ holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I))
        (Ioi (0 : ℝ)) := by
      unfold holoConj
      refine Complex.continuous_conj.comp_continuousOn ?_
      refine hth_cont.comp (by fun_prop) fun s hs ↦ ?_
      change 0 < (-conj (-conj (τ : ℂ) + (s : ℂ) * I)).im
      simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_self_apply, neg_add_rev, neg_neg, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_im]
      have hs0 : (0 : ℝ) < s := hs
      linarith
    have hden_eq : ∀ s ∈ Ioi (0 : ℝ),
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ))) =
          ((Real.sqrt (2 * (τ : ℂ).im + s) : ℝ) : ℂ) := fun s hs ↦ by
      have hs0 : (0 : ℝ) < s := hs
      have harg : -I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)) =
          ((2 * (τ : ℂ).im + s : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      rw [harg]
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
      · simp [Real.sqrt_pos]; linarith [τ.im_pos]
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    have hden_cont : ContinuousOn (fun s : ℝ ↦
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi (0 : ℝ)) := by
      have hc : Continuous (fun s : ℝ ↦ ((Real.sqrt (2 * (τ : ℂ).im + s) : ℝ) : ℂ)) := by fun_prop
      exact hc.continuousOn.congr fun s hs ↦ hden_eq s hs
    refine hnum_cont.div hden_cont fun s hs ↦ ?_
    rw [hden_eq s hs]
    have hs0 : (0 : ℝ) < s := hs
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
  -- Exponential dominating function on `Ioi 0`
  have hrate : 0 < π * δ ^ 2 * (B.m : ℝ) := by positivity
  set M₀ : ℝ := Real.sqrt (2 * (B.m : ℝ)) * ‖B.c‖ * C₀ / Real.sqrt (2 * (τ : ℂ).im)
  have hdom : IntegrableOn (fun s : ℝ ↦ M₀ * Real.exp (-(π * δ ^ 2 * (B.m : ℝ)) * s))
      (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(π * δ ^ 2 * (B.m : ℝ))) (by linarith) 0).const_mul M₀
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hconj_g : ∀ z : ℂ, conj (unaryTheta B.a B.b (-conj z)) = unaryTheta B.a (-B.b) z := fun z ↦ by
    unfold unaryTheta
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    unfold MockTheta.LerchSums.unaryThetaTerm
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, map_neg, starRingEnd_self_apply]
    push_cast; ring
  set w : ℂ := -conj ((B.m : ℂ) * (τ : ℂ) + (B.r : ℂ)) + (((B.m : ℝ) * s : ℝ) : ℂ) * I
  have hw_im : w.im = y₀ + (B.m : ℝ) * s := by
    simp only [w, y₀, map_add, map_mul, map_ratCast, Complex.add_im, Complex.neg_im,
      Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hhc : holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I) =
      -((Real.sqrt (2 * (B.m : ℝ)) : ℝ) : ℂ) * B.c * unaryTheta B.a (-B.b) w := by
    unfold holoConj Brick.evalTh
    have harg : (B.m : ℂ) * (-conj (-conj (τ : ℂ) + (s : ℂ) * I)) + (B.r : ℂ) = -conj w := by
      simp only [w, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_ratCast, starRingEnd_self_apply]
      push_cast; ring
    rw [harg, map_mul, map_mul, map_neg, Complex.conj_ofReal, starRingEnd_self_apply, hconj_g w]
  have hden : sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ))) =
      ((Real.sqrt (2 * (τ : ℂ).im + s) : ℝ) : ℂ) := by
    have harg : -I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)) = ((2 * (τ : ℂ).im + s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [harg]
    apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
    · simp [Real.sqrt_pos]; linarith [τ.im_pos]
    · rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  rw [norm_div, hhc, hden, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hθ_le := hθ_bd w (by rw [hw_im]; nlinarith)
  have hexp_le : Real.exp (-π * δ ^ 2 * (w.im - y₀ / 2)) ≤
      Real.exp (-(π * δ ^ 2 * (B.m : ℝ)) * s) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hw_im]
    nlinarith [Real.pi_pos, sq_nonneg δ]
  have hden_ge : Real.sqrt (2 * (τ : ℂ).im) ≤ Real.sqrt (2 * (τ : ℂ).im + s) :=
    Real.sqrt_le_sqrt (by linarith)
  have hden_pos : 0 < Real.sqrt (2 * (τ : ℂ).im) := Real.sqrt_pos.mpr (by linarith)
  have hnum_le : Real.sqrt (2 * (B.m : ℝ)) * ‖B.c‖ * ‖unaryTheta B.a (-B.b) w‖ ≤
      Real.sqrt (2 * (B.m : ℝ)) * ‖B.c‖ * (C₀ * Real.exp (-(π * δ ^ 2 * (B.m : ℝ)) * s)) := by
    refine mul_le_mul_of_nonneg_left (le_trans hθ_le ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hexp_le (tsum_nonneg fun _ ↦ norm_nonneg _)
  calc Real.sqrt (2 * (B.m : ℝ)) * ‖B.c‖ * ‖unaryTheta B.a (-B.b) w‖ /
        Real.sqrt (2 * (τ : ℂ).im + s)
      ≤ Real.sqrt (2 * (B.m : ℝ)) * ‖B.c‖ * (C₀ * Real.exp (-(π * δ ^ 2 * (B.m : ℝ)) * s)) /
          Real.sqrt (2 * (τ : ℂ).im) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = M₀ * Real.exp (-(π * δ ^ 2 * (B.m : ℝ)) * s) := by dsimp only [M₀]; ring

private lemma brickList_props (L : List Brick) :
    ContDiffOn ℝ ∞ (fun τ : ℂ ↦ (L.map (fun B ↦ B.evalR τ)).sum) {z : ℂ | 0 < z.im} ∧
    DifferentiableOn ℂ (fun τ : ℂ ↦ (L.map (fun B ↦ B.evalTh τ)).sum) {z : ℂ | 0 < z.im} ∧
    (∀ τ : ℍ, IntegrableOn (fun s : ℝ ↦
      holoConj (fun z ↦ (L.map (fun B ↦ B.evalTh z)).sum) (-conj (τ : ℂ) + (s : ℂ) * I) /
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi (0 : ℝ))) ∧
    (∀ τ : ℍ, (L.map (fun B ↦ B.evalR (τ : ℂ))).sum =
      periodStar (fun z ↦ (L.map (fun B ↦ B.evalTh z)).sum) (τ : ℂ)) ∧
    (∀ τ : ℍ, xiHalf (fun z ↦ (L.map (fun B ↦ B.evalR z)).sum) (τ : ℂ) =
      (L.map (fun B ↦ B.evalTh (τ : ℂ))).sum) := by
  induction L with
  | nil =>
    refine ⟨contDiffOn_const, differentiableOn_const 0, fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · simp only [List.map_nil, List.sum_nil, holoConj, map_zero, zero_div]
      exact integrableOn_zero
    · simp only [List.map_nil, List.sum_nil, periodStar, verticalRayIntegral, holoConj, map_zero,
        zero_div, integral_zero, mul_zero]
    · simp only [List.map_nil, List.sum_nil, xiHalf]
      have h0 : wirtingerUBar (fun _ : ℂ ↦ (0 : ℂ)) (τ : ℂ) = 0 :=
        MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (differentiableAt_const 0)
      rw [h0, map_zero, mul_zero]
  | cons B Bs ih =>
    obtain ⟨hcd_s, hdiff_s, hint_s, hper_s, hxi_s⟩ := ih
    have hmR : (0 : ℝ) < (B.m : ℝ) := by exact_mod_cast B.hm
    have hB := Rab_scaled_xi (b := B.b) (r := (B.r : ℝ)) B.ha0 B.ha1 hmR B.c
    rw [← brick_evalR_eq B, ← brick_evalTh_eq B] at hB
    obtain ⟨hcd_B, hdiff_B, hxi_B, hper_B⟩ := hB
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    refine ⟨hcd_B.add hcd_s, hdiff_B.add hdiff_s, fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · have heq : (fun s : ℝ ↦
          holoConj (fun z ↦ B.evalTh z + (Bs.map (fun B' ↦ B'.evalTh z)).sum)
            (-conj (τ : ℂ) + (s : ℂ) * I) /
            sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) =
          (fun s : ℝ ↦
            holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I) /
              sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ))) +
            holoConj (fun z ↦ (Bs.map (fun B' ↦ B'.evalTh z)).sum)
              (-conj (τ : ℂ) + (s : ℂ) * I) /
              sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) := by
        funext s; simp only [holoConj, map_add, add_div]
      simp only [List.map_cons, List.sum_cons]
      rw [heq]
      exact (brick_integrableOn B τ).add (hint_s τ)
    · simp only [List.map_cons, List.sum_cons]
      rw [hper_B τ, hper_s τ]
      unfold periodStar verticalRayIntegral
      have heq : (fun s : ℝ ↦
          holoConj (fun z ↦ B.evalTh z + (Bs.map (fun B' ↦ B'.evalTh z)).sum)
            (-conj (τ : ℂ) + (s : ℂ) * I) /
            sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) =
          (fun s : ℝ ↦
            holoConj B.evalTh (-conj (τ : ℂ) + (s : ℂ) * I) /
              sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ))) +
            holoConj (fun z ↦ (Bs.map (fun B' ↦ B'.evalTh z)).sum)
              (-conj (τ : ℂ) + (s : ℂ) * I) /
              sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) := by
        funext s; simp only [holoConj, map_add, add_div]
      rw [heq, MeasureTheory.integral_add (brick_integrableOn B τ) (hint_s τ)]
      ring
    · simp only [List.map_cons, List.sum_cons]
      have hd1 : DifferentiableAt ℝ B.evalR (τ : ℂ) :=
        (hcd_B.contDiffAt (hopen.mem_nhds τ.im_pos)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun z ↦ (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) :=
        (hcd_s.contDiffAt (hopen.mem_nhds τ.im_pos)).differentiableAt (by simp)
      have hadd : wirtingerUBar (fun z ↦ B.evalR z + (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) =
          wirtingerUBar B.evalR (τ : ℂ) +
            wirtingerUBar (fun z ↦ (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) := by
        unfold wirtingerUBar
        have hfd : fderiv ℝ (fun z ↦ B.evalR z + (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) =
            fderiv ℝ B.evalR (τ : ℂ) +
              fderiv ℝ (fun z ↦ (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) :=
          fderiv_add hd1 hd2
        rw [hfd]
        simp only [ContinuousLinearMap.add_apply]
        ring
      have hxi_add : xiHalf (fun z ↦ B.evalR z + (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) =
          xiHalf B.evalR (τ : ℂ) +
            xiHalf (fun z ↦ (Bs.map (fun B' ↦ B'.evalR z)).sum) (τ : ℂ) := by
        unfold xiHalf
        rw [hadd, map_add]
        ring
      rw [hxi_add, hxi_B τ, hxi_s τ]

private lemma brickList_radial (L : List Brick) (x₀ : ℚ) {K : ℚ} (hK : 0 < K) :
    (∃ L₀ : ℂ, Tendsto (fun t : ℝ ↦
        (L.map (fun B ↦ B.evalR ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)))).sum)
      (𝓝[>] (0 : ℝ)) (𝓝 L₀)) ∧
    (∃ B₀ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖(L.map (fun B ↦ B.evalR ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)))).sum‖ ≤ B₀) := by
  induction L with
  | nil =>
    exact ⟨⟨0, by simpa using tendsto_const_nhds⟩, ⟨0, fun _ _ _ ↦ by simp⟩⟩
  | cons B Bs ih =>
    obtain ⟨⟨Ls, hLs⟩, ⟨Bs_bd, hBs_bd⟩⟩ := ih
    obtain ⟨⟨LB, hLB⟩, ⟨BB, hBB⟩⟩ :=
      Rab_scaled_radial (b := B.b) (r := B.r) B.ha0 B.ha1 (mul_pos B.hm hK) B.c x₀
    have harg : ∀ t : ℝ,
        B.evalR ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)) =
          B.c * Rab B.a B.b (((B.m * K : ℚ) : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I) + (B.r : ℂ)) := by
      intro t; unfold Brick.evalR; congr 2; push_cast; ring
    refine ⟨⟨LB + Ls, ?_⟩, ⟨BB + Bs_bd, fun t ht0 ht1 ↦ ?_⟩⟩
    · refine (hLB.add hLs).congr fun t ↦ ?_
      simp only [List.map_cons, List.sum_cons, harg t]
    · simp only [List.map_cons, List.sum_cons, harg t]
      exact le_trans (norm_add_le _ _) (add_le_add (hBB t ht0 ht1) (hBs_bd t ht0 ht1))

private noncomputable def bricksOf : TwentyFn → List Brick
  | .f => [⟨-2, 1 / 6, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩]
  | .chi => [⟨-(1 / 2 : ℂ), 1 / 6, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩]
  | .phi => [⟨-ee (1 / 48), 1 / 6, 0, 3, 3 / 2, by norm_num, by norm_num, by norm_num⟩]
  | .psi => [⟨(1 / 2 : ℂ) * ee (1 / 48), 1 / 6, 0, 3, 3 / 2, by norm_num, by norm_num, by norm_num⟩]
  | .omega => [⟨(zeta 6)⁻¹, 1 / 3, -(1 / 2), 6, 0, by norm_num, by norm_num, by norm_num⟩]
  | .rho => [⟨-(1 / 2 : ℂ) * (zeta 6)⁻¹, 1 / 3, -(1 / 2), 6, 0, by norm_num, by norm_num, by norm_num⟩]
  | .nu => [⟨-(zeta 6)⁻¹, 1 / 3, -(1 / 2), 12, 0, by norm_num, by norm_num, by norm_num⟩]
  | .f0 => [⟨-zeta 12, 1 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(zeta 12)⁻¹, 11 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩]
  | .f1 => [⟨-zeta 12, 13 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(zeta 12)⁻¹, 23 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩]
  | .psi0 => [⟨(1 / 2 : ℂ) * zeta 12, 1 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * (zeta 12)⁻¹, 11 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩]
  | .psi1 => [⟨(1 / 2 : ℂ) * zeta 12, 13 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * (zeta 12)⁻¹, 23 / 30, 5 / 2, 30, 0, by norm_num, by norm_num, by norm_num⟩]
  | .F0 => [⟨1 / 2, 19 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨1 / 2, 29 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(1 / 2), 49 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(1 / 2), 59 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .F1 => [⟨1 / 2, 13 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨1 / 2, 23 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(1 / 2), 43 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
            ⟨-(1 / 2), 53 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .chi0 => [⟨3 / 2, 19 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨3 / 2, 29 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨-(3 / 2), 49 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨-(3 / 2), 59 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .chi1 => [⟨3 / 2, 13 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨3 / 2, 23 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨-(3 / 2), 43 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨-(3 / 2), 53 / 60, 0, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .phi0 => [⟨(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ), 19 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ), 29 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * zeta 24, 49 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * (zeta 24)⁻¹, 59 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .phi1 => [⟨(1 / 2 : ℂ) * zeta 24, 13 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * (zeta 24)⁻¹, 23 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ), 43 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩,
              ⟨(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ), 53 / 60, 5 / 2, 60, 0, by norm_num, by norm_num, by norm_num⟩]
  | .sevF0 => [⟨zeta 84 ^ (-13 : ℤ), 13 / 42, -(1 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩,
               ⟨zeta 84, 41 / 42, -(1 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩]
  | .sevF2 => [⟨zeta 84 ^ (29 : ℤ), 11 / 42, -(5 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩,
               ⟨zeta 84 ^ (-41 : ℤ), 25 / 42, -(5 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩]
  | .sevF1 => [⟨zeta 28 ^ (5 : ℤ), 23 / 42, -(3 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩,
               ⟨zeta 28 ^ (-9 : ℤ), 37 / 42, -(3 / 2), 21, 0, by norm_num, by norm_num, by norm_num⟩]

private lemma nonholBricks_eq_bricksOf (M : TwentyFn) (τ : ℂ) :
    nonholBricks M τ = ((bricksOf M).map (fun B ↦ B.evalR τ)).sum := by
  cases M <;>
    simp only [nonholBricks, bricksOf, Brick.evalR, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_div, add_zero] <;>
    ring

private lemma conj_zeta (n : ℕ) : conj (zeta n) = (zeta n)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
  ring

private lemma conj_zeta_zpow (n : ℕ) (k : ℤ) : conj (zeta n ^ k) = zeta n ^ (-k) := by
  rw [map_zpow₀, conj_zeta, _root_.inv_zpow']

private lemma conj_ee_real (x : ℝ) : conj (ee (x : ℂ)) = ee ((-x : ℝ) : ℂ) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

private lemma shadowFn_eq_bricksOf (M : TwentyFn) (τ : ℂ) :
    shadowFn M τ = ((bricksOf M).map (fun B ↦ B.evalTh τ)).sum := by
  have hsq12 : Real.sqrt (2 * (6 : ℝ)) = 2 * Real.sqrt 3 := by
    rw [show (2 * (6 : ℝ)) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq24 : Real.sqrt (2 * (12 : ℝ)) = 2 * Real.sqrt 6 := by
    rw [show (2 * (12 : ℝ)) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq60 : Real.sqrt (2 * (30 : ℝ)) = 2 * Real.sqrt 15 := by
    rw [show (2 * (30 : ℝ)) = 2 ^ 2 * 15 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq120 : Real.sqrt (2 * (60 : ℝ)) = 2 * Real.sqrt 30 := by
    rw [show (2 * (60 : ℝ)) = 2 ^ 2 * 30 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq42 : Real.sqrt (2 * (21 : ℝ)) = Real.sqrt 42 := by norm_num
  have hsq6 : Real.sqrt (2 * (3 : ℝ)) = Real.sqrt 6 := by norm_num
  have hee48 : conj (ee (1 / 48 : ℂ)) = ee (-(1 / 48 : ℂ)) := by
    simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      conj_ee_real (1 / 48 : ℝ)
  cases M <;>
    simp only [shadowFn, bricksOf, Brick.evalTh, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_div, add_zero,
      map_neg, map_mul, map_div₀, map_one, map_ofNat, map_inv₀,
      conj_zeta, conj_zeta_zpow, inv_inv, hee48, neg_neg,
      hsq6, hsq12, hsq24, hsq60, hsq120, hsq42,
      Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    ring

private lemma thirdOrderEichler_01_eq_Rab {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrderEichler τ 0 = 2 * Rab (1 / 6) 0 (3 * τ) ∧
    thirdOrderEichler τ 1 = -2 * (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [Complex.mul_im]; linarith
  have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
    apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
    · simp [Real.sqrt_pos.mpr hx]
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have hsubst : ∀ (a b : ℝ) (c : ℂ) (j : Fin 3),
      (0 < a ∧ a < 1) →
      (∀ z : ℂ, 0 < z.im → MockTheta.ThirdOrder.thirdOrderThetaTilde z j = c * unaryTheta a b (3 * z)) →
      thirdOrderEichler τ j = -2 * c * Rab a (-b) (3 * τ) := by
    intro a b c j ⟨ha0, ha1⟩ htilde
    have hR := MockTheta.LerchSums.Rab_eq_periodIntegral ⟨ha0, ha1⟩ (-b) h3τ
    rw [neg_neg] at hR
    have hV : verticalRayIntegral
        (fun z ↦ MockTheta.ThirdOrder.thirdOrderThetaTilde z j / sqrtBranch (-I * (z + τ))) (-conj τ) =
        c * (1 / (Real.sqrt 3 : ℂ)) * verticalRayIntegral
          (fun z ↦ unaryTheta a b z / sqrtBranch (-I * (z + 3 * τ))) (-conj (3 * τ)) := by
      unfold verticalRayIntegral
      set g : ℝ → ℂ := fun s ↦ unaryTheta a b (-conj (3 * τ) + (s : ℂ) * I) /
        sqrtBranch (-I * (-conj (3 * τ) + (s : ℂ) * I + 3 * τ))
      have h3 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
      rw [mul_zero] at h3
      have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
      have e1 : ∀ t ∈ Ioi (0 : ℝ),
          MockTheta.ThirdOrder.thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) j /
            sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) =
          (c * (Real.sqrt 3 : ℂ)) * g (3 * t) := by
        intro t ht
        have ht0 : (0 : ℝ) < t := ht
        have hz : 0 < (-conj τ + (t : ℂ) * I).im := by simp; linarith
        have r1 : -I * (-conj τ + (t : ℂ) * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
          apply Complex.ext <;> simp <;> ring
        have r3 : -I * (-conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
            ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp <;> ring
        have harg : 3 * (-conj τ + (t : ℂ) * I) = -conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
          rw [map_mul, map_ofNat]; push_cast; ring
        simp only [g]
        rw [htilde _ hz, r1, r3, harg, hsqrt_pos _ (by positivity), hsqrt_pos _ (by positivity),
          Real.sqrt_mul (by norm_num)]
        have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
        push_cast; field_simp
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e1,
        MeasureTheory.integral_const_mul, h3, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
      have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
      have key : (Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹ = 1 / (Real.sqrt 3 : ℂ) := by
        rw [eq_div_iff hs3']; linear_combination (1 / 3 : ℂ) * h33
      calc I * (c * (Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ), g x))
          = c * ((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹) * (I * ∫ x in Ioi (0 : ℝ), g x) := by ring
        _ = c * (1 / (Real.sqrt 3 : ℂ)) * (I * ∫ x in Ioi (0 : ℝ), g x) := by rw [key]
    unfold thirdOrderEichler
    rw [hV, hR]
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
  refine ⟨?_, ?_⟩
  · have h0 := hsubst (1 / 6) 0 (-1) 0 (by norm_num) fun z hz ↦ by
      have h1 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).2.1
      simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_zero]
      rw [h1]; unfold MockTheta.ThirdOrder.Theta; norm_num
    rw [neg_zero] at h0; linear_combination h0
  · have h1 := hsubst (1 / 3) (1 / 2) (cexp (-π * I / 3)) 1 (by norm_num) fun z hz ↦ by
      have h0 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).1
      simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h0]; unfold MockTheta.ThirdOrder.Theta; norm_num
    have hζ6 : cexp (-π * I / 3) = (zeta 6)⁻¹ := by
      unfold zeta; rw [← Complex.exp_neg]; congr 1; ring
    rw [hζ6] at h1
    exact h1

private lemma nonholPart_eq_nonholBricks (M : TwentyFn) (τ : ℍ) :
    nonholPart M (τ : ℂ) = nonholBricks M (τ : ℂ) := by
  have h14 := MockTheta.ThirdSeventhVectors.Third.f_omega_principal
  have h14_5 := MockTheta.ThirdSeventhVectors.Fifth.functions_principal
  have h14_7 := MockTheta.ThirdSeventhVectors.Seventh.functions_principal
  have hE0 := (thirdOrderEichler_01_eq_Rab τ.im_pos).1
  have h2im : 0 < (2 * (τ : ℂ)).im := by simp [Complex.mul_im]; exact τ.im_pos
  have hE1 := (thirdOrderEichler_01_eq_Rab h2im).2
  have hH1_split : ∀ w : ℍ, hHat_f w =
      ee (-(1 / 24 : ℂ) * (w : ℂ)) * ThirdLocal.thirdF (ee (w : ℂ)) +
        (-2 * Rab (1 / 6) 0 (3 * (w : ℂ))) := fun w ↦ by
    have h := (h14.1 w).1
    rw [(thirdOrderEichler_01_eq_Rab w.im_pos).1, thirdOrder_f_eq_thirdF] at h
    linear_combination h
  have hOm_split : ∀ w : ℍ, hHat_omega w =
      ee ((2 / 3 : ℂ) * (w : ℂ)) * ThirdLocal.thirdOmega (ee (w : ℂ)) +
        ((zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * (w : ℂ))) := fun w ↦ by
    have h := (h14.1 w).2
    have hw2 : 0 < (2 * (w : ℂ)).im := by simp [Complex.mul_im]; exact w.im_pos
    have hE := (thirdOrderEichler_01_eq_Rab hw2).2
    rw [show (3 : ℂ) * (2 * (w : ℂ)) = 6 * (w : ℂ) by ring] at hE
    rw [hE, thirdOrder_omega_eq_thirdOmega] at h
    linear_combination h
  have hq1 : ‖ee (τ : ℂ)‖ < 1 := by
    unfold ee; rw [Complex.norm_exp]
    have : (2 * π * I * (τ : ℂ)).re = -(2 * π * τ.im) := by simp [Complex.mul_re]
    rw [this]; exact Real.exp_lt_one_iff.mpr (by have := τ.im_pos; nlinarith [Real.pi_pos])
  unfold nonholPart completionC TwentyFn.holoPart
  have hτim : 0 < (τ : ℂ).im := τ.im_pos
  rw [dif_pos hτim]
  cases M
  · -- f
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero, thirdOrder_f_eq_thirdF]
    linear_combination hH1_split τ
  · -- phi
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero, thirdOrder_phi_eq_thirdPhi]
    have h := (MockTheta.ThirdSeventhVectors.Third.phi_psi_principal hHat_f
      (fun w ↦ -2 * Rab (1 / 6) 0 (3 * (w : ℂ))) hH1_split h14.2.1).1 τ
    have h3 : (3 : ℂ) * ((addHalfUHP τ : ℍ) : ℂ) = 3 * (τ : ℂ) + 3 / 2 := by
      change 3 * ((τ : ℂ) + 1 / 2) = _; ring
    rw [h3] at h; linear_combination h
  · -- psi
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero, thirdOrder_psi_eq_thirdPsi]
    have h := (MockTheta.ThirdSeventhVectors.Third.phi_psi_principal hHat_f
      (fun w ↦ -2 * Rab (1 / 6) 0 (3 * (w : ℂ))) hH1_split h14.2.1).2.1 τ
    have h3 : (3 : ℂ) * ((addHalfUHP τ : ℍ) : ℂ) = 3 * (τ : ℂ) + 3 / 2 := by
      change 3 * ((τ : ℂ) + 1 / 2) = _; ring
    rw [h3] at h; linear_combination h
  · -- chi
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero,
      thirdOrder_chi_eq_thirdChi hq1]
    have h := (MockTheta.ThirdSeventhVectors.Third.chi_rho_principal hHat_f
      (fun w ↦ -2 * Rab (1 / 6) 0 (3 * (w : ℂ))) hHat_omega
      (fun w ↦ (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * (w : ℂ)))
      hH1_split h14.2.1 hOm_split h14.2.2).1 τ
    linear_combination h
  · -- f0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).1
    have hG : G51 (τ : ℂ) 0 = zeta 12 * Rab (1 / 30) (5 / 2) (30 * (τ : ℂ)) +
        (zeta 12)⁻¹ * Rab (11 / 30) (5 / 2) (30 * (τ : ℂ)) := by
      simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, _root_.zpow_neg_one]; ring
    rw [hG] at h; linear_combination h
  · -- f1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.1
    have hG : G51 (τ : ℂ) 1 = zeta 12 * Rab (13 / 30) (5 / 2) (30 * (τ : ℂ)) +
        (zeta 12)⁻¹ * Rab (23 / 30) (5 / 2) (30 * (τ : ℂ)) := by
      simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        _root_.zpow_neg_one]; ring
    rw [hG] at h; linear_combination h
  · -- F0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have h := (h14_5.1 τ).2.2.2.2.1
    have hG : G51 (2 * (τ : ℂ)) 2 = (1 / 2 : ℂ) * (-Rab (19 / 60) 0 (60 * (τ : ℂ)) -
        Rab (29 / 60) 0 (60 * (τ : ℂ)) + Rab (49 / 60) 0 (60 * (τ : ℂ)) +
        Rab (59 / 60) 0 (60 * (τ : ℂ))) := by
      simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]
    rw [hG] at h; linear_combination h
  · -- F1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.2.2.2.1
    have hG : G51 (2 * (τ : ℂ)) 3 = (1 / 2 : ℂ) * (-Rab (13 / 60) 0 (60 * (τ : ℂ)) -
        Rab (23 / 60) 0 (60 * (τ : ℂ)) + Rab (43 / 60) 0 (60 * (τ : ℂ)) +
        Rab (53 / 60) 0 (60 * (τ : ℂ))) := by
      simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]
    rw [hG] at h; linear_combination h
  · -- phi0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.2.2.2.2.1
    have hG : G52 (2 * (τ : ℂ)) 4 = -(1 / 2 : ℂ) * (zeta 24 ^ (-5 : ℤ) * Rab (19 / 60) (5 / 2) (60 * (τ : ℂ)) +
        zeta 24 ^ (5 : ℤ) * Rab (29 / 60) (5 / 2) (60 * (τ : ℂ)) +
        zeta 24 * Rab (49 / 60) (5 / 2) (60 * (τ : ℂ)) +
        (zeta 24)⁻¹ * Rab (59 / 60) (5 / 2) (60 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_four,
        Matrix.tail_cons, Matrix.head_cons, _root_.zpow_neg_one,
        show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]; ring
    rw [hG] at h; linear_combination h
  · -- phi1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.2.2.2.2.2.1
    have hG : G52 (2 * (τ : ℂ)) 5 = -(1 / 2 : ℂ) * (zeta 24 * Rab (13 / 60) (5 / 2) (60 * (τ : ℂ)) +
        (zeta 24)⁻¹ * Rab (23 / 60) (5 / 2) (60 * (τ : ℂ)) +
        zeta 24 ^ (-5 : ℤ) * Rab (43 / 60) (5 / 2) (60 * (τ : ℂ)) +
        zeta 24 ^ (5 : ℤ) * Rab (53 / 60) (5 / 2) (60 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul,
        show (5 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
        Matrix.cons_val_succ, Matrix.cons_val_zero, _root_.zpow_neg_one,
        show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]; ring
    rw [hG] at h; linear_combination h
  · -- psi0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.1
    have hG : G52 (τ : ℂ) 0 = -(zeta 12 * Rab (1 / 30) (5 / 2) (30 * (τ : ℂ)) +
        (zeta 12)⁻¹ * Rab (11 / 30) (5 / 2) (30 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        _root_.zpow_neg_one]; ring
    rw [hG] at h; linear_combination h
  · -- psi1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.2.1
    have hG : G52 (τ : ℂ) 1 = -(zeta 12 * Rab (13 / 30) (5 / 2) (30 * (τ : ℂ)) +
        (zeta 12)⁻¹ * Rab (23 / 30) (5 / 2) (30 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, _root_.zpow_neg_one]; ring
    rw [hG] at h; linear_combination h
  · -- chi0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have h := (h14_5.1 τ).2.2.2.2.2.2.2.2.1
    have hG : 2 * G51 (2 * (τ : ℂ)) 2 - G52 (2 * (τ : ℂ)) 2 =
        (3 / 2 : ℂ) * (-Rab (19 / 60) 0 (60 * (τ : ℂ)) - Rab (29 / 60) 0 (60 * (τ : ℂ)) +
          Rab (49 / 60) 0 (60 * (τ : ℂ)) + Rab (59 / 60) 0 (60 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons,
        show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]; ring
    rw [hG] at h; linear_combination h
  · -- chi1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_5.1 τ).2.2.2.2.2.2.2.2.2
    have hG : 2 * G51 (2 * (τ : ℂ)) 3 - G52 (2 * (τ : ℂ)) 3 =
        (3 / 2 : ℂ) * (-Rab (13 / 60) 0 (60 * (τ : ℂ)) - Rab (23 / 60) 0 (60 * (τ : ℂ)) +
          Rab (43 / 60) 0 (60 * (τ : ℂ)) + Rab (53 / 60) 0 (60 * (τ : ℂ))) := by
      simp only [G52, Pi.neg_apply, G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons,
        show (30 : ℂ) * (2 * (τ : ℂ)) = 60 * (τ : ℂ) by ring]; ring
    rw [hG] at h; linear_combination h
  · -- sevF0
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := (h14_7.1 τ).1
    unfold MockTheta.ThirdSeventhVectors.Seventh.hHat_sevF0 at h
    simp only [G7, Pi.neg_apply, Matrix.cons_val_zero] at h
    linear_combination h
  · -- sevF1
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_7.1 τ).2.2
    unfold MockTheta.ThirdSeventhVectors.Seventh.hHat_sevF1 at h
    simp only [G7, Pi.neg_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    linear_combination h
  · -- sevF2
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h14_7.1 τ).2.1
    unfold MockTheta.ThirdSeventhVectors.Seventh.hHat_sevF2 at h
    simp only [G7, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linear_combination h
  · -- omega
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero, thirdOrder_omega_eq_thirdOmega]
    linear_combination hOm_split τ
  · -- rho
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_ofNat, sub_zero, thirdOrder_rho_eq_thirdRho hq1]
    have h := (MockTheta.ThirdSeventhVectors.Third.chi_rho_principal hHat_f
      (fun w ↦ -2 * Rab (1 / 6) 0 (3 * (w : ℂ))) hHat_omega
      (fun w ↦ (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * (w : ℂ)))
      hH1_split h14.2.1 hOm_split h14.2.2).2.1 τ
    linear_combination h
  · -- nu
    simp only [completion, TwentyFn.gammaExp, TwentyFn.series, TwentyFn.constShift, nonholBricks,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero, thirdOrder_nu_eq_thirdNu]
    have h := (MockTheta.ThirdSeventhVectors.Third.nu_principal hHat_omega
      (fun w ↦ (zeta 6)⁻¹ * Rab (1 / 3) (-(1 / 2)) (6 * (w : ℂ)))
      hOm_split h14.2.2).1 τ
    have h12 : (6 : ℂ) * ((scaleUHP 2 (by norm_num) τ : ℍ) : ℂ) = 12 * (τ : ℂ) := by
      change 6 * (((2 : ℕ) : ℂ) * (τ : ℂ)) = _; push_cast; ring
    rw [h12] at h; linear_combination h

private lemma holoPart_differentiableOn (M : TwentyFn) :
    DifferentiableOn ℂ M.holoPart {z : ℂ | 0 < z.im} := by
  have hser : DifferentiableOn ℂ M.series {q : ℂ | ‖q‖ < 1} := by
    have hall := all_converge.2
    have hmem : ∀ f ∈ allTwentySeries, DifferentiableOn ℂ f {q : ℂ | ‖q‖ < 1} := hall
    cases M with
    | f => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_f_eq_thirdF])
    | phi => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_phi_eq_thirdPhi])
    | psi => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_psi_eq_thirdPsi])
    | chi =>
      have hd := hmem ThirdLocal.thirdChiProd (by simp [allTwentySeries])
      exact hd.congr fun q hq ↦ by
        simp only [TwentyFn.series]
        rw [thirdOrder_chi_eq_thirdChi hq, (chi_product_form hq).2]
    | omega =>
      have hd := hmem ThirdLocal.thirdOmega (by simp [allTwentySeries])
      exact hd.congr fun q _ ↦ by simp [TwentyFn.series, thirdOrder_omega_eq_thirdOmega]
    | nu =>
      have hd := hmem ThirdLocal.thirdNu (by simp [allTwentySeries])
      exact hd.congr fun q _ ↦ by simp [TwentyFn.series, thirdOrder_nu_eq_thirdNu]
    | rho =>
      have hd := hmem ThirdLocal.thirdRhoProd (by simp [allTwentySeries])
      exact hd.congr fun q hq ↦ by
        simp only [TwentyFn.series]
        rw [thirdOrder_rho_eq_thirdRho hq, (rho_product_form hq).2]
    | f0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | f1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | F0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | F1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | phi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | phi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | psi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | psi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | chi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | chi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | sevF0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | sevF1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
    | sevF2 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  unfold TwentyFn.holoPart
  have hee_diff : Differentiable ℂ ee := by
    unfold ee; exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hmaps : MapsTo ee {z : ℂ | 0 < z.im} {q : ℂ | ‖q‖ < 1} := fun z hz ↦ by
    change ‖ee z‖ < 1
    have hz' : 0 < z.im := hz
    unfold ee; rw [Complex.norm_exp]
    have : (2 * π * I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re]
    rw [this]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hz'])
  have hpre : Differentiable ℂ (fun z : ℂ ↦ ee ((M.gammaExp : ℂ) * z)) :=
    hee_diff.comp ((differentiable_const _).mul differentiable_id)
  exact hpre.differentiableOn.mul ((hser.comp hee_diff.differentiableOn hmaps).sub
    (differentiableOn_const _))

/-- **Theorem 7.7.13 (a)–(b)** (`p6:thm:shadows`). For every `M : TwentyFn`, `h_M` is holomorphic
on `ℍ`, `N_M = nonholBricks M = (shadowFn M)*`, and `ξ_{1/2} ĥ_M = shadowFn M` (holomorphic on `ℍ`). -/
theorem shadow_explicit (M : TwentyFn) :
    DifferentiableOn ℂ M.holoPart {z : ℂ | 0 < z.im} ∧
    DifferentiableOn ℂ (shadowFn M) {z : ℂ | 0 < z.im} ∧
    (∀ τ : ℍ, nonholPart M (τ : ℂ) = nonholBricks M (τ : ℂ)) ∧
    (∀ τ : ℍ, nonholPart M (τ : ℂ) = periodStar (shadowFn M) (τ : ℂ)) ∧
    (∀ τ : ℍ, xiHalf (completionC M) (τ : ℂ) = shadowFn M (τ : ℂ)) := by
  have hholo := holoPart_differentiableOn M
  obtain ⟨hcd_L, hdiff_L, _, hper_L, hxi_L⟩ := brickList_props (bricksOf M)
  have hR_fn : nonholBricks M = fun τ ↦ ((bricksOf M).map (fun B ↦ B.evalR τ)).sum :=
    funext (nonholBricks_eq_bricksOf M)
  have hTh_fn : shadowFn M = fun τ ↦ ((bricksOf M).map (fun B ↦ B.evalTh τ)).sum :=
    funext (shadowFn_eq_bricksOf M)
  refine ⟨hholo, hTh_fn.symm ▸ hdiff_L, nonholPart_eq_nonholBricks M, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [nonholPart_eq_nonholBricks M τ, hR_fn, hTh_fn]
    exact hper_L τ
  · have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hcomp_eq : completionC M =ᶠ[𝓝 (τ : ℂ)]
        fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum := by
      filter_upwards [hopen.mem_nhds τ.im_pos] with z (hz : 0 < z.im)
      have hnb := nonholPart_eq_nonholBricks M ⟨z, hz⟩
      unfold nonholPart at hnb
      rw [hR_fn] at hnb
      linear_combination hnb
    have hxi_congr : xiHalf (completionC M) (τ : ℂ) =
        xiHalf (fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) := by
      unfold xiHalf wirtingerUBar
      rw [hcomp_eq.fderiv_eq]
    rw [hxi_congr]
    have hd_holo_C : DifferentiableAt ℂ M.holoPart (τ : ℂ) :=
      hholo.differentiableAt (hopen.mem_nhds τ.im_pos)
    have hd_holo_R : DifferentiableAt ℝ M.holoPart (τ : ℂ) :=
      hd_holo_C.restrictScalars ℝ
    have hd_L_R : DifferentiableAt ℝ
        (fun z ↦ ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) :=
      (hcd_L.contDiffAt (hopen.mem_nhds τ.im_pos)).differentiableAt (by simp)
    have hw_add : wirtingerUBar
        (fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) =
        wirtingerUBar M.holoPart (τ : ℂ) +
          wirtingerUBar (fun z ↦ ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) := by
      unfold wirtingerUBar
      have hfd : fderiv ℝ (fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum)
          (τ : ℂ) = fderiv ℝ M.holoPart (τ : ℂ) +
            fderiv ℝ (fun z ↦ ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) :=
        fderiv_add hd_holo_R hd_L_R
      rw [hfd]
      simp only [ContinuousLinearMap.add_apply]; ring
    have hw_zero : wirtingerUBar M.holoPart (τ : ℂ) = 0 :=
      MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hd_holo_C
    have hxi_eq : xiHalf (fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) =
        xiHalf (fun z ↦ ((bricksOf M).map (fun B ↦ B.evalR z)).sum) (τ : ℂ) := by
      unfold xiHalf; rw [hw_add, hw_zero, zero_add]
    rw [hxi_eq, hxi_L τ, ← shadowFn_eq_bricksOf M]

private lemma unaryTheta_combo_ne_zero {s : ℕ} {m : ℝ} (hm : 0 < m)
    (a b : Fin s → ℝ) (c : Fin s → ℂ) (i₀ : Fin s) (hc₀ : c i₀ ≠ 0)
    (ha2 : ∀ i : Fin s, ∀ k : ℤ, 2 * a i ≠ (k : ℝ))
    (ha_pm : ∀ i j : Fin s, i ≠ j →
      (∀ k : ℤ, a i + a j ≠ (k : ℝ)) ∧ (∀ k : ℤ, a i - a j ≠ (k : ℝ))) :
    ∃ τ : ℍ, ∑ i : Fin s, c i * unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ)) ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hind := (unaryTheta_linearIndependent hm a b ha2 ha_pm).1
  rw [Fintype.linearIndependent_iff] at hind
  have hsum0 : ∑ i : Fin s, c i • (fun τ : ℍ ↦ unaryTheta (a i) (b i) ((m : ℂ) * (τ : ℂ))) = 0 := by
    funext τ
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall τ
  exact hc₀ (hind c hsum0 i₀)

private lemma rat_not_int_of_mod {p q : ℤ} (hq : 0 < q) (hndvd : ¬(q ∣ p)) (k : ℤ) :
    ((p : ℝ) / (q : ℝ)) ≠ (k : ℝ) := by
  intro h
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp : (p : ℝ) = (q : ℝ) * (k : ℝ) := by
    have := (div_eq_iff hqR).mp h; linarith
  have hpZ : p = q * k := by exact_mod_cast hp
  exact hndvd ⟨k, hpZ⟩

private lemma not_int_of_rat {x : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q) (hndvd : ¬((q : ℤ) ∣ p))
    (hx : x = (p : ℝ) / (q : ℝ)) (k : ℤ) : x ≠ (k : ℝ) := by
  rw [hx]
  exact rat_not_int_of_mod (by exact_mod_cast hq) hndvd k

/-- **Theorem 7.7.13 (c)** (`p6:thm:shadows`). Every shadow `g_M = shadowFn M` is not identically
zero on `ℍ`. -/
theorem shadow_ne_zero (M : TwentyFn) :
    ∃ τ : ℍ, shadowFn M (τ : ℂ) ≠ 0 := by
  have hζ_ne : ∀ (n : ℕ) (k : ℤ), zeta n ^ k ≠ 0 := fun n k ↦
    zpow_ne_zero k (Complex.exp_ne_zero _)
  have hζ_ne1 : ∀ n : ℕ, zeta n ≠ 0 := fun n ↦ Complex.exp_ne_zero _
  have hsq_ne : ∀ r : ℝ, 0 < r → ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := fun r hr ↦ by
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have h1 : ∀ (a b m : ℝ), 0 < m → (∀ k : ℤ, 2 * a ≠ (k : ℝ)) →
      ∃ τ : ℍ, unaryTheta a b ((m : ℂ) * (τ : ℂ)) ≠ 0 := fun a b m hm ha2 ↦
    (unaryTheta_linearIndependent hm (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)
      (fun _ ↦ ha2) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)).2 0
  have h2 : ∀ (m : ℝ) (a₀ a₁ b₀ b₁ : ℝ) (c₀ c₁ : ℂ), 0 < m → c₀ ≠ 0 →
      (∀ k : ℤ, 2 * a₀ ≠ (k : ℝ)) → (∀ k : ℤ, 2 * a₁ ≠ (k : ℝ)) →
      (∀ k : ℤ, a₀ + a₁ ≠ (k : ℝ)) → (∀ k : ℤ, a₀ - a₁ ≠ (k : ℝ)) →
      ∃ τ : ℍ, c₀ * unaryTheta a₀ b₀ ((m : ℂ) * (τ : ℂ)) +
        c₁ * unaryTheta a₁ b₁ ((m : ℂ) * (τ : ℂ)) ≠ 0 := by
    intro m a₀ a₁ b₀ b₁ c₀ c₁ hm hc₀ ha₀ ha₁ hap ham
    obtain ⟨τ, hτ⟩ := unaryTheta_combo_ne_zero hm ![a₀, a₁] ![b₀, b₁] ![c₀, c₁] 0 (by simpa)
      (fun i ↦ by fin_cases i <;> simpa)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨hap, ham⟩
        · exact ⟨fun k ↦ by change a₁ + a₀ ≠ (k : ℝ); rw [add_comm]; exact hap k,
                 fun k h ↦ by change a₁ - a₀ = (k : ℝ) at h; exact ham (-k) (by push_cast; linarith)⟩
        · exact (hij rfl).elim)
    refine ⟨τ, ?_⟩
    simpa [Fin.sum_univ_two] using hτ
  have h4 : ∀ (m : ℝ) (a : Fin 4 → ℝ) (b : Fin 4 → ℝ) (c : Fin 4 → ℂ), 0 < m → c 0 ≠ 0 →
      (∀ i : Fin 4, ∀ k : ℤ, 2 * a i ≠ (k : ℝ)) →
      (∀ i j : Fin 4, i ≠ j → (∀ k : ℤ, a i + a j ≠ (k : ℝ)) ∧ (∀ k : ℤ, a i - a j ≠ (k : ℝ))) →
      ∃ τ : ℍ, c 0 * unaryTheta (a 0) (b 0) ((m : ℂ) * (τ : ℂ)) +
        c 1 * unaryTheta (a 1) (b 1) ((m : ℂ) * (τ : ℂ)) +
        c 2 * unaryTheta (a 2) (b 2) ((m : ℂ) * (τ : ℂ)) +
        c 3 * unaryTheta (a 3) (b 3) ((m : ℂ) * (τ : ℂ)) ≠ 0 := by
    intro m a b c hm hc0 ha2 ha_pm
    obtain ⟨τ, hτ⟩ := unaryTheta_combo_ne_zero hm a b c 0 hc0 ha2 ha_pm
    refine ⟨τ, ?_⟩
    simpa [Fin.sum_univ_four] using hτ
  have ha60_A : (∀ i : Fin 4, ∀ k : ℤ,
        2 * (((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60) ≠ (k : ℝ)) ∧
      (∀ i j : Fin 4, i ≠ j →
        (∀ k : ℤ, (((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60) +
          (((![19, 29, 49, 59] : Fin 4 → ℤ) j : ℝ) / 60) ≠ (k : ℝ)) ∧
        (∀ k : ℤ, (((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60) -
          (((![19, 29, 49, 59] : Fin 4 → ℤ) j : ℝ) / 60) ≠ (k : ℝ))) := by
    refine ⟨fun i k ↦ not_int_of_rat (p := 2 * (![19, 29, 49, 59] : Fin 4 → ℤ) i) (q := 60)
        (by norm_num) (by fin_cases i <;> decide) (by push_cast; ring) k,
      fun i j hij ↦ ⟨fun k ↦ not_int_of_rat
        (p := (![19, 29, 49, 59] : Fin 4 → ℤ) i + (![19, 29, 49, 59] : Fin 4 → ℤ) j) (q := 60)
        (by norm_num)
        (by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide)
        (by push_cast; ring) k,
      fun k ↦ not_int_of_rat
        (p := (![19, 29, 49, 59] : Fin 4 → ℤ) i - (![19, 29, 49, 59] : Fin 4 → ℤ) j) (q := 60)
        (by norm_num)
        (by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide)
        (by push_cast; ring) k⟩⟩
  have ha60_B : (∀ i : Fin 4, ∀ k : ℤ,
        2 * (((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60) ≠ (k : ℝ)) ∧
      (∀ i j : Fin 4, i ≠ j →
        (∀ k : ℤ, (((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60) +
          (((![13, 23, 43, 53] : Fin 4 → ℤ) j : ℝ) / 60) ≠ (k : ℝ)) ∧
        (∀ k : ℤ, (((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60) -
          (((![13, 23, 43, 53] : Fin 4 → ℤ) j : ℝ) / 60) ≠ (k : ℝ))) := by
    refine ⟨fun i k ↦ not_int_of_rat (p := 2 * (![13, 23, 43, 53] : Fin 4 → ℤ) i) (q := 60)
        (by norm_num) (by fin_cases i <;> decide) (by push_cast; ring) k,
      fun i j hij ↦ ⟨fun k ↦ not_int_of_rat
        (p := (![13, 23, 43, 53] : Fin 4 → ℤ) i + (![13, 23, 43, 53] : Fin 4 → ℤ) j) (q := 60)
        (by norm_num)
        (by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide)
        (by push_cast; ring) k,
      fun k ↦ not_int_of_rat
        (p := (![13, 23, 43, 53] : Fin 4 → ℤ) i - (![13, 23, 43, 53] : Fin 4 → ℤ) j) (q := 60)
        (by norm_num)
        (by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide)
        (by push_cast; ring) k⟩⟩
  have h_sixth : ∀ k : ℤ, 2 * (1 / 6 : ℝ) ≠ (k : ℝ) :=
    not_int_of_rat (p := 1) (q := 3) (by norm_num) (by decide) (by norm_num)
  have h_third : ∀ k : ℤ, 2 * (1 / 3 : ℝ) ≠ (k : ℝ) :=
    not_int_of_rat (p := 2) (q := 3) (by norm_num) (by decide) (by norm_num)
  cases M
  · -- f
    obtain ⟨τ, hτ⟩ := h1 (1 / 6) 0 3 (by norm_num) h_sixth
    exact ⟨τ, mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num))) hτ⟩
  · -- phi
    obtain ⟨τ, hτ⟩ := h1 (1 / 6) 0 3 (by norm_num) h_sixth
    let τ' : ℍ := ⟨(τ : ℂ) - 1 / 2, by simpa using τ.im_pos⟩
    refine ⟨τ', ?_⟩
    simp only [shadowFn]
    have harg : (3 : ℂ) * (τ' : ℂ) + 3 / 2 = 3 * (τ : ℂ) := by
      change 3 * ((τ : ℂ) - 1 / 2) + 3 / 2 = _; ring
    rw [harg]
    exact mul_ne_zero (mul_ne_zero (hsq_ne 6 (by norm_num)) (Complex.exp_ne_zero _)) hτ
  · -- psi
    obtain ⟨τ, hτ⟩ := h1 (1 / 6) 0 3 (by norm_num) h_sixth
    let τ' : ℍ := ⟨(τ : ℂ) - 1 / 2, by simpa using τ.im_pos⟩
    refine ⟨τ', ?_⟩
    simp only [shadowFn]
    have harg : (3 : ℂ) * (τ' : ℂ) + 3 / 2 = 3 * (τ : ℂ) := by
      change 3 * ((τ : ℂ) - 1 / 2) + 3 / 2 = _; ring
    rw [harg]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num))) (Complex.exp_ne_zero _)) hτ
  · -- chi
    obtain ⟨τ, hτ⟩ := h1 (1 / 6) 0 3 (by norm_num) h_sixth
    exact ⟨τ, mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num))) hτ⟩
  · -- f0
    obtain ⟨τ, hτ⟩ := h2 30 (1 / 30) (11 / 30) (5 / 2) (5 / 2) (zeta 12)⁻¹ (zeta 12) (by norm_num)
      (inv_ne_zero (hζ_ne1 12))
      (not_int_of_rat (p := 2) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 22) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 12) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -10) (q := 30) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 15 (by norm_num))) hτ⟩
  · -- f1
    obtain ⟨τ, hτ⟩ := h2 30 (13 / 30) (23 / 30) (5 / 2) (5 / 2) (zeta 12)⁻¹ (zeta 12) (by norm_num)
      (inv_ne_zero (hζ_ne1 12))
      (not_int_of_rat (p := 26) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 46) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 36) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -10) (q := 30) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 15 (by norm_num))) hτ⟩
  · -- F0
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 0) ![-1, -1, 1, 1] (by norm_num) (by norm_num) ha60_A.1 ha60_A.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (hsq_ne 30 (by norm_num)) ?_
    simpa [sub_eq_add_neg] using hτ
  · -- F1
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 0) ![-1, -1, 1, 1] (by norm_num) (by norm_num) ha60_B.1 ha60_B.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (hsq_ne 30 (by norm_num)) ?_
    simpa [sub_eq_add_neg] using hτ
  · -- phi0
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 5 / 2) ![zeta 24 ^ (5 : ℤ), zeta 24 ^ (-5 : ℤ), (zeta 24)⁻¹, zeta 24]
      (by norm_num) (hζ_ne 24 5) ha60_A.1 ha60_A.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (neg_ne_zero.mpr (hsq_ne 30 (by norm_num))) ?_
    simpa using hτ
  · -- phi1
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 5 / 2) ![(zeta 24)⁻¹, zeta 24, zeta 24 ^ (5 : ℤ), zeta 24 ^ (-5 : ℤ)]
      (by norm_num) (inv_ne_zero (hζ_ne1 24)) ha60_B.1 ha60_B.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (neg_ne_zero.mpr (hsq_ne 30 (by norm_num))) ?_
    simpa using hτ
  · -- psi0
    obtain ⟨τ, hτ⟩ := h2 30 (1 / 30) (11 / 30) (5 / 2) (5 / 2) (zeta 12)⁻¹ (zeta 12) (by norm_num)
      (inv_ne_zero (hζ_ne1 12))
      (not_int_of_rat (p := 2) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 22) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 12) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -10) (q := 30) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (neg_ne_zero.mpr (hsq_ne 15 (by norm_num))) hτ⟩
  · -- psi1
    obtain ⟨τ, hτ⟩ := h2 30 (13 / 30) (23 / 30) (5 / 2) (5 / 2) (zeta 12)⁻¹ (zeta 12) (by norm_num)
      (inv_ne_zero (hζ_ne1 12))
      (not_int_of_rat (p := 26) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 46) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 36) (q := 30) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -10) (q := 30) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (neg_ne_zero.mpr (hsq_ne 15 (by norm_num))) hτ⟩
  · -- chi0
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![19, 29, 49, 59] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 0) ![-1, -1, 1, 1] (by norm_num) (by norm_num) ha60_A.1 ha60_A.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 30 (by norm_num))) ?_
    simpa [sub_eq_add_neg] using hτ
  · -- chi1
    obtain ⟨τ, hτ⟩ := h4 60 (fun i ↦ ((![13, 23, 43, 53] : Fin 4 → ℤ) i : ℝ) / 60)
      (fun _ ↦ 0) ![-1, -1, 1, 1] (by norm_num) (by norm_num) ha60_B.1 ha60_B.2
    refine ⟨τ, ?_⟩
    simp only [shadowFn]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 30 (by norm_num))) ?_
    simpa [sub_eq_add_neg] using hτ
  · -- sevF0
    obtain ⟨τ, hτ⟩ := h2 21 (13 / 42) (41 / 42) (-(1 / 2)) (-(1 / 2))
      (zeta 84 ^ (13 : ℤ)) (zeta 84)⁻¹ (by norm_num) (hζ_ne 84 13)
      (not_int_of_rat (p := 26) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 82) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 54) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -28) (q := 42) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (neg_ne_zero.mpr (hsq_ne 42 (by norm_num))) hτ⟩
  · -- sevF1
    obtain ⟨τ, hτ⟩ := h2 21 (23 / 42) (37 / 42) (-(3 / 2)) (-(3 / 2))
      (zeta 28 ^ (-5 : ℤ)) (zeta 28 ^ (9 : ℤ)) (by norm_num) (hζ_ne 28 (-5))
      (not_int_of_rat (p := 46) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 74) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 60) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -14) (q := 42) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (neg_ne_zero.mpr (hsq_ne 42 (by norm_num))) hτ⟩
  · -- sevF2
    obtain ⟨τ, hτ⟩ := h2 21 (11 / 42) (25 / 42) (-(5 / 2)) (-(5 / 2))
      (zeta 84 ^ (-29 : ℤ)) (zeta 84 ^ (41 : ℤ)) (by norm_num) (hζ_ne 84 (-29))
      (not_int_of_rat (p := 22) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 50) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := 36) (q := 42) (by norm_num) (by decide) (by norm_num))
      (not_int_of_rat (p := -14) (q := 42) (by norm_num) (by decide) (by norm_num))
    exact ⟨τ, mul_ne_zero (neg_ne_zero.mpr (hsq_ne 42 (by norm_num))) hτ⟩
  · -- omega
    obtain ⟨τ, hτ⟩ := h1 (1 / 3) (-(1 / 2)) 6 (by norm_num) h_third
    exact ⟨τ, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 3 (by norm_num)))
      (hζ_ne1 6)) hτ⟩
  · -- rho
    obtain ⟨τ, hτ⟩ := h1 (1 / 3) (-(1 / 2)) 6 (by norm_num) h_third
    exact ⟨τ, mul_ne_zero (mul_ne_zero (hsq_ne 3 (by norm_num)) (hζ_ne1 6)) hτ⟩
  · -- nu
    obtain ⟨τ, hτ⟩ := h1 (1 / 3) (-(1 / 2)) 12 (by norm_num) h_third
    exact ⟨τ, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num)))
      (hζ_ne1 6)) hτ⟩

/-! ### Row 7.7.14: Radial limits of the non-holomorphic parts (`p6:cor:gstarrational`) -/

/-- **Corollary 7.7.14** (`p6:cor:gstarrational`). For every `M : TwentyFn`, `x₀ : ℚ`, and
`K : ℚ` with `0 < K`, the vertical radial limit of `N_M(K (x₀ + i t))` as `t → 0⁺` exists in `ℂ`
(in particular for `K = 1`, `N_M` is radially bounded at every rational). -/
theorem nonholPart_radial_limit (M : TwentyFn) (x₀ : ℚ) {K : ℚ} (hK : 0 < K) :
    (∃ L : ℂ, Tendsto (fun t : ℝ ↦ nonholPart M ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
    (∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖nonholPart M ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I))‖ ≤ B) := by
  obtain ⟨⟨L, hL⟩, ⟨B, hB⟩⟩ := brickList_radial (bricksOf M) x₀ hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have heq : ∀ t : ℝ, 0 < t →
      nonholPart M ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)) =
        ((bricksOf M).map (fun B ↦ B.evalR ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)))).sum := by
    intro t ht
    have him : 0 < ((K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I)).im := by
      simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.add_im,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, add_zero, zero_add]
      exact mul_pos hKpos ht
    have h1 := nonholPart_eq_nonholBricks M ⟨(K : ℂ) * ((x₀ : ℂ) + (t : ℂ) * I), him⟩
    rw [h1, nonholBricks_eq_bricksOf]
  refine ⟨⟨L, ?_⟩, ⟨B, fun t ht0 ht1 ↦ ?_⟩⟩
  · refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (heq t ht).symm
  · rw [heq t ht0]
    exact hB t ht0 ht1

/-! ### Rows 7.7.16–7.7.19: Finite principal parts at all cusps and harmonicity -/

/-- `u : ℍ → ℂ` has a finite principal part `(E, p)` at a single cusp matrix `σ ∈ SL(2, ℤ)`
(Definition `7.7.16`, `p6:eq:cusptype`). -/
def HasFinitePrincipalPartAt (u : ℍ → ℂ) (σ : SL(2, ℤ))
    (E : Finset ℚ) (p : ℚ → ℂ) : Prop :=
  (∀ ν ∈ E, ν ≤ 0) ∧
  ∃ ε y₀ C : ℝ, 0 < ε ∧ 0 < y₀ ∧ 0 < C ∧
    ∀ w : ℍ, y₀ ≤ (w : ℂ).im →
      ‖slashHalf u σ w - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
        C * Real.exp (-ε * (w : ℂ).im)

/-- **Definition 7.7.16** (`p6:def:cusptype`). `u : ℍ → ℂ` has finite principal parts at all
cusps (in weight `1/2`). -/
def HasFinitePrincipalParts (u : ℍ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∃ (E : Finset ℚ) (p : ℚ → ℂ), HasFinitePrincipalPartAt u σ E p

/-- **Lemma 7.7.17** (`p6:lem:ppunique`). An exponential sum `∑_{ν ∈ E} k_ν e(ν w)` over a finite
`E ⊆ ℚ_≤0` tending to `0` uniformly in `Re w` as `Im w → ∞` has all `k_ν = 0`; hence the principal
part of `u` at `σ` is unique. -/
theorem HasFinitePrincipalParts.unique :
    (∀ (E : Finset ℚ) (k : ℚ → ℂ), (∀ ν ∈ E, ν ≤ 0) →
      (∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ w : ℍ, y₀ ≤ (w : ℂ).im →
        ‖∑ ν ∈ E, k ν * ee ((ν : ℂ) * (w : ℂ))‖ < ε) →
      ∀ ν ∈ E, k ν = 0) ∧
    (∀ (u : ℍ → ℂ) (σ : SL(2, ℤ)) (E₁ E₂ : Finset ℚ) (p₁ p₂ : ℚ → ℂ),
      HasFinitePrincipalPartAt u σ E₁ p₁ → HasFinitePrincipalPartAt u σ E₂ p₂ →
      ∀ ν ∈ E₁ ∪ E₂,
        (if ν ∈ E₁ then p₁ ν else 0) = (if ν ∈ E₂ then p₂ ν else 0)) := by
  have huniq : ∀ (E : Finset ℚ) (k : ℚ → ℂ), (∀ ν ∈ E, ν ≤ 0) →
      (∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ w : ℍ, y₀ ≤ (w : ℂ).im →
        ‖∑ ν ∈ E, k ν * ee ((ν : ℂ) * (w : ℂ))‖ < ε) →
      ∀ ν ∈ E, k ν = 0 := by
    intro E k hE hvan
    by_contra hne
    push_neg at hne
    let S : Finset ℚ := E.filter (fun ν ↦ k ν ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨ν, hνE, hνk⟩ := hne
      exact ⟨ν, Finset.mem_filter.mpr ⟨hνE, hνk⟩⟩
    let ν₀ : ℚ := S.min' hS
    have hν₀_mem : ν₀ ∈ S := Finset.min'_mem S hS
    have hν₀_E : ν₀ ∈ E := (Finset.mem_filter.mp hν₀_mem).1
    have hν₀_ne : k ν₀ ≠ 0 := (Finset.mem_filter.mp hν₀_mem).2
    have hν₀_le : ν₀ ≤ 0 := hE ν₀ hν₀_E
    have hpos : 0 < ‖k ν₀‖ / 2 := by positivity
    obtain ⟨y₀, hy₀⟩ := hvan (‖k ν₀‖ / 2) hpos
    have hsum_eq : ∀ w : ℍ,
        ∑ ν ∈ E, k ν * ee ((ν : ℂ) * (w : ℂ)) =
          ∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ)) := fun w ↦ by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ν hνE hνS ↦ ?_
      have hk0 : k ν = 0 := by
        by_contra h
        exact hνS (Finset.mem_filter.mpr ⟨hνE, h⟩)
      rw [hk0, zero_mul]
    have hee_iy : ∀ (ν : ℚ) (y : ℝ),
        ee ((ν : ℂ) * ((y : ℂ) * I)) = ((Real.exp (-2 * π * (ν : ℝ) * y) : ℝ) : ℂ) := by
      intro ν y
      unfold ee
      rw [Complex.ofReal_exp]
      congr 1
      have hνc : ((ν : ℂ) : ℂ) = ((ν : ℝ) : ℂ) := by norm_cast
      rw [hνc]
      push_cast
      linear_combination (2 * π * (ν : ℂ) * (y : ℂ)) * I_sq
    let R : Finset ℚ := S.erase ν₀
    have htail_lim : Tendsto (fun y : ℝ ↦
        ∑ ν ∈ R, ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y)) atTop (𝓝 0) := by
      have hterm : ∀ ν ∈ R, Tendsto (fun y : ℝ ↦
          ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y)) atTop (𝓝 0) := by
        intro ν hνR
        have hνS : ν ∈ S := Finset.mem_of_mem_erase hνR
        have hν_ne : ν ≠ ν₀ := Finset.ne_of_mem_erase hνR
        have hν_gt : ν₀ < ν := lt_of_le_of_ne (Finset.min'_le S ν hνS) hν_ne.symm
        have hgap : 0 < 2 * π * ((ν : ℝ) - (ν₀ : ℝ)) := by
          have : (ν₀ : ℝ) < (ν : ℝ) := by exact_mod_cast hν_gt
          have := Real.pi_pos
          nlinarith
        have h1 : Tendsto (fun y : ℝ ↦ -(2 * π * ((ν : ℝ) - (ν₀ : ℝ))) * y) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap) tendsto_id
        have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y)) atTop (𝓝 0) := by
          convert Real.tendsto_exp_atBot.comp h1 using 1
          ext y; simp only [Function.comp_apply]; congr 1; ring
        simpa using h2.const_mul ‖k ν‖
      suffices ∀ T : Finset ℚ, (∀ ν ∈ T, Tendsto (fun y : ℝ ↦
          ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y)) atTop (𝓝 0)) →
          Tendsto (fun y : ℝ ↦ ∑ ν ∈ T, ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y))
            atTop (𝓝 0) from this R hterm
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 := hT a (Finset.mem_insert_self a s)
        have h2 := ih (fun ν hν ↦ hT ν (Finset.mem_insert_of_mem hν))
        simpa [Finset.sum_insert ha] using h1.add h2
    have htail_ev : ∀ᶠ y : ℝ in atTop,
        ∑ ν ∈ R, ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) < ‖k ν₀‖ / 2 :=
      htail_lim.eventually (gt_mem_nhds hpos)
    obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.mp htail_ev
    let y : ℝ := max 1 (max y₀ y₁)
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hy_ge0 : y₀ ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
    have hy_ge1 : y₁ ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
    let w : ℍ := ⟨(y : ℂ) * I, by simp [hy_pos]⟩
    have hsmall : ‖∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ))‖ < ‖k ν₀‖ / 2 := by
      rw [← hsum_eq w]
      exact hy₀ w (by simpa [w] using hy_ge0)
    have hexp_le1 : Real.exp (2 * π * (ν₀ : ℝ) * y) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hν₀R : (ν₀ : ℝ) ≤ 0 := by exact_mod_cast hν₀_le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hν₀R) hy_pos.le
    have hscaled : ‖((Real.exp (2 * π * (ν₀ : ℝ) * y) : ℝ) : ℂ) *
        ∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ))‖ < ‖k ν₀‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (2 * π * (ν₀ : ℝ) * y) * ‖∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ))‖
          ≤ 1 * ‖∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ))‖ :=
            mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg _)
        _ < ‖k ν₀‖ / 2 := by simpa using hsmall
    have hexpand : ((Real.exp (2 * π * (ν₀ : ℝ) * y) : ℝ) : ℂ) *
        ∑ ν ∈ S, k ν * ee ((ν : ℂ) * (w : ℂ)) =
        k ν₀ + ∑ ν ∈ R, k ν * ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hν₀_mem]
      congr 1
      · change ((Real.exp (2 * π * (ν₀ : ℝ) * y) : ℝ) : ℂ) *
            (k ν₀ * ee ((ν₀ : ℂ) * ((y : ℂ) * I))) = k ν₀
        rw [hee_iy, mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add]
        have : 2 * π * (ν₀ : ℝ) * y + -2 * π * (ν₀ : ℝ) * y = 0 := by ring
        rw [this, Real.exp_zero, Complex.ofReal_one, mul_one]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        change ((Real.exp (2 * π * (ν₀ : ℝ) * y) : ℝ) : ℂ) *
            (k ν * ee ((ν : ℂ) * ((y : ℂ) * I))) =
            k ν * ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)
        rw [hee_iy, mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
    rw [hexpand] at hscaled
    have htri : ‖k ν₀‖ - ‖∑ ν ∈ R, k ν *
        ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)‖ ≤
        ‖k ν₀ + ∑ ν ∈ R, k ν *
          ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le (k ν₀) (-(∑ ν ∈ R, k ν *
        ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)))
      simpa [sub_neg_eq_add] using this
    have htail_bd : ‖∑ ν ∈ R, k ν *
        ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)‖ < ‖k ν₀‖ / 2 := by
      calc ‖∑ ν ∈ R, k ν * ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)‖
          ≤ ∑ ν ∈ R, ‖k ν * ((Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ ν ∈ R, ‖k ν‖ * Real.exp (-2 * π * ((ν : ℝ) - (ν₀ : ℝ)) * y) := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ < ‖k ν₀‖ / 2 := hy₁ y hy_ge1
    linarith
  refine ⟨huniq, fun u σ E₁ E₂ p₁ p₂ h₁ h₂ ν hν ↦ ?_⟩
  obtain ⟨hE₁, ε₁, y₁, C₁, hε₁, hy₁, hC₁, hb₁⟩ := h₁
  obtain ⟨hE₂, ε₂, y₂, C₂, hε₂, hy₂, hC₂, hb₂⟩ := h₂
  let E : Finset ℚ := E₁ ∪ E₂
  let k : ℚ → ℂ := fun μ ↦ (if μ ∈ E₁ then p₁ μ else 0) - (if μ ∈ E₂ then p₂ μ else 0)
  have hE : ∀ μ ∈ E, μ ≤ 0 := fun μ hμ ↦ by
    rcases Finset.mem_union.mp hμ with h | h
    · exact hE₁ μ h
    · exact hE₂ μ h
  have hvan : ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ w : ℍ, y₀ ≤ (w : ℂ).im →
      ‖∑ μ ∈ E, k μ * ee ((μ : ℂ) * (w : ℂ))‖ < ε := by
    intro ε hε
    let δ : ℝ := min ε₁ ε₂
    have hδ : 0 < δ := lt_min hε₁ hε₂
    have hlim : Tendsto (fun y : ℝ ↦ (C₁ + C₂) * Real.exp (-δ * y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ (-δ) * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id
      simpa [neg_mul] using (Real.tendsto_exp_atBot.comp h1).const_mul (C₁ + C₂)
    obtain ⟨y₃, hy₃⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max y₃ (max y₁ y₂), fun w hw ↦ ?_⟩
    have hw1 : y₁ ≤ (w : ℂ).im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw2 : y₂ ≤ (w : ℂ).im := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)
    have hw3 : y₃ ≤ (w : ℂ).im := le_trans (le_max_left _ _) hw
    have hsumE : ∑ μ ∈ E, k μ * ee ((μ : ℂ) * (w : ℂ)) =
        (∑ μ ∈ E₁, p₁ μ * ee ((μ : ℂ) * (w : ℂ))) -
        (∑ μ ∈ E₂, p₂ μ * ee ((μ : ℂ) * (w : ℂ))) := by
      simp_rw [k, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      congr 1
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
    rw [hsumE]
    have hrew : (∑ μ ∈ E₁, p₁ μ * ee ((μ : ℂ) * (w : ℂ))) -
        (∑ μ ∈ E₂, p₂ μ * ee ((μ : ℂ) * (w : ℂ))) =
        (slashHalf u σ w - ∑ μ ∈ E₂, p₂ μ * ee ((μ : ℂ) * (w : ℂ))) -
        (slashHalf u σ w - ∑ μ ∈ E₁, p₁ μ * ee ((μ : ℂ) * (w : ℂ))) := by ring
    rw [hrew]
    have h1 := hb₁ w hw1
    have h2 := hb₂ w hw2
    have he1 : Real.exp (-ε₁ * (w : ℂ).im) ≤ Real.exp (-δ * (w : ℂ).im) := by
      apply Real.exp_le_exp.mpr
      have := min_le_left ε₁ ε₂
      have := w.im_pos
      nlinarith
    have he2 : Real.exp (-ε₂ * (w : ℂ).im) ≤ Real.exp (-δ * (w : ℂ).im) := by
      apply Real.exp_le_exp.mpr
      have := min_le_right ε₁ ε₂
      have := w.im_pos
      nlinarith
    have hlt := hy₃ (w : ℂ).im hw3
    calc ‖(slashHalf u σ w - ∑ μ ∈ E₂, p₂ μ * ee ((μ : ℂ) * (w : ℂ))) -
            (slashHalf u σ w - ∑ μ ∈ E₁, p₁ μ * ee ((μ : ℂ) * (w : ℂ)))‖
        ≤ ‖slashHalf u σ w - ∑ μ ∈ E₂, p₂ μ * ee ((μ : ℂ) * (w : ℂ))‖ +
            ‖slashHalf u σ w - ∑ μ ∈ E₁, p₁ μ * ee ((μ : ℂ) * (w : ℂ))‖ := norm_sub_le _ _
      _ ≤ C₂ * Real.exp (-ε₂ * (w : ℂ).im) + C₁ * Real.exp (-ε₁ * (w : ℂ).im) := add_le_add h2 h1
      _ ≤ C₂ * Real.exp (-δ * (w : ℂ).im) + C₁ * Real.exp (-δ * (w : ℂ).im) :=
          add_le_add (mul_le_mul_of_nonneg_left he2 hC₂.le) (mul_le_mul_of_nonneg_left he1 hC₁.le)
      _ = (C₁ + C₂) * Real.exp (-δ * (w : ℂ).im) := by ring
      _ < ε := hlt
  exact sub_eq_zero.mp (huniq E k hE hvan ν hν)

/-- Helper: rational affine map `τ ↦ (A τ + B) / D` on `ℍ` for `A, D > 0`, `B ∈ ℤ`. -/
noncomputable def affineUHP (A D : ℕ) (B : ℤ) (hA : 0 < A) (hD : 0 < D) (τ : ℍ) : ℍ :=
  ⟨((A : ℂ) * (τ : ℂ) + (B : ℂ)) / (D : ℂ), by
    have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr hA
    have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    rw [← Complex.ofReal_natCast D, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, Complex.intCast_im, add_zero]
    exact div_pos (mul_pos hA' τ.im_pos) hD'⟩

/-- Largest pole order `μ = max({0} ∪ {-ν : ν ∈ E, C(ν) ≠ 0})` of a principal part. -/
noncomputable def maxPoleOrder (E : Finset ℚ) (C : ℚ → ℂ) : ℚ :=
  letI := Classical.decPred (fun ν : ℚ ↦ C ν ≠ 0)
  (insert (0 : ℚ) ((E.filter (fun ν ↦ C ν ≠ 0)).image (fun ν ↦ -ν))).max'
    (Finset.insert_nonempty _ _)

/-- Helper: `sqrtBranch (r * w) = √r * sqrtBranch w` for real `r > 0` and any `w : ℂ`. -/
private lemma sqrtBranch_ofReal_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    sqrtBranch ((r : ℂ) * w) = ((Real.sqrt r : ℝ) : ℂ) * sqrtBranch w := by
  by_cases hw : w = 0
  · simp [hw, sqrtBranch]
  · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [MockTheta.LerchSums.sqrtBranch_eq_exp (mul_ne_zero hrC hw),
      MockTheta.LerchSums.sqrtBranch_eq_exp hw,
      Complex.log_ofReal_mul hr hw, add_div, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
    ring_nf

/-- Helper: integer `2×2` upper-triangular factorization `!![A, B; 0, D] * σ = σ' * !![g, B'; 0, D']`
with `g * D' = A * D`, giving both the `ℍ`-action and automorphy-factor relation for `affineUHP`. -/
private lemma affineUHP_matrix_factor (A D : ℕ) (B : ℤ) (hA : 0 < A) (hD : 0 < D) (σ : SL(2, ℤ)) :
    ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (B' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = A * D ∧
      (∀ w : ℍ, affineUHP A D B hA hD (σ • w) = σ' • affineUHP g D' B' hg hD' w) ∧
      (∀ w : ℍ,
        (σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) + (σ' 1 1 : ℂ) =
          (((D : ℝ) / (D' : ℝ) : ℝ) : ℂ) * ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) := by
  let p : ℤ := (A : ℤ) * σ 0 0 + B * σ 1 0
  let q : ℤ := (D : ℤ) * σ 1 0
  let p2 : ℤ := (A : ℤ) * σ 0 1 + B * σ 1 1
  let q2 : ℤ := (D : ℤ) * σ 1 1
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have h := σ.2; rw [Matrix.det_fin_two] at h; exact h
  have hdetM : p * q2 - p2 * q = (A : ℤ) * (D : ℤ) := by
    dsimp only [p, q, p2, q2]
    linear_combination (A : ℤ) * (D : ℤ) * hdetσ
  let g : ℕ := Int.gcd p q
  have hg : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hp0 : p = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
    have hq0 : q = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
    rw [hp0, hq0] at hdetM
    have hAD : (0 : ℤ) < (A : ℤ) * (D : ℤ) := by positivity
    linarith
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hgq : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  let p' : ℤ := p / (g : ℤ)
  let q' : ℤ := q / (g : ℤ)
  have hp_eq : (g : ℤ) * p' = p := Int.mul_ediv_cancel' hgp
  have hq_eq : (g : ℤ) * q' = q := Int.mul_ediv_cancel' hgq
  let s : ℤ := Int.gcdA p q
  let r : ℤ := -Int.gcdB p q
  have hbez : p' * s - q' * r = 1 := by
    have h1 : (g : ℤ) = p * s + q * (-r) := by
      dsimp only [g, s, r]
      simpa [neg_neg] using Int.gcd_eq_gcd_ab p q
    have h2 : (g : ℤ) * (p' * s - q' * r) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (p' * s - q' * r)
          = ((g : ℤ) * p') * s + ((g : ℤ) * q') * (-r) := by ring
        _ = p * s + q * (-r) := by rw [hp_eq, hq_eq]
        _ = (g : ℤ) := h1.symm
        _ = (g : ℤ) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg.ne') h2
  let σ' : SL(2, ℤ) := ⟨!![p', r; q', s], by rw [Matrix.det_fin_two_of]; linarith [hbez]⟩
  let B' : ℤ := s * p2 - r * q2
  let D'Z : ℤ := -q' * p2 + p' * q2
  have hgD'Z : (g : ℤ) * D'Z = (A : ℤ) * (D : ℤ) := by
    dsimp only [D'Z]
    calc (g : ℤ) * (-q' * p2 + p' * q2)
        = ((g : ℤ) * p') * q2 - p2 * ((g : ℤ) * q') := by ring
      _ = p * q2 - p2 * q := by rw [hp_eq, hq_eq]
      _ = (A : ℤ) * (D : ℤ) := hdetM
  have hD'Z_pos : 0 < D'Z := by
    have hAD : (0 : ℤ) < (A : ℤ) * (D : ℤ) := by positivity
    have hgZ : (0 : ℤ) < (g : ℤ) := by positivity
    nlinarith
  let D' : ℕ := D'Z.toNat
  have hD'_cast : (D' : ℤ) = D'Z := Int.toNat_of_nonneg hD'Z_pos.le
  have hD' : 0 < D' := by omega
  have hgD' : g * D' = A * D := by
    have : ((g * D' : ℕ) : ℤ) = ((A * D : ℕ) : ℤ) := by
      push_cast; rw [hD'_cast, hgD'Z]
    exact_mod_cast this
  have htop2 : p' * B' + r * (D' : ℤ) = p2 := by
    rw [hD'_cast]; dsimp only [B', D'Z]; linear_combination p2 * hbez
  have hbot2 : q' * B' + s * (D' : ℤ) = q2 := by
    rw [hD'_cast]; dsimp only [B', D'Z]; linear_combination q2 * hbez
  refine ⟨σ', g, D', B', hg, hD', hgD', fun w ↦ ?_, fun w ↦ ?_⟩
  · apply UpperHalfPlane.ext
    have hj_ne : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ w
    have hj'_ne : (σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) + (σ' 1 1 : ℂ) ≠ 0 :=
      MockTheta.LerchSums.j_ne_zero σ' (affineUHP g D' B' hg hD' w)
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    change ((A : ℂ) * ((σ • w : ℍ) : ℂ) + (B : ℂ)) / (D : ℂ) =
      ((σ' • affineUHP g D' B' hg hD' w : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((A : ℂ) * (((σ 0 0 : ℂ) * (w : ℂ) + (σ 0 1 : ℂ)) /
        ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) + (B : ℂ)) / (D : ℂ) =
      ((p' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (r : ℂ)) /
        ((q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ))
    have hq_den : (q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ) ≠ 0 := by
      simpa [σ', affineUHP] using hj'_ne
    have hp_eqC : (g : ℂ) * (p' : ℂ) = (p : ℂ) := by exact_mod_cast hp_eq
    have hq_eqC : (g : ℂ) * (q' : ℂ) = (q : ℂ) := by exact_mod_cast hq_eq
    have htop2C : (p' : ℂ) * (B' : ℂ) + (r : ℂ) * (D' : ℂ) = (p2 : ℂ) := by exact_mod_cast htop2
    have hbot2C : (q' : ℂ) * (B' : ℂ) + (s : ℂ) * (D' : ℂ) = (q2 : ℂ) := by exact_mod_cast hbot2
    have hpC : (p : ℂ) = (A : ℂ) * (σ 0 0 : ℂ) + (B : ℂ) * (σ 1 0 : ℂ) := by
      dsimp only [p]; push_cast; ring
    have hqC : (q : ℂ) = (D : ℂ) * (σ 1 0 : ℂ) := by dsimp only [q]; push_cast; ring
    have hp2C : (p2 : ℂ) = (A : ℂ) * (σ 0 1 : ℂ) + (B : ℂ) * (σ 1 1 : ℂ) := by
      dsimp only [p2]; push_cast; ring
    have hq2C : (q2 : ℂ) = (D : ℂ) * (σ 1 1 : ℂ) := by dsimp only [q2]; push_cast; ring
    have hnum_eq : (p' : ℂ) * ((g : ℂ) * (w : ℂ) + (B' : ℂ)) + (r : ℂ) * (D' : ℂ) =
        (p : ℂ) * (w : ℂ) + (p2 : ℂ) := by
      linear_combination (w : ℂ) * hp_eqC + htop2C
    have hden_eq : (q' : ℂ) * ((g : ℂ) * (w : ℂ) + (B' : ℂ)) + (s : ℂ) * (D' : ℂ) =
        (q : ℂ) * (w : ℂ) + (q2 : ℂ) := by
      linear_combination (w : ℂ) * hq_eqC + hbot2C
    have hden_ne : (q : ℂ) * (w : ℂ) + (q2 : ℂ) ≠ 0 := by
      rw [hqC, hq2C, mul_assoc, ← mul_add]; exact mul_ne_zero hD_ne hj_ne
    have hrhs : ((p' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (r : ℂ)) /
        ((q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ)) =
        ((p : ℂ) * (w : ℂ) + (p2 : ℂ)) / ((q : ℂ) * (w : ℂ) + (q2 : ℂ)) := by
      rw [div_eq_div_iff hq_den hden_ne]
      field_simp [hD'_ne]
      linear_combination ((q : ℂ) * (w : ℂ) + (q2 : ℂ)) * hnum_eq -
        ((p : ℂ) * (w : ℂ) + (p2 : ℂ)) * hden_eq
    rw [hrhs]
    have hden_ne' : (D : ℂ) * (σ 1 0 : ℂ) * (w : ℂ) + (D : ℂ) * (σ 1 1 : ℂ) ≠ 0 := by
      rw [mul_assoc, ← mul_add]; exact mul_ne_zero hD_ne hj_ne
    rw [hpC, hp2C, hqC, hq2C, div_eq_div_iff hD_ne hden_ne']
    have hj_ne' : (w : ℂ) * (σ 1 0 : ℂ) + (σ 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
    field_simp [hj_ne, hj_ne']
    ring
  · have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    have hq_eqC : (g : ℂ) * (q' : ℂ) = (q : ℂ) := by exact_mod_cast hq_eq
    have hbot2C : (q' : ℂ) * (B' : ℂ) + (s : ℂ) * (D' : ℂ) = (q2 : ℂ) := by exact_mod_cast hbot2
    have hqC : (q : ℂ) = (D : ℂ) * (σ 1 0 : ℂ) := by dsimp only [q]; push_cast; ring
    have hq2C : (q2 : ℂ) = (D : ℂ) * (σ 1 1 : ℂ) := by dsimp only [q2]; push_cast; ring
    change (q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ) =
      (((D : ℝ) / (D' : ℝ) : ℝ) : ℂ) * ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))
    push_cast
    field_simp [hD'_ne]
    linear_combination (w : ℂ) * hq_eqC + hbot2C + (w : ℂ) * hqC + hq2C

/-- Helper: `HasFinitePrincipalPartAt` for a holomorphic `q`-series at `σ = 1`. -/
private lemma hasFinitePrincipalPartAt_one_holo (Φ : ℂ → ℂ) (ν₀ : ℚ) (N : ℕ) (hN : 0 < N)
    (hΦ : DifferentiableOn ℂ Φ {z : ℂ | ‖z‖ < 1}) :
    ∃ E p, HasFinitePrincipalPartAt
      (fun w : ℍ ↦ ee ((ν₀ : ℂ) * (w : ℂ)) * Φ (ee ((w : ℂ) / (N : ℂ)))) 1 E p := by
  classical
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_posQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  let R : NNReal := ⟨1 / 2, by norm_num⟩
  have hR_pos : (0 : NNReal) < R := NNReal.coe_lt_coe.mp (by change (0 : ℝ) < 1 / 2; norm_num)
  have hsub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ {z : ℂ | ‖z‖ < 1} := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    change ‖z‖ < 1
    have : (R : ℝ) = 1 / 2 := rfl
    linarith
  have hfp : HasFPowerSeriesOnBall Φ (cauchyPowerSeries Φ 0 (R : ℝ)) 0 (R : ENNReal) :=
    (hΦ.mono hsub).hasFPowerSeriesOnBall hR_pos
  set ps := cauchyPowerSeries Φ 0 (R : ℝ)
  let a : ℕ → ℂ := fun n ↦ ps.coeff n
  let r : NNReal := ⟨1 / 4, by norm_num⟩
  have hr_lt_R : r < R := NNReal.coe_lt_coe.mp (by change (1 / 4 : ℝ) < 1 / 2; norm_num)
  have hr_lt : (r : ENNReal) < ps.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr_lt_R) hfp.r_le
  have hsum_norm : Summable (fun n : ℕ ↦ ‖a n‖ * ((r : ℝ) ^ n)) := by
    refine (ps.summable_norm_mul_pow hr_lt).of_nonneg_of_le
      (fun n ↦ by positivity) (fun n ↦ ?_)
    have hcoeff : ‖a n‖ ≤ ‖ps n‖ := by
      have hle := (ps n).le_opNorm (fun _ : Fin n ↦ (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at hle
      exact hle
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  -- Choose cutoff `M : ℕ` so `ν₀ + n / N ≤ 0` for `n < M` and `ν₀ + M / N > 0`.
  let M : ℕ := if ν₀ ≤ 0 then Nat.floor (-ν₀ * (N : ℚ)) + 1 else 0
  have hM_le : ∀ n : ℕ, n < M → ν₀ + (n : ℚ) / (N : ℚ) ≤ 0 := by
    intro n hn
    by_cases hν : ν₀ ≤ 0
    · simp only [M, hν, ↓reduceIte] at hn
      have h1 : n ≤ Nat.floor (-ν₀ * (N : ℚ)) := Nat.lt_succ_iff.mp hn
      have h2 : (n : ℚ) ≤ -ν₀ * (N : ℚ) :=
        le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (mul_nonneg (neg_nonneg.mpr hν) hN_posQ.le))
      have h3 : (n : ℚ) / (N : ℚ) ≤ -ν₀ := (div_le_iff₀ hN_posQ).mpr h2
      linarith
    · simp only [M, hν, ↓reduceIte] at hn; omega
  have hM_posQ : 0 < ν₀ + (M : ℚ) / (N : ℚ) := by
    by_cases hν : ν₀ ≤ 0
    · simp only [M, hν, ↓reduceIte]
      have h1 : -ν₀ * (N : ℚ) < ((Nat.floor (-ν₀ * (N : ℚ)) + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.lt_floor_add_one (-ν₀ * (N : ℚ))
      have h2 : -ν₀ < ((Nat.floor (-ν₀ * (N : ℚ)) + 1 : ℕ) : ℚ) / (N : ℚ) :=
        (lt_div_iff₀ hN_posQ).mpr h1
      linarith
    · have hν' : 0 < ν₀ := lt_of_not_ge hν
      simp only [M, not_le.mpr hν', ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
      exact hν'
  have hM_posR : (0 : ℝ) < (ν₀ : ℝ) + (M : ℝ) / (N : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hM_posQ
    simpa using h
  let idx : ℕ → ℚ := fun n ↦ ν₀ + (n : ℚ) / (N : ℚ)
  have hidx_inj : Function.Injective idx := fun n₁ n₂ h ↦ by
    dsimp only [idx] at h
    have h1 : (n₁ : ℚ) / (N : ℚ) = (n₂ : ℚ) / (N : ℚ) := by linarith
    have h2 : (n₁ : ℚ) = (n₂ : ℚ) := (div_left_inj₀ hN_posQ.ne').mp h1
    exact_mod_cast h2
  let E : Finset ℚ := (Finset.range M).image idx
  let p : ℚ → ℂ := fun ν ↦
    if h : ∃ n : ℕ, idx n = ν then a (Classical.choose h) else 0
  have hp_idx : ∀ n : ℕ, p (idx n) = a n := fun n ↦ by
    have hex : ∃ k : ℕ, idx k = idx n := ⟨n, rfl⟩
    dsimp only [p]
    rw [dif_pos hex, hidx_inj (Classical.choose_spec hex)]
  -- Tail summability for `k ↦ ‖a (k + M)‖ * (1/4)^k`
  have htail_sum : Summable (fun k : ℕ ↦ ‖a (k + M)‖ * ((r : ℝ) ^ k)) := by
    have h1 : Summable (fun k : ℕ ↦ ‖a (k + M)‖ * ((r : ℝ) ^ (k + M))) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖a n‖ * ((r : ℝ) ^ n)) M).mpr hsum_norm
    have hr_pos : (0 : ℝ) < (r : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
    have hrM : (0 : ℝ) < (r : ℝ) ^ M := pow_pos hr_pos M
    have h2 := h1.mul_right (((r : ℝ) ^ M)⁻¹)
    refine h2.congr fun k ↦ ?_
    rw [pow_add, mul_assoc, mul_inv_cancel_right₀ hrM.ne']
  let B : ℝ := ∑' k : ℕ, ‖a (k + M)‖ * ((r : ℝ) ^ k)
  have hB_nn : 0 ≤ B := tsum_nonneg fun k ↦ by positivity
  refine ⟨E, p, ?_, 2 * π * ((ν₀ : ℝ) + (M : ℝ) / (N : ℝ)), (N : ℝ), B + 1,
    by positivity, hN_posR, by linarith, fun w hw ↦ ?_⟩
  · intro ν hν
    rcases Finset.mem_image.mp hν with ⟨n, hn, rfl⟩
    exact hM_le n (Finset.mem_range.mp hn)
  · -- Rewrite `slashHalf · 1 w`
    have hslash1 : slashHalf (fun u : ℍ ↦ ee ((ν₀ : ℂ) * (u : ℂ)) * Φ (ee ((u : ℂ) / (N : ℂ)))) 1 w =
        ee ((ν₀ : ℂ) * (w : ℂ)) * Φ (ee ((w : ℂ) / (N : ℂ))) := by
      unfold slashHalf
      have h10 : ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by simp
      have h11 : ((1 : SL(2, ℤ)) 1 1 : ℂ) = 1 := by simp
      have hsq1 : sqrtBranch (1 : ℂ) = 1 := by
        apply MockTheta.LerchSums.sqrtBranch_eq_of_sq <;> simp
      rw [h10, h11, zero_mul, zero_add, hsq1, inv_one, one_mul, one_smul]
    rw [hslash1]
    set z : ℂ := ee ((w : ℂ) / (N : ℂ))
    have hnorm_z : ‖z‖ = Real.exp (-2 * π * (w : ℂ).im / (N : ℝ)) := by
      dsimp only [z, ee]
      rw [Complex.norm_exp]
      congr 1
      have hdiv : ((w : ℂ) / (N : ℂ)).im = (w : ℂ).im / (N : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
      simp [Complex.mul_re, Complex.mul_im, hdiv]; ring
    have hz_le_r : ‖z‖ ≤ (r : ℝ) := by
      rw [hnorm_z]
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hfrac : 1 ≤ (w : ℂ).im / (N : ℝ) := (one_le_div hN_posR).mpr hw
      have h1 : Real.exp (-2 * π * (w : ℂ).im / (N : ℝ)) ≤ Real.exp (-6) := by
        apply Real.exp_le_exp.mpr
        rw [show -2 * π * (w : ℂ).im / (N : ℝ) = -2 * π * ((w : ℂ).im / (N : ℝ)) by ring]
        nlinarith
      have h2 : Real.exp (-6 : ℝ) ≤ (r : ℝ) := by
        change Real.exp (-6 : ℝ) ≤ 1 / 4
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
        have := Real.add_one_le_exp (6 : ℝ)
        linarith
      exact h1.trans h2
    have hz_ball : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt : ‖z‖ < (R : ℝ) := lt_of_le_of_lt hz_le_r (NNReal.coe_lt_coe.mpr hr_lt_R)
      rw [eNorm_eq_nnNorm]
      exact_mod_cast hlt
    have hhas : HasSum (fun n : ℕ ↦ a n * z ^ n) (Φ z) := by
      have h0 := hfp.hasSum hz_ball
      rw [zero_add] at h0
      refine h0.congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    have htail : HasSum (fun k : ℕ ↦ a (k + M) * z ^ (k + M))
        (Φ z - ∑ n ∈ Finset.range M, a n * z ^ n) :=
      (hasSum_nat_add_iff' M).mpr hhas
    have hsumE : ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ)) =
        ee ((ν₀ : ℂ) * (w : ℂ)) * ∑ n ∈ Finset.range M, a n * z ^ n := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hidx_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hp_idx n]
      have hpow : z ^ n = ee (((n : ℂ) / (N : ℂ)) * (w : ℂ)) := by
        dsimp only [z, ee]
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hee : ee (((idx n : ℚ) : ℂ) * (w : ℂ)) =
          ee ((ν₀ : ℂ) * (w : ℂ)) * ee (((n : ℂ) / (N : ℂ)) * (w : ℂ)) := by
        dsimp only [idx, ee]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hee, hpow]; ring
    rw [hsumE, ← mul_sub, ← htail.tsum_eq]
    have hpull : (∑' k : ℕ, a (k + M) * z ^ (k + M)) =
        z ^ M * ∑' k : ℕ, a (k + M) * z ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_add]; ring
    rw [hpull, norm_mul, norm_mul, norm_pow, hnorm_z, ← Real.exp_nat_mul]
    have hnorm_e0 : ‖ee ((ν₀ : ℂ) * (w : ℂ))‖ = Real.exp (-2 * π * (ν₀ : ℝ) * (w : ℂ).im) := by
      dsimp only [ee]; rw [Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hnorm_e0, ← mul_assoc, ← Real.exp_add]
    have hexp_eq : -2 * π * (ν₀ : ℝ) * (w : ℂ).im + (M : ℕ) * (-2 * π * (w : ℂ).im / (N : ℝ)) =
        -(2 * π * ((ν₀ : ℝ) + (M : ℝ) / (N : ℝ))) * (w : ℂ).im := by ring
    rw [hexp_eq, mul_comm (Real.exp _)]
    have htail_le : ‖∑' k : ℕ, a (k + M) * z ^ k‖ ≤ B := by
      have hsum_z : Summable (fun k : ℕ ↦ ‖a (k + M) * z ^ k‖) := by
        refine htail_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le_r k) (norm_nonneg _)
      calc ‖∑' k : ℕ, a (k + M) * z ^ k‖
          ≤ ∑' k : ℕ, ‖a (k + M) * z ^ k‖ := norm_tsum_le_tsum_norm hsum_z
        _ ≤ ∑' k : ℕ, ‖a (k + M)‖ * ((r : ℝ) ^ k) := by
            refine hsum_z.tsum_le_tsum (fun k ↦ ?_) htail_sum
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le_r k) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Lemma 7.7.18** (`p6:lem:cuspclosure`). `HasFinitePrincipalParts` is closed under linear
combinations, `(a)` holomorphic `q`-series at `σ = 1`, `(b)` rational affine maps `(A τ + B) / D`,
`(c)` `T`/`S`-closed vectors, and `(d)` weight-`1/2` eta quotients. -/
theorem HasFinitePrincipalParts.closure :
    (∀ (u v : ℍ → ℂ) (c : ℂ), HasFinitePrincipalParts u → HasFinitePrincipalParts v →
      HasFinitePrincipalParts (fun τ ↦ c * u τ + v τ)) ∧
    (∀ (Φ : ℂ → ℂ) (ν₀ : ℚ) (N : ℕ), 0 < N → DifferentiableOn ℂ Φ {z : ℂ | ‖z‖ < 1} →
      ∃ E p, HasFinitePrincipalPartAt
        (fun w : ℍ ↦ ee ((ν₀ : ℂ) * (w : ℂ)) * Φ (ee ((w : ℂ) / (N : ℂ)))) 1 E p) ∧
    (∀ (u : ℍ → ℂ) (A D : ℕ) (B : ℤ) (hA : 0 < A) (hD : 0 < D),
      HasFinitePrincipalParts u →
      HasFinitePrincipalParts (fun τ : ℍ ↦ u (affineUHP A D B hA hD τ))) ∧
    (∀ {s : ℕ} (H : ℍ → Fin s → ℂ) (ρT ρS : Matrix (Fin s) (Fin s) ℂ),
      (∀ (k : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w k) ModularGroup.T τ = (ρT *ᵥ H τ) k) →
      (∀ (k : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w k) ModularGroup.S τ = (ρS *ᵥ H τ) k) →
      (∀ k : Fin s, ∃ E p, HasFinitePrincipalPartAt (fun w ↦ H w k) 1 E p) →
      ∀ k : Fin s, HasFinitePrincipalParts (fun w ↦ H w k)) ∧
    (∀ {l : ℕ} (m : Fin l → ℕ) (hm : ∀ i, 0 < m i) (e : Fin l → ℤ) (he : ∑ i, e i = 1),
      HasFinitePrincipalParts
        (fun τ : ℍ ↦ ∏ i : Fin l, LerchSums.eta ((m i : ℂ) * (τ : ℂ)) ^ (e i))) := by
  -- Helper: linear combination of `HasFinitePrincipalPartAt` at a fixed `σ`
  have hlin_at : ∀ (u v : ℍ → ℂ) (c : ℂ) (σ : SL(2, ℤ)) (Eu Ev : Finset ℚ) (pu pv : ℚ → ℂ),
      HasFinitePrincipalPartAt u σ Eu pu → HasFinitePrincipalPartAt v σ Ev pv →
      ∃ E p, HasFinitePrincipalPartAt (fun τ ↦ c * u τ + v τ) σ E p := by
    intro u v c σ Eu Ev pu pv hu hv
    obtain ⟨hEu, εu, yu, Cu, hεu, hyu, hCu, hbu⟩ := hu
    obtain ⟨hEv, εv, yv, Cv, hεv, hyv, hCv, hbv⟩ := hv
    let E : Finset ℚ := Eu ∪ Ev
    let p : ℚ → ℂ := fun ν ↦ c * (if ν ∈ Eu then pu ν else 0) + (if ν ∈ Ev then pv ν else 0)
    refine ⟨E, p, ?_, min εu εv, max yu yv, ‖c‖ * Cu + Cv + 1,
      lt_min hεu hεv, lt_of_lt_of_le hyu (le_max_left _ _), by positivity, fun w hw ↦ ?_⟩
    · intro ν hν
      rcases Finset.mem_union.mp hν with h | h
      · exact hEu ν h
      · exact hEv ν h
    · have hslash : slashHalf (fun τ ↦ c * u τ + v τ) σ w =
          c * slashHalf u σ w + slashHalf v σ w := by
        unfold slashHalf; ring
      have hsum : ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ)) =
          c * (∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ))) +
            ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ)) := by
        simp_rw [p, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul]
        congr 1
        · congr 1
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
      rw [hslash, hsum]
      have hrew : (c * slashHalf u σ w + slashHalf v σ w) -
          (c * (∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ))) +
            ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ))) =
          c * (slashHalf u σ w - ∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ))) +
            (slashHalf v σ w - ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ))) := by ring
      rw [hrew]
      have h1 := hbu w (le_trans (le_max_left _ _) hw)
      have h2 := hbv w (le_trans (le_max_right _ _) hw)
      have hwim : 0 < (w : ℂ).im := w.im_pos
      have he1 : Real.exp (-εu * (w : ℂ).im) ≤ Real.exp (-min εu εv * (w : ℂ).im) := by
        apply Real.exp_le_exp.mpr
        have := min_le_left εu εv; nlinarith
      have he2 : Real.exp (-εv * (w : ℂ).im) ≤ Real.exp (-min εu εv * (w : ℂ).im) := by
        apply Real.exp_le_exp.mpr
        have := min_le_right εu εv; nlinarith
      calc ‖c * (slashHalf u σ w - ∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ))) +
              (slashHalf v σ w - ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ)))‖
          ≤ ‖c * (slashHalf u σ w - ∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ)))‖ +
              ‖slashHalf v σ w - ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ))‖ := norm_add_le _ _
        _ = ‖c‖ * ‖slashHalf u σ w - ∑ ν ∈ Eu, pu ν * ee ((ν : ℂ) * (w : ℂ))‖ +
              ‖slashHalf v σ w - ∑ ν ∈ Ev, pv ν * ee ((ν : ℂ) * (w : ℂ))‖ := by rw [norm_mul]
        _ ≤ ‖c‖ * (Cu * Real.exp (-εu * (w : ℂ).im)) + Cv * Real.exp (-εv * (w : ℂ).im) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg c)) h2
        _ ≤ ‖c‖ * (Cu * Real.exp (-min εu εv * (w : ℂ).im)) +
              Cv * Real.exp (-min εu εv * (w : ℂ).im) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hCu.le) (norm_nonneg c))
              (mul_le_mul_of_nonneg_left he2 hCv.le)
        _ ≤ (‖c‖ * Cu + Cv + 1) * Real.exp (-min εu εv * (w : ℂ).im) := by
            have := Real.exp_pos (-min εu εv * (w : ℂ).im); nlinarith
  -- Conjunct 1: linear combinations
  have h1 : ∀ (u v : ℍ → ℂ) (c : ℂ), HasFinitePrincipalParts u → HasFinitePrincipalParts v →
      HasFinitePrincipalParts (fun τ ↦ c * u τ + v τ) := fun u v c hu hv σ ↦ by
    obtain ⟨Eu, pu, hpu⟩ := hu σ
    obtain ⟨Ev, pv, hpv⟩ := hv σ
    exact hlin_at u v c σ Eu Ev pu pv hpu hpv
  -- Conjunct 2: holomorphic q-series at σ = 1
  have h2 := hasFinitePrincipalPartAt_one_holo
  -- Conjunct 3: rational affine maps `(A τ + B) / D`
  have h3 : ∀ (u : ℍ → ℂ) (A D : ℕ) (B : ℤ) (hA : 0 < A) (hD : 0 < D),
      HasFinitePrincipalParts u →
      HasFinitePrincipalParts (fun τ : ℍ ↦ u (affineUHP A D B hA hD τ)) := by
    intro u A D B hA hD hu σ
    obtain ⟨σ', g, D', B', hg, hD', _, hact, hj⟩ := affineUHP_matrix_factor A D B hA hD σ
    obtain ⟨E', p', hE', ε', y₀', C', hε', hy₀', hC', hb'⟩ := hu σ'
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
    have hD'R : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hratio_pos : (0 : ℝ) < (D : ℝ) / (D' : ℝ) := div_pos hDR hD'R
    set α : ℝ := Real.sqrt ((D : ℝ) / (D' : ℝ))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hratio_pos
    have hslash_eq : ∀ w : ℍ,
        slashHalf (fun τ ↦ u (affineUHP A D B hA hD τ)) σ w =
          (α : ℂ) * slashHalf u σ' (affineUHP g D' B' hg hD' w) := by
      intro w
      unfold slashHalf
      dsimp only
      rw [hact w, hj w, sqrtBranch_ofReal_mul hratio_pos, mul_inv]
      have hα_ne : (α : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      change _ = (α : ℂ) * ((α : ℂ)⁻¹ * _ * _)
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
    have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
    have hD'Q : (0 : ℚ) < (D' : ℚ) := Nat.cast_pos.mpr hD'
    let sc : ℚ → ℚ := fun ν ↦ ν * (g : ℚ) / (D' : ℚ)
    have hsc_inj : Function.Injective sc := fun ν₁ ν₂ h ↦ by
      dsimp only [sc] at h
      have h1 : ν₁ * (g : ℚ) = ν₂ * (g : ℚ) := (div_left_inj' hD'Q.ne').mp h
      exact mul_right_cancel₀ hgQ.ne' h1
    let E : Finset ℚ := E'.image sc
    let p : ℚ → ℂ := fun μ ↦
      (α : ℂ) * p' (μ * (D' : ℚ) / (g : ℚ)) *
        ee (((μ * (D' : ℚ) / (g : ℚ) : ℚ) : ℂ) * (B' : ℂ) / (D' : ℂ))
    refine ⟨E, p, ?_, ε' * ((g : ℝ) / (D' : ℝ)), y₀' * ((D' : ℝ) / (g : ℝ)), α * C',
      by positivity, by positivity, by positivity, fun w hw ↦ ?_⟩
    · intro μ hμ
      rcases Finset.mem_image.mp hμ with ⟨ν, hν, rfl⟩
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hE' ν hν) hgQ.le) hD'Q.le
    · rw [hslash_eq w]
      set w' : ℍ := affineUHP g D' B' hg hD' w
      have hw'_im : (w' : ℂ).im = ((g : ℝ) / (D' : ℝ)) * (w : ℂ).im := by
        change (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)).im = _
        rw [← Complex.ofReal_natCast D', Complex.div_ofReal_im, Complex.add_im, Complex.mul_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, Complex.intCast_im, add_zero]
        ring
      have hw'_ge : y₀' ≤ (w' : ℂ).im := by
        rw [hw'_im]
        have h1 : y₀' * ((D' : ℝ) / (g : ℝ)) * ((g : ℝ) / (D' : ℝ)) ≤
            (w : ℂ).im * ((g : ℝ) / (D' : ℝ)) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
        have h2 : y₀' * ((D' : ℝ) / (g : ℝ)) * ((g : ℝ) / (D' : ℝ)) = y₀' := by
          field_simp [hgR.ne', hD'R.ne']
        linarith
      have hsum_eq : ∑ μ ∈ E, p μ * ee ((μ : ℂ) * (w : ℂ)) =
          (α : ℂ) * ∑ ν ∈ E', p' ν * ee ((ν : ℂ) * (w' : ℂ)) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hsc_inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hinv : sc ν * (D' : ℚ) / (g : ℚ) = ν := by
          dsimp only [sc]; field_simp [hgQ.ne', hD'Q.ne']
        dsimp only [p]
        rw [hinv]
        have hee_eq : ee ((ν : ℂ) * (B' : ℂ) / (D' : ℂ)) * ee (((sc ν : ℚ) : ℂ) * (w : ℂ)) =
            ee ((ν : ℂ) * (w' : ℂ)) := by
          dsimp only [ee, sc, w', affineUHP]
          rw [← Complex.exp_add]
          congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hD'.ne']; ring
        calc (α : ℂ) * p' ν * ee ((ν : ℂ) * (B' : ℂ) / (D' : ℂ)) * ee (((sc ν : ℚ) : ℂ) * (w : ℂ))
            = (α : ℂ) * p' ν * (ee ((ν : ℂ) * (B' : ℂ) / (D' : ℂ)) * ee (((sc ν : ℚ) : ℂ) * (w : ℂ))) := by ring
          _ = (α : ℂ) * (p' ν * ee ((ν : ℂ) * (w' : ℂ))) := by rw [hee_eq]; ring
      rw [hsum_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
      have hbound := hb' w' hw'_ge
      rw [hw'_im] at hbound
      have hexp : -(ε' * ((g : ℝ) / (D' : ℝ))) * (w : ℂ).im = -ε' * (((g : ℝ) / (D' : ℝ)) * (w : ℂ).im) := by ring
      rw [hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound hα_pos.le
  -- Conjunct 4: T/S-closed vectors
  have h4 : ∀ {s : ℕ} (H : ℍ → Fin s → ℂ) (ρT ρS : Matrix (Fin s) (Fin s) ℂ),
      (∀ (k : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w k) ModularGroup.T τ = (ρT *ᵥ H τ) k) →
      (∀ (k : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w k) ModularGroup.S τ = (ρS *ᵥ H τ) k) →
      (∀ k : Fin s, ∃ E p, HasFinitePrincipalPartAt (fun w ↦ H w k) 1 E p) →
      ∀ k : Fin s, HasFinitePrincipalParts (fun w ↦ H w k) := by
    intro s H ρT ρS hT hS hpp1 k σ
    have hword : ∀ (ws : List (SL(2, ℤ))), ws ≠ [] →
        (∀ g ∈ ws, g = ModularGroup.S ∨ g = ModularGroup.T) →
        ∃ ρ : Matrix (Fin s) (Fin s) ℂ,
          ∀ (j : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w j) ws.prod τ = (ρ *ᵥ H τ) j := by
      intro ws
      induction ws with
      | nil => intro h; exact absurd rfl h
      | cons g rest ih =>
        intro _ hmem
        have hg : g = ModularGroup.S ∨ g = ModularGroup.T := hmem g (List.mem_cons_self ..)
        obtain ⟨ρg, hρg⟩ : ∃ ρg : Matrix (Fin s) (Fin s) ℂ,
            ∀ (j : Fin s) (τ : ℍ), slashHalf (fun w ↦ H w j) g τ = (ρg *ᵥ H τ) j := by
          rcases hg with rfl | rfl
          · exact ⟨ρS, hS⟩
          · exact ⟨ρT, hT⟩
        cases rest with
        | nil =>
          refine ⟨ρg, fun j τ ↦ ?_⟩
          simpa using hρg j τ
        | cons g2 rest2 =>
          obtain ⟨ρr, hρr⟩ := ih (by simp) (fun x hx ↦ hmem x (List.mem_cons_of_mem g hx))
          set γ2 := (g2 :: rest2).prod
          obtain ⟨hkap, hcoc⟩ := MockTheta.FifthOrderVector.Theta.slash_cocycle g γ2
          have hkap_sq : MockTheta.FifthOrderVector.Theta.kappa g γ2 * MockTheta.FifthOrderVector.Theta.kappa g γ2 = 1 := by
            rcases hkap with h | h <;> rw [h] <;> norm_num
          refine ⟨MockTheta.FifthOrderVector.Theta.kappa g γ2 • (ρg * ρr), fun j τ ↦ ?_⟩
          have h1 : slashHalf (fun w ↦ H w j) (g * γ2) τ =
              MockTheta.FifthOrderVector.Theta.kappa g γ2 * slashHalf (slashHalf (fun w ↦ H w j) g) γ2 τ := by
            rw [hcoc (fun w ↦ H w j) τ, ← mul_assoc, hkap_sq, one_mul]
          have h2 : slashHalf (slashHalf (fun w ↦ H w j) g) γ2 τ =
              ∑ l : Fin s, ρg j l * slashHalf (fun w ↦ H w l) γ2 τ := by
            have hfn : slashHalf (fun w ↦ H w j) g = fun w ↦ ∑ l : Fin s, ρg j l * H w l := by
              funext w; rw [hρg j w]; simp [Matrix.mulVec, dotProduct]
            rw [hfn]
            unfold slashHalf
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          rw [List.prod_cons, h1, h2]
          simp_rw [hρr]
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    obtain ⟨ws, hws_ne, hws_mem, hws_prod⟩ := MockTheta.FifthOrderVector.Theta.SL2Z_positive_word σ
    obtain ⟨ρ, hρ⟩ := hword ws hws_ne hws_mem
    rw [hws_prod] at hρ
    -- `slashHalf (H · k) σ w = ∑ l, ρ k l * H w l = slashHalf (fun w ↦ ∑ l, ρ k l * H w l) 1 w`
    have hfin_comb : ∀ (S : Finset (Fin s)) (c : Fin s → ℂ),
        ∃ E p, HasFinitePrincipalPartAt (fun w ↦ ∑ l ∈ S, c l * H w l) 1 E p := by
      intro S c
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨∅, fun _ ↦ 0, by simp, 1, 1, 1, one_pos, one_pos, one_pos, fun w _ ↦ ?_⟩
        simp [slashHalf]
        positivity
      | @insert a S ha ih =>
        obtain ⟨Ea, pa, hpa⟩ := hpp1 a
        obtain ⟨ES, pS, hpS⟩ := ih
        obtain ⟨E, p, hp⟩ := hlin_at (fun w ↦ H w a) (fun w ↦ ∑ l ∈ S, c l * H w l) (c a) 1 Ea ES pa pS hpa hpS
        refine ⟨E, p, ?_⟩
        have hfn : (fun w ↦ ∑ l ∈ insert a S, c l * H w l) =
            (fun w ↦ c a * H w a + ∑ l ∈ S, c l * H w l) := by
          funext w; exact Finset.sum_insert ha
        rwa [hfn]
    obtain ⟨E, p, hE, ε, y₀, C, hε, hy₀, hC, hb⟩ := hfin_comb Finset.univ (fun l ↦ ρ k l)
    refine ⟨E, p, hE, ε, y₀, C, hε, hy₀, hC, fun w hw ↦ ?_⟩
    have hslash_eq : slashHalf (fun u ↦ H u k) σ w =
        slashHalf (fun u ↦ ∑ l : Fin s, ρ k l * H u l) 1 w := by
      rw [hρ k w]
      unfold slashHalf
      have h10 : ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by simp
      have h11 : ((1 : SL(2, ℤ)) 1 1 : ℂ) = 1 := by simp
      have hsq1 : sqrtBranch (1 : ℂ) = 1 := by
        apply MockTheta.LerchSums.sqrtBranch_eq_of_sq <;> simp
      rw [h10, h11, zero_mul, zero_add, hsq1, inv_one, one_mul, one_smul]
      simp [Matrix.mulVec, dotProduct]
    rw [hslash_eq]
    exact hb w hw
  -- Conjunct 5: weight-1/2 eta quotients
  have h5 : ∀ {l : ℕ} (m : Fin l → ℕ) (hm : ∀ i, 0 < m i) (e : Fin l → ℤ) (he : ∑ i, e i = 1),
      HasFinitePrincipalParts
        (fun τ : ℍ ↦ ∏ i : Fin l, LerchSums.eta ((m i : ℂ) * (τ : ℂ)) ^ (e i)) := by
    intro l m hm e he σ
    -- Factor `!![m i, 0; 0, 1] * σ = σ_i * !![g_i, b_i; 0, D_i]` for each `i : Fin l`
    have hfac_all : ∀ i : Fin l, ∃ (σi : SL(2, ℤ)) (gi Di : ℕ) (bi : ℤ) (hgi : 0 < gi) (hDi : 0 < Di),
        gi * Di = m i * 1 ∧
        (∀ w : ℍ, affineUHP (m i) 1 0 (hm i) one_pos (σ • w) = σi • affineUHP gi Di bi hgi hDi w) ∧
        (∀ w : ℍ, (σi 1 0 : ℂ) * (affineUHP gi Di bi hgi hDi w : ℂ) + (σi 1 1 : ℂ) =
          (((1 : ℝ) / (Di : ℝ) : ℝ) : ℂ) * ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) :=
      fun i ↦ affineUHP_matrix_factor (m i) 1 0 (hm i) one_pos σ
    choose σi gi Di bi hgi hDi hmul_i hact_i hj_i using hfac_all
    -- Define the constant multiplier `v_i = etaMultiplier (σi i) I`
    let vi : Fin l → ℂ := fun i ↦ MockTheta.LerchSums.etaMultiplier (σi i) UpperHalfPlane.I
    have hvi_ne : ∀ i : Fin l, vi i ≠ 0 := fun i h0 ↦ by
      have h24 := MockTheta.LerchSums.etaMultiplier_pow_24 (σi i) UpperHalfPlane.I.im_pos
      change vi i ^ 24 = 1 at h24
      rw [h0, zero_pow (by norm_num)] at h24
      norm_num at h24
    have heta_law : ∀ (i : Fin l) (z : ℍ),
        LerchSums.eta ((σi i • z : ℍ) : ℂ) =
          vi i * sqrtBranch ((σi i 1 0 : ℂ) * (z : ℂ) + (σi i 1 1 : ℂ)) * LerchSums.eta (z : ℂ) := by
      intro i z
      have hconst := MockTheta.LerchSums.etaMultiplier_const (σi i) z.im_pos UpperHalfPlane.I.im_pos
      change MockTheta.LerchSums.etaMultiplier (σi i) (z : ℂ) = vi i at hconst
      unfold MockTheta.LerchSums.etaMultiplier at hconst
      have hden : sqrtBranch ((σi i 1 0 : ℂ) * (z : ℂ) + (σi i 1 1 : ℂ)) * LerchSums.eta (z : ℂ) ≠ 0 :=
        mul_ne_zero (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero (σi i) z))
          (LerchSums.eta_ne_zero (z : ℂ) z.im_pos)
      have hmob : ((σi i • z : ℍ) : ℂ) =
          ((σi i 0 0 : ℂ) * (z : ℂ) + (σi i 0 1 : ℂ)) /
            ((σi i 1 0 : ℂ) * (z : ℂ) + (σi i 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      rw [hmob, ← hconst, mul_assoc, div_mul_cancel₀ _ hden]
    -- Compute `slashHalf` of the eta quotient at `σ`
    let C₀ : ℂ := ∏ i : Fin l, (vi i * ((Real.sqrt (1 / (Di i : ℝ)) : ℝ) : ℂ)) ^ (e i)
    let zi : Fin l → ℍ → ℍ := fun i w ↦ affineUHP (gi i) (Di i) (bi i) (hgi i) (hDi i) w
    have hslash_eta : ∀ w : ℍ,
        slashHalf (fun τ : ℍ ↦ ∏ i : Fin l, LerchSums.eta ((m i : ℂ) * (τ : ℂ)) ^ (e i)) σ w =
          C₀ * ∏ i : Fin l, LerchSums.eta (zi i w : ℂ) ^ (e i) := by
      intro w
      unfold slashHalf
      set sqj : ℂ := sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))
      have hsqj_ne : sqj ≠ 0 := MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ w)
      have hterm : ∀ i : Fin l,
          LerchSums.eta ((m i : ℂ) * ((σ • w : ℍ) : ℂ)) ^ (e i) =
            (vi i * ((Real.sqrt (1 / (Di i : ℝ)) : ℝ) : ℂ)) ^ (e i) *
              sqj ^ (e i) * LerchSums.eta (zi i w : ℂ) ^ (e i) := by
        intro i
        have hm_eq : (m i : ℂ) * ((σ • w : ℍ) : ℂ) = ((σi i • zi i w : ℍ) : ℂ) := by
          have := congrArg UpperHalfPlane.coe (hact_i i w)
          simpa [affineUHP, zi] using this
        rw [hm_eq, heta_law i (zi i w), hj_i i w,
          sqrtBranch_ofReal_mul (div_pos one_pos (Nat.cast_pos.mpr (hDi i)))]
        have h1 : vi i * (((Real.sqrt (1 / (Di i : ℝ)) : ℝ) : ℂ) * sqj) * LerchSums.eta (zi i w : ℂ) =
            (vi i * ((Real.sqrt (1 / (Di i : ℝ)) : ℝ) : ℂ)) * sqj * LerchSums.eta (zi i w : ℂ) := by ring
        rw [h1, mul_zpow, mul_zpow]
      simp_rw [hterm, Finset.prod_mul_distrib]
      have hsq_sum : ∀ S : Finset (Fin l), (∏ i ∈ S, sqj ^ (e i)) = sqj ^ (∑ i ∈ S, e i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hsqj_ne]
      have hsq_prod : (∏ i : Fin l, sqj ^ (e i)) = sqj := by
        rw [hsq_sum Finset.univ, he, zpow_one]
      rw [hsq_prod]
      dsimp only [C₀]
      rw [← mul_assoc, ← mul_assoc, mul_comm sqj⁻¹ C₀, mul_assoc C₀ sqj⁻¹ sqj,
        inv_mul_cancel₀ hsqj_ne, mul_one]
    -- Split each `LerchSums.eta (zi i w)` into `cexp (2πi (zi i w) / 24) * η₀ (zi i w)`
    let η₀ : ℍ → ℂ := fun z ↦ cexp (-(2 * π * I * (z : ℂ) / 24)) * LerchSums.eta (z : ℂ)
    have hη₀_prod : ∀ z : ℍ, η₀ z = ∏' n : ℕ, (1 - ee (z : ℂ) ^ (n + 1)) := fun z ↦ by
      dsimp only [η₀, LerchSums.eta, ee]
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hη₀_ne : ∀ z : ℍ, η₀ z ≠ 0 := fun z ↦
      mul_ne_zero (Complex.exp_ne_zero _) (LerchSums.eta_ne_zero (z : ℂ) z.im_pos)
    have hη₀_per : ∀ (z : ℍ) (k : ℤ),
        η₀ ⟨(z : ℂ) + (k : ℂ), by simpa using z.im_pos⟩ = η₀ z := by
      intro z k
      rw [hη₀_prod, hη₀_prod]
      refine tprod_congr fun n ↦ ?_
      have hee_k : ee ((z : ℂ) + (k : ℂ)) = ee (z : ℂ) := by
        dsimp only [ee]
        rw [mul_add, Complex.exp_add]
        have : cexp (2 * π * I * (k : ℂ)) = 1 := by
          rw [show (2 * π * I * (k : ℂ)) = (k : ℂ) * (2 * π * I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I k
        rw [this, mul_one]
      rw [hee_k]
    -- Define `Dprod = ∏ i, Di i > 0` and `G : ℍ → ℂ := fun w ↦ ∏ i, η₀ (zi i w) ^ (e i)`
    let Dprod : ℕ := ∏ i : Fin l, Di i
    have hDprod : 0 < Dprod := Finset.prod_pos fun i _ ↦ hDi i
    have hDprodR : (0 : ℝ) < (Dprod : ℝ) := Nat.cast_pos.mpr hDprod
    let G : ℍ → ℂ := fun w ↦ ∏ i : Fin l, η₀ (zi i w) ^ (e i)
    have hG_per : Function.Periodic (G ∘ UpperHalfPlane.ofComplex) ((Dprod : ℝ) : ℂ) := by
      intro w
      by_cases hw : 0 < w.im
      · have hw' : 0 < (w + ((Dprod : ℝ) : ℂ)).im := by simpa using hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw', G]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        refine congrArg (· ^ (e i)) ?_
        have hdvd : Di i ∣ Dprod := Finset.dvd_prod_of_mem Di (Finset.mem_univ i)
        obtain ⟨q_i, hq_i⟩ := hdvd
        let k_i : ℤ := ((gi i * q_i : ℕ) : ℤ)
        have hzi_eq : zi i ⟨w + ((Dprod : ℝ) : ℂ), hw'⟩ =
            ⟨(zi i ⟨w, hw⟩ : ℂ) + (k_i : ℂ), by simpa using (zi i ⟨w, hw⟩).im_pos⟩ := by
          apply UpperHalfPlane.ext
          change ((gi i : ℂ) * (w + ((Dprod : ℝ) : ℂ)) + (bi i : ℂ)) / (Di i : ℂ) =
            ((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ) + (k_i : ℂ)
          have hDi_ne : (Di i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hDi i).ne'
          have hqC : ((Dprod : ℝ) : ℂ) = (Di i : ℂ) * (q_i : ℂ) := by
            rw [Complex.ofReal_natCast]; exact_mod_cast hq_i
          have hkC : (k_i : ℂ) = (gi i : ℂ) * (q_i : ℂ) := by dsimp only [k_i]; push_cast; ring
          rw [hqC, hkC]; field_simp [hDi_ne]; ring
        rw [hzi_eq, hη₀_per]
      · have hw' : ¬ 0 < (w + ((Dprod : ℝ) : ℂ)).im := by simpa using hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
          UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]
    have hG_holo : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) G := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hη₀_diff : DifferentiableOn ℂ (fun z : ℂ ↦ cexp (-(2 * π * I * z / 24)) * LerchSums.eta z)
          {z : ℂ | 0 < z.im} :=
        (((differentiable_id.const_mul _).div_const _).neg.cexp).differentiableOn.fun_mul
          LerchSums.eta_differentiableOn
      have hprod_diff : DifferentiableOn ℂ
          (fun w : ℂ ↦ ∏ i : Fin l,
            (cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
              LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))) ^ (e i))
          {w : ℂ | 0 < w.im} := by
        have hfac_diff : ∀ i : Fin l, DifferentiableOn ℂ
            (fun w : ℂ ↦
              (cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
                LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))) ^ (e i))
            {w : ℂ | 0 < w.im} := by
          intro i
          have haff_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))
              {w : ℂ | 0 < w.im} :=
            (((differentiable_id.const_mul _).add_const _).div_const _).differentiableOn
          have haff_maps : Set.MapsTo (fun w : ℂ ↦ ((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))
              {w : ℂ | 0 < w.im} {z : ℂ | 0 < z.im} := fun w hw ↦ (zi i ⟨w, hw⟩).im_pos
          have hcomp : DifferentiableOn ℂ
              (fun w : ℂ ↦ cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
                LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)))
              {w : ℂ | 0 < w.im} :=
            hη₀_diff.comp haff_diff haff_maps
          exact hcomp.zpow (Or.inl fun w hw ↦ hη₀_ne (zi i ⟨w, hw⟩))
        have hsub : ∀ S : Finset (Fin l), DifferentiableOn ℂ
            (fun w : ℂ ↦ ∏ i ∈ S,
              (cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
                LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))) ^ (e i))
            {w : ℂ | 0 < w.im} := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using differentiableOn_const (1 : ℂ)
          | @insert a S ha ih =>
            have hfn : (fun w : ℂ ↦ ∏ i ∈ insert a S,
                (cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
                  LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))) ^ (e i)) =
                (fun w : ℂ ↦
                  (cexp (-(2 * π * I * (((gi a : ℂ) * w + (bi a : ℂ)) / (Di a : ℂ)) / 24)) *
                    LerchSums.eta (((gi a : ℂ) * w + (bi a : ℂ)) / (Di a : ℂ))) ^ (e a) *
                  ∏ i ∈ S,
                    (cexp (-(2 * π * I * (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ)) / 24)) *
                      LerchSums.eta (((gi i : ℂ) * w + (bi i : ℂ)) / (Di i : ℂ))) ^ (e i)) := by
              funext w; exact Finset.prod_insert ha
            rw [hfn]
            exact (hfac_diff a).fun_mul ih
        exact hsub Finset.univ
      refine hprod_diff.congr fun w hw ↦ ?_
      have hw' : 0 < w.im := hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw', G, η₀, zi, affineUHP]
    -- Bound `η₀ z` above and below for `Im z ≥ 1`
    have hη₀_bounds : ∀ z : ℍ, 1 ≤ (z : ℂ).im → (1 / 2 : ℝ) ≤ ‖η₀ z‖ ∧ ‖η₀ z‖ ≤ Real.exp 1 := by
      intro z hz
      rw [hη₀_prod z]
      set q : ℂ := ee (z : ℂ)
      have hnorm_q : ‖q‖ ≤ 1 / 4 := by
        have hnq : ‖q‖ = Real.exp (-2 * π * (z : ℂ).im) := by
          dsimp only [q, ee]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        rw [hnq]
        have hpi : (3 : ℝ) < π := Real.pi_gt_three
        have h1 : Real.exp (-2 * π * (z : ℂ).im) ≤ Real.exp (-6) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp (-6 : ℝ) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
          have := Real.add_one_le_exp (6 : ℝ); linarith
        exact h1.trans h2
      have hq1 : ‖q‖ < 1 := by linarith
      have hm : Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1)) :=
        (MockTheta.BaileyChain.multipliable_qPochhammerInf q hq1).congr fun n ↦ by rw [pow_succ']
      have hlim : Tendsto (fun K : ℕ ↦ ‖∏ n ∈ Finset.range K, (1 - q ^ (n + 1))‖)
          atTop (𝓝 ‖∏' n : ℕ, (1 - q ^ (n + 1))‖) :=
        hm.hasProd.tendsto_prod_nat.norm
      have hsum_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1) ≤ 2 * ‖q‖ := by
        intro K
        have hgeom : ∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1) = ‖q‖ * ∑ n ∈ Finset.range K, ‖q‖ ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']
        rw [hgeom, geom_sum_eq hq1.ne]
        have hdiv : (‖q‖ ^ K - 1) / (‖q‖ - 1) ≤ 2 := by
          rw [show (‖q‖ ^ K - 1) / (‖q‖ - 1) = (1 - ‖q‖ ^ K) / (1 - ‖q‖) by
            rw [← neg_sub (1 : ℝ) (‖q‖ ^ K), ← neg_sub (1 : ℝ) ‖q‖, neg_div_neg_eq]]
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ ‖q‖ ^ K := pow_nonneg (norm_nonneg q) K
          linarith
        nlinarith [norm_nonneg q]
      constructor
      · refine ge_of_tendsto' hlim fun K ↦ ?_
        have hprod_ge : ∀ K : ℕ,
            1 - ∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1) ≤ ‖∏ n ∈ Finset.range K, (1 - q ^ (n + 1))‖ := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.prod_range_succ, norm_mul, Finset.sum_range_succ]
            have hfac : 1 - ‖q‖ ^ (K + 1) ≤ ‖1 - q ^ (K + 1)‖ := by
              have h := norm_sub_norm_le (1 : ℂ) (q ^ (K + 1))
              simp only [norm_one, norm_pow] at h; exact h
            have hfac_nn : 0 ≤ 1 - ‖q‖ ^ (K + 1) := by
              have : ‖q‖ ^ (K + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le; linarith
            have h1_nn : 0 ≤ 1 - ∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1) := by linarith [hsum_le K]
            calc 1 - ((∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1)) + ‖q‖ ^ (K + 1))
                ≤ (1 - ∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1)) * (1 - ‖q‖ ^ (K + 1)) := by
                  have : 0 ≤ (∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1)) * ‖q‖ ^ (K + 1) :=
                    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg q) _)
                      (pow_nonneg (norm_nonneg q) _)
                  linarith
              _ ≤ ‖∏ n ∈ Finset.range K, (1 - q ^ (n + 1))‖ * ‖1 - q ^ (K + 1)‖ :=
                  mul_le_mul ih hfac hfac_nn (norm_nonneg _)
        linarith [hprod_ge K, hsum_le K]
      · refine le_of_tendsto' hlim fun K ↦ ?_
        have hprod_le : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
            (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, f i ≤ g i) → ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
          intro S f g hf hfg
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
              (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
              (le_trans (hf a (Finset.mem_insert_self a S)) (hfg a (Finset.mem_insert_self a S)))
        calc ‖∏ n ∈ Finset.range K, (1 - q ^ (n + 1))‖
            = ∏ n ∈ Finset.range K, ‖1 - q ^ (n + 1)‖ := norm_prod _ _
          _ ≤ ∏ n ∈ Finset.range K, Real.exp (‖q‖ ^ (n + 1)) := by
              refine hprod_le _ _ _ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ ?_
              calc ‖1 - q ^ (n + 1)‖
                  ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
                _ = 1 + ‖q‖ ^ (n + 1) := by rw [norm_one, norm_pow]
                _ ≤ Real.exp (‖q‖ ^ (n + 1)) := by linarith [Real.add_one_le_exp (‖q‖ ^ (n + 1))]
          _ = Real.exp (∑ n ∈ Finset.range K, ‖q‖ ^ (n + 1)) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hsum_le K])
    have hG_bdd : UpperHalfPlane.IsBoundedAtImInfty G := by
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      refine ⟨∏ i : Fin l, (max (Real.exp 1) 2) ^ (e i).natAbs, (Dprod : ℝ), fun w hw ↦ ?_⟩
      have hw' : (Dprod : ℝ) ≤ (w : ℂ).im := hw
      dsimp only [G]
      rw [norm_prod]
      have hprod_le' : ∀ (S : Finset (Fin l)) (f g : Fin l → ℝ),
          (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, f i ≤ g i) → ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
        intro S f g hf hfg
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
            (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
            (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (le_trans (hf a (Finset.mem_insert_self a S)) (hfg a (Finset.mem_insert_self a S)))
      refine hprod_le' _ _ _ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hzi_im : 1 ≤ (zi i w : ℂ).im := by
        have h1 : (zi i w : ℂ).im = ((gi i : ℝ) / (Di i : ℝ)) * (w : ℂ).im := by
          change (((gi i : ℂ) * (w : ℂ) + (bi i : ℂ)) / (Di i : ℂ)).im = _
          rw [← Complex.ofReal_natCast (Di i), Complex.div_ofReal_im, Complex.add_im,
            Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
            Complex.intCast_im, add_zero]
          ring
        rw [h1]
        have hDi_le : (Di i : ℝ) ≤ (Dprod : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hDprod (Finset.dvd_prod_of_mem Di (Finset.mem_univ i))
        have hgi_ge : (1 : ℝ) ≤ (gi i : ℝ) := by exact_mod_cast hgi i
        have hDi_pos : (0 : ℝ) < (Di i : ℝ) := Nat.cast_pos.mpr (hDi i)
        have hfrac : 1 ≤ (w : ℂ).im / (Di i : ℝ) := (one_le_div hDi_pos).mpr (le_trans hDi_le hw')
        rw [show ((gi i : ℝ) / (Di i : ℝ)) * (w : ℂ).im = (gi i : ℝ) * ((w : ℂ).im / (Di i : ℝ)) by ring]
        nlinarith
      obtain ⟨hlo, hhi⟩ := hη₀_bounds (zi i w) hzi_im
      rw [norm_zpow]
      set x : ℝ := ‖η₀ (zi i w)‖
      have hx_pos : 0 < x := by linarith
      cases e i with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
        exact pow_le_pow_left₀ hx_pos.le (le_trans hhi (le_max_left _ _)) n
      | negSucc n =>
        simp only [zpow_negSucc, Int.natAbs_negSucc]
        rw [← inv_pow]
        have hinv : x⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hx_pos two_pos]; linarith
        exact pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) (le_trans hinv (le_max_right _ _)) (n + 1)
    -- Use `UpperHalfPlane.cuspFunction Dprod G`
    let Φ : ℂ → ℂ := fun q ↦ C₀ * (∏ i : Fin l, ee ((e i : ℂ) * (bi i : ℂ) / (24 * (Di i : ℂ)))) *
      UpperHalfPlane.cuspFunction (Dprod : ℝ) G q
    have hΦ_diff : DifferentiableOn ℂ Φ {q : ℂ | ‖q‖ < 1} := by
      refine DifferentiableOn.const_mul (fun q hq ↦ ?_) _
      exact (UpperHalfPlane.differentiableAt_cuspFunction hDprodR hG_per hG_holo hG_bdd hq).differentiableWithinAt
    let ν₀ : ℚ := ∑ i : Fin l, (e i : ℚ) * (gi i : ℚ) / (24 * (Di i : ℚ))
    obtain ⟨E, p, hE, ε, y₀, C, hε, hy₀, hC, hb⟩ :=
      hasFinitePrincipalPartAt_one_holo Φ ν₀ Dprod hDprod hΦ_diff
    refine ⟨E, p, hE, ε, y₀, C, hε, hy₀, hC, fun w hw ↦ ?_⟩
    have hslash_eq :
        slashHalf (fun τ : ℍ ↦ ∏ i : Fin l, LerchSums.eta ((m i : ℂ) * (τ : ℂ)) ^ (e i)) σ w =
          slashHalf (fun u : ℍ ↦ ee ((ν₀ : ℂ) * (u : ℂ)) * Φ (ee ((u : ℂ) / (Dprod : ℂ)))) 1 w := by
      have h10 : ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by simp
      have h11 : ((1 : SL(2, ℤ)) 1 1 : ℂ) = 1 := by simp
      have hsq1 : sqrtBranch (1 : ℂ) = 1 := by
        apply MockTheta.LerchSums.sqrtBranch_eq_of_sq <;> simp
      have hR : slashHalf (fun u : ℍ ↦ ee ((ν₀ : ℂ) * (u : ℂ)) * Φ (ee ((u : ℂ) / (Dprod : ℂ)))) 1 w =
          ee ((ν₀ : ℂ) * (w : ℂ)) * Φ (ee ((w : ℂ) / (Dprod : ℂ))) := by
        unfold slashHalf; rw [h10, h11, zero_mul, zero_add, hsq1, inv_one, one_mul, one_smul]
      rw [hR, hslash_eta w]
      have hcusp : UpperHalfPlane.cuspFunction (Dprod : ℝ) G (ee ((w : ℂ) / (Dprod : ℂ))) = G w := by
        have hqparam : Function.Periodic.qParam (Dprod : ℝ) (w : ℂ) = ee ((w : ℂ) / (Dprod : ℂ)) := by
          simp [Function.Periodic.qParam, ee]; congr 1; ring
        rw [← hqparam]
        exact UpperHalfPlane.eq_cuspFunction (f := G) w hDprodR.ne' hG_per
      dsimp only [Φ]
      rw [hcusp]
      have heta_split : ∀ i : Fin l,
          LerchSums.eta (zi i w : ℂ) ^ (e i) =
            ee ((e i : ℂ) * (gi i : ℂ) / (24 * (Di i : ℂ)) * (w : ℂ)) *
              ee ((e i : ℂ) * (bi i : ℂ) / (24 * (Di i : ℂ))) * η₀ (zi i w) ^ (e i) := by
        intro i
        have h1 : LerchSums.eta (zi i w : ℂ) = cexp (2 * π * I * (zi i w : ℂ) / 24) * η₀ (zi i w) := by
          dsimp only [η₀]
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        rw [h1, mul_zpow, ← Complex.exp_int_mul]
        congr 1
        dsimp only [ee, zi, affineUHP]
        rw [← Complex.exp_add]
        congr 1
        have hDi_ne : (Di i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hDi i).ne'
        field_simp [hDi_ne]
      simp_rw [heta_split, Finset.prod_mul_distrib]
      have hprod_ν₀ : (∏ i : Fin l, ee ((e i : ℂ) * (gi i : ℂ) / (24 * (Di i : ℂ)) * (w : ℂ))) =
          ee ((ν₀ : ℂ) * (w : ℂ)) := by
        dsimp only [ee, ν₀]
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.sum_mul, Finset.mul_sum]
      rw [hprod_ν₀]
      dsimp only [G]
      ring
    rw [hslash_eq]
    exact hb w hw
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Proposition 7.7.19 (i)** (`p6:prop:cuspexp`). For every `M : TwentyFn` and `K > 0`,
`Δ_{1/2} ĥ_M = 0` and `Δ_{1/2} (τ ↦ ĥ_M(K τ)) = 0` on `ℍ`. -/
theorem completion_harmonic (M : TwentyFn) {K : ℕ} (hK : 0 < K) (τ : ℍ) :
    MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (completionC M) (τ : ℂ) = 0 ∧
    MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun z ↦ completionC M ((K : ℂ) * z)) (τ : ℂ) = 0 := by
  have hopen : IsOpen MockTheta.HarmonicMaass.uhp := isOpen_lt continuous_const Complex.continuous_im
  have hholo := (shadow_explicit M).1
  have hsh_diff := (shadow_explicit M).2.1
  have hxi_sh := (shadow_explicit M).2.2.2.2
  have hcd_bricks := (brickList_props (bricksOf M)).1
  have hcd_holo : ContDiffOn ℝ ∞ M.holoPart MockTheta.HarmonicMaass.uhp :=
    (hholo.contDiffOn hopen).restrict_scalars ℝ
  have hcd_sum : ContDiffOn ℝ ∞
      (fun z ↦ M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum) MockTheta.HarmonicMaass.uhp :=
    hcd_holo.add hcd_bricks
  have hagree : ∀ z ∈ MockTheta.HarmonicMaass.uhp,
      completionC M z = M.holoPart z + ((bricksOf M).map (fun B ↦ B.evalR z)).sum := by
    intro z hz
    have hnb := nonholPart_eq_nonholBricks M ⟨z, hz⟩
    unfold nonholPart at hnb
    rw [nonholBricks_eq_bricksOf] at hnb
    linear_combination hnb
  have hcd_comp : ContDiffOn ℝ 2 (completionC M) MockTheta.HarmonicMaass.uhp :=
    (hcd_sum.congr hagree).of_le (by simp)
  have hxi_eq : ∀ z ∈ MockTheta.HarmonicMaass.uhp,
      MockTheta.HarmonicMaass.xiOperator (1 / 2) (completionC M) z = shadowFn M z := by
    intro z hz
    have h1 := hxi_sh ⟨z, hz⟩
    unfold MockTheta.HarmonicMaass.xiOperator
    unfold xiHalf at h1
    rw [← Real.sqrt_eq_rpow]
    exact h1
  have hxi_diff : DifferentiableOn ℂ (MockTheta.HarmonicMaass.xiOperator (1 / 2) (completionC M))
      MockTheta.HarmonicMaass.uhp :=
    hsh_diff.congr hxi_eq
  have h1 : MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (completionC M) (τ : ℂ) = 0 :=
    (MockTheta.HarmonicMaass.hyperbolicLaplacian_factor (1 / 2) hcd_comp).2.mpr hxi_diff (τ : ℂ) τ.im_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmaps : MapsTo (fun z : ℂ ↦ (K : ℂ) * z) MockTheta.HarmonicMaass.uhp MockTheta.HarmonicMaass.uhp := by
    intro z hz
    change 0 < ((K : ℂ) * z).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos hKpos hz
  have hcd_dil : ContDiffOn ℝ 2 (fun z ↦ completionC M ((K : ℂ) * z)) MockTheta.HarmonicMaass.uhp :=
    hcd_comp.comp ((contDiff_const.mul contDiff_id).contDiffOn) hmaps
  have hxi_dil_eq : ∀ z ∈ MockTheta.HarmonicMaass.uhp,
      MockTheta.HarmonicMaass.xiOperator (1 / 2) (fun w ↦ completionC M ((K : ℂ) * w)) z =
        ((Real.sqrt (K : ℝ) : ℝ) : ℂ) * shadowFn M ((K : ℂ) * z) := by
    intro z hz
    have hKz : (K : ℂ) * z ∈ MockTheta.HarmonicMaass.uhp := hmaps hz
    have hdiff_Kz : DifferentiableAt ℝ (completionC M) ((K : ℂ) * z) :=
      (hcd_comp.contDiffAt (hopen.mem_nhds hKz)).differentiableAt (by norm_num)
    have hlin : HasFDerivAt (fun w : ℂ ↦ (K : ℂ) * w)
        ((K : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 := ((K : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)
      have heq : (fun w : ℂ ↦ ((K : ℝ) • ContinuousLinearMap.id ℝ ℂ) w) =
          (fun w : ℂ ↦ (K : ℂ) * w) := by
        funext w; simp [Complex.real_smul]
      exact heq ▸ h1
    have hfd : fderiv ℝ (fun w : ℂ ↦ completionC M ((K : ℂ) * w)) z =
        (fderiv ℝ (completionC M) ((K : ℂ) * z)).comp ((K : ℝ) • ContinuousLinearMap.id ℝ ℂ) :=
      (hdiff_Kz.hasFDerivAt.comp z hlin).fderiv
    have hub : wirtingerUBar (fun w ↦ completionC M ((K : ℂ) * w)) z =
        (K : ℂ) * wirtingerUBar (completionC M) ((K : ℂ) * z) := by
      unfold wirtingerUBar
      rw [hfd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      simp only [Complex.real_smul, Complex.ofReal_natCast]
      ring
    have hKzim : ((K : ℂ) * z).im = (K : ℝ) * z.im := by
      simp [Complex.mul_im]
    have hsqK : ((Real.sqrt (K : ℝ) : ℝ) : ℂ) * ((Real.sqrt (K : ℝ) : ℝ) : ℂ) = (K : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hKpos.le]; simp
    have hxiKz := hxi_eq ((K : ℂ) * z) hKz
    rw [← hxiKz]
    unfold MockTheta.HarmonicMaass.xiOperator
    rw [hub, map_mul, map_natCast, hKzim, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hKpos.le, Complex.ofReal_mul]
    linear_combination 2 * I * ((Real.sqrt z.im : ℝ) : ℂ) *
      conj (wirtingerUBar (completionC M) ((K : ℂ) * z)) * hsqK.symm
  have hxi_dil_diff : DifferentiableOn ℂ
      (MockTheta.HarmonicMaass.xiOperator (1 / 2) (fun w ↦ completionC M ((K : ℂ) * w)))
      MockTheta.HarmonicMaass.uhp := by
    refine ((differentiableOn_const _).mul
      (hsh_diff.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmaps)).congr
      hxi_dil_eq
  have h2 : MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2)
      (fun z ↦ completionC M ((K : ℂ) * z)) (τ : ℂ) = 0 :=
    (MockTheta.HarmonicMaass.hyperbolicLaplacian_factor (1 / 2) hcd_dil).2.mpr hxi_dil_diff (τ : ℂ) τ.im_pos
  exact ⟨h1, h2⟩

private lemma hasFinitePrincipalPartAt_one_of_decay (u : ℍ → ℂ)
    (hdec : ∃ C c y₀ : ℝ, 0 < c ∧ 0 < y₀ ∧ 0 < C ∧ ∀ w : ℍ, y₀ ≤ w.im →
      ‖u w‖ ≤ C * Real.exp (-c * w.im)) :
    HasFinitePrincipalPartAt u 1 ∅ 0 := by
  obtain ⟨C, c, y₀, hc, hy₀, hC, hb⟩ := hdec
  refine ⟨by simp, c, y₀, C, hc, hy₀, hC, fun w hw ↦ ?_⟩
  have hslash : slashHalf u 1 w = u w := by
    unfold slashHalf
    have h10 : ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by simp
    have h11 : ((1 : SL(2, ℤ)) 1 1 : ℂ) = 1 := by simp
    have hsb1 : sqrtBranch (1 : ℂ) = 1 := by
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq <;> simp
    rw [one_smul, h10, h11, zero_mul, zero_add, hsb1, inv_one, one_mul]
  rw [hslash, Finset.sum_empty, sub_zero]
  exact hb w hw

private lemma hasFinitePrincipalPartAt_one_sub {u v : ℍ → ℂ} {E : Finset ℚ} {p : ℚ → ℂ}
    (hu : HasFinitePrincipalPartAt u 1 E p) (hv : HasFinitePrincipalPartAt v 1 ∅ 0) :
    HasFinitePrincipalPartAt (fun w ↦ u w - v w) 1 E p := by
  obtain ⟨hE, εu, yu, Cu, hεu, hyu, hCu, hbu⟩ := hu
  obtain ⟨_, εv, yv, Cv, hεv, hyv, hCv, hbv⟩ := hv
  refine ⟨hE, min εu εv, max yu yv, Cu + Cv, lt_min hεu hεv,
    lt_of_lt_of_le hyu (le_max_left _ _), by positivity, fun w hw ↦ ?_⟩
  have hslash : slashHalf (fun z ↦ u z - v z) 1 w = slashHalf u 1 w - slashHalf v 1 w := by
    unfold slashHalf; ring
  rw [hslash]
  have hu' := hbu w (le_trans (le_max_left _ _) hw)
  have hv' := hbv w (le_trans (le_max_right _ _) hw)
  rw [Finset.sum_empty, sub_zero] at hv'
  have hsub : (slashHalf u 1 w - slashHalf v 1 w) - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ)) =
      (slashHalf u 1 w - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ))) - slashHalf v 1 w := by ring
  rw [hsub]
  have heu : Real.exp (-εu * w.im) ≤ Real.exp (-min εu εv * w.im) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left εu εv, w.im_pos])
  have hev : Real.exp (-εv * w.im) ≤ Real.exp (-min εu εv * w.im) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right εu εv, w.im_pos])
  calc ‖(slashHalf u 1 w - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ))) - slashHalf v 1 w‖
      ≤ ‖slashHalf u 1 w - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ))‖ + ‖slashHalf v 1 w‖ :=
        norm_sub_le _ _
    _ ≤ Cu * Real.exp (-εu * w.im) + Cv * Real.exp (-εv * w.im) := add_le_add hu' hv'
    _ ≤ Cu * Real.exp (-min εu εv * w.im) + Cv * Real.exp (-min εu εv * w.im) :=
        add_le_add (mul_le_mul_of_nonneg_left heu hCu.le) (mul_le_mul_of_nonneg_left hev hCv.le)
    _ = (Cu + Cv) * Real.exp (-min εu εv * w.im) := by ring

private lemma hasFinitePrincipalPartAt_one_add_decay {u v : ℍ → ℂ}
    (hu : HasFinitePrincipalPartAt u 1 ∅ 0) (hv : HasFinitePrincipalPartAt v 1 ∅ 0) :
    HasFinitePrincipalPartAt (fun w ↦ u w + v w) 1 ∅ 0 := by
  have hvneg : HasFinitePrincipalPartAt (fun w ↦ -v w) 1 ∅ 0 := by
    obtain ⟨hE, ε, y₀, C, hε, hy₀, hC, hb⟩ := hv
    refine ⟨hE, ε, y₀, C, hε, hy₀, hC, fun w hw ↦ ?_⟩
    have hslash : slashHalf (fun z ↦ -v z) 1 w = -slashHalf v 1 w := by unfold slashHalf; ring
    rw [hslash, Finset.sum_empty, sub_zero, norm_neg]
    simpa [Finset.sum_empty, sub_zero] using hb w hw
  have h := hasFinitePrincipalPartAt_one_sub hu hvneg
  simpa [sub_neg_eq_add] using h

private lemma hasFinitePrincipalPartAt_one_Rab {a b m r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hm : 0 < m) (c : ℂ) :
    HasFinitePrincipalPartAt (fun w : ℍ ↦ c * Rab a b ((m : ℂ) * (w : ℂ) + (r : ℂ))) 1 ∅ 0 := by
  have hbd := (Rab_scaled_decay (b := b) (r := r) ha0 ha1 hm c).2
  set δ : ℝ := min a (1 - a)
  have hδ : 0 < δ := lt_min ha0 (sub_pos.mpr ha1)
  set C : ℝ := ‖c‖ * ∑' n : ℤ, Real.exp (-π * (((n : ℝ) + a) ^ 2 - δ ^ 2))
  have hC0 : 0 ≤ C := mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine hasFinitePrincipalPartAt_one_of_decay _
    ⟨C + 1, π * δ ^ 2 * m, 1 / m, by positivity, by positivity, by linarith, ?_⟩
  intro w hw
  have hmw : 1 ≤ m * (w : ℂ).im := by
    have : 1 / m ≤ (w : ℂ).im := hw
    have := mul_le_mul_of_nonneg_left this hm.le
    rwa [mul_one_div_cancel hm.ne'] at this
  have h1 := hbd w hmw
  have hexp : Real.exp (-π * δ ^ 2 * m * (w : ℂ).im) = Real.exp (-(π * δ ^ 2 * m) * w.im) := by
    change Real.exp (-π * δ ^ 2 * m * w.im) = Real.exp (-(π * δ ^ 2 * m) * w.im)
    congr 1; ring
  calc ‖c * Rab a b ((m : ℂ) * (w : ℂ) + (r : ℂ))‖
      ≤ C * Real.exp (-π * δ ^ 2 * m * (w : ℂ).im) := h1
    _ ≤ (C + 1) * Real.exp (-(π * δ ^ 2 * m) * w.im) := by
        rw [hexp]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma hasFinitePrincipalPartAt_one_const_mul {u : ℍ → ℂ} {E : Finset ℚ} {p : ℚ → ℂ}
    (c : ℂ) (hu : HasFinitePrincipalPartAt u 1 E p) :
    HasFinitePrincipalPartAt (fun w ↦ c * u w) 1 E (fun ν ↦ c * p ν) := by
  obtain ⟨hE, ε, y₀, C, hε, hy₀, hC, hb⟩ := hu
  refine ⟨hE, ε, y₀, ‖c‖ * C + 1, hε, hy₀, by positivity, fun w hw ↦ ?_⟩
  have hslash : slashHalf (fun z ↦ c * u z) 1 w = c * slashHalf u 1 w := by unfold slashHalf; ring
  have hsum : ∑ ν ∈ E, c * p ν * ee ((ν : ℂ) * (w : ℂ)) =
      c * ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hslash, hsum, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖slashHalf u 1 w - ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w : ℂ))‖
      ≤ ‖c‖ * (C * Real.exp (-ε * w.im)) := mul_le_mul_of_nonneg_left (hb w hw) (norm_nonneg _)
    _ ≤ (‖c‖ * C + 1) * Real.exp (-ε * w.im) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma hasFinitePrincipalParts_of_TS_vec {s : ℕ} (H : ℂ → Fin s → ℂ)
    (ρT ρS0 : Matrix (Fin s) (Fin s) ℂ)
    (hT : ∀ τ : ℂ, 0 < τ.im → H (τ + 1) = ρT *ᵥ H τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → H (-1 / τ) = sqrtBranch (-I * τ) • (ρS0 *ᵥ H τ))
    (hat1 : ∀ k : Fin s, ∃ E p, HasFinitePrincipalPartAt (fun w : ℍ ↦ H (w : ℂ) k) 1 E p) :
    ∀ k : Fin s, HasFinitePrincipalParts (fun w : ℍ ↦ H (w : ℂ) k) := by
  refine HasFinitePrincipalParts.closure.2.2.2.1 (fun w ↦ H (w : ℂ)) ρT (cexp (-π * I / 4) • ρS0)
    (fun k τ ↦ ?_) (fun k τ ↦ ?_) hat1
  · unfold slashHalf
    have hTact : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.T 0 0 = 1 := rfl
      have h01 : ModularGroup.T 0 1 = 1 := rfl
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h00, h01, h10, h11]; simp
    have hden : (ModularGroup.T 1 0 : ℂ) * (τ : ℂ) + (ModularGroup.T 1 1 : ℂ) = 1 := by
      have h10 : ModularGroup.T 1 0 = 0 := rfl
      have h11 : ModularGroup.T 1 1 = 1 := rfl
      rw [h10, h11]; simp
    have hsb1 : sqrtBranch (1 : ℂ) = 1 := by
      apply MockTheta.LerchSums.sqrtBranch_eq_of_sq <;> simp
    dsimp only
    rw [hTact, hden, hsb1, inv_one, one_mul, hT (τ : ℂ) τ.im_pos]
  · unfold slashHalf
    have hSact : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : ModularGroup.S 0 0 = 0 := rfl
      have h01 : ModularGroup.S 0 1 = -1 := rfl
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h00, h01, h10, h11]; simp
    have hden : (ModularGroup.S 1 0 : ℂ) * (τ : ℂ) + (ModularGroup.S 1 1 : ℂ) = (τ : ℂ) := by
      have h10 : ModularGroup.S 1 0 = 1 := rfl
      have h11 : ModularGroup.S 1 1 = 0 := rfl
      rw [h10, h11]; simp
    dsimp only
    rw [hSact, hden, hS (τ : ℂ) τ.im_pos, Pi.smul_apply, smul_eq_mul,
      (MockTheta.LerchSums.sqrt_neg_I_mul τ).1]
    have hne : sqrtBranch (τ : ℂ) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (UpperHalfPlane.ne_zero τ)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]

private lemma thirdOrderEichler_2_eq_Rab {τ : ℂ} (hτ : 0 < τ.im) :
    thirdOrderEichler τ 2 = 2 * Rab (1 / 3) 0 (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [Complex.mul_im]; linarith
  have hR := MockTheta.LerchSums.Rab_eq_periodIntegral (show (1 / 3 : ℝ) ∈ Ioo 0 1 by norm_num) 0 h3τ
  rw [neg_zero] at hR
  have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
    apply MockTheta.LerchSums.sqrtBranch_eq_of_sq
    · simp [Real.sqrt_pos.mpr hx]
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have hV : verticalRayIntegral
      (fun z ↦ MockTheta.ThirdOrder.thirdOrderThetaTilde z 2 / sqrtBranch (-I * (z + τ))) (-conj τ) =
      -(1 / (Real.sqrt 3 : ℂ)) * verticalRayIntegral
        (fun z ↦ unaryTheta (1 / 3) 0 z / sqrtBranch (-I * (z + 3 * τ))) (-conj (3 * τ)) := by
    unfold verticalRayIntegral
    set g : ℝ → ℂ := fun s ↦ unaryTheta (1 / 3) 0 (-conj (3 * τ) + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj (3 * τ) + (s : ℂ) * I + 3 * τ))
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
    rw [mul_zero] at h3
    have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have e1 : ∀ t ∈ Ioi (0 : ℝ),
        MockTheta.ThirdOrder.thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) 2 /
          sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) =
        -(Real.sqrt 3 : ℂ) * g (3 * t) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      have hz : 0 < (-conj τ + (t : ℂ) * I).im := by simp; linarith
      have htilde : MockTheta.ThirdOrder.thirdOrderThetaTilde (-conj τ + (t : ℂ) * I) 2 =
          -unaryTheta (1 / 3) 0 (3 * (-conj τ + (t : ℂ) * I)) := by
        have h2 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).2.2
        simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        rw [h2]; unfold MockTheta.ThirdOrder.Theta; norm_num
      have r1 : -I * (-conj τ + (t : ℂ) * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have r3 : -I * (-conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
          ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have harg : 3 * (-conj τ + (t : ℂ) * I) = -conj (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
        rw [map_mul, map_ofNat]; push_cast; ring
      simp only [g]
      rw [htilde, r1, r3, harg, hsqrt_pos _ (by positivity), hsqrt_pos _ (by positivity),
        Real.sqrt_mul (by norm_num)]
      have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
      push_cast; field_simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e1,
      MeasureTheory.integral_const_mul, h3, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    have key : (Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹ = 1 / (Real.sqrt 3 : ℂ) := by
      rw [eq_div_iff hs3']; linear_combination (1 / 3 : ℂ) * h33
    calc I * (-(Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * ∫ x in Ioi (0 : ℝ), g x))
        = -((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹) * (I * ∫ x in Ioi (0 : ℝ), g x) := by ring
      _ = -(1 / (Real.sqrt 3 : ℂ)) * (I * ∫ x in Ioi (0 : ℝ), g x) := by rw [key]
  unfold thirdOrderEichler
  rw [hV, hR]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

/-- **Proposition 7.7.19 (ii)** (`p6:prop:cuspexp`). For every `M : TwentyFn` and `K > 0`, both
`ĥ_M` and `τ ↦ ĥ_M(K τ)` have finite principal parts at all cusps. -/
theorem completion_hasFinitePrincipalParts (M : TwentyFn) {K : ℕ} (hK : 0 < K) :
    HasFinitePrincipalParts (completion M) ∧
    HasFinitePrincipalParts (fun τ ↦ completion M (scaleUHP K hK τ)) := by
  have hcl := HasFinitePrincipalParts.closure
  have hzero : HasFinitePrincipalParts (fun _ : ℍ ↦ (0 : ℂ)) := fun σ ↦
    ⟨∅, 0, by simp, 1, 1, 1, one_pos, one_pos, one_pos, fun w _ ↦ by
      simp [slashHalf]; positivity⟩
  have hsmul : ∀ (c : ℂ) (u : ℍ → ℂ), HasFinitePrincipalParts u →
      HasFinitePrincipalParts (fun τ ↦ c * u τ) := fun c u hu ↦ by
    simpa [add_zero] using hcl.1 u (fun _ ↦ 0) c hu hzero
  have hadd : ∀ {u v : ℍ → ℂ}, HasFinitePrincipalParts u → HasFinitePrincipalParts v →
      HasFinitePrincipalParts (fun τ ↦ u τ + v τ) := fun hu hv ↦ by
    simpa [one_mul] using hcl.1 _ _ 1 hu hv
  have hsub : ∀ {u v : ℍ → ℂ}, HasFinitePrincipalParts u → HasFinitePrincipalParts v →
      HasFinitePrincipalParts (fun τ ↦ u τ - v τ) := fun hu hv ↦ by
    simpa [sub_eq_add_neg, add_comm] using hcl.1 _ _ (-1) hv hu
  have hser_diff : ∀ f ∈ allTwentySeries, DifferentiableOn ℂ f {z : ℂ | ‖z‖ < 1} := all_converge.2
  have hneg_maps : MapsTo (fun z : ℂ ↦ -z) {z : ℂ | ‖z‖ < 1} {z : ℂ | ‖z‖ < 1} := fun z hz ↦ by
    simpa [norm_neg] using hz
  have hdiff_neg : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f {z : ℂ | ‖z‖ < 1} →
      DifferentiableOn ℂ (fun z ↦ f (-z)) {z : ℂ | ‖z‖ < 1} := fun hf ↦
    hf.comp differentiable_neg.differentiableOn hneg_maps
  have hphi_at1 : ∀ (Φ : ℂ → ℂ) (ν₀ : ℚ) (N : ℕ), 0 < N →
      DifferentiableOn ℂ Φ {z : ℂ | ‖z‖ < 1} →
      ∃ E p, HasFinitePrincipalPartAt
        (fun w : ℍ ↦ ee ((ν₀ : ℂ) * (w : ℂ)) * Φ (ee ((w : ℂ) / (N : ℂ)))) 1 E p :=
    hcl.2.1
  have hcexp_ee : ∀ (ν₀ : ℚ) (w : ℂ), cexp (2 * π * I * (ν₀ : ℂ) * w) = ee ((ν₀ : ℂ) * w) := by
    intro ν₀ w; unfold ee; congr 1; ring
  have hcexp_q : ∀ (w : ℂ), cexp (2 * π * I * w) = ee (w / (1 : ℕ)) := fun w ↦ by
    unfold ee; simp
  have hcexp_p : ∀ (w : ℂ), cexp (π * I * w) = ee (w / (2 : ℕ)) := fun w ↦ by
    unfold ee; congr 1; push_cast; ring
  -- 1. Third-order vector `thirdOrderCompletion`
  have hH3 : ∀ j : Fin 3, HasFinitePrincipalParts (fun w : ℍ ↦ thirdOrderCompletion (w : ℂ) j) := by
    refine hasFinitePrincipalParts_of_TS_vec thirdOrderCompletion
      MockTheta.ThirdOrder.thirdOrderT MockTheta.ThirdOrder.thirdOrderS
      MockTheta.ThirdOrder.thirdOrder_completion.2.1 MockTheta.ThirdOrder.thirdOrder_completion.2.2.1
      fun j ↦ ?_
    have hfun : (fun w : ℍ ↦ thirdOrderCompletion (w : ℂ) j) =
        fun w : ℍ ↦ MockTheta.ThirdOrder.thirdOrderVector (w : ℂ) j - thirdOrderEichler (w : ℂ) j := rfl
    rw [hfun]
    fin_cases j
    · obtain ⟨E, p, hF⟩ := hphi_at1 ThirdLocal.thirdF (-(1 / 24)) 1 one_pos
        (hser_diff ThirdLocal.thirdF (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.ThirdOrder.thirdOrderVector (w : ℂ) 0) =
          fun w : ℍ ↦ ee ((-(1 / 24 : ℚ) : ℂ) * (w : ℂ)) *
            ThirdLocal.thirdF (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [MockTheta.ThirdOrder.thirdOrderVector, Matrix.cons_val_zero, thirdOrder_f_eq_thirdF,
          Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_one, div_one, ee]
        exact congrArg₂ (· * ·) (congrArg cexp (by ring)) rfl
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 0) 1 ∅ 0 := by
        have hGeq : (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 0) =
            fun w : ℍ ↦ (2 : ℂ) * Rab (1 / 6) 0 ((3 : ℝ) * (w : ℂ) + (0 : ℝ)) := by
          funext w; rw [(thirdOrderEichler_01_eq_Rab w.im_pos).1]; simp
        rw [hGeq]; exact hasFinitePrincipalPartAt_one_Rab (by norm_num) (by norm_num) (by norm_num) 2
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
    · have hωdiff : DifferentiableOn ℂ (fun z ↦ 2 * ThirdLocal.thirdOmega z) {z : ℂ | ‖z‖ < 1} :=
        (differentiableOn_const 2).mul (hser_diff ThirdLocal.thirdOmega (by simp [allTwentySeries]))
      obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ 2 * ThirdLocal.thirdOmega z) (1 / 3) 2 (by norm_num)
        hωdiff
      have hFeq : (fun w : ℍ ↦ MockTheta.ThirdOrder.thirdOrderVector (w : ℂ) 1) =
          fun w : ℍ ↦ ee (((1 / 3 : ℚ) : ℂ) * (w : ℂ)) *
            (2 * ThirdLocal.thirdOmega (ee ((w : ℂ) / (2 : ℕ)))) := by
        funext w
        simp only [MockTheta.ThirdOrder.thirdOrderVector, Matrix.cons_val_one, Matrix.cons_val_zero,
          thirdOrder_omega_eq_thirdOmega, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
          Nat.cast_ofNat, ee]
        have h1 : cexp (2 * π * I * (w : ℂ) / 3) = cexp (2 * π * I * (1 / 3 * (w : ℂ))) :=
          congrArg cexp (by ring)
        have h2 : cexp (π * I * (w : ℂ)) = cexp (2 * π * I * ((w : ℂ) / 2)) :=
          congrArg cexp (by ring)
        rw [h1, h2]; ring
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 1) 1 ∅ 0 := by
        have hGeq : (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 1) =
            fun w : ℍ ↦ (-2 * (zeta 6)⁻¹) * Rab (1 / 3) (-(1 / 2)) ((3 : ℝ) * (w : ℂ) + (0 : ℝ)) := by
          funext w; rw [(thirdOrderEichler_01_eq_Rab w.im_pos).2]; simp
        rw [hGeq]; exact hasFinitePrincipalPartAt_one_Rab (by norm_num) (by norm_num) (by norm_num) _
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
    · have hωdiff : DifferentiableOn ℂ (fun z ↦ 2 * ThirdLocal.thirdOmega (-z)) {z : ℂ | ‖z‖ < 1} :=
        (differentiableOn_const 2).mul
          (hdiff_neg (hser_diff ThirdLocal.thirdOmega (by simp [allTwentySeries])))
      obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ 2 * ThirdLocal.thirdOmega (-z)) (1 / 3) 2 (by norm_num)
        hωdiff
      have hFeq : (fun w : ℍ ↦ MockTheta.ThirdOrder.thirdOrderVector (w : ℂ) 2) =
          fun w : ℍ ↦ ee (((1 / 3 : ℚ) : ℂ) * (w : ℂ)) *
            (2 * ThirdLocal.thirdOmega (-ee ((w : ℂ) / (2 : ℕ)))) := by
        funext w
        simp only [MockTheta.ThirdOrder.thirdOrderVector, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, thirdOrder_omega_eq_thirdOmega, Rat.cast_div, Rat.cast_one,
          Rat.cast_ofNat, Nat.cast_ofNat, ee]
        have h1 : cexp (2 * π * I * (w : ℂ) / 3) = cexp (2 * π * I * (1 / 3 * (w : ℂ))) :=
          congrArg cexp (by ring)
        have h2 : cexp (π * I * (w : ℂ)) = cexp (2 * π * I * ((w : ℂ) / 2)) :=
          congrArg cexp (by ring)
        rw [h1, h2]; ring
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 2) 1 ∅ 0 := by
        have hGeq : (fun w : ℍ ↦ thirdOrderEichler (w : ℂ) 2) =
            fun w : ℍ ↦ (2 : ℂ) * Rab (1 / 3) 0 ((3 : ℝ) * (w : ℂ) + (0 : ℝ)) := by
          funext w; rw [thirdOrderEichler_2_eq_Rab w.im_pos]; simp
        rw [hGeq]; exact hasFinitePrincipalPartAt_one_Rab (by norm_num) (by norm_num) (by norm_num) 2
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
  -- 2. Fifth-order vectors `H51`, `H52`
  have hG51_at1 : ∀ j : Fin 6, HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) j) 1 ∅ 0 := by
    have hR : ∀ (a b : ℝ) (c : ℂ), 0 < a → a < 1 →
        HasFinitePrincipalPartAt (fun w : ℍ ↦ c * Rab a b (30 * (w : ℂ))) 1 ∅ 0 :=
      fun a b c ha0 ha1 ↦ by
        simpa using hasFinitePrincipalPartAt_one_Rab (a := a) (b := b) (m := 30) (r := 0)
          ha0 ha1 (by norm_num) c
    intro j; fin_cases j
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 0) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 0) = fun w : ℍ ↦
          zeta 12 * Rab (1 / 30) (5 / 2) (30 * (w : ℂ)) +
          (zeta 12 ^ (-1 : ℤ)) * Rab (11 / 30) (5 / 2) (30 * (w : ℂ)) := by
        funext w; simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hR _ _ _ (by norm_num) (by norm_num)) (hR _ _ _ (by norm_num) (by norm_num))
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 1) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 1) = fun w : ℍ ↦
          zeta 12 * Rab (13 / 30) (5 / 2) (30 * (w : ℂ)) +
          (zeta 12 ^ (-1 : ℤ)) * Rab (23 / 30) (5 / 2) (30 * (w : ℂ)) := by
        funext w
        simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hR _ _ _ (by norm_num) (by norm_num)) (hR _ _ _ (by norm_num) (by norm_num))
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 2) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 2) = fun w : ℍ ↦
          ((-(1 / 2 : ℂ)) * Rab (19 / 60) 0 (30 * (w : ℂ)) +
           (-(1 / 2 : ℂ)) * Rab (29 / 60) 0 (30 * (w : ℂ))) +
          ((1 / 2 : ℂ) * Rab (49 / 60) 0 (30 * (w : ℂ)) +
           (1 / 2 : ℂ) * Rab (59 / 60) 0 (30 * (w : ℂ))) := by
        funext w
        simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 3) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 3) = fun w : ℍ ↦
          ((-(1 / 2 : ℂ)) * Rab (13 / 60) 0 (30 * (w : ℂ)) +
           (-(1 / 2 : ℂ)) * Rab (23 / 60) 0 (30 * (w : ℂ))) +
          ((1 / 2 : ℂ) * Rab (43 / 60) 0 (30 * (w : ℂ)) +
           (1 / 2 : ℂ) * Rab (53 / 60) 0 (30 * (w : ℂ))) := by
        funext w
        simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_three, Matrix.tail_cons,
          Matrix.head_cons]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 4) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 4) = fun w : ℍ ↦
          (((1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ)) * Rab (19 / 60) (5 / 2) (30 * (w : ℂ)) +
           ((1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ)) * Rab (29 / 60) (5 / 2) (30 * (w : ℂ))) +
          (((1 / 2 : ℂ) * zeta 24) * Rab (49 / 60) (5 / 2) (30 * (w : ℂ)) +
           ((1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ)) * Rab (59 / 60) (5 / 2) (30 * (w : ℂ))) := by
        funext w
        simp only [G51, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_four, Matrix.tail_cons,
          Matrix.head_cons]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
    · change HasFinitePrincipalPartAt (fun w : ℍ ↦ G51 (w : ℂ) 5) 1 ∅ 0
      have heq : (fun w : ℍ ↦ G51 (w : ℂ) 5) = fun w : ℍ ↦
          (((1 / 2 : ℂ) * zeta 24) * Rab (13 / 60) (5 / 2) (30 * (w : ℂ)) +
           ((1 / 2 : ℂ) * zeta 24 ^ (-1 : ℤ)) * Rab (23 / 60) (5 / 2) (30 * (w : ℂ))) +
          (((1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ)) * Rab (43 / 60) (5 / 2) (30 * (w : ℂ)) +
           ((1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ)) * Rab (53 / 60) (5 / 2) (30 * (w : ℂ))) := by
        funext w
        simp only [G51, Pi.smul_apply, smul_eq_mul,
          show (5 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
          Matrix.cons_val_succ, Matrix.cons_val_zero]; ring
      rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
        (hasFinitePrincipalPartAt_one_add_decay (hR _ _ _ (by norm_num) (by norm_num))
          (hR _ _ _ (by norm_num) (by norm_num)))
  have hH51 : ∀ j : Fin 6, HasFinitePrincipalParts (fun w : ℍ ↦ H51 (w : ℂ) j) := by
    refine hasFinitePrincipalParts_of_TS_vec H51 MockTheta.FifthOrder.Fifth.T5
      ((2 / (Real.sqrt 5 : ℂ)) • MockTheta.FifthOrder.Fifth.M5C)
      MockTheta.FifthOrder.Fifth.prop410.2.2.1
      (fun τ hτ ↦ by
        rw [MockTheta.FifthOrder.Fifth.prop410.2.2.2.1 τ hτ, Matrix.smul_mulVec])
      fun j ↦ ?_
    have hsplit : (fun w : ℍ ↦ H51 (w : ℂ) j) =
        fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) j - G51 (w : ℂ) j := by
      funext w
      have h := congrFun (MockTheta.FifthOrder.Fifth.prop410.1 (w : ℂ) w.im_pos) j
      simp only [Pi.add_apply] at h; linear_combination -h
    rw [hsplit]
    fin_cases j
    · obtain ⟨E, p, hF⟩ := hphi_at1 Fifth.f0 (-(1 / 60)) 1 one_pos
        (hser_diff Fifth.f0 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 0) =
          fun w : ℍ ↦ ee ((-(1 / 60 : ℚ) : ℂ) * (w : ℂ)) * Fifth.f0 (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51, Matrix.cons_val_zero, hcexp_q]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 0)⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 Fifth.f1 (11 / 60) 1 one_pos
        (hser_diff Fifth.f1 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 1) =
          fun w : ℍ ↦ ee (((11 / 60 : ℚ) : ℂ) * (w : ℂ)) * Fifth.f1 (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51, Matrix.cons_val_one, Matrix.cons_val_zero, hcexp_q]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 1)⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ -1 + Fifth.F0 z) (-(1 / 240)) 2 (by norm_num)
        ((differentiableOn_const _).add (hser_diff Fifth.F0 (by simp [allTwentySeries])))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 2) =
          fun w : ℍ ↦ ee ((-(1 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            (-1 + Fifth.F0 (ee ((w : ℂ) / (2 : ℕ)))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 2)⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 Fifth.F1 (71 / 240) 2 (by norm_num)
        (hser_diff Fifth.F1 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 3) =
          fun w : ℍ ↦ ee (((71 / 240 : ℚ) : ℂ) * (w : ℂ)) * Fifth.F1 (ee ((w : ℂ) / (2 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51, Matrix.cons_val_three, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 3)⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ -1 + Fifth.F0 (-z)) (-(1 / 240)) 2 (by norm_num)
        ((differentiableOn_const _).add
          (hdiff_neg (hser_diff Fifth.F0 (by simp [allTwentySeries]))))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 4) =
          fun w : ℍ ↦ ee ((-(1 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            (-1 + Fifth.F0 (-ee ((w : ℂ) / (2 : ℕ)))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51, Matrix.cons_val_four, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 4)⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ Fifth.F1 (-z)) (71 / 240) 2 (by norm_num)
        (hdiff_neg (hser_diff Fifth.F1 (by simp [allTwentySeries])))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F51 (w : ℂ) 5) =
          fun w : ℍ ↦ ee (((71 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            Fifth.F1 (-ee ((w : ℂ) / (2 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F51,
          show (5 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
          Matrix.cons_val_succ, Matrix.cons_val_zero, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) (hG51_at1 5)⟩
  have hH52 : ∀ j : Fin 6, HasFinitePrincipalParts (fun w : ℍ ↦ H52 (w : ℂ) j) := by
    refine hasFinitePrincipalParts_of_TS_vec H52 MockTheta.FifthOrder.Fifth.T5
      ((2 / (Real.sqrt 5 : ℂ)) • MockTheta.FifthOrder.Fifth.M5C)
      MockTheta.FifthOrder.Fifth.prop413.2.2.1
      (fun τ hτ ↦ by
        rw [MockTheta.FifthOrder.Fifth.prop413.2.2.2.1 τ hτ, Matrix.smul_mulVec])
      fun j ↦ ?_
    have hsplit : (fun w : ℍ ↦ H52 (w : ℂ) j) =
        fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) j - G52 (w : ℂ) j := by
      funext w
      have h := congrFun (MockTheta.FifthOrder.Fifth.prop413.1 (w : ℂ) w.im_pos) j
      simp only [Pi.add_apply] at h; linear_combination -h
    have hG52j : HasFinitePrincipalPartAt (fun w : ℍ ↦ G52 (w : ℂ) j) 1 ∅ 0 := by
      have h := hasFinitePrincipalPartAt_one_const_mul (-1) (hG51_at1 j)
      have hz : (fun ν : ℚ ↦ (-1 : ℂ) * (0 : ℚ → ℂ) ν) = 0 := by funext _; simp
      rw [hz] at h
      simpa [G52, Pi.neg_apply] using h
    rw [hsplit]
    fin_cases j
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ 2 * Fifth.psi0 z) (-(1 / 60)) 1 one_pos
        ((differentiableOn_const 2).mul (hser_diff Fifth.psi0 (by simp [allTwentySeries])))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 0) =
          fun w : ℍ ↦ ee ((-(1 / 60 : ℚ) : ℂ) * (w : ℂ)) *
            (2 * Fifth.psi0 (ee ((w : ℂ) / (1 : ℕ)))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52, Matrix.cons_val_zero, hcexp_q]
        unfold ee
        have hc : cexp (2 * π * I * (-1 / 60 : ℂ) * (w : ℂ)) =
            cexp (2 * π * I * ((-(1 / 60 : ℚ) : ℂ) * (w : ℂ))) := congrArg cexp (by push_cast; ring)
        rw [hc]; ring
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ 2 * Fifth.psi1 z) (11 / 60) 1 one_pos
        ((differentiableOn_const 2).mul (hser_diff Fifth.psi1 (by simp [allTwentySeries])))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 1) =
          fun w : ℍ ↦ ee (((11 / 60 : ℚ) : ℂ) * (w : ℂ)) *
            (2 * Fifth.psi1 (ee ((w : ℂ) / (1 : ℕ)))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52, Matrix.cons_val_one, Matrix.cons_val_zero, hcexp_q]
        unfold ee
        have hc : cexp (2 * π * I * (11 / 60 : ℂ) * (w : ℂ)) =
            cexp (2 * π * I * (((11 / 60 : ℚ) : ℂ) * (w : ℂ))) := congrArg cexp (by push_cast; ring)
        rw [hc]; ring
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ Fifth.phi0 (-z)) (-(1 / 240)) 2 (by norm_num)
        (hdiff_neg (hser_diff Fifth.phi0 (by simp [allTwentySeries])))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 2) =
          fun w : ℍ ↦ ee ((-(1 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            Fifth.phi0 (-ee ((w : ℂ) / (2 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 (fun z ↦ -Fifth.phi1 (-z)) (-(49 / 240)) 2 (by norm_num)
        (hdiff_neg (hser_diff Fifth.phi1 (by simp [allTwentySeries]))).neg
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 3) =
          fun w : ℍ ↦ ee ((-(49 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            (-Fifth.phi1 (-ee ((w : ℂ) / (2 : ℕ)))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52, Matrix.cons_val_three, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee
        have hc : cexp (2 * π * I * (-49 / 240 : ℂ) * (w : ℂ)) =
            cexp (2 * π * I * ((-(49 / 240 : ℚ) : ℂ) * (w : ℂ))) := congrArg cexp (by push_cast; ring)
        rw [hc]; ring
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 Fifth.phi0 (-(1 / 240)) 2 (by norm_num)
        (hser_diff Fifth.phi0 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 4) =
          fun w : ℍ ↦ ee ((-(1 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            Fifth.phi0 (ee ((w : ℂ) / (2 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52, Matrix.cons_val_four, Matrix.tail_cons,
          Matrix.head_cons, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 Fifth.phi1 (-(49 / 240)) 2 (by norm_num)
        (hser_diff Fifth.phi1 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ MockTheta.FifthOrder.Fifth.F52 (w : ℂ) 5) =
          fun w : ℍ ↦ ee ((-(49 / 240 : ℚ) : ℂ) * (w : ℂ)) *
            Fifth.phi1 (ee ((w : ℂ) / (2 : ℕ))) := by
        funext w
        simp only [MockTheta.FifthOrder.Fifth.F52,
          show (5 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
          Matrix.cons_val_succ, Matrix.cons_val_zero, hcexp_p]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG52j⟩
  -- 3. Seventh-order vector `H7`
  have hH7 : ∀ j : Fin 3, HasFinitePrincipalParts (fun w : ℍ ↦ H7 (w : ℂ) j) := by
    refine hasFinitePrincipalParts_of_TS_vec H7 MockTheta.SeventhOrder.T7Diag MockTheta.SeventhOrder.M7C
      (fun τ hτ ↦ MockTheta.SeventhOrder.H7_T hτ) (fun τ hτ ↦ MockTheta.SeventhOrder.H7_S hτ) fun j ↦ ?_
    have hsplit : (fun w : ℍ ↦ H7 (w : ℂ) j) = fun w : ℍ ↦ F7 (w : ℂ) j - G7 (w : ℂ) j := by
      funext w
      have h := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 w.im_pos) j
      simp only [Pi.add_apply] at h; linear_combination -h
    rw [hsplit]
    have hR : ∀ (a b : ℝ) (c : ℂ), 0 < a → a < 1 →
        HasFinitePrincipalPartAt (fun w : ℍ ↦ c * Rab a b (21 * (w : ℂ))) 1 ∅ 0 :=
      fun a b c ha0 ha1 ↦ by
        simpa using hasFinitePrincipalPartAt_one_Rab (a := a) (b := b) (m := 21) (r := 0)
          ha0 ha1 (by norm_num) c
    fin_cases j
    · obtain ⟨E, p, hF⟩ := hphi_at1 MockTheta.SeventhOrder.F0 (-(1 / 168)) 1 one_pos
        (hser_diff MockTheta.SeventhOrder.F0 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ F7 (w : ℂ) 0) =
          fun w : ℍ ↦ ee ((-(1 / 168 : ℚ) : ℂ) * (w : ℂ)) *
            MockTheta.SeventhOrder.F0 (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [F7, Matrix.cons_val_zero, hcexp_q]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ G7 (w : ℂ) 0) 1 ∅ 0 := by
        have heq : (fun w : ℍ ↦ G7 (w : ℂ) 0) = fun w : ℍ ↦
            (-zeta 84 ^ (-13 : ℤ)) * Rab (13 / 42) (-(1 / 2)) (21 * (w : ℂ)) +
            (-zeta 84) * Rab (41 / 42) (-(1 / 2)) (21 * (w : ℂ)) := by
          funext w; simp only [G7, Pi.neg_apply, Matrix.cons_val_zero]; ring
        rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
          (hR _ _ _ (by norm_num) (by norm_num)) (hR _ _ _ (by norm_num) (by norm_num))
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 MockTheta.SeventhOrder.F2 (47 / 168) 1 one_pos
        (hser_diff MockTheta.SeventhOrder.F2 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ F7 (w : ℂ) 1) =
          fun w : ℍ ↦ ee (((47 / 168 : ℚ) : ℂ) * (w : ℂ)) *
            MockTheta.SeventhOrder.F2 (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [F7, Matrix.cons_val_one, Matrix.cons_val_zero, hcexp_q]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ G7 (w : ℂ) 1) 1 ∅ 0 := by
        have heq : (fun w : ℍ ↦ G7 (w : ℂ) 1) = fun w : ℍ ↦
            (-zeta 84 ^ (29 : ℤ)) * Rab (11 / 42) (-(5 / 2)) (21 * (w : ℂ)) +
            (-zeta 84 ^ (-41 : ℤ)) * Rab (25 / 42) (-(5 / 2)) (21 * (w : ℂ)) := by
          funext w; simp only [G7, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
          (hR _ _ _ (by norm_num) (by norm_num)) (hR _ _ _ (by norm_num) (by norm_num))
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
    · obtain ⟨E, p, hF⟩ := hphi_at1 MockTheta.SeventhOrder.F1 (-(25 / 168)) 1 one_pos
        (hser_diff MockTheta.SeventhOrder.F1 (by simp [allTwentySeries]))
      have hFeq : (fun w : ℍ ↦ F7 (w : ℂ) 2) =
          fun w : ℍ ↦ ee ((-(25 / 168 : ℚ) : ℂ) * (w : ℂ)) *
            MockTheta.SeventhOrder.F1 (ee ((w : ℂ) / (1 : ℕ))) := by
        funext w
        simp only [F7, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hcexp_q]
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      have hG : HasFinitePrincipalPartAt (fun w : ℍ ↦ G7 (w : ℂ) 2) 1 ∅ 0 := by
        have heq : (fun w : ℍ ↦ G7 (w : ℂ) 2) = fun w : ℍ ↦
            (-zeta 28 ^ (5 : ℤ)) * Rab (23 / 42) (-(3 / 2)) (21 * (w : ℂ)) +
            (-zeta 28 ^ (-9 : ℤ)) * Rab (37 / 42) (-(3 / 2)) (21 * (w : ℂ)) := by
          funext w
          simp only [G7, Pi.neg_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          ring
        rw [heq]; exact hasFinitePrincipalPartAt_one_add_decay
          (hR _ _ _ (by norm_num) (by norm_num)) (hR _ _ _ (by norm_num) (by norm_num))
      exact ⟨E, p, hasFinitePrincipalPartAt_one_sub (hFeq.symm ▸ hF) hG⟩
  -- 4. Eta quotients `E_chi`, `E_rho`, `E_b`, `E_nu`
  have hEchi : HasFinitePrincipalParts E_chi := by
    have h := hcl.2.2.2.2 ![3, 1, 6] (fun i ↦ by fin_cases i <;> decide) ![4, -1, -2] (by decide)
    have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
        LerchSums.eta (((![3, 1, 6] : Fin 3 → ℕ) i : ℂ) * (w : ℂ)) ^
          ((![4, -1, -2] : Fin 3 → ℤ) i)) = E_chi := by
      funext w; unfold E_chi; rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, Nat.cast_one, one_mul,
        zpow_ofNat, _root_.zpow_neg_one]
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]; ring
    exact hfun ▸ h
  have hErho : HasFinitePrincipalParts E_rho := by
    have h := hcl.2.2.2.2 ![6, 2, 3] (fun i ↦ by fin_cases i <;> decide) ![4, -1, -2] (by decide)
    have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
        LerchSums.eta (((![6, 2, 3] : Fin 3 → ℕ) i : ℂ) * (w : ℂ)) ^
          ((![4, -1, -2] : Fin 3 → ℤ) i)) = E_rho := by
      funext w; unfold E_rho; rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, zpow_ofNat, _root_.zpow_neg_one]
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]; ring
    exact hfun ▸ h
  have hEb : HasFinitePrincipalParts E_b := by
    have h := hcl.2.2.2.2 ![2, 1, 4] (fun i ↦ by fin_cases i <;> decide) ![7, -3, -3] (by decide)
    have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
        LerchSums.eta (((![2, 1, 4] : Fin 3 → ℕ) i : ℂ) * (w : ℂ)) ^
          ((![7, -3, -3] : Fin 3 → ℤ) i)) = E_b := by
      funext w; unfold E_b; rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, Nat.cast_one, one_mul, zpow_ofNat]
    exact hfun ▸ h
  have hEnu : HasFinitePrincipalParts E_nu := by
    have h := hcl.2.2.2.2 ![4, 2] (fun i ↦ by fin_cases i <;> decide) ![3, -2] (by decide)
    have hfun : (fun w : ℍ ↦ ∏ i : Fin 2,
        LerchSums.eta (((![4, 2] : Fin 2 → ℕ) i : ℂ) * (w : ℂ)) ^
          ((![3, -2] : Fin 2 → ℤ) i)) = E_nu := by
      funext w; unfold E_nu; rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, zpow_ofNat]
    exact hfun ▸ h
  -- Helpers for `τ ↦ 2τ` and `τ ↦ τ + 1/2`
  have h2_aff : ∀ (u : ℍ → ℂ), HasFinitePrincipalParts u →
      HasFinitePrincipalParts (fun τ : ℍ ↦ u (scaleUHP 2 (by norm_num) τ)) := fun u hu ↦ by
    have h := hcl.2.2.1 u 2 1 0 (by norm_num) one_pos hu
    have heq : (fun τ : ℍ ↦ u (affineUHP 2 1 0 (by norm_num) one_pos τ)) =
        fun τ : ℍ ↦ u (scaleUHP 2 (by norm_num) τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext
      change ((2 : ℕ) * (τ : ℂ) + (0 : ℤ)) / (1 : ℕ) = (2 : ℕ) * (τ : ℂ); simp
    exact heq ▸ h
  have hhalf_aff : ∀ (u : ℍ → ℂ), HasFinitePrincipalParts u →
      HasFinitePrincipalParts (fun τ : ℍ ↦ u (addHalfUHP τ)) := fun u hu ↦ by
    have h := hcl.2.2.1 u 2 2 1 (by norm_num) (by norm_num) hu
    have heq : (fun τ : ℍ ↦ u (affineUHP 2 2 1 (by norm_num) (by norm_num) τ)) =
        fun τ : ℍ ↦ u (addHalfUHP τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext
      change ((2 : ℕ) * (τ : ℂ) + (1 : ℤ)) / (2 : ℕ) = (τ : ℂ) + 1 / 2
      push_cast; ring
    exact heq ▸ h
  have h2_val : ∀ (G : ℂ → ℂ), HasFinitePrincipalParts (fun w : ℍ ↦ G (w : ℂ)) →
      HasFinitePrincipalParts (fun w : ℍ ↦ G (2 * (w : ℂ))) := fun G hG ↦ by
    have h := h2_aff (fun w : ℍ ↦ G (w : ℂ)) hG
    have heq : (fun w : ℍ ↦ G ((scaleUHP 2 (by norm_num) w : ℍ) : ℂ)) =
        fun w : ℍ ↦ G (2 * (w : ℂ)) := by
      funext w; congr 1
    exact heq ▸ h
  -- 5. Assemble `HasFinitePrincipalParts (completion M)` for all 20 functions
  have hmain : HasFinitePrincipalParts (completion M) := by
    have hhf : HasFinitePrincipalParts hHat_f := hH3 0
    have hhom : HasFinitePrincipalParts hHat_omega :=
      hsmul (1 / 2) _ (h2_val (fun z ↦ thirdOrderCompletion z 1) (hH3 1))
    cases M with
    | f => exact hhf
    | phi => exact hsmul (1 / 2) _ (hadd (hsmul (ee (1 / 48)) _ (hhalf_aff _ hhf)) hEb)
    | psi => exact hsmul (1 / 4) _ (hsub hEb (hsmul (ee (1 / 48)) _ (hhalf_aff _ hhf)))
    | chi => exact hadd (hsmul (1 / 4) _ hhf) (hsmul (3 / 4) _ hEchi)
    | f0 => exact hH51 0
    | f1 => exact hH51 1
    | F0 => exact h2_val (fun z ↦ H51 z 2) (hH51 2)
    | F1 => exact h2_val (fun z ↦ H51 z 3) (hH51 3)
    | phi0 => exact h2_val (fun z ↦ H52 z 4) (hH52 4)
    | phi1 => exact h2_val (fun z ↦ H52 z 5) (hH52 5)
    | psi0 => exact hsmul (1 / 2) _ (hH52 0)
    | psi1 => exact hsmul (1 / 2) _ (hH52 1)
    | chi0 =>
      exact hsub (hsmul 2 _ (h2_val (fun z ↦ H51 z 2) (hH51 2)))
        (h2_val (fun z ↦ H52 z 2) (hH52 2))
    | chi1 =>
      exact hsub (hsmul 2 _ (h2_val (fun z ↦ H51 z 3) (hH51 3)))
        (h2_val (fun z ↦ H52 z 3) (hH52 3))
    | sevF0 => exact hH7 0
    | sevF1 => exact hH7 2
    | sevF2 => exact hH7 1
    | omega => exact hhom
    | rho => exact hsub (hsmul (3 / 2) _ hErho) (hsmul (1 / 2) _ hhom)
    | nu => exact hsub hEnu (h2_aff _ hhom)
  -- 6. Second conjunct: dilation by `K`
  refine ⟨hmain, ?_⟩
  have h := hcl.2.2.1 (completion M) K 1 0 hK one_pos hmain
  have heq : (fun τ : ℍ ↦ completion M (affineUHP K 1 0 hK one_pos τ)) =
      fun τ : ℍ ↦ completion M (scaleUHP K hK τ) := by
    funext τ; congr 1; apply UpperHalfPlane.ext
    change ((K : ℕ) * (τ : ℂ) + (0 : ℤ)) / (1 : ℕ) = (K : ℕ) * (τ : ℂ); simp
  exact heq ▸ h

/-! ### Rows 7.7.21–7.7.22, 7.7.24–7.7.26: Type `(N)` series, levels `K_M`, dilation law -/

/-- A function `N : ℂ → ℂ` is of type `(N)` (`p6:eq:typeN`) if it has a polynomially bounded
expansion `∑_{n ≥ 1} c(n/Q) Γ(1/2, 4π (n/Q) y) e(-(n/Q) τ)` on `ℍ`. -/
def IsTypeN (N : ℂ → ℂ) : Prop :=
  ∃ (Q : ℕ) (hQ : 0 < Q) (c : ℕ → ℂ) (C A : ℝ), 0 ≤ C ∧ 0 ≤ A ∧
    (∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) ∧
    (∀ τ : ℍ,
      let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
      HasSum (fun n : ℕ ↦
        c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (N (τ : ℂ)))

/-! ### Auxiliary lemmas for Lemma 7.7.26 (`p6:lem:Nseries`) -/

private lemma poly_mul_exp_summable {Q : ℕ} (hQ : 0 < Q) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ) / (Q : ℝ)) ^ A *
      Real.exp (-δ * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)))) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let N : ℕ := Nat.ceil A
  let c : ℝ := δ / 2
  have hc : 0 < c := half_pos hδ
  let r : ℝ := Real.exp (-(c / (Q : ℝ)))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos hc hQr)
  let K : ℝ := (N.factorial : ℝ) / c ^ N * Real.exp c * r
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
  set x : ℝ := ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have h1x : 1 ≤ 1 + x := by linarith
  have hpow : (1 + x) ^ A ≤ (1 + x) ^ N := by
    rw [← Real.rpow_natCast (1 + x) N]
    exact Real.rpow_le_rpow_of_exponent_le h1x (Nat.le_ceil A)
  have hu0 : 0 ≤ c * (1 + x) := by positivity
  have hexp_pow : (c * (1 + x)) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * (1 + x)) :=
    Real.pow_div_factorial_le_exp (c * (1 + x)) hu0 N
  have h1xN : (1 + x) ^ N ≤ (N.factorial : ℝ) / c ^ N * Real.exp (c * (1 + x)) := by
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hcN : (0 : ℝ) < c ^ N := pow_pos hc N
    rw [mul_pow] at hexp_pow
    have h1 : c ^ N * (1 + x) ^ N ≤ (N.factorial : ℝ) * Real.exp (c * (1 + x)) := by
      have := (div_le_iff₀ hfac).mp hexp_pow
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hcN]
    linarith
  have hmul : (1 + x) ^ A * Real.exp (-δ * x) ≤
      ((N.factorial : ℝ) / c ^ N * Real.exp (c * (1 + x))) * Real.exp (-δ * x) :=
    mul_le_mul_of_nonneg_right (le_trans hpow h1xN) (Real.exp_pos _).le
  have hrn : r * r ^ n = Real.exp (-c * x) := by
    dsimp only [r, x]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  calc (1 + x) ^ A * Real.exp (-δ * x)
      ≤ ((N.factorial : ℝ) / c ^ N * Real.exp (c * (1 + x))) * Real.exp (-δ * x) := hmul
    _ = (N.factorial : ℝ) / c ^ N * Real.exp c * Real.exp (-c * x) := by
        rw [show c * (1 + x) = c + c * x by ring, Real.exp_add]
        rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
        congr 3; dsimp only [c]; ring
    _ = K * r ^ n := by
        dsimp only [K]
        rw [← hrn]; ring

private noncomputable def incGammaExp (x : ℝ) : ℝ :=
  MockTheta.HarmonicMaass.incGamma (1 / 2) x * Real.exp x

private lemma hasDerivAt_incGammaExp {x : ℝ} (hx : 0 < x) :
    HasDerivAt incGammaExp (incGammaExp x - x ^ (-(1 / 2 : ℝ))) x := by
  have h1 := (MockTheta.HarmonicMaass.incGamma_hasDerivAt (1 / 2)).2.2.1 x hx
  have h2 := Real.hasDerivAt_exp x
  refine (h1.mul h2).congr_deriv ?_
  unfold incGammaExp
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
  rw [hhalf]
  linear_combination -(x ^ (-(1 / 2 : ℝ))) * hexp

private lemma iteratedDeriv_sub_of_contDiffOn {k : ℕ} :
    ∀ {f g : ℝ → ℝ}, ContDiffOn ℝ (k : ℕ∞ω) f (Ioi 0) → ContDiffOn ℝ (k : ℕ∞ω) g (Ioi 0) →
      ∀ {x : ℝ}, 0 < x →
        iteratedDeriv k (fun t ↦ f t - g t) x = iteratedDeriv k f x - iteratedDeriv k g x := by
  induction k with
  | zero =>
    intro f g _ _ x _
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro f g hf hg x hx
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hf hg
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun t ↦ f t - g t) =ᶠ[𝓝 x] fun t ↦ deriv f t - deriv g t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have hdf : DifferentiableAt ℝ f t := hf.1.differentiableAt (Ioi_mem_nhds ht)
      have hdg : DifferentiableAt ℝ g t := hg.1.differentiableAt (Ioi_mem_nhds ht)
      exact (hdf.hasDerivAt.sub hdg.hasDerivAt).deriv
    rw [hev.iteratedDeriv_eq]
    exact ih hf.2.2 hg.2.2 hx

private lemma rpow_contDiffOn_and_iteratedDeriv (k : ℕ) :
    ∀ α : ℝ, ContDiffOn ℝ (k : ℕ∞ω) (fun t : ℝ ↦ t ^ α) (Ioi 0) ∧
      ∃ c : ℝ, ∀ x : ℝ, 0 < x → iteratedDeriv k (fun t : ℝ ↦ t ^ α) x = c * x ^ (α - k) := by
  induction k with
  | zero =>
    intro α
    refine ⟨contDiffOn_zero.2 (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht)),
      1, fun x _ ↦ by simp [iteratedDeriv_zero]⟩
  | succ k ih =>
    intro α
    obtain ⟨hcd, c, hc⟩ := ih (α - 1)
    have hderiv_eq : EqOn (deriv (fun t : ℝ ↦ t ^ α)) (fun t : ℝ ↦ α * t ^ (α - 1)) (Ioi 0) := by
      intro x hx
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).deriv
    have hcd_succ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun t : ℝ ↦ t ^ α) (Ioi 0) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).differentiableAt.differentiableWithinAt,
        by simp, (contDiffOn_const.mul hcd).congr hderiv_eq⟩
    refine ⟨hcd_succ, α * c, fun x hx ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ t ^ α) =ᶠ[𝓝 x] fun t : ℝ ↦ α * t ^ (α - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact hderiv_eq ht
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hc x hx]
    push_cast
    rw [show α - 1 - (k : ℝ) = α - ((k : ℝ) + 1) by ring]
    ring

private lemma incGammaExp_contDiffOn_and_bound (k : ℕ) :
    ContDiffOn ℝ (k : ℕ∞ω) incGammaExp (Ioi 0) ∧
      ∀ x₀ : ℝ, 0 < x₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, x₀ ≤ x → |iteratedDeriv k incGammaExp x| ≤ B := by
  induction k with
  | zero =>
    have hcont : ContinuousOn incGammaExp (Ioi 0) :=
      ((MockTheta.HarmonicMaass.incGamma_hasDerivAt (1 / 2)).2.2.2.continuousOn).mul
        Real.continuous_exp.continuousOn
    refine ⟨contDiffOn_zero.2 hcont, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨C, hC⟩ := MockTheta.HarmonicMaass.incGamma_le (1 / 2) hx₀
    refine ⟨max 0 C * x₀ ^ (-(1 / 2 : ℝ)), by positivity, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
    have hnn : 0 ≤ incGammaExp x :=
      mul_nonneg ((MockTheta.HarmonicMaass.incGamma_hasDerivAt (1 / 2)).2.1 x hxpos).le (Real.exp_pos _).le
    rw [iteratedDeriv_zero, abs_of_nonneg hnn]
    have hle := hC x hx
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : incGammaExp x ≤ C * x ^ (-(1 / 2 : ℝ)) := by
      unfold incGammaExp
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos x).le
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring] at hmul
      calc MockTheta.HarmonicMaass.incGamma (1 / 2) x * Real.exp x
          ≤ C * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-x)) * Real.exp x := hmul
        _ = C * x ^ (-(1 / 2 : ℝ)) * (Real.exp (-x) * Real.exp x) := by ring
        _ = C * x ^ (-(1 / 2 : ℝ)) := by rw [hexp, mul_one]
    have h2 : x ^ (-(1 / 2 : ℝ)) ≤ x₀ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx₀ hx (by norm_num)
    calc incGammaExp x ≤ C * x ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ max 0 C * x ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hxpos.le _)
      _ ≤ max 0 C * x₀ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (le_max_left _ _)
  | succ k ih =>
    obtain ⟨hcd_k, hbd_k⟩ := ih
    obtain ⟨hcd_rp, c_k, hc_k⟩ := rpow_contDiffOn_and_iteratedDeriv k (-(1 / 2 : ℝ))
    have hderiv_eq : EqOn (deriv incGammaExp) (fun t : ℝ ↦ incGammaExp t - t ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
      fun x hx ↦ (hasDerivAt_incGammaExp hx).deriv
    have hcd_succ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) incGammaExp (Ioi 0) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx ↦ (hasDerivAt_incGammaExp hx).differentiableAt.differentiableWithinAt,
        by simp, (hcd_k.sub hcd_rp).congr hderiv_eq⟩
    refine ⟨hcd_succ, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨B, hB0, hB⟩ := hbd_k x₀ hx₀
    refine ⟨B + |c_k| * x₀ ^ (-(1 / 2 : ℝ) - k), by positivity, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
    rw [iteratedDeriv_succ']
    have hev : deriv incGammaExp =ᶠ[𝓝 x] fun t : ℝ ↦ incGammaExp t - t ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      exact hderiv_eq ht
    rw [hev.iteratedDeriv_eq]
    have hsub := iteratedDeriv_sub_of_contDiffOn hcd_k hcd_rp hxpos
    rw [hsub, hc_k x hxpos]
    have hrp_le : x ^ (-(1 / 2 : ℝ) - k) ≤ x₀ ^ (-(1 / 2 : ℝ) - k) :=
      Real.rpow_le_rpow_of_nonpos hx₀ hx (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc |iteratedDeriv k incGammaExp x - c_k * x ^ (-(1 / 2 : ℝ) - k)|
        ≤ |iteratedDeriv k incGammaExp x| + |c_k * x ^ (-(1 / 2 : ℝ) - k)| := abs_sub _ _
      _ ≤ B + |c_k| * |x ^ (-(1 / 2 : ℝ) - k)| := by
          rw [abs_mul]; exact add_le_add (hB x hx) le_rfl
      _ = B + |c_k| * x ^ (-(1 / 2 : ℝ) - k) := by
          rw [abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
      _ ≤ B + |c_k| * x₀ ^ (-(1 / 2 : ℝ) - k) := by
          gcongr

private lemma norm_iteratedFDeriv_comp_clm_real {k : ℕ} :
    ∀ {g : ℝ → ℝ} (L : ℂ →L[ℝ] ℝ) {z : ℂ}, ContDiffOn ℝ (k : ℕ∞ω) g (Ioi 0) → 0 < L z →
      ‖iteratedFDeriv ℝ k (fun w ↦ g (L w)) z‖ ≤ |iteratedDeriv k g (L z)| * ‖L‖ ^ k := by
  induction k with
  | zero =>
    intro g L z _ _
    simp [norm_iteratedFDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    intro g L z hg hLz
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hg
    rw [← norm_iteratedFDeriv_fderiv]
    have hLz_ev : ∀ᶠ w in 𝓝 z, 0 < L w :=
      L.continuous.continuousAt.eventually (Ioi_mem_nhds hLz)
    let T : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingleton ℝ L
    have hT_norm : ‖T‖ = ‖L‖ := ContinuousLinearMap.norm_toSpanSingleton L
    have hfderiv_ev : fderiv ℝ (fun w ↦ g (L w)) =ᶠ[𝓝 z] fun w ↦ T (deriv g (L w)) := by
      filter_upwards [hLz_ev] with w hLw
      have hdg : HasDerivAt g (deriv g (L w)) (L w) :=
        (hg.1.differentiableAt (Ioi_mem_nhds hLw)).hasDerivAt
      have hcomp : HasFDerivAt (fun u ↦ g (L u)) (deriv g (L w) • L) w :=
        hdg.comp_hasFDerivAt w L.hasFDerivAt
      exact hcomp.fderiv
    rw [(hfderiv_ev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hdg_cd : ContDiffAt ℝ (k : ℕ∞ω) (deriv g) (L z) :=
      hg.2.2.contDiffAt (Ioi_mem_nhds hLz)
    have hcomp_cd : ContDiffAt ℝ (k : ℕ∞ω) (fun w ↦ deriv g (L w)) z :=
      hdg_cd.comp z L.contDiff.contDiffAt
    have hleft := T.iteratedFDeriv_comp_left hcomp_cd (le_refl (k : ℕ∞ω))
    change ‖iteratedFDeriv ℝ k (⇑T ∘ fun w ↦ deriv g (L w)) z‖ ≤ _
    rw [hleft]
    have hle := T.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fun w ↦ deriv g (L w)) z)
    have hih := ih L hg.2.2 hLz
    rw [iteratedDeriv_succ', pow_succ']
    calc ‖T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun w ↦ deriv g (L w)) z)‖
        ≤ ‖T‖ * ‖iteratedFDeriv ℝ k (fun w ↦ deriv g (L w)) z‖ := hle
      _ = ‖L‖ * ‖iteratedFDeriv ℝ k (fun w ↦ deriv g (L w)) z‖ := by rw [hT_norm]
      _ ≤ ‖L‖ * (|iteratedDeriv k (deriv g) (L z)| * ‖L‖ ^ k) :=
          mul_le_mul_of_nonneg_left hih (norm_nonneg L)
      _ = |iteratedDeriv k (deriv g) (L z)| * (‖L‖ * ‖L‖ ^ k) := by ring

private lemma norm_iteratedFDeriv_cexp_comp_clm (M : ℂ →L[ℝ] ℂ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w ↦ cexp (M w)) z‖ ≤ ‖M‖ ^ k * ‖cexp (M z)‖ := by
  induction k generalizing z with
  | zero =>
    simp [norm_iteratedFDeriv_zero]
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    let T : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ M).restrictScalars ℝ
    have hT_norm : ‖T‖ ≤ ‖M‖ := by
      have h1 : ‖T‖ = ‖ContinuousLinearMap.toSpanSingleton ℂ M‖ := rfl
      rw [h1, ContinuousLinearMap.norm_toSpanSingleton]
    have hfderiv_eq : fderiv ℝ (fun w ↦ cexp (M w)) = fun w ↦ T (cexp (M w)) := by
      funext w
      have h1 := ((Complex.hasDerivAt_exp (M w)).hasFDerivAt.restrictScalars ℝ).comp w M.hasFDerivAt
      change fderiv ℝ (cexp ∘ ⇑M) w = T (cexp (M w))
      rw [h1.fderiv]
      ext v
      simp [T, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
    rw [hfderiv_eq]
    have hcd : ContDiffAt ℝ (k : ℕ∞ω) (fun w ↦ cexp (M w)) z :=
      ((Complex.contDiff_exp (n := (k : ℕ∞ω))).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp
        M.contDiff |>.contDiffAt
    have hleft := T.iteratedFDeriv_comp_left hcd (le_refl (k : ℕ∞ω))
    change ‖iteratedFDeriv ℝ k (⇑T ∘ fun w ↦ cexp (M w)) z‖ ≤ _
    rw [hleft]
    have hle := T.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fun w ↦ cexp (M w)) z)
    calc ‖T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun w ↦ cexp (M w)) z)‖
        ≤ ‖T‖ * ‖iteratedFDeriv ℝ k (fun w ↦ cexp (M w)) z‖ := hle
      _ ≤ ‖M‖ * (‖M‖ ^ k * ‖cexp (M z)‖) :=
          mul_le_mul hT_norm (ih z) (norm_nonneg _) (norm_nonneg M)
      _ = ‖M‖ ^ (k + 1) * ‖cexp (M z)‖ := by rw [pow_succ']; ring

private lemma contDiffOn_tsum_nat {k : ℕ} :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Set ℂ} (_hU : IsOpen U) (_hUp : IsPreconnected U) {z₀ : ℂ} (_hz₀ : z₀ ∈ U)
      {f : ℕ → ℂ → F} {v : ℕ → ℕ → ℝ},
      (∀ n, ContDiffOn ℝ (k : ℕ∞ω) (f n) U) →
      (∀ j ≤ k, Summable (v j)) →
      (∀ j ≤ k, ∀ n, ∀ z ∈ U, ‖iteratedFDeriv ℝ j (f n) z‖ ≤ v j n) →
      ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ ∑' n, f n z) U := by
  induction k with
  | zero =>
    intro F _ _ _ U _ _ _ _ f v hf hv hbd
    rw [Nat.cast_zero, contDiffOn_zero]
    refine continuousOn_tsum (fun n ↦ (hf n).continuousOn) (hv 0 le_rfl) (fun n z hz ↦ ?_)
    simpa [norm_iteratedFDeriv_zero] using hbd 0 le_rfl n z hz
  | succ k ih =>
    intro F _ _ _ U hU hUp z₀ hz₀ f v hf hv hbd
    have hfd : ∀ z ∈ U, HasFDerivAt (fun w ↦ ∑' n, f n w) (∑' n, fderiv ℝ (f n) z) z := by
      intro z hz
      refine hasFDerivAt_tsum_of_isPreconnected (hv 1 (by omega)) hU hUp
        (fun n w hw ↦ ?_) (fun n w hw ↦ ?_) hz₀ ?_ hz
      · have hcd1 : ContDiffOn ℝ 1 (f n) U := (hf n).of_le (by norm_cast; omega)
        exact ((hcd1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw)).hasFDerivAt
      · simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) n w hw
      · refine Summable.of_norm_bounded (hv 0 (by omega)) (fun n ↦ ?_)
        simpa [norm_iteratedFDeriv_zero] using hbd 0 (by omega) n z₀ hz₀
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz ↦ (hfd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcd_sum : ContDiffOn ℝ (k : ℕ∞ω) (fun z ↦ ∑' n, fderiv ℝ (f n) z) U := by
      refine ih hU hUp hz₀ (v := fun j ↦ v (j + 1)) (fun n ↦ ?_)
        (fun j hj ↦ hv (j + 1) (by omega)) (fun j hj n z hz ↦ ?_)
      · have hfn := hf n
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hfn
        exact hfn.2.2
      · rw [norm_iteratedFDeriv_fderiv]
        exact hbd (j + 1) (by omega) n z hz
    exact hcd_sum.congr (fun z hz ↦ (hfd z hz).fderiv)

private lemma isTypeN_sub {N₁ N₂ : ℂ → ℂ} (h₁ : IsTypeN N₁) (h₂ : IsTypeN N₂) :
    IsTypeN (fun z ↦ N₁ z - N₂ z) := by
  obtain ⟨Q₁, hQ₁, c₁, C₁, A₁, hC₁, hA₁, hc₁, hsum₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, c₂, C₂, A₂, hC₂, hA₂, hc₂, hsum₂⟩ := h₂
  let Q : ℕ := Q₁ * Q₂
  have hQ : 0 < Q := Nat.mul_pos hQ₁ hQ₂
  let c : ℕ → ℂ := fun k ↦
    (if Q₂ ∣ k then c₁ (k / Q₂) else 0) - (if Q₁ ∣ k then c₂ (k / Q₁) else 0)
  let A : ℝ := max A₁ A₂
  let C : ℝ := C₁ + C₂
  refine ⟨Q, hQ, c, C, A, by linarith, le_trans hA₁ (le_max_left _ _), ?_, ?_⟩
  · intro k hk
    have h1 : ‖if Q₂ ∣ k then c₁ (k / Q₂) else 0‖ ≤ C₁ * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by
      split_ifs with hdvd
      · have hkdiv : 1 ≤ k / Q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hQ₂
        have hrat : ((k / Q₂ : ℕ) : ℝ) / (Q₁ : ℝ) = (k : ℝ) / (Q : ℝ) := by
          obtain ⟨t, rfl⟩ := hdvd
          have hQ₂ne : (Q₂ : ℝ) ≠ 0 := by exact_mod_cast hQ₂.ne'
          rw [Nat.mul_div_cancel_left t hQ₂]
          dsimp only [Q]; push_cast; field_simp
        calc ‖c₁ (k / Q₂)‖ ≤ C₁ * (1 + ((k / Q₂ : ℕ) : ℝ) / (Q₁ : ℝ)) ^ A₁ := hc₁ _ hkdiv
          _ = C₁ * (1 + (k : ℝ) / (Q : ℝ)) ^ A₁ := by rw [hrat]
          _ ≤ C₁ * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by
              gcongr
              · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) Q)]
              · exact le_max_left _ _
      · simp; positivity
    have h2 : ‖if Q₁ ∣ k then c₂ (k / Q₁) else 0‖ ≤ C₂ * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by
      split_ifs with hdvd
      · have hkdiv : 1 ≤ k / Q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hQ₁
        have hrat : ((k / Q₁ : ℕ) : ℝ) / (Q₂ : ℝ) = (k : ℝ) / (Q : ℝ) := by
          obtain ⟨t, rfl⟩ := hdvd
          have hQ₁ne : (Q₁ : ℝ) ≠ 0 := by exact_mod_cast hQ₁.ne'
          rw [Nat.mul_div_cancel_left t hQ₁]
          dsimp only [Q]; push_cast; field_simp
        calc ‖c₂ (k / Q₁)‖ ≤ C₂ * (1 + ((k / Q₁ : ℕ) : ℝ) / (Q₂ : ℝ)) ^ A₂ := hc₂ _ hkdiv
          _ = C₂ * (1 + (k : ℝ) / (Q : ℝ)) ^ A₂ := by rw [hrat]
          _ ≤ C₂ * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by
              gcongr
              · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) Q)]
              · exact le_max_right _ _
      · simp; positivity
    calc ‖c k‖ ≤ ‖if Q₂ ∣ k then c₁ (k / Q₂) else 0‖ + ‖if Q₁ ∣ k then c₂ (k / Q₁) else 0‖ :=
          norm_sub_le _ _
      _ ≤ C₁ * (1 + (k : ℝ) / (Q : ℝ)) ^ A + C₂ * (1 + (k : ℝ) / (Q : ℝ)) ^ A := add_le_add h1 h2
      _ = C * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by dsimp only [C]; ring
  · intro τ
    dsimp only
    let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
    have hpart1 : HasSum (fun n : ℕ ↦
        (if Q₂ ∣ (n + 1) then c₁ ((n + 1) / Q₂) else 0) *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (N₁ (τ : ℂ)) := by
      let emb : ℕ → ℕ := fun n ↦ (n + 1) * Q₂ - 1
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h1 : 1 ≤ (a + 1) * Q₂ := Nat.mul_pos (Nat.succ_pos a) hQ₂
        have h2 : 1 ≤ (b + 1) * Q₂ := Nat.mul_pos (Nat.succ_pos b) hQ₂
        have h3 : (a + 1) * Q₂ = (b + 1) * Q₂ := by
          have := congrArg (· + 1) hab
          rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
        exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hQ₂ h3)
      rw [← Function.Injective.hasSum_iff hemb_inj]
      · refine (hsum₁ τ).congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        have hge : 1 ≤ (n + 1) * Q₂ := Nat.mul_pos (Nat.succ_pos n) hQ₂
        have hsucc : emb n + 1 = (n + 1) * Q₂ := Nat.sub_add_cancel hge
        have hdvd : Q₂ ∣ emb n + 1 := ⟨n + 1, by rw [hsucc, mul_comm]⟩
        have hdiv : (emb n + 1) / Q₂ = n + 1 := by rw [hsucc, Nat.mul_div_cancel _ hQ₂]
        have hm : m (emb n) = ((n + 1 : ℕ) : ℝ) / (Q₁ : ℝ) := by
          dsimp only [m, Q]
          rw [hsucc]
          have hQ₂ne : (Q₂ : ℝ) ≠ 0 := by exact_mod_cast hQ₂.ne'
          push_cast; field_simp
        rw [if_pos hdvd, hdiv, hm]
      · intro k hk
        have hndvd : ¬ Q₂ ∣ (k + 1) := by
          rintro ⟨t, ht⟩
          have htpos : 1 ≤ t := by
            rcases Nat.eq_zero_or_pos t with rfl | hp
            · simp at ht
            · exact hp
          apply hk
          refine ⟨t - 1, ?_⟩
          dsimp only [emb]
          have : t - 1 + 1 = t := Nat.sub_add_cancel htpos
          rw [this, mul_comm, ← ht]; omega
        rw [if_neg hndvd, zero_mul, zero_mul]
    have hpart2 : HasSum (fun n : ℕ ↦
        (if Q₁ ∣ (n + 1) then c₂ ((n + 1) / Q₁) else 0) *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (N₂ (τ : ℂ)) := by
      let emb : ℕ → ℕ := fun n ↦ (n + 1) * Q₁ - 1
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h1 : 1 ≤ (a + 1) * Q₁ := Nat.mul_pos (Nat.succ_pos a) hQ₁
        have h2 : 1 ≤ (b + 1) * Q₁ := Nat.mul_pos (Nat.succ_pos b) hQ₁
        have h3 : (a + 1) * Q₁ = (b + 1) * Q₁ := by
          have := congrArg (· + 1) hab
          rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
        exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hQ₁ h3)
      rw [← Function.Injective.hasSum_iff hemb_inj]
      · refine (hsum₂ τ).congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        have hge : 1 ≤ (n + 1) * Q₁ := Nat.mul_pos (Nat.succ_pos n) hQ₁
        have hsucc : emb n + 1 = (n + 1) * Q₁ := Nat.sub_add_cancel hge
        have hdvd : Q₁ ∣ emb n + 1 := ⟨n + 1, by rw [hsucc, mul_comm]⟩
        have hdiv : (emb n + 1) / Q₁ = n + 1 := by rw [hsucc, Nat.mul_div_cancel _ hQ₁]
        have hm : m (emb n) = ((n + 1 : ℕ) : ℝ) / (Q₂ : ℝ) := by
          dsimp only [m, Q]
          rw [hsucc]
          have hQ₁ne : (Q₁ : ℝ) ≠ 0 := by exact_mod_cast hQ₁.ne'
          push_cast; field_simp
        rw [if_pos hdvd, hdiv, hm]
      · intro k hk
        have hndvd : ¬ Q₁ ∣ (k + 1) := by
          rintro ⟨t, ht⟩
          have htpos : 1 ≤ t := by
            rcases Nat.eq_zero_or_pos t with rfl | hp
            · simp at ht
            · exact hp
          apply hk
          refine ⟨t - 1, ?_⟩
          dsimp only [emb]
          have : t - 1 + 1 = t := Nat.sub_add_cancel htpos
          rw [this, mul_comm, ← ht]; omega
        rw [if_neg hndvd, zero_mul, zero_mul]
    refine (hpart1.sub hpart2).congr_fun fun n ↦ ?_
    dsimp only [c, m]
    ring

private lemma nonhol_series_smooth_half {Q : ℕ} (hQ : 0 < Q) {c : ℕ → ℂ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
    let term : ℕ → ℂ → ℂ := fun n z ↦
      c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * z.im) : ℂ) *
        ee (-(m n : ℂ) * z)
    let U : Set ℂ := {z : ℂ | y₀ < z.im}
    ContDiffOn ℝ ∞ (fun z ↦ ∑' n, term n z) U ∧
    ∀ z ∈ U, HasFDerivAt (fun w ↦ ∑' n, term n w) (∑' n, fderiv ℝ (term n) z) z := by
  intro m term U
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hm_pos : ∀ n : ℕ, 0 < m n := fun n ↦ by dsimp only [m]; positivity
  have hm_ge : ∀ n : ℕ, 1 / (Q : ℝ) ≤ m n := fun n ↦ by
    dsimp only [m]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos n) hQr.le
  have hterm_eq : ∀ n z, term n z =
      c (n + 1) * ((incGammaExp (4 * π * m n * z.im) : ℝ) : ℂ) *
        ee (-(m n : ℂ) * conj z) := by
    intro n z
    have hcexp : (Real.exp (4 * π * m n * z.im) : ℂ) * ee (-(m n : ℂ) * conj z) =
        ee (-(m n : ℂ) * z) := by
      dsimp only [ee]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      refine congrArg cexp ?_
      have hconj : z - conj z = 2 * (z.im : ℂ) * I := by
        apply Complex.ext <;> simp <;> ring
      have h1 : -(m n : ℂ) * z = -(m n : ℂ) * conj z - 2 * (m n : ℂ) * (z.im : ℂ) * I := by
        linear_combination -(m n : ℂ) * hconj
      rw [h1]
      push_cast
      linear_combination (4 * (π : ℂ) * (m n : ℂ) * (z.im : ℂ)) * Complex.I_sq
    dsimp only [term, incGammaExp]
    rw [Complex.ofReal_mul, ← hcexp]
    ring
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : y₀ < x.im := hx
    have hy' : y₀ < y.im := hy
    change y₀ < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  let z₀ : ℂ := ((y₀ + 1 : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ U := by
    change y₀ < z₀.im
    simp [z₀]
  let x₀ : ℝ := 4 * π * (1 / (Q : ℝ)) * y₀
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
  have hterm_cd : ∀ (k : ℕ) (n : ℕ), ContDiffOn ℝ (k : ℕ∞ω) (term n) U := by
    intro k n
    have h1 : ContDiffOn ℝ (k : ℕ∞ω) (fun z : ℂ ↦ (incGammaExp (4 * π * m n * z.im) : ℂ)) U := by
      have hg := (incGammaExp_contDiffOn_and_bound k).1
      let L : ℂ →L[ℝ] ℝ := (4 * π * m n) • Complex.imCLM
      have hcomp : ContDiffOn ℝ (k : ℕ∞ω) (incGammaExp ∘ L) U :=
        hg.comp L.contDiff.contDiffOn (fun z hz ↦ by
          change 0 < 4 * π * m n * z.im
          have hzm : 0 < z.im := lt_trans hy₀ hz
          have hmn : 0 < m n := hm_pos n
          positivity)
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn hcomp
    have h2 : ContDiffOn ℝ (k : ℕ∞ω) (fun z : ℂ ↦ ee (-(m n : ℂ) * conj z)) U := by
      let M : ℂ →L[ℝ] ℂ :=
        (-2 * π * I * (m n : ℂ)) • Complex.conjCLE.toContinuousLinearMap
      have hM : (fun z : ℂ ↦ ee (-(m n : ℂ) * conj z)) = fun z ↦ cexp (M z) := by
        funext z; simp only [ee, M, ContinuousLinearMap.smul_apply,
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]; congr 1; ring
      rw [hM]
      exact (((Complex.contDiff_exp (n := (k : ℕ∞ω))).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp
        M.contDiff).contDiffOn
    exact ((contDiffOn_const.mul h1).mul h2).congr (fun z _ ↦ hterm_eq n z)
  have hbd_all : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n : ℕ, ∀ z ∈ U, ‖iteratedFDeriv ℝ k (term n) z‖ ≤ v n := by
    intro k
    choose B hB0 hB using fun j : ℕ ↦ (incGammaExp_contDiffOn_and_bound j).2 x₀ hx₀
    let K_k : ℝ := C * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)
    refine ⟨fun n ↦ K_k * ((1 + m n) ^ (A + (k : ℝ)) * Real.exp (-(2 * π * y₀) * m n)), ?_, ?_⟩
    · exact (poly_mul_exp_summable hQ (by positivity) (by positivity)).mul_left K_k
    · intro n z hz
      let g₁ : ℂ → ℂ := fun w ↦ (incGammaExp (4 * π * m n * w.im) : ℂ)
      let g₂ : ℂ → ℂ := fun w ↦ ee (-(m n : ℂ) * conj w)
      have hfeq : term n = fun w ↦ c (n + 1) * (g₁ w * g₂ w) := by
        funext w; rw [hterm_eq n w]; ring
      rw [hfeq]
      have hg₁_cd : ContDiffOn ℝ (k : ℕ∞ω) g₁ U := by
        let L : ℂ →L[ℝ] ℝ := (4 * π * m n) • Complex.imCLM
        have hcomp : ContDiffOn ℝ (k : ℕ∞ω) (incGammaExp ∘ L) U :=
          (incGammaExp_contDiffOn_and_bound k).1.comp L.contDiff.contDiffOn (fun w hw ↦ by
            change 0 < 4 * π * m n * w.im
            have hwm : 0 < w.im := lt_trans hy₀ hw
            have hmn : 0 < m n := hm_pos n
            positivity)
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn hcomp
      have hg₂_cd : ContDiffOn ℝ (k : ℕ∞ω) g₂ U := by
        let M : ℂ →L[ℝ] ℂ :=
          (-2 * π * I * (m n : ℂ)) • Complex.conjCLE.toContinuousLinearMap
        have hM : g₂ = fun w ↦ cexp (M w) := by
          funext w; simp only [g₂, ee, M, ContinuousLinearMap.smul_apply,
            ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]; congr 1; ring
        rw [hM]
        exact (((Complex.contDiff_exp (n := (k : ℕ∞ω))).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp
        M.contDiff).contDiffOn
      have hcmul : iteratedFDeriv ℝ k (fun w ↦ c (n + 1) * (g₁ w * g₂ w)) z =
          c (n + 1) • iteratedFDeriv ℝ k (fun w ↦ g₁ w * g₂ w) z := by
        let S : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mulLeftRight ℝ ℂ) (c (n + 1)) 1
        have hS : (fun w ↦ c (n + 1) * (g₁ w * g₂ w)) = ⇑S ∘ (fun w ↦ g₁ w * g₂ w) := by
          funext w; simp [S]
        rw [hS, S.iteratedFDeriv_comp_left ((hg₁_cd.mul hg₂_cd).contDiffAt (hU_open.mem_nhds hz)) le_rfl]
        ext v
        simp [S]
      rw [hcmul, norm_smul, ← iteratedFDerivWithin_of_isOpen k hU_open hz]
      have hle_mul := norm_iteratedFDerivWithin_mul_le hg₁_cd hg₂_cd hU_open.uniqueDiffOn hz (le_refl (k : ℕ∞ω))
      have hg₁_bd : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j g₁ U z‖ ≤ B j * (4 * π * m n) ^ j := by
        intro j _
        rw [iteratedFDerivWithin_of_isOpen j hU_open hz]
        let L : ℂ →L[ℝ] ℝ := (4 * π * m n) • Complex.imCLM
        have hL_norm : ‖L‖ ≤ 4 * π * m n := by
          dsimp only [L]
          rw [norm_smul, Real.norm_of_nonneg (by have := hm_pos n; positivity)]
          have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
              simpa using Complex.abs_im_le_norm w
          have hpos4 : 0 ≤ 4 * π * m n := by have := hm_pos n; positivity
          nlinarith
        have hx_ge : x₀ ≤ L z := by
          change 4 * π * (1 / (Q : ℝ)) * y₀ ≤ 4 * π * m n * z.im
          have h1 : 1 / (Q : ℝ) ≤ m n := hm_ge n
          have h2 : y₀ ≤ z.im := le_of_lt hz
          have h3 : 4 * π * (1 / (Q : ℝ)) ≤ 4 * π * m n :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h4 : 0 ≤ 4 * π * (1 / (Q : ℝ)) := by positivity
          exact mul_le_mul h3 h2 hy₀.le (le_trans h4 h3)
        have hx_pos : 0 < L z := lt_of_lt_of_le hx₀ hx_ge
        have hg_on : ContDiffOn ℝ (j : ℕ∞ω) incGammaExp (Ioi 0) :=
          (incGammaExp_contDiffOn_and_bound j).1
        have hcomp_at : ContDiffAt ℝ (j : ℕ∞ω) (fun w ↦ incGammaExp (L w)) z :=
          (hg_on.contDiffAt (Ioi_mem_nhds hx_pos)).comp z L.contDiff.contDiffAt
        have hleft := Complex.ofRealCLM.iteratedFDeriv_comp_left hcomp_at (le_refl (j : ℕ∞ω))
        have hg1_eq : g₁ = ⇑Complex.ofRealCLM ∘ (fun w ↦ incGammaExp (L w)) := rfl
        rw [hg1_eq, hleft]
        have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
        calc ‖Complex.ofRealCLM.compContinuousMultilinearMap
                (iteratedFDeriv ℝ j (fun w ↦ incGammaExp (L w)) z)‖
            ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j (fun w ↦ incGammaExp (L w)) z‖ :=
              Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
          _ ≤ 1 * ‖iteratedFDeriv ℝ j (fun w ↦ incGammaExp (L w)) z‖ :=
              mul_le_mul_of_nonneg_right hofReal_norm (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ j (fun w ↦ incGammaExp (L w)) z‖ := one_mul _
          _ ≤ |iteratedDeriv j incGammaExp (L z)| * ‖L‖ ^ j :=
              norm_iteratedFDeriv_comp_clm_real L hg_on hx_pos
          _ ≤ B j * (4 * π * m n) ^ j :=
              mul_le_mul (hB j (L z) hx_ge)
                (pow_le_pow_left₀ (norm_nonneg L) hL_norm j) (by positivity) (hB0 j)
      have hg₂_bd : ∀ j, ‖iteratedFDerivWithin ℝ j g₂ U z‖ ≤
          (2 * π * m n) ^ j * Real.exp (-(2 * π * y₀) * m n) := by
        intro j
        rw [iteratedFDerivWithin_of_isOpen j hU_open hz]
        let M : ℂ →L[ℝ] ℂ :=
          (-2 * π * I * (m n : ℂ)) • Complex.conjCLE.toContinuousLinearMap
        have hM_eq : g₂ = fun w ↦ cexp (M w) := by
          funext w; simp only [g₂, ee, M, ContinuousLinearMap.smul_apply,
            ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]; congr 1; ring
        have hM_norm : ‖M‖ ≤ 2 * π * m n := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by have := hm_pos n; positivity) fun w ↦ ?_
          simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe,
            Complex.conjCLE_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
            mul_one, Real.norm_of_nonneg (hm_pos n).le, Complex.norm_conj]
          exact le_rfl
        have hcexp_norm : ‖cexp (M z)‖ ≤ Real.exp (-(2 * π * y₀) * m n) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          have hre : (M z).re = -2 * π * m n * z.im := by
            simp [M, Complex.mul_re, Complex.mul_im]
          rw [hre]
          have hmn : 0 < m n := hm_pos n
          have hzm : y₀ < z.im := hz
          have h2pm : 0 < 2 * π * m n := by positivity
          nlinarith
        rw [hM_eq]
        calc ‖iteratedFDeriv ℝ j (fun w ↦ cexp (M w)) z‖
            ≤ ‖M‖ ^ j * ‖cexp (M z)‖ := norm_iteratedFDeriv_cexp_comp_clm M j z
          _ ≤ (2 * π * m n) ^ j * Real.exp (-(2 * π * y₀) * m n) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg M) hM_norm j) hcexp_norm
                (norm_nonneg _) (by have := hm_pos n; positivity)
      have hsum_bd : ‖iteratedFDerivWithin ℝ k (fun w ↦ g₁ w * g₂ w) U z‖ ≤
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)) *
            (1 + m n) ^ (k : ℝ) * Real.exp (-(2 * π * y₀) * m n) := by
        calc ‖iteratedFDerivWithin ℝ k (fun w ↦ g₁ w * g₂ w) U z‖
            ≤ ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j g₁ U z‖ *
                  ‖iteratedFDerivWithin ℝ (k - j) g₂ U z‖ := hle_mul
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * (B j * (4 * π * m n) ^ j) *
                  ((2 * π * m n) ^ (k - j) * Real.exp (-(2 * π * y₀) * m n)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h1 := hg₁_bd j hjk
              have h2 := hg₂_bd (k - j)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (hB0 j) (by have := hm_pos n; positivity)))
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)) *
                  ((1 + m n) ^ (k : ℝ) * Real.exp (-(2 * π * y₀) * m n)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmn_pow : m n ^ j * m n ^ (k - j) ≤ (1 + m n) ^ (k : ℝ) := by
                rw [← pow_add, Nat.add_sub_cancel' hjk, Real.rpow_natCast]
                exact pow_le_pow_left₀ (hm_pos n).le (by linarith) k
              have hcoeff_nn : 0 ≤ (k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j) := by
                have := hB0 j; positivity
              calc (k.choose j : ℝ) * (B j * (4 * π * m n) ^ j) *
                      ((2 * π * m n) ^ (k - j) * Real.exp (-(2 * π * y₀) * m n))
                  = ((k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)) *
                      ((m n ^ j * m n ^ (k - j)) * Real.exp (-(2 * π * y₀) * m n)) := by
                      rw [mul_pow, mul_pow]; ring
                _ ≤ ((k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)) *
                      ((1 + m n) ^ (k : ℝ) * Real.exp (-(2 * π * y₀) * m n)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right hmn_pow (Real.exp_pos _).le) hcoeff_nn
          _ = _ := by rw [← Finset.sum_mul]; ring
      have hcn : ‖c (n + 1)‖ ≤ C * (1 + m n) ^ A := hc (n + 1) (Nat.succ_pos n)
      have h1m_pos : 0 < 1 + m n := by linarith [hm_pos n]
      have hrpow_add : (1 + m n) ^ A * (1 + m n) ^ (k : ℝ) = (1 + m n) ^ (A + (k : ℝ)) :=
        (Real.rpow_add h1m_pos A (k : ℝ)).symm
      calc ‖c (n + 1)‖ * ‖iteratedFDerivWithin ℝ k (fun w ↦ g₁ w * g₂ w) U z‖
          ≤ (C * (1 + m n) ^ A) *
              ((∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * B j * (4 * π) ^ j * (2 * π) ^ (k - j)) *
                (1 + m n) ^ (k : ℝ) * Real.exp (-(2 * π * y₀) * m n)) :=
            mul_le_mul hcn hsum_bd (norm_nonneg _) (by positivity)
        _ = K_k * (((1 + m n) ^ A * (1 + m n) ^ (k : ℝ)) * Real.exp (-(2 * π * y₀) * m n)) := by
            dsimp only [K_k]; ring
        _ = K_k * ((1 + m n) ^ (A + (k : ℝ)) * Real.exp (-(2 * π * y₀) * m n)) := by
            rw [hrpow_add]
  choose v hv_sum hv_bd using hbd_all
  refine ⟨contDiffOn_infty.2 fun k ↦ contDiffOn_tsum_nat hU_open hU_pre hz₀
    (fun n ↦ hterm_cd k n) (fun j _ ↦ hv_sum j) (fun j _ n z hz ↦ hv_bd j n z hz), ?_⟩
  intro z hz
  refine hasFDerivAt_tsum_of_isPreconnected (hv_sum 1) hU_open hU_pre
    (fun n w hw ↦ ((hterm_cd 1 n).differentiableOn (by simp) |>.differentiableAt
      (hU_open.mem_nhds hw)).hasFDerivAt)
    (fun n w hw ↦ by simpa [norm_iteratedFDeriv_one] using hv_bd 1 n w hw)
    hz₀
    (Summable.of_norm_bounded (hv_sum 0) fun n ↦ by
      simpa [norm_iteratedFDeriv_zero] using hv_bd 0 n z₀ hz₀)
    hz

private lemma wirtingerUBar_mul_of_holo {φ ψ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℂ ψ z) :
    wirtingerUBar (fun w ↦ φ w * ψ w) z = ψ z * wirtingerUBar φ z := by
  have hprod : HasFDerivAt (fun w ↦ φ w * ψ w)
      (φ z • fderiv ℝ ψ z + ψ z • fderiv ℝ φ z) z :=
    hφ.hasFDerivAt.mul (hψ.restrictScalars ℝ).hasFDerivAt
  have hψ0 : wirtingerUBar ψ z = 0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hψ
  simp only [wirtingerUBar, hprod.fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  have h0 : fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I = 0 := by
    unfold wirtingerUBar at hψ0
    linear_combination 2 * hψ0
  linear_combination (φ z / 2) * h0

private lemma nonhol_series_ubar_term {m : ℝ} (hm : 0 < m) (c₀ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    wirtingerUBar
      (fun w ↦ c₀ * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m * w.im) : ℂ) *
        ee (-(m : ℂ) * w)) z =
      -(I / 2) * (Real.sqrt (4 * π * m) : ℂ) * ((Real.sqrt z.im : ℝ) : ℂ)⁻¹ *
        c₀ * ee (-(m : ℂ) * conj z) := by
  have hxpos : 0 < 4 * π * m * z.im := by positivity
  let φ : ℂ → ℂ := fun w ↦ (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m * w.im) : ℂ)
  let ψ : ℂ → ℂ := fun w ↦ c₀ * ee (-(m : ℂ) * w)
  have hterm_mul :
      (fun w ↦ c₀ * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m * w.im) : ℂ) *
        ee (-(m : ℂ) * w)) = fun w ↦ φ w * ψ w := by
    funext w; dsimp only [φ, ψ]; ring
  rw [hterm_mul]
  let dφ_val : ℝ := -((4 * π * m * z.im) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(4 * π * m * z.im))) * (4 * π * m)
  have hφ_fd : HasFDerivAt φ (Complex.ofRealCLM.comp (dφ_val • Complex.imCLM)) z := by
    have hinc := (MockTheta.HarmonicMaass.incGamma_hasDerivAt (1 / 2)).2.2.1 (4 * π * m * z.im) hxpos
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring] at hinc
    have hlin : HasFDerivAt (fun w : ℂ ↦ 4 * π * m * w.im) ((4 * π * m) • Complex.imCLM) z :=
      ((4 * π * m) • Complex.imCLM).hasFDerivAt
    have hcomp := hinc.comp_hasFDerivAt z hlin
    have hcomp' := Complex.ofRealCLM.hasFDerivAt.comp z hcomp
    have hfd_eq : Complex.ofRealCLM.comp
        (-((4 * π * m * z.im) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m * z.im))) •
          ((4 * π * m) • Complex.imCLM)) =
        Complex.ofRealCLM.comp (dφ_val • Complex.imCLM) := by
      ext w; simp [dφ_val]; ring
    rw [← hfd_eq]
    exact hcomp'
  have hψ_diff : DifferentiableAt ℂ ψ z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * π * I * (-(m : ℂ) * w)) z :=
      (differentiableAt_const _).mul ((differentiableAt_const _).mul differentiableAt_id)
    exact (Complex.differentiableAt_exp.comp z h1).const_mul c₀
  rw [wirtingerUBar_mul_of_holo hφ_fd.differentiableAt hψ_diff]
  have hφ_ubar : wirtingerUBar φ z = (I / 2) * (dφ_val : ℂ) := by
    simp only [wirtingerUBar, hφ_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im,
      smul_eq_mul, mul_zero, mul_one, Complex.ofRealCLM_apply, Complex.ofReal_zero, zero_add]
    ring
  rw [hφ_ubar]
  have hrpow_sqrt : (4 * π * m * z.im) ^ (-(1 / 2 : ℝ)) * (4 * π * m) =
      Real.sqrt (4 * π * m) * (Real.sqrt z.im)⁻¹ := by
    rw [Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), mul_inv]
    have hs1 : Real.sqrt (4 * π * m) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsq : Real.sqrt (4 * π * m) * Real.sqrt (4 * π * m) = 4 * π * m :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt (4 * π * m))⁻¹ * (Real.sqrt z.im)⁻¹ * (4 * π * m)
        = ((Real.sqrt (4 * π * m))⁻¹ * Real.sqrt (4 * π * m)) * Real.sqrt (4 * π * m) *
            (Real.sqrt z.im)⁻¹ := by
          have : (Real.sqrt (4 * π * m))⁻¹ * (Real.sqrt z.im)⁻¹ *
              (Real.sqrt (4 * π * m) * Real.sqrt (4 * π * m)) =
              ((Real.sqrt (4 * π * m))⁻¹ * Real.sqrt (4 * π * m)) * Real.sqrt (4 * π * m) *
                (Real.sqrt z.im)⁻¹ := by ring
          rwa [hsq] at this
      _ = Real.sqrt (4 * π * m) * (Real.sqrt z.im)⁻¹ := by rw [inv_mul_cancel₀ hs1, one_mul]
  have hexp_ee : (Real.exp (-(4 * π * m * z.im)) : ℂ) * ee (-(m : ℂ) * z) =
      ee (-(m : ℂ) * conj z) := by
    dsimp only [ee]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    refine congrArg cexp ?_
    have hconj : z - conj z = 2 * (z.im : ℂ) * I := by
      apply Complex.ext <;> simp <;> ring
    have h1 : -(m : ℂ) * z = -(m : ℂ) * conj z - 2 * (m : ℂ) * (z.im : ℂ) * I := by
      linear_combination -(m : ℂ) * hconj
    rw [h1]
    push_cast
    linear_combination (-4 * (π : ℂ) * (m : ℂ) * (z.im : ℂ)) * Complex.I_sq
  have hreal_eq : dφ_val =
      -(Real.sqrt (4 * π * m) * (Real.sqrt z.im)⁻¹ * Real.exp (-(4 * π * m * z.im))) := by
    dsimp only [dφ_val]
    rw [← hrpow_sqrt]; ring
  rw [hreal_eq]
  dsimp only [ψ]
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  calc c₀ * ee (-(m : ℂ) * z) *
          (I / 2 * -(↑√(4 * π * m) * (↑√z.im)⁻¹ * ↑(Real.exp (-(4 * π * m * z.im)))))
      = -(I / 2) * ↑√(4 * π * m) * (↑√z.im)⁻¹ * c₀ *
          (↑(Real.exp (-(4 * π * m * z.im))) * ee (-(m : ℂ) * z)) := by ring
    _ = -(I / 2) * ↑√(4 * π * m) * (↑√z.im)⁻¹ * c₀ * ee (-(m : ℂ) * conj z) := by
        rw [hexp_ee]

set_option maxHeartbeats 400000 in
private lemma nonhol_series_fderiv_summable {Q : ℕ} (hQ : 0 < Q) {c : ℕ → ℂ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A)
    {z : ℂ} (hz : 0 < z.im) :
    let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
    Summable (fun n : ℕ ↦ fderiv ℝ (fun w ↦
      c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * w.im) : ℂ) *
        ee (-(m n : ℂ) * w)) z) := by
  intro m
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hm_pos : ∀ n : ℕ, 0 < m n := fun n ↦ by dsimp only [m]; positivity
  have hm_ge : ∀ n : ℕ, 1 / (Q : ℝ) ≤ m n := fun n ↦ by
    dsimp only [m]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos n) hQr.le
  let x₀ := 4 * π * (1 / (Q : ℝ)) * z.im
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
  obtain ⟨B0, hB0_nn, hB0⟩ := (incGammaExp_contDiffOn_and_bound 0).2 x₀ hx₀
  obtain ⟨B1, hB1_nn, hB1⟩ := (incGammaExp_contDiffOn_and_bound 1).2 x₀ hx₀
  let K : ℝ := C * (B1 * (4 * π) + B0 * (2 * π))
  refine Summable.of_norm_bounded
    ((poly_mul_exp_summable hQ (by positivity : 0 ≤ A + 1)
      (by positivity : 0 < 2 * π * z.im)).mul_left K) fun n ↦ ?_
  have hmn : 0 < m n := hm_pos n
  have hx_ge : x₀ ≤ 4 * π * m n * z.im := by
    dsimp only [x₀]
    have h1 := hm_ge n
    have h4p : 0 < 4 * π * z.im := by positivity
    nlinarith
  have hx_pos : 0 < 4 * π * m n * z.im := lt_of_lt_of_le hx₀ hx_ge
  let L : ℂ →L[ℝ] ℝ := (4 * π * m n) • Complex.imCLM
  let M : ℂ →L[ℝ] ℂ := (-2 * π * I * (m n : ℂ)) • Complex.conjCLE.toContinuousLinearMap
  let g₁ : ℂ → ℂ := Complex.ofRealCLM ∘ (incGammaExp ∘ ⇑L)
  let g₂ : ℂ → ℂ := cexp ∘ ⇑M
  have hfeq : (fun w ↦ c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * w.im) : ℂ) *
      ee (-(m n : ℂ) * w)) = fun w ↦ c (n + 1) * (g₁ w * g₂ w) := by
    funext w
    have hcexp : (Real.exp (4 * π * m n * w.im) : ℂ) * cexp (M w) = ee (-(m n : ℂ) * w) := by
      dsimp only [M, ee]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, smul_eq_mul]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      refine congrArg cexp ?_
      have hconj : w - conj w = 2 * (w.im : ℂ) * I := by
        apply Complex.ext <;> simp <;> ring
      have h1 : -(m n : ℂ) * w = -(m n : ℂ) * conj w - 2 * (m n : ℂ) * (w.im : ℂ) * I := by
        linear_combination -(m n : ℂ) * hconj
      rw [h1]
      push_cast
      linear_combination (4 * (π : ℂ) * (m n : ℂ) * (w.im : ℂ)) * Complex.I_sq
    dsimp only [g₁, g₂, Function.comp_apply, Complex.ofRealCLM_apply, incGammaExp, L]
    simp only [ContinuousLinearMap.smul_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [Complex.ofReal_mul, ← hcexp]
    ring
  have hdg₁ : HasFDerivAt g₁
      (Complex.ofRealCLM.comp (deriv incGammaExp (L z) • L)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (((hasDerivAt_incGammaExp hx_pos).differentiableAt.hasDerivAt).comp_hasFDerivAt z L.hasFDerivAt)
  have hdg₂ := ((Complex.hasDerivAt_exp (M z)).hasFDerivAt.restrictScalars ℝ).comp z M.hasFDerivAt
  have hd_prod : HasFDerivAt (fun w ↦ c (n + 1) * (g₁ w * g₂ w))
      (c (n + 1) • (g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z)) z := by
    have h1 := (hdg₁.mul hdg₂).const_mul (c (n + 1))
    rw [← hdg₁.fderiv, ← hdg₂.fderiv] at h1
    exact h1.congr_fderiv (by
      ext w
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      ring)
  rw [hfeq, hd_prod.fderiv, norm_smul]
  have hL_norm : ‖L‖ ≤ 4 * π * m n := by
    dsimp only [L]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have him : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa using Complex.abs_im_le_norm w
    have h4pm : 0 ≤ 4 * π * m n := by positivity
    nlinarith
  have hM_norm : ‖M‖ ≤ 2 * π * m n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Real.norm_of_nonneg hmn.le, Complex.norm_conj]
    exact le_rfl
  have hg₂_norm : ‖g₂ z‖ = Real.exp (-(2 * π * z.im) * m n) := by
    dsimp only [g₂, Function.comp_apply]; rw [Complex.norm_exp]; congr 1
    simp [M, Complex.mul_re, Complex.mul_im]; ring
  have hg₁_norm : ‖g₁ z‖ ≤ B0 := by
    dsimp only [g₁, Function.comp_apply, Complex.ofRealCLM_apply]
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [iteratedDeriv_zero] using hB0 (L z) hx_ge
  have hdg₁_norm : ‖fderiv ℝ g₁ z‖ ≤ B1 * (4 * π * m n) := by
    rw [hdg₁.fderiv]
    have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
    have hd1 : |deriv incGammaExp (L z)| ≤ B1 := by
      simpa [iteratedDeriv_one] using hB1 (L z) hx_ge
    calc ‖Complex.ofRealCLM.comp (deriv incGammaExp (L z) • L)‖
        ≤ ‖Complex.ofRealCLM‖ * ‖deriv incGammaExp (L z) • L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (|deriv incGammaExp (L z)| * ‖L‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hof le_rfl (by positivity) zero_le_one
      _ ≤ B1 * (4 * π * m n) := by
          rw [one_mul]; exact mul_le_mul hd1 hL_norm (norm_nonneg L) hB1_nn
  have hdg₂_norm : ‖fderiv ℝ g₂ z‖ ≤ Real.exp (-(2 * π * z.im) * m n) * (2 * π * m n) := by
    rw [hdg₂.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul]
    rw [mul_comm ‖M w‖, show ‖cexp (M z)‖ = ‖g₂ z‖ from rfl, hg₂_norm]
    have hMw := (M.le_opNorm w).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg w))
    calc Real.exp (-(2 * π * z.im) * m n) * ‖M w‖
        ≤ Real.exp (-(2 * π * z.im) * m n) * (2 * π * m n * ‖w‖) :=
          mul_le_mul_of_nonneg_left hMw (Real.exp_pos _).le
      _ = Real.exp (-(2 * π * z.im) * m n) * (2 * π * m n) * ‖w‖ := by ring
  have hsum_norm : ‖g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z‖ ≤
      (B1 * (4 * π) + B0 * (2 * π)) * (1 + m n) * Real.exp (-(2 * π * z.im) * m n) := by
    calc ‖g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z‖
        ≤ ‖g₁ z‖ * ‖fderiv ℝ g₂ z‖ + ‖g₂ z‖ * ‖fderiv ℝ g₁ z‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
      _ ≤ B0 * (Real.exp (-(2 * π * z.im) * m n) * (2 * π * m n)) +
          Real.exp (-(2 * π * z.im) * m n) * (B1 * (4 * π * m n)) := by
          rw [hg₂_norm]
          exact add_le_add (mul_le_mul hg₁_norm hdg₂_norm (norm_nonneg _) hB0_nn)
            (mul_le_mul_of_nonneg_left hdg₁_norm (Real.exp_pos _).le)
      _ = (B1 * (4 * π) + B0 * (2 * π)) * m n * Real.exp (-(2 * π * z.im) * m n) := by ring
      _ ≤ (B1 * (4 * π) + B0 * (2 * π)) * (1 + m n) * Real.exp (-(2 * π * z.im) * m n) := by
          have hnn : 0 ≤ B1 * (4 * π) + B0 * (2 * π) := by positivity
          have hexp : 0 < Real.exp (-(2 * π * z.im) * m n) := Real.exp_pos _
          have h1 : (B1 * (4 * π) + B0 * (2 * π)) * m n ≤ (B1 * (4 * π) + B0 * (2 * π)) * (1 + m n) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 hexp.le
  have hcn := hc (n + 1) (Nat.succ_pos n)
  have h1m_pos : 0 < 1 + m n := by linarith
  have hrpow : (1 + m n) ^ A * (1 + m n) = (1 + m n) ^ (A + 1) := by
    rw [Real.rpow_add h1m_pos, Real.rpow_one]
  calc ‖c (n + 1)‖ * ‖g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z‖
      ≤ (C * (1 + m n) ^ A) *
          ((B1 * (4 * π) + B0 * (2 * π)) * (1 + m n) * Real.exp (-(2 * π * z.im) * m n)) :=
        mul_le_mul hcn hsum_norm (norm_nonneg _) (by positivity)
    _ = K * (((1 + m n) ^ A * (1 + m n)) * Real.exp (-(2 * π * z.im) * m n)) := by
        dsimp only [K]; ring
    _ = K * ((1 + m n) ^ (A + 1) * Real.exp (-(2 * π * z.im) * m n)) := by rw [hrpow]

private lemma nonhol_series_vanish_coeffs {Q : ℕ} (hQ : 0 < Q) {a : ℕ → ℂ} {K B : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (ha_bd : ∀ n : ℕ, ‖a n‖ ≤ K * (1 + ((n + 1 : ℕ) : ℝ) / (Q : ℝ)) ^ B)
    (hsum0 : ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ ↦ a n * ee (((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((y : ℂ) * I))) 0) :
    ∀ n : ℕ, a n = 0 := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
  by_contra hne
  push_neg at hne
  classical
  let n₀ : ℕ := Nat.find hne
  have ha₀_ne : a n₀ ≠ 0 := Nat.find_spec hne
  have ha_min : ∀ k < n₀, a k = 0 := fun k hk ↦ by
    by_contra hk_ne
    exact Nat.find_min hne hk hk_ne
  have htail_sum : Summable (fun k : ℕ ↦
      ‖a (n₀ + 1 + k)‖ * Real.exp (-π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)))) := by
    have h1 : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-π * m n)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((poly_mul_exp_summable hQ hB Real.pi_pos).mul_left K)
      have := mul_le_mul_of_nonneg_right (ha_bd n) (Real.exp_pos (-π * m n)).le
      linarith
    have h2 := (summable_nat_add_iff (n₀ + 1) (f := fun n ↦ ‖a n‖ * Real.exp (-π * m n))).mpr h1
    refine (h2.mul_left (Real.exp (π * m n₀))).congr fun k ↦ ?_
    have hmdiff : m (k + (n₀ + 1)) - m n₀ = ((k + 1 : ℕ) : ℝ) / (Q : ℝ) := by
      dsimp only [m]; push_cast; ring
    rw [show k + (n₀ + 1) = n₀ + 1 + k by omega]
    rw [← mul_assoc, mul_comm (Real.exp (π * m n₀)), mul_assoc, ← Real.exp_add]
    congr 2
    rw [← hmdiff, show n₀ + 1 + k = k + (n₀ + 1) by omega]; ring
  let M_tail : ℝ := ∑' k : ℕ, ‖a (n₀ + 1 + k)‖ * Real.exp (-π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)))
  have hbound_y : ∀ y : ℝ, 1 ≤ y → ‖a n₀‖ ≤ M_tail * Real.exp (-(π / (Q : ℝ)) * y) := by
    intro y hy1
    have hy : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hsum_y := hsum0 y hy
    let f_sc : ℕ → ℂ := fun n ↦
      a n * ((Real.exp (-2 * π * (m n - m n₀) * y) : ℝ) : ℂ)
    have hsum_scaled : HasSum f_sc 0 := by
      have h1 := hsum_y.mul_left ((Real.exp (2 * π * m n₀ * y) : ℝ) : ℂ)
      rw [mul_zero] at h1
      refine h1.congr_fun fun n ↦ ?_
      have hee_y : ee ((m n : ℂ) * ((y : ℂ) * I)) = (Real.exp (-2 * π * m n * y) : ℂ) := by
        dsimp only [ee]
        rw [Complex.ofReal_exp]
        refine congrArg cexp ?_
        push_cast
        linear_combination (2 * (π : ℂ) * (m n : ℂ) * (y : ℂ)) * Complex.I_sq
      have hexp_mul : ((Real.exp (2 * π * m n₀ * y) : ℝ) : ℂ) *
          ((Real.exp (-2 * π * m n * y) : ℝ) : ℂ) =
          ((Real.exp (-2 * π * (m n - m n₀) * y) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        refine congrArg (fun r : ℝ ↦ (Real.exp r : ℂ)) (by ring)
      dsimp only [f_sc]
      rw [hee_y]
      symm
      calc ((Real.exp (2 * π * m n₀ * y) : ℝ) : ℂ) * (a n * (Real.exp (-2 * π * m n * y) : ℂ))
          = a n * (((Real.exp (2 * π * m n₀ * y) : ℝ) : ℂ) *
              ((Real.exp (-2 * π * m n * y) : ℝ) : ℂ)) := by ring
        _ = a n * ((Real.exp (-2 * π * (m n - m n₀) * y) : ℝ) : ℂ) := by rw [hexp_mul]
    have hsplit := (hasSum_nat_add_iff' (n₀ + 1) (f := f_sc)).mpr hsum_scaled
    have hfin : ∑ i ∈ Finset.range (n₀ + 1), f_sc i = a n₀ := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
        dsimp only [f_sc]; rw [ha_min i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      simp [f_sc]
    rw [hfin, zero_sub] at hsplit
    have ha0_eq : a n₀ = -∑' k : ℕ, f_sc (k + (n₀ + 1)) := by
      rw [hsplit.tsum_eq, neg_neg]
    rw [ha0_eq, norm_neg]
    have hterm_le : ∀ k : ℕ,
        ‖f_sc (k + (n₀ + 1))‖ ≤
        (‖a (n₀ + 1 + k)‖ * Real.exp (-π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)))) *
          Real.exp (-(π / (Q : ℝ)) * y) := by
      intro k
      dsimp only [f_sc]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show k + (n₀ + 1) = n₀ + 1 + k by omega]
      have hmdiff : m (n₀ + 1 + k) - m n₀ = ((k + 1 : ℕ) : ℝ) / (Q : ℝ) := by
        dsimp only [m]; push_cast; ring
      rw [hmdiff, mul_assoc ‖a (n₀ + 1 + k)‖, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hdiv : 1 / (Q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right hk1 hQr.le
      have hpi : 0 < π := Real.pi_pos
      have h1 : π / (Q : ℝ) * y ≤ π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) * y := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hpi.le) hy.le
      have h2 : π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) ≤ π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) * y :=
        le_mul_of_one_le_right (by positivity) hy1
      linarith
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖f_sc (k + (n₀ + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
        (htail_sum.mul_right (Real.exp (-(π / (Q : ℝ)) * y)))
    calc ‖∑' k : ℕ, f_sc (k + (n₀ + 1))‖
        ≤ ∑' k : ℕ, ‖f_sc (k + (n₀ + 1))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (‖a (n₀ + 1 + k)‖ * Real.exp (-π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)))) *
            Real.exp (-(π / (Q : ℝ)) * y) :=
          hnorm_sum.tsum_le_tsum hterm_le (htail_sum.mul_right (Real.exp (-(π / (Q : ℝ)) * y)))
      _ = M_tail * Real.exp (-(π / (Q : ℝ)) * y) := tsum_mul_right
  have htend : Tendsto (fun y : ℝ ↦ M_tail * Real.exp (-(π / (Q : ℝ)) * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -(π / (Q : ℝ)) * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (div_pos Real.pi_pos hQr)) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul M_tail
  have hle0 : ‖a n₀‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound_y⟩)
  exact absurd (le_antisymm hle0 (norm_nonneg _)) (norm_ne_zero_iff.mpr ha₀_ne)

private lemma nonhol_series_partB (N : ℂ → ℂ) (hTypeN : IsTypeN N) :
    ContDiffOn ℝ ∞ N {z : ℂ | 0 < z.im} ∧
    (∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      DifferentiableOn ℂ (xiHalf (fun z ↦ h z + N z)) {z : ℂ | 0 < z.im} ∧
      (∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun z ↦ h z + N z) (τ : ℂ) = 0) ∧
      ((∀ τ : ℍ, xiHalf (fun z ↦ h z + N z) (τ : ℂ) = 0) ↔ ∀ τ : ℍ, N (τ : ℂ) = 0)) := by
  obtain ⟨Q, hQ, c, C, A, hC, hA, hc, hN⟩ := hTypeN
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
  have hm_pos : ∀ n : ℕ, 0 < m n := fun n ↦ by dsimp only [m]; positivity
  let term : ℕ → ℂ → ℂ := fun n z ↦
    c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * z.im) : ℂ) *
      ee (-(m n : ℂ) * z)
  have hN_eq : ∀ z : ℂ, 0 < z.im → N z = ∑' n, term n z := fun z hz ↦ (hN ⟨z, hz⟩).tsum_eq.symm
  have hUhp_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hN_smooth : ContDiffOn ℝ ∞ N {z : ℂ | 0 < z.im} := by
    intro z hz
    have hy₀ : 0 < z.im / 2 := half_pos hz
    have hU_open : IsOpen {w : ℂ | z.im / 2 < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by change z.im / 2 < z.im; linarith
    have hcd_sum := ((nonhol_series_smooth_half hQ hC hA hc hy₀).1).contDiffAt (hU_open.mem_nhds hzU)
    have hev : (fun w ↦ ∑' n, term n w) =ᶠ[𝓝 z] N := by
      filter_upwards [hUhp_open.mem_nhds hz] with w hw
      exact (hN_eq w hw).symm
    exact (hcd_sum.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hN_fderiv : ∀ z : ℂ, 0 < z.im → HasFDerivAt N (∑' n, fderiv ℝ (term n) z) z := by
    intro z hz
    have hy₀ : 0 < z.im / 2 := half_pos hz
    have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by change z.im / 2 < z.im; linarith
    have hfd := (nonhol_series_smooth_half hQ hC hA hc hy₀).2 z hzU
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hUhp_open.mem_nhds hz] with w hw
    exact hN_eq w hw
  let a : ℕ → ℂ := fun n ↦ -(Real.sqrt (4 * π * m n) : ℂ) * conj (c (n + 1))
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ C * Real.sqrt (4 * π) * (1 + m n) ^ (A + 1) := by
    intro n
    have hmn : 0 < m n := hm_pos n
    have hsqrt_le : Real.sqrt (m n) ≤ 1 + m n := by
      rcases le_or_gt (m n) 1 with hle | hgt
      · linarith [Real.sqrt_le_one.2 hle]
      · have hsq : Real.sqrt (m n) ≤ m n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        linarith
    dsimp only [a]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj,
      Real.sqrt_mul (by positivity)]
    have hrpow : (1 + m n) ^ A * (1 + m n) = (1 + m n) ^ (A + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc Real.sqrt (4 * π) * Real.sqrt (m n) * ‖c (n + 1)‖
        ≤ Real.sqrt (4 * π) * (1 + m n) * (C * (1 + m n) ^ A) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
            (hc (n + 1) (Nat.succ_pos n)) (norm_nonneg _) (by positivity)
      _ = C * Real.sqrt (4 * π) * ((1 + m n) ^ A * (1 + m n)) := by ring
      _ = C * Real.sqrt (4 * π) * (1 + m n) ^ (A + 1) := by rw [hrpow]
  have hxi_hasSum : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      ∀ z : ℂ, 0 < z.im →
        HasSum (fun n : ℕ ↦ a n * ee ((m n : ℂ) * z)) (xiHalf (fun w ↦ h w + N w) z) := by
    intro h hh z hz
    have hfd_N := hN_fderiv z hz
    have hsum_L : HasSum (fun n ↦ fderiv ℝ (term n) z) (fderiv ℝ N z) := by
      rw [hfd_N.fderiv]
      exact (nonhol_series_fderiv_summable hQ hC hA hc hz).hasSum
    let evalUbar : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
      (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
        I • ContinuousLinearMap.apply ℝ ℂ I)
    have heval_eq : ∀ f : ℂ → ℂ, evalUbar (fderiv ℝ f z) = wirtingerUBar f z := by
      intro f
      simp only [evalUbar, wirtingerUBar, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
      ring
    have hsum_ubarN : HasSum (fun n ↦ wirtingerUBar (term n) z) (wirtingerUBar N z) := by
      rw [← heval_eq N]
      exact (hsum_L.map evalUbar evalUbar.continuous).congr_fun fun n ↦ (heval_eq (term n)).symm
    have h_add_ubar : wirtingerUBar (fun w ↦ h w + N w) z = wirtingerUBar N z := by
      have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (hUhp_open.mem_nhds hz)
      have hN_at : DifferentiableAt ℝ N z := hfd_N.differentiableAt
      have hsum_fd : HasFDerivAt (fun w ↦ h w + N w) (fderiv ℝ h z + fderiv ℝ N z) z :=
        (hh_at.restrictScalars ℝ).hasFDerivAt.add hN_at.hasFDerivAt
      have hh0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hh_at
      simp only [wirtingerUBar, hsum_fd.fderiv, ContinuousLinearMap.add_apply]
      unfold wirtingerUBar at hh0
      linear_combination hh0
    let xiMap : ℂ →L[ℝ] ℂ :=
      (2 * I * (Real.sqrt z.im : ℂ)) • Complex.conjCLE.toContinuousLinearMap
    have hxi_apply : ∀ w : ℂ, xiMap w = 2 * I * (Real.sqrt z.im : ℂ) * conj w := by
      intro w; simp [xiMap]
    have hsum_xi := hsum_ubarN.map xiMap xiMap.continuous
    rw [hxi_apply, ← h_add_ubar] at hsum_xi
    refine hsum_xi.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hxi_apply, nonhol_series_ubar_term (hm_pos n) (c (n + 1)) hz]
    have hsqz : (Real.sqrt z.im : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hz).ne'
    have hconj_ee : conj (ee (-(m n : ℂ) * conj z)) = ee ((m n : ℂ) * z) := by
      dsimp only [ee]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
        starRingEnd_self_apply]
      ring
    simp only [map_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal,
      map_inv₀, hconj_ee]
    dsimp only [a]
    field_simp [hsqz]
    linear_combination (-(Real.sqrt (4 * π * m n) : ℂ) * conj (c (n + 1)) *
      ee ((m n : ℂ) * z)) * Complex.I_sq
  refine ⟨hN_smooth, fun h hh ↦ ?_⟩
  have hxi_diff : DifferentiableOn ℂ (xiHalf (fun w ↦ h w + N w)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hy₀ : 0 < z.im / 2 := half_pos hz
    let U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hU_conv : Convex ℝ U := by
      intro x hx y hy s t hs ht hst
      have hx' : z.im / 2 < x.im := hx
      have hy' : z.im / 2 < y.im := hy
      change z.im / 2 < (s • x + t • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
    have hzU : z ∈ U := by change z.im / 2 < z.im; linarith
    let g_term : ℕ → ℂ → ℂ := fun n w ↦ a n * ee ((m n : ℂ) * w)
    let g_deriv : ℕ → ℂ → ℂ →L[ℂ] ℂ := fun n w ↦
      (a n * (2 * π * I * (m n : ℂ)) * ee ((m n : ℂ) * w)) • ContinuousLinearMap.id ℂ ℂ
    have hfd_g : ∀ (n : ℕ) (w : ℂ), HasFDerivAt (g_term n) (g_deriv n w) w := by
      intro n w
      have h1 : HasDerivAt (fun u : ℂ ↦ 2 * π * I * (m n : ℂ) * u) (2 * π * I * (m n : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (2 * π * I * (m n : ℂ))
      have h2 : HasDerivAt (g_term n) (a n * (cexp (2 * π * I * (m n : ℂ) * w) * (2 * π * I * (m n : ℂ)))) w := by
        have heq : g_term n = fun u ↦ a n * cexp (2 * π * I * (m n : ℂ) * u) := by
          funext u; simp only [g_term, ee]; congr 2; ring
        rw [heq]
        exact (h1.cexp).const_mul (a n)
      have h3 := h2.hasFDerivAt
      convert h3 using 1
      ext v; simp [g_deriv, ee]; ring
    let K_d : ℝ := 2 * π * (C * Real.sqrt (4 * π))
    have hsum_u : Summable (fun n : ℕ ↦
        K_d * ((1 + m n) ^ (A + 2) * Real.exp (-(2 * π * (z.im / 2)) * m n))) :=
      (poly_mul_exp_summable hQ (by positivity) (by positivity)).mul_left K_d
    have hbd_g' : ∀ n : ℕ, ∀ w ∈ U, ‖g_deriv n w‖ ≤
        K_d * ((1 + m n) ^ (A + 2) * Real.exp (-(2 * π * (z.im / 2)) * m n)) := by
      intro n w hw
      have hmn : 0 < m n := hm_pos n
      have hee_norm : ‖ee ((m n : ℂ) * w)‖ ≤ Real.exp (-(2 * π * (z.im / 2)) * m n) := by
        dsimp only [ee]; rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (2 * π * I * ((m n : ℂ) * w)).re = -2 * π * m n * w.im := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hre]
        have hwm : z.im / 2 < w.im := hw
        have h2pm : 0 < 2 * π * m n := by positivity
        nlinarith
      dsimp only [g_deriv]
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul, norm_mul]
      have h2pi : ‖(2 * π * I * (m n : ℂ) : ℂ)‖ = 2 * π * m n := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hmn.le]
      rw [h2pi]
      have hrpow : (1 + m n) ^ (A + 1) * (1 + m n) = (1 + m n) ^ (A + 2) := by
        rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add (by linarith) (A + 1) 1, Real.rpow_one]
      calc ‖a n‖ * (2 * π * m n) * ‖ee ((m n : ℂ) * w)‖
          ≤ (C * Real.sqrt (4 * π) * (1 + m n) ^ (A + 1)) * (2 * π * (1 + m n)) *
              Real.exp (-(2 * π * (z.im / 2)) * m n) := by
            refine mul_le_mul (mul_le_mul (ha_bd n) (by nlinarith [Real.pi_pos]) (by positivity)
              (by positivity)) hee_norm (norm_nonneg _) (by positivity)
        _ = K_d * (((1 + m n) ^ (A + 1) * (1 + m n)) * Real.exp (-(2 * π * (z.im / 2)) * m n)) := by
            dsimp only [K_d]; ring
        _ = K_d * ((1 + m n) ^ (A + 2) * Real.exp (-(2 * π * (z.im / 2)) * m n)) := by rw [hrpow]
    have hfd_sum := hasFDerivAt_tsum_of_isPreconnected hsum_u hU_open hU_conv.isPreconnected
      (fun n w _ ↦ hfd_g n w) hbd_g' hzU (hxi_hasSum h hh z hz).summable hzU
    have hev_xi : (fun w ↦ ∑' n, g_term n w) =ᶠ[𝓝 z] xiHalf (fun w ↦ h w + N w) := by
      filter_upwards [hUhp_open.mem_nhds hz] with w hw
      exact (hxi_hasSum h hh w hw).tsum_eq
    exact (hfd_sum.congr_of_eventuallyEq hev_xi.symm).differentiableAt.differentiableWithinAt
  have hLap : ∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun z ↦ h z + N z) (τ : ℂ) = 0 := by
    have hh_cd : ContDiffOn ℝ 2 h MockTheta.HarmonicMaass.uhp :=
      (hh.contDiffOn hUhp_open (n := 2)).restrict_scalars ℝ
    have hN_cd : ContDiffOn ℝ 2 N MockTheta.HarmonicMaass.uhp := hN_smooth.of_le (by norm_num)
    have hxi_op : DifferentiableOn ℂ (MockTheta.HarmonicMaass.xiOperator (1 / 2) (fun z ↦ h z + N z))
        MockTheta.HarmonicMaass.uhp := by
      refine hxi_diff.congr fun z hz ↦ ?_
      unfold MockTheta.HarmonicMaass.xiOperator xiHalf
      rw [Real.sqrt_eq_rpow]
    have hfac := (MockTheta.HarmonicMaass.hyperbolicLaplacian_factor (1 / 2) (hh_cd.add hN_cd)).2.mpr hxi_op
    exact fun τ ↦ hfac (τ : ℂ) τ.im_pos
  have hVanish : (∀ τ : ℍ, xiHalf (fun z ↦ h z + N z) (τ : ℂ) = 0) ↔ ∀ τ : ℍ, N (τ : ℂ) = 0 := by
    constructor
    · intro hxi0
      have ha0 : ∀ n : ℕ, a n = 0 :=
        nonhol_series_vanish_coeffs hQ (by positivity) (by positivity) ha_bd fun y hy ↦ by
          have him : 0 < ((y : ℂ) * I).im := by simp [hy]
          have h1 := hxi_hasSum h hh ((y : ℂ) * I) him
          have h2 : xiHalf (fun w ↦ h w + N w) ((y : ℂ) * I) = 0 := hxi0 ⟨(y : ℂ) * I, him⟩
          rwa [h2] at h1
      have hc0 : ∀ n : ℕ, c (n + 1) = 0 := by
        intro n
        have h1 : -(Real.sqrt (4 * π * m n) : ℂ) * conj (c (n + 1)) = 0 := ha0 n
        have hsq : -(Real.sqrt (4 * π * m n) : ℂ) ≠ 0 :=
          neg_ne_zero.mpr (Complex.ofReal_ne_zero.2
            (Real.sqrt_pos.2 (by have := hm_pos n; positivity)).ne')
        have hconj0 : conj (c (n + 1)) = 0 := (mul_eq_zero.mp h1).resolve_left hsq
        simpa using congrArg conj hconj0
      intro τ
      have h0 := hN τ
      have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (N (τ : ℂ)) :=
        h0.congr_fun fun n ↦ by simp [hc0 n]
      exact hzero.unique hasSum_zero
    · intro hN0 τ
      have hev : N =ᶠ[𝓝 (τ : ℂ)] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hUhp_open.mem_nhds τ.im_pos] with w hw
        exact hN0 ⟨w, hw⟩
      have h_add_ev : (fun w ↦ h w + N w) =ᶠ[𝓝 (τ : ℂ)] h := by
        filter_upwards [hev] with w hw
        simp [hw]
      have hh_at : DifferentiableAt ℂ h (τ : ℂ) := hh.differentiableAt (hUhp_open.mem_nhds τ.im_pos)
      have hfd : fderiv ℝ (fun w ↦ h w + N w) (τ : ℂ) = fderiv ℝ h (τ : ℂ) :=
        h_add_ev.fderiv_eq
      have hubar0 : wirtingerUBar (fun w ↦ h w + N w) (τ : ℂ) = 0 := by
        unfold wirtingerUBar
        rw [hfd]
        exact LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hh_at
      simp [xiHalf, hubar0]
  exact ⟨hxi_diff, hLap, hVanish⟩

private lemma integral_exp_div_sqrt_Ioi {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * (2 * y + t)) / Real.sqrt (2 * y + t) =
      (Real.sqrt a)⁻¹ * MockTheta.HarmonicMaass.incGamma (1 / 2) (a * (2 * y)) := by
  have hshift : ∫ t in Ioi (0 : ℝ), Real.exp (-a * (2 * y + t)) / Real.sqrt (2 * y + t) =
      ∫ s in Ioi (2 * y), Real.exp (-a * s) / Real.sqrt s := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun t ↦ Real.exp (-a * (2 * y + t)) / Real.sqrt (2 * y + t)) t) =
        fun t ↦ (Ioi (2 * y)).indicator (fun s ↦ Real.exp (-a * s) / Real.sqrt s) (t + 2 * y) := by
      funext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht, indicator_of_mem (show 2 * y < t + 2 * y by linarith), add_comm]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show ¬ 2 * y < t + 2 * y by linarith)]
    rw [hind, integral_add_right_eq_self]
  rw [hshift]
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-u)) (2 * y) ha
  have hcongr : ∫ s in Ioi (2 * y), (a * s) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(a * s)) =
      a ^ (-(1 / 2 : ℝ)) * ∫ s in Ioi (2 * y), Real.exp (-a * s) / Real.sqrt s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans (by positivity : 0 < 2 * y) hs
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.mul_rpow ha.le hs0.le,
      Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hcongr, smul_eq_mul] at hscale
  unfold MockTheta.HarmonicMaass.incGamma
  have ha_rpow : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  rw [ha_rpow] at hscale
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hmul_a : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have h2 : a * ((Real.sqrt a)⁻¹ * ∫ s in Ioi (2 * y), Real.exp (-a * s) / Real.sqrt s) =
      ∫ u in Ioi (a * (2 * y)), u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-u) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have h3 : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
    have hmul' : Real.sqrt a * Real.sqrt a * (Real.sqrt a)⁻¹ =
        Real.sqrt a * (Real.sqrt a * (Real.sqrt a)⁻¹) := by ring
    rw [hmul_a, mul_inv_cancel₀ hsqa, mul_one] at hmul'
    exact hmul'
  rw [← mul_assoc, h3] at h2
  rw [← h2, ← mul_assoc, inv_mul_cancel₀ hsqa, one_mul]

set_option maxHeartbeats 400000 in
private lemma nonhol_series_partA (Q : ℕ) (hQ : 0 < Q) (β : ℕ → ℂ) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hβ : ∀ n : ℕ, 1 ≤ n → ‖β n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) :
    let gfrak : ℂ → ℂ := fun z ↦
      ∑' n : ℕ, β (n + 1) * ee ((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) * z)
    let gstar : ℂ → ℂ := fun τ ↦
      (I / (Real.sqrt 2 : ℂ)) *
        verticalRayIntegral (fun z ↦ gfrak z / sqrtBranch (-I * (z + τ))) (-conj τ)
    IsTypeN gstar ∧
    ∀ τ : ℍ,
      let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
      HasSum (fun n : ℕ ↦
        -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (gstar (τ : ℂ)) := by
  intro gfrak gstar
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hHasSum : ∀ τ : ℍ,
      let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
      HasSum (fun n : ℕ ↦
        -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (gstar (τ : ℂ)) := by
    intro τ m
    have hy : 0 < (τ : ℂ).im := τ.im_pos
    let y : ℝ := (τ : ℂ).im
    have hm_pos : ∀ n : ℕ, 0 < m n := fun n ↦ by dsimp only [m]; positivity
    have hm_ge : ∀ n : ℕ, 1 / (Q : ℝ) ≤ m n := fun n ↦ by
      dsimp only [m]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos n) hQr.le
    have hsqrt_val : ∀ t : ℝ, 0 < t →
        sqrtBranch (-I * (-conj (τ : ℂ) + (t : ℂ) * I + (τ : ℂ))) = (Real.sqrt (2 * y + t) : ℂ) := by
      intro t ht
      have hpos : 0 < 2 * y + t := by linarith
      have harg : -I * (-conj (τ : ℂ) + (t : ℂ) * I + (τ : ℂ)) = ((2 * y + t : ℝ) : ℂ) := by
        have hsub : (τ : ℂ) - conj (τ : ℂ) = 2 * (y : ℂ) * I := by
          apply Complex.ext <;> simp [y] <;> ring
        have hadd : -conj (τ : ℂ) + (t : ℂ) * I + (τ : ℂ) = ((2 * y + t : ℝ) : ℂ) * I := by
          push_cast; linear_combination hsub
        rw [hadd]
        linear_combination (-((2 * y + t : ℝ) : ℂ)) * Complex.I_sq
      rw [harg]
      exact LerchSums.sqrtBranch_eq_of_sq (by simpa using Real.sqrt_pos.2 hpos)
        (by norm_cast; exact Real.sq_sqrt hpos.le)
    let F : ℕ → ℝ → ℂ := fun n t ↦
      (β (n + 1) * ee ((m n : ℂ) * (-conj (τ : ℂ) + (t : ℂ) * I))) / (Real.sqrt (2 * y + t) : ℂ)
    have hF_norm : ∀ (n : ℕ) (t : ℝ), 0 < t →
        ‖F n t‖ = ‖β (n + 1)‖ * Real.exp (-2 * π * m n * (y + t)) / Real.sqrt (2 * y + t) := by
      intro n t ht
      dsimp only [F, ee]
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      congr 3
      simp [y, Complex.mul_re, Complex.mul_im]; ring
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
      intro n
      have hcont : ContinuousOn (F n) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.div ?_ ?_ (fun t ht ↦
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith [mem_Ioi.1 ht])).ne')
        · dsimp only [ee]; fun_prop
        · fun_prop
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hF_lintegral : ∀ n : ℕ,
        ∫⁻ t in Ioi (0 : ℝ), ‖F n t‖ₑ ≤
          ENNReal.ofReal ((‖β (n + 1)‖ / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ)))) *
            Real.exp (-2 * π * y * m n)) := by
      intro n
      have hmn : 0 < m n := hm_pos n
      let c_n : ℝ := ‖β (n + 1)‖ * Real.exp (-2 * π * y * m n) / Real.sqrt (2 * y)
      have hbound_ae : ∀ t ∈ Ioi (0 : ℝ),
          ‖F n t‖ₑ ≤ ENNReal.ofReal (c_n * Real.exp (-(2 * π * m n) * t)) := by
        intro t ht
        rw [mem_Ioi] at ht
        rw [← ofReal_norm_eq_enorm, hF_norm n t ht]
        apply ENNReal.ofReal_le_ofReal
        have hsq_le : Real.sqrt (2 * y) ≤ Real.sqrt (2 * y + t) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsq_pos : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.2 (by linarith)
        have hexp_eq : Real.exp (-2 * π * m n * (y + t)) =
            Real.exp (-2 * π * y * m n) * Real.exp (-(2 * π * m n) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        dsimp only [c_n]
        have hdiv_le : ‖β (n + 1)‖ * (Real.exp (-2 * π * y * m n) * Real.exp (-(2 * π * m n) * t)) /
              Real.sqrt (2 * y + t) ≤
            ‖β (n + 1)‖ * (Real.exp (-2 * π * y * m n) * Real.exp (-(2 * π * m n) * t)) /
              Real.sqrt (2 * y) :=
          div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le
        calc ‖β (n + 1)‖ * (Real.exp (-2 * π * y * m n) * Real.exp (-(2 * π * m n) * t)) /
                Real.sqrt (2 * y + t)
            ≤ ‖β (n + 1)‖ * (Real.exp (-2 * π * y * m n) * Real.exp (-(2 * π * m n) * t)) /
                Real.sqrt (2 * y) := hdiv_le
          _ = ‖β (n + 1)‖ * Real.exp (-2 * π * y * m n) / Real.sqrt (2 * y) *
                Real.exp (-(2 * π * m n) * t) := by ring
      calc ∫⁻ t in Ioi (0 : ℝ), ‖F n t‖ₑ
          ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c_n * Real.exp (-(2 * π * m n) * t)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hbound_ae)
        _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), c_n * Real.exp (-(2 * π * m n) * t)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0).const_mul c_n
            · exact ae_of_all _ fun t ↦ by positivity
        _ = ENNReal.ofReal (c_n / (2 * π * m n)) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0]
            congr 1; simp [mul_zero, Real.exp_zero]; ring
        _ ≤ ENNReal.ofReal ((‖β (n + 1)‖ / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ)))) *
              Real.exp (-2 * π * y * m n)) := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [c_n]
            have h1 : 2 * π / (Q : ℝ) ≤ 2 * π * m n := by
              have := hm_ge n; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left this (by positivity)
            have h2 : 0 < Real.sqrt (2 * y) * (2 * π / (Q : ℝ)) := by positivity
            calc ‖β (n + 1)‖ * Real.exp (-2 * π * y * m n) / Real.sqrt (2 * y) / (2 * π * m n)
                = ‖β (n + 1)‖ * Real.exp (-2 * π * y * m n) / (Real.sqrt (2 * y) * (2 * π * m n)) := by
                  rw [div_div]
              _ ≤ ‖β (n + 1)‖ * Real.exp (-2 * π * y * m n) / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) :=
                  div_le_div_of_nonneg_left (by positivity) h2
                    (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
              _ = _ := by ring
    have htsum_ne_top : ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖F n t‖ₑ ≠ ⊤ := by
      have hsum_bd : Summable (fun n : ℕ ↦
          (‖β (n + 1)‖ / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ)))) * Real.exp (-2 * π * y * m n)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((poly_mul_exp_summable hQ hA (by positivity : 0 < 2 * π * y)).mul_left
            (C / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ)))))
        have hcn := hβ (n + 1) (Nat.succ_pos n)
        have hdenom : 0 < Real.sqrt (2 * y) * (2 * π / (Q : ℝ)) := by positivity
        have h1 : ‖β (n + 1)‖ / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) ≤
            C * (1 + m n) ^ A / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) :=
          div_le_div_of_nonneg_right hcn hdenom.le
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * π * y * m n)).le
        calc ‖β (n + 1)‖ / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) * Real.exp (-2 * π * y * m n)
            ≤ C * (1 + m n) ^ A / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) * Real.exp (-2 * π * y * m n) := this
          _ = C / (Real.sqrt (2 * y) * (2 * π / (Q : ℝ))) * ((1 + m n) ^ A * Real.exp (-(2 * π * y) * m n)) := by
              ring_nf
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hF_lintegral)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_bd]
      exact ENNReal.ofReal_ne_top
    have hterm_int : ∀ n : ℕ,
        (I / (Real.sqrt 2 : ℂ)) * (I * ∫ t in Ioi (0 : ℝ), F n t) =
          -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
            (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) : ℂ) *
            ee (-(m n : ℂ) * (τ : ℂ)) := by
      intro n
      have hmn : 0 < m n := hm_pos n
      have hFn_eq : ∀ t : ℝ, 0 < t →
          F n t = (β (n + 1) * ee (-(m n : ℂ) * (τ : ℂ))) *
            ((Real.exp (-2 * π * m n * (2 * y + t)) / Real.sqrt (2 * y + t) : ℝ) : ℂ) := by
        intro t _
        have hcexp : ee ((m n : ℂ) * (-conj (τ : ℂ) + (t : ℂ) * I)) =
            ee (-(m n : ℂ) * (τ : ℂ)) * (Real.exp (-2 * π * m n * (2 * y + t)) : ℂ) := by
          dsimp only [ee]
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          refine congrArg cexp ?_
          have hsub : (τ : ℂ) - conj (τ : ℂ) = 2 * (y : ℂ) * I := by
            apply Complex.ext <;> simp [y] <;> ring
          have hz : -conj (τ : ℂ) + (t : ℂ) * I = -(τ : ℂ) + ((2 * y + t : ℝ) : ℂ) * I := by
            push_cast; linear_combination hsub
          rw [hz]
          push_cast
          linear_combination (2 * (π : ℂ) * (m n : ℂ) * (2 * (y : ℂ) + (t : ℂ))) * Complex.I_sq
        dsimp only [F]
        rw [hcexp, ← mul_assoc, mul_div_assoc, ← Complex.ofReal_div]
      have hint_eq : ∫ t in Ioi (0 : ℝ), F n t =
          (β (n + 1) * ee (-(m n : ℂ) * (τ : ℂ))) *
            ((∫ t in Ioi (0 : ℝ), Real.exp (-2 * π * m n * (2 * y + t)) / Real.sqrt (2 * y + t) : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ hFn_eq t ht),
          integral_const_mul]
        exact congrArg ((β (n + 1) * ee (-(m n : ℂ) * (τ : ℂ))) * ·) (integral_ofReal (𝕜 := ℂ))
      have hreal_int : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * π * m n * (2 * y + t)) / Real.sqrt (2 * y + t) =
          (Real.sqrt (2 * π * m n))⁻¹ * MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) := by
        have h1 := integral_exp_div_sqrt_Ioi (a := 2 * π * m n) (by positivity) hy
        rw [show 2 * π * m n * (2 * y) = 4 * π * m n * y by ring] at h1
        have hfn : (fun t : ℝ ↦ Real.exp (-2 * π * m n * (2 * y + t)) / Real.sqrt (2 * y + t)) =
            fun t : ℝ ↦ Real.exp (-(2 * π * m n) * (2 * y + t)) / Real.sqrt (2 * y + t) := by
          funext t; congr 2; ring
        rw [hfn]
        exact h1
      rw [hint_eq, hreal_int]
      have hsqrt4 : Real.sqrt 2 * Real.sqrt (2 * π * m n) = Real.sqrt (4 * π * m n) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hsq4c : (Real.sqrt (4 * π * m n) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt (2 * π * m n) : ℂ) := by
        exact_mod_cast hsqrt4.symm
      rw [hsq4c, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
      linear_combination (β (n + 1) * ee (-(m n : ℂ) * (τ : ℂ)) *
        (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) : ℂ) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (2 * π * m n) : ℂ)⁻¹)) * Complex.I_sq
    have htsum_eq : gstar (τ : ℂ) = ∑' n : ℕ, (I / (Real.sqrt 2 : ℂ)) * (I * ∫ t in Ioi (0 : ℝ), F n t) := by
      dsimp only [gstar, verticalRayIntegral]
      have hcongr_int : ∫ t in Ioi (0 : ℝ),
          gfrak (-conj (τ : ℂ) + (t : ℂ) * I) /
            sqrtBranch (-I * (-conj (τ : ℂ) + (t : ℂ) * I + (τ : ℂ))) =
          ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, F n t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [hsqrt_val t ht]
        dsimp only [gfrak, F]
        rw [tsum_div_const]
      rw [hcongr_int, integral_tsum hF_meas htsum_ne_top]
      rw [← tsum_mul_left, ← tsum_mul_left]
    have hterm_summable : Summable (fun n : ℕ ↦
        -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) := by
      let x₀ : ℝ := 4 * π * (1 / (Q : ℝ)) * y
      have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
      obtain ⟨C_g, hC_g⟩ := MockTheta.HarmonicMaass.incGamma_le (1 / 2) hx₀
      let K : ℝ := C * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ * max 0 C_g * x₀ ^ (-(1 / 2 : ℝ))
      refine Summable.of_norm_bounded
        ((poly_mul_exp_summable hQ hA (by positivity : 0 < 2 * π * y)).mul_left K) fun n ↦ ?_
      have hmn : 0 < m n := hm_pos n
      have hx_ge : x₀ ≤ 4 * π * m n * y := by
        dsimp only [x₀]; have := hm_ge n; have h4py : 0 < 4 * π * y := by positivity
        nlinarith
      have hx_pos : 0 < 4 * π * m n * y := lt_of_lt_of_le hx₀ hx_ge
      have hinc_nn : 0 ≤ MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) :=
        ((MockTheta.HarmonicMaass.incGamma_hasDerivAt (1 / 2)).2.1 _ hx_pos).le
      have hinc_bd : MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) ≤
          max 0 C_g * x₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * y)) := by
        have h1 := hC_g (4 * π * m n * y) hx_ge
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring] at h1
        have h2 : (4 * π * m n * y) ^ (-(1 / 2 : ℝ)) ≤ x₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hx₀ hx_ge (by norm_num)
        calc MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y)
            ≤ C_g * ((4 * π * m n * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * y))) := h1
          _ ≤ max 0 C_g * ((4 * π * m n * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * y))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ max 0 C_g * (x₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * y))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
                (le_max_left _ _)
          _ = _ := by ring
      have hsq_inv : (Real.sqrt (4 * π * m n))⁻¹ ≤ (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ := by
        refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
        have := hm_ge n; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left this (by positivity)
      have hee_norm : ‖ee (-(m n : ℂ) * (τ : ℂ))‖ = Real.exp (2 * π * m n * y) := by
        dsimp only [ee]; rw [Complex.norm_exp]; congr 1
        simp [y, Complex.mul_re, Complex.mul_im]; ring
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hinc_nn, hee_norm]
      have hexp_comb : Real.exp (-(4 * π * m n * y)) * Real.exp (2 * π * m n * y) =
          Real.exp (-(2 * π * y) * m n) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖β (n + 1)‖ * (Real.sqrt (4 * π * m n))⁻¹ *
              MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) * Real.exp (2 * π * m n * y)
          ≤ (C * (1 + m n) ^ A) * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ *
              (max 0 C_g * x₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * y))) *
              Real.exp (2 * π * m n * y) := by
            have h1 := mul_le_mul (hβ (n + 1) (Nat.succ_pos n)) hsq_inv (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hinc_bd hinc_nn (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = K * ((1 + m n) ^ A * (Real.exp (-(4 * π * m n * y)) * Real.exp (2 * π * m n * y))) := by
            dsimp only [K]; ring
        _ = K * ((1 + m n) ^ A * Real.exp (-(2 * π * y) * m n)) := by rw [hexp_comb]
    rw [htsum_eq]
    have hcongr_sum : (fun n : ℕ ↦
        -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * y) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) =
        fun n : ℕ ↦ (I / (Real.sqrt 2 : ℂ)) * (I * ∫ t in Ioi (0 : ℝ), F n t) := by
      funext n; exact (hterm_int n).symm
    rw [← hcongr_sum]
    exact hterm_summable.hasSum
  refine ⟨?_, hHasSum⟩
  let c_star : ℕ → ℂ := fun n ↦
    -β n * ((Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))) : ℝ) : ℂ)⁻¹
  refine ⟨Q, hQ, c_star, C * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹, A, by positivity, hA, ?_, hHasSum⟩
  intro n hn
  have hge : 1 / (Q : ℝ) ≤ (n : ℝ) / (Q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) hQr.le
  have hsq_inv : (Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))))⁻¹ ≤ (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hge (by positivity)
  dsimp only [c_star]
  rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖β n‖ * (Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))))⁻¹
      ≤ (C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ :=
        mul_le_mul (hβ n hn) hsq_inv (by positivity) (by positivity)
    _ = C * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ * (1 + (n : ℝ) / (Q : ℝ)) ^ A := by ring

private lemma nonhol_series_partC (h₁ h₂ N₁ N₂ : ℂ → ℂ)
    (hh₁ : DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.im})
    (hh₂ : DifferentiableOn ℂ h₂ {z : ℂ | 0 < z.im})
    (hN₁ : IsTypeN N₁) (hN₂ : IsTypeN N₂)
    (heq : ∀ τ : ℍ, h₁ (τ : ℂ) + N₁ (τ : ℂ) = h₂ (τ : ℂ) + N₂ (τ : ℂ)) :
    (∀ τ : ℍ, h₁ (τ : ℂ) = h₂ (τ : ℂ)) ∧ (∀ τ : ℍ, N₁ (τ : ℂ) = N₂ (τ : ℂ)) := by
  have hUhp_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hN_sub : IsTypeN (fun z ↦ N₁ z - N₂ z) := isTypeN_sub hN₁ hN₂
  have hh_sub : DifferentiableOn ℂ (fun z ↦ h₁ z - h₂ z) {z : ℂ | 0 < z.im} := hh₁.sub hh₂
  have hxi0 : ∀ τ : ℍ, xiHalf (fun z ↦ (h₁ z - h₂ z) + (N₁ z - N₂ z)) (τ : ℂ) = 0 := by
    intro τ
    have hev : (fun z ↦ (h₁ z - h₂ z) + (N₁ z - N₂ z)) =ᶠ[𝓝 (τ : ℂ)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hUhp_open.mem_nhds τ.im_pos] with w hw
      have := heq ⟨w, hw⟩
      linear_combination this
    have hfd : fderiv ℝ (fun z ↦ (h₁ z - h₂ z) + (N₁ z - N₂ z)) (τ : ℂ) = 0 := by
      rw [hev.fderiv_eq]; simp
    simp [xiHalf, wirtingerUBar, hfd]
  have hN0 := ((nonhol_series_partB _ hN_sub).2 _ hh_sub).2.2.mp hxi0
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have h1 := heq τ
    have h2 : N₁ (τ : ℂ) - N₂ (τ : ℂ) = 0 := hN0 τ
    linear_combination h1 - h2
  · exact sub_eq_zero.mp (hN0 τ)

private lemma nonhol_series_partD (N : ℂ → ℂ) (a' d' b' : ℚ) (ha' : 0 < a') (hd' : 0 < d')
    (hTypeN : IsTypeN N) :
    IsTypeN (fun τ ↦ N (((a' : ℂ) * τ + (b' : ℂ)) / (d' : ℂ))) := by
  obtain ⟨Q, hQ, c, C, A, hC, hA, hc, hN⟩ := hTypeN
  let r : ℚ := a' / d'
  let s : ℚ := b' / d'
  have hr_pos : 0 < r := div_pos ha' hd'
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr_pos.ne')
  have hq_pos : 0 < q := r.den_pos
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    have hp_int : (p : ℤ) = r.num := Int.natAbs_of_nonneg hr_num_pos.le
    rw [Rat.cast_def, ← hp_int]
    push_cast
    rfl
  let Q' : ℕ := Q * q
  have hQ' : 0 < Q' := Nat.mul_pos hQ hq_pos
  let c' : ℕ → ℂ := fun k ↦
    if p ∣ k then
      c (k / p) * ee (-((((k / p : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ))
    else 0
  let Mscale : ℝ := max 1 ((q : ℝ) / (p : ℝ))
  have hMscale : 1 ≤ Mscale := le_max_left _ _
  refine ⟨Q', hQ', c', C * Mscale ^ A, A, by positivity, hA, ?_, ?_⟩
  · intro k hk
    dsimp only [c']
    split_ifs with hdvd
    · have hkdiv : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pos
      have hee_norm : ‖ee (-((((k / p : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ))‖ = 1 := by
        dsimp only [ee]
        rw [Complex.norm_exp]
        have hre : (2 * π * I * (-((((k / p : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ))).re = 0 := by
          have hs : (s : ℂ) = ((s : ℝ) : ℂ) := by norm_cast
          rw [hs]
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero]
      rw [norm_mul, hee_norm, mul_one]
      have hrat : ((k / p : ℕ) : ℝ) / (Q : ℝ) = ((k : ℝ) / (Q' : ℝ)) * ((q : ℝ) / (p : ℝ)) := by
        obtain ⟨t, rfl⟩ := hdvd
        have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        rw [Nat.mul_div_cancel_left t hp_pos]
        dsimp only [Q']; push_cast; field_simp
      have hle_base : 1 + ((k / p : ℕ) : ℝ) / (Q : ℝ) ≤ Mscale * (1 + (k : ℝ) / (Q' : ℝ)) := by
        rw [hrat]
        have h1 : (q : ℝ) / (p : ℝ) ≤ Mscale := le_max_right _ _
        have h2 : 0 ≤ (k : ℝ) / (Q' : ℝ) := by positivity
        nlinarith
      calc ‖c (k / p)‖ ≤ C * (1 + ((k / p : ℕ) : ℝ) / (Q : ℝ)) ^ A := hc _ hkdiv
        _ ≤ C * (Mscale * (1 + (k : ℝ) / (Q' : ℝ))) ^ A := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hle_base hA) hC
        _ = C * Mscale ^ A * (1 + (k : ℝ) / (Q' : ℝ)) ^ A := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    · simp; positivity
  · intro τ
    dsimp only
    let w_val : ℂ := ((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ)
    have hw_eq : w_val = (r : ℂ) * (τ : ℂ) + (s : ℂ) := by
      dsimp only [w_val, r, s]
      have hdne : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
      push_cast; field_simp
    have hw_im : w_val.im = (r : ℝ) * (τ : ℂ).im := by
      rw [hw_eq]
      have hrc : (r : ℂ) = ((r : ℝ) : ℂ) := by norm_cast
      have hsc : (s : ℂ) = ((s : ℝ) : ℂ) := by norm_cast
      rw [hrc, hsc]
      simp [Complex.mul_im]
    have hw_pos : 0 < w_val.im := by
      rw [hw_im]
      exact mul_pos (by exact_mod_cast hr_pos) τ.im_pos
    let τ' : ℍ := ⟨w_val, hw_pos⟩
    let emb : ℕ → ℕ := fun n ↦ (n + 1) * p - 1
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      have h1 : 1 ≤ (u + 1) * p := Nat.mul_pos (Nat.succ_pos u) hp_pos
      have h2 : 1 ≤ (v + 1) * p := Nat.mul_pos (Nat.succ_pos v) hp_pos
      have h3 : (u + 1) * p = (v + 1) * p := by
        have := congrArg (· + 1) huv
        rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp_pos h3)
    change HasSum _ (N (τ' : ℂ))
    rw [← Function.Injective.hasSum_iff hemb_inj]
    · refine (hN τ').congr_fun fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hge : 1 ≤ (n + 1) * p := Nat.mul_pos (Nat.succ_pos n) hp_pos
      have hsucc : emb n + 1 = (n + 1) * p := Nat.sub_add_cancel hge
      have hdvd : p ∣ emb n + 1 := ⟨n + 1, by rw [hsucc, mul_comm]⟩
      have hdiv : (emb n + 1) / p = n + 1 := by rw [hsucc, Nat.mul_div_cancel _ hp_pos]
      have hm_eq : (((emb n + 1 : ℕ) : ℝ) / (Q' : ℝ)) = (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (r : ℝ) := by
        rw [hsucc, hr_eq]
        dsimp only [Q']; push_cast; ring
      have him_eq : 4 * π * (((emb n + 1 : ℕ) : ℝ) / (Q' : ℝ)) * (τ : ℂ).im =
          4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ' : ℂ).im := by
        rw [hm_eq]
        change 4 * π * ((((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (r : ℝ)) * (τ : ℂ).im =
          4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * w_val.im
        rw [hw_im]; ring
      have hee_eq : ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
          ee (-((((emb n + 1 : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * (τ : ℂ)) =
          ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τ' : ℂ)) := by
        dsimp only [ee]
        rw [← Complex.exp_add]
        refine congrArg cexp ?_
        change _ = 2 * π * I * (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * w_val)
        rw [hw_eq, hm_eq]
        push_cast; ring
      dsimp only [c']
      rw [if_pos hdvd, hdiv, him_eq]
      calc c (n + 1) * ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
              (MockTheta.HarmonicMaass.incGamma (1 / 2)
                (4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ' : ℂ).im) : ℂ) *
              ee (-((((emb n + 1 : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * (τ : ℂ))
          = c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
              (4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ' : ℂ).im) : ℂ) *
              (ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
                ee (-((((emb n + 1 : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * (τ : ℂ))) := by ring
        _ = _ := by rw [hee_eq]
    · intro k hk
      have hndvd : ¬ p ∣ (k + 1) := by
        rintro ⟨t, ht⟩
        have htpos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | hp
          · simp at ht
          · exact hp
        apply hk
        refine ⟨t - 1, ?_⟩
        dsimp only [emb]
        have : t - 1 + 1 = t := Nat.sub_add_cancel htpos
        rw [this, mul_comm, ← ht]; omega
      dsimp only [c']
      rw [if_neg hndvd, zero_mul, zero_mul]

/-- **Lemma 7.7.26** (`p6:lem:Nseries`). Properties `(a)`–`(d)` of type `(N)` non-holomorphic
series: period integral representation, smoothness/decay/`∂_τ̄`/`ξ_{1/2}`/harmonicity, uniqueness
of `h + N` splitting, and closure under rational upper-triangular transformations `β`. -/
theorem AdmissibleCompletion.nonhol_series :
    (∀ (Q : ℕ) (hQ : 0 < Q) (β : ℕ → ℂ) (C A : ℝ), 0 ≤ C → 0 ≤ A →
      (∀ n : ℕ, 1 ≤ n → ‖β n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) →
      let gfrak : ℂ → ℂ := fun z ↦
        ∑' n : ℕ, β (n + 1) * ee ((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) * z)
      let gstar : ℂ → ℂ := fun τ ↦
        (I / (Real.sqrt 2 : ℂ)) *
          verticalRayIntegral (fun z ↦ gfrak z / sqrtBranch (-I * (z + τ))) (-conj τ)
      IsTypeN gstar ∧
      ∀ τ : ℍ,
        let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
        HasSum (fun n : ℕ ↦
          -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ *
            (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
            ee (-(m n : ℂ) * (τ : ℂ))) (gstar (τ : ℂ))) ∧
    (∀ (N : ℂ → ℂ), IsTypeN N →
      ContDiffOn ℝ ∞ N {z : ℂ | 0 < z.im} ∧
      (∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
        DifferentiableOn ℂ (xiHalf (fun z ↦ h z + N z)) {z : ℂ | 0 < z.im} ∧
        (∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun z ↦ h z + N z) (τ : ℂ) = 0) ∧
        ((∀ τ : ℍ, xiHalf (fun z ↦ h z + N z) (τ : ℂ) = 0) ↔ ∀ τ : ℍ, N (τ : ℂ) = 0))) ∧
    (∀ (h₁ h₂ N₁ N₂ : ℂ → ℂ),
      DifferentiableOn ℂ h₁ {z : ℂ | 0 < z.im} → DifferentiableOn ℂ h₂ {z : ℂ | 0 < z.im} →
      IsTypeN N₁ → IsTypeN N₂ →
      (∀ τ : ℍ, h₁ (τ : ℂ) + N₁ (τ : ℂ) = h₂ (τ : ℂ) + N₂ (τ : ℂ)) →
      (∀ τ : ℍ, h₁ (τ : ℂ) = h₂ (τ : ℂ)) ∧ (∀ τ : ℍ, N₁ (τ : ℂ) = N₂ (τ : ℂ))) ∧
    (∀ (N : ℂ → ℂ) (a' d' b' : ℚ), 0 < a' → 0 < d' → IsTypeN N →
      IsTypeN (fun τ ↦ N (((a' : ℂ) * τ + (b' : ℂ)) / (d' : ℂ)))) :=
  ⟨nonhol_series_partA, nonhol_series_partB, nonhol_series_partC, nonhol_series_partD⟩

/-! ### Proof of row 7.7.21 (`p6:lem:NMtypeN`) -/

section TypeN721



private lemma typeN_betaFn_eq {x : ℝ} (hx : 0 ≤ x) :
    MockTheta.LerchSums.betaFn x = π ^ (-(1 / 2 : ℝ)) * MockTheta.HarmonicMaass.incGamma (1 / 2) (π * x) := by
  unfold MockTheta.LerchSums.betaFn MockTheta.HarmonicMaass.incGamma
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) x Real.pi_pos
  have h2 : ∫ u in Ioi x, (π * u) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(π * u)) =
      ∫ u in Ioi x, π ^ (-(1 / 2 : ℝ)) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 ≤ u := hx.trans (le_of_lt hu)
    rw [Real.mul_rpow Real.pi_pos.le hu0]
    norm_num; ring
  rw [h2, integral_const_mul, smul_eq_mul] at h
  generalize (∫ u in Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)) = B at h ⊢
  generalize (∫ t in Ioi (π * x), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) = J at h ⊢
  have hJ : J = π * (π ^ (-(1 / 2 : ℝ)) * B) := by
    rw [h]; field_simp
  have hs : π ^ (-(1 / 2 : ℝ)) * π * π ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [mul_comm _ π, mul_assoc, ← Real.rpow_add Real.pi_pos]
    norm_num
    rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ Real.pi_pos.ne'
  rw [hJ]
  calc B = (π ^ (-(1 / 2 : ℝ)) * π * π ^ (-(1 / 2 : ℝ))) * B := by rw [hs, one_mul]
    _ = _ := by ring

/-- Auxiliary: type `(N)` with a fixed `Q` and bounded coefficients. -/
private def TypeNQ (Q : ℕ) (N : ℂ → ℂ) : Prop :=
  ∃ (c : ℕ → ℂ) (C : ℝ), 0 ≤ C ∧ (∀ n, ‖c n‖ ≤ C) ∧
    ∀ τ : ℍ, HasSum (fun n : ℕ ↦
        c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
          (4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ : ℂ).im) : ℂ) *
          ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τ : ℂ))) (N (τ : ℂ))

private lemma TypeNQ.add {Q : ℕ} {N₁ N₂ : ℂ → ℂ} (h₁ : TypeNQ Q N₁) (h₂ : TypeNQ Q N₂) :
    TypeNQ Q (fun τ ↦ N₁ τ + N₂ τ) := by
  obtain ⟨c₁, C₁, hC₁, hb₁, hs₁⟩ := h₁
  obtain ⟨c₂, C₂, hC₂, hb₂, hs₂⟩ := h₂
  refine ⟨c₁ + c₂, C₁ + C₂, add_nonneg hC₁ hC₂,
    fun n ↦ (norm_add_le _ _).trans (add_le_add (hb₁ n) (hb₂ n)), fun τ ↦ ?_⟩
  convert (hs₁ τ).add (hs₂ τ) using 1
  funext n; simp only [Pi.add_apply]; ring

private lemma TypeNQ.congr {Q : ℕ} {N₁ N₂ : ℂ → ℂ} (h : TypeNQ Q N₁)
    (he : ∀ τ : ℍ, N₁ (τ : ℂ) = N₂ (τ : ℂ)) : TypeNQ Q N₂ := by
  obtain ⟨c, C, hC, hb, hs⟩ := h
  exact ⟨c, C, hC, hb, fun τ ↦ he τ ▸ hs τ⟩

private lemma TypeNQ.isTypeN {Q : ℕ} (hQ : 0 < Q) {N : ℂ → ℂ} (h : TypeNQ Q N) : IsTypeN N := by
  obtain ⟨c, C, hC, hb, hs⟩ := h
  refine ⟨Q, hQ, c, C, 0, hC, le_rfl, fun n _ ↦ by simpa using hb n, fun τ ↦ ?_⟩
  exact hs τ

private noncomputable def typeNBrickTerm (c : ℂ) (a b r : ℝ) (n : ℤ) : ℂ :=
  c * ((Real.sign ((n : ℝ) + a) * π ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * r - 2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b)

private lemma norm_typeNBrickTerm_le (c : ℂ) (a b r : ℝ) (n : ℤ) :
    ‖typeNBrickTerm c a b r n‖ ≤ ‖c‖ := by
  rw [typeNBrickTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2 * r -
      2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re = 0 := by
    simp [pow_two]
  rw [hre, Real.exp_zero, mul_one]
  have h1 : |Real.sign ((n : ℝ) + a)| ≤ 1 := by
    rcases Real.sign_apply_eq ((n : ℝ) + a) with h | h | h <;> simp [h]
  have h2 : 0 ≤ π ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg Real.pi_pos.le _
  have h3 : π ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  rw [abs_mul, abs_of_nonneg h2]
  calc ‖c‖ * (|Real.sign ((n : ℝ) + a)| * π ^ (-(1 / 2 : ℝ))) ≤ ‖c‖ * (1 * 1) := by gcongr
    _ = ‖c‖ := by ring

private noncomputable def typeNBrickCoef (c : ℂ) (a b r : ℝ) (m p d : ℕ) (k : ℕ) : ℂ := by
  classical
  exact if h : ∃ n : ℤ, m * (n * d + p).natAbs ^ 2 = k then typeNBrickTerm c a b r h.choose else 0

private lemma typeN_ne_zero {p d : ℕ} (hp : 0 < p) (hpd : p < d) (n : ℤ) :
    (n * d + p : ℤ) ≠ 0 := by
  intro h
  rcases le_or_gt 0 n with hn | hn
  · have : (0 : ℤ) ≤ n * d := mul_nonneg hn (by positivity)
    omega
  · have : n * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
    omega

private lemma typeN_inj {m p d : ℕ} (hm : 0 < m) (hp : 0 < p) (hpd : p < d) (h2 : 2 * p ≠ d) :
    Function.Injective (fun n : ℤ ↦ m * (n * d + p).natAbs ^ 2) := by
  intro n n' h
  simp only at h
  have h' : (n * d + p).natAbs = (n' * d + p).natAbs := by
    have := Nat.eq_of_mul_eq_mul_left hm h
    exact Nat.pow_left_injective (by norm_num) this
  rcases Int.natAbs_eq_natAbs_iff.1 h' with h'' | h''
  · have : (n - n') * (d : ℤ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · omega
  · exfalso
    have hs : (n + n') * (d : ℤ) = -2 * p := by linarith
    rcases lt_trichotomy (n + n') (-1) with hl | hl | hl
    · have : (n + n') * (d : ℤ) ≤ -2 * d := by nlinarith
      omega
    · rw [hl] at hs; omega
    · have : (0 : ℤ) ≤ (n + n') * d := mul_nonneg (by omega) (by positivity)
      omega

private lemma typeN_brick (c : ℂ) (a b r : ℝ) (m p d : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hpd : p < d) (h2 : 2 * p ≠ d) (ha : a = p / d) :
    TypeNQ (2 * d ^ 2) (fun τ ↦ c * Rab a b ((m : ℂ) * τ + (r : ℂ))) := by
  refine ⟨typeNBrickCoef c a b r m p d, ‖c‖, norm_nonneg _, fun k ↦ ?_, fun τ ↦ ?_⟩
  · unfold typeNBrickCoef; split_ifs
    · exact norm_typeNBrickTerm_le ..
    · simp
  set φ : ℤ → ℕ := fun n ↦ m * (n * d + p).natAbs ^ 2 with hφ
  have hφinj : Function.Injective φ := typeN_inj hm hp hpd h2
  have hφpos : ∀ n, 1 ≤ φ n := fun n ↦ by
    have h0 := Int.natAbs_pos.2 (typeN_ne_zero hp hpd n)
    have : 1 ≤ (n * d + p).natAbs ^ 2 := Nat.one_le_pow _ _ h0
    simp only [hφ]; nlinarith
  set g : ℤ → ℕ := fun n ↦ φ n - 1 with hg
  have hgφ : ∀ n, g n + 1 = φ n := fun n ↦ Nat.sub_add_cancel (hφpos n)
  have hginj : Function.Injective g := fun n n' h ↦ hφinj (by rw [← hgφ, ← hgφ n', h])
  have hcoef : ∀ n, typeNBrickCoef c a b r m p d (φ n) = typeNBrickTerm c a b r n := by
    intro n
    have hex : ∃ n' : ℤ, m * (n' * d + p).natAbs ^ 2 = φ n := ⟨n, rfl⟩
    unfold typeNBrickCoef
    simp only [hex, ↓reduceDIte]
    rw [hφinj hex.choose_spec]
  set w : ℂ := (m : ℂ) * τ + (r : ℂ) with hw
  have hwim : w.im = m * (τ : ℂ).im := by simp [hw]
  have hwpos : 0 < w.im := by rw [hwim]; exact mul_pos (by exact_mod_cast hm) τ.im_pos
  have hR := ((MockTheta.LerchSums.Rab_summable a b hwpos).of_norm.hasSum).mul_left c
  apply (hginj.hasSum_iff ?_).1
  · convert hR using 1
    · funext n
      simp only [Function.comp_apply, hgφ, hcoef]
      have hd : (0 : ℝ) < d := by exact_mod_cast (hp.trans hpd)
      have hμ : ((φ n : ℕ) : ℝ) / ((2 * d ^ 2 : ℕ) : ℝ) = m * ((n : ℝ) + a) ^ 2 / 2 := by
        simp only [hφ, ha]
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        push_cast
        field_simp
      rw [hμ]
      have hν0 : 0 ≤ 2 * ((n : ℝ) + a) ^ 2 * w.im := by positivity
      unfold MockTheta.LerchSums.RabTerm typeNBrickTerm ee
      rw [typeN_betaFn_eq hν0]
      have harg : π * (2 * ((n : ℝ) + a) ^ 2 * w.im) =
          4 * π * (m * ((n : ℝ) + a) ^ 2 / 2) * (τ : ℂ).im := by rw [hwim]; ring
      rw [harg]
      have hexp : cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * w -
            2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) =
          cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * r -
            2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) *
          cexp (2 * π * I * (-(((m * ((n : ℝ) + a) ^ 2 / 2 : ℝ)) : ℂ) * τ)) := by
        rw [← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
      rw [hexp]
      push_cast
      ring
    · rfl
  · intro k hk
    have : typeNBrickCoef c a b r m p d (k + 1) = 0 := by
      unfold typeNBrickCoef
      refine dite_eq_right_of_eq_false (eq_false ?_)
      rintro ⟨n, hn⟩
      have hn' : φ n = k + 1 := hn
      exact hk ⟨n, by simp only [hg]; omega⟩
    simp [this]

private lemma typeN_of_bricks (M : TwentyFn) {Q : ℕ} {N : ℂ → ℂ} (h : TypeNQ Q N) (hQ : 0 < Q)
    (he : ∀ τ : ℍ, N (τ : ℂ) = nonholBricks M (τ : ℂ)) : IsTypeN (nonholPart M) :=
  (h.congr fun τ ↦ (he τ).trans ((shadow_explicit M).2.2.1 τ).symm).isTypeN hQ

/-- **Lemma 7.7.21** (`p6:lem:NMtypeN`), proof copy. -/
private theorem nonholPart_typeN' (M : TwentyFn) : IsTypeN (nonholPart M) := by
  cases M
  case f =>
    refine typeN_of_bricks _ (typeN_brick (-2) (1/6) (0) (0) 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case chi =>
    refine typeN_of_bricks _ (typeN_brick (-(1/2 : ℂ)) (1/6) (0) (0) 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case phi =>
    refine typeN_of_bricks _ (typeN_brick (-ee (1/48)) (1/6) (0) (3/2) 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case psi =>
    refine typeN_of_bricks _ (typeN_brick ((1/2 : ℂ) * ee (1/48)) (1/6) (0) (3/2) 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case omega =>
    refine typeN_of_bricks _ (typeN_brick ((zeta 6)⁻¹) (1/3) (-(1/2)) (0) 6 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case rho =>
    refine typeN_of_bricks _ (typeN_brick (-(1/2 : ℂ) * (zeta 6)⁻¹) (1/3) (-(1/2)) (0) 6 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case nu =>
    refine typeN_of_bricks _ (typeN_brick (-(zeta 6)⁻¹) (1/3) (-(1/2)) (0) 12 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case f0 =>
    refine typeN_of_bricks _ ((typeN_brick (-zeta 12) (1/30) (5/2) (0) 30 1 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick (-(zeta 12)⁻¹) (11/30) (5/2) (0) 30 11 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case f1 =>
    refine typeN_of_bricks _ ((typeN_brick (-zeta 12) (13/30) (5/2) (0) 30 13 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick (-(zeta 12)⁻¹) (23/30) (5/2) (0) 30 23 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case psi0 =>
    refine typeN_of_bricks _ ((typeN_brick ((1/2 : ℂ) * zeta 12) (1/30) (5/2) (0) 30 1 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ) * (zeta 12)⁻¹) (11/30) (5/2) (0) 30 11 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case psi1 =>
    refine typeN_of_bricks _ ((typeN_brick ((1/2 : ℂ) * zeta 12) (13/30) (5/2) (0) 30 13 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ) * (zeta 12)⁻¹) (23/30) (5/2) (0) 30 23 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case F0 =>
    refine typeN_of_bricks _ ((((typeN_brick ((1/2 : ℂ)) (19/60) (0) (0) 60 19 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ)) (29/60) (0) (0) 60 29 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(1/2 : ℂ)) (49/60) (0) (0) 60 49 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(1/2 : ℂ)) (59/60) (0) (0) 60 59 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case chi0 =>
    refine typeN_of_bricks _ ((((typeN_brick ((3/2 : ℂ)) (19/60) (0) (0) 60 19 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((3/2 : ℂ)) (29/60) (0) (0) 60 29 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(3/2 : ℂ)) (49/60) (0) (0) 60 49 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(3/2 : ℂ)) (59/60) (0) (0) 60 59 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case F1 =>
    refine typeN_of_bricks _ ((((typeN_brick ((1/2 : ℂ)) (13/60) (0) (0) 60 13 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ)) (23/60) (0) (0) 60 23 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(1/2 : ℂ)) (43/60) (0) (0) 60 43 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(1/2 : ℂ)) (53/60) (0) (0) 60 53 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case chi1 =>
    refine typeN_of_bricks _ ((((typeN_brick ((3/2 : ℂ)) (13/60) (0) (0) 60 13 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((3/2 : ℂ)) (23/60) (0) (0) 60 23 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(3/2 : ℂ)) (43/60) (0) (0) 60 43 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick (-(3/2 : ℂ)) (53/60) (0) (0) 60 53 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case phi0 =>
    refine typeN_of_bricks _ ((((typeN_brick ((1/2 : ℂ) * zeta 24 ^ (-5 : ℤ)) (19/60) (5/2) (0) 60 19 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ) * zeta 24 ^ (5 : ℤ)) (29/60) (5/2) (0) 60 29 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick ((1/2 : ℂ) * zeta 24) (49/60) (5/2) (0) 60 49 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick ((1/2 : ℂ) * (zeta 24)⁻¹) (59/60) (5/2) (0) 60 59 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case phi1 =>
    refine typeN_of_bricks _ ((((typeN_brick ((1/2 : ℂ) * zeta 24) (13/60) (5/2) (0) 60 13 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick ((1/2 : ℂ) * (zeta 24)⁻¹) (23/60) (5/2) (0) 60 23 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick ((1/2 : ℂ) * zeta 24 ^ (-5 : ℤ)) (43/60) (5/2) (0) 60 43 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).add (typeN_brick ((1/2 : ℂ) * zeta 24 ^ (5 : ℤ)) (53/60) (5/2) (0) 60 53 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case sevF0 =>
    refine typeN_of_bricks _ ((typeN_brick (zeta 84 ^ (-13 : ℤ)) (13/42) (-(1/2)) (0) 21 13 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick (zeta 84) (41/42) (-(1/2)) (0) 21 41 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case sevF2 =>
    refine typeN_of_bricks _ ((typeN_brick (zeta 84 ^ (29 : ℤ)) (11/42) (-(5/2)) (0) 21 11 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick (zeta 84 ^ (-41 : ℤ)) (25/42) (-(5/2)) (0) 21 25 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf
  case sevF1 =>
    refine typeN_of_bricks _ ((typeN_brick (zeta 28 ^ (5 : ℤ)) (23/42) (-(3/2)) (0) 21 23 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).add (typeN_brick (zeta 28 ^ (-9 : ℤ)) (37/42) (-(3/2)) (0) 21 37 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (fun τ ↦ ?_)
    simp only [nonholBricks]; push_cast; ring_nf



end TypeN721

/-- **Lemma 7.7.21** (`p6:lem:NMtypeN`). For every `M : TwentyFn`, `N_M = ĥ_M - h_M` is of
type `(N)`. -/
theorem nonholPart_typeN (M : TwentyFn) :
    IsTypeN (nonholPart M) := by
  exact nonholPart_typeN' M

/-! ### Proof of row 7.7.22 (`p6:prop:levels`) -/

section Lv722

open MockTheta.BaileyChain (qPochhammer)
open MockTheta.ThirdOrder (thirdOrder thirdOrderTerm)


namespace SeriesNeConst

/-- Real finite `q`-Pochhammer symbol. -/
private def rP (a b : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1 - a * b ^ k)

private lemma rP_cast (a b : ℝ) (n : ℕ) : ((rP a b n : ℝ) : ℂ) = qPochhammer (a : ℂ) (b : ℂ) n := by
  simp [rP, qPochhammer]

private lemma rP_pos {a b : ℝ} (ha : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) : 0 < rP a b n := by
  unfold rP
  apply Finset.prod_pos
  intro k _
  have h1 : b ^ k ≤ 1 := pow_le_one₀ hb0 hb1
  have h0 : 0 ≤ b ^ k := pow_nonneg hb0 k
  rcases le_or_gt 0 a with h | h
  · nlinarith
  · nlinarith

private lemma key (a : ℕ → ℂ → ℂ) (ha : a ∈ allTwentyTerms) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (r : ℕ → ℝ) (hr : ∀ n, a n (x : ℂ) = (r n : ℂ)) (hr0 : ∀ n, 0 < r n)
    (N : ℕ) (c : ℝ) (hc : c < ∑ n ∈ Finset.range N, r n) :
    ∑' n, a n (x : ℂ) ≠ (c : ℂ) := by
  have hx : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hs := (all_converge.1 a ha).1 _ hx
  have hsr : Summable r := by
    refine hs.congr fun n ↦ ?_
    rw [hr n, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 n)]
  have heq : ∑' n, a n (x : ℂ) = ((∑' n, r n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr hr
  rw [heq]
  intro h
  have h' : ∑' n, r n = c := by exact_mod_cast h
  have := hsr.sum_le_tsum (Finset.range N) (fun n _ ↦ (hr0 n).le)
  linarith

end SeriesNeConst

open SeriesNeConst

private theorem series_ne_const (M : TwentyFn) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ M.series (x : ℂ) ≠ M.constShift := by
  refine ⟨3 / 4, by norm_num, by norm_num, ?_⟩
  set x : ℝ := 3 / 4 with hxdef
  have hx0 : (0 : ℝ) < x := by norm_num [hxdef]
  have hx1 : x < 1 := by norm_num [hxdef]
  have hpow : ∀ k : ℕ, 0 < x ^ k := fun k ↦ pow_pos hx0 k
  have hpowle : ∀ k : ℕ, x ^ k ≤ 1 := fun k ↦ pow_le_one₀ hx0.le hx1.le
  have hpowlt : ∀ k : ℕ, k ≠ 0 → x ^ k < 1 := fun k hk ↦ pow_lt_one₀ hx0.le hx1 hk
  have hnx : -x < 1 := by linarith
  have hnx2 : -x ^ 2 < 1 := by linarith [hpow 2]
  have hnx3 : -x ^ 3 < 1 := by linarith [hpow 3]
  cases M with
  | f =>
    refine key (fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q) q n ^ 2) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) / rP (-x) x n ^ 2) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | phi =>
    refine key (fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) / rP (-x ^ 2) (x ^ 2) n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx2 (hpow 2).le (hpowle 2) n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | psi =>
    refine key (fun n q ↦ q ^ ((n + 1) ^ 2) / qPochhammer q (q ^ 2) (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ ((n + 1) ^ 2) / rP x (x ^ 2) (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hx1 (hpow 2).le (hpowle 2) (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | chi =>
    refine key (fun n q ↦ q ^ (n ^ 2) * qPochhammer (-q) q n / qPochhammer (-q ^ 3) (q ^ 3) n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) * rP (-x) x n / rP (-x ^ 3) (x ^ 3) n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; have := rP_pos hnx3 (hpow 3).le (hpowle 3) n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | omega =>
    show thirdOrder .omega (x : ℂ) ≠ 0
    rw [thirdOrder_omega_eq_thirdOmega]
    refine key (fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1) ^ 2) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (2 * n ^ 2 + 2 * n) / rP x (x ^ 2) (n + 1) ^ 2) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hx1 (hpow 2).le (hpowle 2) (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | nu =>
    show thirdOrder .nu (x : ℂ) ≠ 0
    rw [thirdOrder_nu_eq_thirdNu]
    refine key (fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (-q) (q ^ 2) (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2 + n) / rP (-x) (x ^ 2) (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx (hpow 2).le (hpowle 2) (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | rho =>
    show thirdOrder .rho (x : ℂ) ≠ 0
    have hT : thirdOrder .rho (x : ℂ) = ∑' n : ℕ, (x : ℂ) ^ (2 * n ^ 2 + 2 * n) * qPochhammer (x : ℂ) ((x : ℂ) ^ 2) (n + 1) / qPochhammer ((x : ℂ) ^ 3) ((x : ℂ) ^ 6) (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      simp only [thirdOrderTerm]
      rw [show 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n by ring]
    rw [hT]
    refine key (fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) * qPochhammer q (q ^ 2) (n + 1) / qPochhammer (q ^ 3) (q ^ 6) (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (2 * n ^ 2 + 2 * n) * rP x (x ^ 2) (n + 1) / rP (x ^ 3) (x ^ 6) (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hx1 (hpow 2).le (hpowle 2) (n+1); have := rP_pos (hpowlt 3 (by omega)) (hpow 6).le (hpowle 6) (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | f0 =>
    refine key (fun n q ↦ q ^ (n ^ 2) / qPochhammer (-q) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) / rP (-x) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | F0 =>
    show Fifth.F0 (x : ℂ) ≠ ((1 : ℝ) : ℂ)
    refine key (fun n q ↦ q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (2 * n ^ 2) / rP x (x ^ 2) n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hx1 (hpow 2).le (hpowle 2) n; positivity)
      2 1 (by norm_num [Finset.sum_range_succ, rP, hxdef])
  | phi0 =>
    refine key (fun n q ↦ q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) * rP (-x) (x ^ 2) n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx (hpow 2).le (hpowle 2) n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | psi0 =>
    refine key (fun n q ↦ q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ ((n + 1) * (n + 2) / 2) * rP (-x) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | chi0 =>
    show Fifth.chi0 (x : ℂ) ≠ ((2 : ℝ) : ℂ)
    refine key (fun n q ↦ q ^ n / qPochhammer (q ^ (n + 1)) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ n / rP (x ^ (n + 1)) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos (hpowlt (n+1) (by omega)) hx0.le hx1.le n; positivity)
      2 2 (by norm_num [Finset.sum_range_succ, rP, hxdef])
  | f1 =>
    refine key (fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (-q) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2 + n) / rP (-x) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | F1 =>
    refine key (fun n q ↦ q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (2 * n ^ 2 + 2 * n) / rP x (x ^ 2) (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hx1 (hpow 2).le (hpowle 2) (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | phi1 =>
    refine key (fun n q ↦ q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ ((n + 1) ^ 2) * rP (-x) (x ^ 2) n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx (hpow 2).le (hpowle 2) n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | psi1 =>
    refine key (fun n q ↦ q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n * (n + 1) / 2) * rP (-x) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos hnx hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | chi1 =>
    refine key (fun n q ↦ q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ n / rP (x ^ (n + 1)) x (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos (hpowlt (n+1) (by omega)) hx0.le hx1.le (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | sevF0 =>
    refine key (fun n q ↦ q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2) / rP (x ^ (n + 1)) x n) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos (hpowlt (n+1) (by omega)) hx0.le hx1.le n; positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | sevF1 =>
    refine key (fun n q ↦ q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ ((n + 1) ^ 2) / rP (x ^ (n + 1)) x (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos (hpowlt (n+1) (by omega)) hx0.le hx1.le (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])
  | sevF2 =>
    refine key (fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)) (by simp [allTwentyTerms])
      hx0 hx1 (fun n ↦ x ^ (n ^ 2 + n) / rP (x ^ (n + 1)) x (n + 1)) (fun n ↦ by push_cast [rP_cast]; rfl)
      (fun n ↦ by have := rP_pos (hpowlt (n+1) (by omega)) hx0.le hx1.le (n+1); positivity)
      1 0 (by norm_num [Finset.sum_range_one, rP, hxdef])


open Complex Real Filter Topology Set
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP)
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.ThirdOrder (thirdOrder thirdOrderEichler)
open MockTheta.ThirdSeventhVectors.Third (addHalfUHP E_chi E_rho E_b E_nu hHat_f hHat_omega)

private theorem lv_nuTheta_T (K : ℤ) : nuTheta (ModularGroup.T ^ K) = 1 := by
  simp [nuTheta, ModularGroup.coe_T_zpow, MockTheta.FifthOrderVector.Theta.epsD,
    MockTheta.FifthOrderVector.Theta.extJacobiSym]

private theorem lv_law (M : TwentyFn) : ∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
    slashHalf (completion M) γ τ = nuTheta γ * completion M τ := by
  have hP := MockTheta.ThirdSeventhVectors.Third.f_omega_principal
  have hsplit1 : ∀ τ : ℍ, hHat_f τ = ee (-(1 / 24 : ℂ) * (τ : ℂ)) *
      ThirdLocal.thirdF (ee (τ : ℂ)) + (-thirdOrderEichler (τ : ℂ) 0) := fun τ => by
    have := (hP.1 τ).1; rw [thirdOrder_f_eq_thirdF] at this; linear_combination this
  have hsplit2 : ∀ τ : ℍ, hHat_omega τ = ee ((2 / 3 : ℂ) * (τ : ℂ)) *
      ThirdLocal.thirdOmega (ee (τ : ℂ)) + (-(1 / 2 : ℂ) * thirdOrderEichler (2 * (τ : ℂ)) 1) :=
    fun τ => by
      have := (hP.1 τ).2; rw [thirdOrder_omega_eq_thirdOmega] at this; linear_combination this
  have hcr := MockTheta.ThirdSeventhVectors.Third.chi_rho_principal hHat_f _ hHat_omega _ hsplit1 hP.2.1
    hsplit2 hP.2.2
  have hpp := MockTheta.ThirdSeventhVectors.Third.phi_psi_principal hHat_f _ hsplit1 hP.2.1
  have hnu := MockTheta.ThirdSeventhVectors.Third.nu_principal hHat_omega _ hsplit2 hP.2.2
  have h17 := fun M => (MockTheta.ThirdSeventhVectors.allSeventeen_principal M).2
  cases M
  · exact hP.2.1
  · exact fun γ hγ τ => (hpp.2.2 γ hγ τ).1
  · exact fun γ hγ τ => (hpp.2.2 γ hγ τ).2
  · exact fun γ hγ τ => (hcr.2.2 γ hγ τ).1
  · exact h17 .f0
  · exact h17 .f1
  · exact h17 .F0
  · exact h17 .F1
  · exact h17 .phi0
  · exact h17 .phi1
  · exact h17 .psi0
  · exact h17 .psi1
  · exact h17 .chi0
  · exact h17 .chi1
  · exact h17 .sevF0
  · exact h17 .sevF1
  · exact h17 .sevF2
  · exact hP.2.2
  · exact fun γ hγ τ => (hcr.2.2 γ hγ τ).2
  · exact hnu.2

private theorem lv_main (hN : ∀ M : TwentyFn, IsTypeN (nonholPart M))
    (hS : ∀ M : TwentyFn, ∃ x : ℝ, 0 < x ∧ x < 1 ∧ M.series (x : ℂ) ≠ M.constShift)
    (M : TwentyFn) :
    4 ∣ M.levelK ∧
    (∃ z : ℤ, (M.levelK : ℚ) * M.gammaExp = (z : ℚ)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
      completion M (γ • τ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * completion M τ) ∧
    (∀ τ : ℍ,
      completion M ⟨(τ : ℂ) + (M.levelK : ℂ), by simpa using τ.im_pos⟩ = completion M τ) ∧
    ((∀ z : ℤ, M.gammaExp ≠ (z : ℚ)) →
      ∃ τ : ℍ, completion M ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ ≠ completion M τ) := by
  have hlaw : ∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
      completion M (γ • τ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * completion M τ := by
    intro γ hγ τ
    have h := lv_law M γ hγ τ
    unfold slashHalf at h
    have hj : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      rcases him with hc | hc
      · have hre := congrArg Complex.re h0
        simp [hc] at hre
        have hdet := γ.2
        rw [Matrix.det_fin_two] at hdet
        have h1 : γ 1 0 = 0 := by exact_mod_cast hc
        have h2 : γ 1 1 = 0 := by exact_mod_cast hre
        rw [h1, h2] at hdet; simp at hdet
      · exact absurd hc τ.im_pos.ne'
    have hs := MockTheta.LerchSums.sqrtBranch_ne_zero hj
    field_simp at h
    linear_combination h
  refine ⟨by cases M <;> decide, ?_, hlaw, fun τ => ?_, fun hγ => ?_⟩
  · cases M
    · exact ⟨-9, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-36, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-36, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-54, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-1800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨19800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-1800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨127800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-1800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-88200, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-1800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨19800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-1800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨127800, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-441, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨-11025, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨20727, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨288, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨864, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
    · exact ⟨288, by norm_num [TwentyFn.levelK, TwentyFn.gammaExp]⟩
  · have hT : ModularGroup.T ^ (M.levelK : ℤ) ∈ CongruenceSubgroup.Gamma M.levelK := by
      rw [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
      simp
    have h := hlaw _ hT τ
    rw [lv_nuTheta_T] at h
    have hsm : ((ModularGroup.T ^ (M.levelK : ℤ)) • τ : ℍ) =
        ⟨(τ : ℂ) + (M.levelK : ℂ), by simpa using τ.im_pos⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_zpow_smul]
      simp [add_comm]
    rw [hsm] at h
    rw [h, ModularGroup.coe_T_zpow]
    simp [MockTheta.LerchSums.sqrtBranch]
  · by_contra hall
    push Not at hall
    obtain ⟨-, -, hC, hD⟩ := AdmissibleCompletion.nonhol_series
    have hND := hD (nonholPart M) 1 1 1 one_pos one_pos (hN M)
    have hcomp : ∀ τ : ℍ, completionC M (τ : ℂ) = completion M τ := fun τ => by
      unfold completionC; rw [dif_pos τ.coe_im_pos]
    have hhol := (shadow_explicit M).1
    have hsh : ∀ z : ℂ, (((1 : ℚ) : ℂ) * z + ((1 : ℚ) : ℂ)) / ((1 : ℚ) : ℂ) = z + 1 := fun z => by
      push_cast; ring
    have hdiff1 : DifferentiableOn ℂ (fun z ↦ M.holoPart ((((1 : ℚ) : ℂ) * z + ((1 : ℚ) : ℂ)) /
        ((1 : ℚ) : ℂ))) {z : ℂ | 0 < z.im} := by
      simp only [hsh]
      intro z hz
      have hz1 : z + 1 ∈ {z : ℂ | 0 < z.im} := by show 0 < (z + 1).im; simpa using hz
      exact ((hhol.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        hz1)).comp z ((differentiableAt_id).add_const 1)).differentiableWithinAt
    have huniq := (hC _ _ _ _ hdiff1 hhol hND (hN M) (fun τ => by
      simp only [hsh]
      have h1 : M.holoPart ((τ : ℂ) + 1) + nonholPart M ((τ : ℂ) + 1) =
          completionC M ((τ : ℂ) + 1) := by unfold nonholPart; ring
      have h2 : M.holoPart (τ : ℂ) + nonholPart M (τ : ℂ) = completionC M (τ : ℂ) := by
        unfold nonholPart; ring
      rw [h1, h2, hcomp τ]
      have h3 := hcomp ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩
      simp only [UpperHalfPlane.coe_mk] at h3
      rw [h3, hall τ])).1
    -- `h(τ + 1) = e(γ) h(τ)`
    have hee1 : ∀ w : ℂ, ee (w + 1) = ee w := fun w => by
      unfold ee; rw [show 2 * π * I * (w + 1) = 2 * π * I * w + 2 * π * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    have hper : ∀ τ : ℍ, M.holoPart ((τ : ℂ) + 1) =
        ee (M.gammaExp : ℂ) * M.holoPart τ := fun τ => by
      unfold TwentyFn.holoPart
      rw [hee1]
      unfold ee
      rw [show 2 * π * I * ((M.gammaExp : ℂ) * ((τ : ℂ) + 1)) =
        2 * π * I * ((M.gammaExp : ℂ) * (τ : ℂ)) + 2 * π * I * (M.gammaExp : ℂ) by ring,
        Complex.exp_add]
      ring
    have hne : ee (M.gammaExp : ℂ) ≠ 1 := by
      intro h1
      unfold ee at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      apply hγ n
      have : (M.gammaExp : ℂ) = (n : ℂ) := by
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_left_cancel₀ hpi; linear_combination hn
      exact_mod_cast this
    have hzero : ∀ τ : ℍ, M.holoPart τ = 0 := fun τ => by
      have h1 := huniq τ
      simp only [hsh] at h1
      rw [hper τ] at h1
      have : (ee (M.gammaExp : ℂ) - 1) * M.holoPart τ = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    obtain ⟨x, hx0, hx1, hxne⟩ := hS M
    set t : ℝ := -Real.log x / (2 * π) with ht
    have htpos : 0 < t := by
      have := Real.log_neg hx0 hx1
      exact div_pos (by linarith) (by positivity)
    have hτpos : 0 < ((t : ℂ) * I).im := by simpa using htpos
    have hx : ee ((t : ℂ) * I) = (x : ℂ) := by
      unfold ee
      rw [show 2 * π * I * ((t : ℂ) * I) = ((-(2 * π * t) : ℝ) : ℂ) by
        push_cast; linear_combination (2 * (π : ℂ) * (t : ℂ)) * I_sq]
      rw [← Complex.ofReal_exp, ht, show -(2 * π * (-Real.log x / (2 * π))) = Real.log x by
        field_simp, Real.exp_log hx0]
    have h0 := hzero ⟨(t : ℂ) * I, hτpos⟩
    simp only [UpperHalfPlane.coe_mk, TwentyFn.holoPart, hx] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · unfold ee at h; exact Complex.exp_ne_zero _ h
    · exact hxne (sub_eq_zero.1 h)


end Lv722

/-- **Proposition 7.7.22** (`p6:prop:levels`). For every `M : TwentyFn`, `4 ∣ K_M`, `K_M γ ∈ ℤ`,
`ĥ_M` transforms with `ν_θ` on `Γ(K_M)`, is `K_M`-periodic, and is not `1`-periodic when
`γ ∉ ℤ`. -/
theorem completion_level (M : TwentyFn) :
    4 ∣ M.levelK ∧
    (∃ z : ℤ, (M.levelK : ℚ) * M.gammaExp = (z : ℚ)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
      completion M (γ • τ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * completion M τ) ∧
    (∀ τ : ℍ,
      completion M ⟨(τ : ℂ) + (M.levelK : ℂ), by simpa using τ.im_pos⟩ = completion M τ) ∧
    ((∀ z : ℤ, M.gammaExp ≠ (z : ℚ)) →
      ∃ τ : ℍ, completion M ⟨(τ : ℂ) + 1, by simpa using τ.im_pos⟩ ≠ completion M τ) := by
  exact lv_main nonholPart_typeN series_ne_const M

namespace Theta

/-- **Lemma 7.7.24** (`p6:lem:symbolL`). If `L = 2^x L'` (`L ≥ 1`, `Odd L'`) and `d ≡ 1 (mod 8)`
and `d ≡ 1 (mod L')`, then the extended Jacobi symbol `(L / d) = 1`. -/
theorem extSymbol_eq_one {L x L' : ℕ} (hL : 0 < L) (hL' : Odd L') (hfac : L = 2 ^ x * L')
    {d : ℤ} (hd8 : d ≡ 1 [ZMOD 8]) (hdL' : d ≡ 1 [ZMOD (L' : ℤ)]) :
    extJacobiSym (L : ℤ) d = 1 := by
  unfold extJacobiSym
  rw [if_neg (by omega)]
  have hfacZ : (L : ℤ) = (2 : ℤ) ^ x * (L' : ℤ) := by exact_mod_cast hfac
  rw [hfacZ, jacobiSym.mul_left]
  have hmod8 : d % 8 = 1 := by simpa [Int.ModEq] using hd8
  have hd_odd : Odd d.natAbs := by
    rw [Nat.odd_iff]
    rcases Int.natAbs_eq d with h | h <;> omega
  have h2 : jacobiSym 2 d.natAbs = 1 := by
    rw [jacobiSym.at_two hd_odd, ← Int.cast_natCast, ZMod.χ₈_int_eq_if_mod_eight]
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : ℤ) % 8 = 1 := by omega
      split_ifs <;> omega
    · have : (d.natAbs : ℤ) % 8 = 7 := by omega
      split_ifs <;> omega
  have h2pow : ∀ y : ℕ, jacobiSym ((2 : ℤ) ^ y) d.natAbs = 1 := fun y ↦ by
    induction y with
    | zero => simp
    | succ k ih => rw [pow_succ, jacobiSym.mul_left, ih, h2, mul_one]
  have hL'sym : jacobiSym (L' : ℤ) d.natAbs = 1 := by
    have hrec := jacobiSym.quadratic_reciprocity hL' hd_odd
    rcases le_or_gt 0 d with hd0 | hd0
    · have hnat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd0
      have hdiv2 : Even (d.natAbs / 2) := by rw [Nat.even_iff]; omega
      have hsign : (-1 : ℤ) ^ (L' / 2 * (d.natAbs / 2)) = 1 :=
        (hdiv2.mul_left (L' / 2)).neg_one_pow
      rw [hrec, hsign, one_mul, hnat, jacobiSym.mod_left]
      have hmodL' : d % (L' : ℤ) = (1 : ℤ) % (L' : ℤ) := hdL'
      rw [hmodL', ← jacobiSym.mod_left 1 L', jacobiSym.one_left]
    · have hnat : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hd0)
      have hdiv2 : Odd (d.natAbs / 2) := by rw [Nat.odd_iff]; omega
      have hsign : (-1 : ℤ) ^ (L' / 2 * (d.natAbs / 2)) = (-1 : ℤ) ^ (L' / 2) := by
        obtain ⟨k, hk⟩ := hdiv2
        rw [hk, mul_add, mul_one, pow_add, show L' / 2 * (2 * k) = 2 * (L' / 2 * k) by ring,
          pow_mul]
        norm_num
      rw [hrec, hsign, hnat]
      have hmodL' : (-d) % (L' : ℤ) = (-1 : ℤ) % (L' : ℤ) := hdL'.neg
      rw [jacobiSym.mod_left, hmodL', ← jacobiSym.mod_left (-1) L',
        jacobiSym.at_neg_one hL', ← Int.cast_natCast, ZMod.χ₄_int_eq_if_mod_four]
      have hL'4 : L' % 4 = 1 ∨ L' % 4 = 3 := by
        obtain ⟨t, ht⟩ := hL'; omega
      rcases hL'4 with h1 | h3
      · have hev : Even (L' / 2) := by rw [Nat.even_iff]; omega
        rw [hev.neg_one_pow]; split_ifs <;> omega
      · have hodd : Odd (L' / 2) := by rw [Nat.odd_iff]; omega
        rw [hodd.neg_one_pow]; split_ifs <;> omega
  rw [h2pow x, hL'sym, mul_one]

end Theta

/-- **Lemma 7.7.25** (`p6:lem:dilatelaw`). If `4 ∣ L` (`L ≥ 1`), `k2 : ℤ` (`λ = k2 / 2 ∈ ½ ℤ`),
and `F(γ • τ) = ν_θ(γ)^{k2} (√(c τ + d))^{k2} F(τ)` on `Γ(L)`, then `F_L(τ) = F(L τ)` satisfies
the same law on `Γ₁(L²)`. -/
theorem dilate_law_Gamma1 {L : ℕ} (hLpos : 0 < L) (hL4 : 4 ∣ L) (k2 : ℤ) (F : ℍ → ℂ)
    (hF : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
      F (γ • τ) =
        nuTheta γ ^ k2 * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k2 * F τ) :
    let FL : ℍ → ℂ := fun τ ↦ F (scaleUHP L hLpos τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (L ^ 2), ∀ τ : ℍ,
      FL (γ • τ) =
        nuTheta γ ^ k2 * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k2 * FL τ := by
  intro FL γ hγ τ
  have hmem := (CongruenceSubgroup.Gamma1_mem (L ^ 2) γ).mp hγ
  have ha_dvd : ((L ^ 2 : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
  have hd_dvd : ((L ^ 2 : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.1, sub_self]
  have hc_dvd : ((L ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hmem.2.2
  obtain ⟨q_c, hqc⟩ := hc_dvd
  let c' : ℤ := (L : ℤ) * q_c
  have hc_eq : γ 1 0 = (L : ℤ) * c' := by
    dsimp only [c']; push_cast at hqc; linear_combination hqc
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (L : ℤ) * γ 0 1; c', γ 1 1], by
    rw [Matrix.det_fin_two]
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdet + γ 0 1 * hc_eq⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma L := by
    rw [CongruenceSubgroup.Gamma_mem]
    have hLL2 : (L : ℤ) ∣ ((L ^ 2 : ℕ) : ℤ) := by push_cast; exact dvd_pow_self _ (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((γ 0 0 : ℤ) : ZMod L) = 1
      have h0 : (((γ 0 0 - 1 : ℤ) : ZMod L)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hLL2 ha_dvd)
      push_cast at h0
      exact sub_eq_zero.mp h0
    · change (((L : ℤ) * γ 0 1 : ℤ) : ZMod L) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
    · change ((c' : ℤ) : ZMod L) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
    · change ((γ 1 1 : ℤ) : ZMod L) = 1
      have h0 : (((γ 1 1 - 1 : ℤ) : ZMod L)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hLL2 hd_dvd)
      push_cast at h0
      exact sub_eq_zero.mp h0
  have hact : scaleUHP L hLpos (γ • τ) = γ' • scaleUHP L hLpos τ := by
    apply UpperHalfPlane.ext
    change (L : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ' • scaleUHP L hLpos τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change (L : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 0 0 : ℂ) * ((L : ℂ) * (τ : ℂ)) + (((L : ℤ) * γ 0 1 : ℤ) : ℂ)) /
        ((c' : ℂ) * ((L : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ))
    have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
    push_cast
    rw [hcC]; ring
  have hden : (γ' 1 0 : ℂ) * ((scaleUHP L hLpos τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change (c' : ℂ) * ((L : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
    rw [hcC]; ring
  have hnu : nuTheta γ' = nuTheta γ := by
    unfold nuTheta
    have hγ'10 : γ' 1 0 = c' := rfl
    have hγ'11 : γ' 1 1 = γ 1 1 := rfl
    rw [hγ'10, hγ'11]
    congr 1
    norm_cast
    unfold extJacobiSym
    have hsign_iff : c' < 0 ↔ γ 1 0 < 0 := by
      rw [hc_eq]
      have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
      exact ⟨fun h ↦ mul_neg_of_pos_of_neg hL0 h, fun h ↦ (mul_neg_iff.mp h).elim
        (fun ⟨_, hc'⟩ ↦ hc') (fun ⟨hL', _⟩ ↦ by omega)⟩
    have hLsym : jacobiSym (L : ℤ) (γ 1 1).natAbs = 1 := by
      let x : ℕ := L.factorization 2
      let L' : ℕ := L / 2 ^ x
      have h2x_dvd : 2 ^ x ∣ L := Nat.ordProj_dvd L 2
      have hfac : L = 2 ^ x * L' := (Nat.mul_div_cancel' h2x_dvd).symm
      have hL'_odd : Odd L' := by
        rw [Nat.odd_iff]
        by_contra h
        have h2dvd : 2 ∣ L' := Nat.dvd_of_mod_eq_zero (by omega)
        have hpow_dvd : 2 ^ (x + 1) ∣ L := by
          obtain ⟨t, ht⟩ := h2dvd
          exact ⟨t, by rw [hfac, ht, pow_succ]; ring⟩
        have hle : x + 1 ≤ x :=
          Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hLpos.ne' |>.mp hpow_dvd
        omega
      have hd8 : γ 1 1 ≡ 1 [ZMOD 8] := by
        rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
        refine dvd_neg.mpr (dvd_trans ?_ hd_dvd)
        obtain ⟨m, hm⟩ := hL4
        refine ⟨(2 * m ^ 2 : ℕ), ?_⟩
        exact_mod_cast (show L ^ 2 = 8 * (2 * m ^ 2) by rw [hm]; ring)
      have hdL' : γ 1 1 ≡ 1 [ZMOD (L' : ℤ)] := by
        rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
        refine dvd_neg.mpr (dvd_trans ?_ hd_dvd)
        have hL'L : L' ∣ L := ⟨2 ^ x, by rw [hfac, mul_comm]⟩
        exact Int.natCast_dvd_natCast.mpr (dvd_trans hL'L (dvd_pow_self _ (by norm_num)))
      have h1 := Theta.extSymbol_eq_one hLpos hL'_odd hfac hd8 hdL'
      unfold extJacobiSym at h1
      rwa [if_neg (by omega)] at h1
    have hmul : jacobiSym (γ 1 0) (γ 1 1).natAbs = jacobiSym c' (γ 1 1).natAbs := by
      rw [hc_eq, jacobiSym.mul_left, hLsym, one_mul]
    by_cases h : c' < 0 ∧ γ 1 1 < 0
    · rw [if_pos h, if_pos ⟨hsign_iff.mp h.1, h.2⟩, hmul]
    · rw [if_neg h, if_neg (fun h' ↦ h ⟨hsign_iff.mpr h'.1, h'.2⟩), hmul]
  change F (scaleUHP L hLpos (γ • τ)) = _
  rw [hact, hF γ' hγ'_mem (scaleUHP L hLpos τ), hden, hnu]

/-! ### Rows 7.7.27–7.7.31, 7.7.33: Radial growth, dilation bridge, cutters, principal parts -/

/-- **Lemma 7.7.27** (`p6:lem:radialgrowth`). Radial growth of `E(τ_t)` as `t → 0⁺` is read off
from its principal part `P(w) = ∑_{ν ∈ E} C(ν) e(ν w)` at `σ = !![h₀, b; k, d] ∈ SL(2, ℤ)`. -/
theorem radial_growth_of_principal_part (Efn : ℍ → ℂ) (k2 : ℤ)
    {h₀ : ℤ} {k : ℕ} (hk : 0 < k) (hcop : Int.gcd h₀ k = 1)
    (σ : SL(2, ℤ)) (hσ0 : σ 0 0 = h₀) (hσ1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (C : ℚ → ℂ) (hE : ∀ ν ∈ E, ν ≤ 0)
    (hrem : ∃ ε y₀ M : ℝ, 0 < ε ∧ 0 < y₀ ∧ 0 < M ∧
      ∀ (t : ℝ) (ht : 0 < t),
        let wt : ℍ := σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht
        y₀ ≤ (wt : ℂ).im →
          ‖slashHalfInt k2 Efn σ wt - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (wt : ℂ))‖ ≤
            M * Real.exp (-ε * (wt : ℂ).im)) :
    let lam : ℝ := (k2 : ℝ) / 2
    let μ : ℚ := maxPoleOrder E C
    (∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      (wt : ℂ) = -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) ∧
      (k : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ))) ∧
    (0 < μ →
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ c : ℝ, c < 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2 →
        ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
          Real.exp (c / t) ≤ ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖) ∧
    (μ = 0 →
      ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-lam)) := by
  classical
  intro lam μ
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have h := σ.2; rw [Matrix.det_fin_two] at h; exact h
  have hinv_entries :
      σ⁻¹ 0 0 = σ 1 1 ∧ σ⁻¹ 0 1 = -σ 0 1 ∧ σ⁻¹ 1 0 = -σ 1 0 ∧ σ⁻¹ 1 1 = σ 0 0 := by
    let A : SL(2, ℤ) := ⟨!![σ 1 1, -σ 0 1; -σ 1 0, σ 0 0], by
      rw [Matrix.det_fin_two]; simp; linear_combination hdet⟩
    have hmul : A * σ = 1 := by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    have h : A = σ⁻¹ := by
      calc A = A * (σ * σ⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = (A * σ) * σ⁻¹ := (mul_assoc _ _ _).symm
        _ = σ⁻¹ := by rw [hmul, one_mul]
    rw [← h]; simp [A]
  -- Step 1: exact formulas for `wt` and `k * wt + d`
  have hwt_eq : ∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      (wt : ℂ) = -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) ∧
      (k : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ)) := by
    intro t ht τt wt
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hwt1 : (wt : ℂ) = -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) := by
      change ((σ⁻¹ • τt : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      rw [hinv_entries.1, hinv_entries.2.1, hinv_entries.2.2.1, hinv_entries.2.2.2, hσ0, hσ1]
      change ((σ 1 1 : ℂ) * ((((h₀ : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) +
          (-(σ 0 1 : ℂ))) /
        ((-(k : ℂ)) * ((((h₀ : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) + (h₀ : ℂ)) = _
      have hdetC : (h₀ : ℂ) * (σ 1 1 : ℂ) - (σ 0 1 : ℂ) * (k : ℂ) = 1 := by
        have h' : h₀ * σ 1 1 - σ 0 1 * (k : ℤ) = 1 := by rw [← hσ0, ← hσ1]; exact hdet
        exact_mod_cast h'
      push_cast
      have hnum : (σ 1 1 : ℂ) * ((h₀ : ℂ) / (k : ℂ) + (t : ℂ) / (2 * (π : ℂ)) * I) + -(σ 0 1 : ℂ) =
          1 / (k : ℂ) + (σ 1 1 : ℂ) * (t : ℂ) / (2 * (π : ℂ)) * I := by
        field_simp [hkC, hpiC]; linear_combination 2 * (π : ℂ) * hdetC
      have hden : -(k : ℂ) * ((h₀ : ℂ) / (k : ℂ) + (t : ℂ) / (2 * (π : ℂ)) * I) + (h₀ : ℂ) =
          -((k : ℂ) * (t : ℂ) / (2 * (π : ℂ)) * I) := by
        field_simp [hkC, hpiC]; ring
      rw [hnum, hden]
      field_simp [hkC, htC, hpiC, I_ne_zero]
      ring_nf; simp [I_sq]
    refine ⟨hwt1, ?_⟩
    rw [hwt1]; push_cast; field_simp [hkC, htC, hpiC]; ring
  -- Helper relating `‖Efn τt‖` and `‖slashHalfInt k2 Efn σ wt‖`
  have hnorm_Efn : ∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      ‖Efn τt‖ = ((2 * π / ((k : ℝ) * t)) ^ lam) * ‖slashHalfInt k2 Efn σ wt‖ := by
    intro t ht τt wt
    have hact : σ • wt = τt := by dsimp only [wt]; rw [smul_inv_smul]
    have hden := (hwt_eq t ht).2
    have hden_eq : (σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ)) := by
      rw [hσ1]; exact hden
    have hden_ne : (σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) ≠ 0 := by
      rw [hden_eq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        I_ne_zero) (mul_ne_zero hkC (by exact_mod_cast ht.ne'))
    have hsq_ne : sqrtBranch ((σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)) ≠ 0 :=
      fun h ↦ hden_ne (by rw [← MockTheta.LerchSums.sqrtBranch_sq ((σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)), h]; ring)
    have hE : Efn τt = sqrtBranch ((σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)) ^ k2 *
        slashHalfInt k2 Efn σ wt := by
      unfold slashHalfInt
      rw [hact, ← mul_assoc, ← zpow_add₀ hsq_ne, add_neg_cancel, zpow_zero, one_mul]
    rw [hE, norm_mul, norm_zpow]
    congr 1
    have hsq_norm : ‖sqrtBranch ((σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ))‖ =
        Real.sqrt ‖(σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)‖ := by
      have h1 : ‖sqrtBranch ((σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ))‖ ^ 2 =
          ‖(σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)‖ := by
        rw [← norm_pow, MockTheta.LerchSums.sqrtBranch_sq]
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    have hden_norm : ‖(σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ)‖ = 2 * π / ((k : ℝ) * t) := by
      rw [hden_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [hsq_norm, hden_norm, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [lam]; ring
  -- Im(wt) = 2π / (k² t)
  have hwt_im : ∀ (t : ℝ) (ht : 0 < t),
      ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ).im = 2 * π / ((k : ℝ) ^ 2 * t) := by
    intro t ht
    rw [(hwt_eq t ht).1]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hrat : ((σ 1 1 : ℂ) / (k : ℂ)).im = 0 := by
      rw [show (σ 1 1 : ℂ) / (k : ℂ) = (((σ 1 1 : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    rw [hrat, neg_zero, zero_add]
  -- Norm of `ee (ν * wt)`
  have hee_norm : ∀ (ν : ℚ) (t : ℝ) (ht : 0 < t),
      ‖ee ((ν : ℂ) * ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ))‖ =
        Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := by
    intro ν t ht
    unfold ee
    rw [Complex.norm_exp]
    congr 1
    have hνc : ((ν : ℂ) : ℂ) = ((ν : ℝ) : ℂ) := by norm_cast
    rw [hνc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    rw [hwt_im t ht]; ring
  -- `2π / (k² t) → ∞` as `t → 0⁺`
  have him_tend : Tendsto (fun t : ℝ ↦ 2 * π / ((k : ℝ) ^ 2 * t)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun t : ℝ ↦ (2 * π / (k : ℝ) ^ 2) * t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by positivity) h1
    refine h2.congr fun t ↦ by ring
  obtain ⟨ε, y₀, M, hε, hy₀, hM, hrem_bd⟩ := hrem
  -- Helpers for `μ = maxPoleOrder E C` avoiding DecidablePred instance mismatch
  have hmax_le : ∀ ν ∈ E, C ν ≠ 0 → -ν ≤ μ := fun ν hνE hCν ↦ by
    dsimp only [μ, maxPoleOrder]
    letI : DecidablePred (fun ν : ℚ ↦ C ν ≠ 0) := Classical.decPred _
    exact Finset.le_max' _ (-ν) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hνE, hCν⟩)))
  have hmax_mem : 0 < μ → -μ ∈ E ∧ C (-μ) ≠ 0 := fun hμ_pos ↦ by
    letI : DecidablePred (fun ν : ℚ ↦ C ν ≠ 0) := Classical.decPred _
    have hmem : μ ∈ insert (0 : ℚ) ((E.filter (fun ν ↦ C ν ≠ 0)).image (fun ν ↦ -ν)) := by
      dsimp only [μ, maxPoleOrder]; exact Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hmem with h0 | hS
    · linarith
    · obtain ⟨ν, hν, hνeq⟩ := Finset.mem_image.mp hS
      have hν_eq : ν = -μ := by linarith
      subst hν_eq
      exact Finset.mem_filter.mp hν
  refine ⟨hwt_eq, ?_, ?_⟩
  · -- Case `0 < μ`
    intro hμ_pos
    have hnegμ_mem : -μ ∈ E ∧ C (-μ) ≠ 0 := hmax_mem hμ_pos
    have hCμ_pos : 0 < ‖C (-μ)‖ := norm_pos_iff.mpr hnegμ_mem.2
    -- Every other `ν ∈ E.erase (-μ)` with `C ν ≠ 0` has `ν + μ > 0`
    have hother_pos : ∀ ν ∈ E.erase (-μ), C ν ≠ 0 → 0 < (ν : ℝ) + (μ : ℝ) := by
      intro ν hν hCν
      have hνE : ν ∈ E := Finset.mem_of_mem_erase hν
      have hν_ne : ν ≠ -μ := Finset.ne_of_mem_erase hν
      have hle : -ν ≤ μ := hmax_le ν hνE hCν
      have hlt : -ν < μ := lt_of_le_of_ne hle (fun h ↦ hν_ne (by linarith))
      have hltR : -(ν : ℝ) < (μ : ℝ) := by exact_mod_cast hlt
      linarith
    -- Ratio tends to 1
    have hratio_tend : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      -- Bound `|ratio - 1| ≤ err(t)` where `err(t) → 0`
      let err : ℝ → ℝ := fun t ↦
        (∑ ν ∈ E.erase (-μ), (‖C ν‖ / ‖C (-μ)‖) *
            Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t))) +
        (M / ‖C (-μ)‖) *
          Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t)))
      have herr_tend : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsum_tend : Tendsto (fun t : ℝ ↦
            ∑ ν ∈ E.erase (-μ), (‖C ν‖ / ‖C (-μ)‖) *
              Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hterm : ∀ ν ∈ E.erase (-μ), Tendsto (fun t : ℝ ↦
              (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            intro ν hν
            by_cases hCν : C ν = 0
            · simp [hCν]
            · have hpos := hother_pos ν hν hCν
              have harg : Tendsto (fun t : ℝ ↦ -(2 * π * ((ν : ℝ) + (μ : ℝ))) *
                  (2 * π / ((k : ℝ) ^ 2 * t))) (𝓝[>] (0 : ℝ)) atBot :=
                Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) him_tend
              have hexp : Tendsto (fun t : ℝ ↦
                  Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
                  (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                convert Real.tendsto_exp_atBot.comp harg using 1
                ext t; simp only [Function.comp_apply]; congr 1; ring
              simpa using hexp.const_mul (‖C ν‖ / ‖C (-μ)‖)
          suffices ∀ T : Finset ℚ, (∀ ν ∈ T, Tendsto (fun t : ℝ ↦
              (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
              (𝓝[>] (0 : ℝ)) (𝓝 0)) →
              Tendsto (fun t : ℝ ↦ ∑ ν ∈ T, (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
                (𝓝[>] (0 : ℝ)) (𝓝 0) from this (E.erase (-μ)) hterm
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simpa [Finset.sum_insert ha] using (hT a (Finset.mem_insert_self a s)).add
              (ih fun ν hν ↦ hT ν (Finset.mem_insert_of_mem hν))
        have hrem_tend : Tendsto (fun t : ℝ ↦ (M / ‖C (-μ)‖) *
            Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t))))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hμR : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ_pos
          have harg : Tendsto (fun t : ℝ ↦ -(ε + 2 * π * (μ : ℝ)) *
              (2 * π / ((k : ℝ) ^ 2 * t))) (𝓝[>] (0 : ℝ)) atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) him_tend
          simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (M / ‖C (-μ)‖)
        simpa [err] using hsum_tend.add hrem_tend
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      have hev1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), err t < η :=
        herr_tend.eventually (gt_mem_nhds hη)
      have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), y₀ ≤ 2 * π / ((k : ℝ) ^ 2 * t) :=
        him_tend.eventually (Filter.eventually_ge_atTop y₀)
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t (ht : 0 < t) herr_lt hy_ge
      rw [Real.dist_eq, dif_pos ht, hnorm_Efn t ht]
      let D : ℝ := ‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))
      have hD_pos : 0 < D := mul_pos hCμ_pos (Real.exp_pos _)
      have hpow_pos : 0 < (2 * π / ((k : ℝ) * t)) ^ lam := Real.rpow_pos_of_pos (by positivity) lam
      have hsimp : (2 * π / ((k : ℝ) * t)) ^ lam *
            ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
            (‖C (-μ)‖ * (2 * π / ((k : ℝ) * t)) ^ lam *
              Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) =
          ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ / D := by
        dsimp only [D]; field_simp [hpow_pos.ne', hCμ_pos.ne', (Real.exp_pos _).ne']
      rw [hsimp]
      let wt : ℍ := σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      have hlead_norm : ‖C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ = D := by
        rw [norm_mul, hee_norm (-μ) t ht]; dsimp only [D]; push_cast; congr 2; ring
      have hdiff_le : |‖slashHalfInt k2 Efn σ wt‖ - D| ≤
          ‖slashHalfInt k2 Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ := by
        rw [← hlead_norm]; exact abs_norm_sub_norm_le _ _
      have hsplit_err : slashHalfInt k2 Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ)) =
          (slashHalfInt k2 Efn σ wt - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (wt : ℂ))) +
          ∑ ν ∈ E.erase (-μ), C ν * ee ((ν : ℂ) * (wt : ℂ)) := by
        rw [← Finset.add_sum_erase _ _ hnegμ_mem.1]; ring
      have hbd_rem : ‖slashHalfInt k2 Efn σ wt - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (wt : ℂ))‖ ≤
          M * Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) := by
        rw [← hwt_im t ht]
        exact hrem_bd t ht (by rwa [hwt_im t ht])
      have hbd_sum : ‖∑ ν ∈ E.erase (-μ), C ν * ee ((ν : ℂ) * (wt : ℂ))‖ ≤
          ∑ ν ∈ E.erase (-μ), ‖C ν‖ * Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := by
        calc ‖∑ ν ∈ E.erase (-μ), C ν * ee ((ν : ℂ) * (wt : ℂ))‖
            ≤ ∑ ν ∈ E.erase (-μ), ‖C ν * ee ((ν : ℂ) * (wt : ℂ))‖ := norm_sum_le _ _
          _ = ∑ ν ∈ E.erase (-μ), ‖C ν‖ * Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := by
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              rw [norm_mul, hee_norm ν t ht]
      have hdiv_le : |‖slashHalfInt k2 Efn σ wt‖ / D - 1| ≤ err t := by
        rw [show ‖slashHalfInt k2 Efn σ wt‖ / D - 1 = (‖slashHalfInt k2 Efn σ wt‖ - D) / D by
          field_simp [hD_pos.ne'], abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
        have htot : ‖slashHalfInt k2 Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ ≤
            M * Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) +
            ∑ ν ∈ E.erase (-μ), ‖C ν‖ * Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := by
          rw [hsplit_err]; exact le_trans (norm_add_le _ _) (add_le_add hbd_rem hbd_sum)
        refine le_trans (le_trans hdiff_le htot) ?_
        dsimp only [err, D]
        rw [add_mul, Finset.sum_mul, add_comm (∑ _ ∈ _, _)]
        apply le_of_eq
        congr 1
        · rw [show (M / ‖C (-μ)‖) *
              Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t))) *
              (‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) =
              M * (Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t))) *
                Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) by
            field_simp [hCμ_pos.ne']]
          rw [← Real.exp_add]; congr 2; ring
        · refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [show (‖C ν‖ / ‖C (-μ)‖) *
              Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)) *
              (‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) =
              ‖C ν‖ * (Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)) *
                Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) by
            field_simp [hCμ_pos.ne']]
          rw [← Real.exp_add]; congr 2; ring
      exact lt_of_le_of_lt hdiv_le herr_lt
    refine ⟨hratio_tend, fun c hc ↦ ?_⟩
    -- Exponential lower bound for any `c < 4π² μ / k²`
    let δ : ℝ := 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2 - c
    have hδ : 0 < δ := sub_pos.mpr hc
    have hev_half : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) < if ht : 0 < t then
          ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
            (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
              Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
        else 0 :=
      hratio_tend.eventually (lt_mem_nhds (by norm_num))
    -- Show `(1/2) * ‖C (-μ)‖ * (2π / (k t)) ^ lam * exp (δ / t) ≥ 1` for small `t > 0`
    let m : ℕ := ⌈max 0 (-lam)⌉₊ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_ge : -lam ≤ ((m - 1 : ℕ) : ℝ) := by
      have : -lam ≤ max 0 (-lam) := le_max_right _ _
      have : max 0 (-lam) ≤ (⌈max 0 (-lam)⌉₊ : ℝ) := Nat.le_ceil _
      have hm1 : m - 1 = ⌈max 0 (-lam)⌉₊ := Nat.succ_sub_one _
      rw [hm1]; linarith
    have hev_dom : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        1 ≤ (1 / 2 : ℝ) * ‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp (δ / t) := by
      let K₀ : ℝ := (1 / 2 : ℝ) * ‖C (-μ)‖ * (2 * π / (k : ℝ)) ^ lam
      have hK₀_pos : 0 < K₀ := mul_pos (mul_pos (by norm_num) hCμ_pos)
        (Real.rpow_pos_of_pos (by positivity) lam)
      let t_cut : ℝ := min 1 (K₀ * (δ / (m : ℝ)) ^ m)
      have ht_cut_pos : 0 < t_cut := lt_min one_pos (by positivity)
      filter_upwards [Ioo_mem_nhdsGT ht_cut_pos] with t ⟨ht, hlt⟩
      have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
      have ht2 : t < K₀ * (δ / (m : ℝ)) ^ m := lt_of_lt_of_le hlt (min_le_right _ _)
      have hu1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
      have hpow_split : (2 * π / ((k : ℝ) * t)) ^ lam = (2 * π / (k : ℝ)) ^ lam * t⁻¹ ^ lam := by
        rw [show 2 * π / ((k : ℝ) * t) = (2 * π / (k : ℝ)) * t⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity)]
      rw [hpow_split, show (1 / 2 : ℝ) * ‖C (-μ)‖ * ((2 * π / (k : ℝ)) ^ lam * t⁻¹ ^ lam) *
          Real.exp (δ / t) = K₀ * (t⁻¹ ^ lam * Real.exp (δ / t)) by dsimp only [K₀]; ring]
      -- `exp (δ / t) ≥ (δ / (m * t)) ^ m`
      have hexp_ge : (δ / ((m : ℝ) * t)) ^ m ≤ Real.exp (δ / t) := by
        have hstep : δ / ((m : ℝ) * t) ≤ Real.exp (δ / ((m : ℝ) * t)) :=
          le_trans (by linarith) (Real.add_one_le_exp (δ / ((m : ℝ) * t)))
        have hpow := pow_le_pow_left₀ (by positivity) hstep m
        rw [← Real.exp_nat_mul] at hpow
        have heq : (m : ℝ) * (δ / ((m : ℝ) * t)) = δ / t := by
          have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
          field_simp [hmR, ht.ne']
        rwa [heq] at hpow
      -- `t⁻¹ ^ (-lam) ≤ t⁻¹ ^ (m - 1)`
      have hpow_le : t⁻¹ ^ (-lam) ≤ t⁻¹ ^ (m - 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hu1 hm_ge
      have hprod : 1 ≤ K₀ * (t⁻¹ ^ lam * (δ / ((m : ℝ) * t)) ^ m) := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        have h1 : (δ / ((m : ℝ) * t)) ^ m = (δ / (m : ℝ)) ^ m * (t⁻¹ ^ (m - 1) * t⁻¹) := by
          rw [show δ / ((m : ℝ) * t) = (δ / (m : ℝ)) * t⁻¹ by ring, mul_pow]
          congr 1
        have h2 : t⁻¹ ^ lam * t⁻¹ ^ (m - 1) ≥ 1 := by
          have hpos_l : 0 < t⁻¹ ^ lam := Real.rpow_pos_of_pos (inv_pos.mpr ht) lam
          have hinv : t⁻¹ ^ lam * t⁻¹ ^ (-lam) = 1 := by
            rw [← Real.rpow_add (inv_pos.mpr ht), add_neg_cancel, Real.rpow_zero]
          nlinarith [mul_le_mul_of_nonneg_left hpow_le hpos_l.le]
        rw [h1]
        have h3 : K₀ * ((δ / (m : ℝ)) ^ m * t⁻¹) ≥ 1 := by
          rw [show K₀ * ((δ / (m : ℝ)) ^ m * t⁻¹) = (K₀ * (δ / (m : ℝ)) ^ m) / t by ring,
            ge_iff_le, one_le_div ht]
          exact le_of_lt ht2
        have h4 : K₀ * (t⁻¹ ^ lam * ((δ / (m : ℝ)) ^ m * (t⁻¹ ^ (m - 1) * t⁻¹))) =
            (K₀ * ((δ / (m : ℝ)) ^ m * t⁻¹)) * (t⁻¹ ^ lam * t⁻¹ ^ (m - 1)) := by ring
        rw [h4]
        nlinarith
      exact le_trans hprod (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg (by positivity) lam)) hK₀_pos.le)
    have hev := (hev_half.and hev_dom).and self_mem_nhdsWithin
    obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨t₀, ht₀, fun t ht hlt ↦ ?_⟩
    have hdist : dist t (0 : ℝ) < t₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact hlt
    obtain ⟨⟨hhalf, hdom⟩, _⟩ := hball hdist ht
    rw [dif_pos ht] at hhalf
    have hden_pos : 0 < ‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
        Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) :=
      mul_pos (mul_pos hCμ_pos (Real.rpow_pos_of_pos (by positivity) lam)) (Real.exp_pos _)
    have hge1 : (1 / 2 : ℝ) * (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
        Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) ≤
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ :=
      le_of_lt ((lt_div_iff₀ hden_pos).mp hhalf)
    have hexp_split : Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) =
        Real.exp (δ / t) * Real.exp (c / t) := by
      rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
    rw [hexp_split] at hge1
    have hge2 : Real.exp (c / t) ≤
        ((1 / 2 : ℝ) * ‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp (δ / t)) *
          Real.exp (c / t) := by
      nlinarith [Real.exp_pos (c / t)]
    linarith
  · -- Case `μ = 0`
    intro hμ0
    have hconst_sum : ∀ w : ℍ,
        ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ)) = if (0 : ℚ) ∈ E then C 0 else 0 := by
      intro w
      by_cases h0 : (0 : ℚ) ∈ E
      · rw [if_pos h0, Finset.sum_eq_single (0 : ℚ)]
        · simp [ee]
        · intro ν hνE hν0
          have hCν : C ν = 0 := by
            by_contra hne
            have hle : -ν ≤ μ := hmax_le ν hνE hne
            have hν_le : ν ≤ 0 := hE ν hνE
            rw [hμ0] at hle
            exact hν0 (le_antisymm hν_le (by linarith))
          rw [hCν, zero_mul]
        · intro h; exact absurd h0 h
      · rw [if_neg h0]
        refine Finset.sum_eq_zero fun ν hνE ↦ ?_
        have hν0 : ν ≠ 0 := fun h ↦ h0 (h ▸ hνE)
        have hCν : C ν = 0 := by
          by_contra hne
          have hle : -ν ≤ μ := hmax_le ν hνE hne
          have hν_le : ν ≤ 0 := hE ν hνE
          rw [hμ0] at hle
          exact hν0 (le_antisymm hν_le (by linarith))
        rw [hCν, zero_mul]
    let C₀ : ℂ := if (0 : ℚ) ∈ E then C 0 else 0
    let t₀ : ℝ := 2 * π / ((k : ℝ) ^ 2 * y₀)
    have ht₀ : 0 < t₀ := by positivity
    refine ⟨(‖C₀‖ + M) * (2 * π / (k : ℝ)) ^ lam, t₀, ht₀, fun t ht hlt ↦ ?_⟩
    have hy_ge : y₀ ≤ ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ).im := by
      rw [hwt_im t ht]
      have h1 : (k : ℝ) ^ 2 * y₀ * t < 2 * π := by
        have := (lt_div_iff₀ (show (0 : ℝ) < (k : ℝ) ^ 2 * y₀ by positivity)).mp hlt
        linarith
      exact le_of_lt ((lt_div_iff₀ (by positivity)).mpr (by linarith))
    have hrem_t := hrem_bd t ht hy_ge
    rw [hconst_sum] at hrem_t
    have hexp1 : Real.exp (-ε * ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ).im) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht).im_pos
      nlinarith
    have hslash_le : ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ ≤
        ‖C₀‖ + M := by
      have htri : ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ ≤
          ‖C₀‖ + ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht) - C₀‖ := by
        have := norm_add_le C₀ (slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht) - C₀)
        simpa using this
      nlinarith
    rw [hnorm_Efn t ht]
    have hpow_split : (2 * π / ((k : ℝ) * t)) ^ lam = (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) := by
      rw [show 2 * π / ((k : ℝ) * t) = (2 * π / (k : ℝ)) * t⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    rw [hpow_split]
    have hpow_pos : 0 ≤ (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) lam) (Real.rpow_nonneg ht.le (-lam))
    calc (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) *
          ‖slashHalfInt k2 Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖
        ≤ (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) * (‖C₀‖ + M) :=
          mul_le_mul_of_nonneg_left hslash_le hpow_pos
      _ = (‖C₀‖ + M) * (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) := by ring

/-! ### Proof of row 7.7.28 (`p6:prop:dilate`) -/

section Dil728


open Complex Real Filter Topology Matrix Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch unaryTheta Rab verticalRayIntegral casimirHalf wirtingerUBar)
open MockTheta.ThirdOrder (xiHalf thirdOrder thirdOrderCompletion thirdOrderEichler)
open MockTheta.SeventhOrder (zeta F7 H7 G7)
open MockTheta.FifthOrder.Fifth (H51 H52 G51 G52)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP extJacobiSym)
open MockTheta.ThirdSeventhVectors.Third (addHalfUHP E_chi E_rho E_b E_nu hHat_f hHat_omega)
open MockTheta.ThirdSeventhVectors.Fifth
  (hHat_f0 hHat_f1 hHat_F0 hHat_F1 hHat_phi0 hHat_phi1 hHat_psi0 hHat_psi1 hHat_chi0 hHat_chi1)


/-- Helper: `sqrtBranch (r * w) = √r * sqrtBranch w` for real `r > 0` and any `w : ℂ`. -/
private lemma dil_sqrtBranch_ofReal_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    sqrtBranch ((r : ℂ) * w) = ((Real.sqrt r : ℝ) : ℂ) * sqrtBranch w := by
  by_cases hw : w = 0
  · simp [hw, sqrtBranch]
  · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [MockTheta.LerchSums.sqrtBranch_eq_exp (mul_ne_zero hrC hw),
      MockTheta.LerchSums.sqrtBranch_eq_exp hw,
      Complex.log_ofReal_mul hr hw, add_div, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
    ring_nf

/-- Helper: integer `2×2` upper-triangular factorization `!![A, B; 0, D] * σ = σ' * !![g, B'; 0, D']`
with `g * D' = A * D`, giving both the `ℍ`-action and automorphy-factor relation for `affineUHP`. -/
private lemma dil_affineUHP_matrix_factor (A D : ℕ) (B : ℤ) (hA : 0 < A) (hD : 0 < D) (σ : SL(2, ℤ)) :
    ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (B' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = A * D ∧
      (∀ w : ℍ, affineUHP A D B hA hD (σ • w) = σ' • affineUHP g D' B' hg hD' w) ∧
      (∀ w : ℍ,
        (σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) + (σ' 1 1 : ℂ) =
          (((D : ℝ) / (D' : ℝ) : ℝ) : ℂ) * ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) := by
  let p : ℤ := (A : ℤ) * σ 0 0 + B * σ 1 0
  let q : ℤ := (D : ℤ) * σ 1 0
  let p2 : ℤ := (A : ℤ) * σ 0 1 + B * σ 1 1
  let q2 : ℤ := (D : ℤ) * σ 1 1
  have hdetσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have h := σ.2; rw [Matrix.det_fin_two] at h; exact h
  have hdetM : p * q2 - p2 * q = (A : ℤ) * (D : ℤ) := by
    dsimp only [p, q, p2, q2]
    linear_combination (A : ℤ) * (D : ℤ) * hdetσ
  let g : ℕ := Int.gcd p q
  have hg : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hp0 : p = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
    have hq0 : q = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
    rw [hp0, hq0] at hdetM
    have hAD : (0 : ℤ) < (A : ℤ) * (D : ℤ) := by positivity
    linarith
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hgq : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  let p' : ℤ := p / (g : ℤ)
  let q' : ℤ := q / (g : ℤ)
  have hp_eq : (g : ℤ) * p' = p := Int.mul_ediv_cancel' hgp
  have hq_eq : (g : ℤ) * q' = q := Int.mul_ediv_cancel' hgq
  let s : ℤ := Int.gcdA p q
  let r : ℤ := -Int.gcdB p q
  have hbez : p' * s - q' * r = 1 := by
    have h1 : (g : ℤ) = p * s + q * (-r) := by
      dsimp only [g, s, r]
      simpa [neg_neg] using Int.gcd_eq_gcd_ab p q
    have h2 : (g : ℤ) * (p' * s - q' * r) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (p' * s - q' * r)
          = ((g : ℤ) * p') * s + ((g : ℤ) * q') * (-r) := by ring
        _ = p * s + q * (-r) := by rw [hp_eq, hq_eq]
        _ = (g : ℤ) := h1.symm
        _ = (g : ℤ) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg.ne') h2
  let σ' : SL(2, ℤ) := ⟨!![p', r; q', s], by rw [Matrix.det_fin_two_of]; linarith [hbez]⟩
  let B' : ℤ := s * p2 - r * q2
  let D'Z : ℤ := -q' * p2 + p' * q2
  have hgD'Z : (g : ℤ) * D'Z = (A : ℤ) * (D : ℤ) := by
    dsimp only [D'Z]
    calc (g : ℤ) * (-q' * p2 + p' * q2)
        = ((g : ℤ) * p') * q2 - p2 * ((g : ℤ) * q') := by ring
      _ = p * q2 - p2 * q := by rw [hp_eq, hq_eq]
      _ = (A : ℤ) * (D : ℤ) := hdetM
  have hD'Z_pos : 0 < D'Z := by
    have hAD : (0 : ℤ) < (A : ℤ) * (D : ℤ) := by positivity
    have hgZ : (0 : ℤ) < (g : ℤ) := by positivity
    nlinarith
  let D' : ℕ := D'Z.toNat
  have hD'_cast : (D' : ℤ) = D'Z := Int.toNat_of_nonneg hD'Z_pos.le
  have hD' : 0 < D' := by omega
  have hgD' : g * D' = A * D := by
    have : ((g * D' : ℕ) : ℤ) = ((A * D : ℕ) : ℤ) := by
      push_cast; rw [hD'_cast, hgD'Z]
    exact_mod_cast this
  have htop2 : p' * B' + r * (D' : ℤ) = p2 := by
    rw [hD'_cast]; dsimp only [B', D'Z]; linear_combination p2 * hbez
  have hbot2 : q' * B' + s * (D' : ℤ) = q2 := by
    rw [hD'_cast]; dsimp only [B', D'Z]; linear_combination q2 * hbez
  refine ⟨σ', g, D', B', hg, hD', hgD', fun w ↦ ?_, fun w ↦ ?_⟩
  · apply UpperHalfPlane.ext
    have hj_ne : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ w
    have hj'_ne : (σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) + (σ' 1 1 : ℂ) ≠ 0 :=
      MockTheta.LerchSums.j_ne_zero σ' (affineUHP g D' B' hg hD' w)
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    change ((A : ℂ) * ((σ • w : ℍ) : ℂ) + (B : ℂ)) / (D : ℂ) =
      ((σ' • affineUHP g D' B' hg hD' w : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((A : ℂ) * (((σ 0 0 : ℂ) * (w : ℂ) + (σ 0 1 : ℂ)) /
        ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) + (B : ℂ)) / (D : ℂ) =
      ((p' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (r : ℂ)) /
        ((q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ))
    have hq_den : (q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ) ≠ 0 := by
      simpa [σ', affineUHP] using hj'_ne
    have hp_eqC : (g : ℂ) * (p' : ℂ) = (p : ℂ) := by exact_mod_cast hp_eq
    have hq_eqC : (g : ℂ) * (q' : ℂ) = (q : ℂ) := by exact_mod_cast hq_eq
    have htop2C : (p' : ℂ) * (B' : ℂ) + (r : ℂ) * (D' : ℂ) = (p2 : ℂ) := by exact_mod_cast htop2
    have hbot2C : (q' : ℂ) * (B' : ℂ) + (s : ℂ) * (D' : ℂ) = (q2 : ℂ) := by exact_mod_cast hbot2
    have hpC : (p : ℂ) = (A : ℂ) * (σ 0 0 : ℂ) + (B : ℂ) * (σ 1 0 : ℂ) := by
      dsimp only [p]; push_cast; ring
    have hqC : (q : ℂ) = (D : ℂ) * (σ 1 0 : ℂ) := by dsimp only [q]; push_cast; ring
    have hp2C : (p2 : ℂ) = (A : ℂ) * (σ 0 1 : ℂ) + (B : ℂ) * (σ 1 1 : ℂ) := by
      dsimp only [p2]; push_cast; ring
    have hq2C : (q2 : ℂ) = (D : ℂ) * (σ 1 1 : ℂ) := by dsimp only [q2]; push_cast; ring
    have hnum_eq : (p' : ℂ) * ((g : ℂ) * (w : ℂ) + (B' : ℂ)) + (r : ℂ) * (D' : ℂ) =
        (p : ℂ) * (w : ℂ) + (p2 : ℂ) := by
      linear_combination (w : ℂ) * hp_eqC + htop2C
    have hden_eq : (q' : ℂ) * ((g : ℂ) * (w : ℂ) + (B' : ℂ)) + (s : ℂ) * (D' : ℂ) =
        (q : ℂ) * (w : ℂ) + (q2 : ℂ) := by
      linear_combination (w : ℂ) * hq_eqC + hbot2C
    have hden_ne : (q : ℂ) * (w : ℂ) + (q2 : ℂ) ≠ 0 := by
      rw [hqC, hq2C, mul_assoc, ← mul_add]; exact mul_ne_zero hD_ne hj_ne
    have hrhs : ((p' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (r : ℂ)) /
        ((q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ)) =
        ((p : ℂ) * (w : ℂ) + (p2 : ℂ)) / ((q : ℂ) * (w : ℂ) + (q2 : ℂ)) := by
      rw [div_eq_div_iff hq_den hden_ne]
      field_simp [hD'_ne]
      linear_combination ((q : ℂ) * (w : ℂ) + (q2 : ℂ)) * hnum_eq -
        ((p : ℂ) * (w : ℂ) + (p2 : ℂ)) * hden_eq
    rw [hrhs]
    have hden_ne' : (D : ℂ) * (σ 1 0 : ℂ) * (w : ℂ) + (D : ℂ) * (σ 1 1 : ℂ) ≠ 0 := by
      rw [mul_assoc, ← mul_add]; exact mul_ne_zero hD_ne hj_ne
    rw [hpC, hp2C, hqC, hq2C, div_eq_div_iff hD_ne hden_ne']
    have hj_ne' : (w : ℂ) * (σ 1 0 : ℂ) + (σ 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
    field_simp [hj_ne, hj_ne']
    ring
  · have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    have hq_eqC : (g : ℂ) * (q' : ℂ) = (q : ℂ) := by exact_mod_cast hq_eq
    have hbot2C : (q' : ℂ) * (B' : ℂ) + (s : ℂ) * (D' : ℂ) = (q2 : ℂ) := by exact_mod_cast hbot2
    have hqC : (q : ℂ) = (D : ℂ) * (σ 1 0 : ℂ) := by dsimp only [q]; push_cast; ring
    have hq2C : (q2 : ℂ) = (D : ℂ) * (σ 1 1 : ℂ) := by dsimp only [q2]; push_cast; ring
    change (q' : ℂ) * (((g : ℂ) * (w : ℂ) + (B' : ℂ)) / (D' : ℂ)) + (s : ℂ) =
      (((D : ℝ) / (D' : ℝ) : ℝ) : ℂ) * ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))
    push_cast
    field_simp [hD'_ne]
    linear_combination (w : ℂ) * hq_eqC + hbot2C + (w : ℂ) * hqC + hq2C

private theorem dilate_cusp_slash {L : ℕ} (hLpos : 0 < L) (ϱ : SL(2, ℤ)) :
    ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      ∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * slashHalf u σ' (affineUHP g D' b'' hg hD' w) := by
  obtain ⟨σ', g, D', B', hg, hD', hgD', hact, hj⟩ :=
    dil_affineUHP_matrix_factor L 1 0 hLpos one_pos ϱ
  refine ⟨σ', g, D', B', hg, hD', by simpa using hgD', fun u w ↦ ?_⟩
  have hsc : ∀ τ : ℍ, scaleUHP L hLpos τ = affineUHP L 1 0 hLpos one_pos τ := fun τ ↦ by
    apply UpperHalfPlane.ext
    change (L : ℂ) * (τ : ℂ) = ((L : ℂ) * (τ : ℂ) + ((0 : ℤ) : ℂ)) / ((1 : ℕ) : ℂ)
    simp
  have hD'R : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
  have hjw : (ϱ 1 0 : ℂ) * (w : ℂ) + (ϱ 1 1 : ℂ) =
      ((D' : ℝ) : ℂ) * ((σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) + (σ' 1 1 : ℂ)) := by
    rw [hj w]
    have hD'_ne : (D' : ℂ) ≠ 0 := by exact_mod_cast hD'R.ne'
    push_cast
    rw [← mul_assoc, mul_one_div_cancel hD'_ne, one_mul]
  have hL : scaleUHP L hLpos (ϱ • w) = σ' • affineUHP g D' B' hg hD' w := by rw [hsc, hact w]
  show (sqrtBranch ((ϱ 1 0 : ℂ) * (w : ℂ) + (ϱ 1 1 : ℂ)))⁻¹ * u (scaleUHP L hLpos (ϱ • w)) =
    ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * ((sqrtBranch ((σ' 1 0 : ℂ) * (affineUHP g D' B' hg hD' w : ℂ) +
      (σ' 1 1 : ℂ)))⁻¹ * u (σ' • affineUHP g D' B' hg hD' w))
  rw [hL, hjw, dil_sqrtBranch_ofReal_mul hD'R, mul_inv, mul_assoc]



open Complex Real Filter Topology Matrix Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch unaryTheta Rab verticalRayIntegral casimirHalf wirtingerUBar)
open MockTheta.ThirdOrder (xiHalf thirdOrder thirdOrderCompletion thirdOrderEichler)
open MockTheta.SeventhOrder (zeta F7 H7 G7)
open MockTheta.FifthOrder.Fifth (H51 H52 G51 G52)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP extJacobiSym)
open MockTheta.ThirdSeventhVectors.Third (addHalfUHP E_chi E_rho E_b E_nu hHat_f hHat_omega)
open MockTheta.ThirdSeventhVectors.Fifth

private lemma dm_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

/-- `ĥ_M` (as `completionC`) is smooth on `ℍ`. -/
private theorem dm_smooth (M : TwentyFn) : ContDiffOn ℝ ∞ (completionC M) {z : ℂ | 0 < z.im} := by
  have hN := (AdmissibleCompletion.nonhol_series.2.1 (nonholPart M) (nonholPart_typeN M)).1
  have hh : ContDiffOn ℝ ∞ M.holoPart {z : ℂ | 0 < z.im} :=
    ((shadow_explicit M).1.contDiffOn dm_open).restrict_scalars ℝ
  have he : completionC M = fun z ↦ M.holoPart z + nonholPart M z := by
    funext z; unfold nonholPart; ring
  rw [he]; exact hh.add hN

/-- `ĥ_M(Lz)` is smooth on `ℍ`. -/
private theorem dm_smoothL (M : TwentyFn) {L : ℕ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (fun z ↦ completionC M ((L : ℂ) * z)) {z : ℂ | 0 < z.im} := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  exact (dm_smooth M).comp ((contDiff_const.mul contDiff_id).contDiffOn)
    (fun z (hz : 0 < z.im) => show 0 < ((L : ℂ) * z).im by simpa using mul_pos hLr hz)

private theorem dm_gamma (M : TwentyFn) {L : ℕ} (hKL : M.levelK ∣ L) :
    ∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ) := by
  obtain ⟨z, hz⟩ := (completion_level M).2.1
  obtain ⟨k, rfl⟩ := hKL
  exact ⟨k * z, by push_cast; rw [mul_comm (M.levelK : ℚ), mul_assoc, hz]⟩

/-- `ξ_{1/2}` of the dilate. -/
private theorem dm_xi (M : TwentyFn) {L : ℕ} (hL : 0 < L) (τ : ℍ) :
    xiHalf (fun z ↦ completionC M ((L : ℂ) * z)) (τ : ℂ) =
      (Real.sqrt L : ℂ) * shadowFn M ((L : ℂ) * (τ : ℂ)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set w : ℍ := scaleUHP L hL τ
  have hw : (w : ℂ) = (L : ℂ) * (τ : ℂ) := rfl
  have hxi := (shadow_explicit M).2.2.2.2 w
  rw [hw] at hxi
  rw [← hxi]
  have hd : DifferentiableAt ℝ (completionC M) ((L : ℂ) * (τ : ℂ)) := by
    have hm : ((L : ℂ) * (τ : ℂ)) ∈ {z : ℂ | 0 < z.im} := by
      show 0 < ((L : ℂ) * (τ : ℂ)).im; simp; exact mul_pos hLr τ.coe_im_pos
    exact ((dm_smooth M).differentiableOn (by simp)).differentiableAt (dm_open.mem_nhds hm)
  have hlin : HasFDerivAt (fun z : ℂ ↦ (L : ℂ) * z) ((L : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      (τ : ℂ) := by
    have := ((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := (τ : ℂ))).const_smul (L : ℝ)
    convert this using 1
    funext z; simp [Complex.real_smul]
  have hcomp := hd.hasFDerivAt.comp (τ : ℂ) hlin
  unfold xiHalf wirtingerUBar
  rw [show (fun z ↦ completionC M ((L : ℂ) * z)) = completionC M ∘ HMul.hMul (L : ℂ) from rfl,
    hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  set Df := fderiv ℝ (completionC M) ((L : ℂ) * (τ : ℂ))
  have hsm : ∀ v : ℂ, Df ((L : ℝ) • v) = (L : ℂ) * Df v := fun v => by
    rw [Df.map_smul, Complex.real_smul]; push_cast; ring
  rw [hsm, hsm]
  have him : ((L : ℂ) * (τ : ℂ)).im = L * (τ : ℂ).im := by simp
  rw [him, Real.sqrt_mul hLr.le]
  generalize Df 1 = A
  generalize Df I = B
  have hs : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = L := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hLr.le]; push_cast; rfl
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_ofNat, Complex.ofReal_mul]
  linear_combination (-(2 * I * (Real.sqrt (τ : ℂ).im : ℂ) *
    ((conj A + -I * conj B) / 2))) * hs

private lemma dm_mob (γ : SL(2, ℤ)) (τ : ℍ) : MockTheta.HarmonicMaass.mob γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [MockTheta.HarmonicMaass.mob, MockTheta.HarmonicMaass.jAut]

private lemma dm_jAut_ne (γ : SL(2, ℤ)) (τ : ℍ) : MockTheta.HarmonicMaass.jAut γ (τ : ℂ) ≠ 0 := by
  intro h0
  unfold MockTheta.HarmonicMaass.jAut at h0
  have him := congrArg Complex.im h0
  simp at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h0
    simp [hc] at hre
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have h1 : γ 1 0 = 0 := by exact_mod_cast hc
    have h2 : γ 1 1 = 0 := by exact_mod_cast hre
    rw [h1, h2] at hdet; simp at hdet
  · exact absurd hc τ.im_pos.ne'

/-- `z^{-1/2} · √z = 1` (principal branches). -/
private lemma dm_cpow_sqrt {z : ℂ} (hz : z ≠ 0) :
    z ^ (-((1 : ℂ) / 2)) * sqrtBranch z = 1 := by
  have : sqrtBranch z = z ^ ((1 : ℂ) / 2) := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]; norm_num
  rw [this, Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]

private lemma dm_gamma_le {K L : ℕ} (h : K ∣ L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) : γ ∈ CongruenceSubgroup.Gamma K := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  set f := ZMod.castHom h (ZMod K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_intCast f, h1, map_one]
  · rw [← map_intCast f, h2, map_zero]
  · rw [← map_intCast f, h3, map_zero]
  · rw [← map_intCast f, h4, map_one]

private theorem dm_slash (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L) :
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (L ^ 2), ∀ τ ∈ MockTheta.HarmonicMaass.uhp,
      MockTheta.HarmonicMaass.slash 1 (fun z ↦ completionC M ((L : ℂ) * z)) γ τ =
        (fun _ : ℤ ↦ (1 : ℂ)) (γ 1 1) * completionC M ((L : ℂ) * τ) := by
  intro γ hγ τ hτ
  have h4 : 4 ∣ L := dvd_trans (completion_level M).1 hKL
  have hlawL : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
      completion M (γ • τ) =
        nuTheta γ ^ (1 : ℤ) * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (1 : ℤ) *
          completion M τ := by
    intro γ hγ τ
    have hsub : γ ∈ CongruenceSubgroup.Gamma M.levelK := dm_gamma_le hKL hγ
    rw [zpow_one, zpow_one]
    exact (completion_level M).2.2.1 γ hsub τ
  have hd := dilate_law_Gamma1 hLpos h4 1 (completion M) hlawL γ hγ ⟨τ, hτ⟩
  simp only [zpow_one] at hd
  set τ' : ℍ := ⟨τ, hτ⟩
  have hcC : ∀ w : ℍ, completionC M ((L : ℂ) * (w : ℂ)) = completion M (scaleUHP L hLpos w) := by
    intro w
    unfold completionC
    rw [dif_pos (by simpa using mul_pos (Nat.cast_pos.mpr hLpos : (0 : ℝ) < L) w.coe_im_pos)]
    rfl
  have hτ' : (τ : ℂ) = (τ' : ℂ) := rfl
  rw [hτ']
  unfold MockTheta.HarmonicMaass.slash
  rw [dm_mob γ τ']
  beta_reduce
  rw [hcC, hcC, hd]
  have hj := dm_jAut_ne γ τ'
  have hjj : MockTheta.HarmonicMaass.jAut γ (τ' : ℂ) = (γ 1 0 : ℂ) * (τ' : ℂ) + (γ 1 1 : ℂ) := rfl
  have hc := dm_cpow_sqrt hj
  rw [hjj] at hc
  have hgcd : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have : (γ 1 0).gcd (γ 1 1) = 1 := Int.isCoprime_iff_gcd_eq_one.1 ⟨-(γ 0 1), γ 0 0, by linarith⟩
    simpa [Int.gcd, Int.natAbs_abs] using this
  have hsq : (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 := by
    have : extJacobiSym (γ 1 0) (γ 1 1) ^ 2 = 1 := by
      unfold extJacobiSym
      split_ifs <;> simp [neg_sq, jacobiSym.sq_one hgcd]
    exact_mod_cast this
  have heps : MockTheta.FifthOrderVector.Theta.epsD (γ 1 1) ≠ 0 := by
    unfold MockTheta.FifthOrderVector.Theta.epsD; split_ifs <;> simp
  simp only [MockTheta.HarmonicMaass.slashFactor, show ¬ Even (1 : ℤ) by decide, if_false, zpow_one,
    nuTheta, one_mul]
  have hττ : (τ' : ℂ) = τ := rfl
  rw [hjj]
  rw [hττ] at hc ⊢
  push_cast
  field_simp
  linear_combination (completion M (scaleUHP L hLpos τ')) * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 * hc
    + (completion M (scaleUHP L hLpos τ')) * hsq

private theorem dm_cusp (M : TwentyFn) {L : ℕ} (hLpos : 0 < L)
    (hu : HasFinitePrincipalParts (fun τ ↦ completion M (scaleUHP L hLpos τ))) (A : SL(2, ℤ)) :
    ∃ P : MockTheta.HarmonicMaass.FinExpSum,
      MockTheta.HarmonicMaass.CuspCondAt (((1 : ℤ) : ℝ) / 2) (fun z ↦ completionC M ((L : ℂ) * z)) A P := by
  classical
  obtain ⟨E, p, hneg, ε, y₀, C, hε, hy₀, hC, hb⟩ := hu A
  have hinj : Function.Injective (fun ν : ℚ ↦ (ν : ℝ)) := Rat.cast_injective
  let P : MockTheta.HarmonicMaass.FinExpSum :=
    ⟨E.image (fun ν : ℚ ↦ (ν : ℝ)),
      fun x ↦ if h : ∃ ν ∈ E, (ν : ℝ) = x then p (Classical.choose h) else 0,
      fun x hx => by
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
        exact_mod_cast hneg ν hν⟩
  have hev : ∀ τ : ℂ, P.eval τ = ∑ ν ∈ E, p ν * ee ((ν : ℂ) * τ) := by
    intro τ
    show ∑ x ∈ E.image (fun ν : ℚ ↦ (ν : ℝ)), P.coeff x * ee ((x : ℂ) * τ) = _
    rw [Finset.sum_image fun a _ b _ h => hinj h]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) := ⟨ν, hν, rfl⟩
    show (if h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) then p (Classical.choose h) else 0) *
      ee (((ν : ℝ) : ℂ) * τ) = _
    rw [dif_pos h]
    have hch : Classical.choose h = ν := hinj (Classical.choose_spec h).2
    rw [hch]; push_cast; rfl
  refine ⟨P, C, ε, max y₀ 1, hε, le_max_right _ _, fun τ hτ => ?_⟩
  have hτpos : 0 < τ.im := lt_of_lt_of_le hy₀ ((le_max_left _ _).trans hτ)
  set w : ℍ := ⟨τ, hτpos⟩
  have hw : (w : ℂ) = τ := rfl
  have hbw := hb w (by rw [hw]; exact (le_max_left _ _).trans hτ)
  rw [hw] at hbw
  rw [hev]
  convert hbw using 3
  unfold MockTheta.HarmonicMaass.slashR slashHalf
  rw [← hw, dm_mob A w]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hcC : completionC M ((L : ℂ) * ((A • w : ℍ) : ℂ)) = completion M (scaleUHP L hLpos (A • w)) := by
    unfold completionC
    rw [dif_pos (by simpa using mul_pos hLr (A • w).coe_im_pos)]
    rfl
  beta_reduce
  rw [hcC]
  congr 1
  have hj := dm_jAut_ne A w
  have hc := dm_cpow_sqrt hj
  have hjj : MockTheta.HarmonicMaass.jAut A (w : ℂ) = (A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ) := rfl
  rw [hjj] at hc ⊢
  rw [show -((((1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) = -((1 : ℂ) / 2) by push_cast; ring]
  exact eq_inv_of_mul_eq_one_left hc

private theorem dm_main (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L)
    (hcs : ∀ ϱ : SL(2, ℤ), ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      ∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * slashHalf u σ' (affineUHP g D' b'' hg hD' w)) :
    let hHatL : ℂ → ℂ := fun z ↦ completionC M ((L : ℂ) * z)
    (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
    hHatL ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    (∀ τ : ℍ, xiHalf hHatL (τ : ℂ) = (Real.sqrt L : ℂ) * shadowFn M ((L : ℂ) * (τ : ℂ))) ∧
    (∃ τ : ℍ, xiHalf hHatL (τ : ℂ) ≠ 0) ∧
    (∀ ϱ : SL(2, ℤ), ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      ∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ *
            slashHalf u σ' (affineUHP g D' b'' hg hD' w)) := by
  intro hHatL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have e1 : ((1 : ℤ) : ℝ) / 2 = 1 / 2 := by norm_num
  refine ⟨dm_gamma M hKL, ⟨dm_smoothL M hLpos, dm_slash M hLpos hKL, fun τ hτ => ?_,
    fun A => dm_cusp M hLpos (completion_hasFinitePrincipalParts M hLpos).2 A⟩,
    dm_xi M hLpos, ?_, hcs⟩
  · rw [e1]
    exact (completion_harmonic M hLpos ⟨τ, hτ⟩).2
  · obtain ⟨τ0, hτ0⟩ := shadow_ne_zero M
    have hpos : 0 < ((τ0 : ℂ) / (L : ℂ)).im := by
      rw [Complex.div_natCast_im]; exact div_pos τ0.coe_im_pos hLr
    refine ⟨⟨(τ0 : ℂ) / (L : ℂ), hpos⟩, ?_⟩
    rw [dm_xi M hLpos]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    have : (L : ℂ) * ((τ0 : ℂ) / (L : ℂ)) = (τ0 : ℂ) := by field_simp
    simp only [UpperHalfPlane.coe_mk, this]
    refine mul_ne_zero ?_ hτ0
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 hLr).ne'


end Dil728

/-- **Proposition 7.7.28** (`p6:prop:dilate`, the dilation bridge). For `M : TwentyFn` and any
positive multiple `L` of `M.levelK`, the dilate `ĥ_{M, L}(τ) = ĥ_M(L τ)` has integral-exponent
holomorphic part `h_{M, L}`, lies in `H_{1/2}(Γ₁(L²))`, has shadow `√L g_M(L τ) ≠ 0`, and its
cusp slash satisfies `(u_L | ϱ)(w) = (D')^{-1/2} (u | σ')((g w + b'') / D')`. -/
theorem completion_dilate_mem_H (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L) :
    let hHatL : ℂ → ℂ := fun z ↦ completionC M ((L : ℂ) * z)
    (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
    hHatL ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    (∀ τ : ℍ, xiHalf hHatL (τ : ℂ) = (Real.sqrt L : ℂ) * shadowFn M ((L : ℂ) * (τ : ℂ))) ∧
    (∃ τ : ℍ, xiHalf hHatL (τ : ℂ) ≠ 0) ∧
    (∀ ϱ : SL(2, ℤ), ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      ∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ *
            slashHalf u σ' (affineUHP g D' b'' hg hD' w)) := by
  exact dm_main M hLpos hKL (dilate_cusp_slash hLpos)

/-- **Lemma 7.7.29** (`p6:lem:radialdil`). Radial behaviour under dilation `F_L(τ) = F(L τ)`. -/
theorem radial_dilate (F : ℍ → ℂ) {L : ℕ} (hL : 0 < L) (r : ℚ) :
    let FL : ℍ → ℂ := fun τ ↦ F (scaleUHP L hL τ)
    (∀ (t : ℝ) (ht : 0 < t),
      FL (radialTau r ht) = F (radialTau ((L : ℚ) * r) (mul_pos (Nat.cast_pos.mpr hL) ht))) ∧
    ((∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ‖FL (radialTau r ht)‖ ≤ B) ↔
     (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
       ‖F (radialTau ((L : ℚ) * r) ht)‖ ≤ B)) ∧
    (∀ lim : ℂ,
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then FL (radialTau r ht) else 0) (𝓝[>] 0) (𝓝 lim) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then F (radialTau ((L : ℚ) * r) ht) else 0)
        (𝓝[>] 0) (𝓝 lim)) ∧
    (IsExponentialSingularityUHP FL r ↔ IsExponentialSingularityUHP F ((L : ℚ) * r)) := by
  intro FL
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have htau : ∀ (t : ℝ) (ht : 0 < t),
      scaleUHP L hL (radialTau r ht) =
        radialTau ((L : ℚ) * r) (mul_pos hLposR ht) := fun t ht ↦ by
    apply UpperHalfPlane.ext
    change (L : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) =
      (((L : ℚ) * r : ℚ) : ℂ) + ((((L : ℝ) * t / (2 * π) : ℝ) : ℂ) * I)
    push_cast; ring
  have h1 : ∀ (t : ℝ) (ht : 0 < t),
      FL (radialTau r ht) = F (radialTau ((L : ℚ) * r) (mul_pos hLposR ht)) := fun t ht ↦ by
    dsimp only [FL]; rw [htau t ht]
  have h2 : (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ‖FL (radialTau r ht)‖ ≤ B) ↔
      (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖F (radialTau ((L : ℚ) * r) ht)‖ ≤ B) := by
    constructor
    · rintro ⟨B, t₀, ht₀, hB⟩
      refine ⟨B, (L : ℝ) * t₀, mul_pos hLposR ht₀, fun s hs hlt ↦ ?_⟩
      have ht : 0 < s / (L : ℝ) := div_pos hs hLposR
      have htl : s / (L : ℝ) < t₀ := (div_lt_iff₀ hLposR).mpr (by linarith)
      have heq : radialTau ((L : ℚ) * r) hs =
          radialTau ((L : ℚ) * r) (mul_pos hLposR ht) := by
        apply UpperHalfPlane.ext
        change (((L : ℚ) * r : ℚ) : ℂ) + (((s / (2 * π) : ℝ) : ℂ) * I) =
          (((L : ℚ) * r : ℚ) : ℂ) + ((((L : ℝ) * (s / (L : ℝ)) / (2 * π) : ℝ) : ℂ) * I)
        rw [mul_div_cancel₀ _ hLposR.ne']
      rw [heq, ← h1 (s / (L : ℝ)) ht]
      exact hB (s / (L : ℝ)) ht htl
    · rintro ⟨B, t₀, ht₀, hB⟩
      refine ⟨B, t₀ / (L : ℝ), div_pos ht₀ hLposR, fun t ht hlt ↦ ?_⟩
      rw [h1 t ht]
      exact hB ((L : ℝ) * t) (mul_pos hLposR ht) (by have := (lt_div_iff₀ hLposR).mp hlt; linarith)
  have h3 : ∀ lim : ℂ,
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then FL (radialTau r ht) else 0) (𝓝[>] 0) (𝓝 lim) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then F (radialTau ((L : ℚ) * r) ht) else 0)
        (𝓝[>] 0) (𝓝 lim) := by
    intro lim
    have hmul_tend : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 (0 : ℝ)) (𝓝 ((L : ℝ) * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos hLposR ht
    have hdiv_tend : Tendsto (fun s : ℝ ↦ s / (L : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ ↦ s / (L : ℝ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / (L : ℝ))) :=
          (continuous_id.div_const (L : ℝ)).continuousAt.tendsto
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact div_pos hs hLposR
    constructor
    · intro hFL
      refine (hFL.comp hdiv_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have ht : 0 < s / (L : ℝ) := div_pos hs hLposR
      simp only [Function.comp_apply, dif_pos ht, dif_pos hs, h1 (s / (L : ℝ)) ht]
      congr 1; apply UpperHalfPlane.ext
      change (((L : ℚ) * r : ℚ) : ℂ) + ((((L : ℝ) * (s / (L : ℝ)) / (2 * π) : ℝ) : ℂ) * I) =
        (((L : ℚ) * r : ℚ) : ℂ) + (((s / (2 * π) : ℝ) : ℂ) * I)
      rw [mul_div_cancel₀ _ hLposR.ne']
    · intro hF
      refine (hF.comp hmul_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hs : 0 < (L : ℝ) * t := mul_pos hLposR ht
      simp only [Function.comp_apply, dif_pos ht, dif_pos hs, h1 t ht]
  have h4 : IsExponentialSingularityUHP FL r ↔ IsExponentialSingularityUHP F ((L : ℚ) * r) := by
    constructor
    · rintro ⟨c, t₀, hc, ht₀, hFL⟩
      refine ⟨c * (L : ℝ), (L : ℝ) * t₀, mul_pos hc hLposR, mul_pos hLposR ht₀, fun s hs hlt ↦ ?_⟩
      have ht : 0 < s / (L : ℝ) := div_pos hs hLposR
      have htl : s / (L : ℝ) < t₀ := (div_lt_iff₀ hLposR).mpr (by linarith)
      have hratio : c * (L : ℝ) / s = c / (s / (L : ℝ)) := by field_simp [hLposR.ne', hs.ne']
      have heq : radialTau ((L : ℚ) * r) hs =
          radialTau ((L : ℚ) * r) (mul_pos hLposR ht) := by
        apply UpperHalfPlane.ext
        change (((L : ℚ) * r : ℚ) : ℂ) + (((s / (2 * π) : ℝ) : ℂ) * I) =
          (((L : ℚ) * r : ℚ) : ℂ) + ((((L : ℝ) * (s / (L : ℝ)) / (2 * π) : ℝ) : ℂ) * I)
        rw [mul_div_cancel₀ _ hLposR.ne']
      rw [hratio, heq, ← h1 (s / (L : ℝ)) ht]
      exact hFL (s / (L : ℝ)) ht htl
    · rintro ⟨c, t₀, hc, ht₀, hF⟩
      refine ⟨c / (L : ℝ), t₀ / (L : ℝ), div_pos hc hLposR, div_pos ht₀ hLposR, fun t ht hlt ↦ ?_⟩
      rw [h1 t ht, show c / (L : ℝ) / t = c / ((L : ℝ) * t) by ring]
      exact hF ((L : ℝ) * t) (mul_pos hLposR ht) (by have := (lt_div_iff₀ hLposR).mp hlt; linarith)
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: if `γ₁, γ₂ ∈ SL(2, ℤ)` share `d = γ₁ 1 1 = γ₂ 1 1`, have `γ₁ 1 0 = L * γ₂ 1 0`
(`L > 0`), and `d ≡ 1 (mod 8)` and `d ≡ 1 (mod L)`, then `nuTheta γ₁ = nuTheta γ₂`. -/
private lemma nuTheta_eq_of_mul_c {L : ℕ} (hL : 0 < L) {γ₁ γ₂ : SL(2, ℤ)}
    (hd : γ₁ 1 1 = γ₂ 1 1) (hc : γ₁ 1 0 = (L : ℤ) * γ₂ 1 0)
    (hd8 : γ₁ 1 1 ≡ 1 [ZMOD 8]) (hdL : γ₁ 1 1 ≡ 1 [ZMOD (L : ℤ)]) :
    nuTheta γ₁ = nuTheta γ₂ := by
  unfold nuTheta
  rw [← hd]
  congr 1
  norm_cast
  unfold extJacobiSym
  have hsign_iff : γ₂ 1 0 < 0 ↔ γ₁ 1 0 < 0 := by
    rw [hc]
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg hL0 h, fun h ↦ (mul_neg_iff.mp h).elim
      (fun ⟨_, hc'⟩ ↦ hc') (fun ⟨hL', _⟩ ↦ by omega)⟩
  have hLsym : jacobiSym (L : ℤ) (γ₁ 1 1).natAbs = 1 := by
    let x : ℕ := L.factorization 2
    let L' : ℕ := L / 2 ^ x
    have h2x_dvd : 2 ^ x ∣ L := Nat.ordProj_dvd L 2
    have hfac : L = 2 ^ x * L' := (Nat.mul_div_cancel' h2x_dvd).symm
    have hL'_odd : Odd L' := by
      rw [Nat.odd_iff]
      by_contra h
      have h2dvd : 2 ∣ L' := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow_dvd : 2 ^ (x + 1) ∣ L := by
        obtain ⟨t, ht⟩ := h2dvd
        exact ⟨t, by rw [hfac, ht, pow_succ]; ring⟩
      have hle : x + 1 ≤ x :=
        Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL.ne' |>.mp hpow_dvd
      omega
    have hdL' : γ₁ 1 1 ≡ 1 [ZMOD (L' : ℤ)] := by
      have hL'L : (L' : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr ⟨2 ^ x, by rw [hfac, mul_comm]⟩
      exact Int.ModEq.of_dvd hL'L hdL
    have h1 := Theta.extSymbol_eq_one hL hL'_odd hfac hd8 hdL'
    unfold extJacobiSym at h1
    rwa [ite_eq_right (by omega)] at h1
  have hmul : jacobiSym (γ₁ 1 0) (γ₁ 1 1).natAbs = jacobiSym (γ₂ 1 0) (γ₁ 1 1).natAbs := by
    rw [hc, jacobiSym.mul_left, hLsym, one_mul]
  by_cases h : γ₂ 1 0 < 0 ∧ γ₁ 1 1 < 0
  · rw [ite_eq_left ⟨hsign_iff.mp h.1, h.2⟩, ite_eq_left h, hmul]
  · rw [ite_eq_right (fun h' ↦ h ⟨hsign_iff.mpr h'.1, h'.2⟩), ite_eq_right h, hmul]

/-- Helper: `WeaklyHolomorphicCutter k2` transfers across `affineUHP A D B` once `(W1)` holds on
`Γ(M)` with `4 ∣ M` and `N' * (A * D) ∣ M`. -/
private lemma cutter_of_affineUHP {k2 : ℤ} {g : ℍ → ℂ} {N' M A D : ℕ} {B : ℤ}
    (hN' : 0 < N') (hM : 0 < M) (hM4 : 4 ∣ M) (hA : 0 < A) (hD : 0 < D)
    (hdiv : N' * (A * D) ∣ M)
    (hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im})
    (hg_cusp : ∀ σ : SL(2, ℤ), ∃ (rσ : ℚ) (b : ℕ → ℂ),
      ∀ w : ℍ,
        HasSum (fun n : ℕ ↦ b n * ee ((rσ + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ)))
          (slashHalfInt k2 g σ w))
    (hW1 : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ,
      g (affineUHP A D B hA hD (γ • τ)) =
        nuTheta γ ^ k2 * (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) ^ k2 *
          g (affineUHP A D B hA hD τ)) :
    WeaklyHolomorphicCutter k2 (fun τ ↦ g (affineUHP A D B hA hD τ)) := by
  refine ⟨?_, M, hM, hM4, hW1, ?_⟩
  · -- Holomorphy on `{z | 0 < z.im}`
    let φ : ℂ → ℂ := fun z ↦ ((A : ℂ) * z + (B : ℂ)) / (D : ℂ)
    have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} :=
      (((differentiable_id.const_mul _).add_const _).div_const _).differentiableOn
    have hφ_maps : Set.MapsTo φ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
      fun z hz ↦ (affineUHP A D B hA hD ⟨z, hz⟩).im_pos
    refine (hg_diff.comp hφ_diff hφ_maps).congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    have hφz : 0 < (φ z).im := hφ_maps hz
    simp only [Function.comp_apply, dite_eq_left hz', dite_eq_left hφz]
    rfl
  · -- (W2): cusp expansion at every `σ ∈ SL(2, ℤ)`
    intro σ
    obtain ⟨σ', g₀, D', B', hg₀, hD', hmul, hact, hj⟩ := affineUHP_matrix_factor A D B hA hD σ
    obtain ⟨rσ', b, hb⟩ := hg_cusp σ'
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hD'R : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
    have hratio_pos : (0 : ℝ) < (D : ℝ) / (D' : ℝ) := div_pos hDR hD'R
    set α : ℂ := ((Real.sqrt ((D : ℝ) / (D' : ℝ)) : ℝ) : ℂ)
    have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hratio_pos).ne'
    have hslash : ∀ w : ℍ,
        slashHalfInt k2 (fun τ ↦ g (affineUHP A D B hA hD τ)) σ w =
          α ^ k2 * slashHalfInt k2 g σ' (affineUHP g₀ D' B' hg₀ hD' w) := by
      intro w
      unfold slashHalfInt
      dsimp only
      rw [hact w, hj w, sqrtBranch_ofReal_mul hratio_pos]
      change _ = α ^ k2 * ((α * _) ^ (-k2) * _)
      rw [mul_zpow, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hα_ne, add_neg_cancel, zpow_zero, one_mul]
    have hD'dvd : N' * D' ∣ M := by
      have h1 : D' ∣ A * D := ⟨g₀, by rw [← hmul, mul_comm]⟩
      exact dvd_trans (Nat.mul_dvd_mul_left N' h1) hdiv
    obtain ⟨qM, hqM⟩ := hD'dvd
    have hqM_pos : 0 < qM := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, mul_zero] at hqM; omega
    let step : ℕ := g₀ * qM
    have hstep_pos : 0 < step := mul_pos hg₀ hqM_pos
    let rσ : ℚ := rσ' * (g₀ : ℚ) / (D' : ℚ)
    let b' : ℕ → ℂ := fun k ↦
      if step ∣ k then
        α ^ k2 * b (k / step) *
          ee (((rσ' + ((k / step : ℕ) : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (B' : ℂ) / (D' : ℂ))
      else 0
    refine ⟨rσ, b', fun w ↦ ?_⟩
    rw [hslash w]
    have hbase := (hb (affineUHP g₀ D' B' hg₀ hD' w)).mul_left (α ^ k2)
    have hinj : Function.Injective (fun m : ℕ ↦ m * step) :=
      fun m₁ m₂ h ↦ Nat.eq_of_mul_eq_mul_right hstep_pos h
    have hsupp : ∀ k ∉ Set.range (fun m : ℕ ↦ m * step),
        b' k * ee (((rσ + (k : ℚ) / (M : ℚ) : ℚ) : ℂ) * (w : ℂ)) = 0 := by
      intro k hk
      have hndvd : ¬ step ∣ k := fun ⟨m, hm⟩ ↦ hk ⟨m, by linarith⟩
      simp [b', hndvd]
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    refine hbase.congr_fun fun m ↦ ?_
    have hdvd_m : step ∣ m * step := dvd_mul_left step m
    have hdiv_m : (m * step) / step = m := Nat.mul_div_cancel m hstep_pos
    simp only [Function.comp_apply, b', ite_eq_left hdvd_m, hdiv_m]
    have hD'_neC : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    have hN'_neC : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    have hMC : (M : ℂ) = (N' : ℂ) * (D' : ℂ) * (qM : ℂ) := by exact_mod_cast hqM
    have hM_neC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hstepC : (step : ℂ) = (g₀ : ℂ) * (qM : ℂ) := by dsimp only [step]; push_cast; ring
    have hexp : ee (((rσ' + (m : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (B' : ℂ) / (D' : ℂ)) *
        ee (((rσ + ((m * step : ℕ) : ℚ) / (M : ℚ) : ℚ) : ℂ) * (w : ℂ)) =
        ee (((rσ' + (m : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (affineUHP g₀ D' B' hg₀ hD' w : ℂ)) := by
      dsimp only [ee, rσ, affineUHP]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      rw [hstepC, hMC]
      have hqM_neC : (qM : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqM_pos.ne'
      field_simp [hD'_neC, hN'_neC, hqM_neC]
      ring
    rw [mul_assoc (α ^ k2 * b m), hexp]
    ring

/-- **Lemma 7.7.30** (`p6:lem:cutterclosed`). `WeaklyHolomorphicCutter k2` is closed under
`τ ↦ L τ`, `τ ↦ τ / L`, and `τ ↦ τ + n`. -/
theorem cutterClass_closed {k2 : ℤ} {g : ℍ → ℂ} (hg : WeaklyHolomorphicCutter k2 g)
    {L : ℕ} (hL : 0 < L) (n : ℤ) :
    WeaklyHolomorphicCutter k2 (fun τ ↦ g (scaleUHP L hL τ)) ∧
    WeaklyHolomorphicCutter k2 (fun τ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
      have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
      exact div_pos τ.im_pos hL'⟩) ∧
    WeaklyHolomorphicCutter k2 (fun τ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) := by
  obtain ⟨hg_diff, N', hN', hN'4, hg_law, hg_cusp⟩ := hg
  -- Conjunct 1: `τ ↦ g (L τ)`
  have h1 : WeaklyHolomorphicCutter k2 (fun τ ↦ g (scaleUHP L hL τ)) := by
    have hfn : (fun τ ↦ g (scaleUHP L hL τ)) = fun τ ↦ g (affineUHP L 1 0 hL one_pos τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [scaleUHP, affineUHP]
    rw [hfn]
    let M : ℕ := 8 * L * N'
    have hM : 0 < M := by positivity
    have hM4 : 4 ∣ M := ⟨2 * L * N', by dsimp only [M]; ring⟩
    have hdiv : N' * (L * 1) ∣ M := ⟨8, by dsimp only [M]; ring⟩
    refine cutter_of_affineUHP hN' hM hM4 hL one_pos hdiv hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : (M : ℤ) ∣ (γ 0 0 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
    have hb_dvd : (M : ℤ) ∣ γ 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
    have hc_dvd : (M : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
    have hd_dvd : (M : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    obtain ⟨qc, hqc⟩ := hc_dvd
    let c' : ℤ := 8 * (N' : ℤ) * qc
    have hc_eq : γ 1 0 = (L : ℤ) * c' := by
      dsimp only [c', M] at hqc ⊢; push_cast at hqc; linear_combination hqc
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (L : ℤ) * γ 0 1; c', γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
      linear_combination hdet + γ 0 1 * hc_eq⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      have hN'M : (N' : ℤ) ∣ (M : ℤ) := ⟨8 * (L : ℤ), by dsimp only [M]; push_cast; ring⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod N') = 1
        have h0 : (((γ 0 0 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M ha_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
      · change (((L : ℤ) * γ 0 1 : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_trans hN'M hb_dvd) _
      · change ((c' : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨8 * qc, by dsimp only [c']; ring⟩
      · change ((γ 1 1 : ℤ) : ZMod N') = 1
        have h0 : (((γ 1 1 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M hd_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
    have hact : affineUHP L 1 0 hL one_pos (γ • τ) = γ' • affineUHP L 1 0 hL one_pos τ := by
      apply UpperHalfPlane.ext
      change ((L : ℂ) * ((γ • τ : ℍ) : ℂ) + 0) / 1 = ((γ' • affineUHP L 1 0 hL one_pos τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((L : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) + 0) / 1 =
        ((γ 0 0 : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (((L : ℤ) * γ 0 1 : ℤ) : ℂ)) /
          ((c' : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (γ 1 1 : ℂ))
      have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
      push_cast; rw [hcC]; ring
    have hden : (γ' 1 0 : ℂ) * (affineUHP L 1 0 hL one_pos τ : ℂ) + (γ' 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      change (c' : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (γ 1 1 : ℂ) = _
      have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
      rw [hcC]; ring
    have hd8 : γ 1 1 ≡ 1 [ZMOD 8] := by
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans ⟨(L : ℤ) * (N' : ℤ), by dsimp only [M]; push_cast; ring⟩ hd_dvd)
    have hdL : γ 1 1 ≡ 1 [ZMOD (L : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans ⟨8 * (N' : ℤ), by dsimp only [M]; push_cast; ring⟩ hd_dvd)
    have hnu : nuTheta γ' = nuTheta γ :=
      (nuTheta_eq_of_mul_c hL (γ₁ := γ) (γ₂ := γ') rfl hc_eq hd8 hdL).symm
    rw [hact, hg_law γ' hγ'_mem, hden, hnu]
  -- Conjunct 2: `τ ↦ g (τ / L)`
  have h2 : WeaklyHolomorphicCutter k2 (fun τ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
      have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
      exact div_pos τ.im_pos hL'⟩) := by
    have hfn : (fun τ : ℍ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
        have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
        rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
        exact div_pos τ.im_pos hL'⟩) = fun τ ↦ g (affineUHP 1 L 0 one_pos hL τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [affineUHP]
    rw [hfn]
    let M : ℕ := 8 * L * N'
    have hM : 0 < M := by positivity
    have hM4 : 4 ∣ M := ⟨2 * L * N', by dsimp only [M]; ring⟩
    have hdiv : N' * (1 * L) ∣ M := ⟨8, by dsimp only [M]; ring⟩
    refine cutter_of_affineUHP hN' hM hM4 one_pos hL hdiv hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : (M : ℤ) ∣ (γ 0 0 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
    have hb_dvd : (M : ℤ) ∣ γ 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
    have hc_dvd : (M : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
    have hd_dvd : (M : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    obtain ⟨qb, hqb⟩ := hb_dvd
    let b' : ℤ := 8 * (N' : ℤ) * qb
    have hb_eq : γ 0 1 = (L : ℤ) * b' := by
      dsimp only [b', M] at hqb ⊢; push_cast at hqb; linear_combination hqb
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, b'; (L : ℤ) * γ 1 0, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
      linear_combination hdet + γ 1 0 * hb_eq⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      have hN'M : (N' : ℤ) ∣ (M : ℤ) := ⟨8 * (L : ℤ), by dsimp only [M]; push_cast; ring⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod N') = 1
        have h0 : (((γ 0 0 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M ha_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
      · change ((b' : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨8 * qb, by dsimp only [b']; ring⟩
      · change (((L : ℤ) * γ 1 0 : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_trans hN'M hc_dvd) _
      · change ((γ 1 1 : ℤ) : ZMod N') = 1
        have h0 : (((γ 1 1 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M hd_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
    have hL_neC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hact : affineUHP 1 L 0 one_pos hL (γ • τ) = γ' • affineUHP 1 L 0 one_pos hL τ := by
      apply UpperHalfPlane.ext
      change ((1 : ℂ) * ((γ • τ : ℍ) : ℂ) + 0) / (L : ℂ) =
        ((γ' • affineUHP 1 L 0 one_pos hL τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((1 : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) + 0) / (L : ℂ) =
        ((γ 0 0 : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (b' : ℂ)) /
          ((((L : ℤ) * γ 1 0 : ℤ) : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ))
      have hbC : (γ 0 1 : ℂ) = (L : ℂ) * (b' : ℂ) := by exact_mod_cast hb_eq
      have hj_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
      push_cast
      rw [hbC]
      have hden_eq : (L : ℂ) * (γ 1 0 : ℂ) * ((1 * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ) =
          (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by field_simp [hL_neC]; ring
      rw [hden_eq]
      field_simp [hL_neC, hj_ne]
      ring
    have hden : (γ' 1 0 : ℂ) * (affineUHP 1 L 0 one_pos hL τ : ℂ) + (γ' 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      change (((L : ℤ) * γ 1 0 : ℤ) : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ) = _
      push_cast; field_simp [hL_neC]; ring
    have hd8 : γ' 1 1 ≡ 1 [ZMOD 8] := by
      change γ 1 1 ≡ 1 [ZMOD 8]
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans ⟨(L : ℤ) * (N' : ℤ), by dsimp only [M]; push_cast; ring⟩ hd_dvd)
    have hdL : γ' 1 1 ≡ 1 [ZMOD (L : ℤ)] := by
      change γ 1 1 ≡ 1 [ZMOD (L : ℤ)]
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans ⟨8 * (N' : ℤ), by dsimp only [M]; push_cast; ring⟩ hd_dvd)
    have hnu : nuTheta γ' = nuTheta γ :=
      nuTheta_eq_of_mul_c hL (γ₁ := γ') (γ₂ := γ) rfl rfl hd8 hdL
    rw [hact, hg_law γ' hγ'_mem, hden, hnu]
  -- Conjunct 3: `τ ↦ g (τ + n)`
  have h3 : WeaklyHolomorphicCutter k2
      (fun τ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) := by
    have hfn : (fun τ : ℍ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) =
        fun τ ↦ g (affineUHP 1 1 n one_pos one_pos τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [affineUHP]
    rw [hfn]
    -- `thetaZero (w + k) = thetaZero w` for all `k : ℤ`, and `thetaZero I ≠ 0`
    have hθ_shift : ∀ (k : ℤ) (w : ℍ),
        MockTheta.FifthOrderVector.Theta.thetaZero ((w : ℂ) + (k : ℂ)) =
          MockTheta.FifthOrderVector.Theta.thetaZero (w : ℂ) := by
      intro k w
      have hT := MockTheta.FifthOrderVector.Theta.theta_T_W_V.1
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        let w' : ℍ := ⟨(w : ℂ) + (m : ℂ), by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + (((m : ℤ) + 1 : ℤ) : ℂ) = (w' : ℂ) + 1 := by
          change _ = ((w : ℂ) + (m : ℂ)) + 1; push_cast; ring
        rw [h1, hT w']; exact ih
      | pred m ih =>
        let w' : ℍ := ⟨(w : ℂ) - (m : ℂ) - 1, by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (w' : ℂ) := by
          change _ = (w : ℂ) - (m : ℂ) - 1; push_cast; ring
        have h2 : (w' : ℂ) + 1 = (w : ℂ) + ((-(m : ℤ) : ℤ) : ℂ) := by
          change (w : ℂ) - (m : ℂ) - 1 + 1 = _; push_cast; ring
        rw [h1, ← hT w', h2]; exact ih
    have hθI_ne : MockTheta.FifthOrderVector.Theta.thetaZero (UpperHalfPlane.I : ℂ) ≠ 0 := by
      intro h0
      have hhr : Summable (fun m : ℤ ↦ Real.exp (-2 * π * (m : ℝ) ^ 2)) := by
        have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1)) ^ k) :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
        have hnat : Summable (fun k : ℕ ↦ Real.exp (-2 * π * (k : ℝ) ^ 2)) := by
          refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hpi : (3 : ℝ) < π := Real.pi_gt_three
          have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
            rcases k with _ | k
            · simp
            · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              nlinarith
          nlinarith
        exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
      have hterm : ∀ m : ℤ,
          ee ((((m : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * (UpperHalfPlane.I : ℂ)) / 2 +
            (((m : ℝ) + 0 : ℝ) : ℂ) * (0 : ℂ)) =
            ((Real.exp (-2 * π * (m : ℝ) ^ 2) : ℝ) : ℂ) := fun m ↦ by
        simp only [ee, Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; rw [I_sq]; ring
      have hsum : HasSum (fun m : ℤ ↦ ((Real.exp (-2 * π * (m : ℝ) ^ 2) : ℝ) : ℂ))
          (MockTheta.FifthOrderVector.Theta.thetaZero (UpperHalfPlane.I : ℂ)) := by
        unfold MockTheta.FifthOrderVector.Theta.thetaZero MockTheta.FifthOrderVector.Theta.thetaChar
        simp_rw [hterm]
        exact (Complex.ofRealCLM.summable hhr).hasSum
      have hre := Complex.reCLM.hasSum hsum
      have hre' : HasSum (fun m : ℤ ↦ Real.exp (-2 * π * (m : ℝ) ^ 2)) 0 := by
        rw [h0, map_zero] at hre
        exact hre.congr_fun fun m ↦ by simp only [Complex.reCLM_apply, Complex.ofReal_re]
      have hle := hre'.summable.le_tsum (0 : ℤ) fun m _ ↦ (Real.exp_pos _).le
      rw [hre'.tsum_eq] at hle
      linarith [Real.exp_pos (-2 * π * ((0 : ℤ) : ℝ) ^ 2)]
    refine cutter_of_affineUHP hN' hN' hN'4 one_pos one_pos (by simp) hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : (N' : ℤ) ∣ (γ 0 0 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
    have hb_dvd : (N' : ℤ) ∣ γ 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
    have hc_dvd : (N' : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
    have hd_dvd : (N' : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    let γ' : SL(2, ℤ) :=
      ⟨!![γ 0 0 + n * γ 1 0, γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0;
          γ 1 0, γ 1 1 - n * γ 1 0], by
        rw [Matrix.det_fin_two_of]
        have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
        linear_combination hdet⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (((γ 0 0 + n * γ 1 0 : ℤ) : ZMod N')) = 1
        push_cast; rw [hmem.1, hmem.2.2.1]; ring
      · change (((γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0 : ℤ) : ZMod N')) = 0
        push_cast; rw [hmem.2.1, hmem.2.2.2, hmem.1, hmem.2.2.1]; ring
      · change ((γ 1 0 : ℤ) : ZMod N') = 0
        exact hmem.2.2.1
      · change (((γ 1 1 - n * γ 1 0 : ℤ) : ZMod N')) = 1
        push_cast; rw [hmem.2.2.2, hmem.2.2.1]; ring
    have hγ'00 : γ' 0 0 = γ 0 0 + n * γ 1 0 := rfl
    have hγ'01 : γ' 0 1 = γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0 := rfl
    have hγ'10 : γ' 1 0 = γ 1 0 := rfl
    have hγ'11 : γ' 1 1 = γ 1 1 - n * γ 1 0 := rfl
    have hact : ∀ w : ℍ,
        affineUHP 1 1 n one_pos one_pos (γ • w) = γ' • affineUHP 1 1 n one_pos one_pos w := by
      intro w
      apply UpperHalfPlane.ext
      have haff : ∀ u : ℍ, (affineUHP 1 1 n one_pos one_pos u : ℂ) = (u : ℂ) + (n : ℂ) :=
        fun u ↦ by change ((1 : ℂ) * (u : ℂ) + (n : ℂ)) / 1 = _; ring
      rw [haff]
      have hL_eq : ((γ • w : ℍ) : ℂ) =
          ((γ 0 0 : ℂ) * (w : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      have hR_eq : ((γ' • affineUHP 1 1 n one_pos one_pos w : ℍ) : ℂ) =
          ((γ' 0 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 0 1 : ℂ)) /
            ((γ' 1 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      rw [hL_eq, hR_eq, haff, hγ'00, hγ'01, hγ'10, hγ'11]
      have hj_ne : (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ w
      push_cast
      have hden_eq : (γ 1 0 : ℂ) * ((w : ℂ) + (n : ℂ)) + ((γ 1 1 : ℂ) - (n : ℂ) * (γ 1 0 : ℂ)) =
          (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := by ring
      rw [hden_eq, eq_div_iff hj_ne, add_mul, div_mul_cancel₀ _ hj_ne]
      ring
    have hden : ∀ w : ℍ,
        (γ' 1 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 1 1 : ℂ) =
          (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := fun w ↦ by
      rw [hγ'10, hγ'11]
      change (γ 1 0 : ℂ) * (((1 : ℂ) * (w : ℂ) + (n : ℂ)) / 1) + ((γ 1 1 - n * γ 1 0 : ℤ) : ℂ) = _
      push_cast; ring
    have hγ_g0 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hN'4) hc_dvd
    have hγ'_g0 : γ' ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      change ((γ 1 0 : ℤ) : ZMod 4) = 0
      exact (CongruenceSubgroup.Gamma0_mem).mp hγ_g0
    have hnu : nuTheta γ' = nuTheta γ := by
      have h1 := MockTheta.FifthOrderVector.Theta.theta_gamma0_four hγ'_g0
        (affineUHP 1 1 n one_pos one_pos UpperHalfPlane.I)
      have h2 := MockTheta.FifthOrderVector.Theta.theta_gamma0_four hγ_g0 UpperHalfPlane.I
      rw [← hact UpperHalfPlane.I, hden UpperHalfPlane.I] at h1
      have haff_coe : ∀ w : ℍ, (affineUHP 1 1 n one_pos one_pos w : ℂ) = (w : ℂ) + (n : ℂ) :=
        fun w ↦ by change ((1 : ℂ) * (w : ℂ) + (n : ℂ)) / 1 = _; ring
      rw [haff_coe, haff_coe, hθ_shift n (γ • UpperHalfPlane.I), hθ_shift n UpperHalfPlane.I, h2] at h1
      have hne : sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) *
          MockTheta.FifthOrderVector.Theta.thetaZero (UpperHalfPlane.I : ℂ) ≠ 0 :=
        mul_ne_zero (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ UpperHalfPlane.I))
          hθI_ne
      rw [mul_assoc, mul_assoc] at h1
      exact mul_right_cancel₀ hne h1.symm
    rw [hact τ, hg_law γ' hγ'_mem, hden τ, hnu]
  exact ⟨h1, h2, h3⟩

/-! ### Proof of row 7.7.31 (`p6:lem:ppexists`) -/

section PP731

private lemma pe_mob (γ : SL(2, ℤ)) (τ : ℍ) :
    MockTheta.HarmonicMaass.mob γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [MockTheta.HarmonicMaass.mob, MockTheta.HarmonicMaass.jAut]

private lemma pe_jAut_ne (γ : SL(2, ℤ)) (τ : ℍ) : MockTheta.HarmonicMaass.jAut γ (τ : ℂ) ≠ 0 := by
  intro h0
  unfold MockTheta.HarmonicMaass.jAut at h0
  have him := congrArg Complex.im h0
  simp at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h0
    simp [hc] at hre
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have h1 : γ 1 0 = 0 := by exact_mod_cast hc
    have h2 : γ 1 1 = 0 := by exact_mod_cast hre
    rw [h1, h2] at hdet; simp at hdet
  · exact absurd hc τ.im_pos.ne'

private lemma pe_cpow_sqrt {z : ℂ} (hz : z ≠ 0) :
    z ^ (-((1 : ℂ) / 2)) * sqrtBranch z = 1 := by
  have : sqrtBranch z = z ^ ((1 : ℂ) / 2) := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]; norm_num
  rw [this, Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]

private lemma pe_half_cast : -(((1 / 2 : ℝ)) : ℂ) = -((1 : ℂ) / 2) := by push_cast; ring

private lemma pe_norm_nuTheta (γ : SL(2, ℤ)) : ‖nuTheta γ‖ = 1 := by
  have hgcd : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have : (γ 1 0).gcd (γ 1 1) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.1 ⟨-(γ 0 1), γ 0 0, by linarith⟩
    simpa [Int.gcd, Int.natAbs_abs] using this
  have hsq : (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 := by
    have : extJacobiSym (γ 1 0) (γ 1 1) ^ 2 = 1 := by
      unfold extJacobiSym
      split_ifs <;> simp [jacobiSym.sq_one hgcd]
    exact_mod_cast this
  have hJ : ‖(extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ = 1 := by
    have h1 : ‖(extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_one]
    have h0 := norm_nonneg (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
    nlinarith
  have hE : ‖MockTheta.FifthOrderVector.Theta.epsD (γ 1 1)‖ = 1 := by
    unfold MockTheta.FifthOrderVector.Theta.epsD; split_ifs <;> simp
  unfold nuTheta
  rw [norm_mul, norm_inv, hE, hJ]; norm_num

/-- `slashHalf` of `E|ℍ` is `HarmonicMaass`'s `slashR (1/2) E`. -/
private lemma pe_slash_eq (E : ℂ → ℂ) (σ : SL(2, ℤ)) (w : ℍ) :
    slashHalf (fun τ : ℍ ↦ E (τ : ℂ)) σ w = MockTheta.HarmonicMaass.slashR (1 / 2) E σ (w : ℂ) := by
  unfold MockTheta.HarmonicMaass.slashR slashHalf
  rw [pe_mob σ w]
  congr 1
  have hc := pe_cpow_sqrt (pe_jAut_ne σ w)
  have hjj : MockTheta.HarmonicMaass.jAut σ (w : ℂ) = (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) := rfl
  rw [hjj] at hc ⊢
  rw [pe_half_cast]
  exact (eq_inv_of_mul_eq_one_left hc).symm

/-- "Every principal part of `u` at `σ` has a nonzero coefficient at a negative exponent." -/
private def PPNonconst (u : ℍ → ℂ) (σ : SL(2, ℤ)) : Prop :=
  ∀ (S : Finset ℚ) (p : ℚ → ℂ), HasFinitePrincipalPartAt u σ S p → ∃ ν ∈ S, ν < 0 ∧ p ν ≠ 0

/-- Transport along `g ∈ Γ`: a unimodular constant relates the slashes at `g A` and at `A`. -/
private lemma pe_transport_left (u : ℍ → ℂ) {A B : SL(2, ℤ)} {c : ℂ} (hc : ‖c‖ = 1)
    (hrel : ∀ w : ℍ, slashHalf u B w = c * slashHalf u A w) (hA : PPNonconst u A) :
    PPNonconst u B := by
  intro S p hp
  obtain ⟨hneg, ε, y₀, C, hε, hy₀, hC, hb⟩ := hp
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  obtain ⟨ν, hν, hνneg, hpν⟩ := hA S (fun ν ↦ c⁻¹ * p ν) ⟨hneg, ε, y₀, C, hε, hy₀, hC, fun w hw ↦ by
    have h := hb w hw
    rw [hrel w] at h
    have he : slashHalf u A w - ∑ ν ∈ S, c⁻¹ * p ν * ee ((ν : ℂ) * (w : ℂ)) =
        c⁻¹ * (c * slashHalf u A w - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * (w : ℂ))) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [he, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact h⟩
  exact ⟨ν, hν, hνneg, fun h ↦ hpν (by simp [h])⟩

/-- Right multiplication by a unipotent upper-triangular `U` does not change nonconstancy. -/
private lemma pe_transport_right (u : ℍ → ℂ) {B U : SL(2, ℤ)} (hU10 : U 1 0 = 0)
    (hU00 : U 0 0 = 1) (hB : PPNonconst u B) : PPNonconst u (B * U) := by
  intro S p hp
  obtain ⟨hneg, ε, y₀, C, hε, hy₀, hC, hb⟩ := hp
  have hU11 : U 1 1 = 1 := by
    have h := U.2; rw [Matrix.det_fin_two, hU10, hU00] at h; linarith
  set m : ℤ := U 0 1
  suffices hpp : HasFinitePrincipalPartAt u B S (fun ν ↦ p ν * ee (-((ν : ℂ) * (m : ℂ)))) by
    obtain ⟨ν, hν, hνneg, hpν⟩ := hB S _ hpp
    exact ⟨ν, hν, hνneg, fun h ↦ hpν (by simp [h])⟩
  refine ⟨hneg, ε, y₀, C, hε, hy₀, hC, fun w' hw' ↦ ?_⟩
  have hpos : 0 < ((w' : ℂ) - (m : ℂ)).im := by simpa using w'.coe_im_pos
  set w : ℍ := ⟨(w' : ℂ) - (m : ℂ), hpos⟩
  have hwc : (w : ℂ) = (w' : ℂ) - (m : ℂ) := rfl
  have hUw : U • w = w' := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [hU10, hU00, hU11, hwc]
    push_cast; simp [m]
  have hslash : slashHalf u (B * U) w = slashHalf u B w' := by
    unfold slashHalf
    rw [mul_smul, hUw]
    congr 2
    have h10 : (B * U) 1 0 = B 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hU10, hU00]
    have h11 : (B * U) 1 1 = B 1 0 * m + B 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hU11, m]
    rw [h10, h11, hwc]; push_cast; ring_nf
  have h := hb w (by rw [hwc]; simpa using hw')
  rw [hslash] at h
  have hw_im : (w : ℂ).im = (w' : ℂ).im := by rw [hwc]; simp
  rw [hw_im] at h
  convert h using 3
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hwc, mul_assoc]
  congr 1
  unfold ee
  rw [← Complex.exp_add]
  congr 1; ring

/-- Same first column ⇒ same nonconstancy. -/
private lemma pe_same_column (u : ℍ → ℂ) {B σ : SL(2, ℤ)} (h00 : σ 0 0 = B 0 0)
    (h10 : σ 1 0 = B 1 0) (hB : PPNonconst u B) : PPNonconst u σ := by
  have hσ : σ = B * (B⁻¹ * σ) := by group
  have hdet := B.2
  rw [Matrix.det_fin_two] at hdet
  rw [hσ]
  refine pe_transport_right u ?_ ?_ hB
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h10]; ring
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h10]; linarith

/-- Rational principal part ⇒ condition (iii) of `HarmonicMaass` (real exponents). -/
private lemma pe_cusp (E : ℂ → ℂ) (σ : SL(2, ℤ)) (S : Finset ℚ) (p : ℚ → ℂ)
    (h : HasFinitePrincipalPartAt (fun τ : ℍ ↦ E (τ : ℂ)) σ S p) :
    ∃ C ε y₀ : ℝ, 0 < ε ∧ 1 ≤ y₀ ∧ ∀ τ : ℂ, y₀ ≤ τ.im →
      ‖MockTheta.HarmonicMaass.slashR (1 / 2) E σ τ - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * τ)‖ ≤
        C * Real.exp (-ε * τ.im) := by
  obtain ⟨_, ε, y₀, C, hε, hy₀, hC, hb⟩ := h
  refine ⟨C, ε, max y₀ 1, hε, le_max_right _ _, fun τ hτ ↦ ?_⟩
  have hτpos : 0 < τ.im := lt_of_lt_of_le hy₀ ((le_max_left _ _).trans hτ)
  set w : ℍ := ⟨τ, hτpos⟩
  have hw : (w : ℂ) = τ := rfl
  have hbw := hb w (by rw [hw]; exact (le_max_left _ _).trans hτ)
  rw [pe_slash_eq, hw] at hbw
  exact hbw

private lemma pe_cusp' (E : ℂ → ℂ) (σ : SL(2, ℤ)) (S : Finset ℚ) (p : ℚ → ℂ)
    (h : HasFinitePrincipalPartAt (fun τ : ℍ ↦ E (τ : ℂ)) σ S p) :
    ∃ P : MockTheta.HarmonicMaass.FinExpSum, MockTheta.HarmonicMaass.CuspCondAt (1 / 2) E σ P := by
  classical
  obtain ⟨C, ε, y₀, hε, hy₀, hb⟩ := pe_cusp E σ S p h
  let P : MockTheta.HarmonicMaass.FinExpSum :=
    ⟨S.image (fun ν : ℚ ↦ (ν : ℝ)),
      fun x ↦ ∑ ν ∈ S, if (ν : ℝ) = x then p ν else 0,
      fun x hx => by
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
        exact_mod_cast h.1 ν hν⟩
  refine ⟨P, C, ε, y₀, hε, hy₀, fun τ hτ ↦ ?_⟩
  convert hb τ hτ using 3
  show ∑ x ∈ S.image (fun ν : ℚ ↦ (ν : ℝ)), (∑ ν ∈ S, if (ν : ℝ) = x then p ν else 0) *
    ee ((x : ℂ) * τ) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rw [ite_eq_left (Finset.mem_image_of_mem _ hν)]
  push_cast; rfl

/-- `E` lies in `HarmonicMaass`'s `H_{1/2}(Γ(L), ν_θ)`. -/
private lemma pe_mem {L : ℕ} (E : ℂ → ℂ) (hE_sm : ContDiffOn ℝ ∞ E {z : ℂ | 0 < z.im})
    (hE_law : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
      E ((γ • τ : ℍ) : ℂ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * E (τ : ℂ))
    (hE_harm : ∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) E (τ : ℂ) = 0)
    (hE_pp : HasFinitePrincipalParts (fun τ : ℍ ↦ E (τ : ℂ))) :
    E ∈ MockTheta.HarmonicMaass.harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma L) nuTheta := by
  refine ⟨hE_sm, fun γ hγ ↦ ⟨pe_norm_nuTheta γ, fun τ hτ ↦ ?_⟩, fun τ hτ ↦ hE_harm ⟨τ, hτ⟩,
    fun A ↦ ?_⟩
  · set w : ℍ := ⟨τ, hτ⟩
    have hw : (w : ℂ) = τ := rfl
    unfold MockTheta.HarmonicMaass.slashR
    rw [← hw, pe_mob, hE_law γ hγ w]
    have hc := pe_cpow_sqrt (pe_jAut_ne γ w)
    have hjj : MockTheta.HarmonicMaass.jAut γ (w : ℂ) = (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := rfl
    rw [hjj] at hc ⊢
    rw [pe_half_cast]
    linear_combination (nuTheta γ * E w) * hc
  · obtain ⟨S, p, h⟩ := hE_pp A
    exact pe_cusp' E A S p h

/-- Step 1: some cusp carries a nonconstant principal part. -/
private lemma pe_step1 {L : ℕ} (hLpos : 0 < L) (E : ℂ → ℂ)
    (hmem : E ∈ MockTheta.HarmonicMaass.harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma L) nuTheta)
    (hE_sh : ∃ τ : ℍ, xiHalf E (τ : ℂ) ≠ 0) :
    ∃ A : SL(2, ℤ), PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) A := by
  classical
  have : NeZero L := ⟨hLpos.ne'⟩
  have hk : (2 - ((3 : ℤ) : ℝ) / 2) = 1 / 2 := by norm_num
  have hxi : ∃ τ ∈ MockTheta.HarmonicMaass.uhp,
      MockTheta.HarmonicMaass.xiOperator (2 - ((3 : ℤ) : ℝ) / 2) E τ ≠ 0 := by
    obtain ⟨τ, hτ⟩ := hE_sh
    refine ⟨τ, τ.coe_im_pos, ?_⟩
    rw [hk]
    convert hτ using 1
    unfold MockTheta.HarmonicMaass.xiOperator xiHalf
    rw [Real.sqrt_eq_rpow]
  obtain ⟨A, P, hP, ν₀, hν₀, hν₀neg, hcoef⟩ :=
    MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow (k2 := 3) le_rfl
      (Γ := CongruenceSubgroup.Gamma L) inferInstance (by rw [hk]; exact hmem) hxi
  rw [hk] at hP
  refine ⟨A, fun S p h ↦ ?_⟩
  obtain ⟨C₁, ε₁, y₁, hε₁, hy₁, hb₁⟩ := hP
  obtain ⟨C₂, ε₂, y₂, hε₂, hy₂, hb₂⟩ := pe_cusp E A S p h
  set U : Finset ℝ := P.exps ∪ S.image (fun ν : ℚ ↦ (ν : ℝ))
  set q : ℝ → ℂ := fun x ↦ ∑ ν ∈ S, if (ν : ℝ) = x then p ν else 0
  let D : MockTheta.HarmonicMaass.FinExpSum :=
    ⟨U, fun x ↦ P.c x - q x, fun x hx ↦ by
      rcases Finset.mem_union.1 hx with h1 | h1
      · exact P.exps_nonpos x h1
      · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h1
        exact_mod_cast h.1 ν hν⟩
  have hPev : ∀ τ, P.eval τ = ∑ x ∈ U, P.c x * ee ((x : ℂ) * τ) := fun τ ↦ by
    unfold MockTheta.HarmonicMaass.FinExpSum.eval
    rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := S.image (fun ν : ℚ ↦ (ν : ℝ))))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [MockTheta.HarmonicMaass.FinExpSum.c, hx]
    · intro x _ hx
      simp [MockTheta.HarmonicMaass.FinExpSum.c, hx]
  have hqev : ∀ τ, ∑ x ∈ U, q x * ee ((x : ℂ) * τ) = ∑ ν ∈ S, p ν * ee ((ν : ℂ) * τ) :=
    fun τ ↦ by
    simp only [q]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    rw [ite_eq_left (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hν))]
    push_cast; rfl
  have hDev : ∀ τ, D.eval τ = P.eval τ - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * τ) := fun τ ↦ by
    rw [hPev, ← hqev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    show (P.c x - q x) * _ = _
    ring
  have hD := (MockTheta.HarmonicMaass.singularPart_unique_exponents).1 D (C := |C₁| + |C₂|)
    (ε := min ε₁ ε₂) (y₀ := max y₁ y₂) (lt_min hε₁ hε₂) (fun τ hτ ↦ by
      have hτ1 := (le_max_left _ _).trans hτ
      have hτ2 := (le_max_right _ _).trans hτ
      have hy0 : 0 ≤ τ.im := le_trans (by linarith) hτ1
      have e1 : Real.exp (-ε₁ * τ.im) ≤ Real.exp (-(min ε₁ ε₂) * τ.im) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_left ε₁ ε₂])
      have e2 : Real.exp (-ε₂ * τ.im) ≤ Real.exp (-(min ε₁ ε₂) * τ.im) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_right ε₁ ε₂])
      rw [hDev]
      have htri : ‖P.eval τ - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * τ)‖ ≤
          ‖MockTheta.HarmonicMaass.slashR (1 / 2) E A τ - P.eval τ‖ +
          ‖MockTheta.HarmonicMaass.slashR (1 / 2) E A τ - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * τ)‖ := by
        rw [← norm_neg (MockTheta.HarmonicMaass.slashR (1 / 2) E A τ - P.eval τ)]
        refine (norm_add_le _ _).trans_eq' ?_
        congr 1; ring
      have hb1 := hb₁ τ hτ1
      have hb2 := hb₂ τ hτ2
      have hp1 : 0 ≤ Real.exp (-ε₁ * τ.im) := (Real.exp_pos _).le
      have hp2 : 0 ≤ Real.exp (-ε₂ * τ.im) := (Real.exp_pos _).le
      calc _ ≤ _ := htri
        _ ≤ C₁ * Real.exp (-ε₁ * τ.im) + C₂ * Real.exp (-ε₂ * τ.im) := add_le_add hb1 hb2
        _ ≤ |C₁| * Real.exp (-(min ε₁ ε₂) * τ.im) + |C₂| * Real.exp (-(min ε₁ ε₂) * τ.im) :=
          add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self C₁) hp1).trans
              (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)))
            ((mul_le_mul_of_nonneg_right (le_abs_self C₂) hp2).trans
              (mul_le_mul_of_nonneg_left e2 (abs_nonneg _)))
        _ = _ := by ring)
  have h0 := hD ν₀ (Finset.mem_union_left _ hν₀)
  change P.c ν₀ - q ν₀ = 0 at h0
  have hPc : P.c ν₀ = P.coeff ν₀ := by simp [MockTheta.HarmonicMaass.FinExpSum.c, hν₀]
  have hq : q ν₀ ≠ 0 := by rw [← sub_eq_zero.1 h0, hPc]; exact hcoef
  obtain ⟨ν, hν, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  by_cases hνx : (ν : ℝ) = ν₀
  · rw [ite_eq_left hνx] at hne
    refine ⟨ν, hν, ?_, hne⟩
    have : (ν : ℝ) < 0 := hνx ▸ hν₀neg
    exact_mod_cast this
  · rw [ite_eq_right hνx] at hne; exact absurd rfl hne

/-- `!![1, 0; tL, 1] ∈ Γ(L)`. -/
private def peLower (L : ℕ) (t : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; t * L, 1], by simp [Matrix.det_fin_two]⟩

/-- `!![1, tL; 0, 1] ∈ Γ(L)`. -/
private def peUpper (L : ℕ) (t : ℤ) : SL(2, ℤ) :=
  ⟨!![1, t * L; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma peLower_mem (L : ℕ) (t : ℤ) : peLower L t ∈ CongruenceSubgroup.Gamma L := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [peLower]

private lemma peUpper_mem (L : ℕ) (t : ℤ) : peUpper L t ∈ CongruenceSubgroup.Gamma L := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [peUpper]

private lemma peLower_mul (L : ℕ) (t : ℤ) (A : SL(2, ℤ)) :
    (peLower L t * A) 0 0 = A 0 0 ∧ (peLower L t * A) 1 0 = t * L * A 0 0 + A 1 0 := by
  have h : ((peLower L t : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; t * L, 1] := rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, h]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma peUpper_mul (L : ℕ) (t : ℤ) (A : SL(2, ℤ)) :
    (peUpper L t * A) 0 0 = A 0 0 + t * L * A 1 0 ∧ (peUpper L t * A) 1 0 = A 1 0 := by
  have h : ((peUpper L t : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, t * L; 0, 1] := rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, h]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Transport of nonconstancy along `g ∈ Γ(L)`. -/
private lemma pe_left {L : ℕ} (E : ℂ → ℂ)
    (hmem : E ∈ MockTheta.HarmonicMaass.harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma L) nuTheta)
    {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma L) {A : SL(2, ℤ)}
    (hA : PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) A) : PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) (g * A) := by
  obtain ⟨c, hc, hrel⟩ := MockTheta.HarmonicMaass.slashR_transport hmem.2.1 hg A
  refine pe_transport_left _ hc (fun w ↦ ?_) hA
  rw [pe_slash_eq, pe_slash_eq]
  exact hrel _ w.coe_im_pos

/-- A cusp with nonconstant principal part and positive upper-left entry. -/
private lemma pe_pos {L : ℕ} (hLpos : 0 < L) (E : ℂ → ℂ)
    (hmem : E ∈ MockTheta.HarmonicMaass.harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma L) nuTheta)
    {A₀ : SL(2, ℤ)} (hA₀ : PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) A₀) :
    ∃ B : SL(2, ℤ), PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) B ∧ 0 < B 0 0 := by
  have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
  obtain ⟨A₁, hA₁, hc₁⟩ : ∃ A₁ : SL(2, ℤ), PPNonconst (fun τ : ℍ ↦ E (τ : ℂ)) A₁ ∧ A₁ 1 0 ≠ 0 := by
    by_cases h0 : A₀ 1 0 = 0
    · refine ⟨peLower L 1 * A₀, pe_left E hmem (peLower_mem L 1) hA₀, ?_⟩
      rw [(peLower_mul L 1 A₀).2, h0, add_zero, one_mul]
      have hdet := A₀.2
      rw [Matrix.det_fin_two, h0] at hdet
      have ha : A₀ 0 0 ≠ 0 := by intro h; rw [h] at hdet; simp at hdet
      exact mul_ne_zero (by omega) ha
    · exact ⟨A₀, hA₀, h0⟩
  set a := A₁ 0 0
  set c := A₁ 1 0
  refine ⟨peUpper L (c * (|a| + 1)) * A₁, pe_left E hmem (peUpper_mem L _) hA₁, ?_⟩
  rw [(peUpper_mul L _ A₁).1]
  have hc2 : 1 ≤ c * c := by
    rcases lt_or_gt_of_ne hc₁ with h | h <;> nlinarith
  have hab : 0 ≤ |a| + a := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have h1 : 0 ≤ |a| := abs_nonneg a
  have : c * (|a| + 1) * L * c = (c * c) * L * (|a| + 1) := by ring
  rw [this]
  have h2 : (|a| + 1) ≤ (c * c) * L * (|a| + 1) := by
    have : 1 ≤ (c * c) * L := by nlinarith
    nlinarith
  linarith

/-- **Lemma 7.7.31** (`p6:lem:ppexists`), proof. -/
private theorem exists_nonconstant_principal_part' {L : ℕ} (hLpos : 0 < L) (hL4 : 4 ∣ L)
    (E : ℂ → ℂ) (hE_sm : ContDiffOn ℝ ∞ E {z : ℂ | 0 < z.im})
    (hE_law : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
      E ((γ • τ : ℍ) : ℂ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * E (τ : ℂ))
    (hE_harm : ∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) E (τ : ℂ) = 0)
    (hE_sh : ∃ τ : ℍ, xiHalf E (τ : ℂ) ≠ 0)
    (hE_pp : HasFinitePrincipalParts (fun τ : ℍ ↦ E (τ : ℂ))) :
    Set.Infinite { r : ℚ | 0 < r ∧ r < 1 ∧
      ∀ (σ : SL(2, ℤ)), σ 0 0 = r.num → σ 1 0 = (r.den : ℤ) →
        ∀ (S : Finset ℚ) (p : ℚ → ℂ),
          HasFinitePrincipalPartAt (fun τ : ℍ ↦ E (τ : ℂ)) σ S p →
          ∃ ν ∈ S, ν < 0 ∧ p ν ≠ 0 } := by
  have hmem := pe_mem E hE_sm hE_law hE_harm hE_pp
  obtain ⟨A₀, hA₀⟩ := pe_step1 hLpos E hmem hE_sh
  obtain ⟨B, hB, ha⟩ := pe_pos hLpos E hmem hA₀
  have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
  set a := B 0 0
  set c := B 1 0
  -- the cusps `B_n = !![1,0; m L, 1] B`, `m = n + |c| + 2`
  let m : ℕ → ℤ := fun n ↦ (n : ℤ) + |c| + 2
  let Bn : ℕ → SL(2, ℤ) := fun n ↦ peLower L (m n) * B
  let d : ℕ → ℤ := fun n ↦ m n * L * a + c
  have hBn00 : ∀ n, Bn n 0 0 = a := fun n ↦ (peLower_mul L _ B).1
  have hBn10 : ∀ n, Bn n 1 0 = d n := fun n ↦ (peLower_mul L _ B).2
  have hd : ∀ n, a < d n := fun n ↦ by
    have hn0 : (0 : ℤ) ≤ n := by positivity
    have hm : |c| + 2 ≤ m n := by simp only [m]; linarith
    have hc : -|c| ≤ c := neg_abs_le c
    have hc0 : 0 ≤ |c| := abs_nonneg c
    have hmpos : 0 ≤ m n := by linarith
    have h1 : m n * 1 ≤ m n * L := mul_le_mul_of_nonneg_left hL1 hmpos
    have ha1 : (1 : ℤ) ≤ a := ha
    have h2 : m n * L * 1 ≤ m n * L * a := mul_le_mul_of_nonneg_left ha1 (by nlinarith)
    have h3 : m n * a ≤ m n * L * a := by nlinarith
    have h4 : (|c| + 2) * a ≤ m n * a := mul_le_mul_of_nonneg_right hm ha.le
    simp only [d]; nlinarith
  have hcop : ∀ n, a.natAbs.Coprime (d n).natAbs := fun n ↦ by
    have hdet := (Bn n).2
    rw [Matrix.det_fin_two, hBn00, hBn10] at hdet
    have : IsCoprime a (d n) := ⟨Bn n 1 1, -(Bn n 0 1), by linarith⟩
    have h := Int.isCoprime_iff_gcd_eq_one.1 this
    rwa [Int.gcd_eq_natAbs] at h
  have hdpos : ∀ n, 0 < d n := fun n ↦ lt_trans ha (hd n)
  let r : ℕ → ℚ := fun n ↦ (a : ℚ) / (d n : ℚ)
  have hnum : ∀ n, (r n).num = a := fun n ↦ Rat.num_div_eq_of_coprime (hdpos n) (hcop n)
  have hden : ∀ n, ((r n).den : ℤ) = d n := fun n ↦ Rat.den_div_eq_of_coprime (hdpos n) (hcop n)
  refine Set.infinite_of_injective_forall_mem (f := r) (fun n n' hnn ↦ ?_) (fun n ↦ ?_)
  · have h := hden n
    rw [hnn, hden n'] at h
    simp only [d, m] at h
    have hane : (L : ℤ) * a ≠ 0 := by positivity
    have : ((n' : ℤ) - n) * (L * a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · omega
    · exact absurd h1 hane
  · have hdq : (0 : ℚ) < d n := by exact_mod_cast hdpos n
    have haq : (0 : ℚ) < a := by exact_mod_cast ha
    refine ⟨div_pos haq hdq, (div_lt_one hdq).2 (by exact_mod_cast hd n), fun σ h00 h10 ↦ ?_⟩
    rw [hnum] at h00
    rw [hden] at h10
    exact pe_same_column _ (h00.trans (hBn00 n).symm) (h10.trans (hBn10 n).symm)
      (pe_left E hmem (peLower_mem L _) hB)



end PP731

/-- **Lemma 7.7.31** (`p6:lem:ppexists`). Any smooth `E : ℍ → ℂ` with `Γ(L)` theta-multiplier
law (`4 ∣ L`), `Δ_{1/2} E = 0`, `ξ_{1/2} E ≠ 0`, and finite principal parts at all cusps has a
nonconstant principal part at infinitely many rationals `r ∈ (0, 1)`. -/
theorem exists_nonconstant_principal_part {L : ℕ} (hLpos : 0 < L) (hL4 : 4 ∣ L)
    (E : ℂ → ℂ) (hE_sm : ContDiffOn ℝ ∞ E {z : ℂ | 0 < z.im})
    (hE_law : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
      E ((γ • τ : ℍ) : ℂ) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * E (τ : ℂ))
    (hE_harm : ∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) E (τ : ℂ) = 0)
    (hE_sh : ∃ τ : ℍ, xiHalf E (τ : ℂ) ≠ 0)
    (hE_pp : HasFinitePrincipalParts (fun τ : ℍ ↦ E (τ : ℂ))) :
    Set.Infinite { r : ℚ | 0 < r ∧ r < 1 ∧
      ∀ (σ : SL(2, ℤ)), σ 0 0 = r.num → σ 1 0 = (r.den : ℤ) →
        ∀ (S : Finset ℚ) (p : ℚ → ℂ),
          HasFinitePrincipalPartAt (fun τ : ℍ ↦ E (τ : ℂ)) σ S p →
          ∃ ν ∈ S, ν < 0 ∧ p ν ≠ 0 } := by
  exact exists_nonconstant_principal_part' hLpos hL4 E hE_sm hE_law hE_harm hE_sh hE_pp

/-- Admissible pair `(E, h)` at level `L₀` (Corollary `7.7.33(c)`). -/
def AdmissiblePair (L₀ : ℕ) (E h : ℂ → ℂ) : Prop :=
  0 < L₀ ∧ 4 ∣ L₀ ∧
  ContDiffOn ℝ ∞ E {z : ℂ | 0 < z.im} ∧
  (∀ γ ∈ CongruenceSubgroup.Gamma L₀, ∀ τ : ℍ,
    E ((γ • τ : ℍ) : ℂ) =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * E (τ : ℂ)) ∧
  (∀ τ : ℍ, MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) E (τ : ℂ) = 0) ∧
  (∃ τ : ℍ, xiHalf E (τ : ℂ) ≠ 0) ∧
  HasFinitePrincipalParts (fun τ : ℍ ↦ E (τ : ℂ)) ∧
  DifferentiableOn ℂ h {z : ℂ | 0 < z.im} ∧
  (∀ r : ℚ, ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
    ‖E (radialTau r ht : ℂ) - h (radialTau r ht : ℂ)‖ ≤ B)

/-! ### Proof of row 7.7.33 (`p6:cor:normtransfer`) -/

section NT733
open Complex Real Filter Topology Matrix Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open MockTheta.LerchSums (sqrtBranch unaryTheta Rab verticalRayIntegral casimirHalf wirtingerUBar)
open MockTheta.ThirdOrder (xiHalf thirdOrder thirdOrderCompletion thirdOrderEichler)
open MockTheta.SeventhOrder (zeta F7 H7 G7)
open MockTheta.FifthOrder.Fifth (H51 H52 G51 G52)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP extJacobiSym)
open MockTheta.ThirdSeventhVectors.Third (addHalfUHP E_chi E_rho E_b E_nu hHat_f hHat_omega)
open MockTheta.ThirdSeventhVectors.Fifth
  (hHat_f0 hHat_f1 hHat_F0 hHat_F1 hHat_phi0 hHat_phi1 hHat_psi0 hHat_psi1 hHat_chi0 hHat_chi1)

private lemma nt_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

/-- `ĥ_M` (as `completionC`) is smooth on `ℍ`. -/
private theorem nt_smooth (M : TwentyFn) : ContDiffOn ℝ ∞ (completionC M) {z : ℂ | 0 < z.im} := by
  have hN := (AdmissibleCompletion.nonhol_series.2.1 (nonholPart M) (nonholPart_typeN M)).1
  have hh : ContDiffOn ℝ ∞ M.holoPart {z : ℂ | 0 < z.im} :=
    ((shadow_explicit M).1.contDiffOn nt_open).restrict_scalars ℝ
  have he : completionC M = fun z ↦ M.holoPart z + nonholPart M z := by
    funext z; unfold nonholPart; ring
  rw [he]; exact hh.add hN

private lemma nt_gamma_le {K L : ℕ} (h : K ∣ L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma L) : γ ∈ CongruenceSubgroup.Gamma K := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  set f := ZMod.castHom h (ZMod K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_intCast f, h1, map_one]
  · rw [← map_intCast f, h2, map_zero]
  · rw [← map_intCast f, h3, map_zero]
  · rw [← map_intCast f, h4, map_one]

private lemma nt_ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  simp only [ee, mul_add, Complex.exp_add]

private lemma nt_ee_int (k : ℤ) : ee (k : ℂ) = 1 := by
  simp only [ee]
  rw [show 2 * π * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma nt_cC (M : TwentyFn) (τ : ℍ) : completionC M (τ : ℂ) = completion M τ := by
  unfold completionC; split_ifs with h
  · rfl
  · exact absurd τ.im_pos h

private lemma nt_cCL (M : TwentyFn) {L : ℕ} (hL : 0 < L) (τ : ℍ) :
    completionC M ((L : ℂ) * (τ : ℂ)) = completion M (scaleUHP L hL τ) := by
  rw [← nt_cC]; rfl

private lemma nt_norm_dilate (S : ℂ → ℂ) (γ : ℚ) (c : ℂ) {L : ℕ} (hL : 0 < L) (τ : ℍ) :
    normalisedH S ((L : ℚ) * γ) L c τ = normalisedH S γ 1 c (scaleUHP L hL τ) := by
  unfold normalisedH
  have hs : ((scaleUHP L hL τ : ℍ) : ℂ) = (L : ℂ) * (τ : ℂ) := rfl
  rw [hs]; push_cast
  congr 2 <;> ring_nf

private lemma nt_shift (S : ℂ → ℂ) (γ : ℚ) (c : ℂ) (n : ℤ) (w w' : ℍ)
    (h : (w : ℂ) = (w' : ℂ) + (n : ℂ)) :
    normalisedH S γ 1 c w = ee ((γ : ℂ) * (n : ℂ)) * normalisedH S γ 1 c w' := by
  unfold normalisedH
  rw [h]
  have h1 : ee (((1 : ℕ) : ℂ) * ((w' : ℂ) + (n : ℂ))) = ee (((1 : ℕ) : ℂ) * (w' : ℂ)) := by
    rw [Nat.cast_one, one_mul, one_mul, nt_ee_add, nt_ee_int, mul_one]
  rw [h1, mul_add, nt_ee_add]; ring

private lemma nt_holo (M : TwentyFn) (τ : ℍ) :
    M.holoPart (τ : ℂ) = normalisedH M.series M.gammaExp 1 M.constShift τ := by
  unfold TwentyFn.holoPart normalisedH; simp

private lemma nt_cutter_smul {k2 : ℤ} {g : ℍ → ℂ} (hg : WeaklyHolomorphicCutter k2 g) (a : ℂ) :
    WeaklyHolomorphicCutter k2 (fun τ ↦ a * g τ) := by
  obtain ⟨hd, N', hN', h4, hlaw, hexp⟩ := hg
  refine ⟨?_, N', hN', h4, fun A hA τ => ?_, fun σ => ?_⟩
  · have := hd.const_mul a
    refine this.congr fun z hz => ?_
    have hz' : 0 < z.im := hz
    simp only [hz', dite_true]
  · show a * g (A • τ) = _ * (a * g τ)
    rw [hlaw A hA τ]; ring
  · obtain ⟨rσ, b, hb⟩ := hexp σ
    refine ⟨rσ, fun n ↦ a * b n, fun w => ?_⟩
    have := (hb w).mul_left a
    unfold slashHalfInt at this ⊢
    convert this using 1
    · funext n; ring
    · ring

private lemma nt_radial_coe (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ((radialTau r ht : ℍ) : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl

/-- Radial bound for `N_M(K τ)` along `τ_t = r + i t/(2π)`. -/
private lemma nt_bound (M : TwentyFn) {K : ℕ} (hK : 0 < K) (r : ℚ) :
    ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ‖nonholPart M ((K : ℂ) * (radialTau r ht : ℂ))‖ ≤ B := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  obtain ⟨B, hB⟩ := (nonholPart_radial_limit M r hKq).2
  refine ⟨B, 2 * π, by positivity, fun t ht htl => ?_⟩
  have hs : 0 < t / (2 * π) := by positivity
  have hs1 : t / (2 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact htl.le
  have := hB _ hs hs1
  rw [nt_radial_coe]
  simpa using this

private theorem normalisation_transfer' (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L) :
    AdmissiblePair M.levelK (completionC M) M.holoPart ∧
    AdmissiblePair (L ^ 2) (fun z ↦ completionC M ((L : ℂ) * z))
      (fun z ↦ M.holoPart ((L : ℂ) * z)) ∧
    (∀ r : ℚ,
      IsExponentialSingularityUHP (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r ↔
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) ((L : ℚ) * r)) ∧
    (∀ (r r' : ℚ) (n : ℤ), (L : ℚ) * r = r' + (n : ℚ) →
      ∀ (k2 : ℤ) (θ : ℍ → ℂ) (lim : ℂ),
        WeaklyHolomorphicCutter k2 θ →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 M.constShift (radialTau r' ht) - θ (radialTau r' ht)
          else 0) (𝓝[>] 0) (𝓝 lim) →
        let θtilde : ℍ → ℂ := fun τ ↦
          ee ((M.gammaExp : ℂ) * (n : ℂ)) *
            θ ⟨(L : ℂ) * (τ : ℂ) - (n : ℂ), by
              have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
              simpa [Complex.mul_im] using mul_pos hL' τ.im_pos⟩
        WeaklyHolomorphicCutter k2 θtilde ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θtilde (radialTau r ht)
          else 0) (𝓝[>] 0) (𝓝 (ee ((M.gammaExp : ℂ) * (n : ℂ)) * lim))) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have h4K : 4 ∣ M.levelK := (completion_level M).1
  have hKpos : 0 < M.levelK := by cases M <;> decide
  have h4L : 4 ∣ L := dvd_trans h4K hKL
  have hlawK := (completion_level M).2.2.1
  have hmemH := completion_dilate_mem_H M hLpos hKL
  -- (a)
  have hA : AdmissiblePair M.levelK (completionC M) M.holoPart := by
    refine ⟨hKpos, h4K, nt_smooth M, fun γ hγ τ => ?_, fun τ => (completion_harmonic M one_pos τ).1,
      ?_, ?_, (shadow_explicit M).1, fun r => ?_⟩
    · rw [nt_cC, nt_cC]; exact hlawK γ hγ τ
    · obtain ⟨τ0, hτ0⟩ := shadow_ne_zero M
      exact ⟨τ0, by rw [(shadow_explicit M).2.2.2.2 τ0]; exact hτ0⟩
    · have := (completion_hasFinitePrincipalParts M one_pos).1
      convert this using 1
      funext τ; exact nt_cC M τ
    · obtain ⟨B, t₀, ht₀, hB⟩ := nt_bound M one_pos r
      refine ⟨B, t₀, ht₀, fun t ht htl => ?_⟩
      have := hB t ht htl
      simpa [nonholPart] using this
  -- (b)
  have hB : AdmissiblePair (L ^ 2) (fun z ↦ completionC M ((L : ℂ) * z))
      (fun z ↦ M.holoPart ((L : ℂ) * z)) := by
    refine ⟨by positivity, dvd_trans h4L (dvd_pow_self L two_ne_zero), hmemH.2.1.1,
      fun γ hγ τ => ?_, fun τ => (completion_harmonic M hLpos τ).2, hmemH.2.2.2.1, ?_, ?_,
      fun r => ?_⟩
    · have hlawL : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ,
          completion M (γ • τ) =
            nuTheta γ ^ (1 : ℤ) * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (1 : ℤ) *
              completion M τ := by
        intro γ hγ τ
        rw [zpow_one, zpow_one]
        exact hlawK γ (nt_gamma_le hKL hγ) τ
      have hγ1 : γ ∈ CongruenceSubgroup.Gamma1 (L ^ 2) := by
        rw [CongruenceSubgroup.Gamma_mem] at hγ
        simp_all [CongruenceSubgroup.Gamma1_mem]
      have hd := dilate_law_Gamma1 hLpos h4L 1 (completion M) hlawL γ hγ1 τ
      simp only [zpow_one] at hd
      show completionC M ((L : ℂ) * ((γ • τ : ℍ) : ℂ)) = _ * completionC M ((L : ℂ) * (τ : ℂ))
      rw [nt_cCL M hLpos, nt_cCL M hLpos]; exact hd
    · have := (completion_hasFinitePrincipalParts M hLpos).2
      convert this using 1
      funext τ; exact nt_cCL M hLpos τ
    · refine (shadow_explicit M).1.comp ((differentiableOn_const _).mul differentiableOn_id)
        (fun z (hz : 0 < z.im) => ?_)
      show 0 < ((L : ℂ) * z).im
      simpa using mul_pos hLr hz
    · obtain ⟨B, t₀, ht₀, hB⟩ := nt_bound M hLpos r
      refine ⟨B, t₀, ht₀, fun t ht htl => ?_⟩
      have := hB t ht htl
      simpa [nonholPart] using this
  have hfun : normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift =
      fun τ ↦ normalisedH M.series M.gammaExp 1 M.constShift (scaleUHP L hLpos τ) := by
    funext τ; exact nt_norm_dilate _ _ _ hLpos τ
  refine ⟨hA, hB, fun r => ?_, ?_⟩
  · rw [hfun]
    exact (radial_dilate (normalisedH M.series M.gammaExp 1 M.constShift) hLpos r).2.2.2
  · intro r r' n hr k2 θ lim hθ hlim θtilde
    set c := ee ((M.gammaExp : ℂ) * (n : ℂ)) with hc
    have hrC : (L : ℂ) * (r : ℂ) = (r' : ℂ) + (n : ℂ) := by
      have := congrArg (fun q : ℚ ↦ (q : ℂ)) hr
      push_cast at this; exact this
    constructor
    · have h1 := (cutterClass_closed hθ hLpos (-n)).2.2
      have h2 := (cutterClass_closed h1 hLpos 0).1
      have h3 := nt_cutter_smul h2 c
      convert h3 using 2 with τ
      show c * θ _ = c * θ _
      congr 2
    · -- pointwise identity
      have hpt : ∀ (t : ℝ) (ht : 0 < t),
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θtilde (radialTau r ht) =
          c * (normalisedH M.series M.gammaExp 1 M.constShift
              (radialTau r' (mul_pos hLr ht)) - θ (radialTau r' (mul_pos hLr ht))) := by
        intro t ht
        have hw : ((scaleUHP L hLpos (radialTau r ht) : ℍ) : ℂ) =
            ((radialTau r' (mul_pos hLr ht) : ℍ) : ℂ) + (n : ℂ) := by
          show (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) = _
          rw [nt_radial_coe, nt_radial_coe, mul_add, hrC]
          push_cast; ring
        rw [nt_norm_dilate _ _ _ hLpos, nt_shift _ _ _ n _ _ hw]
        have hθ' : θtilde (radialTau r ht) = c * θ (radialTau r' (mul_pos hLr ht)) := by
          show c * θ _ = _
          congr 2
          apply UpperHalfPlane.ext
          show (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) - (n : ℂ) = _
          rw [nt_radial_coe, nt_radial_coe, mul_add, hrC]
          push_cast; ring
        rw [hθ']; ring
      have hmap : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_pos hLr ht
      have hcomp := (hlim.comp hmap).const_mul c
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp, ht, mul_pos hLr ht, dite_true]
      exact (hpt t ht).symm



end NT733

/-- **Corollary 7.7.33** (`p6:cor:normtransfer`). Transfer between the table normalisation `(γ, 1)`
and any dilated normalisation `(L γ, L)` (`M.levelK ∣ L`): admissibility, `(R1)` equivalence,
and `(R2)` transfer. -/
theorem normalisation_transfer (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L) :
    AdmissiblePair M.levelK (completionC M) M.holoPart ∧
    AdmissiblePair (L ^ 2) (fun z ↦ completionC M ((L : ℂ) * z))
      (fun z ↦ M.holoPart ((L : ℂ) * z)) ∧
    (∀ r : ℚ,
      IsExponentialSingularityUHP (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r ↔
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) ((L : ℚ) * r)) ∧
    (∀ (r r' : ℚ) (n : ℤ), (L : ℚ) * r = r' + (n : ℚ) →
      ∀ (k2 : ℤ) (θ : ℍ → ℂ) (lim : ℂ),
        WeaklyHolomorphicCutter k2 θ →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 M.constShift (radialTau r' ht) - θ (radialTau r' ht)
          else 0) (𝓝[>] 0) (𝓝 lim) →
        let θtilde : ℍ → ℂ := fun τ ↦
          ee ((M.gammaExp : ℂ) * (n : ℂ)) *
            θ ⟨(L : ℂ) * (τ : ℂ) - (n : ℂ), by
              have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
              simpa [Complex.mul_im] using mul_pos hL' τ.im_pos⟩
        WeaklyHolomorphicCutter k2 θtilde ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θtilde (radialTau r ht)
          else 0) (𝓝[>] 0) (𝓝 (ee ((M.gammaExp : ℂ) * (n : ℂ)) * lim))) := by
  exact normalisation_transfer' M hLpos hKL

/-! ### Row 7.7.3: Master theorem — all 17 (and `ω, ρ, ν`) are mock modular (`p6:thm:master`) -/

/-! ### Proof of row 7.7.3 (`p6:thm:master`) -/

section Master773
open Complex Real Filter Topology Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate ContDiff
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.LerchSums (sqrtBranch unaryTheta unaryThetaTerm Rab verticalRayIntegral wirtingerUBar)
open MockTheta.ThirdOrder (xiHalf)

private theorem ms_norm_term (a b : ℝ) (n : ℤ) (w : ℂ) :
    ‖unaryThetaTerm a b n w‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) := by
  unfold unaryThetaTerm
  set ν : ℝ := (n : ℝ) + a
  have he : (π : ℂ) * I * (ν : ℂ) ^ 2 * w + 2 * π * I * (ν : ℂ) * (b : ℂ) =
      ((-π * ν ^ 2 * w.im : ℝ) : ℂ) + I * ((π * ν ^ 2 * w.re + 2 * π * ν * b : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [mul_re, mul_im] <;> ring
  have hre : (((-π * ν ^ 2 * w.im : ℝ) : ℂ) + I * ((π * ν ^ 2 * w.re + 2 * π * ν * b : ℝ) : ℂ)).re =
      -π * ν ^ 2 * w.im := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, he, hre]

/-- Decay of `g_{a,b}` high up: `|g_{a,b}(w)| ≤ C e^{-π a*² Im w}` for `Im w ≥ δ`. -/
private theorem ms_uth_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, δ ≤ w.im →
      ‖unaryTheta a b w‖ ≤ C * Real.exp (-π * (min a (1 - a)) ^ 2 * w.im) := by
  set s := min a (1 - a)
  have hs : ∀ n : ℤ, s ≤ |(n : ℝ) + a| := fun n => by
    rcases le_or_gt 0 n with h | h
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      exact le_trans (min_le_left _ _) (by linarith)
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_right _ _) (by linarith)
  have hδI : 0 < ((δ : ℂ) * I).im := by simpa using hδ
  have hsum := MockTheta.LerchSums.unaryTheta_summable a b hδI
  set S := ∑' n : ℤ, ‖unaryThetaTerm a b n ((δ : ℂ) * I)‖
  refine ⟨S * Real.exp (π * s ^ 2 * δ), by positivity, fun w hw => ?_⟩
  have hw0 : 0 < w.im := lt_of_lt_of_le hδ hw
  have hle : ∀ n : ℤ, ‖unaryThetaTerm a b n w‖ ≤
      ‖unaryThetaTerm a b n ((δ : ℂ) * I)‖ * Real.exp (-π * s ^ 2 * (w.im - δ)) := by
    intro n
    rw [ms_norm_term, ms_norm_term]
    have h1 := hs n
    have h2 : s ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
      rw [← sq_abs ((n : ℝ) + a)]; exact pow_le_pow_left₀ (by positivity) h1 2
    have hδim : ((δ : ℂ) * I).im = δ := by simp
    have hexp : Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) ≤
        Real.exp (-π * ((n : ℝ) + a) ^ 2 * ((δ : ℂ) * I).im) *
          Real.exp (-π * s ^ 2 * (w.im - δ)) := by
      rw [← Real.exp_add, hδim]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 h2)) (sub_nonneg.2 hw)]
    calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im)
        ≤ |(n : ℝ) + a| * (Real.exp (-π * ((n : ℝ) + a) ^ 2 * ((δ : ℂ) * I).im) *
          Real.exp (-π * s ^ 2 * (w.im - δ))) := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = _ := by ring
  have hsum2 := MockTheta.LerchSums.unaryTheta_summable a b (show 0 < w.im from hw0)
  calc ‖unaryTheta a b w‖ ≤ ∑' n : ℤ, ‖unaryThetaTerm a b n w‖ :=
        norm_tsum_le_tsum_norm hsum2
    _ ≤ ∑' n : ℤ, ‖unaryThetaTerm a b n ((δ : ℂ) * I)‖ * Real.exp (-π * s ^ 2 * (w.im - δ)) :=
        hsum2.tsum_le_tsum hle (hsum.mul_right _)
    _ = S * Real.exp (π * s ^ 2 * δ) * Real.exp (-π * s ^ 2 * w.im) := by
        rw [tsum_mul_right, mul_assoc S, ← Real.exp_add]; congr 2; ring

private theorem ms_sqrtBranch_pos {x : ℝ} (hx : 0 ≤ x) : sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [LerchSums.sqrtBranch, Complex.sqrt]
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx,
    Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

/-- A brick `c R_{a,b}(m τ + r)`. -/
private structure Bk3 where
  c : ℂ
  a : ℝ
  b : ℝ
  m : ℝ
  r : ℝ

private def Bk3.Valid (B : Bk3) : Prop := 0 < B.a ∧ B.a < 1 ∧ 0 < B.m

private noncomputable def Bk3.R (B : Bk3) (τ : ℂ) : ℂ := B.c * Rab B.a B.b ((B.m : ℂ) * τ + (B.r : ℂ))

private noncomputable def Bk3.th (B : Bk3) (τ : ℂ) : ℂ :=
  -((Real.sqrt (2 * B.m) : ℝ) : ℂ) * conj B.c * unaryTheta B.a B.b ((B.m : ℂ) * τ + (B.r : ℂ))

private noncomputable def bSum3 (L : List Bk3) (τ : ℂ) : ℂ := (L.map fun B ↦ B.R τ).sum
private noncomputable def tSum3 (L : List Bk3) (τ : ℂ) : ℂ := (L.map fun B ↦ B.th τ).sum

/-- The integrand of `g*` is integrable for one brick. -/
private theorem ms_brick_int {B : Bk3} (hB : B.Valid) (τ : ℍ) :
    IntegrableOn (fun s : ℝ ↦ holoConj B.th (-conj (τ : ℂ) + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi 0) := by
  obtain ⟨ha0, ha1, hm⟩ := hB
  set y := (τ : ℂ).im with hy
  have hy0 : 0 < y := τ.coe_im_pos
  have hline : ∀ s : ℝ, ((τ : ℂ) + (s : ℂ) * I).im = y + s := fun s => by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  obtain ⟨C, hC0, hC⟩ := ms_uth_bound ha0 ha1 B.b (mul_pos hm hy0)
  set β := π * (min B.a (1 - B.a)) ^ 2 * B.m
  have hβ : 0 < β := by
    have : 0 < min B.a (1 - B.a) := lt_min ha0 (by linarith)
    positivity
  have hpt : ∀ s : ℝ, 0 < s →
      holoConj B.th (-conj (τ : ℂ) + (s : ℂ) * I) /
        sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ))) =
      conj (B.th ((τ : ℂ) + (s : ℂ) * I)) / ((Real.sqrt (2 * y + s) : ℝ) : ℂ) := by
    intro s hs
    have h1 : -conj (-conj (τ : ℂ) + (s : ℂ) * I) = (τ : ℂ) + (s : ℂ) * I := by
      apply Complex.ext <;> simp; ring
    have h2 : -I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)) = ((2 * y + s : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [hy, UpperHalfPlane.coe_im]; simp; ring
      · simp
    unfold holoConj
    rw [h1, h2, ms_sqrtBranch_pos (by positivity)]
  have hg_int : IntegrableOn (fun s : ℝ ↦
      conj (B.th ((τ : ℂ) + (s : ℂ) * I)) / ((Real.sqrt (2 * y + s) : ℝ) : ℂ)) (Ioi 0) := by
    have hdiff : DifferentiableOn ℂ B.th {z : ℂ | 0 < z.im} := by
      have := (Rab_scaled_xi (b := B.b) (r := B.r) ha0 ha1 hm B.c).2.1
      exact this
    have hcont : ContinuousOn (fun s : ℝ ↦
        conj (B.th ((τ : ℂ) + (s : ℂ) * I)) / ((Real.sqrt (2 * y + s) : ℝ) : ℂ)) (Ioi 0) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hmem : (τ : ℂ) + (s : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
        show 0 < ((τ : ℂ) + (s : ℂ) * I).im; rw [hline]; linarith
      have hc1 : ContinuousAt (fun s : ℝ ↦ B.th ((τ : ℂ) + (s : ℂ) * I)) s :=
        ((hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          hmem)).continuousAt).comp (x := s) (f := fun s : ℝ ↦ (τ : ℂ) + (s : ℂ) * I)
          (by fun_prop)
      have hne : ((Real.sqrt (2 * y + s) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by linarith)).ne'
      exact ((Complex.continuous_conj.continuousAt.comp hc1).div
        (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_sqrt.continuousAt.comp (by fun_prop))) hne).continuousWithinAt
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hβ).const_mul
      (Real.sqrt (2 * B.m) * ‖B.c‖ * C * Real.exp (-β * y) / Real.sqrt (2 * y)))
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    have hsq : Real.sqrt (2 * y) ≤ Real.sqrt (2 * y + s) := Real.sqrt_le_sqrt (by linarith)
    have hsq0 : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.2 (by linarith)
    have him : ((B.m : ℂ) * ((τ : ℂ) + (s : ℂ) * I) + (B.r : ℂ)).im = B.m * (y + s) := by
      simp [hy]
    have hb := hC ((B.m : ℂ) * ((τ : ℂ) + (s : ℂ) * I) + (B.r : ℂ)) (by
      rw [him]; nlinarith)
    rw [him] at hb
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    unfold Bk3.th
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_conj]
    have he : Real.exp (-π * (min B.a (1 - B.a)) ^ 2 * (B.m * (y + s))) =
        Real.exp (-β * y) * Real.exp (-β * s) := by
      rw [← Real.exp_add]; congr 1; simp only [β]; ring
    rw [he] at hb
    have hnum : Real.sqrt (2 * B.m) * ‖B.c‖ *
        ‖unaryTheta B.a B.b ((B.m : ℂ) * ((τ : ℂ) + (s : ℂ) * I) + (B.r : ℂ))‖ ≤
        Real.sqrt (2 * B.m) * ‖B.c‖ * (C * (Real.exp (-β * y) * Real.exp (-β * s))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    calc Real.sqrt (2 * B.m) * ‖B.c‖ *
          ‖unaryTheta B.a B.b ((B.m : ℂ) * ((τ : ℂ) + (s : ℂ) * I) + (B.r : ℂ))‖ /
          Real.sqrt (2 * y + s)
        ≤ Real.sqrt (2 * B.m) * ‖B.c‖ * (C * (Real.exp (-β * y) * Real.exp (-β * s))) /
          Real.sqrt (2 * y) :=
          div_le_div₀ (by positivity) hnum hsq0 hsq
      _ = _ := by ring
  exact hg_int.congr_fun (fun s hs => (hpt s hs).symm) measurableSet_Ioi

private theorem ms_xi_add {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ)
    (hg : DifferentiableAt ℝ g τ) :
    xiHalf (fun z ↦ f z + g z) τ = xiHalf f τ + xiHalf g τ := by
  unfold xiHalf wirtingerUBar
  rw [show (fun z ↦ f z + g z) = f + g from rfl, fderiv_add hf hg]
  simp only [ContinuousLinearMap.add_apply, map_add, map_div₀, map_mul]
  ring

private theorem ms_ps_add {g₁ g₂ : ℂ → ℂ} (τ : ℂ)
    (h₁ : IntegrableOn (fun s : ℝ ↦ holoConj g₁ (-conj τ + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj τ + (s : ℂ) * I + τ))) (Ioi 0))
    (h₂ : IntegrableOn (fun s : ℝ ↦ holoConj g₂ (-conj τ + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj τ + (s : ℂ) * I + τ))) (Ioi 0)) :
    periodStar (fun z ↦ g₁ z + g₂ z) τ = periodStar g₁ τ + periodStar g₂ τ := by
  unfold periodStar verticalRayIntegral
  have : (fun t : ℝ ↦ holoConj (fun z ↦ g₁ z + g₂ z) (-conj τ + (t : ℂ) * I) /
      sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ))) =
      fun t : ℝ ↦ holoConj g₁ (-conj τ + (t : ℂ) * I) / sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) +
        holoConj g₂ (-conj τ + (t : ℂ) * I) / sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) := by
    funext t; unfold holoConj; rw [map_add, add_div]
  rw [this, integral_add h₁ h₂]
  ring

private theorem ms_list (L : List Bk3) (hL : ∀ B ∈ L, B.Valid) :
    ContDiffOn ℝ ∞ (bSum3 L) {z : ℂ | 0 < z.im} ∧
    DifferentiableOn ℂ (tSum3 L) {z : ℂ | 0 < z.im} ∧
    (∀ τ : ℍ, xiHalf (bSum3 L) (τ : ℂ) = tSum3 L (τ : ℂ)) ∧
    (∀ τ : ℍ, IntegrableOn (fun s : ℝ ↦ holoConj (tSum3 L) (-conj (τ : ℂ) + (s : ℂ) * I) /
      sqrtBranch (-I * (-conj (τ : ℂ) + (s : ℂ) * I + (τ : ℂ)))) (Ioi 0)) ∧
    (∀ τ : ℍ, bSum3 L (τ : ℂ) = periodStar (tSum3 L) (τ : ℂ)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  induction L with
  | nil =>
    have h0 : bSum3 [] = fun _ ↦ 0 := rfl
    have h1 : tSum3 [] = fun _ ↦ 0 := rfl
    refine ⟨by rw [h0]; exact contDiffOn_const, by rw [h1]; exact differentiableOn_const _,
      fun τ => ?_, fun τ => ?_, fun τ => ?_⟩
    · rw [h0, h1]; simp [xiHalf, wirtingerUBar]
    · rw [h1]; simp [holoConj]
    · rw [h0, h1]; simp [periodStar, holoConj, verticalRayIntegral]
  | cons B L ih =>
    obtain ⟨ha, hb, hc, hd, he⟩ := ih fun B' hB' => hL B' (List.mem_cons_of_mem _ hB')
    obtain ⟨ha0, ha1, hm⟩ := hL B List.mem_cons_self
    have hB := Rab_scaled_xi (b := B.b) (r := B.r) ha0 ha1 hm B.c
    obtain ⟨hRa, hRb, hRc, hRd⟩ := hB
    have e1 : bSum3 (B :: L) = fun z ↦ B.R z + bSum3 L z := by
      funext z; simp [bSum3]
    have e2 : tSum3 (B :: L) = fun z ↦ B.th z + tSum3 L z := by
      funext z; simp [tSum3]
    have hRa' : ContDiffOn ℝ ∞ B.R {z : ℂ | 0 < z.im} := hRa
    have hRb' : DifferentiableOn ℂ B.th {z : ℂ | 0 < z.im} := hRb
    have hint := ms_brick_int (B := B) ⟨ha0, ha1, hm⟩
    refine ⟨by rw [e1]; exact hRa'.add ha, by rw [e2]; exact hRb'.add hb, fun τ => ?_,
      fun τ => ?_, fun τ => ?_⟩
    · have hτ : (τ : ℂ) ∈ {z : ℂ | 0 < z.im} := τ.coe_im_pos
      rw [e1, e2, ms_xi_add ((hRa'.differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hτ)) ((ha.differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hτ)), hc τ]
      congr 1
      exact hRc τ
    · rw [e2]
      have := (hint τ).add (hd τ)
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [holoConj, map_add, add_div, Pi.add_apply]
    · rw [e1, e2, ms_ps_add _ (hint τ) (hd τ), ← he τ]
      show B.R (τ : ℂ) + bSum3 L (τ : ℂ) = _
      congr 1
      exact hRd τ

open MockTheta.SeventhOrder (zeta)
private noncomputable def shL3 : TwentyFn → List Bk3
  | .f => [⟨-2, 1 / 6, 0, 3, 0⟩]
  | .phi => [⟨-ee (1 / 48), 1 / 6, 0, 3, 3 / 2⟩]
  | .psi => [⟨(1 / 2 : ℂ) * ee (1 / 48), 1 / 6, 0, 3, 3 / 2⟩]
  | .chi => [⟨-(1 / 2 : ℂ), 1 / 6, 0, 3, 0⟩]
  | .f0 => [⟨-zeta 12, 1 / 30, 5 / 2, 30, 0⟩, ⟨-(zeta 12)⁻¹, 11 / 30, 5 / 2, 30, 0⟩]
  | .f1 => [⟨-zeta 12, 13 / 30, 5 / 2, 30, 0⟩, ⟨-(zeta 12)⁻¹, 23 / 30, 5 / 2, 30, 0⟩]
  | .F0 => [⟨(1 / 2 : ℂ), 19 / 60, 0, 60, 0⟩, ⟨(1 / 2 : ℂ), 29 / 60, 0, 60, 0⟩, ⟨-(1 / 2 : ℂ), 49 / 60, 0, 60, 0⟩, ⟨-(1 / 2 : ℂ), 59 / 60, 0, 60, 0⟩]
  | .F1 => [⟨(1 / 2 : ℂ), 13 / 60, 0, 60, 0⟩, ⟨(1 / 2 : ℂ), 23 / 60, 0, 60, 0⟩, ⟨-(1 / 2 : ℂ), 43 / 60, 0, 60, 0⟩, ⟨-(1 / 2 : ℂ), 53 / 60, 0, 60, 0⟩]
  | .phi0 => [⟨(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ), 19 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ), 29 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * zeta 24, 49 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * (zeta 24)⁻¹, 59 / 60, 5 / 2, 60, 0⟩]
  | .phi1 => [⟨(1 / 2 : ℂ) * zeta 24, 13 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * (zeta 24)⁻¹, 23 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * zeta 24 ^ (-5 : ℤ), 43 / 60, 5 / 2, 60, 0⟩, ⟨(1 / 2 : ℂ) * zeta 24 ^ (5 : ℤ), 53 / 60, 5 / 2, 60, 0⟩]
  | .psi0 => [⟨(1 / 2 : ℂ) * zeta 12, 1 / 30, 5 / 2, 30, 0⟩, ⟨(1 / 2 : ℂ) * (zeta 12)⁻¹, 11 / 30, 5 / 2, 30, 0⟩]
  | .psi1 => [⟨(1 / 2 : ℂ) * zeta 12, 13 / 30, 5 / 2, 30, 0⟩, ⟨(1 / 2 : ℂ) * (zeta 12)⁻¹, 23 / 30, 5 / 2, 30, 0⟩]
  | .chi0 => [⟨(3 / 2 : ℂ), 19 / 60, 0, 60, 0⟩, ⟨(3 / 2 : ℂ), 29 / 60, 0, 60, 0⟩, ⟨-(3 / 2 : ℂ), 49 / 60, 0, 60, 0⟩, ⟨-(3 / 2 : ℂ), 59 / 60, 0, 60, 0⟩]
  | .chi1 => [⟨(3 / 2 : ℂ), 13 / 60, 0, 60, 0⟩, ⟨(3 / 2 : ℂ), 23 / 60, 0, 60, 0⟩, ⟨-(3 / 2 : ℂ), 43 / 60, 0, 60, 0⟩, ⟨-(3 / 2 : ℂ), 53 / 60, 0, 60, 0⟩]
  | .sevF0 => [⟨zeta 84 ^ (-13 : ℤ), 13 / 42, -(1 / 2), 21, 0⟩, ⟨zeta 84, 41 / 42, -(1 / 2), 21, 0⟩]
  | .sevF1 => [⟨zeta 28 ^ (5 : ℤ), 23 / 42, -(3 / 2), 21, 0⟩, ⟨zeta 28 ^ (-9 : ℤ), 37 / 42, -(3 / 2), 21, 0⟩]
  | .sevF2 => [⟨zeta 84 ^ (29 : ℤ), 11 / 42, -(5 / 2), 21, 0⟩, ⟨zeta 84 ^ (-41 : ℤ), 25 / 42, -(5 / 2), 21, 0⟩]
  | .omega => [⟨(zeta 6)⁻¹, 1 / 3, -(1 / 2), 6, 0⟩]
  | .rho => [⟨-(1 / 2 : ℂ) * (zeta 6)⁻¹, 1 / 3, -(1 / 2), 6, 0⟩]
  | .nu => [⟨-(zeta 6)⁻¹, 1 / 3, -(1 / 2), 12, 0⟩]

private theorem ms_valid (M : TwentyFn) : ∀ B ∈ shL3 M, B.Valid := by
  cases M <;> simp [shL3, Bk3.Valid] <;> norm_num

private theorem ms_bricks (M : TwentyFn) : nonholBricks M = bSum3 (shL3 M) := by
  funext τ
  cases M <;> simp [shL3, bSum3, Bk3.R, nonholBricks] <;> ring

private theorem ms_conj_zeta (n : ℕ) : conj (zeta n) = (zeta n)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

private theorem ms_conj_ee48 : conj (ee (1 / 48)) = ee (-(1 / 48)) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_one, map_ofNat]
  ring

private theorem ms_sqrt_sq_mul {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) : Real.sqrt (a ^ 2 * b) = a * Real.sqrt b := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

private theorem ms_s3 : Real.sqrt (2 * 3) = Real.sqrt 6 := by norm_num
private theorem ms_s6 : Real.sqrt (2 * 6) = 2 * Real.sqrt 3 := by
  rw [show (2 * 6 : ℝ) = 2 ^ 2 * 3 by norm_num, ms_sqrt_sq_mul (by norm_num) (by norm_num)]
private theorem ms_s12 : Real.sqrt (2 * 12) = 2 * Real.sqrt 6 := by
  rw [show (2 * 12 : ℝ) = 2 ^ 2 * 6 by norm_num, ms_sqrt_sq_mul (by norm_num) (by norm_num)]
private theorem ms_s30 : Real.sqrt (2 * 30) = 2 * Real.sqrt 15 := by
  rw [show (2 * 30 : ℝ) = 2 ^ 2 * 15 by norm_num, ms_sqrt_sq_mul (by norm_num) (by norm_num)]
private theorem ms_s60 : Real.sqrt (2 * 60) = 2 * Real.sqrt 30 := by
  rw [show (2 * 60 : ℝ) = 2 ^ 2 * 30 by norm_num, ms_sqrt_sq_mul (by norm_num) (by norm_num)]
private theorem ms_s21 : Real.sqrt (2 * 21) = Real.sqrt 42 := by norm_num

private theorem ms_shadow (M : TwentyFn) : shadowFn M = tSum3 (shL3 M) := by
  funext τ
  cases M <;> simp only [shL3, tSum3, Bk3.th, shadowFn, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ms_s3, ms_s6, ms_s12, ms_s30, ms_s60, ms_s21, map_neg, map_mul,
    map_inv₀, map_zpow₀, ms_conj_zeta, ms_conj_ee48, map_ofNat, map_div₀, map_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_div, add_zero, inv_inv, _root_.inv_zpow', _root_.zpow_neg, neg_neg] <;> push_cast <;> ring_nf

open MockTheta.FifthOrderVector.Theta (nuTheta)
open MockTheta.ThirdOrder (xiHalf)

private theorem ms_main (M : TwentyFn) :
    IsMockModular (CongruenceSubgroup.Gamma M.levelK) (fun γ ↦ nuTheta γ.1)
      (shadowFn M) M.holoPart ∧
    (∀ τ : ℍ, completion M τ = M.holoPart (τ : ℂ) + periodStar (shadowFn M) (τ : ℂ)) ∧
    (∀ τ : ℍ, xiHalf (completionC M) (τ : ℂ) = shadowFn M (τ : ℂ)) ∧
    (∃ τ : ℍ, shadowFn M (τ : ℂ) ≠ 0) := by
  obtain ⟨hh, hg, -, hper, hxi⟩ := shadow_explicit M
  have hcC : ∀ τ : ℍ, completionC M (τ : ℂ) = completion M τ := fun τ => by
    unfold completionC; rw [dif_pos τ.coe_im_pos]
  have hsplit : ∀ τ : ℍ, completion M τ = M.holoPart (τ : ℂ) + periodStar (shadowFn M) (τ : ℂ) := by
    intro τ
    rw [← hper τ, ← hcC τ]; unfold nonholPart; ring
  refine ⟨⟨hh, hg, fun τ => ?_, fun γ τ => ?_⟩, hsplit, hxi, shadow_ne_zero M⟩
  · rw [ms_shadow]
    exact (ms_list (shL3 M) (ms_valid M)).2.2.2.1 τ
  · simp only
    rw [← hsplit, ← hsplit]
    exact (completion_level M).2.2.1 γ.1 γ.2 τ


end Master773

/-- **Theorem 7.7.3** (`p6:thm:master`). Every one of Ramanujan's 17 functions (and Watson's
`ω, ρ, ν`) is mock modular of weight `1/2` on `Γ(K_M)` with multiplier `ν_θ` and explicit
non-zero shadow `shadowFn M`, with holomorphic part `q^{M.gammaExp} (M(q) - M.constShift)`. -/
theorem all_seventeen_mockModular (M : TwentyFn) :
    IsMockModular (CongruenceSubgroup.Gamma M.levelK) (fun γ ↦ nuTheta γ.1)
      (shadowFn M) M.holoPart ∧
    (∀ τ : ℍ, completion M τ = M.holoPart (τ : ℂ) + periodStar (shadowFn M) (τ : ℂ)) ∧
    (∀ τ : ℍ, xiHalf (completionC M) (τ : ℂ) = shadowFn M (τ : ℂ)) ∧
    (∃ τ : ℍ, shadowFn M (τ : ℂ) ≠ 0) := by
  exact ms_main M

end MockTheta.SeventeenFunctions
