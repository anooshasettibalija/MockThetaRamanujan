import MockTheta.ThirdOrder.MockFull
import MockTheta.SeventeenFunctions.R2Explicit
import MockTheta.Counterparts.OmittedConjunctsRadialLimits

/-!
# Ramanujan's conditions without a normalisation

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions (Definition `p2:def:mock`,
l. 5607–5623); compared with Definition `p6:def:R123` of Chapter 7 (l. 16147–16187).

Ramanujan's conditions for `F(q)` itself, without a normalisation of `F`. The predicate `IsMockThetaUnnormalised` is proved for all seventeen of Ramanujan's
functions. No other declaration is changed.

## Main declarations
* `MockTheta.ThirdOrder.IsMockThetaUnnormalised` — (R1)–(R3) for `F` itself, with the Eulerian clause and
  holomorphy on `‖q‖ < 1`.
* `MockTheta.ThirdOrder.seventeen_isMockThetaUnnormalised` — it holds for each of the seventeen functions.

## Numbered statements
None; this file adds an alternative reading that is not a row of `docs/STATEMENTS.md`.

## Comparison with the TeX

Definition 3.1.1 (l. 5607–5623), informal in the TeX:
* "given by an Eulerian series convergent for `|q| < 1`": `SeventeenFunctions.IsEulerian F` and holomorphy on `‖q‖ < 1`.
  `IsEulerian` is the shape condition of Definition 7.2.1 for the values on the disc, not for formal
  series. Holomorphy is stated separately. SAME reading as Definition 7.2.5.
* (R1) "infinitely many roots of unity are exponential singularities of `F`": SAME, with
  `IsExponentialSingularity` (Definition 7.2.3 (2)) at `e(r)`, `r ∈ ℚ ∩ [0, 1)` (each root of unity once).
* (R2) "for every root of unity a theta function (equivalently, by BFOR's rephrasing, a weakly holomorphic
  modular form `M_ζ` and `α_ζ ∈ ℚ`) such that `F - ϑ_ζ` is bounded": here the cutter is
  `e(ατ) θ(τ)` with `θ` in the class of Definition 7.2.5 and `α ∈ ℚ`, and the difference has a finite LIMIT. A limit is
  STRONGER than boundedness; the class (`Γ(N')`, `4 ∣ N'`, multiplier `ν_θ^{2λ}`, one weight
  `λ ∈ ½ℤ`) is one precise reading of "weakly holomorphic modular form", and the TeX fixes none here.
* (R3) "no single theta function works for all `ζ`": no pair `(g, c)`, `g` in the class, `c ∈ ℝ` (STRONGER
  than `c ∈ ℚ`), makes `F - e(cτ) g` radially bounded at every `r ∈ ℚ ∩ [0, 1)`.

Definition 7.2.5 (l. 16147–16187), line by line:
* l. 16147–16155, normalisation `h_M = e(γτ)(M(e(δτ)) - c_M)`: ABSENT here on purpose; `F` itself is used.
* l. 16159, path `τ_t = h/k + it/2π`, `0 ≤ h < k`: SAME (`radialTau r`, `0 ≤ r < 1`). `F` is a function of `q`, so
  the representative only matters for the factor `e(ατ) θ(τ)`.
* l. 16162–16167, class (W1), (W2): SAME (`SeventeenFunctions.WeaklyHolomorphicCutter`).
* (R1) l. 16171: for `F` instead of `h_M`.
* (R2) l. 16173–16178: for `F`, with the extra factor `e(ατ)`, finite limit as in the TeX.
* (R3) l. 16179–16184: for `F`, with the extra factor `e(cτ)`, `c ∈ ℝ`; `c = 0` is included.
The two definitions are not formally comparable for general `F`: a factor `e(ατ)` with `α ≠ 0` is
not in the class of Definition 7.2.5. "Theta function" is one form of one weight in both;
see "Reading of 'theta function'" in `docs/KNOWN_DIFFERENCES.md`.
-/

open Complex Filter Topology
open scoped UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions

namespace MockTheta.ThirdOrder

/-- Ramanujan's conditions for `F(q)` itself (Definition 3.1.1 in BFOR's rephrasing, cutters `q^α θ` with
`θ` in the class of Definition 7.2.5). There is no existential quantifier over a normalisation `(γ, δ, c)` of `F`. -/
def IsMockThetaUnnormalised (F : ℂ → ℂ) : Prop :=
  IsEulerian F ∧ DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1} ∧
  -- (R1) for F itself
  Set.Infinite {r : ℚ | 0 ≤ r ∧ r < 1 ∧ IsExponentialSingularity F (ee (r : ℂ))} ∧
  -- (R2): cutter q^α θ, finite radial limit
  (∀ r : ℚ, 0 ≤ r → r < 1 → ∃ (k2 : ℤ) (θ : ℍ → ℂ) (α : ℚ) (L : ℂ),
    WeaklyHolomorphicCutter k2 θ ∧
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      F (ee (radialTau r ht : ℂ)) - ee ((α : ℂ) * (radialTau r ht : ℂ)) * θ (radialTau r ht)
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
  -- (R3): no single pair (g, c)
  (∀ (k2 : ℤ) (g : ℍ → ℂ) (c : ℝ), WeaklyHolomorphicCutter k2 g →
    ¬∀ r : ℚ, 0 ≤ r → r < 1 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ‖F (ee (radialTau r ht : ℂ)) - ee ((c : ℂ) * (radialTau r ht : ℂ)) * g (radialTau r ht)‖ ≤ C)

private lemma mu_norm_ee_uhp (τ : ℍ) : ‖ee (τ : ℂ)‖ < 1 := by
  unfold ee
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have h : 0 < (τ : ℂ).im := τ.im_pos
  have e : (2 * Real.pi * I * (τ : ℂ)).re = -(2 * Real.pi * (τ : ℂ).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  have : 0 < 2 * Real.pi * (τ : ℂ).im := by positivity
  linarith

private lemma mu_norm_radius (r : ℚ) {t : ℝ} (ht : 0 < t) : ‖ee (r : ℂ) * cexp (-(t : ℂ))‖ < 1 := by
  have h1 : ‖ee (r : ℂ)‖ = 1 := by
    unfold ee
    rw [Complex.norm_exp]
    have : (2 * Real.pi * I * (r : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h1, one_mul, Complex.norm_exp]
  simpa using ht

/-- Each of the seventeen series `M(q)` satisfies `IsMockThetaUnnormalised`. In (R2) the proof gives a
cutter of weight `1/2` and `α = -γ_M` for every root of unity. -/
theorem seventeen_isMockThetaUnnormalised (M : SeventeenFn) : IsMockThetaUnnormalised M.series := by
  obtain ⟨hE, hD, -⟩ := seventeen_series_are_RamanujanMock M
  have hS : ∀ {q : ℂ}, ‖q‖ < 1 → (TwentyFn.ofSeventeen M).series q = M.series q :=
    fun hq ↦ TwentyFn.series_ofSeventeen M hq
  refine ⟨hE, hD, ?_, ?_, fun k2 g c hg ↦ (R3_unnormalised M c k2 g hg).2⟩
  · obtain ⟨h1, h2, -⟩ := all_seventeen_R1 (TwentyFn.ofSeventeen M)
    refine h1.mono ?_
    rintro r ⟨h0, hr1, hs⟩
    obtain ⟨c, t₀, hc, ht₀, hb⟩ := (h2 r hs).2
    exact ⟨h0.le, hr1, c, t₀, hc, ht₀, fun t ht htt ↦ by
      have := hb t ht htt
      rwa [hS (mu_norm_radius r ht)] at this⟩
  · intro r _ _
    obtain ⟨Lζ, -, -, N, hN, p, -, -, hcut, -, -, h3⟩ := R2_explicit (TwentyFn.ofSeventeen M) r
    have hγ : (TwentyFn.ofSeventeen M).gammaExp = M.gammaExp := by cases M <;> rfl
    refine ⟨1, _, -M.gammaExp, _, hcut, h3.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht, hS (mu_norm_ee_uhp _), hγ]
    push_cast
    rfl

end MockTheta.ThirdOrder
