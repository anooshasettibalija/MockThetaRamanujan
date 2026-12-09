import Mathlib
import MockTheta.ThirdOrder.MockDef
import MockTheta.SeventeenFunctions.R1AndMainCorollary

/-!
# Mock theta functions including the Eulerian-series clause

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions (Definition `p2:def:mock`).

`ThirdOrder.IsMockTheta` (row 3.1.1, `p2:def:mock`) leaves out the clause of the TeX definition that `F` is
given by an Eulerian (`q`-hypergeometric) series. `SeventeenFunctions` formalises that clause as `SeventeenFunctions.IsEulerian`
(row 7.2.1, `p6:def:eulerian`). This file defines the conjunction `IsMockThetaFull` and proves it for
Ramanujan's seventeen functions. No other statement is changed.

## Main declarations
* `MockTheta.ThirdOrder.IsMockThetaFull` — `IsMockTheta` together with `SeventeenFunctions.IsEulerian`.
* `MockTheta.ThirdOrder.seventeen_isMockThetaFull` — each of the seventeen functions (in the `TwentyFn` form
  of the headline corollary) satisfies it.
* `MockTheta.ThirdOrder.seventeen_series_isMockThetaFull` — the same for the defining series
  `SeventeenFunctions.SeventeenFn.series`.

## Numbered statements
None; this file adds a strengthened definition that is not a row of `docs/STATEMENTS.md`.

The proof uses the headline corollary 7.10.9 (`SeventeenFunctions.seventeen_are_RamanujanMock`). That corollary
already concludes `IsEulerian`, holomorphy on `‖q‖ < 1` and `(R1)`–`(R3)` in the normalisation
`(γ_M, 1, c_M)`.
-/

open Complex
open MockTheta.FifthOrderVector.Theta (ee)

namespace MockTheta.ThirdOrder

/-- `F` is a mock theta function in the full sense of `p2:def:mock`: an Eulerian series
(`SeventeenFunctions.IsEulerian`, Definition 7.2.1) that is a mock theta function in the sense of
`IsMockTheta` (row 3.1.1). -/
def IsMockThetaFull (F : ℂ → ℂ) : Prop :=
  SeventeenFunctions.IsEulerian F ∧ IsMockTheta F

section MockFullProof

private lemma mf_ball_eq : Metric.ball (0 : ℂ) 1 = {q : ℂ | ‖q‖ < 1} := by
  ext q; simp

private lemma mf_norm_ee_lt_one {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  simp only [MockTheta.FifthOrderVector.Theta.ee, Complex.norm_exp]
  rw [Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [Real.pi_pos]

/-- `normalisedH` with `δ ≥ 1` only sees `M` on the open unit disc. -/
private lemma mf_normalisedH_congr {M N : ℂ → ℂ} (h : ∀ q : ℂ, ‖q‖ < 1 → M q = N q)
    (γ : ℚ) {δ : ℕ} (hδ : 0 < δ) (c : ℂ) :
    SeventeenFunctions.normalisedH M γ δ c = SeventeenFunctions.normalisedH N γ δ c := by
  funext τ
  unfold SeventeenFunctions.normalisedH
  rw [h _ (mf_norm_ee_lt_one ?_)]
  have hτ : 0 < (τ : ℂ).im := τ.2
  have : ((δ : ℂ) * (τ : ℂ)).im = (δ : ℝ) * (τ : ℂ).im := by simp
  rw [this]
  exact mul_pos (by exact_mod_cast hδ) hτ

private lemma mf_RC_congr {M N : ℂ → ℂ} (h : ∀ q : ℂ, ‖q‖ < 1 → M q = N q)
    {γ : ℚ} {δ : ℕ} (hδ : 0 < δ) {c : ℂ} (hM : SeventeenFunctions.RamanujanConditions M γ δ c) :
    SeventeenFunctions.RamanujanConditions N γ δ c := by
  have hH := mf_normalisedH_congr h γ hδ c
  obtain ⟨h1, h2, h3⟩ := hM
  exact ⟨by rw [← hH]; exact h1, by rw [← hH]; exact h2, by rw [← hH]; exact h3⟩

/-- `IsMockThetaFull` only depends on the values of `F` on the open unit disc. -/
private lemma mf_congr {M N : ℂ → ℂ} (h : ∀ q : ℂ, ‖q‖ < 1 → M q = N q)
    (hM : IsMockThetaFull M) : IsMockThetaFull N := by
  obtain ⟨⟨L, hL⟩, hD, γ, δ, c, hδ, hR⟩ := hM
  refine ⟨⟨L, fun q hq ↦ (h q hq).symm.trans (hL q hq)⟩, ?_, γ, δ, c, hδ,
    mf_RC_congr h hδ hR⟩
  refine hD.congr fun q hq ↦ ?_
  rw [mf_ball_eq] at hq
  exact (h q hq).symm

end MockFullProof

/-- Each of Ramanujan's seventeen functions, in the `TwentyFn` form used by the headline
corollary 7.10.9, satisfies `IsMockThetaFull`: it is Eulerian and a mock theta function in the
sense of `IsMockTheta`, with the table normalisation `(γ_M, 1, c_M)`. -/
theorem seventeen_isMockThetaFull (M : SeventeenFunctions.SeventeenFn) :
    IsMockThetaFull (SeventeenFunctions.TwentyFn.ofSeventeen M).series := by
  obtain ⟨hE, hD, hR, -⟩ := SeventeenFunctions.seventeen_are_RamanujanMock M
  refine ⟨hE, ?_, M.gammaExp, 1, M.constShift, Nat.one_pos, hR⟩
  rw [mf_ball_eq]
  exact hD

/-- The same for the defining series `SeventeenFunctions.SeventeenFn.series` of the `SeventeenFunctions` table (they agree
with the `TwentyFn` series on `‖q‖ < 1`, `SeventeenFunctions.TwentyFn.series_ofSeventeen`). -/
theorem seventeen_series_isMockThetaFull (M : SeventeenFunctions.SeventeenFn) :
    IsMockThetaFull M.series :=
  mf_congr (fun _ hq ↦ SeventeenFunctions.TwentyFn.series_ofSeventeen M hq) (seventeen_isMockThetaFull M)

end MockTheta.ThirdOrder
