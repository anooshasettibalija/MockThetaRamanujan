import MockTheta.SeventeenFunctions.ExplicitLimits
import MockTheta.SeventeenFunctions.R1AndMainCorollary

/-!
# The companions of `F₁` and `χ₁` at `q = 0`

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (Definition 7.9.35, `p6:def:BM`).

The Lean definition `F₁(q) - q⁻¹ φ₁(-q)` of the companion of `F₁` and `χ₁` has the value `1` at
`q = 0`, because `0⁻¹ = 0`; the removable singularity has the value `2`. This file computes both
values and identifies the holomorphic extension.

## Main declarations
* `MockTheta.SeventeenFunctions.Fifth.F1_at_zero`, `chi1_at_zero` — values of `F₁` and `χ₁` at `0`.
* `companion_F1_chi1_at_zero` — the Lean companion has the value `1` at `0`.
* `companion_F1_chi1_eq` — the companion of `χ₁` equals that of `F₁`.
* `companion_F1_chi1_extension`, `companion_F1_chi1_tendsto_zero` — the holomorphic extension,
  with limit `2` at `0`.

## Numbered statements
None; this file adds facts about row `7.9.35` (declared in
`MockTheta.SeventeenFunctions.ExplicitLimits`), whose statement is unchanged.
-/

open Complex Filter Topology
open MockTheta.BaileyChain (qPochhammer)

namespace MockTheta.SeventeenFunctions.Fifth

theorem F1_at_zero : F1 0 = 1 := by
  unfold F1
  rw [tsum_eq_single 0]
  · simp [qPochhammer]
  · intro n hn
    rw [zero_pow (by positivity), zero_div]

theorem chi1_at_zero : chi1 0 = 1 := by
  unfold chi1
  rw [tsum_eq_single 0]
  · simp [qPochhammer]
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- The value given by the Lean definition at `q = 0` (`0⁻¹ = 0`): `1`, not `2`. -/
theorem companion_F1_chi1_at_zero : companion .F1 0 = 1 ∧ companion .chi1 0 = 1 := by
  simp [companion, F1_at_zero]

/-- For `0 < ‖q‖ < 1` the companions of `F₁` and `χ₁` are the paper's `F₁(q) - q⁻¹ φ₁(-q)`, and
equal `3 F₁(q) - χ₁(q)`, a function holomorphic on the whole disc. -/
theorem companion_F1_chi1_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (companion .F1 q = F1 q - q⁻¹ * phi1 (-q) ∧ companion .chi1 q = F1 q - q⁻¹ * phi1 (-q)) ∧
      companion .F1 q = 3 * F1 q - chi1 q ∧ companion .chi1 q = 3 * F1 q - chi1 q := by
  have h := FifthOrder.Fifth.chi1_rel hq0 hq1
  have e : F1 q - q⁻¹ * phi1 (-q) = 3 * F1 q - chi1 q := by rw [h]; ring
  exact ⟨⟨rfl, rfl⟩, e, e⟩

/-- `3 F₁ - χ₁`, the holomorphic extension of the companion, is holomorphic on the disc and has
the value `2` at `q = 0`. -/
theorem companion_F1_chi1_extension :
    DifferentiableOn ℂ (fun q ↦ 3 * F1 q - chi1 q) {q : ℂ | ‖q‖ < 1} ∧
      3 * F1 0 - chi1 0 = 2 := by
  have hF : DifferentiableOn ℂ F1 {q : ℂ | ‖q‖ < 1} :=
    (seventeen_are_RamanujanMock .F1).2.1
  have hc : DifferentiableOn ℂ chi1 {q : ℂ | ‖q‖ < 1} :=
    (seventeen_are_RamanujanMock .chi1).2.1
  exact ⟨(hF.const_mul 3).sub hc, by rw [F1_at_zero, chi1_at_zero]; norm_num⟩

/-- The removable-singularity value at `q = 0` of the companions of `F₁` and `χ₁` is `2`. -/
theorem companion_F1_chi1_tendsto_zero :
    Tendsto (companion .F1) (𝓝[≠] 0) (𝓝 2) ∧ Tendsto (companion .chi1) (𝓝[≠] 0) (𝓝 2) := by
  obtain ⟨hd, h2⟩ := companion_F1_chi1_extension
  have hopen : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℂ) ∈ {q : ℂ | ‖q‖ < 1} := by simp
  have hcont : Tendsto (fun q ↦ 3 * F1 q - chi1 q) (𝓝[≠] 0) (𝓝 2) := by
    have h := ((hd.differentiableAt (hopen.mem_nhds h0)).continuousAt).tendsto
    rw [h2] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ q : ℂ in 𝓝[≠] 0, 0 < ‖q‖ ∧ ‖q‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds h0)] with q h1 h2
    exact ⟨norm_pos_iff.mpr h1, h2⟩
  constructor
  · refine hcont.congr' ?_
    filter_upwards [hev] with q hq
    exact (companion_F1_chi1_eq hq.1 hq.2).2.1.symm
  · refine hcont.congr' ?_
    filter_upwards [hev] with q hq
    exact (companion_F1_chi1_eq hq.1 hq.2).2.2.symm

end MockTheta.SeventeenFunctions.Fifth
