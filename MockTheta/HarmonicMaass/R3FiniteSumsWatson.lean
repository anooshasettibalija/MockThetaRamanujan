import MockTheta.HarmonicMaass.R3FiniteSums

/-!
# (R3) against finite sums for Watson's `ω, ν, ρ`, dilated

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.7 Ramanujan's condition (R3) (Theorem 9.7.1, l. 25241–25256).

(R3) against finite sums for Watson's `ω, ν, ρ` in the dilated normalisations `(Lγ, L)`, `K_W ∣ L`,
so that the finite-sum form covers the same twenty functions and normalisations as `R3_full_*`.

## Main declarations
* `R3_finite_sums_dilated_watson` — (R3) against finite sums for `ω, ν, ρ` (`c_M = 0`) in every
  dilated normalisation.

## Numbered statements
None; this file extends row 9.7.1. No existing declaration is changed.

Comparison with the TeX: Definition 7.2.5 (R3), l. 16179–16184, and Theorem 9.7.1,
l. 25241–25256, exclude ONE form `g` of one weight. This is an EXTENSION (finite sums, real
weights, real powers of `q`), not a statement of the TeX. The case `n = 1`, `c = 0` of the first
and third conclusions, and `n = 1` of the second and fourth, is `R3ConclusionFull`.
-/

open Complex Real Filter Topology Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)

namespace MockTheta.HarmonicMaass

open private rad_dil harm_mem watson_eq ee_natMul from MockTheta.HarmonicMaass.R3Full

/-- **(R3) against finite sums** for Watson's `ω, ν, ρ` (`c_M = 0`) in every dilated normalisation `(Lγ, L)`, `K_W ∣ L`. -/
theorem R3_finite_sums_dilated_watson (W : WatsonFn) {L : ℕ} (hL : 0 < L)
    (hKL : W.toTwentyFn.levelK ∣ L) :
    R3FiniteSumsConclusion W.series (W.gammaExp : ℝ) 0 L := by
  obtain ⟨-, -, h3, -⟩ := R3_for_seventeen.2 W
  obtain ⟨-, hm, -, ⟨τ, hx⟩, -⟩ := MockTheta.SeventeenFunctions.completion_dilate_mem_H W.toTwentyFn hL hKL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have : NeZero (L ^ 2) := ⟨(pow_pos hL 2).ne'⟩
  have h4 : 4 ∣ W.toTwentyFn.levelK := by cases W <;> decide
  refine R3_abstract_finite_sums (Γ := CongruenceSubgroup.Gamma1 (L ^ 2)) inferInstance
    (harm_mem (h4.trans hKL) hm) ⟨τ, τ.im_pos, ?_⟩ fun r ↦ ?_
  · rw [ThirdOrder.xiHalf, Real.sqrt_eq_rpow] at hx
    exact hx
  · obtain ⟨C, t₀, ht₀, hC⟩ := rad_dil hL h3 r
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    have h := hC t ht htt
    have hz : (L : ℂ) * ((((r : ℚ) : ℝ) : ℂ) + (t : ℂ) * I) ∈ uhp := by
      change 0 < ((L : ℂ) * ((((r : ℚ) : ℝ) : ℂ) + (t : ℂ) * I)).im
      simp
      positivity
    beta_reduce at h
    rw [watson_eq W hz] at h
    convert h using 3
    rw [ee_natMul, sub_zero]
    congr 2
    push_cast; ring

end MockTheta.HarmonicMaass
