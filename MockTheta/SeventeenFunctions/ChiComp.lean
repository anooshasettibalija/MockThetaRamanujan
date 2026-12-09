import Mathlib
import MockTheta.FifthOrder.Completion
import MockTheta.FifthOrder.Chi
import MockTheta.SeventeenFunctions.Defs
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# `χ₀` and `χ₁` as components of the fifth order vectors

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.6 Watson's χ-relations (`p6:cor:chimock`).

Proves `chi_components`: `χ₀` and `χ₁` are real linear combinations
`2 F_{5,1}^{(i)} - F_{5,2}^{(i)}` of components of the fifth order vectors, these split into
holomorphic parts `2 H_{5,1}^{(i)} - H_{5,2}^{(i)}` and non-holomorphic parts
`2 G_{5,1}^{(i)} - G_{5,2}^{(i)}`, and they satisfy theta-multiplier transformation laws on
`Γ(108000)` (in `τ`) and `Γ(216000)` (at `2τ`).

## Main declarations
* `MockTheta.SeventeenFunctions.Fifth.chi_components` — the decomposition and transformation laws of `χ₀`,
  `χ₁` (`p6:cor:chimock`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.6.2`.

Row `7.6.1` (`p6:prop:chirel`) restates `FifthOrder`'s `MockTheta.FifthOrder.Fifth.chi0_rel` and `chi1_rel`,
which are declared in `MockTheta.BaileyChain.ChiRelations`; it is not redeclared here.
-/

open Complex Real
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrder.Fifth (F51 F52 H51 H52 G51 G52)
open MockTheta.SeventeenFunctions.Fifth (chi0 chi1)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP)

namespace MockTheta.SeventeenFunctions.Fifth

private lemma c62_slash_smul (c : ℂ) (g : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    slashHalf (fun w ↦ c * g w) γ τ = c * slashHalf g γ τ := by
  unfold slashHalf; ring

private lemma c62_slash_sub (g h : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    slashHalf (fun w ↦ g w - h w) γ τ = slashHalf g γ τ - slashHalf h γ τ := by
  unfold slashHalf; ring

private lemma c62_scale2 (τ : ℍ) : ((scaleUHP 2 (by norm_num) τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
  show ((2 : ℕ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ); push_cast; ring

private lemma c62_dil {j : Fin 6} (G : ℂ → Fin 6 → ℂ)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma 108000, ∀ τ : ℍ,
      slashHalf (fun w ↦ G (w : ℂ) j) γ τ = nuTheta γ * G (τ : ℂ) j) :
    ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
      slashHalf (fun w ↦ G (2 * (w : ℂ)) j) γ τ = nuTheta γ * G (2 * (τ : ℂ)) j := by
  intro γ hγ τ
  have h := MockTheta.ThirdSeventhVectors.Third.dilate2_principal (L := 108000) (by norm_num) (by norm_num)
    (fun w ↦ G (w : ℂ) j) hG γ (show γ ∈ CongruenceSubgroup.Gamma (2 * 108000) from hγ) τ
  have hfun : (fun w : ℍ ↦ G (2 * (w : ℂ)) j) = fun w ↦ G ((scaleUHP 2 (by norm_num) w : ℍ) : ℂ) j := by
    funext w; rw [c62_scale2]
  rw [hfun, ← c62_scale2 τ]
  exact h

/-- **Corollary 7.6.2** (`p6:cor:chimock`). Expressing `χ₀` and `χ₁` as real linear combinations
`2 F_{5,1}^{(i)} - F_{5,2}^{(i)}` (`i = 3, 4`, zero-indexed `2, 3`), splitting into
`2 H_{5,1}^{(i)} - H_{5,2}^{(i)}` plus `2 G_{5,1}^{(i)} - G_{5,2}^{(i)}`, and the theta-multiplier
transformation laws on `Γ(108000)` (in `τ`) and `Γ(216000)` (at `2τ`). -/
theorem chi_components :
    (∀ τ : ℍ,
      let p : ℂ := ee ((τ : ℂ) / 2)
      2 * F51 (τ : ℂ) 2 - F52 (τ : ℂ) 2 = ee (-(1 / 240 : ℂ) * (τ : ℂ)) * (chi0 p - 2) ∧
      2 * F51 (τ : ℂ) 3 - F52 (τ : ℂ) 3 = ee ((71 / 240 : ℂ) * (τ : ℂ)) * chi1 p ∧
      ee (-(1 / 240 : ℂ) * (τ : ℂ)) * (chi0 p - 2) =
        (2 * H51 (τ : ℂ) 2 - H52 (τ : ℂ) 2) + (2 * G51 (τ : ℂ) 2 - G52 (τ : ℂ) 2) ∧
      ee ((71 / 240 : ℂ) * (τ : ℂ)) * chi1 p =
        (2 * H51 (τ : ℂ) 3 - H52 (τ : ℂ) 3) + (2 * G51 (τ : ℂ) 3 - G52 (τ : ℂ) 3)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 108000, ∀ τ : ℍ,
      slashHalf (fun w ↦ 2 * H51 (w : ℂ) 2 - H52 (w : ℂ) 2) γ τ =
        nuTheta γ * (2 * H51 (τ : ℂ) 2 - H52 (τ : ℂ) 2) ∧
      slashHalf (fun w ↦ 2 * H51 (w : ℂ) 3 - H52 (w : ℂ) 3) γ τ =
        nuTheta γ * (2 * H51 (τ : ℂ) 3 - H52 (τ : ℂ) 3)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
      slashHalf (fun w ↦ 2 * H51 (2 * (w : ℂ)) 2 - H52 (2 * (w : ℂ)) 2) γ τ =
        nuTheta γ * (2 * H51 (2 * (τ : ℂ)) 2 - H52 (2 * (τ : ℂ)) 2) ∧
      slashHalf (fun w ↦ 2 * H51 (2 * (w : ℂ)) 3 - H52 (2 * (w : ℂ)) 3) γ τ =
        nuTheta γ * (2 * H51 (2 * (τ : ℂ)) 3 - H52 (2 * (τ : ℂ)) 3)) := by
  have hH := fun γ (hγ : γ ∈ CongruenceSubgroup.Gamma 108000) =>
    (MockTheta.FifthOrderVector.Fifth.six_forms_congruence hγ).2.2
  have hlin : ∀ (A B : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ),
      slashHalf A γ τ = nuTheta γ * A τ → slashHalf B γ τ = nuTheta γ * B τ →
      slashHalf (fun w ↦ 2 * A w - B w) γ τ = nuTheta γ * (2 * A τ - B τ) := by
    intro A B γ τ hA hB
    rw [c62_slash_sub (fun w ↦ 2 * A w) B, c62_slash_smul, hA, hB]; ring
  refine ⟨fun τ => ?_, fun γ hγ τ => ?_, fun γ hγ τ => ?_⟩
  · have hτ : 0 < (τ : ℂ).im := τ.im_pos
    have h1 := MockTheta.FifthOrder.Fifth.prop410.1 _ hτ
    have h2 := MockTheta.FifthOrder.Fifth.prop413.1 _ hτ
    set p := cexp (π * I * (τ : ℂ)) with hp
    have hpe : ee ((τ : ℂ) / 2) = p := by unfold ee; congr 1; ring
    have hpn : ‖p‖ < 1 := by
      rw [hp, Complex.norm_exp]; simp; have := τ.im_pos; positivity
    have hp0 : 0 < ‖p‖ := by rw [hp, Complex.norm_exp]; exact Real.exp_pos _
    have hc0 := MockTheta.FifthOrder.Fifth.chi0_rel hpn
    have hc1 := MockTheta.FifthOrder.Fifth.chi1_rel hp0 hpn
    have e1 : ∀ j, H51 (τ : ℂ) j + G51 (τ : ℂ) j = F51 (τ : ℂ) j := fun j => by
      rw [h1, Pi.add_apply]
    have e2 : ∀ j, H52 (τ : ℂ) j + G52 (τ : ℂ) j = F52 (τ : ℂ) j := fun j => by
      rw [h2, Pi.add_apply]
    have hA : 2 * F51 (τ : ℂ) 2 - F52 (τ : ℂ) 2 = ee (-(1 / 240 : ℂ) * (τ : ℂ)) * (chi0 p - 2) := by
      show 2 * (cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * (-1 + F0 p)) -
        cexp (2 * π * I * (-1 / 240 : ℂ) * τ) * phi0 (-p) = _
      rw [hc0]; unfold ee
      rw [show 2 * π * I * (-1 / 240 : ℂ) * (τ : ℂ) = 2 * π * I * (-(1 / 240 : ℂ) * τ) by ring]
      ring
    have hB : 2 * F51 (τ : ℂ) 3 - F52 (τ : ℂ) 3 = ee ((71 / 240 : ℂ) * (τ : ℂ)) * chi1 p := by
      show 2 * (cexp (2 * π * I * (71 / 240 : ℂ) * τ) * F1 p) -
        -cexp (2 * π * I * (-49 / 240 : ℂ) * τ) * phi1 (-p) = _
      rw [hc1]; unfold ee
      have hsplit : cexp (2 * π * I * (-49 / 240 : ℂ) * τ) =
          cexp (2 * π * I * ((71 / 240 : ℂ) * τ)) * p⁻¹ := by
        rw [hp, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
      rw [hsplit, show 2 * π * I * (71 / 240 : ℂ) * (τ : ℂ) = 2 * π * I * ((71 / 240 : ℂ) * τ)
        by ring]
      ring
    simp only [hpe]
    refine ⟨hA, hB, ?_, ?_⟩
    · rw [← hA, ← e1 2, ← e2 2]; ring
    · rw [← hB, ← e1 3, ← e2 3]; ring
  · exact ⟨hlin _ _ γ τ (hH γ hγ 2 τ).1 (hH γ hγ 2 τ).2, hlin _ _ γ τ (hH γ hγ 3 τ).1 (hH γ hγ 3 τ).2⟩
  · have d1 : ∀ j : Fin 6, ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
        slashHalf (fun w ↦ H51 (2 * (w : ℂ)) j) γ τ = nuTheta γ * H51 (2 * (τ : ℂ)) j :=
      fun j => c62_dil H51 (fun γ hγ τ => (hH γ hγ j τ).1)
    have d2 : ∀ j : Fin 6, ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
        slashHalf (fun w ↦ H52 (2 * (w : ℂ)) j) γ τ = nuTheta γ * H52 (2 * (τ : ℂ)) j :=
      fun j => c62_dil H52 (fun γ hγ τ => (hH γ hγ j τ).2)
    exact ⟨hlin _ _ γ τ (d1 2 γ hγ τ) (d2 2 γ hγ τ), hlin _ _ γ τ (d1 3 γ hγ τ) (d2 3 γ hγ τ)⟩

end MockTheta.SeventeenFunctions.Fifth
