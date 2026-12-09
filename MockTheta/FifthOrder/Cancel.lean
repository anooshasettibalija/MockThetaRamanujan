import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.FifthOrder.Transform

/-!
# The cancellation, and modularity of `F₅`

Chapter 6 of the TeX: The Fifth Order Mock Theta Functions.
TeX sections: §6.8 The cancellation, and the mock theta conjectures.

Cancellation of the non-holomorphic parts, `G_{5,1} + G_{5,2} = 0`, hence
`F_{5,1} + F_{5,2} = H_{5,1} + H_{5,2}`, and modularity of the holomorphic vector `F₅ = F_{5,1} + F_{5,2}`
(Zwegers Proposition 4.14).

## Main declarations
* `MockTheta.FifthOrder.Fifth.F5` — the vector `F₅ = F_{5,1} + F_{5,2}`.
* `MockTheta.FifthOrder.Fifth.G_cancel` — Lemma `p5:lem:G-cancel`.
* `MockTheta.FifthOrder.Fifth.F5_modular` — Theorem `p5:thm:prop414` (Zwegers Prop. 4.14).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.8.1`, `6.8.3`.

As in the TeX, `G_{5,2} := -G_{5,1}` is a definition (`G52`, `p5:def:F51-F52`); the content of the
cancellation is the completion identity `F_{5,2} = H_{5,2} + G_{5,2}` (`F52_eq`).
-/

namespace MockTheta.FifthOrder.Fifth

open Complex Real Matrix
open MockTheta.LerchSums (sqrtBranch)

/-- The completed holomorphic fifth-order vector `F₅ := F_{5, 1} + F_{5, 2}`
(`p5:thm:prop414`). -/
noncomputable def F5 (τ : ℂ) : Fin 6 → ℂ :=
  F51 τ + F52 τ

/-! ### Row 6.8.1: Cancellation of the non-holomorphic parts (`p5:lem:G-cancel`) -/

/-- **Lemma 6.8.1** (`p5:lem:G-cancel`). For `τ ∈ ℍ`, `F_{5, 2} - H_{5, 2} = -G_{5, 1}`,
`F_{5, 2} = H_{5, 2} + G_{5, 2}`, and consequently `F_{5, 1} + F_{5, 2} = H_{5, 1} + H_{5, 2}`. -/
theorem G_cancel {τ : ℂ} (hτ : 0 < τ.im) :
    F52 τ - H52 τ = -G51 τ ∧
    F52 τ = H52 τ + G52 τ ∧
    F51 τ + F52 τ = H51 τ + H52 τ := by
  have h1 := F51_eq hτ
  have h2 := F52_eq hτ
  have hG : G52 τ = -G51 τ := rfl
  refine ⟨?_, h2, ?_⟩
  · rw [h2, hG]; abel
  · rw [h1, h2, hG]; abel

open MockTheta.SeventhOrder (zeta)
open Set

private lemma holo_comp' {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1}) {g : ℂ → ℂ}
    {τ : ℂ} (hg : DifferentiableAt ℂ g τ) (hgn : ‖g τ‖ < 1) :
    DifferentiableAt ℂ (fun w ↦ F (g w)) τ :=
  ((hF.differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hgn))).comp τ hg

private lemma norm_qp' {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 ∧ ‖cexp (π * I * τ)‖ < 1 ∧ ‖-cexp (π * I * τ)‖ < 1 := by
  have h1 : ‖cexp (2 * π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by simp [Complex.mul_re]
    rw [this]; nlinarith [Real.pi_pos]
  have h2 : ‖cexp (π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : ((π : ℂ) * I * τ).re = -(π * τ.im) := by simp [Complex.mul_re]
    rw [this]; nlinarith [Real.pi_pos]
  exact ⟨h1, h2, by rw [norm_neg]; exact h2⟩

private lemma F5_holo' {τ : ℂ} (hτ : 0 < τ.im) (j : Fin 6) :
    DifferentiableAt ℂ (fun w ↦ F51 w j) τ ∧ DifferentiableAt ℂ (fun w ↦ F52 w j) τ := by
  obtain ⟨d0, d1, dF0, dF1, dp0, dp1, dh0, dh1, -, -⟩ := analyticAt
  obtain ⟨hq, hp, hmp⟩ := norm_qp' hτ
  have eq : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ := by fun_prop
  have ep : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * w)) τ := by fun_prop
  have emp : DifferentiableAt ℂ (fun w : ℂ ↦ -cexp (π * I * w)) τ := by fun_prop
  have ec : ∀ c : ℂ, DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * c * w)) τ :=
    fun c => by fun_prop
  fin_cases j
  · exact ⟨(ec _).mul (holo_comp' d0 eq hq), ((ec _).const_mul 2).mul (holo_comp' dp0 eq hq)⟩
  · exact ⟨(ec _).mul (holo_comp' d1 eq hq), ((ec _).const_mul 2).mul (holo_comp' dp1 eq hq)⟩
  · exact ⟨(ec _).mul ((holo_comp' dF0 ep hp).const_add (-1)), (ec _).mul (holo_comp' dh0 emp hmp)⟩
  · exact ⟨(ec _).mul (holo_comp' dF1 ep hp), (ec _).neg.mul (holo_comp' dh1 emp hmp)⟩
  · exact ⟨(ec _).mul ((holo_comp' dF0 emp hmp).const_add (-1)), (ec _).mul (holo_comp' dh0 ep hp)⟩
  · exact ⟨(ec _).mul (holo_comp' dF1 emp hmp), (ec _).mul (holo_comp' dh1 ep hp)⟩

/-! ### Row 6.8.3: Modularity of `F₅` (`p5:thm:prop414`, Zwegers Prop. 4.14) -/

/-- **Theorem 6.8.3** (`p5:thm:prop414`, Zwegers Prop. 4.14). The vector `F₅ = F_{5, 1} + F_{5, 2}`
is holomorphic on `ℍ` and satisfies the weight-`1/2` transformation laws
`F₅(τ + 1) = T₅ F₅(τ)` and `F₅(-1/τ) = √(-iτ) (2/√5) M₅ F₅(τ)`. -/
theorem F5_modular :
    (∀ j : Fin 6, DifferentiableOn ℂ (fun τ : ℂ ↦ F5 τ j) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → F5 (τ + 1) = T5 *ᵥ F5 τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      F5 (-1 / τ) = sqrtBranch (-I * τ) • ((2 / (Real.sqrt 5 : ℂ)) • (M5C *ᵥ F5 τ))) := by
  have hsum : ∀ τ : ℂ, 0 < τ.im → F5 τ = H51 τ + H52 τ := fun τ hτ => (G_cancel hτ).2.2
  refine ⟨fun j τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h := F5_holo' hτ j
    exact (h.1.add h.2).differentiableWithinAt
  · have hτ1 : 0 < (τ + 1).im := by simp; exact hτ
    rw [hsum _ hτ1, hsum _ hτ, (prop410).2.2.1 τ hτ, (prop413).2.2.1 τ hτ, Matrix.mulVec_add]
  · have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; simp at hτ
    have hτS : 0 < (-1 / τ).im := by
      rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
      exact div_pos hτ (Complex.normSq_pos.2 hτ0)
    rw [hsum _ hτS, hsum _ hτ, (prop410).2.2.2.1 τ hτ, (prop413).2.2.2.1 τ hτ, Matrix.mulVec_add,
      smul_add, smul_add]

end MockTheta.FifthOrder.Fifth
