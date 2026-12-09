import Mathlib
import MockTheta.LerchSums.MuTilde
import MockTheta.FifthOrderVector.ThetaLaw
import MockTheta.FifthOrderVector.FifthFinite

/-!
# The congruence property of the fifth order vector

Chapter 11 of the TeX: The Fifth Order Vector Is Congruence-Modular.
TeX sections: §11.7 The congruence property.

Proves the congruence property for theta functions: the general theta law and its Heisenberg
form, phase integrality, the law on a principal congruence subgroup for theta functions, theta
monomials and sums of theta monomials, and concludes that the six fifth order components are
modular on `Γ(108000)` and on `Γ₁(108000²)` (`p13:thm:fifthcong`).

## Main declarations
* `MockTheta.FifthOrderVector.Theta.heisenberg` — the Heisenberg relation (`p13:lem:heis`).
* `MockTheta.FifthOrderVector.Theta.general_law` — the general theta law (`p13:prop:genlaw`).
* `MockTheta.FifthOrderVector.Theta.phase_integral` — phase integrality (`p13:lem:phaseint`).
* `MockTheta.FifthOrderVector.Theta.law_principal`, `law_scaled` — the law on principal congruence
  subgroups.
* `MockTheta.FifthOrderVector.Theta.omega_eq_nu_theta` — the multiplier is `ν_θ` (`p13:lem:omegatheta`).
* `MockTheta.FifthOrderVector.Theta.monomial_principal`, `sum_congruence` — theta monomials and their sums.
* `MockTheta.FifthOrderVector.Fifth.six_forms_congruence`, `six_forms_gamma1` — the fifth order components
  on `Γ(108000)` and `Γ₁(108000²)`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `11.7.1`, `11.7.3`,
`11.7.4`, `11.7.5`, `11.7.6`, `11.7.7`, `11.7.8`, `11.7.9`, `11.7.10`, `11.7.11`, `11.7.13`.

Row `11.7.2` (`p13:lem:varthlaw`) restates row `2.6.3`
(`MockTheta.LerchSums.jacobiTheta_modular_multiplier`) and is not redeclared here.
-/

open Complex Real Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch jacobiTheta jacobiTheta_modular_multiplier)

namespace MockTheta.FifthOrderVector.Theta

/-! ### Helper definitions: `Phi`, `rowMulSL`, `C0`, `omegaMult` -/

/-- Shifted characteristic theta function `Φ(w; τ) := Θ_{δ + 1/2, ε + 1/2}(τ)` for `w = (δ, ε) ∈ ℝ²`
(§11.7). -/
noncomputable def Phi (w : ℝ × ℝ) (τ : ℂ) : ℂ :=
  thetaChar (w.1 + 1 / 2) ((w.2 + 1 / 2 : ℝ) : ℂ) τ

/-- Row-vector right action `w γ = (a δ + c ε, b δ + d ε)` for `w = (δ, ε)` and `γ ∈ SL(2, ℤ)`. -/
def rowMulSL (w : ℝ × ℝ) (γ : SL(2, ℤ)) : ℝ × ℝ :=
  ((γ 0 0 : ℝ) * w.1 + (γ 1 0 : ℝ) * w.2, (γ 0 1 : ℝ) * w.1 + (γ 1 1 : ℝ) * w.2)

/-- The quadratic phase `C₀(γ, w) = a b δ² + 2 b c δ ε + c d ε²` (§11.7). -/
def C0 (γ : SL(2, ℤ)) (w : ℝ × ℝ) : ℝ :=
  (γ 0 0 : ℝ) * (γ 0 1 : ℝ) * w.1 ^ 2 +
    2 * (γ 0 1 : ℝ) * (γ 1 0 : ℝ) * w.1 * w.2 +
    (γ 1 0 : ℝ) * (γ 1 1 : ℝ) * w.2 ^ 2

/-- The unique eighth-root-of-unity multiplier `ω(γ)` of `MockTheta.LerchSums.jacobiTheta_modular_multiplier`
(row `2.6.3`, restated by row `11.7.2` `p13:lem:varthlaw`). -/
noncomputable def omegaMult (γ : SL(2, ℤ)) : ℂ :=
  Classical.choose (jacobiTheta_modular_multiplier γ)

/-! ### Rows 11.7.1, 11.7.3–11.7.10: Congruence laws for `Φ`, `Θ`, and theta monomials -/

/-- **Lemma 11.7.1** (`p13:lem:shiftvar`). For `w = (δ, ε) ∈ ℝ²` and `τ ∈ ℍ`,
`Φ(w; τ) = e(½ δ² τ + δ(ε + 1/2)) ϑ(δ τ + ε; τ)`. -/
theorem eq_shift_jacobi (w : ℝ × ℝ) (τ : ℍ) :
    Phi w (τ : ℂ) =
      ee ((w.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
        jacobiTheta ((w.1 : ℂ) * (τ : ℂ) + (w.2 : ℂ)) (τ : ℂ) := by
  unfold Phi thetaChar MockTheta.LerchSums.jacobiTheta MockTheta.LerchSums.jacobiThetaTerm
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [ee, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Lemma 11.7.3** (`p13:lem:heis`). Integer translations of the characteristic:
`Φ(w + (m, n); τ) = e(n (δ + 1/2)) Φ(w; τ)` for `(m, n) ∈ ℤ²`. -/
theorem heisenberg (m n : ℤ) (w : ℝ × ℝ) (τ : ℍ) :
    Phi (w.1 + (m : ℝ), w.2 + (n : ℝ)) (τ : ℂ) =
      ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) * Phi w (τ : ℂ) := by
  unfold Phi
  have hshiftL : ∀ (α : ℝ) (β : ℂ) (k : ℤ),
      thetaChar (α + (k : ℝ)) β τ = thetaChar α β τ := by
    intro α β k
    induction k using Int.induction_on with
    | zero => simp
    | succ j ih =>
      have h : α + (((j : ℤ) + 1 : ℤ) : ℝ) = (α + ((j : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h, (elem (α + ((j : ℤ) : ℝ)) β τ).1, ih]
    | pred j ih =>
      have h1 := (elem (α - (j : ℝ) - 1) β τ).1
      have h2 : α - (j : ℝ) - 1 + 1 = α - (j : ℝ) := by ring
      rw [h2] at h1
      have h3 : α + ((-(j : ℤ) - 1 : ℤ) : ℝ) = α - (j : ℝ) - 1 := by push_cast; ring
      have h4 : α + ((-(j : ℤ) : ℤ) : ℝ) = α - (j : ℝ) := by push_cast; ring
      rw [h3, ← h1, ← h4, ih]
  have hshiftR : ∀ (α : ℝ) (β : ℂ) (k : ℤ),
      thetaChar α (β + (k : ℂ)) τ = ee ((k : ℂ) * (α : ℂ)) * thetaChar α β τ := by
    intro α β k
    induction k using Int.induction_on with
    | zero => simp [ee]
    | succ j ih =>
      have h : β + (((j : ℤ) + 1 : ℤ) : ℂ) = (β + ((j : ℤ) : ℂ)) + 1 := by push_cast; ring
      rw [h, (elem α (β + ((j : ℤ) : ℂ)) τ).2.1, ih, ← mul_assoc]
      simp only [ee, ← Complex.exp_add]; congr 2; push_cast; ring
    | pred j ih =>
      have h1 := (elem α (β - (j : ℂ) - 1) τ).2.1
      have h2 : β - (j : ℂ) - 1 + 1 = β - (j : ℂ) := by ring
      rw [h2] at h1
      have h3 : β + ((-(j : ℤ) - 1 : ℤ) : ℂ) = β - (j : ℂ) - 1 := by push_cast; ring
      have h4 : β + ((-(j : ℤ) : ℤ) : ℂ) = β - (j : ℂ) := by push_cast; ring
      have hmul := congrArg (fun x ↦ ee (-(α : ℂ)) * x) h1
      rw [← mul_assoc] at hmul
      have hcancel : ee (-(α : ℂ)) * ee (α : ℂ) = 1 := by
        simp only [ee, ← Complex.exp_add]; rw [show 2 * π * I * -(α : ℂ) + 2 * π * I * (α : ℂ) = 0 by ring, Complex.exp_zero]
      rw [hcancel, one_mul] at hmul
      rw [h3, ← hmul, ← h4, ih, ← mul_assoc]
      simp only [ee, ← Complex.exp_add]; congr 2; push_cast; ring
  have h1 : w.1 + (m : ℝ) + 1 / 2 = (w.1 + 1 / 2) + (m : ℝ) := by ring
  have h2 : ((w.2 + (n : ℝ) + 1 / 2 : ℝ) : ℂ) = ((w.2 + 1 / 2 : ℝ) : ℂ) + (n : ℂ) := by
    push_cast; ring
  rw [h1, hshiftL, h2, hshiftR]
  congr 2; push_cast; ring

/-- **Proposition 11.7.4** (`p13:prop:genlaw`). Transformation law of `Φ` for an arbitrary
`γ ∈ SL(2, ℤ)` and `w = (δ₁, ε₁) ∈ ℝ²`, with `(δ, ε) = w γ`. -/
theorem general_law (γ : SL(2, ℤ)) (w : ℝ × ℝ) (τ : ℍ) :
    let w' : ℝ × ℝ := rowMulSL w γ
    Phi w ((γ • τ : ℍ) : ℂ) =
      omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) *
        Phi w' (τ : ℂ) := by
  dsimp only
  set w' : ℝ × ℝ := rowMulSL w γ
  set s : ℂ := (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
  set z : ℂ := (w'.1 : ℂ) * (τ : ℂ) + (w'.2 : ℂ)
  have hs_ne : s ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
  have hact : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s := by
    simpa [s] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  have harg : (w.1 : ℂ) * ((γ • τ : ℍ) : ℂ) + (w.2 : ℂ) = z / s := by
    rw [hact]
    field_simp [hs_ne]
    simp only [z, w', rowMulSL, s]
    push_cast; ring
  rw [eq_shift_jacobi w (γ • τ), harg, hact]
  have hspec := (Classical.choose_spec (jacobiTheta_modular_multiplier γ)).1 z (τ : ℂ) τ.im_pos
  change jacobiTheta (z / s) (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) =
    omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) * jacobiTheta z (τ : ℂ) at hspec
  rw [hspec]
  have hshift' := eq_shift_jacobi w' τ
  have hee_ne : ee ((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hjac : jacobiTheta z (τ : ℂ) =
      ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ))) * Phi w' (τ : ℂ) := by
    have h1 := congrArg (fun x ↦ ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ))) * x) hshift'
    have hcancel : ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ))) *
        ee ((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) = 1 := by
      simp only [ee, ← Complex.exp_add, ← mul_add, neg_add_cancel, mul_zero, Complex.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at h1
    exact h1.symm
  rw [hjac]
  -- Algebraic identity for the quadratic phase: `w.1^2 * (a τ + b) + c z^2 - w'.1^2 * τ * s = C0 γ w * s`
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  have hquad : (w.1 : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) / 2 +
      (γ 1 0 : ℂ) * z ^ 2 / (2 * s) - (w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 =
      ((C0 γ w / 2 : ℝ) : ℂ) := by
    field_simp [hs_ne]
    simp only [z, s, w', rowMulSL, C0]
    push_cast
    linear_combination
      ((γ 0 0 : ℂ) * (w.1 : ℂ) ^ 2 * (τ : ℂ) + (γ 0 1 : ℂ) * (w.1 : ℂ) ^ 2) * (-hdet) +
      ((γ 0 0 : ℂ) * (γ 1 0 : ℂ) * (w.1 : ℂ) ^ 2 * (τ : ℂ) * (γ 0 1 : ℂ)) * 0
  have hexp_eq :
      ee ((w.1 : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) / 2 +
        ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
      cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
      ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ))) =
      ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) := by
    have hcexp : cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) = ee ((γ 1 0 : ℂ) * z ^ 2 / (2 * s)) := by
      simp only [ee]; congr 1; field_simp [hs_ne]
    rw [hcexp]
    simp only [ee, ← Complex.exp_add]
    congr 1
    have hsum : (w.1 : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) / 2 +
        ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ) + (γ 1 0 : ℂ) * z ^ 2 / (2 * s) +
        -((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) =
        (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)) := by
      push_cast at hquad ⊢; linear_combination hquad
    linear_combination 2 * π * I * hsum
  calc
    ee ((w.1 : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) / 2 +
        ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
      (omegaMult γ * sqrtBranch s * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
        (ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ))) * Phi w' (τ : ℂ)))
        = omegaMult γ * sqrtBranch s *
            (ee ((w.1 : ℂ) ^ 2 * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / s) / 2 +
                ((w.1 * (w.2 + 1 / 2) : ℝ) : ℂ)) *
              cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / s) *
              ee (-((w'.1 : ℂ) ^ 2 * (τ : ℂ) / 2 + ((w'.1 * (w'.2 + 1 / 2) : ℝ) : ℂ)))) *
            Phi w' (τ : ℂ) := by ring
    _ = _ := by rw [hexp_eq]

/-- **Lemma 11.7.5** (`p13:lem:phaseint`). For `N, t ≥ 1`, `γ ∈ Γ(2 N² t)`, and `w ∈ (1/N ℤ)²`,
`(m, n) = w γ - w ∈ (2 N t ℤ)²` and the phase `E` is an integer. -/
theorem phase_integral {N t : ℕ} (hN : 0 < N) (ht : 0 < t)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    let w' : ℝ × ℝ := rowMulSL w γ
    ∃ m n : ℤ,
      w'.1 - w.1 = (m : ℝ) ∧
      w'.2 - w.2 = (n : ℝ) ∧
      ((2 * N * t : ℤ) ∣ m) ∧
      ((2 * N * t : ℤ) ∣ n) ∧
      ∃ E : ℤ,
        C0 γ w / 2 + w.1 * (w.2 + 1 / 2) - w'.1 * (w'.2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) =
          (E : ℝ) := by
  dsimp only
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  set L : ℕ := 2 * N ^ 2 * t
  have ha_dvd : (L : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
  have hb_dvd : (L : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
  have hc_dvd : (L : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
  have hd_dvd : (L : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
  obtain ⟨a', ha'⟩ := ha_dvd
  obtain ⟨b', hb'⟩ := hb_dvd
  obtain ⟨c', hc'⟩ := hc_dvd
  obtain ⟨d', hd'⟩ := hd_dvd
  have ha_eq : γ 0 0 = 1 + (L : ℤ) * a' := by linarith
  have hd_eq : γ 1 1 = 1 + (L : ℤ) * d' := by linarith
  let m : ℤ := 2 * (N : ℤ) * (t : ℤ) * (μ * a' + μ' * c')
  let n : ℤ := 2 * (N : ℤ) * (t : ℤ) * (μ * b' + μ' * d')
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm_eq : (rowMulSL ((μ : ℝ) / N, (μ' : ℝ) / N) γ).1 - (μ : ℝ) / N = (m : ℝ) := by
    simp only [rowMulSL, m, ha_eq, hc', L]
    push_cast; field_simp [hNr]; ring
  have hn_eq : (rowMulSL ((μ : ℝ) / N, (μ' : ℝ) / N) γ).2 - (μ' : ℝ) / N = (n : ℝ) := by
    simp only [rowMulSL, n, hb', hd_eq, L]
    push_cast; field_simp [hNr]; ring
  refine ⟨m, n, hm_eq, hn_eq, ⟨μ * a' + μ' * c', by simp [m]⟩, ⟨μ * b' + μ' * d', by simp [n]⟩, ?_⟩
  let E : ℤ :=
    γ 0 0 * (t : ℤ) * b' * μ ^ 2 +
    4 * (N : ℤ) ^ 2 * (t : ℤ) ^ 2 * b' * c' * μ * μ' +
    γ 1 1 * (t : ℤ) * c' * μ' ^ 2 -
    2 * (t : ℤ) * (μ * a' + μ' * c') * μ' -
    m * n -
    (N : ℤ) * (t : ℤ) * ((μ * a' + μ' * c') - (μ * b' + μ' * d'))
  refine ⟨E, ?_⟩
  have hw1 : (rowMulSL ((μ : ℝ) / N, (μ' : ℝ) / N) γ).1 = (μ : ℝ) / N + (m : ℝ) := by linarith
  have hw2 : (rowMulSL ((μ : ℝ) / N, (μ' : ℝ) / N) γ).2 = (μ' : ℝ) / N + (n : ℝ) := by linarith
  rw [hw1, hw2]
  simp only [C0, E, m, n, hb', hc', L]
  push_cast; field_simp [hNr]; ring

/-- **Corollary 11.7.6** (`p13:cor:phasetriv`). For `N, t ≥ 1`, `γ ∈ Γ(2 N² t)`, and `w ∈ (1/N ℤ)²`,
`Φ(w; γ • τ) = ω(γ) √(c τ + d) Φ(w; τ)`. -/
theorem law_principal {N t : ℕ} (hN : 0 < N) (ht : 0 < t)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t))
    (μ μ' : ℤ) (τ : ℍ) :
    let w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
    Phi w ((γ • τ : ℍ) : ℂ) =
      omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * Phi w (τ : ℂ) := by
  dsimp only
  set w : ℝ × ℝ := ((μ : ℝ) / N, (μ' : ℝ) / N)
  obtain ⟨m, n, hm, hn, _, _, E, hE⟩ := phase_integral hN ht hγ μ μ'
  have hw'_eq : rowMulSL w γ = (w.1 + (m : ℝ), w.2 + (n : ℝ)) := by
    ext <;> dsimp only <;> linarith
  rw [general_law γ w τ]
  rw [hw'_eq, heisenberg m n w τ, ← hw'_eq]
  have hphase :
      ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
        ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) = 1 := by
    simp only [ee, ← Complex.exp_add]
    have harg : 2 * π * I * (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) +
        2 * π * I * (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) =
        (E : ℂ) * (2 * π * I) := by
      have hEC : ((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
          (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) + (n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) =
          (E : ℂ) := by
        simpa only [Complex.ofReal_intCast] using congrArg ((↑) : ℝ → ℂ) hE
      push_cast at hEC ⊢; linear_combination 2 * π * I * hEC
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I E
  calc
    omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
            (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
        (ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ) * Phi w (τ : ℂ))
        = omegaMult γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
            (ee (((C0 γ w / 2 + w.1 * (w.2 + 1 / 2) -
                (rowMulSL w γ).1 * ((rowMulSL w γ).2 + 1 / 2) : ℝ) : ℂ)) *
              ee (((n : ℝ) * (w.1 + 1 / 2) : ℝ) : ℂ)) * Phi w (τ : ℂ) := by ring
    _ = _ := by rw [hphase, mul_one]

/-- **Corollary 11.7.7** (`p13:cor:scaled`). For `M, N, t ≥ 1`, `γ ∈ Γ(2 N² M t)`, and
`x - (1/2, 1/2) ∈ (1/N ℤ)²`, with `γ_M = !![a, M b; c / M, d] ∈ Γ(2 N² t)`,
`Θ_x(M γ • τ) = ω(γ_M) √(c τ + d) Θ_x(M τ)`. -/
theorem law_scaled {M N t : ℕ} (hM : 0 < M) (hN : 0 < N) (ht : 0 < t)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M * t))
    (μ μ' : ℤ) (τ : ℍ) :
    let α : ℝ := (μ : ℝ) / N + 1 / 2
    let β : ℝ := (μ' : ℝ) / N + 1 / 2
    ∃ γM : SL(2, ℤ),
      γM ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * t) ∧
      γM 0 0 = γ 0 0 ∧
      γM 0 1 = (M : ℤ) * γ 0 1 ∧
      (M : ℤ) * γM 1 0 = γ 1 0 ∧
      γM 1 1 = γ 1 1 ∧
      thetaChar α (β : ℂ) ((M : ℂ) * ((γ • τ : ℍ) : ℂ)) =
        omegaMult γM * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
          thetaChar α (β : ℂ) ((M : ℂ) * (τ : ℂ)) := by
  dsimp only
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  set K : ℕ := 2 * N ^ 2 * t
  have hL : 2 * N ^ 2 * M * t = M * K := by ring
  have ha_dvd : ((M * K : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hL]; push_cast; rw [hmem.1, sub_self]
  have hb_dvd : ((M * K : ℕ) : ℤ) ∣ γ 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hL]; exact hmem.2.1
  have hc_dvd : ((M * K : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hL]; exact hmem.2.2.1
  have hd_dvd : ((M * K : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hL]; push_cast; rw [hmem.2.2.2, sub_self]
  obtain ⟨c', hc'⟩ := hc_dvd
  let cM : ℤ := (K : ℤ) * c'
  have hcM_eq : (M : ℤ) * cM = γ 1 0 := by
    simp only [cM]; rw [hc']; push_cast; ring
  let γM : SL(2, ℤ) := ⟨!![γ 0 0, (M : ℤ) * γ 0 1; cM, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    rw [← hcM_eq] at hdet; linarith⟩
  have hγM_mem : γM ∈ CongruenceSubgroup.Gamma K := by
    rw [CongruenceSubgroup.Gamma_mem]
    have hK_dvd_MK : (K : ℤ) ∣ ((M * K : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((γ 0 0 : ℤ) : ZMod K) = 1
      have : (K : ℤ) ∣ (γ 0 0 - 1) := dvd_trans hK_dvd_MK ha_dvd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) K).mpr this
      push_cast at h0; exact sub_eq_zero.mp h0
    · change (((M : ℤ) * γ 0 1 : ℤ) : ZMod K) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_trans hK_dvd_MK hb_dvd) _
    · change ((cM : ℤ) : ZMod K) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c', rfl⟩
    · change ((γ 1 1 : ℤ) : ZMod K) = 1
      have : (K : ℤ) ∣ (γ 1 1 - 1) := dvd_trans hK_dvd_MK hd_dvd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) K).mpr this
      push_cast at h0; exact sub_eq_zero.mp h0
  refine ⟨γM, hγM_mem, rfl, rfl, hcM_eq, rfl, ?_⟩
  let τM : ℍ := scaleUHP M hM τ
  have hact : ((γM • τM : ℍ) : ℂ) = (M : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((γ 0 0 : ℂ) * ((M : ℂ) * (τ : ℂ)) + ((M : ℤ) * γ 0 1 : ℤ)) /
        ((cM : ℂ) * ((M : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ)) =
      (M : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))
    have hc : (γ 1 0 : ℂ) = (M : ℂ) * (cM : ℂ) := by exact_mod_cast hcM_eq.symm
    rw [hc]; push_cast; ring
  have hden : (γM 1 0 : ℂ) * (τM : ℂ) + (γM 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change (cM : ℂ) * ((M : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) = _
    have hc : (γ 1 0 : ℂ) = (M : ℂ) * (cM : ℂ) := by exact_mod_cast hcM_eq.symm
    rw [hc]; ring
  have hlp := law_principal hN ht hγM_mem μ μ' τM
  dsimp only [Phi] at hlp
  rw [hact, hden] at hlp
  simpa [τM, scaleUHP] using hlp

private lemma thetaZero_I_ne_zero : thetaZero (I : ℂ) ≠ 0 := by
  intro h0
  unfold thetaZero at h0
  have h2I : (2 : ℂ) * I = ((0 : ℝ) : ℂ) + I * ((2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2I] at h0
  have hsum_pos : 0 < (thetaChar 0 0 (I * (2 : ℂ))).re := by
    -- Direct norm bound `‖thetaChar 0 0 (I * 2) - 1‖ ≤ 4 / (2 π) < 1`
    have hre : ∀ n : ℤ,
        ee ((((n : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (I * (2 : ℂ)) / 2 + (((n : ℝ) + 0 : ℝ) : ℂ) * 0) =
          ((Real.exp (-2 * π * (n : ℝ) ^ 2) : ℝ) : ℂ) := fun n ↦ by
      simp only [ee, Complex.ofReal_exp]; congr 1
      have hI2 : I ^ 2 = -1 := I_sq
      push_cast; linear_combination π * (n : ℂ) ^ 2 * (2 * hI2)
    have hsumm : Summable (fun n : ℤ ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)) := by
      have hr : Real.exp (-(2 * π)) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
      have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hr
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            nlinarith
        simp only [Int.cast_natCast]; nlinarith [Real.pi_pos]
      · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            nlinarith
        simp only [Int.cast_neg, Int.cast_natCast, neg_sq]; nlinarith [Real.pi_pos]
    unfold thetaChar
    simp_rw [hre]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    have hle : Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℤ, Real.exp (-2 * π * (n : ℝ) ^ 2) :=
      hsumm.le_tsum (0 : ℤ) (fun _ _ ↦ (Real.exp_pos _).le)
    have h0val : Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
    linarith
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_ofNat] at h0
  rw [h0, Complex.zero_re] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- **Lemma 11.7.8** (`p13:lem:omegatheta`). For `γ ∈ Γ(8)`: if `c ≠ 0` then
`ω(γ) = ε_d⁻¹ (2c / d)`; if `c = 0` then `ω(γ) = 1`. -/
theorem omega_eq_nu_theta {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 8) :
    (γ 1 0 ≠ 0 →
      omegaMult γ = (epsD (γ 1 1))⁻¹ * (extJacobiSym (2 * γ 1 0) (γ 1 1) : ℂ)) ∧
    (γ 1 0 = 0 → omegaMult γ = 1) := by
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  have hb8 : (8 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
  have hc8 : (8 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
  have hd8 : (8 : ℤ) ∣ (γ 1 1 - 1) := by
    change ((8 : ℕ) : ℤ) ∣ (γ 1 1 - 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
  obtain ⟨b', hb'⟩ := hb8
  let γ'' : SL(2, ℤ) := ⟨!![γ 0 0, 4 * b'; 2 * γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    rw [hb'] at hdet; linarith⟩
  have hγ''_mem : γ'' ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (4 : ℤ) ∣ (2 * γ 1 0)
    obtain ⟨c', hc'⟩ := hc8
    exact ⟨4 * c', by linarith⟩
  -- Compare `law_principal` (at `N=2, t=1`, `w=(-1/2, -1/2)`, `σ=2I`) with `theta_gamma0_four γ''` at `I`
  let τ0 : ℍ := ⟨I, by simp⟩
  let σ0 : ℍ := ⟨2 * I, by simp⟩
  have hlp := law_principal (N := 2) (t := 1) (by norm_num) (by norm_num) hγ (-1) (-1) σ0
  dsimp only [Phi] at hlp
  have hhalf : ((-1 : ℤ) : ℝ) / (2 : ℕ) + 1 / 2 = 0 := by norm_num
  rw [hhalf] at hlp
  simp only [Complex.ofReal_zero] at hlp
  have hact : ((γ • σ0 : ℍ) : ℂ) = 2 * ((γ'' • τ0 : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((γ 0 0 : ℂ) * (2 * I) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (2 * I) + (γ 1 1 : ℂ)) =
      2 * (((γ 0 0 : ℂ) * I + ((4 * b' : ℤ) : ℂ)) / (((2 * γ 1 0 : ℤ) : ℂ) * I + (γ 1 1 : ℂ)))
    have hbC : (γ 0 1 : ℂ) = 8 * (b' : ℂ) := by exact_mod_cast hb'
    rw [hbC]; push_cast; ring
  have hden : (γ 1 0 : ℂ) * (σ0 : ℂ) + (γ 1 1 : ℂ) =
      (γ'' 1 0 : ℂ) * (τ0 : ℂ) + (γ'' 1 1 : ℂ) := by
    change (γ 1 0 : ℂ) * (2 * I) + (γ 1 1 : ℂ) = ((2 * γ 1 0 : ℤ) : ℂ) * I + (γ 1 1 : ℂ)
    push_cast; ring
  rw [hact, hden] at hlp
  have hθlaw := theta_gamma0_four hγ''_mem τ0
  unfold thetaZero at hθlaw
  change thetaChar 0 0 (2 * ((γ'' • τ0 : ℍ) : ℂ)) =
    omegaMult γ * sqrtBranch ((γ'' 1 0 : ℂ) * (τ0 : ℂ) + (γ'' 1 1 : ℂ)) * thetaChar 0 0 (2 * (τ0 : ℂ)) at hlp
  have hcmp : omegaMult γ * (sqrtBranch ((γ'' 1 0 : ℂ) * (τ0 : ℂ) + (γ'' 1 1 : ℂ)) * thetaChar 0 0 (2 * (τ0 : ℂ))) =
      nuTheta γ'' * (sqrtBranch ((γ'' 1 0 : ℂ) * (τ0 : ℂ) + (γ'' 1 1 : ℂ)) * thetaChar 0 0 (2 * (τ0 : ℂ))) := by
    linear_combination hθlaw - hlp
  have hne : sqrtBranch ((γ'' 1 0 : ℂ) * (τ0 : ℂ) + (γ'' 1 1 : ℂ)) * thetaChar 0 0 (2 * (τ0 : ℂ)) ≠ 0 :=
    mul_ne_zero (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ'' τ0))
      (by simpa [thetaZero, τ0] using thetaZero_I_ne_zero)
  have homega : omegaMult γ = nuTheta γ'' := mul_right_cancel₀ hne hcmp
  constructor
  · intro _; exact homega
  · intro hc0
    rw [homega]
    unfold nuTheta epsD extJacobiSym
    have hγ''10 : γ'' 1 0 = 2 * γ 1 0 := rfl
    have hγ''11 : γ'' 1 1 = γ 1 1 := rfl
    rw [hγ''10, hγ''11]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    rw [hc0, mul_zero, sub_zero] at hdet
    have hd1 : γ 1 1 = 1 := by
      obtain ⟨k, hk⟩ := hd8
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with ha | ha <;> (rw [ha] at hdet; omega)
    rw [hc0, hd1]; norm_num

/-- **Proposition 11.7.9** (`p13:prop:monomialcong`). Every theta monomial `m` with even `N` and
common scale `M = m.scaleLcm` satisfies `m(γ • τ) = ν_θ(γ) √(c τ + d) m(τ)` for all
`γ ∈ Γ(2 N² M)`. -/
theorem monomial_principal (m : ThetaMonomial)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * m.N ^ 2 * m.scaleLcm)) (τ : ℍ) :
    m.eval (γ • τ) =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * m.eval τ := by
  obtain ⟨K, hK⟩ := m.hN_even
  have hN2K : m.N = 2 * K := by omega
  have hK_pos : 0 < K := by have := m.hN_pos; omega
  have hscale_pos : 0 < m.scaleLcm := by
    unfold ThetaMonomial.scaleLcm
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact (m.hM_pos i).ne' hi
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  have h8M_dvd_L : (8 * m.scaleLcm : ℕ) ∣ (2 * m.N ^ 2 * m.scaleLcm) := by
    refine ⟨K ^ 2, ?_⟩; rw [hN2K]; ring
  have hd_dvd : ((2 * m.N ^ 2 * m.scaleLcm : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
  have hd8 : (8 : ℤ) ∣ (γ 1 1 - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨m.scaleLcm, rfl⟩ h8M_dvd_L)) hd_dvd
  have hd8M : ((8 * m.scaleLcm : ℕ) : ℤ) ∣ (γ 1 1 - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr h8M_dvd_L) hd_dvd
  have heps1 : epsD (γ 1 1) = 1 := by
    unfold epsD; obtain ⟨q, hq⟩ := hd8; rw [if_pos (by omega)]
  -- For each factor `i`, prove `Θ_{x_i}(M_i (γ • τ)) = ν_θ(γ) √(c τ + d) Θ_{x_i}(M_i τ)`
  have hfactor : ∀ i : Fin m.k,
      thetaChar ((m.a i : ℝ) / m.N) (((m.b i : ℝ) / m.N : ℝ) : ℂ) ((m.M i : ℂ) * ((γ • τ : ℍ) : ℂ)) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
          thetaChar ((m.a i : ℝ) / m.N) (((m.b i : ℝ) / m.N : ℝ) : ℂ) ((m.M i : ℂ) * (τ : ℂ)) := by
    intro i
    have hMi_dvd : m.M i ∣ m.scaleLcm := Finset.dvd_lcm (Finset.mem_univ i)
    let ti : ℕ := m.scaleLcm / m.M i
    have hti_eq : m.M i * ti = m.scaleLcm := Nat.mul_div_cancel' hMi_dvd
    have hscale_pos : 0 < m.scaleLcm := by
      refine Nat.pos_of_ne_zero ?_
      unfold ThetaMonomial.scaleLcm
      intro h0
      have := Finset.lcm_eq_zero_iff.mp h0
      obtain ⟨j, _, hj⟩ := this
      exact (m.hM_pos j).ne' hj
    have hti_pos : 0 < ti :=
      Nat.div_pos (Nat.le_of_dvd hscale_pos hMi_dvd) (m.hM_pos i)
    have hL_eq : 2 * m.N ^ 2 * m.M i * ti = 2 * m.N ^ 2 * m.scaleLcm := by
      rw [← hti_eq]; ring
    have hγ' : γ ∈ CongruenceSubgroup.Gamma (2 * m.N ^ 2 * m.M i * ti) := by rwa [hL_eq]
    obtain ⟨γM, hγM_mem, h00, h01, h10, h11, hlaw⟩ :=
      law_scaled (m.hM_pos i) m.hN_pos hti_pos hγ' (m.a i - K) (m.b i - K) τ
    have ha_eq : ((m.a i - (K : ℤ) : ℤ) : ℝ) / m.N + 1 / 2 = (m.a i : ℝ) / m.N := by
      have hNr : (m.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.hN_pos.ne'
      have hN2Kr : (m.N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hN2K
      push_cast; field_simp [hNr]; rw [hN2Kr]; ring
    have hb_eq : (((((m.b i - (K : ℤ) : ℤ) : ℝ) / m.N + 1 / 2 : ℝ) : ℂ)) =
        (((m.b i : ℝ) / m.N : ℝ) : ℂ) := by
      have hNc : (m.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.hN_pos.ne'
      have hN2Kc : (m.N : ℂ) = 2 * (K : ℂ) := by exact_mod_cast hN2K
      push_cast; field_simp [hNc]; rw [hN2Kc]; ring
    rw [ha_eq, hb_eq] at hlaw
    rw [hlaw]
    congr 2
    -- Show `omegaMult γM = nuTheta γ`
    have h8_dvd_K : 8 ∣ (2 * m.N ^ 2 * ti) := ⟨K ^ 2 * ti, by rw [hN2K]; ring⟩
    have hγM8 : γM ∈ CongruenceSubgroup.Gamma 8 := by
      rw [CongruenceSubgroup.Gamma_mem] at hγM_mem ⊢
      have hdvdZ : (8 : ℤ) ∣ ((2 * m.N ^ 2 * ti : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h8_dvd_K
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 : ((2 * m.N ^ 2 * ti : ℕ) : ℤ) ∣ (γM 0 0 - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγM_mem.1, sub_self]
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γM 0 0 - 1) 8).mpr (dvd_trans hdvdZ h0)
        push_cast at h1; exact sub_eq_zero.mp h1
      · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans hdvdZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγM_mem.2.1)
      · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans hdvdZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγM_mem.2.2.1)
      · have h0 : ((2 * m.N ^ 2 * ti : ℕ) : ℤ) ∣ (γM 1 1 - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγM_mem.2.2.2, sub_self]
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γM 1 1 - 1) 8).mpr (dvd_trans hdvdZ h0)
        push_cast at h1; exact sub_eq_zero.mp h1
    have hom := omega_eq_nu_theta hγM8
    by_cases hc0 : γ 1 0 = 0
    · have hcM0 : γM 1 0 = 0 := by
        have h1 : (m.M i : ℤ) * γM 1 0 = 0 := by rw [h10, hc0]
        exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr (m.hM_pos i).ne')
      rw [hom.2 hcM0]
      unfold nuTheta extJacobiSym
      rw [heps1, inv_one, one_mul, hc0]
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
      rw [hc0, mul_zero, sub_zero] at hdet
      have hd1 : γ 1 1 = 1 := by
        obtain ⟨q, hq⟩ := hd8
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with ha | ha <;> (rw [ha] at hdet; omega)
      rw [hd1]; norm_num
    · have hcM0 : γM 1 0 ≠ 0 := fun h ↦ hc0 (by rw [← h10, h, mul_zero])
      rw [hom.1 hcM0, h11]
      unfold nuTheta
      rw [heps1, inv_one, one_mul, one_mul]
      -- Prove `extJacobiSym (2 * γM 1 0) (γ 1 1) = extJacobiSym (γ 1 0) (γ 1 1)`
      congr 1
      have hd_odd : Odd (γ 1 1).natAbs := by
        obtain ⟨q, hq⟩ := hd8; exact Nat.odd_iff.mpr (by omega)
      have h2d : jacobiSym 2 (γ 1 1).natAbs = 1 := by
        rw [jacobiSym.at_two hd_odd, ← Int.cast_natCast (R := ZMod 8), ZMod.χ₈_int_eq_if_mod_eight]
        obtain ⟨q, hq⟩ := hd8
        have hmod : ((γ 1 1).natAbs : ℤ) % 8 = 1 ∨ ((γ 1 1).natAbs : ℤ) % 8 = 7 := by
          rcases Int.natAbs_eq (γ 1 1) with h | h <;> [left; right] <;> omega
        have hmod2 : ((γ 1 1).natAbs : ℤ) % 2 ≠ 0 := by obtain ⟨u, hu⟩ := hd_odd; omega
        rw [if_neg hmod2, if_pos hmod]
      -- Show `jacobiSym (m.M i : ℤ) (γ 1 1).natAbs = 1`
      have hMid : jacobiSym (m.M i : ℤ) (γ 1 1).natAbs = 1 := by
        let s : ℕ := (m.M i).factorization 2
        let M' : ℕ := m.M i / 2 ^ s
        have h2s : 2 ^ s ∣ m.M i := Nat.ordProj_dvd (m.M i) 2
        have hMfac : m.M i = 2 ^ s * M' := (Nat.mul_div_cancel' h2s).symm
        have hM'_odd : Odd M' := by
          refine Nat.odd_iff.mpr ?_
          by_contra h
          have h2M' : 2 ∣ M' := Nat.dvd_of_mod_eq_zero (by omega)
          have h2s1 : 2 ^ (s + 1) ∣ m.M i := by
            obtain ⟨u, hu⟩ := h2M'; refine ⟨u, ?_⟩; rw [hMfac, hu, pow_succ]; ring
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (m.hM_pos i).ne').mp h2s1
          omega
        have hM'_dvd_d1 : (M' : ℤ) ∣ (γ 1 1 - 1) := by
          have h1 : M' ∣ m.scaleLcm := dvd_trans ⟨2 ^ s, by rw [hMfac, mul_comm]⟩ hMi_dvd
          have h2 : M' ∣ 8 * m.scaleLcm := dvd_mul_of_dvd_right h1 8
          exact dvd_trans (Int.natCast_dvd_natCast.mpr h2) hd8M
        have hcop_M' : Nat.Coprime M' (γ 1 1).natAbs := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          have hg1 : (Nat.gcd M' (γ 1 1).natAbs : ℤ) ∣ (γ 1 1 - 1) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hM'_dvd_d1
          have hg2 : (Nat.gcd M' (γ 1 1).natAbs : ℤ) ∣ γ 1 1 :=
            Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
          have hg3 : (Nat.gcd M' (γ 1 1).natAbs : ℤ) ∣ 1 := by
            have := dvd_sub hg2 hg1; rwa [sub_sub_cancel] at this
          have hle := Int.le_of_dvd (by norm_num) hg3
          have hpos : 0 < Nat.gcd M' (γ 1 1).natAbs :=
            Nat.pos_of_ne_zero fun h0 ↦ hM'_odd.pos.ne' (Nat.gcd_eq_zero_iff.mp h0).1
          omega
        have hM'd : jacobiSym (M' : ℤ) (γ 1 1).natAbs = 1 := by
          rw [jacobi_reciprocity hM'_odd hd_odd hcop_M']
          rcases le_or_gt 0 (γ 1 1) with hd_nn | hd_neg
          · have hd_eq : ((γ 1 1).natAbs : ℤ) = γ 1 1 := Int.natAbs_of_nonneg hd_nn
            have hmod : ((γ 1 1).natAbs : ℤ) ≡ (1 : ℤ) [ZMOD (M' : ℤ)] :=
              Int.modEq_iff_dvd.mpr (by obtain ⟨u, hu⟩ := hM'_dvd_d1; exact ⟨-u, by linarith⟩)
            rw [jacobi_basic.2.2.1 _ _ M' hM'_odd hmod, jacobiSym.one_left, one_mul]
            obtain ⟨q, hq⟩ := hd8
            have heven : Even (((γ 1 1).natAbs - 1) / 2) := by
              refine Nat.even_iff.mpr ?_; omega
            obtain ⟨u, hu⟩ := heven
            rw [hu, show u + u = 2 * u by ring, show (M' - 1) / 2 * (2 * u) = 2 * ((M' - 1) / 2 * u) by ring,
              pow_mul]; norm_num
          · have hd_eq : ((γ 1 1).natAbs : ℤ) = -γ 1 1 := by omega
            have hmod : ((γ 1 1).natAbs : ℤ) ≡ (-1 : ℤ) [ZMOD (M' : ℤ)] :=
              Int.modEq_iff_dvd.mpr (by obtain ⟨u, hu⟩ := hM'_dvd_d1; exact ⟨u, by linarith⟩)
            rw [jacobi_basic.2.2.1 _ _ M' hM'_odd hmod, (jacobi_basic.2.2.2.2.2 M' hM'_odd).1]
            obtain ⟨q, hq⟩ := hd8
            have hodd_half : Odd (((γ 1 1).natAbs - 1) / 2) := by
              refine Nat.odd_iff.mpr ?_; omega
            obtain ⟨u, hu⟩ := hodd_half
            rw [hu, show (M' - 1) / 2 * (2 * u + 1) = (M' - 1) / 2 + 2 * ((M' - 1) / 2 * u) by ring,
              pow_add, pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, mul_one,
              ← pow_add, ← two_mul, pow_mul]; norm_num
        have h2pow : jacobiSym ((2 : ℤ) ^ s) (γ 1 1).natAbs = 1 := by
          induction s with
          | zero => simp
          | succ k ih => rw [pow_succ, jacobiSym.mul_left, ih, h2d, one_mul]
        have hMcast : (m.M i : ℤ) = (2 : ℤ) ^ s * (M' : ℤ) := by exact_mod_cast hMfac
        rw [hMcast, jacobiSym.mul_left, h2pow, hM'd, one_mul]
      have hjac_eq : jacobiSym (2 * γM 1 0) (γ 1 1).natAbs = jacobiSym (γ 1 0) (γ 1 1).natAbs := by
        have h1 : jacobiSym ((m.M i : ℤ) * (2 * γM 1 0)) (γ 1 1).natAbs =
            jacobiSym (2 * γ 1 0) (γ 1 1).natAbs := by
          congr 1; linarith
        rw [jacobiSym.mul_left, hMid, one_mul] at h1
        rw [h1, jacobiSym.mul_left, h2d, one_mul]
      -- Sign convention agrees because `2 * γM 1 0` and `γ 1 0` have the same sign (since `m.M i > 0`)
      unfold extJacobiSym
      have hsign_iff : (2 * γM 1 0 < 0 ↔ γ 1 0 < 0) := by
        have hMposZ : (0 : ℤ) < (m.M i : ℤ) := Int.natCast_pos.mpr (m.hM_pos i)
        constructor <;> intro h
        · rw [← h10]; nlinarith
        · rw [← h10] at h; nlinarith
      simp only [hsign_iff, hjac_eq]
  -- Multiply over all `i : Fin m.k` using `∑ i, m.e i = 1`
  unfold ThetaMonomial.eval
  have hprod :
      ∏ i : Fin m.k,
        (thetaChar ((m.a i : ℝ) / m.N) (((m.b i : ℝ) / m.N : ℝ) : ℂ)
          ((m.M i : ℂ) * ((γ • τ : ℍ) : ℂ))) ^ (m.e i) =
      (∏ i : Fin m.k, (nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) ^ (m.e i)) *
        ∏ i : Fin m.k,
          (thetaChar ((m.a i : ℝ) / m.N) (((m.b i : ℝ) / m.N : ℝ) : ℂ)
            ((m.M i : ℂ) * (τ : ℂ))) ^ (m.e i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hfactor i, mul_zpow]
  have hnu_ne : nuTheta γ ≠ 0 := by
    unfold nuTheta
    rw [heps1, inv_one, one_mul]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    have hgcd : Int.gcd (γ 1 0) (γ 1 1).natAbs = 1 := by
      have h1 : (Int.gcd (γ 1 0) (γ 1 1) : ℤ) ∣ (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) :=
        dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      rw [hdet] at h1
      have hpos : 0 < Int.gcd (γ 1 0) (γ 1 1) := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        have ⟨hc0, hd0⟩ := Int.gcd_eq_zero_iff.mp h0
        rw [hc0, hd0] at hdet; norm_num at hdet
      have hle := Int.le_of_dvd (by norm_num) h1
      have hgcd1 : Int.gcd (γ 1 0) (γ 1 1) = 1 := by omega
      rw [Int.gcd, Int.natAbs_natCast]; exact hgcd1
    unfold extJacobiSym
    rcases jacobiSym.eq_one_or_neg_one hgcd with h | h <;> split_ifs <;> simp [h]
  have hne : nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    mul_ne_zero hnu_ne (MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ))
  have hpow_sum : ∀ (s : Finset (Fin m.k)) (z : ℂ), z ≠ 0 →
      ∏ i ∈ s, z ^ (m.e i) = z ^ (∑ i ∈ s, m.e i) := by
    intro s z hz
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]
  rw [hprod, hpow_sum Finset.univ _ hne, m.he_sum, zpow_one]

/-- **Theorem 11.7.10** (`p13:thm:congsums`). A finite linear combination `F = ∑ c_k m_k` of theta
monomials with common even `N` and common scale multiple `M` satisfies
`F(γ • τ) = ν_θ(γ) √(c τ + d) F(τ)` for all `γ ∈ Γ(2 N² M)`. -/
theorem sum_congruence {N M r : ℕ} (hNpos : 0 < N) (hNeven : Even N) (hMpos : 0 < M)
    (m : Fin r → ThetaMonomial) (hmN : ∀ k, (m k).N = N) (hmM : ∀ k, (m k).scaleLcm ∣ M)
    (c : Fin r → ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * N ^ 2 * M)) (τ : ℍ) :
    let F : ℍ → ℂ := fun w ↦ ∑ k : Fin r, c k * (m k).eval w
    F (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * F τ := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hγk : γ ∈ CongruenceSubgroup.Gamma (2 * (m k).N ^ 2 * (m k).scaleLcm) := by
    rw [hmN k]
    have hdvd : ((2 * N ^ 2 * (m k).scaleLcm : ℕ) : ℤ) ∣ ((2 * N ^ 2 * M : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (mul_dvd_mul_left (2 * N ^ 2) (hmM k))
    rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : ((2 * N ^ 2 * M : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγ.1, sub_self]
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) _).mpr (dvd_trans hdvd h0)
      push_cast at h1; exact sub_eq_zero.mp h1
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.1)
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2.1)
    · have h0 : ((2 * N ^ 2 * M : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hγ.2.2.2, sub_self]
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) _).mpr (dvd_trans hdvd h0)
      push_cast at h1; exact sub_eq_zero.mp h1
  rw [monomial_principal (m k) hγk τ]; ring

end MockTheta.FifthOrderVector.Theta

namespace MockTheta.FifthOrderVector.Fifth

open MockTheta.FifthOrderVector.Theta

/-! ### Rows 11.7.11 and 11.7.13: Congruence law of the fifth-order vectors on `Γ(108000)` and `Γ₁(108000²)` -/

private lemma sc_jac2 {c d : ℤ} (hd : d % 8 = 1) :
    extJacobiSym (2 * c) d = extJacobiSym c d := by
  have hodd : Odd d.natAbs := by
    rw [Int.natAbs_odd]; exact Int.odd_iff.2 (by omega)
  have h2 : jacobiSym 2 d.natAbs = 1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : d.natAbs % 8 = 1 ∨ d.natAbs % 8 = 7 := by omega
    have h2' : d.natAbs % 2 = 1 := by omega
    rcases this with h | h <;> simp [h, h2']
  unfold extJacobiSym
  have hiff : (2 * c < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0) := by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  simp only [hiff, jacobiSym.mul_left, h2, one_mul]

private lemma sc_A_law : ∀ F ∈ ([A1, A2, A3, A4] : List (ℍ → ℂ)),
    ∀ γ ∈ CongruenceSubgroup.Gamma 54000, ∀ τ : ℍ,
      F (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * F τ := by
  intro F hF γ hγ τ
  obtain ⟨c₁, c₂, m₁, m₂, hN1, hN2, hS1, hS2, hFeq⟩ := terms_are_monomials F hF
  have h := sum_congruence (N := 30) (M := 30) (r := 2) (by norm_num) (by decide) (by norm_num)
    ![m₁, m₂] (fun k => by fin_cases k <;> simp [hN1, hN2])
    (fun k => by fin_cases k <;> simp [hS1, hS2]) ![c₁, c₂] (γ := γ)
    (by rw [show (2 * 30 ^ 2 * 30 : ℕ) = 54000 by norm_num]; exact hγ) τ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [hFeq, hFeq, h]

private lemma sc_mem {a b c d : ℤ} (hdet : a * d - b * c = 1) (ha : (54000 : ℤ) ∣ a - 1)
    (hb : (54000 : ℤ) ∣ b) (hc : (54000 : ℤ) ∣ c) (hd : (54000 : ℤ) ∣ d - 1) :
    (⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩ : SL(2, ℤ)) ∈
      CongruenceSubgroup.Gamma 54000 := by
  refine CongruenceSubgroup.Gamma_mem.2 ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 54000).2 ha
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 54000).2 hb
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 54000).2 hc
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 54000).2 hd
  push_cast at h1 h4
  refine ⟨by linear_combination h1, h2, h3, by linear_combination h4⟩

private lemma sc_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

private lemma sc_slash {F : ℍ → ℂ} {g : ℍ → ℍ} {γ γ' : SL(2, ℤ)}
    (hlaw : ∀ τ : ℍ, F (γ' • τ) = nuTheta γ' *
      sqrtBranch ((γ' 1 0 : ℂ) * (τ : ℂ) + (γ' 1 1 : ℂ)) * F τ)
    (hg : ∀ τ : ℍ, g (γ • τ) = γ' • g τ)
    (hj : ∀ τ : ℍ, (γ' 1 0 : ℂ) * ((g τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))
    (hν : nuTheta γ' = nuTheta γ) (τ : ℍ) :
    (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))⁻¹ * F (g (γ • τ)) = nuTheta γ * F (g τ) := by
  have hs := MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  rw [hg, hlaw, hj, hν]
  field_simp

/-- **Theorem 11.7.11** (`p13:thm:fifthcong`). On `Γ(108000)`:
(a) each of the six components `C₁, …, C₆` of `F₅` satisfies `C_j | γ = ν_θ(γ) C_j`;
(b) `R(γ) = ν_θ(γ) I₆`, and hence every component of `H_{5, 1}` and `H_{5, 2}` satisfies
`u | γ = ν_θ(γ) u`. -/
theorem six_forms_congruence {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 108000) :
    (∀ (j : Fin 6) (τ : ℍ), slashHalf (component j) γ τ = nuTheta γ * component j τ) ∧
    Rmat γ = nuTheta γ • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    ∀ (j : Fin 6) (τ : ℍ),
      slashHalf (fun w ↦ MockTheta.FifthOrder.Fifth.H51 (w : ℂ) j) γ τ =
        nuTheta γ * MockTheta.FifthOrder.Fifth.H51 (τ : ℂ) j ∧
      slashHalf (fun w ↦ MockTheta.FifthOrder.Fifth.H52 (w : ℂ) j) γ τ =
        nuTheta γ * MockTheta.FifthOrder.Fifth.H52 (τ : ℂ) j := by
  -- integer congruences
  have hG := CongruenceSubgroup.Gamma_mem.1 hγ
  have hdv : ∀ x : ℤ, ((x : ZMod 108000) = 0) → (108000 : ℤ) ∣ x := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 108000).1 hx
  have ha : (108000 : ℤ) ∣ γ 0 0 - 1 := hdv _ (by push_cast; rw [hG.1, sub_self])
  have hb : (108000 : ℤ) ∣ γ 0 1 := hdv _ hG.2.1
  have hc : (108000 : ℤ) ∣ γ 1 0 := hdv _ hG.2.2.1
  have hd : (108000 : ℤ) ∣ γ 1 1 - 1 := hdv _ (by push_cast; rw [hG.2.2.2, sub_self])
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  obtain ⟨tb, htb⟩ := hb
  obtain ⟨tc, htc⟩ := hc
  have hd8 : γ 1 1 % 8 = 1 := by omega
  have hcop : IsCoprime (γ 1 0) (γ 1 1) := ⟨-γ 0 1, γ 0 0, by linear_combination hdet⟩
  have hcop' : IsCoprime (γ 1 0) (γ 1 1 - γ 1 0) :=
    ⟨γ 0 0 - γ 0 1, γ 0 0, by linear_combination hdet⟩
  have hdodd : Odd (γ 1 1) := Int.odd_iff.2 (by omega)
  -- the three relevant matrices
  set g2 : SL(2, ℤ) := ⟨!![γ 0 0, 54000 * tb; 2 * γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two_of]; linear_combination hdet + (γ 1 0) * htb⟩ with hg2
  have hc54 : (54000 : ℤ) ∣ γ 1 0 := by rw [htc]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hc2 : (54000 : ℤ) ∣ 2 * γ 1 0 := dvd_mul_of_dvd_right hc54 2
  have ha54 : (54000 : ℤ) ∣ γ 0 0 - 1 := dvd_trans (by norm_num) ha
  have hd54 : (54000 : ℤ) ∣ γ 1 1 - 1 := dvd_trans (by norm_num) hd
  have z1 : ∀ x : ℤ, (54000 : ℤ) ∣ x - 1 → (x : ZMod 54000) = 1 := fun x hx => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) 54000).2 hx
    push_cast at this; linear_combination this
  have z0 : ∀ x : ℤ, (54000 : ℤ) ∣ x → (x : ZMod 54000) = 0 := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 54000).2 hx
  have hb54 : (54000 : ℤ) ∣ γ 0 1 := by rw [htb]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hγ' : γ ∈ CongruenceSubgroup.Gamma 54000 :=
    CongruenceSubgroup.Gamma_mem.2 ⟨z1 _ ha54, z0 _ hb54, z0 _ hc54, z1 _ hd54⟩
  have hg2m : g2 ∈ CongruenceSubgroup.Gamma 54000 :=
    sc_mem (by linear_combination hdet + (γ 1 0) * htb) ha54 (dvd_mul_right _ _) hc2 hd54
  have hsum : (108000 : ℤ) ∣ γ 0 1 + γ 1 1 - γ 0 0 - γ 1 0 := by
    have : γ 0 1 + γ 1 1 - γ 0 0 - γ 1 0 = γ 0 1 + (γ 1 1 - 1) - (γ 0 0 - 1) - γ 1 0 := by ring
    rw [this, htb, htc]
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_right _ _) hd) ha) (dvd_mul_right _ _)
  obtain ⟨ts, hts⟩ := hsum
  set g3 : SL(2, ℤ) := ⟨!![γ 0 0 + γ 1 0, 54000 * ts; 2 * γ 1 0, γ 1 1 - γ 1 0], by
    rw [Matrix.det_fin_two_of]; linear_combination hdet + (γ 1 0) * hts⟩ with hg3
  have e1 : (54000 : ℤ) ∣ γ 0 0 + γ 1 0 - 1 := by
    rw [show γ 0 0 + γ 1 0 - 1 = (γ 0 0 - 1) + γ 1 0 by ring]; exact dvd_add ha54 hc54
  have e4 : (54000 : ℤ) ∣ γ 1 1 - γ 1 0 - 1 := by
    rw [show γ 1 1 - γ 1 0 - 1 = (γ 1 1 - 1) - γ 1 0 by ring]; exact dvd_sub hd54 hc54
  have hg3m : g3 ∈ CongruenceSubgroup.Gamma 54000 :=
    sc_mem (by linear_combination hdet + (γ 1 0) * hts) e1 (dvd_mul_right _ _) hc2 e4
  -- the multipliers agree
  have hν2 : nuTheta g2 = nuTheta γ := by
    show (epsD (γ 1 1))⁻¹ * (extJacobiSym (2 * γ 1 0) (γ 1 1) : ℂ) =
      (epsD (γ 1 1))⁻¹ * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
    rw [sc_jac2 hd8]
  have hν3 : nuTheta g3 = nuTheta γ := by
    show (epsD (γ 1 1 - γ 1 0))⁻¹ * (extJacobiSym (2 * γ 1 0) (γ 1 1 - γ 1 0) : ℂ) =
      (epsD (γ 1 1))⁻¹ * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
    rw [sc_jac2 (by omega : (γ 1 1 - γ 1 0) % 8 = 1)]
    by_cases hc0 : γ 1 0 = 0
    · simp [hc0]
    · exact nu_theta_periodic (by omega : (4 : ℤ) ∣ γ 1 0) hc0 (Int.odd_iff.2 (by omega)) hdodd
        (Int.isCoprime_iff_gcd_eq_one.1 hcop') (Int.isCoprime_iff_gcd_eq_one.1 hcop)
        (Int.natAbs_dvd.2 ⟨-1, by ring⟩)
  have hj0 : ∀ τ : ℍ, (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := fun τ =>
    MockTheta.LerchSums.j_ne_zero γ τ
  -- the change of variables
  have hgh : ∀ τ : ℍ, halfUHP (γ • τ) = g2 • halfUHP τ := by
    intro τ
    apply UpperHalfPlane.ext
    rw [sc_coe g2]
    show ((γ • τ : ℍ) : ℂ) / 2 = _
    rw [sc_coe γ]
    show _ = ((γ 0 0 : ℤ) * ((τ : ℂ) / 2) + ((54000 * tb : ℤ) : ℂ)) /
      (((2 * γ 1 0 : ℤ) : ℂ) * ((τ : ℂ) / 2) + (γ 1 1 : ℂ))
    have := hj0 τ
    rw [htb] at *
    push_cast
    rw [show (2 * (γ 1 0 : ℂ)) * ((τ : ℂ) / 2) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
      by ring]
    field_simp
    ring
  have hgh1 : ∀ τ : ℍ, halfAddOneUHP (γ • τ) = g3 • halfAddOneUHP τ := by
    intro τ
    apply UpperHalfPlane.ext
    rw [sc_coe g3]
    show (((γ • τ : ℍ) : ℂ) + 1) / 2 = _
    rw [sc_coe γ]
    show _ = (((γ 0 0 + γ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + 1) / 2) + ((54000 * ts : ℤ) : ℂ)) /
      (((2 * γ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + 1) / 2) + ((γ 1 1 - γ 1 0 : ℤ) : ℂ))
    have := hj0 τ
    have hts' : ((54000 * ts : ℤ) : ℂ) = ((γ 0 1 + γ 1 1 - γ 0 0 - γ 1 0 : ℤ) : ℂ) / 2 := by
      rw [hts]; push_cast; ring
    rw [hts']
    push_cast
    rw [show 2 * (γ 1 0 : ℂ) * (((τ : ℂ) + 1) / 2) + ((γ 1 1 : ℂ) - (γ 1 0 : ℂ)) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) by ring]
    have this' : (τ : ℂ) * (γ 1 0 : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by rw [mul_comm]; exact this
    rw [div_add_one this, div_div, div_eq_div_iff (mul_ne_zero this two_ne_zero) this]
    ring
  have hjh : ∀ τ : ℍ, (g2 1 0 : ℂ) * ((halfUHP τ : ℍ) : ℂ) + (g2 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := fun τ => by
    show ((2 * γ 1 0 : ℤ) : ℂ) * ((τ : ℂ) / 2) + (γ 1 1 : ℂ) = _
    push_cast; ring
  have hjh1 : ∀ τ : ℍ, (g3 1 0 : ℂ) * ((halfAddOneUHP τ : ℍ) : ℂ) + (g3 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := fun τ => by
    show ((2 * γ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + 1) / 2) + ((γ 1 1 - γ 1 0 : ℤ) : ℂ) = _
    push_cast; ring
  have hA1 := sc_A_law A1 (by simp) γ hγ'
  have hA2 := sc_A_law A2 (by simp) γ hγ'
  have hA3 := sc_A_law A3 (by simp) g2 hg2m
  have hA4 := sc_A_law A4 (by simp) g2 hg2m
  have hA3' := sc_A_law A3 (by simp) g3 hg3m
  have hA4' := sc_A_law A4 (by simp) g3 hg3m
  have hcomp : ∀ (j : Fin 6) (τ : ℍ), slashHalf (component j) γ τ = nuTheta γ * component j τ := by
    intro j τ
    unfold slashHalf
    fin_cases j
    · show _ * component 0 (γ • τ) = _ * component 0 τ
      rw [(component_eq_A _).1, (component_eq_A _).1]
      exact sc_slash (g := id) hA1 (fun _ => rfl) (fun _ => rfl) rfl τ
    · show _ * component 1 (γ • τ) = _ * component 1 τ
      rw [(component_eq_A _).2.1, (component_eq_A _).2.1]
      exact sc_slash (g := id) hA2 (fun _ => rfl) (fun _ => rfl) rfl τ
    · show _ * component 2 (γ • τ) = _ * component 2 τ
      rw [(component_eq_A _).2.2.1, (component_eq_A _).2.2.1]
      exact sc_slash hA3 hgh hjh hν2 τ
    · show _ * component 3 (γ • τ) = _ * component 3 τ
      rw [(component_eq_A _).2.2.2.1, (component_eq_A _).2.2.2.1]
      exact sc_slash hA4 hgh hjh hν2 τ
    · show _ * component 4 (γ • τ) = _ * component 4 τ
      rw [(component_eq_A _).2.2.2.2.1, (component_eq_A _).2.2.2.2.1, mul_left_comm,
        sc_slash hA3' hgh1 hjh1 hν3 τ]
      ring
    · show _ * component 5 (γ • τ) = _ * component 5 τ
      rw [(component_eq_A _).2.2.2.2.2, (component_eq_A _).2.2.2.2.2, mul_left_comm,
        sc_slash hA4' hgh1 hjh1 hν3 τ]
      ring
  have hR : Rmat γ = nuTheta γ • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    refine ((R_gamma.2.1 γ).2.1 _ fun τ => ?_).symm
    funext j
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact hcomp j τ
  refine ⟨hcomp, hR, fun j τ => ?_⟩
  have h := R_gamma.2.2.2.2 γ τ
  rw [hR, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact ⟨congrFun h.1 j, congrFun h.2 j⟩

private lemma sg_jacK {c d : ℤ} (hd : ((108000 : ℤ) ^ 2) ∣ d - 1) :
    extJacobiSym (108000 * c) d = extJacobiSym c d := by
  obtain ⟨t, ht⟩ := hd
  norm_num at ht
  have hK : jacobiSym 108000 d.natAbs = 1 := by
    rw [show (108000 : ℤ) = 2 ^ 5 * 3375 by norm_num, jacobiSym.mul_left, jacobiSym.pow_left]
    rcases le_or_gt 0 d with hpos | hneg
    · have hn : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos
      have hodd : Odd d.natAbs := by rw [Int.natAbs_odd]; exact Int.odd_iff.2 (by omega)
      have h2 : jacobiSym 2 d.natAbs = 1 := by
        rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
        have : d.natAbs % 8 = 1 := by omega
        have h2' : d.natAbs % 2 = 1 := by omega
        simp [this, h2']
      have h3 : jacobiSym 3375 d.natAbs = 1 := by
        have := jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3375) (b := d.natAbs)
          (by decide) (by omega)
        rw [show ((3375 : ℕ) : ℤ) = 3375 by norm_num] at this
        rw [this, jacobiSym.mod_left]
        rw [show ((d.natAbs : ℕ) : ℤ) % ((3375 : ℕ) : ℤ) = 1 by
          show (d.natAbs : ℤ) % 3375 = 1
          rw [hn]; omega]
        exact jacobiSym.one_left _
      rw [h2, h3]; norm_num
    · have hn : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
      have hodd : Odd d.natAbs := by rw [Int.natAbs_odd]; exact Int.odd_iff.2 (by omega)
      have h2 : jacobiSym 2 d.natAbs = 1 := by
        rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
        have : d.natAbs % 8 = 7 := by omega
        have h2' : d.natAbs % 2 = 1 := by omega
        simp [this, h2']
      have h3 : jacobiSym 3375 d.natAbs = 1 := by
        have := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3375) (b := d.natAbs)
          (by decide) (by omega)
        rw [show ((3375 : ℕ) : ℤ) = 3375 by norm_num] at this
        rw [this, jacobiSym.mod_left]
        rw [show ((d.natAbs : ℕ) : ℤ) % ((3375 : ℕ) : ℤ) = (-1) % ((3375 : ℕ) : ℤ) by
          show (d.natAbs : ℤ) % 3375 = (-1) % 3375
          rw [hn]; omega,
          ← jacobiSym.mod_left, jacobiSym.at_neg_one (by decide)]
        rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num
      rw [h2, h3]; norm_num
  unfold extJacobiSym
  have hiff : (108000 * c < 0 ∧ d < 0) ↔ (c < 0 ∧ d < 0) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  simp only [hiff, jacobiSym.mul_left, hK, one_mul]

private lemma sg_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

/-- **Corollary 11.7.13** (`p13:cor:level`). With `K = 108000`, for any component `C` of `F₅`,
`H_{5, 1}`, or `H_{5, 2}`, the dilated function `g(τ) = C(K τ)` satisfies
`g(γ • τ) = ν_θ(γ) √(c τ + d) g(τ)` for all `γ ∈ Γ₁(K²)`. -/
theorem six_forms_gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 (108000 ^ 2))
    (j : Fin 6) (τ : ℍ) :
    let hK : 0 < (108000 : ℕ) := by norm_num
    component j (scaleUHP 108000 hK (γ • τ)) =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        component j (scaleUHP 108000 hK τ) ∧
    MockTheta.FifthOrder.Fifth.H51 ((108000 : ℂ) * ((γ • τ : ℍ) : ℂ)) j =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        MockTheta.FifthOrder.Fifth.H51 ((108000 : ℂ) * (τ : ℂ)) j ∧
    MockTheta.FifthOrder.Fifth.H52 ((108000 : ℂ) * ((γ • τ : ℍ) : ℂ)) j =
      nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
        MockTheta.FifthOrder.Fifth.H52 ((108000 : ℂ) * (τ : ℂ)) j := by
  intro hK
  obtain ⟨h00, h11, h10⟩ := (CongruenceSubgroup.Gamma1_mem _ γ).1 hγ
  have hdv : ∀ x : ℤ, ((x : ZMod (108000 ^ 2)) = 0) → ((108000 : ℤ) ^ 2) ∣ x := fun x hx => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd x (108000 ^ 2)).1 hx; exact_mod_cast this
  have ha : ((108000 : ℤ) ^ 2) ∣ γ 0 0 - 1 := hdv _ (by push_cast; rw [h00, sub_self])
  have hd : ((108000 : ℤ) ^ 2) ∣ γ 1 1 - 1 := hdv _ (by push_cast; rw [h11, sub_self])
  obtain ⟨t, ht⟩ := hdv _ h10
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  set gK : SL(2, ℤ) := ⟨!![γ 0 0, 108000 * γ 0 1; 108000 * t, γ 1 1], by
    rw [Matrix.det_fin_two_of]; linear_combination hdet + (γ 0 1) * ht⟩ with hgK
  have z1 : ∀ x : ℤ, ((108000 : ℤ) ^ 2) ∣ x - 1 → (x : ZMod 108000) = 1 := fun x hx => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) 108000).2
      (dvd_trans ⟨108000, by norm_num⟩ hx)
    push_cast at this; linear_combination this
  have hgKm : gK ∈ CongruenceSubgroup.Gamma 108000 := by
    refine CongruenceSubgroup.Gamma_mem.2 ⟨z1 _ ha, ?_, ?_, z1 _ hd⟩
    · show ((108000 * γ 0 1 : ℤ) : ZMod 108000) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _)
    · show ((108000 * t : ℤ) : ZMod 108000) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _)
  have hν : nuTheta gK = nuTheta γ := by
    show (epsD (γ 1 1))⁻¹ * (extJacobiSym (108000 * t) (γ 1 1) : ℂ) =
      (epsD (γ 1 1))⁻¹ * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
    rw [ht, show (108000 : ℤ) ^ 2 * t = 108000 * (108000 * t) by ring, sg_jacK (c := 108000 * t) hd]
  set z : ℍ := scaleUHP 108000 hK τ
  have hz : (z : ℂ) = 108000 * (τ : ℂ) := rfl
  have hj0 := MockTheta.LerchSums.j_ne_zero γ τ
  have hjK : (gK 1 0 : ℂ) * (z : ℂ) + (gK 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    show ((108000 * t : ℤ) : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) = _
    rw [hz, ht]; push_cast; ring
  have hact : ((gK • z : ℍ) : ℂ) = 108000 * ((γ • τ : ℍ) : ℂ) := by
    rw [sg_coe gK, hjK, sg_coe γ]
    show ((γ 0 0 : ℂ) * (z : ℂ) + ((108000 * γ 0 1 : ℤ) : ℂ)) / _ = _
    rw [hz]; push_cast; ring
  have hact' : gK • z = scaleUHP 108000 hK (γ • τ) := UpperHalfPlane.ext hact
  have hs := MockTheta.LerchSums.sqrtBranch_ne_zero hj0
  obtain ⟨hcomp, -, hH⟩ := six_forms_congruence hgKm
  have key : ∀ (u : ℍ → ℂ), slashHalf u gK z = nuTheta gK * u z →
      u (scaleUHP 108000 hK (γ • τ)) =
        nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * u z := by
    intro u hu
    unfold slashHalf at hu
    rw [hjK, hact', hν] at hu
    field_simp at hu
    linear_combination hu
  refine ⟨key _ (hcomp j z), ?_, ?_⟩
  · exact key (fun w ↦ MockTheta.FifthOrder.Fifth.H51 (w : ℂ) j) (hH j z).1
  · exact key (fun w ↦ MockTheta.FifthOrder.Fifth.H52 (w : ℂ) j) (hH j z).2

end MockTheta.FifthOrderVector.Fifth
