import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.SeventeenFunctions.Defs
import MockTheta.MockThetaConjectures.Toolkit
import MockTheta.ThirdSeventhVectors.Defs
import MockTheta.MockThetaConjectures.Riemann

/-!
# Watson's relations from the Lerch calculus

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.5 Watson's relations for `φ` and `ψ`: a proof from the Lerch calculus.

Defines the Lerch sums `L(a, b; P)` and `Λ(a, b; P)` (`p6:def:Lsum`) and proves their elementary
rules `(E1)`, `(E3)`, `(E4)`, Zwegers' shift formula, shift/reflection `(C)` and `(R)`, the
two-class dissection, theta values in base `q¹²`, and Watson's third order relations for `f`,
`φ`, `ψ`, `ν`, and `ω`. Also identifies `MockTheta.ThirdOrder.thirdOrder` with the local series of
`MockTheta.SeventeenFunctions.ThirdLocal`.

## Main declarations
* `MockTheta.SeventeenFunctions.lerchL`, `lerchLambda` — the Lerch sums.
* `MockTheta.SeventeenFunctions.lerchL_summable_and_eq_mu` — convergence and identification with `LerchSums.lerchMu`.
* `MockTheta.SeventeenFunctions.lerchL_elementary`, `lerchLambda_shift`, `lerchL_shift_reflection` — the rules.
* `MockTheta.SeventeenFunctions.lerchL_dissect2` — two-class dissection.
* `MockTheta.SeventeenFunctions.theta_values_q12` — theta values in base `q¹²`.
* `MockTheta.SeventeenFunctions.watson_f_psi`, `watson_phi_psi`, `watson_phi_psi_f`, `watson_nu_omega` —
  Watson's relations.
* `MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF` (and the analogues for `φ, ψ, ω, ν, χ, ρ`) — agreement
  of the two definitions of the third order functions.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.5.1`, `7.5.2`, `7.5.3`,
`7.5.4`, `7.5.5`, `7.5.6`, `7.5.7`, `7.5.8`, `7.5.9`, `7.5.10`, `7.5.11`.

Third order functions use `MockTheta.ThirdOrder.thirdOrder` directly.
-/

open Complex Real
open scoped UpperHalfPlane
open MockTheta.ThirdOrder (thirdOrder)
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.MockThetaConjectures.Hickerson (j Jprod)
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.ThirdSeventhVectors.Third (E_nu)

namespace MockTheta.SeventeenFunctions

/-! ### Row 7.5.1: Lerch sums `L(a, b; P)` and `Λ(a, b; P)` (`p6:def:Lsum`) -/

/-- **Definition 7.5.1** (`p6:def:Lsum`). For `0 < ‖P‖ < 1`, `a ∈ ℂˣ \ P^ℤ`, `b ∈ ℂˣ`,
`L(a, b; P) = ∑_{n ∈ ℤ} (-1)^n P^{n(n+1)/2} b^n / (1 - a P^n)`. -/
noncomputable def lerchL (a b P : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * P ^ (n * (n + 1) / 2) * b ^ n / (1 - a * P ^ n)

/-- Normalised Lerch sum `Λ(a, b; P) = L(a, b; P) / j(b, P)` (Definition `7.5.1`). -/
noncomputable def lerchLambda (a b P : ℂ) : ℂ :=
  lerchL a b P / j b P

/-- **Definition 7.5.1** (`p6:def:Lsum`), convergence and identification with `LerchSums.lerchMu`:
for `0 < ‖P‖ < 1`, `a, b ∈ ℂˣ`, `a ∉ P^ℤ`, the series defining `lerchL a b P` converges absolutely;
and for `P = e(τ)`, `a = e(u')`, `b = e(v')` with `a, b ∉ P^ℤ`,
`μ(u', v'; τ) = i e(-τ/8) e((u'+v')/2) Λ(a, b; P)`. -/
private lemma jacobiTheta_eq_j {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    MockTheta.LerchSums.jacobiTheta v τ =
      -I * cexp (π * I * τ / 4) * cexp (-π * I * v) * j (ee v) (ee τ) := by
  rw [MockTheta.LerchSums.jacobiTheta_triple_product v τ hτ]
  have hP1 : ‖ee τ‖ < 1 := by
    unfold ee
    rw [Complex.norm_exp]
    have hre : (2 * π * I * τ).re = -2 * π * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hm1 : Multipliable (fun n : ℕ ↦ 1 - ee τ * ee τ ^ n) :=
    MockTheta.BaileyChain.multipliable_qPochhammerInf (ee τ) hP1
  have hm2 : Multipliable (fun n : ℕ ↦ 1 - ee v * ee τ ^ n) :=
    MockTheta.BaileyChain.multipliable_qPochhammerInf (ee v) hP1
  have hm3 : Multipliable (fun n : ℕ ↦ 1 - (ee τ / ee v) * ee τ ^ n) :=
    MockTheta.BaileyChain.multipliable_qPochhammerInf (ee τ / ee v) hP1
  have hprod :
      (∏' n : ℕ, ((1 - ee τ ^ (n + 1)) * (1 - ee v * ee τ ^ n) *
        (1 - (ee v)⁻¹ * ee τ ^ (n + 1)))) =
      j (ee v) (ee τ) := by
    have hrew : (fun n : ℕ ↦ (1 - ee τ ^ (n + 1)) * (1 - ee v * ee τ ^ n) *
        (1 - (ee v)⁻¹ * ee τ ^ (n + 1))) =
        fun n : ℕ ↦ ((1 - ee τ * ee τ ^ n) * (1 - ee v * ee τ ^ n)) *
          (1 - (ee τ / ee v) * ee τ ^ n) := by
      funext n
      rw [pow_succ', div_eq_inv_mul, mul_assoc]; ring
    rw [hrew, (hm1.mul hm2).tprod_mul hm3, hm1.tprod_mul hm2]
    simp only [j, qPochhammerInf]; ring
  simpa only [ee] using congrArg (-I * cexp (π * I * τ / 4) * cexp (-π * I * v) * ·) hprod

private lemma lerchTerm_eq_term (n : ℤ) (u v τ : ℂ) :
    MockTheta.LerchSums.lerchTerm n u v τ =
      (-1 : ℂ) ^ n * ee τ ^ (n * (n + 1) / 2) * ee v ^ n / (1 - ee u * ee τ ^ n) := by
  unfold MockTheta.LerchSums.lerchTerm ee
  have heven : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_mul_succ_self n with ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  have hdiv : (((n * (n + 1) / 2 : ℤ) : ℂ)) = ((n : ℂ) ^ 2 + (n : ℂ)) / 2 := by
    obtain ⟨t, ht⟩ := heven
    have h1 : n * (n + 1) / 2 = t := by omega
    rw [h1]
    have htC : (n : ℂ) * ((n : ℂ) + 1) = 2 * (t : ℂ) := by exact_mod_cast ht
    linear_combination -htC / 2
  congr 1
  · rw [mul_assoc ((-1 : ℂ) ^ n)]
    congr 1
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, hdiv]
    congr 1; ring
  · congr 1
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; ring

private lemma not_mem_lattice_of_ne_zpow {τ u : ℂ}
    (h : ∀ m : ℤ, ee u ≠ ee τ ^ m) : u ∉ MockTheta.LerchSums.lattice τ := by
  rintro ⟨n, m, rfl⟩
  apply h n
  unfold ee
  rw [← Complex.exp_int_mul, mul_add, Complex.exp_add,
    show 2 * π * I * (m : ℂ) = (m : ℂ) * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  congr 1; ring

theorem lerchL_summable_and_eq_mu :
    (∀ {P a b : ℂ}, 0 < ‖P‖ → ‖P‖ < 1 → a ≠ 0 → b ≠ 0 → (∀ m : ℤ, a ≠ P ^ m) →
      Summable (fun n : ℤ ↦
        ‖(-1 : ℂ) ^ n * P ^ (n * (n + 1) / 2) * b ^ n / (1 - a * P ^ n)‖)) ∧
    (∀ (τ : ℍ) (u' v' : ℂ),
      let P : ℂ := ee (τ : ℂ)
      let a : ℂ := ee u'
      let b : ℂ := ee v'
      (∀ m : ℤ, a ≠ P ^ m) → (∀ m : ℤ, b ≠ P ^ m) →
      MockTheta.LerchSums.lerchMu u' v' (τ : ℂ) =
        I * ee (-(τ : ℂ) / 8) * ee ((u' + v') / 2) * lerchLambda a b P) := by
  refine ⟨?_, ?_⟩
  · intro P a b hP0 hP1 ha0 hb0 ha
    have hPne : P ≠ 0 := norm_pos_iff.mp hP0
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    let τ : ℂ := Complex.log P / (2 * π * I)
    let u : ℂ := Complex.log a / (2 * π * I)
    let v : ℂ := Complex.log b / (2 * π * I)
    have hτP : ee τ = P := by
      unfold ee; dsimp only [τ]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hPne]
    have hua : ee u = a := by
      unfold ee; dsimp only [u]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log ha0]
    have hvb : ee v = b := by
      unfold ee; dsimp only [v]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hb0]
    have hτ_im : 0 < τ.im := by
      have hlog : Real.log ‖P‖ < 0 := Real.log_neg hP0 hP1
      have him : τ.im = -Real.log ‖P‖ / (2 * π) := by
        dsimp only [τ]
        rw [Complex.div_im, Complex.log_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
          mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
        field_simp [Real.pi_ne_zero]; ring
      rw [him]
      exact div_pos (neg_pos.mpr hlog) (by positivity)
    have hu_lat : u ∉ MockTheta.LerchSums.lattice τ :=
      not_mem_lattice_of_ne_zpow (by rwa [hua, hτP])
    have hsum := MockTheta.LerchSums.lerchSeries_summable (v := v) hτ_im hu_lat
    refine hsum.congr fun n ↦ ?_
    rw [lerchTerm_eq_term, hτP, hua, hvb]
  · intro τ u' v' P a b ha hb
    unfold MockTheta.LerchSums.lerchMu MockTheta.LerchSums.lerchSeries lerchLambda lerchL
    have hser : (∑' n : ℤ, MockTheta.LerchSums.lerchTerm n u' v' (τ : ℂ)) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * P ^ (n * (n + 1) / 2) * b ^ n / (1 - a * P ^ n) :=
      tsum_congr fun n ↦ lerchTerm_eq_term n u' v' (τ : ℂ)
    rw [hser, jacobiTheta_eq_j τ.im_pos v']
    change cexp (π * I * u') /
        (-I * cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * v') * j b P) * _ = _
    have hj_ne : j b P ≠ 0 := by
      have hP0 : 0 < ‖P‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hP1 : ‖P‖ < 1 := by
        dsimp only [P, ee]; rw [Complex.norm_exp]
        have : (2 * π * I * (τ : ℂ)).re = -2 * π * (τ : ℂ).im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [this, Real.exp_lt_one_iff]
        have hmul : 0 < π * (τ : ℂ).im := mul_pos Real.pi_pos τ.im_pos
        linarith
      have hb0 : b ≠ 0 := Complex.exp_ne_zero _
      intro h0
      obtain ⟨k, hk⟩ := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.1 hb0 |>.mp h0
      exact hb k hk
    have hpre : cexp (π * I * u') /
        (-I * cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * v')) =
        I * ee (-(τ : ℂ) / 8) * ee ((u' + v') / 2) := by
      unfold ee
      have h1 : cexp (π * I * (τ : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
      have h2 : cexp (-π * I * v') ≠ 0 := Complex.exp_ne_zero _
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h1) h2)]
      calc cexp (π * I * u')
          = cexp (2 * π * I * (-(τ : ℂ) / 8) + 2 * π * I * ((u' + v') / 2) +
              π * I * (τ : ℂ) / 4 + -π * I * v') := by congr 1; ring
        _ = cexp (2 * π * I * (-(τ : ℂ) / 8)) * cexp (2 * π * I * ((u' + v') / 2)) *
              cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * v') := by
            rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
        _ = I * cexp (2 * π * I * (-(τ : ℂ) / 8)) * cexp (2 * π * I * ((u' + v') / 2)) *
              (-I * cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * v')) := by
            ring_nf; simp [I_sq]
    rw [div_mul_eq_div_div, hpre]; ring

/-! ### Rows 7.5.2–7.5.6: The Lerch calculus in five lemmas -/

/-- **Lemma 7.5.2** (`p6:lem:Lelem`). Elementary rules `(E1)`, `(E3)`, `(E4)` for `lerchL`:
for `0 < ‖P‖ < 1`, `a, b ∈ ℂˣ`, `a ∉ P^ℤ`,
* `(E1)` `a · L(a, b P; P) = L(a, b; P) - j(P b, P)`
* `(E3)` `L(a, b; P) = -a⁻¹ L(a⁻¹, b⁻¹; P)`
* `(E4)` `L(a, 1; P) = (P; P)_∞³ / j(a, P)`. -/
theorem lerchL_elementary {P a b : ℂ} (hP0 : 0 < ‖P‖) (hP1 : ‖P‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m : ℤ, a ≠ P ^ m) :
    a * lerchL a (b * P) P = lerchL a b P - j (P * b) P ∧
    lerchL a b P = -a⁻¹ * lerchL a⁻¹ b⁻¹ P ∧
    lerchL a 1 P = qPochhammerInf P P ^ 3 / j a P := by
  have hPne : P ≠ 0 := norm_pos_iff.mp hP0
  have hden : ∀ n : ℤ, 1 - a * P ^ n ≠ 0 := fun n h ↦
    ha (-n) (by
      have h1 : a * P ^ n = 1 := by linear_combination -h
      have h2 := congrArg (· * P ^ (-n)) h1
      rw [mul_assoc, ← zpow_add₀ hPne, add_neg_cancel, zpow_zero, mul_one, one_mul] at h2
      exact h2)
  refine ⟨?_, ?_, ?_⟩
  · -- (E1)
    have hs1 := (lerchL_summable_and_eq_mu.1 hP0 hP1 ha0 hb0 ha).of_norm
    have hs2 := (lerchL_summable_and_eq_mu.1 hP0 hP1 ha0 (mul_ne_zero hb0 hPne) ha).of_norm
    have hdiff : lerchL a b P - a * lerchL a (b * P) P = j (P * b) P := by
      unfold lerchL
      rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left a),
        MockTheta.MockThetaConjectures.Hickerson.j_jtp hP0 hP1 (mul_ne_zero hPne hb0)]
      refine tsum_congr fun n ↦ ?_
      have h1 : 1 - a * P ^ n ≠ 0 := hden n
      rw [mul_zpow, mul_zpow]
      have hexp : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
        have hev : (2 : ℤ) ∣ n * (n - 1) := by
          rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
        obtain ⟨u, hu⟩ := hev
        have h2 : n * (n + 1) = 2 * (u + n) := by linear_combination hu
        rw [hu, h2]; omega
      rw [← hexp, zpow_add₀ hPne, mul_div_assoc', ← sub_div]
      rw [show (-1 : ℂ) ^ n * (P ^ (n * (n - 1) / 2) * P ^ n) * b ^ n -
          a * ((-1 : ℂ) ^ n * (P ^ (n * (n - 1) / 2) * P ^ n) * (b ^ n * P ^ n)) =
          ((-1 : ℂ) ^ n * P ^ (n * (n - 1) / 2) * (P ^ n * b ^ n)) * (1 - a * P ^ n) by ring,
        mul_div_cancel_right₀ _ h1]
    linear_combination -hdiff
  · -- (E3)
    unfold lerchL
    rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hexp : (-n) * (-n + 1) / 2 = n * (n + 1) / 2 - n := by
      have hev : (2 : ℤ) ∣ n * (n + 1) := by
        rcases Int.even_mul_succ_self n with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      obtain ⟨u, hu⟩ := hev
      have h2 : (-n) * (-n + 1) = 2 * (u - n) := by linear_combination hu
      rw [hu, h2]; omega
    have hneg1 : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hdn : 1 - a * P ^ (-n) ≠ 0 := hden (-n)
    have hdn' : 1 - a⁻¹ * P ^ n ≠ 0 := by
      intro h
      apply hdn
      have h1 : a⁻¹ * P ^ n = 1 := by linear_combination -h
      have h2 : a * P ^ (-n) = 1 := by
        rw [zpow_neg, ← inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero ha0) (zpow_ne_zero n hPne))]
        field_simp [ha0, zpow_ne_zero n hPne] at h1 ⊢
        linear_combination -h1
      linear_combination -h2
    simp only [Equiv.neg_apply]
    rw [hneg1, hexp, zpow_sub₀ hPne, zpow_neg b, zpow_neg P, inv_zpow b]
    field_simp [ha0, zpow_ne_zero n hPne, hdn, hdn']
    rw [show a - P ^ n = -(P ^ n - a) by ring, div_neg, neg_neg]
  · -- (E4)
    have hPF := (MockTheta.ThirdOrder.appell_partialFraction hP0 hP1 ha0 ha).tsum_eq
    have hL1 : lerchL a 1 P =
        ∑' n : ℤ, (-1 : ℂ) ^ n * P ^ (n * (n + 1) / 2) / (1 - a * P ^ n) := by
      unfold lerchL; refine tsum_congr fun n ↦ by simp
    rw [hL1, hPF]
    have hJ1_ne : qPochhammerInf P P ≠ 0 := by
      have h := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.2.2 1 le_rfl
      simpa [Jprod, pow_one] using h
    unfold j
    have hj_ne : qPochhammerInf a P * qPochhammerInf (P / a) P * qPochhammerInf P P ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.1 ha0 |>.mp h0
      exact ha k hk
    have hab_ne : qPochhammerInf a P * qPochhammerInf (P / a) P ≠ 0 :=
      fun h ↦ hj_ne (by rw [h, zero_mul])
    field_simp [hJ1_ne, hab_ne]

/-- **Lemma 7.5.3** (`p6:lem:JS`). Zwegers' shift formula in Lerch form: for `0 < ‖P‖ < 1` and
`A, B, ζ ∈ ℂˣ` with `A, B, A ζ, B ζ ∉ P^ℤ`,
`Λ(A, B; P) = ζ Λ(A ζ, B ζ; P) + J_P³ j(A B ζ, P) j(ζ, P) / (j(A, P) j(B, P) j(A ζ, P) j(B ζ, P))`. -/
theorem lerchLambda_shift {P A B ζ : ℂ} (hP0 : 0 < ‖P‖) (hP1 : ‖P‖ < 1)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hζ0 : ζ ≠ 0)
    (hA : ∀ m : ℤ, A ≠ P ^ m) (hB : ∀ m : ℤ, B ≠ P ^ m)
    (hAζ : ∀ m : ℤ, A * ζ ≠ P ^ m) (hBζ : ∀ m : ℤ, B * ζ ≠ P ^ m) :
    lerchLambda A B P =
      ζ * lerchLambda (A * ζ) (B * ζ) P +
        qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
          (j A P * j B P * j (A * ζ) P * j (B * ζ) P) := by
  have hPne : P ≠ 0 := norm_pos_iff.mp hP0
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let τc : ℂ := Complex.log P / (2 * π * I)
  let u : ℂ := Complex.log A / (2 * π * I)
  let v : ℂ := Complex.log B / (2 * π * I)
  let z : ℂ := Complex.log ζ / (2 * π * I)
  have hτ_im : 0 < τc.im := by
    have hlog : Real.log ‖P‖ < 0 := Real.log_neg hP0 hP1
    have him : τc.im = -Real.log ‖P‖ / (2 * π) := by
      dsimp only [τc]
      rw [Complex.div_im, Complex.log_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
        mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add]
      field_simp [Real.pi_ne_zero]; ring
    rw [him]
    exact div_pos (neg_pos.mpr hlog) (by positivity)
  let τ : ℍ := ⟨τc, hτ_im⟩
  have hτP : ee (τ : ℂ) = P := by
    unfold ee; change cexp (2 * π * I * τc) = P
    dsimp only [τc]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hPne]
  have huA : ee u = A := by
    unfold ee; dsimp only [u]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hA0]
  have hvB : ee v = B := by
    unfold ee; dsimp only [v]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hB0]
  have hzζ : ee z = ζ := by
    unfold ee; dsimp only [z]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hζ0]
  have hee_add : ∀ x y : ℂ, ee (x + y) = ee x * ee y := fun x y ↦ by
    unfold ee; rw [mul_add, Complex.exp_add]
  have huz : ee (u + z) = A * ζ := by rw [hee_add, huA, hzζ]
  have hvz : ee (v + z) = B * ζ := by rw [hee_add, hvB, hzζ]
  have huvz : ee (u + v + z) = A * B * ζ := by rw [hee_add, hee_add, huA, hvB, hzζ]
  have hmu1 := lerchL_summable_and_eq_mu.2 τ u v (by rwa [huA, hτP]) (by rwa [hvB, hτP])
  have hmu2 := lerchL_summable_and_eq_mu.2 τ (u + z) (v + z)
    (by rwa [huz, hτP]) (by rwa [hvz, hτP])
  rw [hτP, huA, hvB] at hmu1
  rw [hτP, huz, hvz] at hmu2
  have hshift := MockTheta.LerchSums.lerchMu_add_add_sub hτ_im
    (not_mem_lattice_of_ne_zpow (by rwa [huA, hτP]))
    (not_mem_lattice_of_ne_zpow (by rwa [hvB, hτP]))
    (not_mem_lattice_of_ne_zpow (by rwa [huz, hτP]))
    (not_mem_lattice_of_ne_zpow (by rwa [hvz, hτP]))
  rw [hmu1, hmu2, MockTheta.LerchSums.deriv_jacobiTheta_zero_eq_eta_cube τc hτ_im,
    jacobiTheta_eq_j hτ_im (u + v + z), jacobiTheta_eq_j hτ_im z,
    jacobiTheta_eq_j hτ_im u, jacobiTheta_eq_j hτ_im v,
    jacobiTheta_eq_j hτ_im (u + z), jacobiTheta_eq_j hτ_im (v + z)] at hshift
  change _ at hshift
  have hτc_eq : ee τc = P := hτP
  rw [hτc_eq, huA, hvB, hzζ, huz, hvz, huvz] at hshift
  -- Express `eta τc ^ 3` in terms of `cexp (π * I * τc / 4)` and `qPochhammerInf P P ^ 3`
  have heta3 : MockTheta.LerchSums.eta τc ^ 3 = cexp (π * I * τc / 4) * qPochhammerInf P P ^ 3 := by
    unfold MockTheta.LerchSums.eta qPochhammerInf
    have hprod : (∏' n : ℕ, (1 - cexp (2 * π * I * τc) ^ (n + 1))) =
        ∏' n : ℕ, (1 - P * P ^ n) := by
      refine tprod_congr fun n ↦ ?_
      have : cexp (2 * π * I * τc) = P := hτP
      rw [this, pow_succ']
    rw [hprod, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  rw [heta3] at hshift
  -- Non-vanishing of `j` factors
  have hjne : ∀ {x : ℂ}, x ≠ 0 → (∀ m : ℤ, x ≠ P ^ m) → j x P ≠ 0 := fun hx0 hx h0 ↦ by
    obtain ⟨k, hk⟩ := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.1 hx0 |>.mp h0
    exact hx k hk
  have hjA := hjne hA0 hA
  have hjB := hjne hB0 hB
  have hjAζ := hjne (mul_ne_zero hA0 hζ0) hAζ
  have hjBζ := hjne (mul_ne_zero hB0 hζ0) hBζ
  -- Express `ee ((u + z + (v + z)) / 2) = ee ((u + v) / 2) * ζ`
  have hmid : ee ((u + z + (v + z)) / 2) = ee ((u + v) / 2) * ζ := by
    rw [← hzζ, ← hee_add]; congr 1; ring
  rw [hmid] at hshift
  -- Compute the prefactor ratio on the RHS of `hshift`
  have hfac_ne : I * ee (-τc / 8) * ee ((u + v) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hrhs :
      1 / (2 * π * I) *
        (-2 * π * (cexp (π * I * τc / 4) * qPochhammerInf P P ^ 3) *
          (-I * cexp (π * I * τc / 4) * cexp (-π * I * (u + v + z)) * j (A * B * ζ) P) *
          (-I * cexp (π * I * τc / 4) * cexp (-π * I * z) * j ζ P) /
        (-I * cexp (π * I * τc / 4) * cexp (-π * I * u) * j A P *
          (-I * cexp (π * I * τc / 4) * cexp (-π * I * v) * j B P) *
          (-I * cexp (π * I * τc / 4) * cexp (-π * I * (u + z)) * j (A * ζ) P) *
          (-I * cexp (π * I * τc / 4) * cexp (-π * I * (v + z)) * j (B * ζ) P))) =
      -(I * ee (-τc / 8) * ee ((u + v) / 2)) *
        (qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
          (j A P * j B P * j (A * ζ) P * j (B * ζ) P)) := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    let Eτ : ℂ := cexp (π * I * τc / 4)
    have hEτ : Eτ ≠ 0 := Complex.exp_ne_zero _
    have hE_uv : cexp (-π * I * (u + v)) ≠ 0 := Complex.exp_ne_zero _
    have hE_den : cexp (-π * I * u) * cexp (-π * I * v) *
        cexp (-π * I * (u + z)) * cexp (-π * I * (v + z)) =
        cexp (-π * I * (u + v + z)) * cexp (-π * I * z) * cexp (-π * I * (u + v)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hE_num_ne : cexp (-π * I * (u + v + z)) * cexp (-π * I * z) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hee1 : ee (-τc / 8) = Eτ⁻¹ := by
      dsimp only [Eτ]; unfold ee; rw [← Complex.exp_neg]; congr 1; ring
    have hee2 : ee ((u + v) / 2) = (cexp (-π * I * (u + v)))⁻¹ := by
      unfold ee; rw [← Complex.exp_neg]; congr 1; ring
    have hnum_grp :
        -2 * π * (Eτ * qPochhammerInf P P ^ 3) *
          (-I * Eτ * cexp (-π * I * (u + v + z)) * j (A * B * ζ) P) *
          (-I * Eτ * cexp (-π * I * z) * j ζ P) =
        (-2 * π * (-I) ^ 2 * Eτ ^ 3 * (cexp (-π * I * (u + v + z)) * cexp (-π * I * z))) *
          (qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P) := by ring
    have hden_grp :
        -I * Eτ * cexp (-π * I * u) * j A P *
          (-I * Eτ * cexp (-π * I * v) * j B P) *
          (-I * Eτ * cexp (-π * I * (u + z)) * j (A * ζ) P) *
          (-I * Eτ * cexp (-π * I * (v + z)) * j (B * ζ) P) =
        ((-I) ^ 4 * Eτ ^ 4 * (cexp (-π * I * u) * cexp (-π * I * v) *
            cexp (-π * I * (u + z)) * cexp (-π * I * (v + z)))) *
          (j A P * j B P * j (A * ζ) P * j (B * ζ) P) := by ring
    change 1 / (2 * π * I) *
        (-2 * π * (Eτ * qPochhammerInf P P ^ 3) *
          (-I * Eτ * cexp (-π * I * (u + v + z)) * j (A * B * ζ) P) *
          (-I * Eτ * cexp (-π * I * z) * j ζ P) /
        (-I * Eτ * cexp (-π * I * u) * j A P *
          (-I * Eτ * cexp (-π * I * v) * j B P) *
          (-I * Eτ * cexp (-π * I * (u + z)) * j (A * ζ) P) *
          (-I * Eτ * cexp (-π * I * (v + z)) * j (B * ζ) P))) = _
    rw [hnum_grp, hden_grp, mul_div_mul_comm, ← mul_assoc, hE_den, hee1, hee2]
    refine congrArg (· * (qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
        (j A P * j B P * j (A * ζ) P * j (B * ζ) P))) ?_
    have hI4 : (-I : ℂ) ^ 4 = 1 := by ring_nf; simp [I_sq]
    have hI2 : (-I : ℂ) ^ 2 = -1 := by ring_nf; simp [I_sq]
    rw [hI4, hI2, one_mul]
    field_simp [hpi, I_ne_zero, hEτ, hE_num_ne, hE_uv]
    ring_nf; simp [I_sq]
  rw [hrhs] at hshift
  have hcancel : (I * ee (-τc / 8) * ee ((u + v) / 2)) *
      (lerchLambda A B P -
        (ζ * lerchLambda (A * ζ) (B * ζ) P +
          qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
            (j A P * j B P * j (A * ζ) P * j (B * ζ) P))) = 0 := by
    linear_combination -hshift
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hfac_ne)

/-- **Lemma 7.5.4** (`p6:lem:convrefl`). Shift `(C)` and reflection `(R)` formulas for `L`. -/
theorem lerchL_shift_reflection {P : ℂ} (hP0 : 0 < ‖P‖) (hP1 : ‖P‖ < 1) :
    (∀ {A B ζ : ℂ}, A ≠ 0 → B ≠ 0 → ζ ≠ 0 →
      (∀ m : ℤ, A ≠ P ^ m) → (∀ m : ℤ, B ≠ P ^ m) →
      (∀ m : ℤ, A * ζ ≠ P ^ m) → (∀ m : ℤ, B * ζ ≠ P ^ m) →
      lerchL A B P =
        ζ * (j B P / j (B * ζ) P) * lerchL (A * ζ) (B * ζ) P +
          qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
            (j A P * j (A * ζ) P * j (B * ζ) P)) ∧
    (∀ {A B : ℂ}, A ≠ 0 → B ≠ 0 →
      (∀ m : ℤ, A ≠ P ^ m) → (∀ m : ℤ, B ≠ P ^ m) → (∀ m : ℤ, A ^ 2 / B ≠ P ^ m) →
      lerchL A B P =
        (A / B) * (j B P / j (A ^ 2 / B) P) * lerchL A (A ^ 2 / B) P +
          qPochhammerInf P P ^ 3 * j (A / B) P * j (A ^ 2) P /
            (j A P ^ 2 * j (A ^ 2 / B) P)) := by
  have hjne : ∀ {x : ℂ}, x ≠ 0 → (∀ m : ℤ, x ≠ P ^ m) → j x P ≠ 0 := fun hx0 hx h0 ↦ by
    obtain ⟨k, hk⟩ := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.1 hx0 |>.mp h0
    exact hx k hk
  have hC : ∀ {A B ζ : ℂ}, A ≠ 0 → B ≠ 0 → ζ ≠ 0 →
      (∀ m : ℤ, A ≠ P ^ m) → (∀ m : ℤ, B ≠ P ^ m) →
      (∀ m : ℤ, A * ζ ≠ P ^ m) → (∀ m : ℤ, B * ζ ≠ P ^ m) →
      lerchL A B P =
        ζ * (j B P / j (B * ζ) P) * lerchL (A * ζ) (B * ζ) P +
          qPochhammerInf P P ^ 3 * j (A * B * ζ) P * j ζ P /
            (j A P * j (A * ζ) P * j (B * ζ) P) := by
    intro A B ζ hA0 hB0 hζ0 hA hB hAζ hBζ
    have hL := lerchLambda_shift hP0 hP1 hA0 hB0 hζ0 hA hB hAζ hBζ
    unfold lerchLambda at hL
    have hjA := hjne hA0 hA
    have hjB := hjne hB0 hB
    have hjAζ := hjne (mul_ne_zero hA0 hζ0) hAζ
    have hjBζ := hjne (mul_ne_zero hB0 hζ0) hBζ
    have hmul := congrArg (· * j B P) hL
    field_simp [hjA, hjB, hjAζ, hjBζ] at hmul ⊢
    linear_combination hmul
  refine ⟨hC, ?_⟩
  intro A B hA0 hB0 hA hB hAB
  have hPne : P ≠ 0 := norm_pos_iff.mp hP0
  have hAinv : ∀ m : ℤ, A⁻¹ ≠ P ^ m := fun m h ↦
    hA (-m) (by rw [zpow_neg, ← h, inv_inv])
  have hBinv : ∀ m : ℤ, B⁻¹ ≠ P ^ m := fun m h ↦
    hB (-m) (by rw [zpow_neg, ← h, inv_inv])
  have hE3 := (lerchL_elementary hP0 hP1 hA0 hB0 hA).2.1
  have hC1 := hC (inv_ne_zero hA0) (inv_ne_zero hB0) (pow_ne_zero 2 hA0) hAinv hBinv
    (by intro m; rw [show A⁻¹ * A ^ 2 = A by field_simp [hA0]]; exact hA m)
    (by intro m; rw [show B⁻¹ * A ^ 2 = A ^ 2 / B by field_simp [hB0]]; exact hAB m)
  rw [show A⁻¹ * A ^ 2 = A by field_simp [hA0],
    show B⁻¹ * A ^ 2 = A ^ 2 / B by field_simp [hB0],
    show A⁻¹ * B⁻¹ * A ^ 2 = A / B by field_simp [hA0, hB0]] at hC1
  have hj_inv : ∀ {x : ℂ}, x ≠ 0 → j x⁻¹ P = -x⁻¹ * j x P := fun {x} hx ↦ by
    have h1 := MockTheta.MockThetaConjectures.Hickerson.j_mul_q hP0 hP1 (inv_ne_zero hx)
    have h2 := MockTheta.MockThetaConjectures.Hickerson.j_symm hP0 hx
    rw [div_eq_mul_inv] at h2
    rw [h2, inv_inv] at h1
    have h3 := congrArg (-x⁻¹ * ·) h1
    rw [show -x⁻¹ * (-x * j x⁻¹ P) = j x⁻¹ P by field_simp [hx]] at h3
    exact h3.symm
  rw [hE3, hC1, hj_inv hA0, hj_inv hB0]
  have hjA := hjne hA0 hA
  have hjAB := hjne (div_ne_zero (pow_ne_zero 2 hA0) hB0) hAB
  field_simp [hA0, hB0, hjA, hjAB]
  ring

/-- **Lemma 7.5.5** (`p6:lem:D2`). Two-class dissection of `L(a, b; P)` into base `R = P⁴`. -/
theorem lerchL_dissect2 {P a b : ℂ} (hP0 : 0 < ‖P‖) (hP1 : ‖P‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m : ℤ, a ≠ P ^ m ∧ a ≠ -(P ^ m)) :
    let R : ℂ := P ^ 4
    lerchL a b P =
      lerchL (a ^ 2) (-(b ^ 2) / P) R +
      a * lerchL (a ^ 2) (-(b ^ 2) * P) R -
      b * P * lerchL (a ^ 2 * P ^ 2) (-(b ^ 2) * P) R -
      a * b * P ^ 2 * lerchL (a ^ 2 * P ^ 2) (-(b ^ 2) * P ^ 3) R := by
  intro R
  have hPne : P ≠ 0 := norm_pos_iff.mp hP0
  have hR0 : 0 < ‖R‖ := by dsimp only [R]; rw [norm_pow]; exact pow_pos hP0 4
  have hR1 : ‖R‖ < 1 := by dsimp only [R]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg P) hP1 (by norm_num)
  have ha2 : ∀ m : ℤ, a ^ 2 ≠ R ^ m := fun m h ↦ by
    have hsq : a ^ 2 = (P ^ (2 * m)) ^ 2 := by
      rw [h]; dsimp only [R]; rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact (ha (2 * m)).1 h1
    · exact (ha (2 * m)).2 h1
  have ha2P2 : ∀ m : ℤ, a ^ 2 * P ^ 2 ≠ R ^ m := fun m h ↦ by
    have hsq : a ^ 2 = (P ^ (2 * m - 1)) ^ 2 := by
      have h1 : a ^ 2 * P ^ 2 = P ^ (4 * m) := by
        rw [h]; dsimp only [R]; rw [← zpow_natCast P 4, ← zpow_mul]; rfl
      have h2 : (P ^ (2 * m - 1)) ^ 2 * P ^ 2 = P ^ (4 * m) := by
        rw [← zpow_natCast (P ^ _), ← zpow_mul, ← zpow_natCast P 2, ← zpow_add₀ hPne]
        congr 1; ring
      exact mul_right_cancel₀ (pow_ne_zero 2 hPne) (h1.trans h2.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact (ha (2 * m - 1)).1 h1
    · exact (ha (2 * m - 1)).2 h1
  let f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * P ^ (n * (n + 1) / 2) * b ^ n / (1 - a * P ^ n)
  have hf_sum : Summable f :=
    (lerchL_summable_and_eq_mu.1 hP0 hP1 ha0 hb0 (fun m ↦ (ha m).1)).of_norm
  have hf_even : Summable (fun k : ℤ ↦ f (2 * k)) :=
    hf_sum.comp_injective (fun k₁ k₂ h ↦ by omega)
  have hf_odd : Summable (fun k : ℤ ↦ f (2 * k + 1)) :=
    hf_sum.comp_injective (fun k₁ k₂ h ↦ by omega)
  -- Split `∑' n : ℤ, f n = ∑' k : ℤ, f (2*k) + ∑' k : ℤ, f (2*k+1)`
  have hsplit : ∑' n : ℤ, f n = (∑' k : ℤ, f (2 * k)) + ∑' k : ℤ, f (2 * k + 1) := by
    let e : ℤ ⊕ ℤ ≃ ℤ :=
      { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
        invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
        left_inv := fun s ↦ by
          cases s with
          | inl k => simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
          | inr k =>
            have hdiv : (2 * k + 1) / 2 = k := by omega
            simp [hdiv]
        right_inv := fun n ↦ by
          by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
    rw [← e.tsum_eq]
    have hse : Summable (fun s : ℤ ⊕ ℤ ↦ f (e s)) := hf_sum.comp_injective e.injective
    have h1 := (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] using h1
  -- Summability of the 4 RHS terms
  have hs1 := (lerchL_summable_and_eq_mu.1 hR0 hR1 (pow_ne_zero 2 ha0)
    (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb0)) hPne) ha2).of_norm
  have hs2 := (lerchL_summable_and_eq_mu.1 hR0 hR1 (pow_ne_zero 2 ha0)
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb0)) hPne) ha2).of_norm
  have hs3 := (lerchL_summable_and_eq_mu.1 hR0 hR1 (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hPne))
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb0)) hPne) ha2P2).of_norm
  have hs4 := (lerchL_summable_and_eq_mu.1 hR0 hR1 (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hPne))
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb0)) (pow_ne_zero 3 hPne)) ha2P2).of_norm
  have hden_ne : ∀ n : ℤ, 1 - a * P ^ n ≠ 0 ∧ 1 + a * P ^ n ≠ 0 := fun n ↦ by
    refine ⟨fun h ↦ (ha (-n)).1 ?_, fun h ↦ (ha (-n)).2 ?_⟩
    · have h1 : a * P ^ n = 1 := by linear_combination -h
      have h2 := congrArg (· * P ^ (-n)) h1
      rw [mul_assoc, ← zpow_add₀ hPne, add_neg_cancel, zpow_zero, mul_one, one_mul] at h2
      exact h2
    · have h1 : a * P ^ n = -1 := by linear_combination h
      have h2 := congrArg (· * P ^ (-n)) h1
      rw [mul_assoc, ← zpow_add₀ hPne, add_neg_cancel, zpow_zero, mul_one] at h2
      linear_combination h2
  have hneg_zpow : ∀ (x : ℂ) (k : ℤ), (-1 : ℂ) ^ k * (-x) ^ k = x ^ k := fun x k ↦ by
    rw [show -x = (-1 : ℂ) * x by ring, mul_zpow, ← mul_assoc, ← mul_zpow]
    norm_num
  have heven_eq : ∑' k : ℤ, f (2 * k) =
      lerchL (a ^ 2) (-(b ^ 2) / P) R + a * lerchL (a ^ 2) (-(b ^ 2) * P) R := by
    unfold lerchL
    rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left a)]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, R]
    have h1 := (hden_ne (2 * k)).1
    have h2 := (hden_ne (2 * k)).2
    have hP4 : (P ^ 4) ^ k = (P ^ (2 * k)) ^ 2 := by
      rw [← zpow_natCast P 4, ← zpow_mul, ← zpow_natCast (P ^ (2 * k)), ← zpow_mul]
      congr 1; ring
    have h3 : 1 - a ^ 2 * (P ^ (2 * k)) ^ 2 ≠ 0 := by
      have : 1 - a ^ 2 * (P ^ (2 * k)) ^ 2 = (1 - a * P ^ (2 * k)) * (1 + a * P ^ (2 * k)) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have hpow_even : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [zpow_mul, zpow_two]; norm_num
    have hexp : 2 * k * (2 * k + 1) / 2 = 4 * (k * (k + 1) / 2) - k := by
      have hev : (2 : ℤ) ∣ k * (k + 1) := by
        rcases Int.even_mul_succ_self k with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      obtain ⟨u, hu⟩ := hev
      have h2k : 2 * k * (2 * k + 1) = 2 * (4 * u - k) := by linear_combination 4 * hu
      rw [hu, h2k]; omega
    have hsign_div : (-1 : ℂ) ^ k * (-(b ^ 2) / P) ^ k = (b ^ 2) ^ k / P ^ k := by
      rw [neg_div, hneg_zpow, div_zpow]
    have hsign_mul : (-1 : ℂ) ^ k * (-(b ^ 2) * P) ^ k = (b ^ 2) ^ k * P ^ k := by
      rw [neg_mul, hneg_zpow, mul_zpow]
    have hP2k : P ^ (2 * k) = P ^ k * P ^ k := by
      rw [← zpow_add₀ hPne]; congr 1; ring
    have hr1 : (-1 : ℂ) ^ k * (P ^ 4) ^ (k * (k + 1) / 2) * (-(b ^ 2) / P) ^ k =
        (P ^ 4) ^ (k * (k + 1) / 2) * ((b ^ 2) ^ k / P ^ k) := by
      rw [mul_right_comm, hsign_div, mul_comm]
    have hr2 : (-1 : ℂ) ^ k * (P ^ 4) ^ (k * (k + 1) / 2) * (-(b ^ 2) * P) ^ k =
        (P ^ 4) ^ (k * (k + 1) / 2) * ((b ^ 2) ^ k * P ^ k) := by
      rw [mul_right_comm, hsign_mul, mul_comm]
    rw [hpow_even, one_mul, hexp, zpow_sub₀ hPne,
      show P ^ (4 * (k * (k + 1) / 2)) = (P ^ 4) ^ (k * (k + 1) / 2) by
        rw [← zpow_natCast P 4, ← zpow_mul]; rfl,
      show b ^ (2 * k) = (b ^ 2) ^ k by rw [← zpow_natCast b 2, ← zpow_mul]; rfl,
      hr1, hr2, hP4]
    field_simp [h1, h3, zpow_ne_zero k hPne]
    rw [hP2k]; ring
  have hodd_eq : ∑' k : ℤ, f (2 * k + 1) =
      -(b * P * lerchL (a ^ 2 * P ^ 2) (-(b ^ 2) * P) R +
        a * b * P ^ 2 * lerchL (a ^ 2 * P ^ 2) (-(b ^ 2) * P ^ 3) R) := by
    unfold lerchL
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs3.mul_left _).tsum_add (hs4.mul_left _), ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, R]
    have h1 := (hden_ne (2 * k + 1)).1
    have h2 := (hden_ne (2 * k + 1)).2
    have hP4 : P ^ 2 * (P ^ 4) ^ k = (P ^ (2 * k + 1)) ^ 2 := by
      rw [← zpow_natCast P 2, ← zpow_natCast P 4, ← zpow_mul, ← zpow_add₀ hPne,
        ← zpow_natCast (P ^ _), ← zpow_mul]
      congr 1; ring
    have h3 : 1 - a ^ 2 * (P ^ (2 * k + 1)) ^ 2 ≠ 0 := by
      have : 1 - a ^ 2 * (P ^ (2 * k + 1)) ^ 2 =
          (1 - a * P ^ (2 * k + 1)) * (1 + a * P ^ (2 * k + 1)) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have hpow_odd : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, zpow_one]; norm_num
    have hexp : (2 * k + 1) * (2 * k + 1 + 1) / 2 = 4 * (k * (k + 1) / 2) + k + 1 := by
      have hev : (2 : ℤ) ∣ k * (k + 1) := by
        rcases Int.even_mul_succ_self k with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      obtain ⟨u, hu⟩ := hev
      have h2k : (2 * k + 1) * (2 * k + 1 + 1) = 2 * (4 * u + k + 1) := by linear_combination 4 * hu
      rw [hu, h2k]; omega
    have hsign1 : (-1 : ℂ) ^ k * (-(b ^ 2) * P) ^ k = (b ^ 2) ^ k * P ^ k := by
      rw [neg_mul, hneg_zpow, mul_zpow]
    have hsign3 : (-1 : ℂ) ^ k * (-(b ^ 2) * P ^ 3) ^ k = (b ^ 2) ^ k * (P ^ 3) ^ k := by
      rw [neg_mul, hneg_zpow, mul_zpow]
    have hr1 : (-1 : ℂ) ^ k * (P ^ 4) ^ (k * (k + 1) / 2) * (-(b ^ 2) * P) ^ k =
        (P ^ 4) ^ (k * (k + 1) / 2) * ((b ^ 2) ^ k * P ^ k) := by
      rw [mul_right_comm, hsign1, mul_comm]
    have hr3 : (-1 : ℂ) ^ k * (P ^ 4) ^ (k * (k + 1) / 2) * (-(b ^ 2) * P ^ 3) ^ k =
        (P ^ 4) ^ (k * (k + 1) / 2) * ((b ^ 2) ^ k * (P ^ 3) ^ k) := by
      rw [mul_right_comm, hsign3, mul_comm]
    have hP3k : (P ^ 3) ^ k = P ^ k * P ^ (2 * k) := by
      rw [← zpow_natCast P 3, ← zpow_mul, ← zpow_add₀ hPne]; congr 1; ring
    have hP2k1 : P ^ (2 * k + 1) = P ^ (2 * k) * P := by
      rw [zpow_add₀ hPne, zpow_one]
    rw [hpow_odd, hexp, zpow_add₀ hPne, zpow_add₀ hPne, zpow_one,
      show P ^ (4 * (k * (k + 1) / 2)) = (P ^ 4) ^ (k * (k + 1) / 2) by
        rw [← zpow_natCast P 4, ← zpow_mul]; rfl,
      zpow_add₀ hb0, zpow_one,
      show b ^ (2 * k) = (b ^ 2) ^ k by rw [← zpow_natCast b 2, ← zpow_mul]; rfl,
      hr1, hr3, mul_assoc (a ^ 2), hP4, hP3k]
    field_simp [h1, h3]
    rw [hP2k1]; ring
  change ∑' n : ℤ, f n = _
  rw [hsplit, heven_eq, hodd_eq]; ring

/-- **Lemma 7.5.6** (`p6:lem:thvalues`). Explicit theta values `u, v, w, s, t, c` in base
`R = q¹²` and `P = q³`. -/
theorem theta_values_q12 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let R : ℂ := q ^ 12
    let P : ℂ := q ^ 3
    let u : ℂ := j (-q) R
    let w : ℂ := j (-(q ^ 5)) R
    let v : ℂ := j (-(q ^ 3)) R
    let s : ℂ := j (q ^ 6) R
    let t : ℂ := j (q ^ 2) R
    let c : ℂ := j (q ^ 3) R
    v = Jprod 6 q ^ 2 / Jprod 3 q ∧
    s = Jprod 6 q ^ 2 / Jprod 12 q ∧
    t = Jprod 2 q * Jprod 12 q ^ 2 / (Jprod 4 q * Jprod 6 q) ∧
    j (q ^ 4) R = Jprod 4 q ∧
    c = Jprod 3 q * Jprod 12 q / Jprod 6 q ∧
    j (-I) P = (1 + I) * c ∧
    w - q * u = Jprod 1 q ∧
    w + q * u = j (-q) P ∧
    j (-q) P = Jprod 2 q * Jprod 3 q ^ 2 / (Jprod 1 q * Jprod 6 q) ∧
    w = (Jprod 1 q ^ 2 * Jprod 6 q + Jprod 2 q * Jprod 3 q ^ 2) / (2 * Jprod 1 q * Jprod 6 q) ∧
    q * u = (Jprod 2 q * Jprod 3 q ^ 2 - Jprod 1 q ^ 2 * Jprod 6 q) / (2 * Jprod 1 q * Jprod 6 q) := by
  intro R P u w v s t c
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hpow_pos : ∀ m : ℕ, 1 ≤ m → 0 < ‖q ^ m‖ := fun m _ ↦ by rw [norm_pow]; exact pow_pos hq0 m
  have hpow_lt : ∀ m : ℕ, 1 ≤ m → ‖q ^ m‖ < 1 := fun m hm ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hJne : ∀ m : ℕ, 1 ≤ m → Jprod m q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2
  have hJ1 := hJne 1 (by norm_num)
  have hJ2 := hJne 2 (by norm_num)
  have hJ3 := hJne 3 (by norm_num)
  have hJ4 := hJne 4 (by norm_num)
  have hJ6 := hJne 6 (by norm_num)
  have hJ12 := hJne 12 (by norm_num)
  -- `(-q^m; q^m)_∞ = J_{2m} / J_m`
  have hneg_poch : ∀ m : ℕ, 1 ≤ m → qPochhammerInf (-(q ^ m)) (q ^ m) = Jprod (2 * m) q / Jprod m q := by
    intro m hm
    have hmul := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := q ^ m) (hpow_lt m hm)
    rw [← pow_mul, mul_comm m 2] at hmul
    have hJm := hJne m hm
    rw [eq_div_iff hJm]
    simpa [Jprod, mul_comm] using hmul
  -- 1. `v = J_6^2 / J_3`
  have hv : v = Jprod 6 q ^ 2 / Jprod 3 q := by
    dsimp only [v, R, j]
    have hdiv : q ^ 12 / -(q ^ 3) = -(q ^ 9) := by field_simp [hqne]
    rw [hdiv]
    have heo := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := -(q ^ 3)) (hpow_lt 6 (by norm_num))
    rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show q ^ 6 * -(q ^ 3) = -(q ^ 9) by ring] at heo
    have heo2 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := -(q ^ 3)) (hpow_lt 3 (by norm_num))
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show q ^ 3 * -(q ^ 3) = -(q ^ 6) by ring] at heo2
    rw [← heo]
    have hn3 := hneg_poch 3 (by norm_num)
    have hn6 := hneg_poch 6 (by norm_num)
    have hne6 : qPochhammerInf (-(q ^ 6)) (q ^ 6) ≠ 0 := by
      rw [hn6]; exact div_ne_zero hJ12 hJ6
    have h63 : qPochhammerInf (-(q ^ 3)) (q ^ 6) = Jprod 6 q ^ 2 / (Jprod 3 q * Jprod 12 q) := by
      rw [eq_div_iff (mul_ne_zero hJ3 hJ12)]
      have h1 : qPochhammerInf (-(q ^ 3)) (q ^ 6) * (Jprod 12 q / Jprod 6 q) = Jprod 6 q / Jprod 3 q := by
        rw [← hn6, ← heo2, hn3]
      field_simp [hJ3, hJ6, hJ12] at h1 ⊢
      linear_combination h1
    rw [h63]
    change (Jprod 6 q ^ 2 / (Jprod 3 q * Jprod 12 q)) * Jprod 12 q = _
    field_simp [hJ3, hJ12]
  -- 2. `s = J_6^2 / J_12`
  have hs : s = Jprod 6 q ^ 2 / Jprod 12 q := by
    have hb := (MockTheta.MockThetaConjectures.Hickerson.j_basic (hpow_pos 3 (by norm_num)) (hpow_lt 3 (by norm_num))).2.2.2.2.2.2.2.2.1.2.2.1
    dsimp only [s, R]
    simpa [MockTheta.MockThetaConjectures.Hickerson.J, Jprod, pow_mul, zpow_two,
      show (q ^ 3) ^ 4 = q ^ 12 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring] using hb
  -- 3. `t = J_2 J_12^2 / (J_4 J_6)`
  have ht : t = Jprod 2 q * Jprod 12 q ^ 2 / (Jprod 4 q * Jprod 6 q) := by
    dsimp only [t, R, j]
    have hdiv : q ^ 12 / q ^ 2 = q ^ 10 := by field_simp [hqne]
    rw [hdiv]
    have hsp := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_split3 (a := q ^ 2) (hpow_lt 4 (by norm_num))
    rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, show q ^ 4 * q ^ 2 = q ^ 6 by ring,
      show (q ^ 4) ^ 2 * q ^ 2 = q ^ 10 by ring] at hsp
    have heo2 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q ^ 2) (hpow_lt 2 (by norm_num))
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at heo2
    have heo6 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := q ^ 6) (hpow_lt 6 (by norm_num))
    rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show q ^ 6 * q ^ 6 = q ^ 12 by ring] at heo6
    have h24 : qPochhammerInf (q ^ 2) (q ^ 4) = Jprod 2 q / Jprod 4 q := by
      rw [eq_div_iff hJ4]; simpa [Jprod] using heo2.symm
    have h612 : qPochhammerInf (q ^ 6) (q ^ 12) = Jprod 6 q / Jprod 12 q := by
      rw [eq_div_iff hJ12]; simpa [Jprod] using heo6.symm
    have h612_ne : qPochhammerInf (q ^ 6) (q ^ 12) ≠ 0 := by
      rw [h612]; exact div_ne_zero hJ6 hJ12
    have hprod : qPochhammerInf (q ^ 2) (q ^ 12) * qPochhammerInf (q ^ 10) (q ^ 12) =
        Jprod 2 q * Jprod 12 q / (Jprod 4 q * Jprod 6 q) := by
      have h1 : (qPochhammerInf (q ^ 2) (q ^ 12) * qPochhammerInf (q ^ 10) (q ^ 12)) *
          (Jprod 6 q / Jprod 12 q) = Jprod 2 q / Jprod 4 q := by
        rw [← h612, ← h24, hsp]; ring
      field_simp [hJ4, hJ6, hJ12] at h1 ⊢
      linear_combination h1
    rw [hprod]
    change Jprod 2 q * Jprod 12 q / (Jprod 4 q * Jprod 6 q) * Jprod 12 q = _
    field_simp [hJ4, hJ6]
  -- 4. `j (q^4) R = J_4`
  have hj4 : j (q ^ 4) R = Jprod 4 q := by
    have hd := ((MockTheta.MockThetaConjectures.Hickerson.j_basic hq0 hq1).2.2.2.1 4 (by norm_num)).1
    dsimp only [R]
    simpa [MockTheta.MockThetaConjectures.Hickerson.J, zpow_natCast] using hd.symm
  -- 5. `c = J_3 J_12 / J_6`
  have hc : c = Jprod 3 q * Jprod 12 q / Jprod 6 q := by
    have hb := (MockTheta.MockThetaConjectures.Hickerson.j_basic (hpow_pos 3 (by norm_num)) (hpow_lt 3 (by norm_num))).2.2.2.2.2.2.2.2.1.2.1
    dsimp only [c, R]
    simpa [MockTheta.MockThetaConjectures.Hickerson.J, Jprod, pow_mul, zpow_one,
      show (q ^ 3) ^ 4 = q ^ 12 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring,
      show (q ^ 3) ^ 1 = q ^ 3 by ring] using hb
  -- 6. `j (-I) P = (1 + I) * c`
  have hjI : j (-I) P = (1 + I) * c := by
    dsimp only [P, j]
    have hdiv : q ^ 3 / -I = I * q ^ 3 := by
      rw [div_eq_iff (neg_ne_zero.mpr I_ne_zero)]; ring_nf; simp [I_sq]
    rw [hdiv]
    have hpeel : qPochhammerInf (-I) (q ^ 3) = (1 + I) * qPochhammerInf (-I * q ^ 3) (q ^ 3) := by
      have hm1 := MockTheta.BaileyChain.multipliable_qPochhammerInf (-I) (hpow_lt 3 (by norm_num))
      have hm2 := MockTheta.BaileyChain.multipliable_qPochhammerInf (-I * q ^ 3) (hpow_lt 3 (by norm_num))
      have hL : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), (1 - (-I) * (q ^ 3) ^ k))
          Filter.atTop (nhds (qPochhammerInf (-I) (q ^ 3))) :=
        hm1.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hR : Filter.Tendsto (fun N : ℕ ↦ (1 + I) * ∏ k ∈ Finset.range N, (1 - (-I * q ^ 3) * (q ^ 3) ^ k))
          Filter.atTop (nhds ((1 + I) * qPochhammerInf (-I * q ^ 3) (q ^ 3))) :=
        hm2.hasProd.tendsto_prod_nat.const_mul (1 + I)
      have heq : (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), (1 - (-I) * (q ^ 3) ^ k)) =
          fun N : ℕ ↦ (1 + I) * ∏ k ∈ Finset.range N, (1 - (-I * q ^ 3) * (q ^ 3) ^ k) := by
        funext N
        rw [Finset.prod_range_succ']
        simp only [pow_zero, mul_one, sub_neg_eq_add, mul_comm _ (1 + I)]
        congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
      rw [heq] at hL
      exact tendsto_nhds_unique hL hR
    have hmulI : qPochhammerInf (I * q ^ 3) (q ^ 3) * qPochhammerInf (-I * q ^ 3) (q ^ 3) =
        qPochhammerInf (-(q ^ 6)) (q ^ 6) := by
      have hm := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := I * q ^ 3) (hpow_lt 3 (by norm_num))
      rw [show -(I * q ^ 3) = -I * q ^ 3 by ring,
        show (I * q ^ 3) ^ 2 = -(q ^ 6) by ring_nf; simp [I_sq],
        show (q ^ 3) ^ 2 = q ^ 6 by ring] at hm
      exact hm
    rw [hpeel, hc, show (1 + I) * qPochhammerInf (-I * q ^ 3) (q ^ 3) *
        qPochhammerInf (I * q ^ 3) (q ^ 3) * qPochhammerInf (q ^ 3) (q ^ 3) =
        (1 + I) * (qPochhammerInf (I * q ^ 3) (q ^ 3) * qPochhammerInf (-I * q ^ 3) (q ^ 3)) *
          Jprod 3 q by simp only [Jprod]; ring,
      hmulI, hneg_poch 6 (by norm_num)]
    field_simp [hJ6]
  -- 7 & 8. `w - q * u = J_1` and `w + q * u = j (-q) P`
  have hJ1_sum : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)) := by
    have hnorm : Summable (fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)‖) := by
      have hgeom : Summable (fun n : ℤ ↦ ‖q‖ ^ n.natAbs) := by
        have hnat : Summable (fun n : ℕ ↦ ‖q‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg q) hq1
        have hpos : Summable (fun n : ℕ ↦ ‖q‖ ^ (n : ℤ).natAbs) := hnat.congr fun n ↦ by simp
        have hneg : Summable (fun m : ℕ ↦ ‖q‖ ^ (-(m + 1 : ℤ)).natAbs) := by
          have : Summable (fun m : ℕ ↦ ‖q‖ ^ (m + 1)) := hnat.comp_injective Nat.succ_injective
          refine this.congr fun m ↦ ?_; congr 1
        have hrec : (fun b : ℤ ↦ Int.rec (fun n : ℕ ↦ ‖q‖ ^ (n : ℤ).natAbs)
            (fun m : ℕ ↦ ‖q‖ ^ (-(m + 1 : ℤ)).natAbs) b) = fun n : ℤ ↦ ‖q‖ ^ n.natAbs := by
          funext b
          cases b with
          | ofNat n => rfl
          | negSucc m => rfl
        rw [← hrec]
        exact (hpos.hasSum.int_rec hneg.hasSum).summable
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
      have hge : (n.natAbs : ℤ) ≤ n * (3 * n - 1) / 2 := by
        have hev : (2 : ℤ) ∣ n * (3 * n - 1) := by
          rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (6 * t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
        obtain ⟨u, hu⟩ := hev
        have h1 : 2 * (n.natAbs : ℤ) ≤ n * (3 * n - 1) := by
          rcases le_or_gt 0 n with h | h
          · rw [Int.natAbs_of_nonneg h]; rcases eq_or_ne n 0 with rfl | hne
            · norm_num
            · have : 1 ≤ n := by omega
              nlinarith
          · rw [Int.ofNat_natAbs_of_nonpos h.le]; nlinarith
        rw [hu] at h1 ⊢; omega
      rw [← zpow_natCast]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hge
    exact hnorm.of_norm
  have hjnegq_sum : Summable (fun n : ℤ ↦ q ^ (n * (3 * n - 1) / 2)) := by
    refine hJ1_sum.norm.of_norm_bounded fun n ↦ ?_
    simp [norm_zpow]
  have hneg_zpow : ∀ (x : ℂ) (k : ℤ), (-1 : ℂ) ^ k * (-x) ^ k = x ^ k := fun x k ↦ by
    rw [show -x = (-1 : ℂ) * x by ring, mul_zpow, ← mul_assoc, ← mul_zpow]
    norm_num
  have hw_series : w = ∑' k : ℤ, q ^ (6 * k ^ 2 - k) := by
    dsimp only [w, R]
    rw [MockTheta.MockThetaConjectures.Hickerson.j_jtp (hpow_pos 12 (by norm_num)) (hpow_lt 12 (by norm_num))
      (neg_ne_zero.mpr (pow_ne_zero 5 hqne))]
    refine tsum_congr fun k ↦ ?_
    rw [mul_right_comm, hneg_zpow, mul_comm,
      ← zpow_natCast q 12, ← zpow_mul, ← zpow_natCast q 5, ← zpow_mul, ← zpow_add₀ hqne]
    congr 1
    have hev : (2 : ℤ) ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    obtain ⟨u, hu⟩ := hev
    have h6 : 6 * k ^ 2 - k = 12 * u + 5 * k := by linear_combination 6 * hu
    rw [hu, h6]; omega
  have hqu_series : q * u = ∑' k : ℤ, q ^ (6 * k ^ 2 - 5 * k + 1) := by
    dsimp only [u, R]
    rw [MockTheta.MockThetaConjectures.Hickerson.j_jtp (hpow_pos 12 (by norm_num)) (hpow_lt 12 (by norm_num))
      (neg_ne_zero.mpr hqne), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show q * ((-1 : ℂ) ^ k * (q ^ 12) ^ (k * (k - 1) / 2) * (-q) ^ k) =
        q * ((q ^ 12) ^ (k * (k - 1) / 2) * ((-1 : ℂ) ^ k * (-q) ^ k)) by ring,
      hneg_zpow, ← zpow_natCast q 12, ← zpow_mul, ← zpow_add₀ hqne, ← zpow_one_add₀ hqne]
    congr 1
    have hev : (2 : ℤ) ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    obtain ⟨u, hu⟩ := hev
    have h6 : 6 * k ^ 2 - 5 * k + 1 = 1 + (12 * u + k) := by linear_combination 6 * hu
    rw [hu, h6]; omega
  have heq_even_exp : ∀ k : ℤ, (2 * k) * (3 * (2 * k) - 1) / 2 = 6 * k ^ 2 - k := fun k ↦ by
    have : 2 * k * (3 * (2 * k) - 1) = 2 * (6 * k ^ 2 - k) := by ring
    rw [this]; omega
  have heq_odd_exp : ∀ k : ℤ, (1 - 2 * k) * (3 * (1 - 2 * k) - 1) / 2 = 6 * k ^ 2 - 5 * k + 1 := fun k ↦ by
    have : (1 - 2 * k) * (3 * (1 - 2 * k) - 1) = 2 * (6 * k ^ 2 - 5 * k + 1) := by ring
    rw [this]; omega
  let eParity : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 1 - 2 * k)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((1 - n) / 2)
      left_inv := fun s ↦ by
        cases s with
        | inl k => simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
        | inr k =>
          have hdiv : (1 - (1 - 2 * k)) / 2 = k := by omega
          have hmod : (1 - 2 * k) % 2 ≠ 0 := by omega
          simp [hmod, hdiv]
      right_inv := fun n ↦ by
        by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
  have hw_sub_qu : w - q * u = Jprod 1 q := by
    rw [← (MockTheta.MockThetaConjectures.Hickerson.j_basic hq0 hq1).2.2.2.2.1.1, ← eParity.tsum_eq]
    have hse : Summable (fun s : ℤ ⊕ ℤ ↦ (-1 : ℂ) ^ (eParity s) *
        q ^ ((eParity s) * (3 * (eParity s) - 1) / 2)) :=
      hJ1_sum.comp_injective eParity.injective
    have hsp := (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)
    rw [hsp]
    simp only [eParity, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hw_series, hqu_series, sub_eq_add_neg, ← tsum_neg]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [heq_even_exp, zpow_mul, zpow_two]; norm_num
    · refine tsum_congr fun k ↦ ?_
      rw [heq_odd_exp, show (-1 : ℂ) ^ (1 - 2 * k) = -1 by
        rw [zpow_sub₀ (by norm_num), zpow_one, zpow_mul, zpow_two]; norm_num]
      ring
  have hw_add_qu : w + q * u = j (-q) P := by
    dsimp only [P]
    rw [MockTheta.MockThetaConjectures.Hickerson.j_jtp (hpow_pos 3 (by norm_num)) (hpow_lt 3 (by norm_num))
      (neg_ne_zero.mpr hqne)]
    have hrew : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n - 1) / 2) * (-q) ^ n) =
        ∑' n : ℤ, q ^ (n * (3 * n - 1) / 2) := by
      refine tsum_congr fun n ↦ ?_
      rw [mul_right_comm, hneg_zpow, mul_comm,
        ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hqne]
      congr 1
      have hev : (2 : ℤ) ∣ n * (n - 1) := by
        rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * t - 1), by ring⟩
        · exact ⟨(2 * t + 1) * t, by ring⟩
      obtain ⟨u, hu⟩ := hev
      have h3 : n * (3 * n - 1) = 2 * (3 * u + n) := by linear_combination 3 * hu
      rw [hu, h3]; omega
    rw [hrew, ← eParity.tsum_eq]
    have hse : Summable (fun s : ℤ ⊕ ℤ ↦ q ^ ((eParity s) * (3 * (eParity s) - 1) / 2)) :=
      hjnegq_sum.comp_injective eParity.injective
    have hsp := (hse.comp_injective Sum.inl_injective).tsum_sum (hse.comp_injective Sum.inr_injective)
    rw [hsp]
    simp only [eParity, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hw_series, hqu_series]
    congr 1
    · refine tsum_congr fun k ↦ by rw [heq_even_exp]
    · refine tsum_congr fun k ↦ by rw [heq_odd_exp]
  -- 9. `j (-q) P = J_2 J_3^2 / (J_1 J_6)`
  have hjnegq_eq : j (-q) P = Jprod 2 q * Jprod 3 q ^ 2 / (Jprod 1 q * Jprod 6 q) := by
    dsimp only [P, j]
    have hdiv : q ^ 3 / -q = -(q ^ 2) := by field_simp [hqne]
    rw [hdiv]
    have hsp := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_split3 (a := -q) hq1
    rw [show q * -q = -(q ^ 2) by ring, show q ^ 2 * -q = -(q ^ 3) by ring] at hsp
    have hn1 := hneg_poch 1 (by norm_num)
    rw [pow_one] at hn1
    have hn3 := hneg_poch 3 (by norm_num)
    have hprod : qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3) =
        Jprod 2 q * Jprod 3 q / (Jprod 1 q * Jprod 6 q) := by
      have h1 : (qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3)) *
          (Jprod 6 q / Jprod 3 q) = Jprod 2 q / Jprod 1 q := by
        rw [← hn3, ← hn1, hsp]
      field_simp [hJ1, hJ3, hJ6] at h1 ⊢
      linear_combination h1
    rw [hprod]
    change Jprod 2 q * Jprod 3 q / (Jprod 1 q * Jprod 6 q) * Jprod 3 q = _
    field_simp [hJ1, hJ6]
  -- 10 & 11. `w = ...` and `q * u = ...`
  have hw_eq : w = (Jprod 1 q ^ 2 * Jprod 6 q + Jprod 2 q * Jprod 3 q ^ 2) /
      (2 * Jprod 1 q * Jprod 6 q) := by
    have hsum : 2 * w = Jprod 1 q + j (-q) P := by linear_combination hw_sub_qu + hw_add_qu
    rw [hjnegq_eq] at hsum
    field_simp [hJ1, hJ6] at hsum ⊢
    linear_combination hsum
  have hqu_eq : q * u = (Jprod 2 q * Jprod 3 q ^ 2 - Jprod 1 q ^ 2 * Jprod 6 q) /
      (2 * Jprod 1 q * Jprod 6 q) := by
    have hdiff : 2 * (q * u) = j (-q) P - Jprod 1 q := by linear_combination hw_add_qu - hw_sub_qu
    rw [hjnegq_eq] at hdiff
    field_simp [hJ1, hJ6] at hdiff ⊢
    linear_combination hdiff
  exact ⟨hv, hs, ht, hj4, hc, hjI, hw_sub_qu, hw_add_qu, hjnegq_eq, hw_eq, hqu_eq⟩

/-! ### Helpers for row 7.5.7 (Steps 1–5 of `p6:prop:psiA`) -/

/-- `c q^e` with `‖c‖ = 1` is not a power of `q^k` unless `e = k m` and `c = 1`. -/
private lemma fs_ne_pow {q c : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ‖c‖ = 1) {e : ℤ} {k : ℕ}
    (h : ∀ m : ℤ, e = k * m → c ≠ 1) : ∀ m : ℤ, c * q ^ e ≠ (q ^ k) ^ m := by
  intro m hm
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have hn := congrArg norm hm
  rw [norm_mul, hc, one_mul, norm_zpow, ← zpow_natCast, ← zpow_mul, norm_zpow] at hn
  have he : e = k * m := zpow_right_injective₀ hq0 (ne_of_lt hq1) hn
  apply h m he
  rw [← zpow_natCast, ← zpow_mul, ← he] at hm
  have : q ^ e ≠ 0 := zpow_ne_zero _ hq
  exact mul_right_cancel₀ this (by rw [one_mul]; exact hm)

/-- A `τ ∈ ℍ` with `e(τ) = q`. -/
private lemma fs_tau {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    ∃ τ : ℂ, 0 < τ.im ∧ cexp (2 * π * I * τ) = q := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  refine ⟨Complex.log q / (2 * π * I), ?_, ?_⟩
  · have hπ : (0 : ℝ) < π := Real.pi_pos
    have : (Complex.log q / (2 * π * I)).im = -Real.log ‖q‖ / (2 * π) := by
      rw [div_eq_mul_inv, mul_inv, mul_inv, Complex.inv_I]
      simp [Complex.log_re, mul_im, mul_re]
      field_simp
    rw [this]
    apply div_pos _ (by positivity)
    have := Real.log_neg hq0 hq1; linarith
  · rw [show 2 * π * I * (Complex.log q / (2 * π * I)) = Complex.log q by
      have : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
        (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
      field_simp]
    exact Complex.exp_log hq

private lemma fs_div2 (n : ℤ) : 3 * n * (n + 1) / 2 = 3 * (n * (n + 1) / 2) := by
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
  rw [mul_assoc, hm, show m + m = 2 * m by ring, Int.mul_ediv_cancel_left _ two_ne_zero,
    show 3 * (2 * m) = 2 * (3 * m) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The cube-split sums are Lerch sums: `∑_n cubeSplitTerm ζ Q j n = L(ζ³, Q^j; Q³)`. -/
private lemma fs_cube_lerch (ζ Q : ℂ) (j : ℕ) :
    ∑' n : ℤ, MockTheta.ThirdOrder.cubeSplitTerm ζ Q j n = lerchL (ζ ^ 3) (Q ^ j) (Q ^ 3) := by
  unfold lerchL MockTheta.ThirdOrder.cubeSplitTerm
  congr 1; funext n
  rw [fs_div2]
  have e1 : (Q ^ 3 : ℂ) ^ (n * (n + 1) / 2) = Q ^ (3 * (n * (n + 1) / 2)) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : (Q ^ j : ℂ) ^ n = Q ^ ((j : ℤ) * n) := by rw [← zpow_natCast, ← zpow_mul]
  have e3 : (Q ^ 3 : ℂ) ^ n = Q ^ (3 * n) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [e1, e2, e3]

private lemma fs_norm_pow_lt {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    0 < ‖q ^ k‖ ∧ ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact ⟨pow_pos hq0 k, pow_lt_one₀ hq0.le hq1 (by omega)⟩

private lemma fs_Jprod_pow (q : ℂ) (a b : ℕ) : Jprod a (q ^ b) = Jprod (b * a) q := by
  unfold Jprod; rw [← pow_mul]

/-- **Step 1** of row 7.5.7: `J₁ f(q) = 4 T₁ - 2 T₀`, `T₀ = J₃⁴ / (2 J₆²)`, `T_k = L(-1, q^k; q³)`. -/
private lemma fs_step1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 q * thirdOrder .f q = 4 * lerchL (-1) q (q ^ 3) - 2 * lerchL (-1) 1 (q ^ 3) ∧
    lerchL (-1) 1 (q ^ 3) = Jprod 3 q ^ 4 / (2 * Jprod 6 q ^ 2) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  obtain ⟨τ, hτ, hτq⟩ := fs_tau hq0 hq1
  have hm1 : ∀ m : ℤ, (-1 : ℂ) ≠ (q ^ 3) ^ m := by
    have := fs_ne_pow (c := -1) (e := 0) (k := 3) hq0 hq1 (by simp) (fun m _ => by norm_num)
    simpa using this
  -- `f = 2 - 2 g₃(-1; q)`
  have hf := (MockTheta.ThirdOrder.thirdOrder_g3_forms hτ).1
  rw [hτq] at hf
  -- the cube splitting with `ζ = -1`
  have hζ : cexp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have hw : ∀ n : ℤ, cexp (2 * π * I * (1 / 2 : ℂ)) ^ 3 ≠ (cexp (2 * π * I * τ) ^ 3) ^ n := by
    rw [hζ, hτq]; intro n; norm_num; exact hm1 n
  have hcs := (MockTheta.ThirdOrder.g3_cube_split hτ hw).2
  rw [hζ, hτq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch] at hcs
  norm_num at hcs
  -- `(q;q)_∞ = J₁`
  have hJ1 : qPochhammerInf q q = Jprod 1 q := by simp [Jprod]
  rw [hJ1] at hcs
  -- (E4) for `T₀`
  have hE := lerchL_elementary hP0 hP1 (a := -1) (b := q⁻¹) (by norm_num) (inv_ne_zero hq) hm1
  have hT0 : lerchL (-1) 1 (q ^ 3) = Jprod 3 q ^ 4 / (2 * Jprod 6 q ^ 2) := by
    rw [hE.2.2, MockTheta.MockThetaConjectures.Hickerson.j_neg_one hP0 hP1, fs_Jprod_pow, fs_Jprod_pow]
    have h3 : qPochhammerInf (q ^ 3) (q ^ 3) = Jprod 3 q := rfl
    rw [h3]
    have hJ3 : Jprod 3 q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 3 (by omega)
    have hJ6 : Jprod 6 q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 6 (by omega)
    norm_num; field_simp; try ring
  -- (E3): `L(-1, q) = L(-1, q⁻¹)`; (E1) at `b = q⁻¹`
  have hE3 := (lerchL_elementary hP0 hP1 (a := -1) (b := q) (by norm_num) hq hm1).2.1
  norm_num at hE3
  have hE1 := hE.1
  rw [show q⁻¹ * q ^ 3 = q ^ 2 by field_simp, show q ^ 3 * q⁻¹ = q ^ 2 by field_simp] at hE1
  -- `j(q², q³) = J₁`
  have hj : j (q ^ 2) (q ^ 3) = Jprod 1 q := by
    have hsym := (MockTheta.MockThetaConjectures.Hickerson.j_basic hP0 hP1).2.1 (x := q ^ 2) (pow_ne_zero 2 hq)
    rw [show q ^ 3 / q ^ 2 = q by field_simp] at hsym
    rw [← hsym]
    have hd := ((MockTheta.MockThetaConjectures.Hickerson.j_basic hq0 hq1).2.2.2.1 1 le_rfl).1
    rw [hd]; simp [MockTheta.MockThetaConjectures.Hickerson.J]
  rw [hj] at hE1
  refine ⟨?_, hT0⟩
  rw [hf]
  linear_combination (-2 : ℂ) * hcs + 2 * hE1 - 2 * hE3

private lemma fs_j_ne {P x : ℂ} (hP0 : 0 < ‖P‖) (hP1 : ‖P‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ P ^ k) : j x P ≠ 0 := fun h =>
  let ⟨k, hk⟩ := ((MockTheta.MockThetaConjectures.Hickerson.j_zeros hP0 hP1).2.1 hx0).1 h; hx k hk

/-- Not-a-power side conditions in base `q^k` for `c q^e`. -/
private lemma fs_np {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (c : ℂ) (hc : ‖c‖ = 1) (e : ℤ) (k : ℕ)
    (h : ∀ m : ℤ, e = k * m → c ≠ 1) : ∀ m : ℤ, c * q ^ e ≠ (q ^ k) ^ m :=
  fs_ne_pow hq0 hq1 hc h

/-- **Step 2** of row 7.5.7: `T₁ = T₀ - q Z`, `Z = L(-q², q; q³)`. -/
private lemma fs_step2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    lerchL (-1) q (q ^ 3) = lerchL (-1) 1 (q ^ 3) - q * lerchL (-(q ^ 2)) q (q ^ 3) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  set P := q ^ 3 with hPdef
  have np := fun (c : ℂ) (hc : ‖c‖ = 1) (e : ℤ) (h : ∀ m : ℤ, e = 3 * m → c ≠ 1) =>
    fs_np hq0 hq1 c hc e 3 (by exact_mod_cast h)
  have hA : ∀ m : ℤ, (-1 : ℂ) ≠ P ^ m := by
    have := np (-1) (by simp) 0 (fun m _ => by norm_num); simpa using this
  have hB : ∀ m : ℤ, q⁻¹ ≠ P ^ m := by
    have := np 1 (by simp) (-1) (fun m h => by omega); simpa using this
  have hAζ : ∀ m : ℤ, (-1 : ℂ) * q ^ 2 ≠ P ^ m := by
    have := np (-1) (by simp) 2 (fun m h => by omega); simpa using this
  have hBζ : ∀ m : ℤ, q⁻¹ * q ^ 2 ≠ P ^ m := by
    rw [show q⁻¹ * q ^ 2 = q by field_simp]
    have := np 1 (by simp) 1 (fun m h => by omega); simpa using this
  have hJS := lerchLambda_shift hP0 hP1 (A := -1) (B := q⁻¹) (ζ := q ^ 2) (by norm_num)
    (inv_ne_zero hq) (pow_ne_zero 2 hq) hA hB hAζ hBζ
  unfold lerchLambda at hJS
  rw [show q⁻¹ * q ^ 2 = q by field_simp, show (-1 : ℂ) * q⁻¹ * q ^ 2 = -q by field_simp,
    show (-1 : ℂ) * q ^ 2 = -(q ^ 2) by ring] at hJS
  -- theta values in base `P = q³`
  have hjb := MockTheta.MockThetaConjectures.Hickerson.j_basic hP0 hP1
  have hj1 : j (-1) P = 2 * Jprod 6 q ^ 2 / Jprod 3 q := by
    rw [MockTheta.MockThetaConjectures.Hickerson.j_neg_one hP0 hP1, hPdef, fs_Jprod_pow, fs_Jprod_pow]
  have hjq : j q P = Jprod 1 q := by
    have hd := ((MockTheta.MockThetaConjectures.Hickerson.j_basic hq0 hq1).2.2.2.1 1 le_rfl).1
    rw [hd]; simp [MockTheta.MockThetaConjectures.Hickerson.J, hPdef]
  have hjq2 : j (q ^ 2) P = Jprod 1 q := by
    have hsym := hjb.2.1 (x := q ^ 2) (pow_ne_zero 2 hq)
    rw [show P / q ^ 2 = q by rw [hPdef]; field_simp] at hsym
    rw [← hsym, hjq]
  have hjqi : j q⁻¹ P = -q⁻¹ * Jprod 1 q := by
    have h1 := (hjb.2.2.1 (x := q) hq).1
    have hsym := hjb.2.1 (x := q⁻¹) (inv_ne_zero hq)
    rw [show P / q⁻¹ = P * q by field_simp] at hsym
    rw [← hsym, h1, hjq]
  have hjneg : j (-q) P = j (-(q ^ 2)) P := by
    have hsym := hjb.2.1 (x := -(q ^ 2)) (neg_ne_zero.2 (pow_ne_zero 2 hq))
    rw [show P / -(q ^ 2) = -q by rw [hPdef]; field_simp] at hsym
    exact hsym
  have hjn0 : j (-(q ^ 2)) P ≠ 0 := fs_j_ne hP0 hP1 (neg_ne_zero.2 (pow_ne_zero 2 hq))
    (by have := hAζ; simpa using this)
  have hJ1 : Jprod 1 q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ3 : Jprod 3 q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 3 (by omega)
  have hJ6 : Jprod 6 q ≠ 0 := (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 6 (by omega)
  have hP3 : qPochhammerInf P P = Jprod 3 q := rfl
  -- (E3) and (E4)
  have hE3 := (lerchL_elementary hP0 hP1 (a := -1) (b := q) (by norm_num) hq hA).2.1
  norm_num at hE3
  have hT0 := (fs_step1 hq0 hq1).2
  rw [hj1, hjq, hjq2, hjqi, hjneg, hP3] at hJS
  rw [hE3, hT0]
  field_simp at hJS
  field_simp
  linear_combination (-1 : ℂ) * hJS

/-- Theta values in base `R = q¹²` used in Step 3. -/
private lemma fs_jR {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let R := q ^ 12
    j (-(q⁻¹)) R = q⁻¹ * j (-q) R ∧ j (q ^ 2)⁻¹ R = -(q ^ 2)⁻¹ * j (q ^ 2) R ∧
    j (q ^ 8) R = j (q ^ 4) R ∧ j (q ^ 10) R = j (q ^ 2) R ∧
    j (-(q ^ 7)⁻¹) R = (q ^ 7)⁻¹ * j (-(q ^ 5)) R ∧ j (q ^ 14) R = -(q ^ 2)⁻¹ * j (q ^ 2) R ∧
    j (-(q ^ 11)) R = j (-q) R := by
  intro R
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have hjb := MockTheta.MockThetaConjectures.Hickerson.j_basic hR0 hR1
  have sym : ∀ x : ℂ, x ≠ 0 → j (R / x) R = j x R := fun x hx => hjb.2.1 hx
  have qdiv : ∀ x : ℂ, x ≠ 0 → j (x / R) R = -(x / R) * j x R := fun x hx => (hjb.2.2.1 hx).2.2
  have qmul : ∀ x : ℂ, x ≠ 0 → j (R * x) R = -x⁻¹ * j x R := fun x hx => (hjb.2.2.1 hx).1
  have h11 : j (-(q ^ 11)) R = j (-q) R := by
    have := sym (-q) (neg_ne_zero.2 hq)
    rw [show R / -q = -(q ^ 11) by simp only [R]; field_simp] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h11⟩
  · have := qdiv (-(q ^ 11)) (neg_ne_zero.2 (pow_ne_zero _ hq))
    rw [show -(q ^ 11) / R = -(q⁻¹) by simp only [R]; field_simp, h11] at this
    rw [this]; simp only [R]; field_simp
  · have := qdiv (q ^ 10) (pow_ne_zero _ hq)
    rw [show q ^ 10 / R = (q ^ 2)⁻¹ by simp only [R]; field_simp] at this
    have h10 := sym (q ^ 2) (pow_ne_zero _ hq)
    rw [show R / q ^ 2 = q ^ 10 by simp only [R]; field_simp] at h10
    rw [this, h10]
  · have := sym (q ^ 4) (pow_ne_zero _ hq)
    rw [show R / q ^ 4 = q ^ 8 by simp only [R]; field_simp] at this; exact this
  · have := sym (q ^ 2) (pow_ne_zero _ hq)
    rw [show R / q ^ 2 = q ^ 10 by simp only [R]; field_simp] at this; exact this
  · have := qdiv (-(q ^ 5)) (neg_ne_zero.2 (pow_ne_zero _ hq))
    rw [show -(q ^ 5) / R = -(q ^ 7)⁻¹ by simp only [R]; field_simp] at this
    rw [this]; simp only [R]; field_simp
  · have := qmul (q ^ 2) (pow_ne_zero _ hq)
    rw [show R * q ^ 2 = q ^ 14 by simp only [R]; ring] at this; exact this

/-- Non-power side condition in base `q^k` for an expression equal to `c q^e`. -/
private lemma fs_np' {q x c : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ‖c‖ = 1) {e : ℤ} {k : ℕ}
    (hx : x = c * q ^ e) (h : ∀ m : ℤ, e = k * m → c ≠ 1) : ∀ m : ℤ, x ≠ (q ^ k) ^ m := by
  rw [hx]; exact fs_ne_pow hq0 hq1 hc h

/-- **Step 3** of row 7.5.7: `Z = (q J₁ / J₄)(Y₄ - q Y₈) + N/(v J₄) β` (with `J₁ = w - q u`). -/
private lemma fs_step3 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    lerchL (-(q ^ 2)) q (q ^ 3) =
      q * (j (-(q ^ 5)) (q ^ 12) - q * j (-q) (q ^ 12)) / j (q ^ 4) (q ^ 12) *
          (lerchL (-(q ^ 3)) (q ^ 4) (q ^ 12) - q * lerchL (-(q ^ 3)) (q ^ 8) (q ^ 12)) +
        qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 / (j (-(q ^ 3)) (q ^ 12) * j (q ^ 4) (q ^ 12)) *
          (-2 * q * j (-q) (q ^ 12) - j (-(q ^ 5)) (q ^ 12) +
            j (q ^ 4) (q ^ 12) ^ 2 * j (-(q ^ 5)) (q ^ 12) / (q * j (q ^ 2) (q ^ 12) ^ 2) -
            (j (-(q ^ 5)) (q ^ 12) - q * j (-q) (q ^ 12)) * j (q ^ 6) (q ^ 12) *
              j (-(q ^ 5)) (q ^ 12) / (q * j (q ^ 2) (q ^ 12) * j (-(q ^ 3)) (q ^ 12))) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have npR : ∀ (x c : ℂ) (e : ℤ), x = c * q ^ e → ‖c‖ = 1 → (∀ m : ℤ, e ≠ 12 * m) →
      ∀ m : ℤ, x ≠ (q ^ 12) ^ m := fun x c e hx hc he =>
    fs_np' (k := 12) hq0 hq1 hc hx (fun m h => absurd h (by exact_mod_cast he m))
  have z1 : ‖(1 : ℂ)‖ = 1 := by simp
  have zm : ‖(-1 : ℂ)‖ = 1 := by simp
  have e_q4 := npR (q ^ 4) 1 4 (by simp) z1 (by omega)
  have e_q8 := npR (q ^ 8) 1 8 (by simp) z1 (by omega)
  have e_q10 := npR (q ^ 10) 1 10 (by simp) z1 (by omega)
  have e_q2 := npR (q ^ 2) 1 2 (by simp) z1 (by omega)
  have e_q2i := npR (q ^ 2)⁻¹ 1 (-2) (by simp [zpow_neg]) z1 (by omega)
  have e_q14 := npR (q ^ 14) 1 14 (by simp) z1 (by omega)
  have e_mq3 := npR (-(q ^ 3)) (-1) 3 (by simp) zm (by omega)
  have e_mq5 := npR (-(q ^ 5)) (-1) 5 (by simp) zm (by omega)
  have e_mq11 := npR (-(q ^ 11)) (-1) 11 (by simp) zm (by omega)
  have e_mqi := npR (-(q⁻¹)) (-1) (-1) (by simp [zpow_neg]) zm (by omega)
  have e_mq7i := npR (-(q ^ 7)⁻¹) (-1) (-7) (by simp [zpow_neg]) zm (by omega)
  have e_q6 := npR (q ^ 6) 1 6 (by simp) z1 (by omega)
  have jne : ∀ x : ℂ, x ≠ 0 → (∀ m : ℤ, x ≠ (q ^ 12) ^ m) → j x (q ^ 12) ≠ 0 :=
    fun x hx h => fs_j_ne hR0 hR1 hx h
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq
  have hJ4 := jne _ (pow_ne_zero _ hq) e_q4
  have hv := jne _ (neg_ne_zero.2 (pow_ne_zero _ hq)) e_mq3
  have ht := jne _ hq2 e_q2
  obtain ⟨jm1, jq2i, jq8, jq10, jm7, jq14, jm11⟩ := fs_jR hq0 hq1
  -- the dissection
  have hx1 : ∀ m : ℤ, -(q ^ 2) ≠ (q ^ 3) ^ m :=
    fs_np' (k := 3) hq0 hq1 zm (e := 2) (by simp) (fun m h => by omega)
  have hx2 : ∀ m : ℤ, q ^ 2 ≠ (q ^ 3) ^ m :=
    fs_np' (k := 3) hq0 hq1 z1 (e := 2) (by simp) (fun m h => by omega)
  have hD := lerchL_dissect2 hP0 hP1 (a := -(q ^ 2)) (b := q) (neg_ne_zero.2 hq2) hq
    (fun m => ⟨hx1 m, fun h => hx2 m (neg_inj.1 h)⟩)
  simp only at hD
  rw [show (-(q ^ 2)) ^ 2 = q ^ 4 by ring, show -q ^ 2 / q ^ 3 = -(q⁻¹) by field_simp,
    show -q ^ 2 * q ^ 3 = -(q ^ 5) by ring, show q ^ 4 * (q ^ 3) ^ 2 = q ^ 10 by ring,
    show -q ^ 2 * (q ^ 3) ^ 3 = -(q ^ 11) by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at hD
  -- (C) four times
  have h1 := (lerchL_shift_reflection hR0 hR1).1 (A := q ^ 4) (B := -(q⁻¹)) (ζ := -(q⁻¹)) (pow_ne_zero _ hq)
    (neg_ne_zero.2 (inv_ne_zero hq)) (neg_ne_zero.2 (inv_ne_zero hq)) e_q4 e_mqi
    (by rw [show q ^ 4 * -(q⁻¹) = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q⁻¹) * -(q⁻¹) = (q ^ 2)⁻¹ by field_simp]; exact e_q2i)
  rw [show q ^ 4 * -(q⁻¹) * -(q⁻¹) = q ^ 2 by field_simp,
    show q ^ 4 * -(q⁻¹) = -(q ^ 3) by field_simp, show -(q⁻¹) * -(q⁻¹) = (q ^ 2)⁻¹ by field_simp,
    jm1, jq2i] at h1
  have h2 := (lerchL_shift_reflection hR0 hR1).1 (A := q ^ 4) (B := -(q ^ 5)) (ζ := -(q⁻¹)) (pow_ne_zero _ hq)
    (neg_ne_zero.2 (pow_ne_zero _ hq)) (neg_ne_zero.2 (inv_ne_zero hq)) e_q4 e_mq5
    (by rw [show q ^ 4 * -(q⁻¹) = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 5) * -(q⁻¹) = q ^ 4 by field_simp]; exact e_q4)
  rw [show q ^ 4 * -(q ^ 5) * -(q⁻¹) = q ^ 8 by field_simp,
    show q ^ 4 * -(q⁻¹) = -(q ^ 3) by field_simp, show -(q ^ 5) * -(q⁻¹) = q ^ 4 by field_simp,
    jm1, jq8] at h2
  have h3 := (lerchL_shift_reflection hR0 hR1).1 (A := q ^ 10) (B := -(q ^ 5)) (ζ := -(q ^ 7)⁻¹) (pow_ne_zero _ hq)
    (neg_ne_zero.2 (pow_ne_zero _ hq)) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_q10 e_mq5
    (by rw [show q ^ 10 * -(q ^ 7)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 5) * -(q ^ 7)⁻¹ = (q ^ 2)⁻¹ by field_simp]; exact e_q2i)
  rw [show q ^ 10 * -(q ^ 5) * -(q ^ 7)⁻¹ = q ^ 8 by field_simp,
    show q ^ 10 * -(q ^ 7)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 5) * -(q ^ 7)⁻¹ = (q ^ 2)⁻¹ by field_simp, jm7, jq2i, jq8, jq10] at h3
  have h4 := (lerchL_shift_reflection hR0 hR1).1 (A := q ^ 10) (B := -(q ^ 11)) (ζ := -(q ^ 7)⁻¹) (pow_ne_zero _ hq)
    (neg_ne_zero.2 (pow_ne_zero _ hq)) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_q10 e_mq11
    (by rw [show q ^ 10 * -(q ^ 7)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 11) * -(q ^ 7)⁻¹ = q ^ 4 by field_simp]; exact e_q4)
  rw [show q ^ 10 * -(q ^ 11) * -(q ^ 7)⁻¹ = q ^ 14 by field_simp,
    show q ^ 10 * -(q ^ 7)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 11) * -(q ^ 7)⁻¹ = q ^ 4 by field_simp, jm7, jm11, jq14, jq10] at h4
  -- (R) for `Y₋₂`
  have h5 := (lerchL_shift_reflection hR0 hR1).2 (A := -(q ^ 3)) (B := (q ^ 2)⁻¹) (neg_ne_zero.2 (pow_ne_zero _ hq))
    (inv_ne_zero hq2) e_mq3 e_q2i
    (by rw [show (-(q ^ 3)) ^ 2 / (q ^ 2)⁻¹ = q ^ 8 by field_simp]; exact e_q8)
  rw [show (-(q ^ 3)) ^ 2 / (q ^ 2)⁻¹ = q ^ 8 by field_simp,
    show -(q ^ 3) / (q ^ 2)⁻¹ = -(q ^ 5) by field_simp,
    show (-(q ^ 3)) ^ 2 = q ^ 6 by ring, jq2i, jq8] at h5
  -- combine
  rw [hD, h1, h2, h3, h4, h5]
  field_simp
  ring

private lemma fs_Jne {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℕ) (hm : 1 ≤ m) : Jprod m q ≠ 0 :=
  (MockTheta.MockThetaConjectures.Hickerson.j_zeros hq0 hq1).2.2.2 m hm

/-- **Step 4** of row 7.5.7: `β = 0` (Θ1, Θ2, Θ4 of `MockThetaConjectures`). -/
private lemma fs_step4 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    -2 * q * j (-q) (q ^ 12) - j (-(q ^ 5)) (q ^ 12) +
      j (q ^ 4) (q ^ 12) ^ 2 * j (-(q ^ 5)) (q ^ 12) / (q * j (q ^ 2) (q ^ 12) ^ 2) -
      (j (-(q ^ 5)) (q ^ 12) - q * j (-q) (q ^ 12)) * j (q ^ 6) (q ^ 12) *
        j (-(q ^ 5)) (q ^ 12) / (q * j (q ^ 2) (q ^ 12) * j (-(q ^ 3)) (q ^ 12)) = 0 := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  have tv := theta_values_q12 hq0 hq1
  simp only at tv
  obtain ⟨hv, hs, ht, hJ4, -, -, hwqu, -, -, hw, hqu⟩ := tv
  have hT := MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12 hq1
  obtain ⟨T1, T2, -, T4⟩ := hT
  have h1 := fs_Jne hq0 hq1 1 le_rfl
  have h2 := fs_Jne hq0 hq1 2 (by omega)
  have h3 := fs_Jne hq0 hq1 3 (by omega)
  have h4 := fs_Jne hq0 hq1 4 (by omega)
  have h6 := fs_Jne hq0 hq1 6 (by omega)
  have h12 := fs_Jne hq0 hq1 12 (by omega)
  set a1 := Jprod 1 q; set a2 := Jprod 2 q; set a3 := Jprod 3 q
  set a4 := Jprod 4 q; set a6 := Jprod 6 q; set a12 := Jprod 12 q
  rw [show -2 * q * j (-q) (q ^ 12) = -2 * (q * j (-q) (q ^ 12)) by ring]
  rw [hwqu, hqu, hw, hv, hs, ht, hJ4]
  -- the three defects
  set α := a1 ^ 2 * a6; set γ := a2 * a3 ^ 2
  have E1 : γ ^ 2 - α ^ 2 - 4 * q * a1 * a2 ^ 2 * a3 * a12 ^ 3 / a4 = 0 := by
    simp only [α, γ]
    linear_combination (norm := skip) (a1 * a2 ^ 2 * a6 ^ 2) * T1
    field_simp; ring
  have E2 : α ^ 2 + γ ^ 2 - 2 * a1 ^ 2 * a4 * a6 ^ 9 / (a2 * a3 ^ 2 * a12 ^ 3) = 0 := by
    simp only [α, γ]
    linear_combination (norm := skip) (a2 ^ 2 * a6 ^ 2) * T2
    field_simp; ring
  have E4 : a3 * a4 ^ 3 * a6 ^ 2 / a12 - a1 * a4 * a6 ^ 9 / (a2 * a3 ^ 2 * a12 ^ 3) -
      q * a2 ^ 2 * a3 * a12 ^ 3 / a4 = 0 := by
    linear_combination T4
  -- the certificate
  have key : -2 * ((a2 * a3 ^ 2 - a1 ^ 2 * a6) / (2 * a1 * a6)) -
      (a1 ^ 2 * a6 + a2 * a3 ^ 2) / (2 * a1 * a6) +
      a4 ^ 2 * ((a1 ^ 2 * a6 + a2 * a3 ^ 2) / (2 * a1 * a6)) / (q * (a2 * a12 ^ 2 / (a4 * a6)) ^ 2) -
      a1 * (a6 ^ 2 / a12) * ((a1 ^ 2 * a6 + a2 * a3 ^ 2) / (2 * a1 * a6)) /
        (q * (a2 * a12 ^ 2 / (a4 * a6)) * (a6 ^ 2 / a3)) =
      ((α + γ) * a4 * a12 / a3 *
          (a3 * a4 ^ 3 * a6 ^ 2 / a12 - a1 * a4 * a6 ^ 9 / (a2 * a3 ^ 2 * a12 ^ 3) -
            q * a2 ^ 2 * a3 * a12 ^ 3 / a4) -
        (α + γ) * a4 * a12 / (2 * a1 * a3) *
          (α ^ 2 + γ ^ 2 - 2 * a1 ^ 2 * a4 * a6 ^ 9 / (a2 * a3 ^ 2 * a12 ^ 3)) +
        (2 * γ - 2 * α) * a4 * a12 / (4 * a1 * a3) *
          (γ ^ 2 - α ^ 2 - 4 * q * a1 * a2 ^ 2 * a3 * a12 ^ 3 / a4)) /
        (2 * q * a1 * a2 ^ 2 * a6 * a12 ^ 4) := by
    simp only [α, γ]
    field_simp
    ring
  rw [key, E1, E2, E4]; simp

/-- **Step 5** of row 7.5.7: `J₄ ψ(-q) = -q (Y₀ - q Y₄ + q² Y₈)`, `Y₀ = J₁₂³ J₃ / J₆²`. -/
private lemma fs_step5 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 4 q * thirdOrder .psi (-q) =
      -q * (Jprod 12 q ^ 3 * Jprod 3 q / Jprod 6 q ^ 2 - q * lerchL (-(q ^ 3)) (q ^ 4) (q ^ 12) +
        q ^ 2 * lerchL (-(q ^ 3)) (q ^ 8) (q ^ 12)) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have hmq0 : 0 < ‖-q‖ := by rw [norm_neg]; exact hq0
  have hmq1 : ‖-q‖ < 1 := by rw [norm_neg]; exact hq1
  obtain ⟨τ', hτ', hτ'q⟩ := fs_tau hmq0 hmq1
  obtain ⟨τ, hτ, hτq⟩ := fs_tau hq0 hq1
  -- `ψ(-q) = -q g₃(-q; q⁴)`
  have hψ := (MockTheta.ThirdOrder.thirdOrder_g3_forms hτ').2.2.1
  rw [hτ'q, show (-q) ^ 4 = q ^ 4 by ring] at hψ
  -- cube splitting with `Q = q⁴`, `ζ = -q`
  have h4τ : 0 < (4 * τ).im := by simp; linarith
  have hQ : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
    rw [show 2 * π * I * (4 * τ) = (4 : ℕ) * (2 * π * I * τ) by push_cast; ring, Complex.exp_nat_mul,
      hτq]
  have hm3 : ∀ m : ℤ, -(q ^ 3) ≠ (q ^ 12) ^ m :=
    fs_np' (k := 12) hq0 hq1 (by simp : ‖(-1 : ℂ)‖ = 1) (e := 3) (by simp) (fun m h => by omega)
  have hw : ∀ n : ℤ, cexp (2 * π * I * τ') ^ 3 ≠ (cexp (2 * π * I * (4 * τ)) ^ 3) ^ n := by
    rw [hτ'q, hQ, show (-q) ^ 3 = -(q ^ 3) by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring]; exact hm3
  have hcs := (MockTheta.ThirdOrder.g3_cube_split h4τ hw).2
  rw [hτ'q, hQ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch] at hcs
  rw [show (-q) ^ 3 = -(q ^ 3) by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring,
    show (q ^ 4) ^ 1 = q ^ 4 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring, pow_zero, pow_zero, pow_one,
    show (-q) ^ 2 = q ^ 2 by ring] at hcs
  have hJ4 : qPochhammerInf (q ^ 4) (q ^ 4) = Jprod 4 q := rfl
  rw [hJ4] at hcs
  -- `Y₀` by (E4)
  have hE4 := (lerchL_elementary hR0 hR1 (a := -(q ^ 3)) (b := 1) (neg_ne_zero.2 (pow_ne_zero _ hq))
    one_ne_zero hm3).2.2
  have tv := theta_values_q12 hq0 hq1
  simp only at tv
  have hv := tv.1
  have hN : qPochhammerInf (q ^ 12) (q ^ 12) = Jprod 12 q := rfl
  rw [hv, hN] at hE4
  have h3 := fs_Jne hq0 hq1 3 (by omega)
  have h6 := fs_Jne hq0 hq1 6 (by omega)
  rw [hψ, show Jprod 4 q * (-q * MockTheta.ThirdOrder.g3 (-q) (q ^ 4)) =
    -q * (Jprod 4 q * MockTheta.ThirdOrder.g3 (-q) (q ^ 4)) by ring, hcs, hE4]
  field_simp
  ring

private lemma fs_psi_zero : thirdOrder .psi 0 = 0 := by
  unfold thirdOrder
  simp [MockTheta.ThirdOrder.thirdOrderTerm]

private lemma fs_f_zero : thirdOrder .f 0 = 1 := by
  unfold thirdOrder
  rw [tsum_eq_single 0 (fun n hn => by
    simp only [MockTheta.ThirdOrder.thirdOrderTerm]
    rw [zero_pow (by positivity), zero_div])]
  simp [MockTheta.ThirdOrder.thirdOrderTerm, MockTheta.BaileyChain.qPochhammer]

private lemma fs_poch_zero : qPochhammerInf 0 0 = 1 := by
  simp [qPochhammerInf]

/-! ### Rows 7.5.7–7.5.11: Watson's relations for `f`, `φ`, `ψ`, `ν`, and `ω` -/

/-- **Proposition 7.5.7** (`p6:prop:psiA`). For `‖q‖ < 1`,
`f(q) + 4 ψ(-q) = b(q) = J₁³ / J₂²`. -/
theorem watson_f_psi {q : ℂ} (hq : ‖q‖ < 1) :
    thirdOrder .f q + 4 * thirdOrder .psi (-q) = b q ∧
    b q = Jprod 1 q ^ 3 / Jprod 2 q ^ 2 := by
  have hb : b q = Jprod 1 q ^ 3 / Jprod 2 q ^ 2 := by
    unfold b Jprod; rw [pow_one]
  refine ⟨?_, hb⟩
  rw [hb]
  rcases eq_or_ne q 0 with rfl | hq0'
  · rw [neg_zero, fs_f_zero, fs_psi_zero]
    simp [Jprod]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq0'
  obtain ⟨s1, hT0⟩ := fs_step1 hq0 hq
  have s2 := fs_step2 hq0 hq
  have s3 := fs_step3 hq0 hq
  have s4 := fs_step4 hq0 hq
  have s5 := fs_step5 hq0 hq
  rw [s4, mul_zero, add_zero] at s3
  have tv := theta_values_q12 hq0 hq
  simp only at tv
  rw [tv.2.2.2.1, tv.2.2.2.2.2.2.1] at s3
  have hT1 := (MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12 hq).1
  have h1 := fs_Jne hq0 hq 1 le_rfl
  have h2 := fs_Jne hq0 hq 2 (by omega)
  have h3 := fs_Jne hq0 hq 3 (by omega)
  have h4 := fs_Jne hq0 hq 4 (by omega)
  have h6 := fs_Jne hq0 hq 6 (by omega)
  -- `J₁ f = J₃⁴/J₆² - 4 q Z`
  have hf : thirdOrder .f q = Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2) -
      4 * q * lerchL (-(q ^ 2)) q (q ^ 3) / Jprod 1 q := by
    rw [s2, hT0] at s1
    have : thirdOrder .f q = (Jprod 1 q * thirdOrder .f q) / Jprod 1 q := by field_simp
    rw [this, s1]
    field_simp; ring
  have hψ : thirdOrder .psi (-q) = -q * (Jprod 12 q ^ 3 * Jprod 3 q / Jprod 6 q ^ 2 -
      q * lerchL (-(q ^ 3)) (q ^ 4) (q ^ 12) + q ^ 2 * lerchL (-(q ^ 3)) (q ^ 8) (q ^ 12)) /
        Jprod 4 q := by
    have : thirdOrder .psi (-q) = (Jprod 4 q * thirdOrder .psi (-q)) / Jprod 4 q := by field_simp
    rw [this, s5]
  rw [hf, hψ, s3]
  linear_combination (norm := skip) hT1
  field_simp
  ring

/-! #### Helpers for row 7.5.8 -/

open scoped ComplexConjugate in
private lemma fp_conj_poch (a q : ℂ) (n : ℕ) :
    conj (MockTheta.BaileyChain.qPochhammer a q n) = MockTheta.BaileyChain.qPochhammer (conj a) (conj q) n := by
  unfold MockTheta.BaileyChain.qPochhammer; simp [map_prod]

open scoped ComplexConjugate in
private lemma fp_conj_pochInf (a q : ℂ) : conj (qPochhammerInf a q) = qPochhammerInf (conj a) (conj q) := by
  unfold qPochhammerInf
  rw [Function.LeftInverse.map_tprod (g := starRingEnd ℂ) _ Complex.continuous_conj
    Complex.continuous_conj (fun z => Complex.conj_conj z)]
  simp

open scoped ComplexConjugate in
private lemma fp_conj_j (x q : ℂ) : conj (j x q) = j (conj x) (conj q) := by
  unfold MockTheta.MockThetaConjectures.Hickerson.j
  simp only [map_mul, fp_conj_pochInf, map_div₀]

/-- **Step 1** of row 7.5.8: `J₁ φ = (1-i) J₁ + (1+i)(T₀ + i T₁ - T₂)`, `T_k = L(-i, q^k; q³)`,
`(1+i) T₀ = J₃² J₆ / J₁₂`. -/
private lemma fp_step1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 q * thirdOrder .phi q = (1 - I) * Jprod 1 q + (1 + I) * (lerchL (-I) 1 (q ^ 3) +
      I * lerchL (-I) q (q ^ 3) - lerchL (-I) (q ^ 2) (q ^ 3)) ∧
    (1 + I) * lerchL (-I) 1 (q ^ 3) = Jprod 3 q ^ 2 * Jprod 6 q / Jprod 12 q := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  obtain ⟨τ, hτ, hτq⟩ := fs_tau hq0 hq1
  have hmI : ∀ m : ℤ, (-I : ℂ) ≠ (q ^ 3) ^ m :=
    fs_np' (k := 3) hq0 hq1 (by simp : ‖(-I : ℂ)‖ = 1) (e := 0) (by simp)
      (fun m _ h => by have := congrArg Complex.im h; simp at this)
  have hφ := (MockTheta.ThirdOrder.thirdOrder_g3_forms hτ).2.1
  rw [hτq] at hφ
  have hζ : cexp (2 * π * I * (1 / 4 : ℂ)) = I := by
    rw [show 2 * π * I * (1 / 4 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hw : ∀ n : ℤ, cexp (2 * π * I * (1 / 4 : ℂ)) ^ 3 ≠ (cexp (2 * π * I * τ) ^ 3) ^ n := by
    rw [hζ, hτq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; exact hmI
  have hcs := (MockTheta.ThirdOrder.g3_cube_split hτ hw).2
  rw [hζ, hτq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch,
    show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, pow_zero, pow_zero, pow_one, pow_one, I_sq] at hcs
  have hJ1 : qPochhammerInf q q = Jprod 1 q := by simp [Jprod]
  rw [hJ1] at hcs
  -- `T₀` by (E4) and the theta values
  have hE4 := (lerchL_elementary hP0 hP1 (a := -I) (b := 1) (neg_ne_zero.2 I_ne_zero) one_ne_zero
    hmI).2.2
  have tv := theta_values_q12 hq0 hq1
  simp only at tv
  obtain ⟨-, -, -, -, hc, hjI, -⟩ := tv
  have hP3 : qPochhammerInf (q ^ 3) (q ^ 3) = Jprod 3 q := rfl
  rw [hjI, hc, hP3] at hE4
  have h3 := fs_Jne hq0 hq1 3 (by omega)
  have h6 := fs_Jne hq0 hq1 6 (by omega)
  have h12 := fs_Jne hq0 hq1 12 (by omega)
  have hIp : (1 + I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  refine ⟨?_, ?_⟩
  · rw [hφ]
    linear_combination (1 + I) * hcs - Jprod 1 q * MockTheta.ThirdOrder.g3 I q * I_sq
  · rw [hE4]; field_simp

/-- Further theta values in base `R = q¹²` (row 7.5.8). -/
private lemma fp_jR {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let R := q ^ 12
    j (-(q ^ 8)) R = j (-(q ^ 4)) R ∧ j (-(q ^ 3)⁻¹) R = (q ^ 3)⁻¹ * j (-(q ^ 3)) R ∧
    j (-(q ^ 14)) R = (q ^ 2)⁻¹ * j (-(q ^ 2)) R ∧ j (-(q ^ 7)) R = j (-(q ^ 5)) R ∧
    j (-(q ^ 10)) R = j (-(q ^ 2)) R ∧ j (-(q ^ 13)) R = q⁻¹ * j (-q) R ∧
    j (-(q ^ 16)) R = (q ^ 4)⁻¹ * j (-(q ^ 4)) R := by
  intro R
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have hjb := MockTheta.MockThetaConjectures.Hickerson.j_basic hR0 hR1
  have sym : ∀ x : ℂ, x ≠ 0 → j (R / x) R = j x R := fun x hx => hjb.2.1 hx
  have qdiv : ∀ x : ℂ, x ≠ 0 → j (x / R) R = -(x / R) * j x R := fun x hx => (hjb.2.2.1 hx).2.2
  have qmul : ∀ x : ℂ, x ≠ 0 → j (R * x) R = -x⁻¹ * j x R := fun x hx => (hjb.2.2.1 hx).1
  have nz : ∀ k : ℕ, -(q ^ k) ≠ 0 := fun k => neg_ne_zero.2 (pow_ne_zero _ hq)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sym (-(q ^ 4)) (nz 4)
    rw [show R / -(q ^ 4) = -(q ^ 8) by simp only [R]; field_simp] at this; exact this
  · have h9 := sym (-(q ^ 3)) (nz 3)
    rw [show R / -(q ^ 3) = -(q ^ 9) by simp only [R]; field_simp] at h9
    have := qdiv (-(q ^ 9)) (nz 9)
    rw [show -(q ^ 9) / R = -(q ^ 3)⁻¹ by simp only [R]; field_simp, h9] at this
    rw [this]; simp only [R]; field_simp
  · have := qmul (-(q ^ 2)) (nz 2)
    rw [show R * -(q ^ 2) = -(q ^ 14) by simp only [R]; ring] at this
    rw [this]; field_simp
  · have := sym (-(q ^ 5)) (nz 5)
    rw [show R / -(q ^ 5) = -(q ^ 7) by simp only [R]; field_simp] at this; exact this
  · have := sym (-(q ^ 2)) (nz 2)
    rw [show R / -(q ^ 2) = -(q ^ 10) by simp only [R]; field_simp] at this; exact this
  · have := qmul (-q) (neg_ne_zero.2 hq)
    rw [show R * -q = -(q ^ 13) by simp only [R]; ring] at this
    rw [this]; field_simp
  · have := qmul (-(q ^ 4)) (nz 4)
    rw [show R * -(q ^ 4) = -(q ^ 16) by simp only [R]; ring] at this
    rw [this]; field_simp

/-- **Step 2** of row 7.5.8: `T₁, T₂` through `X_k = L(q³, q^k; q¹²)` (eq. `p6:eq:T12`). -/
private lemma fp_step2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let R := q ^ 12
    let u := j (-q) R; let w := j (-(q ^ 5)) R; let v := j (-(q ^ 3)) R; let t := j (q ^ 2) R
    let J4 := j (q ^ 4) R; let c := j (q ^ 3) R; let m := j (-1) R
    let p2 := j (-(q ^ 2)) R; let p4 := j (-(q ^ 4)) R; let p6 := j (-(q ^ 6)) R
    let N := qPochhammerInf R R ^ 3
    let G1 := N * v / (c * t) * (p2 / m - q * p4 / p6)
    let H1 := N * v / (c * J4) * (q ^ 2 * p2 / p6 - p4 / m)
    lerchL (-I) q (q ^ 3) = q * (w - q * u) / t * lerchL (q ^ 3) (q ^ 2) R +
        I * q ^ 3 * (w - q * u) / J4 * lerchL (q ^ 3) (q ^ 8) R + G1 + I * H1 ∧
    lerchL (-I) (q ^ 2) (q ^ 3) = q ^ 2 * (w - q * u) / J4 * lerchL (q ^ 3) (q ^ 4) R +
        I * q ^ 3 * (w - q * u) / t * lerchL (q ^ 3) (q ^ 10) R - H1 - I * G1 := by
  intro R u w v t J4 c m p2 p4 p6 N G1 H1
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have npR : ∀ (x c : ℂ) (e : ℤ), x = c * q ^ e → ‖c‖ = 1 → (∀ m : ℤ, e = 12 * m → c ≠ 1) →
      ∀ m : ℤ, x ≠ (q ^ 12) ^ m := fun x c e hx hc he =>
    fs_np' (k := 12) hq0 hq1 hc hx (fun m h => he m (by exact_mod_cast h))
  have z1 : ‖(1 : ℂ)‖ = 1 := by simp
  have zm : ‖(-1 : ℂ)‖ = 1 := by simp
  have nz : ∀ k : ℕ, -(q ^ k) ≠ 0 := fun k => neg_ne_zero.2 (pow_ne_zero _ hq)
  have e_m1 := npR (-1) (-1) 0 (by simp) zm (fun m _ => by norm_num)
  have e_mqi := npR (-(q⁻¹)) (-1) (-1) (by simp [zpow_neg]) zm (fun m h => by omega)
  have e_mq := npR (-q) (-1) 1 (by simp) zm (fun m h => by omega)
  have e_mq5 := npR (-(q ^ 5)) (-1) 5 (by simp) zm (fun m h => by omega)
  have e_mq6 := npR (-(q ^ 6)) (-1) 6 (by simp) zm (fun m h => by omega)
  have e_mq7 := npR (-(q ^ 7)) (-1) 7 (by simp) zm (fun m h => by omega)
  have e_mq11 := npR (-(q ^ 11)) (-1) 11 (by simp) zm (fun m h => by omega)
  have e_mq13 := npR (-(q ^ 13)) (-1) 13 (by simp) zm (fun m h => by omega)
  have e_q2 := npR (q ^ 2) 1 2 (by simp) z1 (fun m h => by omega)
  have e_q3 := npR (q ^ 3) 1 3 (by simp) z1 (fun m h => by omega)
  have e_q4 := npR (q ^ 4) 1 4 (by simp) z1 (fun m h => by omega)
  have e_q8 := npR (q ^ 8) 1 8 (by simp) z1 (fun m h => by omega)
  have e_q10 := npR (q ^ 10) 1 10 (by simp) z1 (fun m h => by omega)
  obtain ⟨jm1, -, jq8, jq10, -, -, jm11⟩ := fs_jR hq0 hq1
  obtain ⟨j8, jz, j14, j7, j10, j13, j16⟩ := fp_jR hq0 hq1
  -- the dissections
  have hI1 : ∀ k : ℤ, (-I : ℂ) ≠ (q ^ 3) ^ k :=
    fs_np' (k := 3) hq0 hq1 (by simp : ‖(-I : ℂ)‖ = 1) (e := 0) (by simp)
      (fun m _ h => by have := congrArg Complex.im h; simp at this)
  have hI2 : ∀ k : ℤ, (I : ℂ) ≠ (q ^ 3) ^ k :=
    fs_np' (k := 3) hq0 hq1 (by simp : ‖(I : ℂ)‖ = 1) (e := 0) (by simp)
      (fun m _ h => by have := congrArg Complex.im h; simp at this)
  have hDa : ∀ k : ℤ, (-I : ℂ) ≠ (q ^ 3) ^ k ∧ (-I : ℂ) ≠ -((q ^ 3) ^ k) :=
    fun k => ⟨hI1 k, fun h => hI2 k (by rw [← neg_neg (I : ℂ), h, neg_neg])⟩
  have hD1 := lerchL_dissect2 hP0 hP1 (a := -I) (b := q) (neg_ne_zero.2 I_ne_zero) hq hDa
  have hD2 := lerchL_dissect2 hP0 hP1 (a := -I) (b := q ^ 2) (neg_ne_zero.2 I_ne_zero)
    (pow_ne_zero _ hq) hDa
  simp only at hD1 hD2
  have hI2' : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
  rw [show (-I : ℂ) ^ 2 * (q ^ 3) ^ 2 = -(q ^ 6) by rw [hI2']; ring, hI2',
    show -q ^ 2 / q ^ 3 = -(q⁻¹) by field_simp, show -q ^ 2 * q ^ 3 = -(q ^ 5) by ring,
    show -q ^ 2 * (q ^ 3) ^ 3 = -(q ^ 11) by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at hD1
  rw [show (-I : ℂ) ^ 2 * (q ^ 3) ^ 2 = -(q ^ 6) by rw [hI2']; ring, hI2',
    show -(q ^ 2) ^ 2 / q ^ 3 = -q by field_simp, show -(q ^ 2) ^ 2 * q ^ 3 = -(q ^ 7) by ring,
    show -(q ^ 2) ^ 2 * (q ^ 3) ^ 3 = -(q ^ 13) by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at hD2
  -- (C) eight times
  have c1 := (lerchL_shift_reflection hR0 hR1).1 (A := (-1 : ℂ)) (B := -(q⁻¹)) (ζ := -(q ^ 3)) (by norm_num)
    (neg_ne_zero.2 (inv_ne_zero hq)) (nz 3) e_m1 e_mqi
    (by rw [show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q⁻¹) * -(q ^ 3) = q ^ 2 by field_simp]; exact e_q2)
  rw [show (-1 : ℂ) * -(q⁻¹) * -(q ^ 3) = -(q ^ 2) by field_simp, show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp,
    show -(q⁻¹) * -(q ^ 3) = q ^ 2 by field_simp, jm1] at c1
  have c2 := (lerchL_shift_reflection hR0 hR1).1 (A := (-1 : ℂ)) (B := -(q ^ 5)) (ζ := -(q ^ 3)) (by norm_num)
    (nz 5) (nz 3) e_m1 e_mq5
    (by rw [show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 5) * -(q ^ 3) = q ^ 8 by field_simp]; exact e_q8)
  rw [show (-1 : ℂ) * -(q ^ 5) * -(q ^ 3) = -(q ^ 8) by field_simp, show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp,
    show -(q ^ 5) * -(q ^ 3) = q ^ 8 by field_simp, jq8, j8] at c2
  have c3 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 6)) (B := -(q ^ 5)) (ζ := -(q ^ 3)⁻¹) (nz 6)
    (nz 5) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_mq6 e_mq5
    (by rw [show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 5) * -(q ^ 3)⁻¹ = q ^ 2 by field_simp]; exact e_q2)
  rw [show -(q ^ 6) * -(q ^ 5) * -(q ^ 3)⁻¹ = -(q ^ 8) by field_simp, show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp,
    show -(q ^ 5) * -(q ^ 3)⁻¹ = q ^ 2 by field_simp, j8, jz] at c3
  have c4 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 6)) (B := -(q ^ 11)) (ζ := -(q ^ 3)⁻¹) (nz 6)
    (nz 11) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_mq6 e_mq11
    (by rw [show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 11) * -(q ^ 3)⁻¹ = q ^ 8 by field_simp]; exact e_q8)
  rw [show -(q ^ 6) * -(q ^ 11) * -(q ^ 3)⁻¹ = -(q ^ 14) by field_simp, show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp,
    show -(q ^ 11) * -(q ^ 3)⁻¹ = q ^ 8 by field_simp, jm11, jq8, j14, jz] at c4
  have c5 := (lerchL_shift_reflection hR0 hR1).1 (A := (-1 : ℂ)) (B := -q) (ζ := -(q ^ 3)) (by norm_num)
    (neg_ne_zero.2 hq) (nz 3) e_m1 e_mq
    (by rw [show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -q * -(q ^ 3) = q ^ 4 by field_simp]; exact e_q4)
  rw [show (-1 : ℂ) * -q * -(q ^ 3) = -(q ^ 4) by field_simp, show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp,
    show -q * -(q ^ 3) = q ^ 4 by field_simp] at c5
  have c6 := (lerchL_shift_reflection hR0 hR1).1 (A := (-1 : ℂ)) (B := -(q ^ 7)) (ζ := -(q ^ 3)) (by norm_num)
    (nz 7) (nz 3) e_m1 e_mq7
    (by rw [show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 7) * -(q ^ 3) = q ^ 10 by field_simp]; exact e_q10)
  rw [show (-1 : ℂ) * -(q ^ 7) * -(q ^ 3) = -(q ^ 10) by field_simp, show (-1 : ℂ) * -(q ^ 3) = q ^ 3 by field_simp,
    show -(q ^ 7) * -(q ^ 3) = q ^ 10 by field_simp, j7, jq10, j10] at c6
  have c7 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 6)) (B := -(q ^ 7)) (ζ := -(q ^ 3)⁻¹) (nz 6)
    (nz 7) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_mq6 e_mq7
    (by rw [show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 7) * -(q ^ 3)⁻¹ = q ^ 4 by field_simp]; exact e_q4)
  rw [show -(q ^ 6) * -(q ^ 7) * -(q ^ 3)⁻¹ = -(q ^ 10) by field_simp, show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp,
    show -(q ^ 7) * -(q ^ 3)⁻¹ = q ^ 4 by field_simp, j7, j10, jz] at c7
  have c8 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 6)) (B := -(q ^ 13)) (ζ := -(q ^ 3)⁻¹) (nz 6)
    (nz 13) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq))) e_mq6 e_mq13
    (by rw [show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp]; exact e_q3)
    (by rw [show -(q ^ 13) * -(q ^ 3)⁻¹ = q ^ 10 by field_simp]; exact e_q10)
  rw [show -(q ^ 6) * -(q ^ 13) * -(q ^ 3)⁻¹ = -(q ^ 16) by field_simp, show -(q ^ 6) * -(q ^ 3)⁻¹ = q ^ 3 by field_simp,
    show -(q ^ 13) * -(q ^ 3)⁻¹ = q ^ 10 by field_simp, j13, jq10, j16, jz] at c8
  -- combine
  rw [c1, c2, c3, c4] at hD1
  rw [c5, c6, c7, c8] at hD2
  have hc : j (q ^ 3) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq) e_q3
  have ht : j (q ^ 2) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq) e_q2
  have h4 : j (q ^ 4) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq) e_q4
  have hm : j (-1) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (by norm_num) e_m1
  have h6 : j (-(q ^ 6)) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (nz 6) e_mq6
  refine ⟨?_, ?_⟩
  · rw [hD1]; simp only [G1, H1, N, u, w, v, t, J4, c, m, p2, p4, p6, R]; field_simp; ring
  · rw [hD2]; simp only [G1, H1, N, u, w, v, t, J4, c, m, p2, p4, p6, R]; field_simp; ring

/-- **Step 3** of row 7.5.8: the reflections for `X₂` and `X₁₀`. -/
private lemma fp_step3 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let R := q ^ 12
    let t := j (q ^ 2) R; let J4 := j (q ^ 4) R; let c := j (q ^ 3) R; let s := j (q ^ 6) R
    let N := qPochhammerInf R R ^ 3
    lerchL (q ^ 3) (q ^ 2) R = q * t / J4 * lerchL (q ^ 3) (q ^ 4) R + N * j q R * s / (c ^ 2 * J4) ∧
    lerchL (q ^ 3) (q ^ 10) R = -(t / J4) * lerchL (q ^ 3) (q ^ 8) R +
      (q ^ 3)⁻¹ * (N * j (q ^ 5) R * s / (c ^ 2 * J4) - t) := by
  intro R t J4 c s N
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have npR : ∀ (x c : ℂ) (e : ℤ), x = c * q ^ e → ‖c‖ = 1 → (∀ m : ℤ, e = 12 * m → c ≠ 1) →
      ∀ m : ℤ, x ≠ (q ^ 12) ^ m := fun x c e hx hc he =>
    fs_np' (k := 12) hq0 hq1 hc hx (fun m h => he m (by exact_mod_cast h))
  have z1 : ‖(1 : ℂ)‖ = 1 := by simp
  have e_q2 := npR (q ^ 2) 1 2 (by simp) z1 (fun m h => by omega)
  have e_q3 := npR (q ^ 3) 1 3 (by simp) z1 (fun m h => by omega)
  have e_q4 := npR (q ^ 4) 1 4 (by simp) z1 (fun m h => by omega)
  have e_q10 := npR (q ^ 10) 1 10 (by simp) z1 (fun m h => by omega)
  have e_q4i := npR (q ^ 4)⁻¹ 1 (-4) (by simp [zpow_neg]) z1 (fun m h => by omega)
  obtain ⟨-, -, jq8, jq10, -, -, -⟩ := fs_jR hq0 hq1
  have hjb := MockTheta.MockThetaConjectures.Hickerson.j_basic hR0 hR1
  have qdiv : ∀ x : ℂ, x ≠ 0 → j (x / R) R = -(x / R) * j x R := fun x hx => (hjb.2.2.1 hx).2.2
  have j4i : j (q ^ 4)⁻¹ R = -(q ^ 4)⁻¹ * J4 := by
    have := qdiv (q ^ 8) (pow_ne_zero _ hq)
    rw [show q ^ 8 / R = (q ^ 4)⁻¹ by simp only [R]; field_simp, jq8] at this
    rw [this]
  have j7i : j (q ^ 7)⁻¹ R = -(q ^ 7)⁻¹ * j (q ^ 5) R := by
    have := qdiv (q ^ 5) (pow_ne_zero _ hq)
    rw [show q ^ 5 / R = (q ^ 7)⁻¹ by simp only [R]; field_simp] at this
    rw [this]
  have hc : j (q ^ 3) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq) e_q3
  have h4 : j (q ^ 4) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq) e_q4
  refine ⟨?_, ?_⟩
  · have h := (lerchL_shift_reflection hR0 hR1).2 (A := q ^ 3) (B := q ^ 2) (pow_ne_zero _ hq)
      (pow_ne_zero _ hq) e_q3 e_q2
      (by rw [show (q ^ 3) ^ 2 / q ^ 2 = q ^ 4 by field_simp]; exact e_q4)
    rw [show (q ^ 3) ^ 2 / q ^ 2 = q ^ 4 by field_simp, show q ^ 3 / q ^ 2 = q by field_simp,
      show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
    rw [h]; simp only [t, J4, c, s, N, R]; field_simp
  · have h := (lerchL_shift_reflection hR0 hR1).2 (A := q ^ 3) (B := q ^ 10) (pow_ne_zero _ hq)
      (pow_ne_zero _ hq) e_q3 e_q10
      (by rw [show (q ^ 3) ^ 2 / q ^ 10 = (q ^ 4)⁻¹ by field_simp]; exact e_q4i)
    rw [show (q ^ 3) ^ 2 / q ^ 10 = (q ^ 4)⁻¹ by field_simp, show q ^ 3 / q ^ 10 = (q ^ 7)⁻¹ by field_simp,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, jq10, j4i, j7i] at h
    have hE1 := (lerchL_elementary hR0 hR1 (a := q ^ 3) (b := (q ^ 4)⁻¹) (pow_ne_zero _ hq)
      (inv_ne_zero (pow_ne_zero _ hq)) e_q3).1
    rw [show (q ^ 4)⁻¹ * q ^ 12 = q ^ 8 by field_simp, show q ^ 12 * (q ^ 4)⁻¹ = q ^ 8 by field_simp,
      jq8] at hE1
    have hL : lerchL (q ^ 3) (q ^ 4)⁻¹ R = q ^ 3 * lerchL (q ^ 3) (q ^ 8) R + J4 := by
      simp only [R, J4]; linear_combination -hE1
    rw [h, hL]; simp only [t, J4, c, s, N, R]; field_simp; ring

/-- **Step 4** of row 7.5.8: `J₄ ψ = q (X₀ + q X₄ + q² X₈)`, `X₀ = N/c`. -/
private lemma fp_step4 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 4 q * thirdOrder .psi q = q * (qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 / j (q ^ 3) (q ^ 12) +
      q * lerchL (q ^ 3) (q ^ 4) (q ^ 12) + q ^ 2 * lerchL (q ^ 3) (q ^ 8) (q ^ 12)) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  obtain ⟨τ, hτ, hτq⟩ := fs_tau hq0 hq1
  have hψ := (MockTheta.ThirdOrder.thirdOrder_g3_forms hτ).2.2.1
  rw [hτq] at hψ
  have h4τ : 0 < (4 * τ).im := by simp; linarith
  have hQ : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
    rw [show 2 * π * I * (4 * τ) = (4 : ℕ) * (2 * π * I * τ) by push_cast; ring, Complex.exp_nat_mul,
      hτq]
  have hm3 : ∀ m : ℤ, q ^ 3 ≠ (q ^ 12) ^ m :=
    fs_np' (k := 12) hq0 hq1 (by simp : ‖(1 : ℂ)‖ = 1) (e := 3) (by simp) (fun m h => by omega)
  have hw : ∀ n : ℤ, cexp (2 * π * I * τ) ^ 3 ≠ (cexp (2 * π * I * (4 * τ)) ^ 3) ^ n := by
    rw [hτq, hQ, show (q ^ 4) ^ 3 = q ^ 12 by ring]; exact hm3
  have hcs := (MockTheta.ThirdOrder.g3_cube_split h4τ hw).2
  rw [hτq, hQ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch] at hcs
  rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, show (q ^ 4) ^ 1 = q ^ 4 by ring,
    show (q ^ 4) ^ 2 = q ^ 8 by ring, pow_zero, pow_zero, pow_one] at hcs
  have hJ4 : qPochhammerInf (q ^ 4) (q ^ 4) = Jprod 4 q := rfl
  rw [hJ4] at hcs
  have hE4 := (lerchL_elementary hR0 hR1 (a := q ^ 3) (b := 1) (pow_ne_zero _ hq) one_ne_zero
    hm3).2.2
  rw [hψ, show Jprod 4 q * (q * MockTheta.ThirdOrder.g3 q (q ^ 4)) =
    q * (Jprod 4 q * MockTheta.ThirdOrder.g3 q (q ^ 4)) by ring, hcs, hE4, one_mul]

/-- `κ = 2 G₁ + (J₁/t)(q r_A - q³ r_B)` of row 7.5.8, as a function of `q` (`J₁ = w - q u`). -/
private noncomputable def fpKappa (q : ℂ) : ℂ :=
  2 * (qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 * j (-(q ^ 3)) (q ^ 12) /
      (j (q ^ 3) (q ^ 12) * j (q ^ 2) (q ^ 12)) *
      (j (-(q ^ 2)) (q ^ 12) / j (-1) (q ^ 12) - q * j (-(q ^ 4)) (q ^ 12) / j (-(q ^ 6)) (q ^ 12))) +
    (j (-(q ^ 5)) (q ^ 12) - q * j (-q) (q ^ 12)) / j (q ^ 2) (q ^ 12) *
      (q * (qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 * j q (q ^ 12) * j (q ^ 6) (q ^ 12) /
          (j (q ^ 3) (q ^ 12) ^ 2 * j (q ^ 4) (q ^ 12))) -
        q ^ 3 * ((q ^ 3)⁻¹ * (qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 * j (q ^ 5) (q ^ 12) *
          j (q ^ 6) (q ^ 12) / (j (q ^ 3) (q ^ 12) ^ 2 * j (q ^ 4) (q ^ 12)) - j (q ^ 2) (q ^ 12))))

/-- The real part `A = J₃²J₆/J₁₂ + 2 q J₁ N/(J₄ c)` of row 7.5.8, as a function of `q`. -/
private noncomputable def fpA (q : ℂ) : ℂ :=
  Jprod 3 q ^ 2 * Jprod 6 q / Jprod 12 q + 2 * q * Jprod 1 q *
    qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 / (Jprod 4 q * j (q ^ 3) (q ^ 12))

/-- **Step 5** of row 7.5.8: `J₁ (φ + 2ψ) = A + (1 - i)(J₁ - κ)`. -/
private lemma fp_step5 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Jprod 1 q * (thirdOrder .phi q + 2 * thirdOrder .psi q) =
      fpA q + (1 - I) * (Jprod 1 q - fpKappa q) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  obtain ⟨s1, hT0⟩ := fp_step1 hq0 hq1
  obtain ⟨s2a, s2b⟩ := fp_step2 hq0 hq1
  obtain ⟨s3a, s3b⟩ := fp_step3 hq0 hq1
  have s4 := fp_step4 hq0 hq1
  have tv := theta_values_q12 hq0 hq1
  simp only at tv
  obtain ⟨-, -, -, hJ4, -, -, hwqu, -⟩ := tv
  have npR : ∀ (x c : ℂ) (e : ℤ), x = c * q ^ e → ‖c‖ = 1 → (∀ m : ℤ, e = 12 * m → c ≠ 1) →
      ∀ m : ℤ, x ≠ (q ^ 12) ^ m := fun x c e hx hc he =>
    fs_np' (k := 12) hq0 hq1 hc hx (fun m h => he m (by exact_mod_cast h))
  have z1 : ‖(1 : ℂ)‖ = 1 := by simp
  have zm : ‖(-1 : ℂ)‖ = 1 := by simp
  have hc : j (q ^ 3) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq)
    (npR (q ^ 3) 1 3 (by simp) z1 (fun m h => by omega))
  have ht : j (q ^ 2) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (pow_ne_zero _ hq)
    (npR (q ^ 2) 1 2 (by simp) z1 (fun m h => by omega))
  have hm : j (-1) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (by norm_num)
    (npR (-1) (-1) 0 (by simp) zm (fun m _ => by norm_num))
  have h6 : j (-(q ^ 6)) (q ^ 12) ≠ 0 := fs_j_ne hR0 hR1 (neg_ne_zero.2 (pow_ne_zero _ hq))
    (npR (-(q ^ 6)) (-1) 6 (by simp) zm (fun m h => by omega))
  have h1 := fs_Jne hq0 hq1 1 le_rfl
  have h4 := fs_Jne hq0 hq1 4 (by omega)
  have h12 := fs_Jne hq0 hq1 12 (by omega)
  rw [hJ4] at s2a s2b s3a s3b
  rw [hwqu] at s2a s2b
  have hφ : thirdOrder .phi q = ((1 - I) * Jprod 1 q + (1 + I) * lerchL (-I) 1 (q ^ 3) +
      (1 + I) * (I * lerchL (-I) q (q ^ 3) - lerchL (-I) (q ^ 2) (q ^ 3))) / Jprod 1 q := by
    rw [eq_div_iff h1, mul_comm, s1]; ring
  have hψ : thirdOrder .psi q = q * (qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 / j (q ^ 3) (q ^ 12) +
      q * lerchL (q ^ 3) (q ^ 4) (q ^ 12) + q ^ 2 * lerchL (q ^ 3) (q ^ 8) (q ^ 12)) / Jprod 4 q := by
    rw [eq_div_iff h4, mul_comm, s4]
  rw [hφ, hψ, hT0, s2a, s2b, s3a, s3b]
  unfold fpA fpKappa
  rw [hJ4, hwqu]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  field_simp
  ring_nf
  simp only [I_sq, hI3, hI4]
  ring

open scoped ComplexConjugate in
private lemma fp_conj_Jprod (m : ℕ) (q : ℂ) : conj (Jprod m q) = Jprod m (conj q) := by
  unfold Jprod; rw [fp_conj_pochInf, map_pow]

open scoped ComplexConjugate in
private lemma fp_conj_phi (q : ℂ) : conj (thirdOrder .phi q) = thirdOrder .phi (conj q) := by
  unfold thirdOrder
  refine (conj_tsum _).trans (tsum_congr fun n => ?_)
  simp only [MockTheta.ThirdOrder.thirdOrderTerm, map_div₀, map_pow, fp_conj_poch, map_neg]

open scoped ComplexConjugate in
private lemma fp_conj_psi (q : ℂ) : conj (thirdOrder .psi q) = thirdOrder .psi (conj q) := by
  unfold thirdOrder
  refine (conj_tsum _).trans (tsum_congr fun n => ?_)
  simp only [MockTheta.ThirdOrder.thirdOrderTerm, map_div₀, map_pow, fp_conj_poch]

open scoped ComplexConjugate in
private lemma fp_conj_kappa (q : ℂ) : conj (fpKappa q) = fpKappa (conj q) := by
  unfold fpKappa
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_one, map_ofNat, map_inv₀,
    fp_conj_j, fp_conj_pochInf]

open scoped ComplexConjugate in
private lemma fp_conj_A (q : ℂ) : conj (fpA q) = fpA (conj q) := by
  unfold fpA
  simp only [map_add, map_mul, map_div₀, map_pow, map_ofNat, fp_conj_j, fp_conj_pochInf,
    fp_conj_Jprod]

open scoped ComplexConjugate in
/-- **Step 6** of row 7.5.8: `κ = J₁` (all ingredients have real coefficients). -/
private lemma fp_step6 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) : fpKappa q = Jprod 1 q := by
  have hc0 : 0 < ‖conj q‖ := by rw [Complex.norm_conj]; exact hq0
  have hc1 : ‖conj q‖ < 1 := by rw [Complex.norm_conj]; exact hq1
  have e1 := fp_step5 hq0 hq1
  have e2 := congrArg conj (fp_step5 hc0 hc1)
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat, Complex.conj_I, fp_conj_Jprod,
    fp_conj_phi, fp_conj_psi, fp_conj_A, fp_conj_kappa, Complex.conj_conj] at e2
  have : (2 * I) * (Jprod 1 q - fpKappa q) = 0 := by linear_combination e1 - e2
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have := (mul_eq_zero.1 this).resolve_left h2I
  linear_combination -this

/-- `(-q; -q)_∞ = J₂³ / (J₁ J₄)`. -/
private lemma fp_negq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qPochhammerInf (-q) (-q) = Jprod 2 q ^ 3 / (Jprod 1 q * Jprod 4 q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hmq : ‖-q‖ < 1 := by rw [norm_neg]; exact hq1
  have heo := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := -q) hmq
  rw [show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring] at heo
  have hmn := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := q) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hmn
  have hb1 := ((b_eq_eta_quotient.1 q hq1).1)
  have hb2 := ((b_eq_eta_quotient.1 (q ^ 2) hq2).1)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hb2
  have h1 := fs_Jne hq0 hq1 1 le_rfl
  have h2 := fs_Jne hq0 hq1 2 (by omega)
  have h4 := fs_Jne hq0 hq1 4 (by omega)
  have hJ1 : qPochhammerInf q q = Jprod 1 q := by simp [Jprod]
  have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) = Jprod 2 q := rfl
  have hJ4 : qPochhammerInf (q ^ 4) (q ^ 4) = Jprod 4 q := rfl
  rw [hJ1, hJ2] at hb1
  rw [hJ2, hJ4] at hb2
  rw [hb1, hb2] at hmn
  rw [heo, hJ2]
  have hoddne : Jprod 1 q / Jprod 2 q ≠ 0 := div_ne_zero h1 h2
  have : qPochhammerInf (-q) (q ^ 2) = Jprod 2 q / Jprod 4 q / (Jprod 1 q / Jprod 2 q) := by
    rw [eq_div_iff hoddne]; linear_combination hmn
  rw [this]; field_simp

private lemma fp_phi_zero : thirdOrder .phi 0 = 1 := by
  unfold thirdOrder
  rw [tsum_eq_single 0 (fun n hn => by
    simp only [MockTheta.ThirdOrder.thirdOrderTerm]
    rw [zero_pow (by positivity), zero_div])]
  simp [MockTheta.ThirdOrder.thirdOrderTerm, MockTheta.BaileyChain.qPochhammer]

/-- **Proposition 7.5.8** (`p6:prop:phiB`). For `‖q‖ < 1`,
`φ(q) + 2 ψ(q) = b(-q) = J₂⁷ / (J₁³ J₄³)`. -/
theorem watson_phi_psi {q : ℂ} (hq : ‖q‖ < 1) :
    thirdOrder .phi q + 2 * thirdOrder .psi q = b (-q) ∧
    b (-q) = Jprod 2 q ^ 7 / (Jprod 1 q ^ 3 * Jprod 4 q ^ 3) := by
  rcases eq_or_ne q 0 with rfl | hq0'
  · rw [neg_zero, fp_phi_zero, fs_psi_zero]
    simp [b, Jprod]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq0'
  have h1 := fs_Jne hq0 hq 1 le_rfl
  have h2 := fs_Jne hq0 hq 2 (by omega)
  have h3 := fs_Jne hq0 hq 3 (by omega)
  have h4 := fs_Jne hq0 hq 4 (by omega)
  have h6 := fs_Jne hq0 hq 6 (by omega)
  have h12 := fs_Jne hq0 hq 12 (by omega)
  have hb : b (-q) = Jprod 2 q ^ 7 / (Jprod 1 q ^ 3 * Jprod 4 q ^ 3) := by
    unfold b
    rw [fp_negq hq0 hq, show (-q) ^ 2 = q ^ 2 by ring]
    have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) = Jprod 2 q := rfl
    rw [hJ2]; field_simp
  refine ⟨?_, hb⟩
  rw [hb]
  have s5 := fp_step5 hq0 hq
  rw [fp_step6 hq0 hq, sub_self, mul_zero, add_zero] at s5
  have tv := theta_values_q12 hq0 hq
  simp only at tv
  have hc := tv.2.2.2.2.1
  have hT3 := (MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12 hq).2.2.1
  have hφψ : thirdOrder .phi q + 2 * thirdOrder .psi q = fpA q / Jprod 1 q := by
    rw [eq_div_iff h1, mul_comm, s5]
  rw [hφψ]
  unfold fpA
  rw [hc]
  have hN : qPochhammerInf (q ^ 12) (q ^ 12) = Jprod 12 q := rfl
  rw [hN]
  linear_combination (norm := skip) hT3 / Jprod 1 q
  field_simp
  ring

/-- **Corollary 7.5.9** (`p6:cor:Phipsi`). Watson's relations between `φ`, `ψ`, `f`, and `b`:
for `‖q‖ < 1`,
(i) `φ(q) - 2 ψ(q) = f(-q)`;
(ii) `φ(q) = ½(f(-q) + b(-q))` and `ψ(q) = ¼(b(-q) - f(-q))`;
(iii) `2 φ(-q) - f(q) = f(q) + 4 ψ(-q) = b(q)`. -/
theorem watson_phi_psi_f {q : ℂ} (hq : ‖q‖ < 1) :
    (thirdOrder .phi q - 2 * thirdOrder .psi q = thirdOrder .f (-q)) ∧
    (thirdOrder .phi q = (1 / 2 : ℂ) * (thirdOrder .f (-q) + b (-q)) ∧
     thirdOrder .psi q = (1 / 4 : ℂ) * (b (-q) - thirdOrder .f (-q))) ∧
    (2 * thirdOrder .phi (-q) - thirdOrder .f q = b q ∧
     thirdOrder .f q + 4 * thirdOrder .psi (-q) = b q) := by
  have hmq : ‖-q‖ < 1 := by rw [norm_neg]; exact hq
  have a1 := (watson_f_psi hq).1
  have a2 := (watson_f_psi hmq).1
  have b1 := (watson_phi_psi hq).1
  have b2 := (watson_phi_psi hmq).1
  rw [neg_neg] at a2 b2
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, a1⟩⟩
  · linear_combination b1 - a2
  · linear_combination b1 / 2 + (b1 - a2) / 2
  · linear_combination a2 / 4
  · linear_combination 2 * b2 - a1

/-! #### Helpers for row 7.5.10 -/

/-- `j(-i x, x²) = j(x⁴, x⁸)` (Step 1 of row 7.5.10, with `x = p³`, `x² = q³`). -/
private lemma fn_j_mix {x : ℂ} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
    j (-I * x) (x ^ 2) = j (x ^ 4) (x ^ 8) := by
  have hx : x ≠ 0 := norm_pos_iff.1 hx0
  have hP : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx1 two_ne_zero
  have hP2 : ‖x ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx1 (by norm_num)
  unfold MockTheta.MockThetaConjectures.Hickerson.j
  rw [show x ^ 2 / (-I * x) = I * x by field_simp; rw [I_sq],
    show x ^ 8 / x ^ 4 = x ^ 4 by field_simp]
  -- `(-ix; x²)(ix; x²) = (-x²; x⁴)`
  have h1 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := I * x) hP
  rw [show (I * x) ^ 2 = -(x ^ 2) by ring_nf; rw [I_sq]; ring, show (x ^ 2) ^ 2 = x ^ 4 by ring,
    show -(I * x) = -I * x by ring] at h1
  -- `(x²; x²) = (x²; x⁴)(x⁴; x⁴)` and `(x²;x⁴)(-x²;x⁴) = (x⁴; x⁸)`
  have h2 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := x ^ 2) (p := x ^ 2) hP
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring, show x ^ 2 * x ^ 2 = x ^ 4 by ring] at h2
  have h3 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_even_odd (a := x ^ 4) (p := x ^ 4) hP2
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring, show x ^ 4 * x ^ 4 = x ^ 8 by ring] at h3
  have h4 := MockTheta.MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg (a := x ^ 2) hP2
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring, show (x ^ 4) ^ 2 = x ^ 8 by ring] at h4
  -- assemble
  calc qPochhammerInf (-I * x) (x ^ 2) * qPochhammerInf (I * x) (x ^ 2) * qPochhammerInf (x ^ 2) (x ^ 2)
      = (qPochhammerInf (I * x) (x ^ 2) * qPochhammerInf (-I * x) (x ^ 2)) *
          (qPochhammerInf (x ^ 2) (x ^ 4) * qPochhammerInf (x ^ 4) (x ^ 4)) := by rw [h2]; ring
    _ = qPochhammerInf (-(x ^ 2)) (x ^ 4) * qPochhammerInf (x ^ 2) (x ^ 4) *
          qPochhammerInf (x ^ 4) (x ^ 4) := by rw [h1]; ring
    _ = qPochhammerInf (x ^ 4) (x ^ 8) * qPochhammerInf (x ^ 4) (x ^ 8) *
          qPochhammerInf (x ^ 8) (x ^ 8) := by
          linear_combination (qPochhammerInf (x ^ 4) (x ^ 4)) * h4 + qPochhammerInf (x ^ 4) (x ^ 8) * h3

/-- `p = e(τ/2)` with `p² = q`, `0 < ‖p‖ < 1`. -/
private lemma fn_p {q τ : ℂ} (hτ : 0 < τ.im) (hτq : cexp (2 * π * I * τ) = q) :
    cexp (π * I * τ) ^ 2 = q ∧ 0 < ‖cexp (π * I * τ)‖ ∧ ‖cexp (π * I * τ)‖ < 1 := by
  refine ⟨?_, by rw [Complex.norm_exp]; exact Real.exp_pos _, ?_⟩
  · rw [← hτq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · rw [Complex.norm_exp]
    have : (π * I * τ).re = -(π * τ.im) := by simp [mul_re]
    rw [this]
    calc Real.exp (-(π * τ.im)) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      _ = 1 := Real.exp_zero

/-- **Step 1** of row 7.5.10: `J₁ ν = T₀ + i p T₁ - q T₂`, `T_k = L(-i p³, q^k; q³)`,
`T₀ = J₃³ / j(q⁶, q¹²)`. -/
private lemma fn_step1 {q τ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hτ : 0 < τ.im)
    (hτq : cexp (2 * π * I * τ) = q) :
    let p := cexp (π * I * τ)
    Jprod 1 q * thirdOrder .nu q = lerchL (-I * p ^ 3) 1 (q ^ 3) + I * p * lerchL (-I * p ^ 3) q (q ^ 3) -
      q * lerchL (-I * p ^ 3) (q ^ 2) (q ^ 3) ∧
    lerchL (-I * p ^ 3) 1 (q ^ 3) = Jprod 3 q ^ 3 / j (q ^ 6) (q ^ 12) := by
  intro p
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hp2, hp0, hp1⟩ := fn_p hτ hτq
  have hpne : p ≠ 0 := norm_pos_iff.1 hp0
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  have hq3 : q ^ 3 = p ^ 6 := by rw [← hp2]; ring
  have hnp : ∀ m : ℤ, -I * p ^ 3 ≠ (q ^ 3) ^ m := by
    rw [hq3]
    exact fs_np' (k := 6) hp0 hp1 (by simp : ‖(-I : ℂ)‖ = 1) (e := 3) (by simp [p])
      (fun m h => by omega)
  have hν := (MockTheta.ThirdOrder.thirdOrder_g3_forms hτ).2.2.2.2.2.1
  rw [hτq] at hν
  have hζ : cexp (2 * π * I * (1 / 4 + τ / 2)) = I * p := by
    rw [show 2 * π * I * (1 / 4 + τ / 2) = ((π / 2 : ℝ) : ℂ) * I + π * I * τ by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp [p]
  have hζ3 : (I * p) ^ 3 = -I * p ^ 3 := by ring_nf; rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
  have hw : ∀ n : ℤ, cexp (2 * π * I * (1 / 4 + τ / 2)) ^ 3 ≠ (cexp (2 * π * I * τ) ^ 3) ^ n := by
    rw [hζ, hτq, hζ3]; exact hnp
  have hcs := (MockTheta.ThirdOrder.g3_cube_split hτ hw).2
  rw [hζ, hτq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch, hζ3, pow_zero, pow_zero, pow_one, pow_one,
    show (I * p) ^ 2 = -q by rw [mul_pow, I_sq, hp2]; ring] at hcs
  have hJ1 : qPochhammerInf q q = Jprod 1 q := by simp [Jprod]
  rw [hJ1] at hcs
  refine ⟨?_, ?_⟩
  · rw [show thirdOrder .nu q = MockTheta.ThirdOrder.g3 (I * cexp (π * I * τ)) q from hν]
    simp only [p] at hcs ⊢
    linear_combination hcs
  · have hE4 := (lerchL_elementary hP0 hP1 (a := -I * p ^ 3) (b := 1)
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (pow_ne_zero _ hpne)) one_ne_zero hnp).2.2
    have hx0 : 0 < ‖p ^ 3‖ := by rw [norm_pow]; exact pow_pos hp0 3
    have hx1 : ‖p ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hp0.le hp1 (by norm_num)
    have hj := fn_j_mix hx0 hx1
    rw [show (p ^ 3) ^ 2 = q ^ 3 by rw [← hp2]; ring, show (p ^ 3) ^ 4 = q ^ 6 by rw [← hp2]; ring,
      show (p ^ 3) ^ 8 = q ^ 12 by rw [← hp2]; ring] at hj
    rw [hE4, hj]
    rfl

private lemma fn_j16 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    j (q ^ 16) (q ^ 12) = -(q ^ 4)⁻¹ * j (q ^ 4) (q ^ 12) ∧
    j (-(q ^ 9)) (q ^ 12) = j (-(q ^ 3)) (q ^ 12) ∧
    j (q ^ 6)⁻¹ (q ^ 12) = -(q ^ 6)⁻¹ * j (q ^ 6) (q ^ 12) := by
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have hjb := MockTheta.MockThetaConjectures.Hickerson.j_basic hR0 hR1
  refine ⟨?_, ?_, ?_⟩
  · have := (hjb.2.2.1 (x := q ^ 4) (pow_ne_zero _ hq)).1
    rw [show q ^ 12 * q ^ 4 = q ^ 16 by ring] at this; exact this
  · have := hjb.2.1 (x := -(q ^ 3)) (neg_ne_zero.2 (pow_ne_zero _ hq))
    rw [show q ^ 12 / -(q ^ 3) = -(q ^ 9) by field_simp] at this; exact this
  · have := (hjb.2.2.1 (x := q ^ 6) (pow_ne_zero _ hq)).2.2
    rw [show q ^ 6 / q ^ 12 = (q ^ 6)⁻¹ by field_simp] at this
    rw [this]

/-- **Steps 2–6** of row 7.5.10 (before evaluating the theta quotients):
`J₁ (ν + q ω(q²)) = T₀ + ρ`, with all Lerch sums cancelled. -/
private lemma fn_main {q τ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hτ : 0 < τ.im)
    (hτq : cexp (2 * π * I * τ) = q) :
    let R := q ^ 12
    let u := j (-q) R; let w := j (-(q ^ 5)) R; let v := j (-(q ^ 3)) R; let t := j (q ^ 2) R
    let J4 := j (q ^ 4) R; let s := j (q ^ 6) R; let N := qPochhammerInf R R ^ 3
    Jprod 1 q * (thirdOrder .nu q + q * thirdOrder .omega (q ^ 2)) =
      Jprod 3 q ^ 3 / s - 2 * N * s * t / (u * v ^ 2) + (w - q * u) * N * s * t / (u * v ^ 2 * w) +
        q * (w - q * u) / J4 * (N / s) * (q * u / w + 1 + w / (q * u)) := by
  intro R u w v t J4 s N
  have hq : q ≠ 0 := norm_pos_iff.1 hq0
  obtain ⟨hp2, hp0, hp1⟩ := fn_p hτ hτq
  set p := cexp (π * I * τ) with hpdef
  have hpne : p ≠ 0 := norm_pos_iff.1 hp0
  obtain ⟨s1, hT0⟩ := fn_step1 hq0 hq1 hτ hτq
  obtain ⟨hP0, hP1⟩ := fs_norm_pow_lt hq0 hq1 3 (by norm_num)
  obtain ⟨hR0, hR1⟩ := fs_norm_pow_lt hq0 hq1 12 (by norm_num)
  have npR : ∀ (x c : ℂ) (e : ℤ), x = c * q ^ e → ‖c‖ = 1 → (∀ m : ℤ, e = 12 * m → c ≠ 1) →
      ∀ m : ℤ, x ≠ (q ^ 12) ^ m := fun x c e hx hc he =>
    fs_np' (k := 12) hq0 hq1 hc hx (fun m h => he m (by exact_mod_cast h))
  have z1 : ‖(1 : ℂ)‖ = 1 := by simp
  have zm : ‖(-1 : ℂ)‖ = 1 := by simp
  have nz : ∀ k : ℕ, -(q ^ k) ≠ 0 := fun k => neg_ne_zero.2 (pow_ne_zero _ hq)
  have e_mqi := npR (-(q⁻¹)) (-1) (-1) (by simp [zpow_neg]) zm (fun m h => by omega)
  have e_mq := npR (-q) (-1) 1 (by simp) zm (fun m h => by omega)
  have e_mq3 := npR (-(q ^ 3)) (-1) 3 (by simp) zm (fun m h => by omega)
  have e_mq5 := npR (-(q ^ 5)) (-1) 5 (by simp) zm (fun m h => by omega)
  have e_mq7 := npR (-(q ^ 7)) (-1) 7 (by simp) zm (fun m h => by omega)
  have e_mq9 := npR (-(q ^ 9)) (-1) 9 (by simp) zm (fun m h => by omega)
  have e_mq11 := npR (-(q ^ 11)) (-1) 11 (by simp) zm (fun m h => by omega)
  have e_mq13 := npR (-(q ^ 13)) (-1) 13 (by simp) zm (fun m h => by omega)
  have e_q2i := npR (q ^ 2)⁻¹ 1 (-2) (by simp [zpow_neg]) z1 (fun m h => by omega)
  have e_q4 := npR (q ^ 4) 1 4 (by simp) z1 (fun m h => by omega)
  have e_q6 := npR (q ^ 6) 1 6 (by simp) z1 (fun m h => by omega)
  have e_q8 := npR (q ^ 8) 1 8 (by simp) z1 (fun m h => by omega)
  obtain ⟨jm1, jq2i, jq8, jq10, -, jq14, jm11⟩ := fs_jR hq0 hq1
  obtain ⟨-, -, -, j7, -, j13, -⟩ := fp_jR hq0 hq1
  obtain ⟨j16, j9, j6i⟩ := fn_j16 hq0 hq1
  -- the dissections
  have hq3 : q ^ 3 = p ^ 6 := by rw [← hp2]; ring
  have ha : ∀ m : ℤ, -I * p ^ 3 ≠ (q ^ 3) ^ m ∧ -I * p ^ 3 ≠ -((q ^ 3) ^ m) := by
    intro m; rw [hq3]
    have h1 := fs_np' (k := 6) hp0 hp1 (x := -I * p ^ 3) (c := -I) (e := 3)
      (by simp : ‖(-I : ℂ)‖ = 1) (by simp) (fun m h => by omega) m
    have h2 := fs_np' (k := 6) hp0 hp1 (x := I * p ^ 3) (c := I) (e := 3)
      (by simp : ‖(I : ℂ)‖ = 1) (by simp) (fun m h => by omega) m
    exact ⟨h1, fun h => h2 (by rw [show I * p ^ 3 = -(-I * p ^ 3) by ring, h, neg_neg])⟩
  have ha0 : -I * p ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (pow_ne_zero _ hpne)
  have hD1 := lerchL_dissect2 hP0 hP1 (a := -I * p ^ 3) (b := q) ha0 hq ha
  have hD2 := lerchL_dissect2 hP0 hP1 (a := -I * p ^ 3) (b := q ^ 2) ha0 (pow_ne_zero _ hq) ha
  simp only at hD1 hD2
  have ha2 : (-I * p ^ 3) ^ 2 = -(q ^ 3) := by rw [mul_pow, neg_sq, I_sq, ← hp2]; ring
  rw [show (-I * p ^ 3) ^ 2 * (q ^ 3) ^ 2 = -(q ^ 9) by rw [ha2]; ring, ha2,
    show -q ^ 2 / q ^ 3 = -(q⁻¹) by field_simp, show -q ^ 2 * q ^ 3 = -(q ^ 5) by ring,
    show -q ^ 2 * (q ^ 3) ^ 3 = -(q ^ 11) by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at hD1
  rw [show (-I * p ^ 3) ^ 2 * (q ^ 3) ^ 2 = -(q ^ 9) by rw [ha2]; ring, ha2,
    show -(q ^ 2) ^ 2 / q ^ 3 = -q by field_simp, show -(q ^ 2) ^ 2 * q ^ 3 = -(q ^ 7) by ring,
    show -(q ^ 2) ^ 2 * (q ^ 3) ^ 3 = -(q ^ 13) by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at hD2
  -- `Z_k` by (C)
  have z5 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 9)) (B := -(q ^ 5)) (ζ := (q ^ 6)⁻¹) (nz 9)
    (nz 5) (inv_ne_zero (pow_ne_zero _ hq)) e_mq9 e_mq5
    (by rw [show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 5) * (q ^ 6)⁻¹ = -(q⁻¹) by field_simp]; exact e_mqi)
  rw [show -(q ^ 9) * -(q ^ 5) * (q ^ 6)⁻¹ = q ^ 8 by field_simp, show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 5) * (q ^ 6)⁻¹ = -(q⁻¹) by field_simp, j9, j6i, jm1, jq8] at z5
  have z11 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 9)) (B := -(q ^ 11)) (ζ := (q ^ 6)⁻¹) (nz 9)
    (nz 11) (inv_ne_zero (pow_ne_zero _ hq)) e_mq9 e_mq11
    (by rw [show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 11) * (q ^ 6)⁻¹ = -(q ^ 5) by field_simp]; exact e_mq5)
  rw [show -(q ^ 9) * -(q ^ 11) * (q ^ 6)⁻¹ = q ^ 14 by field_simp, show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 11) * (q ^ 6)⁻¹ = -(q ^ 5) by field_simp, j9, j6i, jm11, jq14] at z11
  have z7 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 9)) (B := -(q ^ 7)) (ζ := (q ^ 6)⁻¹) (nz 9)
    (nz 7) (inv_ne_zero (pow_ne_zero _ hq)) e_mq9 e_mq7
    (by rw [show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 7) * (q ^ 6)⁻¹ = -q by field_simp]; exact e_mq)
  rw [show -(q ^ 9) * -(q ^ 7) * (q ^ 6)⁻¹ = q ^ 10 by field_simp, show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 7) * (q ^ 6)⁻¹ = -q by field_simp, j9, j6i, j7, jq10] at z7
  have z13 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 9)) (B := -(q ^ 13)) (ζ := (q ^ 6)⁻¹) (nz 9)
    (nz 13) (inv_ne_zero (pow_ne_zero _ hq)) e_mq9 e_mq13
    (by rw [show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp]; exact e_mq3)
    (by rw [show -(q ^ 13) * (q ^ 6)⁻¹ = -(q ^ 7) by field_simp]; exact e_mq7)
  rw [show -(q ^ 9) * -(q ^ 13) * (q ^ 6)⁻¹ = q ^ 16 by field_simp, show -(q ^ 9) * (q ^ 6)⁻¹ = -(q ^ 3) by field_simp,
    show -(q ^ 13) * (q ^ 6)⁻¹ = -(q ^ 7) by field_simp, j9, j6i, j13, j7, j16] at z13
  -- reflections (R) for `Y₅`, `Y₋₁`
  have r5 := (lerchL_shift_reflection hR0 hR1).2 (A := -(q ^ 3)) (B := -(q ^ 5)) (nz 3) (nz 5) e_mq3 e_mq5
    (by rw [show (-(q ^ 3)) ^ 2 / -(q ^ 5) = -q by field_simp]; exact e_mq)
  rw [show (-(q ^ 3)) ^ 2 / -(q ^ 5) = -q by field_simp, show -(q ^ 3) / -(q ^ 5) = (q ^ 2)⁻¹ by field_simp,
    show (-(q ^ 3)) ^ 2 = q ^ 6 by ring, jq2i] at r5
  have rm1 := (lerchL_shift_reflection hR0 hR1).2 (A := -(q ^ 3)) (B := -(q⁻¹)) (nz 3)
    (neg_ne_zero.2 (inv_ne_zero hq)) e_mq3 e_mqi
    (by rw [show (-(q ^ 3)) ^ 2 / -(q⁻¹) = -(q ^ 7) by field_simp]; exact e_mq7)
  rw [show (-(q ^ 3)) ^ 2 / -(q⁻¹) = -(q ^ 7) by field_simp, show -(q ^ 3) / -(q⁻¹) = q ^ 4 by field_simp,
    show (-(q ^ 3)) ^ 2 = q ^ 6 by ring, jm1, j7] at rm1
  -- `ω(q²)`
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hq2 : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    rw [show 2 * π * I * (2 * τ) = (2 : ℕ) * (2 * π * I * τ) by push_cast; ring, Complex.exp_nat_mul, hτq]
  have hω := (MockTheta.ThirdOrder.thirdOrder_g3_forms h2τ).2.2.2.2.1
  rw [hq2, show (q ^ 2) ^ 2 = q ^ 4 by ring] at hω
  have h4τ : 0 < (4 * τ).im := by simp; linarith
  have hq4 : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
    rw [show 2 * π * I * (4 * τ) = (4 : ℕ) * (2 * π * I * τ) by push_cast; ring, Complex.exp_nat_mul, hτq]
  have hw6 : ∀ n : ℤ, cexp (2 * π * I * (2 * τ)) ^ 3 ≠ (cexp (2 * π * I * (4 * τ)) ^ 3) ^ n := by
    rw [hq2, hq4, show (q ^ 2) ^ 3 = q ^ 6 by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring]; exact e_q6
  have hcs := (MockTheta.ThirdOrder.g3_cube_split h4τ hw6).2
  rw [hq2, hq4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    fs_cube_lerch, fs_cube_lerch, fs_cube_lerch] at hcs
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show (q ^ 4) ^ 3 = q ^ 12 by ring,
    show (q ^ 4) ^ 1 = q ^ 4 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring, pow_zero, pow_zero, pow_one,
    show (q ^ 2) ^ 2 = q ^ 4 by ring] at hcs
  have hJ4' : qPochhammerInf (q ^ 4) (q ^ 4) = Jprod 4 q := rfl
  rw [hJ4'] at hcs
  have hE4 := (lerchL_elementary hR0 hR1 (a := q ^ 6) (b := 1) (pow_ne_zero _ hq) one_ne_zero e_q6).2.2
  have c9 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 3)) (B := -q) (ζ := -(q ^ 3)) (nz 3)
    (neg_ne_zero.2 hq) (nz 3) e_mq3 e_mq
    (by rw [show -(q ^ 3) * -(q ^ 3) = q ^ 6 by ring]; exact e_q6)
    (by rw [show -q * -(q ^ 3) = q ^ 4 by ring]; exact e_q4)
  rw [show -(q ^ 3) * -q * -(q ^ 3) = -(q ^ 7) by ring, show -(q ^ 3) * -(q ^ 3) = q ^ 6 by ring,
    show -q * -(q ^ 3) = q ^ 4 by ring, j7] at c9
  have c10 := (lerchL_shift_reflection hR0 hR1).1 (A := -(q ^ 3)) (B := -(q ^ 5)) (ζ := -(q ^ 3)) (nz 3)
    (nz 5) (nz 3) e_mq3 e_mq5
    (by rw [show -(q ^ 3) * -(q ^ 3) = q ^ 6 by ring]; exact e_q6)
    (by rw [show -(q ^ 5) * -(q ^ 3) = q ^ 8 by ring]; exact e_q8)
  rw [show -(q ^ 3) * -(q ^ 5) * -(q ^ 3) = -(q ^ 11) by ring, show -(q ^ 3) * -(q ^ 3) = q ^ 6 by ring,
    show -(q ^ 5) * -(q ^ 3) = q ^ 8 by ring, jq8, jm11] at c10
  -- non-vanishing
  have jne : ∀ x : ℂ, x ≠ 0 → (∀ m : ℤ, x ≠ (q ^ 12) ^ m) → j x (q ^ 12) ≠ 0 :=
    fun x hx h => fs_j_ne hR0 hR1 hx h
  have hu : j (-q) (q ^ 12) ≠ 0 := jne _ (neg_ne_zero.2 hq) e_mq
  have hw' : j (-(q ^ 5)) (q ^ 12) ≠ 0 := jne _ (nz 5) e_mq5
  have hv : j (-(q ^ 3)) (q ^ 12) ≠ 0 := jne _ (nz 3) e_mq3
  have ht : j (q ^ 2) (q ^ 12) ≠ 0 := jne _ (pow_ne_zero _ hq)
    (npR (q ^ 2) 1 2 (by simp) z1 (fun m h => by omega))
  have h4 : j (q ^ 4) (q ^ 12) ≠ 0 := jne _ (pow_ne_zero _ hq) e_q4
  have hs : j (q ^ 6) (q ^ 12) ≠ 0 := jne _ (pow_ne_zero _ hq) e_q6
  have hJ1 := fs_Jne hq0 hq1 1 le_rfl
  have hJ4 := fs_Jne hq0 hq1 4 (by omega)
  have tv := theta_values_q12 hq0 hq1
  simp only at tv
  obtain ⟨-, -, -, hJ4R, -, -, hwqu, -⟩ := tv
  -- express `ν` and `ω(q²)`
  have hν : thirdOrder .nu q = (lerchL (-I * p ^ 3) 1 (q ^ 3) + I * p * lerchL (-I * p ^ 3) q (q ^ 3) -
      q * lerchL (-I * p ^ 3) (q ^ 2) (q ^ 3)) / Jprod 1 q := by
    rw [eq_div_iff hJ1, mul_comm, s1]
  have hωq : thirdOrder .omega (q ^ 2) = (lerchL (q ^ 6) 1 (q ^ 12) + q ^ 2 * lerchL (q ^ 6) (q ^ 4) (q ^ 12) +
      q ^ 4 * lerchL (q ^ 6) (q ^ 8) (q ^ 12)) / Jprod 4 q := by
    rw [eq_div_iff hJ4, mul_comm, hω, hcs, one_mul]
  have hL4 : lerchL (q ^ 6) (q ^ 4) (q ^ 12) = (lerchL (-(q ^ 3)) (-q) (q ^ 12) -
      qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 * j (-(q ^ 5)) (q ^ 12) * j (-(q ^ 3)) (q ^ 12) /
        (j (-(q ^ 3)) (q ^ 12) * j (q ^ 6) (q ^ 12) * j (q ^ 4) (q ^ 12))) *
      (j (q ^ 4) (q ^ 12) / (-(q ^ 3) * j (-q) (q ^ 12))) := by
    rw [c9]; field_simp; ring
  have hL8 : lerchL (q ^ 6) (q ^ 8) (q ^ 12) = (lerchL (-(q ^ 3)) (-(q ^ 5)) (q ^ 12) -
      qPochhammerInf (q ^ 12) (q ^ 12) ^ 3 * j (-q) (q ^ 12) * j (-(q ^ 3)) (q ^ 12) /
        (j (-(q ^ 3)) (q ^ 12) * j (q ^ 6) (q ^ 12) * j (q ^ 4) (q ^ 12))) *
      (j (q ^ 4) (q ^ 12) / (-(q ^ 3) * j (-(q ^ 5)) (q ^ 12))) := by
    rw [c10]; field_simp; ring
  have hJ1w : j (-(q ^ 5)) (q ^ 12) - q * j (-q) (q ^ 12) ≠ 0 := by rw [hwqu]; exact hJ1
  rw [hν, hωq, hL4, hL8, hE4, hT0, hD1, hD2, z5, z11, z7, z13, r5, rm1]
  rw [← hJ4R, ← hwqu]
  simp only [u, w, v, t, J4, s, N, R]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  subst hp2
  ring_nf at hu hw' hv ht h4 hs hJ1w hJ4 hpne ⊢
  field_simp
  ring_nf
  simp only [I_sq, hI3, hI4]
  ring

private lemma fn_nu_zero : thirdOrder .nu 0 = 1 := by
  unfold thirdOrder
  rw [tsum_eq_single 0 (fun n hn => by
    simp only [MockTheta.ThirdOrder.thirdOrderTerm]
    rw [zero_pow (by positivity), zero_div])]
  simp [MockTheta.ThirdOrder.thirdOrderTerm, MockTheta.BaileyChain.qPochhammer]

/-- **Proposition 7.5.10** (`p6:prop:nuW`). For `‖q‖ < 1`,
`ν(q) + q ω(q²) = J₄³ / J₂²`. -/
theorem watson_nu_omega {q : ℂ} (hq : ‖q‖ < 1) :
    thirdOrder .nu q + q * thirdOrder .omega (q ^ 2) = Jprod 4 q ^ 3 / Jprod 2 q ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq0'
  · rw [fn_nu_zero]; simp [Jprod]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq0'
  obtain ⟨τ, hτ, hτq⟩ := fs_tau hq0 hq
  have hm := fn_main hq0 hq hτ hτq
  simp only at hm
  have tv := theta_values_q12 hq0 hq
  simp only at tv
  obtain ⟨hv, hs, ht, hJ4R, -, -, hwqu, -, -, hw, hqu⟩ := tv
  have h1 := fs_Jne hq0 hq 1 le_rfl
  have h2 := fs_Jne hq0 hq 2 (by omega)
  have h3 := fs_Jne hq0 hq 3 (by omega)
  have h4 := fs_Jne hq0 hq 4 (by omega)
  have h6 := fs_Jne hq0 hq 6 (by omega)
  have h12 := fs_Jne hq0 hq 12 (by omega)
  -- `Θ4` at `-q`
  have hmq0 : 0 < ‖-q‖ := by rw [norm_neg]; exact hq0
  have hmq1 : ‖-q‖ < 1 := by rw [norm_neg]; exact hq
  have T4 := (MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12 hmq1).2.2.2
  have hn1 : Jprod 1 (-q) = Jprod 2 q ^ 3 / (Jprod 1 q * Jprod 4 q) := by
    unfold Jprod; rw [pow_one, fp_negq hq0 hq]; rfl
  have hq3 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq (by norm_num)
  have hn3 : Jprod 3 (-q) = Jprod 6 q ^ 3 / (Jprod 3 q * Jprod 12 q) := by
    unfold Jprod
    rw [show (-q) ^ 3 = -(q ^ 3) by ring, fp_negq hq3 hq31]
    simp only [Jprod, ← pow_mul, pow_one]
  have hev : ∀ k : ℕ, Even k → Jprod k (-q) = Jprod k q := fun k hk => by
    unfold Jprod; rw [hk.neg_pow]
  rw [hn1, hn3, hev 2 (by decide), hev 4 (by decide), hev 6 (by decide), hev 12 (by decide)] at T4
  -- the main identity, evaluated
  have hu : j (-q) (q ^ 12) = (Jprod 2 q * Jprod 3 q ^ 2 - Jprod 1 q ^ 2 * Jprod 6 q) /
      (2 * Jprod 1 q * Jprod 6 q) / q := by
    rw [eq_div_iff hq0', mul_comm, hqu]
  have hN : qPochhammerInf (q ^ 12) (q ^ 12) = Jprod 12 q := rfl
  rw [hwqu, hw, hu, hv, hs, ht, hJ4R, hN] at hm
  rw [eq_div_iff (pow_ne_zero 2 h2)]
  have hsum : thirdOrder .nu q + q * thirdOrder .omega (q ^ 2) =
      (Jprod 1 q * (thirdOrder .nu q + q * thirdOrder .omega (q ^ 2))) / Jprod 1 q := by
    field_simp
  rw [hsum, hm]
  have hα : Jprod 2 q * Jprod 3 q ^ 2 - Jprod 1 q ^ 2 * Jprod 6 q ≠ 0 := by
    intro h
    have : j (-q) (q ^ 12) = 0 := by rw [hu, h]; simp
    have hne := fs_j_ne (fs_norm_pow_lt hq0 hq 12 (by norm_num)).1 (fs_norm_pow_lt hq0 hq 12 (by norm_num)).2
      (neg_ne_zero.2 hq0') (fs_np' (k := 12) hq0 hq (x := -q) (c := -1) (e := 1) (by simp) (by simp)
        (fun m h => by omega))
    exact hne this
  have hαγ : Jprod 1 q ^ 2 * Jprod 6 q + Jprod 2 q * Jprod 3 q ^ 2 ≠ 0 := by
    intro h
    have hw0 : j (-(q ^ 5)) (q ^ 12) = 0 := by rw [hw, h]; simp
    have hne := fs_j_ne (fs_norm_pow_lt hq0 hq 12 (by norm_num)).1 (fs_norm_pow_lt hq0 hq 12 (by norm_num)).2
      (neg_ne_zero.2 (pow_ne_zero 5 hq0')) (fs_np' (k := 12) hq0 hq (x := -(q ^ 5)) (c := -1) (e := 5)
        (by simp) (by simp) (fun m h => by omega))
    exact hne hw0
  have hγα : Jprod 2 q * Jprod 3 q ^ 2 + Jprod 1 q ^ 2 * Jprod 6 q ≠ 0 := by rwa [add_comm]
  set α := Jprod 1 q ^ 2 * Jprod 6 q with hαdef
  set γ := Jprod 2 q * Jprod 3 q ^ 2 with hγdef
  linear_combination (norm := skip) (-(Jprod 3 q * Jprod 12 q ^ 2 / (Jprod 6 q ^ 5))) * T4
  field_simp
  rw [hαdef, hγdef]
  ring

/-- `η(kτ) = e(kτ/24) (q^k; q^k)_∞` (row 7.5.11). -/
private lemma fe_eta (k : ℕ) (τ : ℂ) :
    LerchSums.eta (k * τ) = ee (k * τ / 24) * Jprod k (ee τ) := by
  have hc : cexp (2 * π * I * (k * τ)) = ee τ ^ k := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; ring
  unfold LerchSums.eta
  rw [hc]
  have h1 : cexp (2 * π * I * (k * τ) / 24) = ee (k * τ / 24) := by unfold ee; congr 1; ring
  have h2 : ∏' n : ℕ, (1 - (ee τ ^ k) ^ (n + 1)) = Jprod k (ee τ) := by
    unfold Jprod qPochhammerInf; exact tprod_congr fun n => by ring
  rw [h1, h2]

/-- **Corollary 7.5.11** (`p6:cor:nuexp`). For `τ ∈ ℍ`, `q = e(τ)`,
`q^{1/3} ν(q) = E_ν(τ) - q^{4/3} ω(q²)` with `E_ν(τ) = η(4τ)³ η(2τ)^{-2} = q^{1/3} J₄³ / J₂²`. -/
theorem watson_nu_exponent (τ : ℍ) :
    let q : ℂ := ee (τ : ℂ)
    E_nu τ = ee ((1 / 3 : ℂ) * (τ : ℂ)) * (Jprod 4 q ^ 3 / Jprod 2 q ^ 2) ∧
    ee ((1 / 3 : ℂ) * (τ : ℂ)) * thirdOrder .nu q =
      E_nu τ - ee ((4 / 3 : ℂ) * (τ : ℂ)) * thirdOrder .omega (q ^ 2) := by
  intro q
  have hq1 : ‖q‖ < 1 := by
    simp only [q, ee]; rw [Complex.norm_exp]
    have : (2 * π * I * (τ : ℂ)).re = -(2 * π * τ.im) := by simp [mul_re]
    rw [this]
    calc Real.exp (-(2 * π * τ.im)) < Real.exp 0 := Real.exp_lt_exp.2 (by
          have := τ.im_pos; nlinarith [Real.pi_pos])
      _ = 1 := Real.exp_zero
  have hq0 : 0 < ‖q‖ := by simp only [q, ee]; rw [Complex.norm_exp]; exact Real.exp_pos _
  have h2 := fs_Jne hq0 hq1 2 (by omega)
  have hE : E_nu τ = ee ((1 / 3 : ℂ) * (τ : ℂ)) * (Jprod 4 q ^ 3 / Jprod 2 q ^ 2) := by
    unfold E_nu
    have e4 := fe_eta 4 (τ : ℂ)
    have e2 := fe_eta 2 (τ : ℂ)
    push_cast at e4 e2
    rw [e4, e2, zpow_neg, zpow_ofNat]
    have hee : ∀ a b : ℂ, ee a * ee b = ee (a + b) := fun a b => by
      unfold ee; rw [← Complex.exp_add]; ring_nf
    have he2 : ee (2 * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have key : ee (4 * (τ : ℂ) / 24) ^ 3 = ee ((1 / 3 : ℂ) * (τ : ℂ)) * ee (2 * (τ : ℂ) / 24) ^ 2 := by
      rw [show ee (4 * (τ : ℂ) / 24) ^ 3 = ee (4 * (τ : ℂ) / 24 * 3) by
          unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        show ee (2 * (τ : ℂ) / 24) ^ 2 = ee (2 * (τ : ℂ) / 24 * 2) by
          unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, hee]
      congr 1; ring
    rw [mul_pow, mul_pow, key]
    have h2' : Jprod 2 (ee (τ : ℂ)) ≠ 0 := h2
    simp only [q]
    unfold ee at h2' ⊢
    field_simp
  refine ⟨hE, ?_⟩
  have hW := watson_nu_omega hq1
  have hq : q = ee (τ : ℂ) := rfl
  have hee : ee ((1 / 3 : ℂ) * (τ : ℂ)) * q = ee ((4 / 3 : ℂ) * (τ : ℂ)) := by
    rw [hq]; unfold ee; rw [← Complex.exp_add]; ring_nf
  rw [hE, ← hee]
  linear_combination ee ((1 / 3 : ℂ) * (τ : ℂ)) * hW

/-! ### Bridges between `MockTheta.ThirdOrder.thirdOrder` and `MockTheta.SeventeenFunctions.ThirdLocal` -/

theorem thirdOrder_f_eq_thirdF : thirdOrder .f = ThirdLocal.thirdF := rfl

theorem thirdOrder_phi_eq_thirdPhi : thirdOrder .phi = ThirdLocal.thirdPhi := rfl

theorem thirdOrder_psi_eq_thirdPsi : thirdOrder .psi = ThirdLocal.thirdPsi := rfl

theorem thirdOrder_omega_eq_thirdOmega : thirdOrder .omega = ThirdLocal.thirdOmega := by
  funext q
  unfold thirdOrder MockTheta.ThirdOrder.thirdOrderTerm ThirdLocal.thirdOmega
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [show 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n by ring]

theorem thirdOrder_nu_eq_thirdNu : thirdOrder .nu = ThirdLocal.thirdNu := by
  funext q
  unfold thirdOrder MockTheta.ThirdOrder.thirdOrderTerm ThirdLocal.thirdNu
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [show n * (n + 1) = n ^ 2 + n by ring]

theorem thirdOrder_chi_eq_thirdChi {q : ℂ} (hq : ‖q‖ < 1) :
    thirdOrder .chi q = ThirdLocal.thirdChi q := by
  unfold thirdOrder MockTheta.ThirdOrder.thirdOrderTerm ThirdLocal.thirdChi
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [mul_div_assoc]
  congr 1
  induction n with
  | zero => simp [MockTheta.BaileyChain.qPochhammer]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ← ih,
      MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
      mul_div_mul_comm, mul_comm]
    congr 1
    set z : ℂ := q ^ (n + 1)
    have hz_lt : ‖z ^ 3‖ < 1 := by
      rw [norm_pow, norm_pow]
      exact pow_lt_one₀ (pow_nonneg (norm_nonneg q) _)
        (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)) (by norm_num)
    have hden : 1 + z ^ 3 ≠ 0 := by
      intro h0
      have : z ^ 3 = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hz_lt
      exact lt_irrefl 1 hz_lt
    have hfac : 1 + z ^ 3 = (1 + z) * (1 - z + z ^ 2) := by ring
    have h1 : 1 - (-q) * q ^ n = 1 + z := by simp only [z, pow_succ']; ring
    have h2 : 1 - (-q ^ 3) * (q ^ 3) ^ n = 1 + z ^ 3 := by
      simp only [z]
      rw [← pow_mul, ← pow_mul, show (n + 1) * 3 = 3 + 3 * n by ring, pow_add]
      ring
    have h3 : 1 - q ^ (n + 1) + q ^ (2 * (n + 1)) = 1 - z + z ^ 2 := by
      simp only [z, pow_mul, mul_comm 2 (n + 1)]
    rw [h1, h2, h3]
    have hne1 : 1 + z ≠ 0 := fun h ↦ hden (by rw [hfac, h, zero_mul])
    have hne2 : 1 - z + z ^ 2 ≠ 0 := fun h ↦ hden (by rw [hfac, h, mul_zero])
    rw [hfac]
    field_simp [hne1, hne2]

theorem thirdOrder_rho_eq_thirdRho {q : ℂ} (hq : ‖q‖ < 1) :
    thirdOrder .rho q = ThirdLocal.thirdRho q := by
  unfold thirdOrder MockTheta.ThirdOrder.thirdOrderTerm ThirdLocal.thirdRho
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [show 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n by ring, mul_div_assoc]
  congr 1
  suffices ∀ m : ℕ,
      MockTheta.BaileyChain.qPochhammer q (q ^ 2) m / MockTheta.BaileyChain.qPochhammer (q ^ 3) (q ^ 6) m =
        ∏ r ∈ Finset.range m, (1 + q ^ (2 * r + 1) + q ^ (4 * r + 2))⁻¹ from this (n + 1)
  intro m
  induction m with
  | zero => simp [MockTheta.BaileyChain.qPochhammer]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih,
      MockTheta.BaileyChain.qPochhammer_succ_right, MockTheta.BaileyChain.qPochhammer_succ_right,
      mul_div_mul_comm]
    congr 1
    set z : ℂ := q ^ (2 * m + 1)
    have hz_lt : ‖z ^ 3‖ < 1 := by
      rw [norm_pow, norm_pow]
      exact pow_lt_one₀ (pow_nonneg (norm_nonneg q) _)
        (pow_lt_one₀ (norm_nonneg q) hq (by omega)) (by norm_num)
    have hden : 1 - z ^ 3 ≠ 0 := by
      intro h0
      have : z ^ 3 = 1 := by linear_combination -h0
      rw [this, norm_one] at hz_lt
      exact lt_irrefl 1 hz_lt
    have hfac : 1 - z ^ 3 = (1 - z) * (1 + z + z ^ 2) := by ring
    have h1 : 1 - q * (q ^ 2) ^ m = 1 - z := by
      simp only [z]; rw [← pow_mul, pow_add, pow_one]; ring
    have h2 : 1 - q ^ 3 * (q ^ 6) ^ m = 1 - z ^ 3 := by
      simp only [z]
      rw [← pow_mul, ← pow_mul, show (2 * m + 1) * 3 = 3 + 6 * m by ring, pow_add]
    have h3 : 1 + q ^ (2 * m + 1) + q ^ (4 * m + 2) = 1 + z + z ^ 2 := by
      simp only [z]; rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring]
    rw [h1, h2, h3]
    have hne1 : 1 - z ≠ 0 := fun h ↦ hden (by rw [hfac, h, zero_mul])
    have hne2 : 1 + z + z ^ 2 ≠ 0 := fun h ↦ hden (by rw [hfac, h, mul_zero])
    rw [hfac]
    field_simp [hne1, hne2]

end MockTheta.SeventeenFunctions
