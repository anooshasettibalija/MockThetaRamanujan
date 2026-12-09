import Mathlib
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Rab
import MockTheta.ThirdOrder.Appell
import MockTheta.SeventhOrder.Vector
import MockTheta.FifthOrder.Completion
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.WatsonLerch
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Defs
import MockTheta.ThirdSeventhVectors.Duality

/-!
# The remaining functions and all seventeen on principal congruence subgroups

Chapter 12 of the TeX: The Third and Seventh Order Vectors Are Congruence-Modular.
TeX sections: §12.6 `χ` and `ρ` from `f` and `ω`; §12.7 `φ` and `ψ` from `f(-q)`; §12.8
Watson's `ν` from `ω(q²)`; §12.9 The harmonic Maass form setting, what is claimed, and what is not.

Proves that eta quotients of weight `1/2` have the theta multiplier `ν_θ` (`p14:lem:etaquot`);
`χ, ρ` on `Γ(1296)`; translation by `1/2` and `φ, ψ` on `Γ(864)`; dilation by `2` and Watson's `ν`
on `Γ(864)`; all ten fifth order functions on `Γ(108000)` / `Γ(216000)`; and all seventeen
functions on `Γ(K_M)` and on the dilated levels `Γ₁(K²)`.

## Main declarations
* `MockTheta.ThirdSeventhVectors.Theta.etaQuotient_principal` — eta quotients (`p14:lem:etaquot`).
* `MockTheta.ThirdSeventhVectors.Third.chi_rho_principal` — `χ, ρ` (`p14:thm:chirho`).
* `MockTheta.ThirdSeventhVectors.Third.halfShift_principal`, `phi_psi_principal` — `φ, ψ` (`p14:thm:phipsi`).
* `MockTheta.ThirdSeventhVectors.Third.dilate2_principal`, `nu_principal` — `ν` (`p14:thm:nu`).
* `MockTheta.ThirdSeventhVectors.Fifth.functions_principal` — the ten fifth order functions (`p14:cor:fifthtau2`).
* `MockTheta.ThirdSeventhVectors.allSeventeen_principal`, `allSeventeen_gamma1` — all seventeen
  (`p14:cor:allseventeen`, `p14:cor:level14`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `12.6.1`, `12.6.2`,
`12.7.1`, `12.7.2`, `12.8.1`, `12.8.3`, `12.9.1`, `12.9.3`, `12.9.4`.
-/

open Complex Real Matrix
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventhOrder (F7 H7 G7)
open MockTheta.FifthOrder.Fifth (F51 F52 H51 H52 G51 G52)
open MockTheta.SeventeenFunctions (SeventeenFn)
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1 chi0 chi1)
open MockTheta.SeventeenFunctions.ThirdLocal (thirdF thirdPhi thirdPsi thirdChi thirdOmega thirdNu thirdRho)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP)

namespace MockTheta.ThirdSeventhVectors.Theta

/-! ### Row 12.6.1: Eta quotients of weight `1/2` (`p14:lem:etaquot`) -/

private lemma thetaChar_sixth_half_eq_eta (σ : ℂ) (hσ : 0 < σ.im) :
    MockTheta.FifthOrderVector.Theta.thetaChar (1 / 6) (1 / 2) (3 * σ) = ee (1 / 12) * LerchSums.eta σ := by
  rw [← (MockTheta.ThirdOrder.pentagonal.2 σ hσ).tsum_eq]
  unfold MockTheta.FifthOrderVector.Theta.thetaChar
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hneg1 : (-1 : ℂ) ^ n = cexp ((n : ℂ) * (π * I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hneg1, ee, ee, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Lemma 12.6.1** (`p14:lem:etaquot`). For `m₁, …, m_k > 0`, `e₁, …, e_k ∈ ℤ` with `∑ e_i = 1`,
`E(τ) = ∏_i η(m_i τ)^{e_i}` satisfies `E(γ • τ) = ν_θ(γ) √(c τ + d) E(τ)` for all
`γ ∈ Γ(72 · lcm_i(3 m_i))`. -/
theorem etaQuotient_principal {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (e : Fin k → ℤ) (he : ∑ i, e i = 1)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (72 * Finset.univ.lcm (fun i ↦ 3 * m i)))
    (τ : ℍ) :
    let E : ℍ → ℂ := fun w ↦ ∏ i : Fin k, (LerchSums.eta ((m i : ℂ) * (w : ℂ))) ^ (e i)
    E (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * E τ := by
  intro E
  have hfactor : ∀ (i : Fin k) (w : ℍ),
      MockTheta.FifthOrderVector.Theta.thetaChar (((1 : ℤ) : ℝ) / (6 : ℕ))
        ((((3 : ℤ) : ℝ) / (6 : ℕ) : ℝ) : ℂ) (((3 * m i : ℕ) : ℂ) * (w : ℂ)) =
        ee (1 / 12) * LerchSums.eta ((m i : ℂ) * (w : ℂ)) := by
    intro i w
    have h1 : (((1 : ℤ) : ℝ) / (6 : ℕ)) = (1 / 6 : ℝ) := by norm_num
    have h2 : ((((3 : ℤ) : ℝ) / (6 : ℕ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have h3 : (((3 * m i : ℕ) : ℂ) * (w : ℂ)) = 3 * ((m i : ℂ) * (w : ℂ)) := by push_cast; ring
    have him : 0 < ((m i : ℂ) * (w : ℂ)).im := by
      have hm' : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
      simpa [Complex.mul_im] using mul_pos hm' w.im_pos
    rw [h1, h2, h3, thetaChar_sixth_half_eq_eta _ him]
  let tm : MockTheta.FifthOrderVector.Theta.ThetaMonomial :=
    { N := 6
      hN_pos := by norm_num
      hN_even := ⟨3, by norm_num⟩
      k := k
      M := fun i ↦ 3 * m i
      hM_pos := fun i ↦ by have := hm i; omega
      e := e
      he_sum := he
      a := fun _ ↦ 1
      b := fun _ ↦ 3
      h_nonzero := fun i _ w ↦ by
        rw [hfactor i w]
        have him : 0 < ((m i : ℂ) * (w : ℂ)).im := by
          have hm' : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
          simpa [Complex.mul_im] using mul_pos hm' w.im_pos
        exact mul_ne_zero (Complex.exp_ne_zero _) (LerchSums.eta_ne_zero _ him) }
  have hc_ne : ee (1 / 12) ≠ 0 := Complex.exp_ne_zero _
  have hprod_zpow : ∀ s : Finset (Fin k),
      ∏ i ∈ s, ee (1 / 12) ^ (e i) = ee (1 / 12) ^ (∑ i ∈ s, e i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc_ne]
  have heval : ∀ w : ℍ, tm.eval w = ee (1 / 12) * E w := fun w ↦ by
    unfold MockTheta.FifthOrderVector.Theta.ThetaMonomial.eval
    dsimp only [tm, E]
    have hprod : (∏ i : Fin k,
        (MockTheta.FifthOrderVector.Theta.thetaChar (((1 : ℤ) : ℝ) / (6 : ℕ))
          ((((3 : ℤ) : ℝ) / (6 : ℕ) : ℝ) : ℂ) (((3 * m i : ℕ) : ℂ) * (w : ℂ))) ^ (e i)) =
        ∏ i : Fin k, (ee (1 / 12) ^ (e i) * (LerchSums.eta ((m i : ℂ) * (w : ℂ))) ^ (e i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hfactor i w, mul_zpow]
    rw [hprod, Finset.prod_mul_distrib, hprod_zpow, he, zpow_one]
  have hγ' : γ ∈ CongruenceSubgroup.Gamma (2 * tm.N ^ 2 * tm.scaleLcm) := by
    simpa [tm, MockTheta.FifthOrderVector.Theta.ThetaMonomial.scaleLcm] using hγ
  have hmp := MockTheta.FifthOrderVector.Theta.monomial_principal tm hγ' τ
  rw [heval (γ • τ), heval τ] at hmp
  apply mul_left_cancel₀ hc_ne
  linear_combination hmp

end MockTheta.ThirdSeventhVectors.Theta

namespace MockTheta.ThirdSeventhVectors.Third

/-! ### Row 12.6.2: `χ` and `ρ` on `Γ(1296)` (`p14:thm:chirho`) -/

/-- **Theorem 12.6.2** (`p14:thm:chirho`). Given completions `H₁` of `q^{-1/24} f(q)` on `Γ(216)`
and `ĥ_ω` of `q^{2/3} ω(q)` on `Γ(432)`, the combinations `ĥ_χ = ¼ H₁ + ¾ E_χ` and
`ĥ_ρ = 3/2 E_ρ - ½ ĥ_ω` have holomorphic parts `q^{-1/24} χ(q)` and `q^{2/3} ρ(q)` and satisfy
`ĥ | γ = ν_θ(γ) ĥ` for all `γ ∈ Γ(1296)`. -/
private lemma gamma_dvd_mem {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) : γ ∈ CongruenceSubgroup.Gamma M := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  have hcast : ∀ x : ℤ, (x : ZMod N) = 0 → (x : ZMod M) = 0 := fun x hx ↦ by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
    exact dvd_trans (Int.ofNat_dvd.mpr hMN) hx
  refine ⟨?_, hcast _ hγ.2.1, hcast _ hγ.2.2.1, ?_⟩
  · have h0 : ((γ 0 0 - 1 : ℤ) : ZMod N) = 0 := by push_cast; rw [hγ.1, sub_self]
    have h1 := hcast _ h0; push_cast at h1; exact sub_eq_zero.mp h1
  · have h0 : ((γ 1 1 - 1 : ℤ) : ZMod N) = 0 := by push_cast; rw [hγ.2.2.2, sub_self]
    have h1 := hcast _ h0; push_cast at h1; exact sub_eq_zero.mp h1

private lemma eta_mul_eq_ee_Jprod (k : ℕ) (τ : ℂ) :
    LerchSums.eta ((k : ℂ) * τ) = ee ((k : ℂ) * τ / 24) * MockTheta.MockThetaConjectures.Hickerson.Jprod k (ee τ) := by
  have hc : cexp (2 * π * I * ((k : ℂ) * τ)) = ee τ ^ k := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; ring
  unfold LerchSums.eta
  rw [hc]
  have h1 : cexp (2 * π * I * ((k : ℂ) * τ) / 24) = ee ((k : ℂ) * τ / 24) := by
    unfold ee; congr 1; ring
  have h2 : ∏' n : ℕ, (1 - (ee τ ^ k) ^ (n + 1)) = MockTheta.MockThetaConjectures.Hickerson.Jprod k (ee τ) := by
    unfold MockTheta.MockThetaConjectures.Hickerson.Jprod MockTheta.BaileyChain.qPochhammerInf
    exact tprod_congr fun n ↦ by ring
  rw [h1, h2]

private lemma norm_ee_lt_one (τ : ℍ) : ‖ee (τ : ℂ)‖ < 1 := by
  unfold ee
  rw [Complex.norm_exp]
  have hre : (2 * π * I * (τ : ℂ)).re = -(2 * π * τ.im) := by
    simp [Complex.mul_re]
  rw [hre]
  calc Real.exp (-(2 * π * τ.im)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (by have := τ.im_pos; nlinarith [Real.pi_pos])
    _ = 1 := Real.exp_zero

private lemma etaQuotient_slash {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (e : Fin k → ℤ) (he : ∑ i, e i = 1)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (72 * Finset.univ.lcm (fun i ↦ 3 * m i)))
    (τ : ℍ) :
    slashHalf (fun w : ℍ ↦ ∏ i : Fin k, (LerchSums.eta ((m i : ℂ) * (w : ℂ))) ^ (e i)) γ τ =
      nuTheta γ * ∏ i : Fin k, (LerchSums.eta ((m i : ℂ) * (τ : ℂ))) ^ (e i) := by
  have h := MockTheta.ThirdSeventhVectors.Theta.etaQuotient_principal m hm e he hγ τ
  have hsb : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  unfold slashHalf
  dsimp only at h ⊢
  rw [h]
  field_simp [hsb]

theorem chi_rho_principal (H1 nonhol1 hOmega nonholOmega : ℍ → ℂ)
    (hH1_split : ∀ τ : ℍ, H1 τ = ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdF (ee (τ : ℂ)) + nonhol1 τ)
    (hH1_law : ∀ γ ∈ CongruenceSubgroup.Gamma 216, ∀ τ : ℍ, slashHalf H1 γ τ = nuTheta γ * H1 τ)
    (hOm_split : ∀ τ : ℍ,
      hOmega τ = ee ((2 / 3 : ℂ) * (τ : ℂ)) * thirdOmega (ee (τ : ℂ)) + nonholOmega τ)
    (hOm_law : ∀ γ ∈ CongruenceSubgroup.Gamma 432, ∀ τ : ℍ,
      slashHalf hOmega γ τ = nuTheta γ * hOmega τ) :
    let hChi : ℍ → ℂ := fun τ ↦ (1 / 4 : ℂ) * H1 τ + (3 / 4 : ℂ) * E_chi τ
    let hRho : ℍ → ℂ := fun τ ↦ (3 / 2 : ℂ) * E_rho τ - (1 / 2 : ℂ) * hOmega τ
    (∀ τ : ℍ, hChi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdChi (ee (τ : ℂ)) + (1 / 4 : ℂ) * nonhol1 τ) ∧
    (∀ τ : ℍ, hRho τ =
      ee ((2 / 3 : ℂ) * (τ : ℂ)) * thirdRho (ee (τ : ℂ)) - (1 / 2 : ℂ) * nonholOmega τ) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 1296, ∀ τ : ℍ,
      slashHalf hChi γ τ = nuTheta γ * hChi τ ∧
      slashHalf hRho γ τ = nuTheta γ * hRho τ := by
  intro hChi hRho
  have hEchi_eq : ∀ τ : ℍ, E_chi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) *
        (MockTheta.MockThetaConjectures.Hickerson.Jprod 3 (ee (τ : ℂ)) ^ 4 /
          (MockTheta.MockThetaConjectures.Hickerson.Jprod 1 (ee (τ : ℂ)) *
            MockTheta.MockThetaConjectures.Hickerson.Jprod 6 (ee (τ : ℂ)) ^ 2)) := by
    intro τ
    unfold E_chi
    have e1 := eta_mul_eq_ee_Jprod 1 (τ : ℂ)
    have e3 := eta_mul_eq_ee_Jprod 3 (τ : ℂ)
    have e6 := eta_mul_eq_ee_Jprod 6 (τ : ℂ)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e3 e6
    rw [e1, e3, e6, mul_pow, mul_pow]
    have he1 : ee ((τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he6 : ee (6 * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have hexp : ee (3 * (τ : ℂ) / 24) ^ 4 / (ee ((τ : ℂ) / 24) * ee (6 * (τ : ℂ) / 24) ^ 2) =
        ee (-(1 / 24 : ℂ) * (τ : ℂ)) := by
      rw [div_eq_iff (mul_ne_zero he1 (pow_ne_zero 2 he6))]
      unfold ee
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hexp]
    ring
  have hErho_eq : ∀ τ : ℍ, E_rho τ =
      ee ((2 / 3 : ℂ) * (τ : ℂ)) *
        (MockTheta.MockThetaConjectures.Hickerson.Jprod 6 (ee (τ : ℂ)) ^ 4 /
          (MockTheta.MockThetaConjectures.Hickerson.Jprod 2 (ee (τ : ℂ)) *
            MockTheta.MockThetaConjectures.Hickerson.Jprod 3 (ee (τ : ℂ)) ^ 2)) := by
    intro τ
    unfold E_rho
    have e2 := eta_mul_eq_ee_Jprod 2 (τ : ℂ)
    have e3 := eta_mul_eq_ee_Jprod 3 (τ : ℂ)
    have e6 := eta_mul_eq_ee_Jprod 6 (τ : ℂ)
    simp only [Nat.cast_ofNat] at e2 e3 e6
    rw [e2, e3, e6, mul_pow, mul_pow]
    have he2 : ee (2 * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he3 : ee (3 * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have hexp : ee (6 * (τ : ℂ) / 24) ^ 4 / (ee (2 * (τ : ℂ) / 24) * ee (3 * (τ : ℂ) / 24) ^ 2) =
        ee ((2 / 3 : ℂ) * (τ : ℂ)) := by
      rw [div_eq_iff (mul_ne_zero he2 (pow_ne_zero 2 he3))]
      unfold ee
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hexp]
    ring
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun γ hγ τ ↦ ⟨?_, ?_⟩⟩
  · dsimp only [hChi]
    rw [hH1_split τ, hEchi_eq τ]
    have hw := (MockTheta.SeventeenFunctions.watson_relations_third (norm_ee_lt_one τ)).1
    linear_combination -(1 / 4 : ℂ) * ee (-(1 / 24 : ℂ) * (τ : ℂ)) * hw
  · dsimp only [hRho]
    rw [hOm_split τ, hErho_eq τ]
    have hw := (MockTheta.SeventeenFunctions.watson_relations_third (norm_ee_lt_one τ)).2
    linear_combination -(1 / 2 : ℂ) * ee ((2 / 3 : ℂ) * (τ : ℂ)) * hw
  · have hEchi_law : slashHalf E_chi γ τ = nuTheta γ * E_chi τ := by
      have hlcm : 72 * Finset.univ.lcm (fun i : Fin 3 ↦ 3 * (![3, 1, 6] i)) = 1296 := by decide
      have h := etaQuotient_slash ![3, 1, 6] (by intro i; fin_cases i <;> decide)
        ![4, -1, -2] (by decide) (hlcm.symm ▸ hγ) τ
      have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
          (LerchSums.eta (((![3, 1, 6] : Fin 3 → ℕ) i : ℂ) * (w : ℂ))) ^
            ((![4, -1, -2] : Fin 3 → ℤ) i)) = E_chi := by
        funext w
        unfold E_chi
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, Nat.cast_one, one_mul,
          zpow_ofNat, _root_.zpow_neg_one]
        rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]
        ring
      rw [hfun] at h
      rwa [congrFun hfun τ] at h
    have hH1 := hH1_law γ (gamma_dvd_mem ⟨6, by norm_num⟩ hγ) τ
    unfold slashHalf at hEchi_law hH1 ⊢
    dsimp only [hChi]
    linear_combination (1 / 4 : ℂ) * hH1 + (3 / 4 : ℂ) * hEchi_law
  · have hErho_law : slashHalf E_rho γ τ = nuTheta γ * E_rho τ := by
      have hlcm : 72 * Finset.univ.lcm (fun i : Fin 3 ↦ 3 * (![6, 2, 3] i)) = 1296 := by decide
      have h := etaQuotient_slash ![6, 2, 3] (by intro i; fin_cases i <;> decide)
        ![4, -1, -2] (by decide) (hlcm.symm ▸ hγ) τ
      have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
          (LerchSums.eta (((![6, 2, 3] : Fin 3 → ℕ) i : ℂ) * (w : ℂ))) ^
            ((![4, -1, -2] : Fin 3 → ℤ) i)) = E_rho := by
        funext w
        unfold E_rho
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, zpow_ofNat, _root_.zpow_neg_one]
        rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]
        ring
      rw [hfun] at h
      rwa [congrFun hfun τ] at h
    have hOm := hOm_law γ (gamma_dvd_mem ⟨3, by norm_num⟩ hγ) τ
    unfold slashHalf at hErho_law hOm ⊢
    dsimp only [hRho]
    linear_combination (3 / 2 : ℂ) * hErho_law - (1 / 2 : ℂ) * hOm

private lemma jacobiSym_two_eq_one_of_mod_eight {d : ℤ} (hd : d % 8 = 1) :
    jacobiSym 2 d.natAbs = 1 := by
  have hodd : Odd d.natAbs := by
    refine Nat.odd_iff.mpr ?_
    omega
  rw [(MockTheta.FifthOrderVector.Theta.jacobi_basic.2.2.2.2.2 d.natAbs hodd).2]
  have hmod8 : d.natAbs % 8 = 1 ∨ d.natAbs % 8 = 7 := by omega
  rcases hmod8 with h | h
  · obtain ⟨k, hk⟩ : ∃ k, d.natAbs = 8 * k + 1 := ⟨d.natAbs / 8, by omega⟩
    rw [hk]
    have hdiv : ((8 * k + 1) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + k) := by
      have h1 : (8 * k + 1) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + k)) := Nat.sub_eq_of_eq_add (by ring)
      omega
    rw [hdiv, pow_mul]; norm_num
  · obtain ⟨k, hk⟩ : ∃ k, d.natAbs = 8 * k + 7 := ⟨d.natAbs / 8, by omega⟩
    rw [hk]
    have hdiv : ((8 * k + 7) ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + 7 * k + 3) := by
      have h1 : (8 * k + 7) ^ 2 - 1 = 8 * (2 * (4 * k ^ 2 + 7 * k + 3)) :=
        Nat.sub_eq_of_eq_add (by ring)
      omega
    rw [hdiv, pow_mul]; norm_num

private lemma extJacobiSym_mul_two_pow {e : ℕ} {c0 d : ℤ} (hd : d % 8 = 1) :
    MockTheta.FifthOrderVector.Theta.extJacobiSym ((2 : ℤ) ^ e * c0) d =
      MockTheta.FifthOrderVector.Theta.extJacobiSym c0 d := by
  unfold MockTheta.FifthOrderVector.Theta.extJacobiSym
  have h2pow_pos : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
  have hsgn : ((2 : ℤ) ^ e * c0 < 0) ↔ (c0 < 0) := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hjac : jacobiSym ((2 : ℤ) ^ e * c0) d.natAbs = jacobiSym c0 d.natAbs := by
    rw [jacobiSym.mul_left]
    have h2e : jacobiSym ((2 : ℤ) ^ e) d.natAbs = 1 := by
      clear h2pow_pos hsgn
      induction e with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, jacobiSym.mul_left, ih, jacobiSym_two_eq_one_of_mod_eight hd, one_mul]
    rw [h2e, one_mul]
  simp only [hsgn, hjac]

/-! ### Row 12.7.1: Translation by `1/2` (`p14:lem:halfshift`) -/

/-- **Lemma 12.7.1** (`p14:lem:halfshift`). If `G | γ = ν_θ(γ) G` for all `γ ∈ Γ(216)`, then
`F(τ) = G(τ + 1/2)` satisfies `F | γ = ν_θ(γ) F` for all `γ ∈ Γ(864)`. -/
theorem halfShift_principal (G : ℍ → ℂ)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma 216, ∀ τ : ℍ, slashHalf G γ τ = nuTheta γ * G τ) :
    let F : ℍ → ℂ := fun τ ↦ G (addHalfUHP τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ, slashHalf F γ τ = nuTheta γ * F τ := by
  intro F γ hγ τ
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  have ha_dvd : (864 : ℤ) ∣ (γ 0 0 - 1) := by
    have h0 : ((γ 0 0 - 1 : ℤ) : ZMod 864) = 0 := by push_cast; rw [hmem.1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 864).mp h0
  have hb_dvd : (864 : ℤ) ∣ γ 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 864).mp hmem.2.1
  have hc_dvd : (864 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 864).mp hmem.2.2.1
  have hd_dvd : (864 : ℤ) ∣ (γ 1 1 - 1) := by
    have h0 : ((γ 1 1 - 1 : ℤ) : ZMod 864) = 0 := by push_cast; rw [hmem.2.2.2, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 864).mp h0
  obtain ⟨a', ha'⟩ := ha_dvd
  obtain ⟨b', hb'⟩ := hb_dvd
  obtain ⟨c', hc'⟩ := hc_dvd
  obtain ⟨d', hd'⟩ := hd_dvd
  have ha_eq : γ 0 0 = 1 + 864 * a' := by linarith
  have hd_eq : γ 1 1 = 1 + 864 * d' := by linarith
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0 + 432 * c', γ 0 1 + 432 * (d' - a') - 216 * c';
        γ 1 0, γ 1 1 - 432 * c'], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + 432 * c' * (hd_eq - ha_eq) +
        (216 * c' - 432 * (d' - a')) * hc'⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma 216 := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((γ 0 0 + 432 * c' : ℤ) : ZMod 216) = 1
      have h0 : (216 : ℤ) ∣ (γ 0 0 + 432 * c' - 1) := ⟨4 * a' + 2 * c', by linarith⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 216).mpr h0
      push_cast at hz ⊢; exact sub_eq_zero.mp hz
    · change ((γ 0 1 + 432 * (d' - a') - 216 * c' : ℤ) : ZMod 216) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨4 * b' + 2 * (d' - a') - c', by rw [hb']; ring⟩
    · change ((γ 1 0 : ℤ) : ZMod 216) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨4 * c', by rw [hc']; ring⟩
    · change ((γ 1 1 - 432 * c' : ℤ) : ZMod 216) = 1
      have h0 : (216 : ℤ) ∣ (γ 1 1 - 432 * c' - 1) := ⟨4 * d' - 2 * c', by linarith⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 216).mpr h0
      push_cast at hz ⊢; exact sub_eq_zero.mp hz
  have hdenom : (γ' 1 0 : ℂ) * (addHalfUHP τ : ℂ) + (γ' 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change (γ 1 0 : ℂ) * ((τ : ℂ) + 1 / 2) + ((γ 1 1 - 432 * c' : ℤ) : ℂ) = _
    have hcC : (γ 1 0 : ℂ) = 864 * (c' : ℂ) := by exact_mod_cast hc'
    push_cast; rw [hcC]; ring
  have hact : addHalfUHP (γ • τ) = γ' • addHalfUHP τ := by
    apply UpperHalfPlane.ext
    change ((γ • τ : ℍ) : ℂ) + 1 / 2 = ((γ' • addHalfUHP τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
    change ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) + 1 / 2 =
      (((γ 0 0 + 432 * c' : ℤ) : ℂ) * ((τ : ℂ) + 1 / 2) +
        ((γ 0 1 + 432 * (d' - a') - 216 * c' : ℤ) : ℂ)) /
        ((γ' 1 0 : ℂ) * (addHalfUHP τ : ℂ) + (γ' 1 1 : ℂ))
    rw [hdenom]
    have haC : (γ 0 0 : ℂ) = 1 + 864 * (a' : ℂ) := by exact_mod_cast ha_eq
    have hcC : (γ 1 0 : ℂ) = 864 * (c' : ℂ) := by exact_mod_cast hc'
    have hdC : (γ 1 1 : ℂ) = 1 + 864 * (d' : ℂ) := by exact_mod_cast hd_eq
    rw [eq_div_iff hden_ne, add_mul, div_mul_cancel₀ _ hden_ne]
    push_cast; rw [haC, hcC, hdC]; ring
  have hslash : slashHalf F γ τ = nuTheta γ' * F τ := by
    have h1 := hG γ' hγ'_mem (addHalfUHP τ)
    unfold slashHalf at h1 ⊢
    dsimp only [F]
    rw [hact, ← hdenom]
    exact h1
  rw [hslash]
  congr 1
  -- Show `nuTheta γ' = nuTheta γ`
  by_cases hc0 : γ 1 0 = 0
  · have hc'0 : c' = 0 := by omega
    unfold nuTheta
    have h10 : γ' 1 0 = γ 1 0 := rfl
    have h11 : γ' 1 1 = γ 1 1 := by change γ 1 1 - 432 * c' = γ 1 1; rw [hc'0]; ring
    rw [h10, h11]
  · set c : ℤ := γ 1 0
    set d : ℤ := γ 1 1
    set d1 : ℤ := γ' 1 1
    have hd1_eq : d1 = d - 432 * c' := rfl
    have hd_mod8 : d % 8 = 1 := by omega
    have hd1_mod8 : d1 % 8 = 1 := by omega
    have heps_d : MockTheta.FifthOrderVector.Theta.epsD d = 1 := by
      unfold MockTheta.FifthOrderVector.Theta.epsD; rw [if_pos (by omega)]
    have heps_d1 : MockTheta.FifthOrderVector.Theta.epsD d1 = 1 := by
      unfold MockTheta.FifthOrderVector.Theta.epsD; rw [if_pos (by omega)]
    -- Factor `c = 2^e * c0` with `c0` odd and `e ≥ 5`
    let e : ℕ := c.natAbs.factorization 2
    let c0_nat : ℕ := c.natAbs / 2 ^ e
    have h2e_dvd : 2 ^ e ∣ c.natAbs := Nat.ordProj_dvd c.natAbs 2
    have hcabs_eq : c.natAbs = 2 ^ e * c0_nat := (Nat.mul_div_cancel' h2e_dvd).symm
    have h32_dvd : 2 ^ 5 ∣ c.natAbs := by
      have : (32 : ℤ) ∣ c := ⟨27 * c', by linarith⟩
      exact Int.natCast_dvd.mp this
    have he5 : 5 ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (Int.natAbs_ne_zero.mpr hc0)).mp h32_dvd
    let c0 : ℤ := if 0 ≤ c then (c0_nat : ℤ) else -(c0_nat : ℤ)
    have hc_fac : c = (2 : ℤ) ^ e * c0 := by
      have habs : (c.natAbs : ℤ) = (2 : ℤ) ^ e * (c0_nat : ℤ) := by exact_mod_cast hcabs_eq
      by_cases hcp : 0 ≤ c
      · simp only [c0, if_pos hcp]
        rw [← Int.natAbs_of_nonneg hcp, habs]
      · simp only [c0, if_neg hcp]
        have hneg : (c.natAbs : ℤ) = -c := by omega
        linarith
    have hc0_ne : c0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc_fac
      exact hc0 hc_fac
    have h4c0_ne : 4 * c0 ≠ 0 := mul_ne_zero (by norm_num) hc0_ne
    have hodd_d : Odd d := ⟨432 * d', by linarith⟩
    have hodd_d1 : Odd d1 := ⟨432 * d' - 216 * c', by linarith⟩
    have hgcd_cd : Int.gcd c d = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      exact ⟨-γ 0 1, γ 0 0, by linarith⟩
    have hgcd_cd1 : Int.gcd c d1 = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      have hdet' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
        have h := γ'.2; rw [Matrix.det_fin_two] at h; exact h
      refine ⟨-γ' 0 1, γ' 0 0, ?_⟩
      change (-γ' 0 1) * γ' 1 0 + γ' 0 0 * γ' 1 1 = 1
      linarith
    have hgcd_4c0_d : Int.gcd (4 * c0) d = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      have hcd_cop : IsCoprime ((2 : ℤ) ^ e * c0) d :=
        hc_fac ▸ Int.isCoprime_iff_gcd_eq_one.mpr hgcd_cd
      have hc0_cop : IsCoprime c0 d := hcd_cop.of_mul_left_right
      have h2_cop : IsCoprime (2 : ℤ) d := ⟨-432 * d', 1, by linarith⟩
      simpa [show (4 : ℤ) = 2 * 2 by norm_num] using (h2_cop.mul_left h2_cop).mul_left hc0_cop
    have hgcd_4c0_d1 : Int.gcd (4 * c0) d1 = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      have hcd1_cop : IsCoprime ((2 : ℤ) ^ e * c0) d1 :=
        hc_fac ▸ Int.isCoprime_iff_gcd_eq_one.mpr hgcd_cd1
      have hc0_cop : IsCoprime c0 d1 := hcd1_cop.of_mul_left_right
      have h2_cop : IsCoprime (2 : ℤ) d1 := ⟨-(432 * d' - 216 * c'), 1, by linarith⟩
      simpa [show (4 : ℤ) = 2 * 2 by norm_num] using (h2_cop.mul_left h2_cop).mul_left hc0_cop
    have hcong : ((4 * c0).natAbs : ℤ) ∣ (d - d1) := by
      have hsub : d - d1 = 432 * c' := by linarith
      have h2sub : 2 * (d - d1) = c := by linarith
      have h2pow : (2 : ℤ) ^ e = 2 * (4 * (2 : ℤ) ^ (e - 3)) := by
        have : e = 3 + (e - 3) := by omega
        conv_lhs => rw [this]
        rw [pow_add]; ring
      have hd_sub_eq : d - d1 = (2 : ℤ) ^ (e - 3) * (4 * c0) := by
        have : 2 * (d - d1) = 2 * ((2 : ℤ) ^ (e - 3) * (4 * c0)) := by
          rw [h2sub, hc_fac, h2pow]; ring
        linarith
      have hdvd_4c0 : (4 * c0) ∣ (d - d1) := ⟨(2 : ℤ) ^ (e - 3), by linarith⟩
      exact Int.natAbs_dvd.mpr hdvd_4c0
    have hper := MockTheta.FifthOrderVector.Theta.nu_theta_periodic
      ⟨c0, rfl⟩ h4c0_ne hodd_d hodd_d1 hgcd_4c0_d hgcd_4c0_d1 hcong
    unfold nuTheta
    change (MockTheta.FifthOrderVector.Theta.epsD d1)⁻¹ *
        (MockTheta.FifthOrderVector.Theta.extJacobiSym c d1 : ℂ) =
      (MockTheta.FifthOrderVector.Theta.epsD d)⁻¹ *
        (MockTheta.FifthOrderVector.Theta.extJacobiSym c d : ℂ)
    rw [hc_fac, extJacobiSym_mul_two_pow hd1_mod8, extJacobiSym_mul_two_pow hd_mod8]
    have h4_d := extJacobiSym_mul_two_pow (e := 2) (c0 := c0) hd_mod8
    have h4_d1 := extJacobiSym_mul_two_pow (e := 2) (c0 := c0) hd1_mod8
    norm_num at h4_d h4_d1
    rw [← h4_d, ← h4_d1]
    exact hper.symm

/-! ### Row 12.7.2: `φ` and `ψ` on `Γ(864)` (`p14:thm:phipsi`) -/

/-- **Theorem 12.7.2** (`p14:thm:phipsi`). Given `H₁` of `q^{-1/24} f(q)` on `Γ(216)`, put
`F(τ) = H₁(τ + 1/2)`, `ĥ_φ = ½(e(1/48) F + E_b)`, `ĥ_ψ = ¼(E_b - e(1/48) F)`. Then their
holomorphic parts are `q^{-1/24} φ(q)` and `q^{-1/24} ψ(q)`, and `ĥ | γ = ν_θ(γ) ĥ` for all
`γ ∈ Γ(864)`. -/
theorem phi_psi_principal (H1 nonhol1 : ℍ → ℂ)
    (hH1_split : ∀ τ : ℍ, H1 τ = ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdF (ee (τ : ℂ)) + nonhol1 τ)
    (hH1_law : ∀ γ ∈ CongruenceSubgroup.Gamma 216, ∀ τ : ℍ, slashHalf H1 γ τ = nuTheta γ * H1 τ) :
    let F : ℍ → ℂ := fun τ ↦ H1 (addHalfUHP τ)
    let hPhi : ℍ → ℂ := fun τ ↦ (1 / 2 : ℂ) * (ee (1 / 48) * F τ + E_b τ)
    let hPsi : ℍ → ℂ := fun τ ↦ (1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * F τ)
    (∀ τ : ℍ, hPhi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdPhi (ee (τ : ℂ)) +
        (1 / 2 : ℂ) * ee (1 / 48) * nonhol1 (addHalfUHP τ)) ∧
    (∀ τ : ℍ, hPsi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdPsi (ee (τ : ℂ)) -
        (1 / 4 : ℂ) * ee (1 / 48) * nonhol1 (addHalfUHP τ)) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ,
      slashHalf hPhi γ τ = nuTheta γ * hPhi τ ∧
      slashHalf hPsi γ τ = nuTheta γ * hPsi τ := by
  intro F hPhi hPsi
  have hEb_eq : ∀ τ : ℍ,
      E_b τ = ee (-(1 / 24 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.b (-ee (τ : ℂ)) := by
    intro τ
    rw [(MockTheta.SeventeenFunctions.watson_phi_psi (norm_ee_lt_one τ)).2]
    unfold E_b
    have e1 := eta_mul_eq_ee_Jprod 1 (τ : ℂ)
    have e2 := eta_mul_eq_ee_Jprod 2 (τ : ℂ)
    have e4 := eta_mul_eq_ee_Jprod 4 (τ : ℂ)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e2 e4
    rw [e1, e2, e4, mul_pow, show (-3 : ℤ) = -(3 : ℕ) from rfl, _root_.zpow_neg, _root_.zpow_neg,
      zpow_natCast, zpow_natCast, mul_pow, mul_pow]
    have he1 : ee ((τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have he4 : ee (4 * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have hexp : ee (2 * (τ : ℂ) / 24) ^ 7 * (ee ((τ : ℂ) / 24) ^ 3)⁻¹ *
        (ee (4 * (τ : ℂ) / 24) ^ 3)⁻¹ = ee (-(1 / 24 : ℂ) * (τ : ℂ)) := by
      have hd : ee ((τ : ℂ) / 24) ^ 3 * ee (4 * (τ : ℂ) / 24) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 he1) (pow_ne_zero 3 he4)
      rw [show ee (2 * (τ : ℂ) / 24) ^ 7 * (ee ((τ : ℂ) / 24) ^ 3)⁻¹ *
          (ee (4 * (τ : ℂ) / 24) ^ 3)⁻¹ =
          ee (2 * (τ : ℂ) / 24) ^ 7 / (ee ((τ : ℂ) / 24) ^ 3 * ee (4 * (τ : ℂ) / 24) ^ 3) by ring,
        div_eq_iff hd]
      unfold ee
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hmul : ee (2 * (τ : ℂ) / 24) ^ 7 * MockTheta.MockThetaConjectures.Hickerson.Jprod 2 (ee (τ : ℂ)) ^ 7 *
        (ee ((τ : ℂ) / 24) ^ 3 * MockTheta.MockThetaConjectures.Hickerson.Jprod 1 (ee (τ : ℂ)) ^ 3)⁻¹ *
        (ee (4 * (τ : ℂ) / 24) ^ 3 * MockTheta.MockThetaConjectures.Hickerson.Jprod 4 (ee (τ : ℂ)) ^ 3)⁻¹ =
        (ee (2 * (τ : ℂ) / 24) ^ 7 * (ee ((τ : ℂ) / 24) ^ 3)⁻¹ *
          (ee (4 * (τ : ℂ) / 24) ^ 3)⁻¹) *
        (MockTheta.MockThetaConjectures.Hickerson.Jprod 2 (ee (τ : ℂ)) ^ 7 /
          (MockTheta.MockThetaConjectures.Hickerson.Jprod 1 (ee (τ : ℂ)) ^ 3 *
            MockTheta.MockThetaConjectures.Hickerson.Jprod 4 (ee (τ : ℂ)) ^ 3)) := by
      rw [mul_inv, mul_inv]; ring
    rw [hmul, hexp]
  have hF_split : ∀ τ : ℍ,
      ee (1 / 48) * F τ =
        ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdF (-ee (τ : ℂ)) +
          ee (1 / 48) * nonhol1 (addHalfUHP τ) := by
    intro τ
    dsimp only [F]
    rw [hH1_split (addHalfUHP τ)]
    have hee_half : ee ((addHalfUHP τ : ℍ) : ℂ) = -ee (τ : ℂ) := by
      change ee ((τ : ℂ) + 1 / 2) = -ee (τ : ℂ)
      unfold ee
      rw [mul_add, Complex.exp_add, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring,
        Complex.exp_pi_mul_I]
      ring
    have hee_pre : ee (1 / 48) * ee (-(1 / 24 : ℂ) * ((addHalfUHP τ : ℍ) : ℂ)) =
        ee (-(1 / 24 : ℂ) * (τ : ℂ)) := by
      change ee (1 / 48) * ee (-(1 / 24 : ℂ) * ((τ : ℂ) + 1 / 2)) = _
      unfold ee
      rw [← Complex.exp_add]
      congr 1; ring
    rw [hee_half, mul_add, ← mul_assoc, hee_pre]
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun γ hγ τ ↦ ⟨?_, ?_⟩⟩
  · dsimp only [hPhi]
    rw [hF_split τ, hEb_eq τ]
    have hw := (MockTheta.SeventeenFunctions.watson_phi_psi_f (norm_ee_lt_one τ)).2.1.1
    rw [MockTheta.SeventeenFunctions.thirdOrder_phi_eq_thirdPhi, MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at hw
    rw [hw]; ring
  · dsimp only [hPsi]
    rw [hF_split τ, hEb_eq τ]
    have hw := (MockTheta.SeventeenFunctions.watson_phi_psi_f (norm_ee_lt_one τ)).2.1.2
    rw [MockTheta.SeventeenFunctions.thirdOrder_psi_eq_thirdPsi, MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at hw
    rw [hw]; ring
  · have hF_law : slashHalf F γ τ = nuTheta γ * F τ := halfShift_principal H1 hH1_law γ hγ τ
    have hEb_law : slashHalf E_b γ τ = nuTheta γ * E_b τ := by
      have hlcm : 72 * Finset.univ.lcm (fun i : Fin 3 ↦ 3 * (![2, 1, 4] i)) = 864 := by decide
      have h := etaQuotient_slash ![2, 1, 4] (by intro i; fin_cases i <;> decide)
        ![7, -3, -3] (by decide) (hlcm.symm ▸ hγ) τ
      have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
          (LerchSums.eta (((![2, 1, 4] : Fin 3 → ℕ) i : ℂ) * (w : ℂ))) ^
            ((![7, -3, -3] : Fin 3 → ℤ) i)) = E_b := by
        funext w
        unfold E_b
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, Nat.cast_one, one_mul, zpow_ofNat]
      rw [hfun] at h
      rwa [congrFun hfun τ] at h
    unfold slashHalf at hF_law hEb_law ⊢
    dsimp only [hPhi]
    linear_combination (1 / 2 : ℂ) * ee (1 / 48) * hF_law + (1 / 2 : ℂ) * hEb_law
  · have hF_law : slashHalf F γ τ = nuTheta γ * F τ := halfShift_principal H1 hH1_law γ hγ τ
    have hEb_law : slashHalf E_b γ τ = nuTheta γ * E_b τ := by
      have hlcm : 72 * Finset.univ.lcm (fun i : Fin 3 ↦ 3 * (![2, 1, 4] i)) = 864 := by decide
      have h := etaQuotient_slash ![2, 1, 4] (by intro i; fin_cases i <;> decide)
        ![7, -3, -3] (by decide) (hlcm.symm ▸ hγ) τ
      have hfun : (fun w : ℍ ↦ ∏ i : Fin 3,
          (LerchSums.eta (((![2, 1, 4] : Fin 3 → ℕ) i : ℂ) * (w : ℂ))) ^
            ((![7, -3, -3] : Fin 3 → ℤ) i)) = E_b := by
        funext w
        unfold E_b
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, Nat.cast_one, one_mul, zpow_ofNat]
      rw [hfun] at h
      rwa [congrFun hfun τ] at h
    unfold slashHalf at hF_law hEb_law ⊢
    dsimp only [hPsi]
    linear_combination (1 / 4 : ℂ) * hEb_law - (1 / 4 : ℂ) * ee (1 / 48) * hF_law

/-! ### Row 12.8.1: Dilation by `2` (`p14:lem:dil2`) -/

/-- **Lemma 12.8.1** (`p14:lem:dil2`). If `4 ∣ L` (`L > 0`) and `G | γ = ν_θ(γ) G` for all
`γ ∈ Γ(L)`, then `F(τ) = G(2τ)` satisfies `F | γ = ν_θ(γ) F` for all `γ ∈ Γ(2L)`. -/
theorem dilate2_principal {L : ℕ} (hLpos : 0 < L) (hL4 : 4 ∣ L) (G : ℍ → ℂ)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma L, ∀ τ : ℍ, slashHalf G γ τ = nuTheta γ * G τ) :
    let F : ℍ → ℂ := fun τ ↦ G (scaleUHP 2 (by norm_num) τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma (2 * L), ∀ τ : ℍ, slashHalf F γ τ = nuTheta γ * F τ := by
  intro F γ hγ τ
  have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
  have ha_dvd : ((2 * L : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    have h0 : ((γ 0 0 - 1 : ℤ) : ZMod (2 * L)) = 0 := by push_cast; rw [hmem.1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp h0
  have hb_dvd : ((2 * L : ℕ) : ℤ) ∣ γ 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp hmem.2.1
  have hc_dvd : ((2 * L : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp hmem.2.2.1
  have hd_dvd : ((2 * L : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    have h0 : ((γ 1 1 - 1 : ℤ) : ZMod (2 * L)) = 0 := by push_cast; rw [hmem.2.2.2, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp h0
  obtain ⟨c', hc'⟩ := hc_dvd
  let c2 : ℤ := (L : ℤ) * c'
  have hc_eq : γ 1 0 = 2 * c2 := by simp only [c2]; rw [hc']; push_cast; ring
  let γ2 : SL(2, ℤ) :=
    ⟨!![γ 0 0, 2 * γ 0 1; c2, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
      rw [hc_eq] at hdet; linarith⟩
  have hL_dvd_2L : (L : ℤ) ∣ ((2 * L : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  have hγ2_mem : γ2 ∈ CongruenceSubgroup.Gamma L := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((γ 0 0 : ℤ) : ZMod L) = 1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) L).mpr (dvd_trans hL_dvd_2L ha_dvd)
      push_cast at hz; exact sub_eq_zero.mp hz
    · change ((2 * γ 0 1 : ℤ) : ZMod L) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_trans hL_dvd_2L hb_dvd) 2
    · change ((c2 : ℤ) : ZMod L) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨c', rfl⟩
    · change ((γ 1 1 : ℤ) : ZMod L) = 1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) L).mpr (dvd_trans hL_dvd_2L hd_dvd)
      push_cast at hz; exact sub_eq_zero.mp hz
  have hdenom : (γ2 1 0 : ℂ) * (scaleUHP 2 (by norm_num) τ : ℂ) + (γ2 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change (c2 : ℂ) * ((2 : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) = _
    have hcC : (γ 1 0 : ℂ) = 2 * (c2 : ℂ) := by exact_mod_cast hc_eq
    rw [hcC]; ring
  have hact : scaleUHP 2 (by norm_num) (γ • τ) = γ2 • scaleUHP 2 (by norm_num) τ := by
    apply UpperHalfPlane.ext
    change (2 : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ2 • scaleUHP 2 (by norm_num) τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
    change (2 : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 0 0 : ℂ) * ((2 : ℂ) * (τ : ℂ)) + ((2 * γ 0 1 : ℤ) : ℂ)) /
        ((γ2 1 0 : ℂ) * (scaleUHP 2 (by norm_num) τ : ℂ) + (γ2 1 1 : ℂ))
    rw [hdenom]
    field_simp [hden_ne]; push_cast; ring
  have hslash : slashHalf F γ τ = nuTheta γ2 * F τ := by
    have h1 := hG γ2 hγ2_mem (scaleUHP 2 (by norm_num) τ)
    unfold slashHalf at h1 ⊢
    dsimp only [F]
    rw [hact, ← hdenom]
    exact h1
  rw [hslash]
  congr 1
  -- Show `nuTheta γ2 = nuTheta γ`
  have hd_mod8 : (γ 1 1) % 8 = 1 := by
    obtain ⟨m, hm⟩ := hL4
    obtain ⟨k, hk⟩ := hd_dvd
    have : γ 1 1 - 1 = 8 * ((m : ℤ) * k) := by rw [hk, hm]; push_cast; ring
    omega
  unfold nuTheta
  change (MockTheta.FifthOrderVector.Theta.epsD (γ 1 1))⁻¹ *
      (MockTheta.FifthOrderVector.Theta.extJacobiSym c2 (γ 1 1) : ℂ) =
    (MockTheta.FifthOrderVector.Theta.epsD (γ 1 1))⁻¹ *
      (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
  have h2 := extJacobiSym_mul_two_pow (e := 1) (c0 := c2) hd_mod8
  rw [pow_one, ← hc_eq] at h2
  rw [h2]

/-! ### Row 12.8.3: Watson's `ν` on `Γ(864)` (`p14:thm:nu`) -/

/-- **Theorem 12.8.3** (`p14:thm:nu`). Given `ĥ_ω` of `q^{2/3} ω(q)` on `Γ(432)`,
`ĥ_ν(τ) = E_ν(τ) - ĥ_ω(2τ)` has holomorphic part `q^{1/3} ν(q)` and satisfies
`ĥ_ν | γ = ν_θ(γ) ĥ_ν` for all `γ ∈ Γ(864)`. -/
theorem nu_principal (hOmega nonholOmega : ℍ → ℂ)
    (hOm_split : ∀ τ : ℍ,
      hOmega τ = ee ((2 / 3 : ℂ) * (τ : ℂ)) * thirdOmega (ee (τ : ℂ)) + nonholOmega τ)
    (hOm_law : ∀ γ ∈ CongruenceSubgroup.Gamma 432, ∀ τ : ℍ,
      slashHalf hOmega γ τ = nuTheta γ * hOmega τ) :
    let hNu : ℍ → ℂ := fun τ ↦ E_nu τ - hOmega (scaleUHP 2 (by norm_num) τ)
    (∀ τ : ℍ, hNu τ =
      ee ((1 / 3 : ℂ) * (τ : ℂ)) * thirdNu (ee (τ : ℂ)) -
        nonholOmega (scaleUHP 2 (by norm_num) τ)) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ,
      slashHalf hNu γ τ = nuTheta γ * hNu τ := by
  intro hNu
  refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ ?_⟩
  · dsimp only [hNu]
    rw [hOm_split (scaleUHP 2 (by norm_num) τ)]
    have h2τ : ((scaleUHP 2 (by norm_num) τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
      change ((2 : ℕ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ); push_cast; ring
    rw [h2τ]
    have hee_sq : ee (2 * (τ : ℂ)) = ee (τ : ℂ) ^ 2 := by
      unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hee_43 : ee ((2 / 3 : ℂ) * (2 * (τ : ℂ))) = ee ((4 / 3 : ℂ) * (τ : ℂ)) := by
      unfold ee; congr 1; ring
    rw [hee_sq, hee_43]
    have hw := (MockTheta.SeventeenFunctions.watson_nu_exponent τ).2
    rw [MockTheta.SeventeenFunctions.thirdOrder_nu_eq_thirdNu, MockTheta.SeventeenFunctions.thirdOrder_omega_eq_thirdOmega] at hw
    linear_combination -hw
  · have hOm2 : slashHalf (fun w : ℍ ↦ hOmega (scaleUHP 2 (by norm_num) w)) γ τ =
        nuTheta γ * hOmega (scaleUHP 2 (by norm_num) τ) :=
      dilate2_principal (L := 432) (by norm_num) (by norm_num) hOmega hOm_law γ
        (show γ ∈ CongruenceSubgroup.Gamma (2 * 432) from hγ) τ
    have hEnu_law : slashHalf E_nu γ τ = nuTheta γ * E_nu τ := by
      have hlcm : 72 * Finset.univ.lcm (fun i : Fin 2 ↦ 3 * (![4, 2] i)) = 864 := by decide
      have h := etaQuotient_slash ![4, 2] (by intro i; fin_cases i <;> decide)
        ![3, -2] (by decide) (hlcm.symm ▸ hγ) τ
      have hfun : (fun w : ℍ ↦ ∏ i : Fin 2,
          (LerchSums.eta (((![4, 2] : Fin 2 → ℕ) i : ℂ) * (w : ℂ))) ^
            ((![3, -2] : Fin 2 → ℤ) i)) = E_nu := by
        funext w
        unfold E_nu
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Nat.cast_ofNat, zpow_ofNat]
      rw [hfun] at h
      rwa [congrFun hfun τ] at h
    unfold slashHalf at hOm2 hEnu_law ⊢
    dsimp only [hNu] at hOm2 ⊢
    linear_combination hEnu_law - hOm2

end MockTheta.ThirdSeventhVectors.Third

namespace MockTheta.ThirdSeventhVectors.Fifth

private lemma p14_slash_smul (c : ℂ) (g : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    slashHalf (fun w ↦ c * g w) γ τ = c * slashHalf g γ τ := by
  unfold slashHalf; ring

private lemma p14_slash_sub (g h : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    slashHalf (fun w ↦ g w - h w) γ τ = slashHalf g γ τ - slashHalf h γ τ := by
  unfold slashHalf; ring

private lemma p14_scale2 (τ : ℍ) : ((scaleUHP 2 (by norm_num) τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
  show ((2 : ℕ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ); push_cast; ring

/-- The law of `H_{5, j}(2τ)` components on `Γ(216000)`. -/
private lemma p14_dil {j : Fin 6} (G : ℂ → Fin 6 → ℂ)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma 108000, ∀ τ : ℍ,
      slashHalf (fun w ↦ G (w : ℂ) j) γ τ = nuTheta γ * G (τ : ℂ) j) :
    ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
      slashHalf (fun w ↦ G (2 * (w : ℂ)) j) γ τ = nuTheta γ * G (2 * (τ : ℂ)) j := by
  intro γ hγ τ
  have h := MockTheta.ThirdSeventhVectors.Third.dilate2_principal (L := 108000) (by norm_num) (by norm_num)
    (fun w ↦ G (w : ℂ) j) hG γ (show γ ∈ CongruenceSubgroup.Gamma (2 * 108000) from hγ) τ
  have hfun : (fun w : ℍ ↦ G (2 * (w : ℂ)) j) = fun w ↦ G ((scaleUHP 2 (by norm_num) w : ℍ) : ℂ) j := by
    funext w; rw [p14_scale2]
  rw [hfun, ← p14_scale2 τ]
  exact h

private lemma p14_ee (c : ℂ) (τ : ℂ) : ee (c * τ) = cexp (2 * π * I * c * τ) := by
  unfold ee; ring_nf

/-! ### Row 12.9.1: The ten fifth-order functions (`p14:cor:fifthtau2`) -/

/-- Explicit completions of the ten fifth-order mock theta functions (Corollary `12.9.1`). -/
noncomputable def hHat_f0 (τ : ℍ) : ℂ := H51 (τ : ℂ) 0
noncomputable def hHat_f1 (τ : ℍ) : ℂ := H51 (τ : ℂ) 1
noncomputable def hHat_psi0 (τ : ℍ) : ℂ := (1 / 2 : ℂ) * H52 (τ : ℂ) 0
noncomputable def hHat_psi1 (τ : ℍ) : ℂ := (1 / 2 : ℂ) * H52 (τ : ℂ) 1
noncomputable def hHat_F0 (τ : ℍ) : ℂ := H51 (2 * (τ : ℂ)) 2
noncomputable def hHat_F1 (τ : ℍ) : ℂ := H51 (2 * (τ : ℂ)) 3
noncomputable def hHat_phi0 (τ : ℍ) : ℂ := H52 (2 * (τ : ℂ)) 4
noncomputable def hHat_phi1 (τ : ℍ) : ℂ := H52 (2 * (τ : ℂ)) 5
noncomputable def hHat_chi0 (τ : ℍ) : ℂ := 2 * H51 (2 * (τ : ℂ)) 2 - H52 (2 * (τ : ℂ)) 2
noncomputable def hHat_chi1 (τ : ℍ) : ℂ := 2 * H51 (2 * (τ : ℂ)) 3 - H52 (2 * (τ : ℂ)) 3

/-- **Corollary 12.9.1** (`p14:cor:fifthtau2`). Holomorphic parts and theta-multiplier
transformation laws for all ten fifth-order completions: on `Γ(108000)` for `f₀, f₁, ψ₀, ψ₁`, and
on `Γ(216000)` for `F₀, F₁, φ₀, φ₁, χ₀, χ₁`. -/
theorem functions_principal :
    (∀ τ : ℍ,
      let q : ℂ := ee (τ : ℂ)
      hHat_f0 τ + G51 (τ : ℂ) 0 = ee (-(1 / 60 : ℂ) * (τ : ℂ)) * f0 q ∧
      hHat_f1 τ + G51 (τ : ℂ) 1 = ee ((11 / 60 : ℂ) * (τ : ℂ)) * f1 q ∧
      hHat_psi0 τ + (1 / 2 : ℂ) * G52 (τ : ℂ) 0 = ee (-(1 / 60 : ℂ) * (τ : ℂ)) * psi0 q ∧
      hHat_psi1 τ + (1 / 2 : ℂ) * G52 (τ : ℂ) 1 = ee ((11 / 60 : ℂ) * (τ : ℂ)) * psi1 q ∧
      hHat_F0 τ + G51 (2 * (τ : ℂ)) 2 = ee (-(1 / 120 : ℂ) * (τ : ℂ)) * (F0 q - 1) ∧
      hHat_F1 τ + G51 (2 * (τ : ℂ)) 3 = ee ((71 / 120 : ℂ) * (τ : ℂ)) * F1 q ∧
      hHat_phi0 τ + G52 (2 * (τ : ℂ)) 4 = ee (-(1 / 120 : ℂ) * (τ : ℂ)) * phi0 q ∧
      hHat_phi1 τ + G52 (2 * (τ : ℂ)) 5 = ee (-(49 / 120 : ℂ) * (τ : ℂ)) * phi1 q ∧
      hHat_chi0 τ + (2 * G51 (2 * (τ : ℂ)) 2 - G52 (2 * (τ : ℂ)) 2) =
        ee (-(1 / 120 : ℂ) * (τ : ℂ)) * (chi0 q - 2) ∧
      hHat_chi1 τ + (2 * G51 (2 * (τ : ℂ)) 3 - G52 (2 * (τ : ℂ)) 3) =
        ee ((71 / 120 : ℂ) * (τ : ℂ)) * chi1 q) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 108000, ∀ τ : ℍ,
      slashHalf hHat_f0 γ τ = nuTheta γ * hHat_f0 τ ∧
      slashHalf hHat_f1 γ τ = nuTheta γ * hHat_f1 τ ∧
      slashHalf hHat_psi0 γ τ = nuTheta γ * hHat_psi0 τ ∧
      slashHalf hHat_psi1 γ τ = nuTheta γ * hHat_psi1 τ) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
      slashHalf hHat_F0 γ τ = nuTheta γ * hHat_F0 τ ∧
      slashHalf hHat_F1 γ τ = nuTheta γ * hHat_F1 τ ∧
      slashHalf hHat_phi0 γ τ = nuTheta γ * hHat_phi0 τ ∧
      slashHalf hHat_phi1 γ τ = nuTheta γ * hHat_phi1 τ ∧
      slashHalf hHat_chi0 γ τ = nuTheta γ * hHat_chi0 τ ∧
      slashHalf hHat_chi1 γ τ = nuTheta γ * hHat_chi1 τ) := by
  have hH := fun γ (hγ : γ ∈ CongruenceSubgroup.Gamma 108000) => (MockTheta.FifthOrderVector.Fifth.six_forms_congruence hγ).2.2
  refine ⟨fun τ => ?_, fun γ hγ τ => ?_, fun γ hγ τ => ?_⟩
  · have hτ : 0 < (τ : ℂ).im := τ.im_pos
    have h2τ : 0 < (2 * (τ : ℂ)).im := by simp; exact τ.im_pos
    have h1 := MockTheta.FifthOrder.Fifth.prop410.1 _ hτ
    have h1' := MockTheta.FifthOrder.Fifth.prop410.1 _ h2τ
    have h2 := MockTheta.FifthOrder.Fifth.prop413.1 _ hτ
    have h2' := MockTheta.FifthOrder.Fifth.prop413.1 _ h2τ
    have hq : cexp (π * I * (2 * (τ : ℂ))) = cexp (2 * π * I * τ) := by congr 1; ring
    have hqn : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]; simp; have := τ.im_pos; positivity
    have hq0 : 0 < ‖cexp (2 * π * I * (τ : ℂ))‖ := by rw [Complex.norm_exp]; exact Real.exp_pos _
    have hc0 := MockTheta.FifthOrder.Fifth.chi0_rel hqn
    have hc1 := MockTheta.FifthOrder.Fifth.chi1_rel hq0 hqn
    intro q
    simp only [hHat_f0, hHat_f1, hHat_psi0, hHat_psi1, hHat_F0, hHat_F1, hHat_phi0, hHat_phi1,
      hHat_chi0, hHat_chi1, q, ee]
    have e1 : ∀ j, H51 (τ : ℂ) j + G51 (τ : ℂ) j = F51 (τ : ℂ) j := fun j => by
      rw [h1, Pi.add_apply]
    have e1' : ∀ j, H51 (2 * (τ : ℂ)) j + G51 (2 * (τ : ℂ)) j = F51 (2 * (τ : ℂ)) j := fun j => by
      rw [h1', Pi.add_apply]
    have e2 : ∀ j, H52 (τ : ℂ) j + G52 (τ : ℂ) j = F52 (τ : ℂ) j := fun j => by
      rw [h2, Pi.add_apply]
    have e2' : ∀ j, H52 (2 * (τ : ℂ)) j + G52 (2 * (τ : ℂ)) j = F52 (2 * (τ : ℂ)) j := fun j => by
      rw [h2', Pi.add_apply]
    set Q := cexp (2 * π * I * (τ : ℂ))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1 0]
      show cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * f0 Q = _
      congr 2; ring
    · rw [e1 1]
      show cexp (2 * π * I * (11 / 60 : ℂ) * τ) * f1 Q = _
      congr 2; ring
    · rw [← mul_add, e2 0]
      show (1 / 2 : ℂ) * (2 * cexp (2 * π * I * (-1 / 60 : ℂ) * τ) * psi0 Q) = _
      rw [show 2 * π * I * (-(1 / 60 : ℂ) * τ) = 2 * π * I * (-1 / 60 : ℂ) * τ by ring]; ring
    · rw [← mul_add, e2 1]
      show (1 / 2 : ℂ) * (2 * cexp (2 * π * I * (11 / 60 : ℂ) * τ) * psi1 Q) = _
      rw [show 2 * π * I * ((11 / 60 : ℂ) * τ) = 2 * π * I * (11 / 60 : ℂ) * τ by ring]; ring
    · rw [e1' 2]
      show cexp (2 * π * I * (-1 / 240 : ℂ) * (2 * τ)) * (-1 + F0 (cexp (π * I * (2 * τ)))) = _
      rw [hq, show 2 * π * I * (-1 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * (-(1 / 120 : ℂ) * τ) by ring]
      ring
    · rw [e1' 3]
      show cexp (2 * π * I * (71 / 240 : ℂ) * (2 * τ)) * F1 (cexp (π * I * (2 * τ))) = _
      rw [hq, show 2 * π * I * (71 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * ((71 / 120 : ℂ) * τ) by ring]
    · rw [e2' 4]
      show cexp (2 * π * I * (-1 / 240 : ℂ) * (2 * τ)) * phi0 (cexp (π * I * (2 * τ))) = _
      rw [hq, show 2 * π * I * (-1 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * (-(1 / 120 : ℂ) * τ) by ring]
    · rw [e2' 5]
      show cexp (2 * π * I * (-49 / 240 : ℂ) * (2 * τ)) * phi1 (cexp (π * I * (2 * τ))) = _
      rw [hq, show 2 * π * I * (-49 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * (-(49 / 120 : ℂ) * τ) by ring]
    · rw [show 2 * H51 (2 * (τ : ℂ)) 2 - H52 (2 * (τ : ℂ)) 2 +
          (2 * G51 (2 * (τ : ℂ)) 2 - G52 (2 * (τ : ℂ)) 2) =
        2 * (H51 (2 * (τ : ℂ)) 2 + G51 (2 * (τ : ℂ)) 2) - (H52 (2 * (τ : ℂ)) 2 + G52 (2 * (τ : ℂ)) 2)
        by ring, e1' 2, e2' 2]
      show 2 * (cexp (2 * π * I * (-1 / 240 : ℂ) * (2 * τ)) * (-1 + F0 (cexp (π * I * (2 * τ))))) -
        cexp (2 * π * I * (-1 / 240 : ℂ) * (2 * τ)) * phi0 (-cexp (π * I * (2 * τ))) = _
      rw [hq, hc0, show 2 * π * I * (-1 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * (-(1 / 120 : ℂ) * τ)
        by ring]
      ring
    · rw [show 2 * H51 (2 * (τ : ℂ)) 3 - H52 (2 * (τ : ℂ)) 3 +
          (2 * G51 (2 * (τ : ℂ)) 3 - G52 (2 * (τ : ℂ)) 3) =
        2 * (H51 (2 * (τ : ℂ)) 3 + G51 (2 * (τ : ℂ)) 3) - (H52 (2 * (τ : ℂ)) 3 + G52 (2 * (τ : ℂ)) 3)
        by ring, e1' 3, e2' 3]
      show 2 * (cexp (2 * π * I * (71 / 240 : ℂ) * (2 * τ)) * F1 (cexp (π * I * (2 * τ)))) -
        -cexp (2 * π * I * (-49 / 240 : ℂ) * (2 * τ)) * phi1 (-cexp (π * I * (2 * τ))) = _
      rw [hq, hc1]
      have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
      have hsplit : cexp (2 * π * I * (-49 / 240 : ℂ) * (2 * τ)) =
          cexp (2 * π * I * ((71 / 120 : ℂ) * τ)) * Q⁻¹ := by
        rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
      rw [hsplit, show 2 * π * I * (71 / 240 : ℂ) * (2 * (τ : ℂ)) = 2 * π * I * ((71 / 120 : ℂ) * τ)
        by ring]
      ring
  · obtain h0 := hH γ hγ 0 τ
    obtain h1 := hH γ hγ 1 τ
    refine ⟨h0.1, h1.1, ?_, ?_⟩
    · show slashHalf (fun w ↦ (1 / 2 : ℂ) * H52 (w : ℂ) 0) γ τ = _
      rw [p14_slash_smul, h0.2]; simp only [hHat_psi0]; ring
    · show slashHalf (fun w ↦ (1 / 2 : ℂ) * H52 (w : ℂ) 1) γ τ = _
      rw [p14_slash_smul, h1.2]; simp only [hHat_psi1]; ring
  · have d1 : ∀ j : Fin 6, ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
        slashHalf (fun w ↦ H51 (2 * (w : ℂ)) j) γ τ = nuTheta γ * H51 (2 * (τ : ℂ)) j :=
      fun j => p14_dil H51 (fun γ hγ τ => (hH γ hγ j τ).1)
    have d2 : ∀ j : Fin 6, ∀ γ ∈ CongruenceSubgroup.Gamma 216000, ∀ τ : ℍ,
        slashHalf (fun w ↦ H52 (2 * (w : ℂ)) j) γ τ = nuTheta γ * H52 (2 * (τ : ℂ)) j :=
      fun j => p14_dil H52 (fun γ hγ τ => (hH γ hγ j τ).2)
    refine ⟨d1 2 γ hγ τ, d1 3 γ hγ τ, d2 4 γ hγ τ, d2 5 γ hγ τ, ?_, ?_⟩
    · show slashHalf (fun w ↦ (fun w ↦ 2 * H51 (2 * (w : ℂ)) 2) w - H52 (2 * (w : ℂ)) 2) γ τ = _
      rw [p14_slash_sub, p14_slash_smul, d1 2 γ hγ τ, d2 2 γ hγ τ]; simp only [hHat_chi0]; ring
    · show slashHalf (fun w ↦ (fun w ↦ 2 * H51 (2 * (w : ℂ)) 3) w - H52 (2 * (w : ℂ)) 3) γ τ = _
      rw [p14_slash_sub, p14_slash_smul, d1 3 γ hγ τ, d2 3 γ hγ τ]; simp only [hHat_chi1]; ring

end MockTheta.ThirdSeventhVectors.Fifth

namespace MockTheta.ThirdSeventhVectors

open MockTheta.ThirdSeventhVectors.Third MockTheta.ThirdSeventhVectors.Fifth

/-! ### Rows 12.9.3 and 12.9.4: All seventeen on `Γ(K_M)` and dilated levels `Γ₁(K²)` -/

/-- Explicit third-order completion `H₁(τ) = q^{-1/24} f(q) - 2 R_{1/6, 0}(3τ)` matching
`ThirdOrder` (`p2:thm:main2`) and `SeventeenFunctions` (`p6:def:completions`, `p6:eq:sh3`). -/
noncomputable def H1_third (τ : ℍ) : ℂ :=
  ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdF (ee (τ : ℂ)) - 2 * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ))

/-- The explicit completion `ĥ_M` of Definition `7.7.12` (`p6:def:completions`) for each of
Ramanujan's 17 mock theta functions `M`. -/
noncomputable def seventeenCompletion : SeventeenFn → ℍ → ℂ
  | .f, τ => H1_third τ
  | .phi, τ => (1 / 2 : ℂ) * (ee (1 / 48) * H1_third (addHalfUHP τ) + E_b τ)
  | .psi, τ => (1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * H1_third (addHalfUHP τ))
  | .chi, τ => (1 / 4 : ℂ) * H1_third τ + (3 / 4 : ℂ) * E_chi τ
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

/-- The explicit non-holomorphic part `N_M = ĥ_M - h_M` of `SeventeenFunctions` (`p6:eq:sh3`, `p6:eq:sh5`,
`p6:eq:sh7`) for each of Ramanujan's 17 mock theta functions `M`. -/
noncomputable def seventeenNonhol : SeventeenFn → ℍ → ℂ
  | .f, τ => -2 * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ))
  | .phi, τ => -ee (1 / 48) * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ) + 3 / 2)
  | .psi, τ => (1 / 2 : ℂ) * ee (1 / 48) * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ) + 3 / 2)
  | .chi, τ => -(1 / 2 : ℂ) * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ))
  | .f0, τ => -G51 (τ : ℂ) 0
  | .f1, τ => -G51 (τ : ℂ) 1
  | .F0, τ => -G51 (2 * (τ : ℂ)) 2
  | .F1, τ => -G51 (2 * (τ : ℂ)) 3
  | .phi0, τ => -G52 (2 * (τ : ℂ)) 4
  | .phi1, τ => -G52 (2 * (τ : ℂ)) 5
  | .psi0, τ => -(1 / 2 : ℂ) * G52 (τ : ℂ) 0
  | .psi1, τ => -(1 / 2 : ℂ) * G52 (τ : ℂ) 1
  | .chi0, τ => -(2 * G51 (2 * (τ : ℂ)) 2 - G52 (2 * (τ : ℂ)) 2)
  | .chi1, τ => -(2 * G51 (2 * (τ : ℂ)) 3 - G52 (2 * (τ : ℂ)) 3)
  | .sevF0, τ => -G7 (τ : ℂ) 0
  | .sevF1, τ => -G7 (τ : ℂ) 2
  | .sevF2, τ => -G7 (τ : ℂ) 1

/-- **Corollary 12.9.3** (`p14:cor:allseventeen`). For every one of Ramanujan's 17 functions `M`,
its explicit completion `ĥ_M = seventeenCompletion M` splits as
`q^{M.gammaExp} (M(q) - c_M) + seventeenNonhol M` (with `c_M = 1` for `F₀`, `c_M = 2` for `χ₀`,
and `c_M = 0` otherwise) and satisfies `ĥ_M | γ = ν_θ(γ) ĥ_M` for all `γ ∈ Γ(M.levelK)`
(`K_M ∈ {216, 864, 1296, 108000, 216000, 74088}`). -/
private lemma thirdOrderEichler_zero_eq_two_Rab {τ : ℂ} (hτ : 0 < τ.im) :
    MockTheta.ThirdOrder.thirdOrderEichler τ 0 = 2 * LerchSums.Rab (1 / 6) 0 (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [Complex.mul_im]; linarith
  have hR := LerchSums.Rab_eq_periodIntegral (show (1 / 6 : ℝ) ∈ Set.Ioo 0 1 by norm_num) 0 h3τ
  rw [neg_zero] at hR
  have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
    rw [LerchSums.sqrtBranch, Complex.sqrt, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx.le, Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  have hV : MockTheta.LerchSums.verticalRayIntegral
      (fun z ↦ MockTheta.ThirdOrder.thirdOrderThetaTilde z 0 / sqrtBranch (-I * (z + τ)))
      (-starRingEnd ℂ τ) =
      -(1 / (Real.sqrt 3 : ℂ)) * MockTheta.LerchSums.verticalRayIntegral
        (fun z ↦ LerchSums.unaryTheta (1 / 6) 0 z / sqrtBranch (-I * (z + 3 * τ)))
        (-starRingEnd ℂ (3 * τ)) := by
    unfold MockTheta.LerchSums.verticalRayIntegral
    set g : ℝ → ℂ := fun s ↦ LerchSums.unaryTheta (1 / 6) 0 (-starRingEnd ℂ (3 * τ) + s * I) /
      sqrtBranch (-I * (-starRingEnd ℂ (3 * τ) + s * I + 3 * τ))
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
    rw [mul_zero] at h3
    have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have e1 : ∀ t ∈ Set.Ioi (0 : ℝ),
        MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 /
          sqrtBranch (-I * (-starRingEnd ℂ τ + t * I + τ)) =
        -(Real.sqrt 3 : ℂ) * g (3 * t) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      have hz : 0 < (-starRingEnd ℂ τ + t * I).im := by simp; linarith
      have htilde : MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 =
          -LerchSums.unaryTheta (1 / 6) 0 (3 * (-starRingEnd ℂ τ + t * I)) := by
        have h1 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).2.1
        simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_zero]
        rw [h1]
        unfold MockTheta.ThirdOrder.Theta
        norm_num
      have r1 : -I * (-starRingEnd ℂ τ + t * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have r3 : -I * (-starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
          ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have harg : 3 * (-starRingEnd ℂ τ + t * I) =
          -starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
        rw [map_mul, map_ofNat]; push_cast; ring
      simp only [g]
      rw [htilde, r1, r3, harg, hsqrt_pos _ (by positivity), hsqrt_pos _ (by positivity),
        Real.sqrt_mul (by norm_num)]
      have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
      push_cast
      field_simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e1,
      MeasureTheory.integral_const_mul, h3, Complex.real_smul]
    have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    have key : (Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹ = 1 / (Real.sqrt 3 : ℂ) := by
      rw [eq_div_iff hs3']; linear_combination (1 / 3 : ℂ) * h33
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hmul : I * (-(Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x)) =
        -((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹) * (I * ∫ x in Set.Ioi (0 : ℝ), g x) := by ring
    rw [hmul, key]
  unfold MockTheta.ThirdOrder.thirdOrderEichler
  rw [hV, hR]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

private lemma H1_third_eq_hHat_f (τ : ℍ) : H1_third τ = Third.hHat_f τ := by
  have h1 := (Third.f_omega_principal.1 τ).1
  rw [thirdOrderEichler_zero_eq_two_Rab τ.im_pos, MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at h1
  unfold H1_third
  linear_combination -h1

theorem allSeventeen_principal (M : SeventeenFn) :
    (∀ τ : ℍ,
      seventeenCompletion M τ =
        ee ((M.gammaExp : ℂ) * (τ : ℂ)) * (M.series (ee (τ : ℂ)) - M.constShift) +
          seventeenNonhol M τ) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
      slashHalf (seventeenCompletion M) γ τ = nuTheta γ * seventeenCompletion M τ) := by
  have hH1_split : ∀ τ : ℍ, H1_third τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdF (ee (τ : ℂ)) +
        (-2 * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ))) := fun τ ↦ by
    unfold H1_third; ring
  have hH1_law : ∀ γ ∈ CongruenceSubgroup.Gamma 216, ∀ τ : ℍ,
      slashHalf H1_third γ τ = nuTheta γ * H1_third τ := fun γ hγ τ ↦ by
    have hfun : H1_third = Third.hHat_f := funext H1_third_eq_hHat_f
    rw [hfun]
    exact Third.f_omega_principal.2.1 γ hγ τ
  have hpp := Third.phi_psi_principal H1_third (fun τ ↦ -2 * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ)))
    hH1_split hH1_law
  have hOm_split : ∀ τ : ℍ, Third.hHat_omega τ =
      ee ((2 / 3 : ℂ) * (τ : ℂ)) * thirdOmega (ee (τ : ℂ)) +
        (-(1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (2 * (τ : ℂ)) 1) := fun τ ↦ by
    have h := (Third.f_omega_principal.1 τ).2
    rw [MockTheta.SeventeenFunctions.thirdOrder_omega_eq_thirdOmega] at h
    linear_combination h
  have hcr := Third.chi_rho_principal H1_third (fun τ ↦ -2 * LerchSums.Rab (1 / 6) 0 (3 * (τ : ℂ)))
    Third.hHat_omega (fun τ ↦ -(1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (2 * (τ : ℂ)) 1)
    hH1_split hH1_law hOm_split Third.f_omega_principal.2.2
  have h5 := Fifth.functions_principal
  have h7 := Seventh.functions_principal
  cases M
  · -- f
    refine ⟨fun τ ↦ ?_, hH1_law⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    exact hH1_split τ
  · -- phi
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (hpp.2.2 γ hγ τ).1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := hpp.1 τ
    have h3 : (3 : ℂ) * ((addHalfUHP τ : ℍ) : ℂ) = 3 * (τ : ℂ) + 3 / 2 := by
      change 3 * ((τ : ℂ) + 1 / 2) = _; ring
    rw [h3] at h
    linear_combination h
  · -- psi
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (hpp.2.2 γ hγ τ).2⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := hpp.2.1 τ
    have h3 : (3 : ℂ) * ((addHalfUHP τ : ℍ) : ℂ) = 3 * (τ : ℂ) + 3 / 2 := by
      change 3 * ((τ : ℂ) + 1 / 2) = _; ring
    rw [h3] at h
    linear_combination h
  · -- chi
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (hcr.2.2 γ hγ τ).1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    linear_combination hcr.1 τ
  · -- f0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.1 γ hγ τ).1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).1
  · -- f1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.1 γ hγ τ).2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.1
  · -- F0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linear_combination (h5.1 τ).2.2.2.2.1
  · -- F1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.2.2.2.1
  · -- phi0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).2.2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.2.2.2.2.1
  · -- phi1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).2.2.2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.2.2.2.2.2.1
  · -- psi0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.1 γ hγ τ).2.2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.1
  · -- psi1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.1 γ hγ τ).2.2.2⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.2.1
  · -- chi0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).2.2.2.2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linear_combination (h5.1 τ).2.2.2.2.2.2.2.2.1
  · -- chi1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h5.2.2 γ hγ τ).2.2.2.2.2⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    linear_combination (h5.1 τ).2.2.2.2.2.2.2.2.2
  · -- sevF0
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h7.2 γ hγ τ).1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, sub_zero]
    have h := (h7.1 τ).1
    unfold Seventh.hHat_sevF0 at h
    linear_combination h
  · -- sevF1
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h7.2 γ hγ τ).2.2⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h7.1 τ).2.2
    unfold Seventh.hHat_sevF1 at h
    linear_combination h
  · -- sevF2
    refine ⟨fun τ ↦ ?_, fun γ hγ τ ↦ (h7.2 γ hγ τ).2.1⟩
    simp only [seventeenCompletion, seventeenNonhol, SeventeenFn.gammaExp, SeventeenFn.series,
      SeventeenFn.constShift, Rat.cast_div, Rat.cast_ofNat, sub_zero]
    have h := (h7.1 τ).2.1
    unfold Seventh.hHat_sevF2 at h
    linear_combination h

/-- **Corollary 12.9.4** (`p14:cor:level14`). For every level
`K ∈ [216, 432, 1296, 864, 74088, 108000, 216000]` and any function `ĥ : ℍ → ℂ` satisfying
`ĥ | γ = ν_θ(γ) ĥ` on `Γ(K)`, the dilated function `g(τ) = ĥ(K τ)` satisfies
`g(γ • τ) = ν_θ(γ) √(c τ + d) g(τ)` for all `γ ∈ Γ₁(K²)`. -/
theorem allSeventeen_gamma1 {K : ℕ}
    (hK_mem : K ∈ ([216, 432, 1296, 864, 74088, 108000, 216000] : List ℕ))
    (hK_pos : 0 < K) (hHat : ℍ → ℂ)
    (hHat_law : ∀ γ ∈ CongruenceSubgroup.Gamma K, ∀ τ : ℍ,
      slashHalf hHat γ τ = nuTheta γ * hHat τ) :
    let g : ℍ → ℂ := fun τ ↦ hHat (scaleUHP K hK_pos τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (K ^ 2), ∀ τ : ℍ,
      g (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * g τ := by
  have hK4 : 4 ∣ K := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK_mem
    rcases hK_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro g γ hγ τ
  have hmem := (CongruenceSubgroup.Gamma1_mem (K ^ 2) γ).mp hγ
  have ha_dvd : ((K ^ 2 : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
  have hd_dvd : ((K ^ 2 : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.1, sub_self]
  have hc_dvd : ((K ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hmem.2.2
  obtain ⟨q_c, hqc⟩ := hc_dvd
  let c' : ℤ := (K : ℤ) * q_c
  have hc_eq : γ 1 0 = (K : ℤ) * c' := by
    dsimp only [c']; push_cast at hqc; linear_combination hqc
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (K : ℤ) * γ 0 1; c', γ 1 1], by
    rw [Matrix.det_fin_two]
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdet + γ 0 1 * hc_eq⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma K := by
    rw [CongruenceSubgroup.Gamma_mem]
    have hKK2 : (K : ℤ) ∣ ((K ^ 2 : ℕ) : ℤ) := by push_cast; exact dvd_pow_self _ (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((γ 0 0 : ℤ) : ZMod K) = 1
      have h0 : (((γ 0 0 - 1 : ℤ) : ZMod K)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hKK2 ha_dvd)
      push_cast at h0; exact sub_eq_zero.mp h0
    · change (((K : ℤ) * γ 0 1 : ℤ) : ZMod K) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
    · change ((c' : ℤ) : ZMod K) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
    · change ((γ 1 1 : ℤ) : ZMod K) = 1
      have h0 : (((γ 1 1 - 1 : ℤ) : ZMod K)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hKK2 hd_dvd)
      push_cast at h0; exact sub_eq_zero.mp h0
  have hact : scaleUHP K hK_pos (γ • τ) = γ' • scaleUHP K hK_pos τ := by
    apply UpperHalfPlane.ext
    change (K : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ' • scaleUHP K hK_pos τ : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    change (K : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 0 0 : ℂ) * ((K : ℂ) * (τ : ℂ)) + (((K : ℤ) * γ 0 1 : ℤ) : ℂ)) /
        ((c' : ℂ) * ((K : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ))
    have hcC : (γ 1 0 : ℂ) = (K : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
    push_cast; rw [hcC]; ring
  have hden : (γ' 1 0 : ℂ) * ((scaleUHP K hK_pos τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
    change (c' : ℂ) * ((K : ℂ) * (τ : ℂ)) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)
    have hcC : (γ 1 0 : ℂ) = (K : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
    rw [hcC]; ring
  have hnu : nuTheta γ' = nuTheta γ := by
    unfold nuTheta
    have hγ'10 : γ' 1 0 = c' := rfl
    have hγ'11 : γ' 1 1 = γ 1 1 := rfl
    rw [hγ'10, hγ'11]
    congr 1
    norm_cast
    unfold MockTheta.FifthOrderVector.Theta.extJacobiSym
    have hsign_iff : c' < 0 ↔ γ 1 0 < 0 := by
      rw [hc_eq]
      have hK0 : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK_pos
      exact ⟨fun h ↦ mul_neg_of_pos_of_neg hK0 h, fun h ↦ (mul_neg_iff.mp h).elim
        (fun ⟨_, hc'⟩ ↦ hc') (fun ⟨hK', _⟩ ↦ by omega)⟩
    have hKsym : jacobiSym (K : ℤ) (γ 1 1).natAbs = 1 := by
      let x : ℕ := K.factorization 2
      let K' : ℕ := K / 2 ^ x
      have h2x_dvd : 2 ^ x ∣ K := Nat.ordProj_dvd K 2
      have hfac : K = 2 ^ x * K' := (Nat.mul_div_cancel' h2x_dvd).symm
      have hK'_odd : Odd K' := by
        rw [Nat.odd_iff]
        by_contra h
        have h2dvd : 2 ∣ K' := Nat.dvd_of_mod_eq_zero (by omega)
        have hpow_dvd : 2 ^ (x + 1) ∣ K := by
          obtain ⟨t, ht⟩ := h2dvd
          exact ⟨t, by rw [hfac, ht, pow_succ]; ring⟩
        have hle : x + 1 ≤ x :=
          Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hK_pos.ne' |>.mp hpow_dvd
        omega
      have hd8 : γ 1 1 ≡ 1 [ZMOD 8] := by
        rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
        refine dvd_neg.mpr (dvd_trans ?_ hd_dvd)
        obtain ⟨m, hm⟩ := hK4
        refine ⟨(2 * m ^ 2 : ℕ), ?_⟩
        exact_mod_cast (show K ^ 2 = 8 * (2 * m ^ 2) by rw [hm]; ring)
      have hdK' : γ 1 1 ≡ 1 [ZMOD (K' : ℤ)] := by
        rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
        refine dvd_neg.mpr (dvd_trans ?_ hd_dvd)
        have hK'K : K' ∣ K := ⟨2 ^ x, by rw [hfac, mul_comm]⟩
        exact Int.natCast_dvd_natCast.mpr (dvd_trans hK'K (dvd_pow_self _ (by norm_num)))
      have hfacZ : (K : ℤ) = (2 : ℤ) ^ x * (K' : ℤ) := by exact_mod_cast hfac
      rw [hfacZ, jacobiSym.mul_left]
      have hmod8 : (γ 1 1) % 8 = 1 := by simpa [Int.ModEq] using hd8
      have hd_odd : Odd (γ 1 1).natAbs := by
        rw [Nat.odd_iff]
        rcases Int.natAbs_eq (γ 1 1) with h | h <;> omega
      have h2 : jacobiSym 2 (γ 1 1).natAbs = 1 := by
        rw [jacobiSym.at_two hd_odd, ← Int.cast_natCast, ZMod.χ₈_int_eq_if_mod_eight]
        rcases Int.natAbs_eq (γ 1 1) with h | h
        · have : ((γ 1 1).natAbs : ℤ) % 8 = 1 := by omega
          split_ifs <;> omega
        · have : ((γ 1 1).natAbs : ℤ) % 8 = 7 := by omega
          split_ifs <;> omega
      have h2pow : ∀ y : ℕ, jacobiSym ((2 : ℤ) ^ y) (γ 1 1).natAbs = 1 := fun y ↦ by
        induction y with
        | zero => simp
        | succ k ih => rw [pow_succ, jacobiSym.mul_left, ih, h2, mul_one]
      have hK'sym : jacobiSym (K' : ℤ) (γ 1 1).natAbs = 1 := by
        have hrec := jacobiSym.quadratic_reciprocity hK'_odd hd_odd
        rcases le_or_gt 0 (γ 1 1) with hd0 | hd0
        · have hnat : ((γ 1 1).natAbs : ℤ) = γ 1 1 := Int.natAbs_of_nonneg hd0
          have hdiv2 : Even ((γ 1 1).natAbs / 2) := by rw [Nat.even_iff]; omega
          have hsign : (-1 : ℤ) ^ (K' / 2 * ((γ 1 1).natAbs / 2)) = 1 :=
            (hdiv2.mul_left (K' / 2)).neg_one_pow
          rw [hrec, hsign, one_mul, hnat, jacobiSym.mod_left]
          have hmodK' : (γ 1 1) % (K' : ℤ) = (1 : ℤ) % (K' : ℤ) := hdK'
          rw [hmodK', ← jacobiSym.mod_left 1 K', jacobiSym.one_left]
        · have hnat : ((γ 1 1).natAbs : ℤ) = -(γ 1 1) := Int.ofNat_natAbs_of_nonpos (le_of_lt hd0)
          have hdiv2 : Odd ((γ 1 1).natAbs / 2) := by rw [Nat.odd_iff]; omega
          have hsign : (-1 : ℤ) ^ (K' / 2 * ((γ 1 1).natAbs / 2)) = (-1 : ℤ) ^ (K' / 2) := by
            obtain ⟨k, hk⟩ := hdiv2
            rw [hk, mul_add, mul_one, pow_add, show K' / 2 * (2 * k) = 2 * (K' / 2 * k) by ring,
              pow_mul]
            norm_num
          rw [hrec, hsign, hnat]
          have hmodK' : (-(γ 1 1)) % (K' : ℤ) = (-1 : ℤ) % (K' : ℤ) := hdK'.neg
          rw [jacobiSym.mod_left, hmodK', ← jacobiSym.mod_left (-1) K',
            jacobiSym.at_neg_one hK'_odd, ← Int.cast_natCast, ZMod.χ₄_int_eq_if_mod_four]
          have hK'4 : K' % 4 = 1 ∨ K' % 4 = 3 := by
            obtain ⟨t, ht⟩ := hK'_odd; omega
          rcases hK'4 with h1 | h3
          · have hev : Even (K' / 2) := by rw [Nat.even_iff]; omega
            rw [hev.neg_one_pow]; split_ifs <;> omega
          · have hodd : Odd (K' / 2) := by rw [Nat.odd_iff]; omega
            rw [hodd.neg_one_pow]; split_ifs <;> omega
      rw [h2pow x, hK'sym, mul_one]
    have hmul : jacobiSym (γ 1 0) (γ 1 1).natAbs = jacobiSym c' (γ 1 1).natAbs := by
      rw [hc_eq, jacobiSym.mul_left, hKsym, one_mul]
    by_cases h : c' < 0 ∧ γ 1 1 < 0
    · rw [if_pos h, if_pos ⟨hsign_iff.mp h.1, h.2⟩, hmul]
    · rw [if_neg h, if_neg (fun h' ↦ h ⟨hsign_iff.mpr h'.1, h'.2⟩), hmul]
  have hlaw := hHat_law γ' hγ'_mem (scaleUHP K hK_pos τ)
  unfold slashHalf at hlaw
  rw [hden, hnu] at hlaw
  have hsb_ne : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  dsimp only [g]
  rw [hact]
  calc hHat (γ' • scaleUHP K hK_pos τ)
      = sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
          ((sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))⁻¹ *
            hHat (γ' • scaleUHP K hK_pos τ)) := by field_simp [hsb_ne]
    _ = sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
          (nuTheta γ * hHat (scaleUHP K hK_pos τ)) := by rw [hlaw]
    _ = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) *
          hHat (scaleUHP K hK_pos τ) := by ring

end MockTheta.ThirdSeventhVectors
