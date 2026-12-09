import MockTheta.LerchSums.All
import MockTheta.SeventhOrder.Basic
import MockTheta.HarmonicMaass.Symbols
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Omitted conjuncts: Laurent expansions, Kronecker relations, Jacobi symbols, theta laws

Counterparts for Chapters 2, 5, 10, 11 and 12 of the TeX.

Conjuncts of the TeX that the row statements do not expose and that are corollaries of existing
theorems: rows 2.2.4, 5.7.6, 10.2.4, 10.3.1, 10.3.2, 10.8.10, 11.6.1, 11.6.10, 11.7.9, 12.6.2,
12.7.2, 12.8.3.

## Main declarations
* `MockTheta.LerchSums.cosh_pi_differentiable` — row 2.2.4, first clause: `x ↦ cosh(πx)` is entire.
* `MockTheta.SeventhOrder.vth7_mod_fourteen` — row 5.7.6(2), (5): `u_m` depends only on `m` modulo `14`.
* `MockTheta.MockThetaConjectures.Hickerson.eq_zero_of_laurentCoeff_eq_zero`, `laurent_rules_differentiableOn` — row 10.3.1(c), (e).
* `MockTheta.MockThetaConjectures.Hickerson.quasi_periodic_zero_free` — row 10.3.2, last sentence.
* `MockTheta.MockThetaConjectures.Hickerson.kronecker_sigma_relations` — row 10.8.10, relations between the Lambert series `Σ_i`.
* `MockTheta.FifthOrderVector.Theta.jacobi_supplements`, `theta_law_of_c_eq_zero`, `monomial_principal_symbol` — rows 11.6.1(b), 11.6.10, 11.7.9.
* `MockTheta.ThirdSeventhVectors.Third.chi_rho_phi_psi_nu_principal` — rows 12.6.2, 12.7.2, 12.8.3, unconditional.

## Numbered statements
None; this file adds corollaries of rows declared elsewhere. No existing declaration is changed.
-/

open Complex
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta thetaZero epsD extJacobiSym scaleUHP)
open MockTheta.LerchSums (sqrtBranch)

namespace MockTheta.LerchSums

/-- **Row 2.2.4, first clause.** `x ↦ cosh(πx)` is entire. -/
theorem cosh_pi_differentiable : Differentiable ℂ (fun x : ℂ ↦ Complex.cosh (Real.pi * x)) := by
  fun_prop

end MockTheta.LerchSums

namespace MockTheta.SeventhOrder

/-- **Row 5.7.6(2), (5).** `u_m = ϑ[m, 1]` depends only on `m` modulo `14`. -/
theorem vth7_mod_fourteen {τ : ℂ} (hτ : 0 < τ.im) {m m' : ℤ} (hm : Odd m)
    (h : m ≡ m' [ZMOD 14]) : vth7 m 1 τ = vth7 m' 1 τ := by
  have hper := (vth7_basis hτ).2.1
  have hnat : ∀ (j : ℕ) (a : ℤ), Odd a → vth7 (a + 14 * j) 1 τ = vth7 a 1 τ := by
    intro j
    induction j with
    | zero => intro a _; simp
    | succ j ih =>
      intro a ha
      have hodd : Odd (a + 14 * (j : ℤ)) := by
        obtain ⟨b, rfl⟩ := ha; exact ⟨b + 7 * j, by ring⟩
      rw [← ih a ha, ← hper _ hodd]
      congr 1; push_cast; ring
  obtain ⟨c, hc⟩ := h.dvd
  have hm' : Odd m' := by
    obtain ⟨b, rfl⟩ := hm; exact ⟨b + 7 * c, by linarith⟩
  rcases Int.eq_nat_or_neg c with ⟨j, hj | hj⟩
  · have : m' = m + 14 * (j : ℤ) := by rw [hj] at hc; linarith
    rw [this, hnat j m hm]
  · have : m = m' + 14 * (j : ℤ) := by rw [hj] at hc; linarith
    rw [this, hnat j m' hm']

end MockTheta.SeventhOrder

namespace MockTheta.MockThetaConjectures.Hickerson

/-- **Row 10.3.1(c), last sentence.** If all Laurent coefficients vanish, then `G = 0` on the
annulus. -/
theorem eq_zero_of_laurentCoeff_eq_zero {r₁ r₂ : ℝ} {G : ℂ → ℂ} (hr : 0 ≤ r₁)
    (hG : DifferentiableOn ℂ G (annulus r₁ r₂)) {ρ : ℝ} (h1 : r₁ < ρ) (h2 : ρ < r₂)
    (h0 : ∀ r : ℤ, laurentCoeff G r ρ = 0) : ∀ z ∈ annulus r₁ r₂, G z = 0 := by
  intro z hz
  have h := ((laurent_expansion_annulus.2.2.1 hr hG h1 h2).1 z hz).2
  simp only [h0, zero_mul] at h
  exact h.unique hasSum_zero

/-- **Row 10.3.1(e), first clause.** On `ℂˣ` the functions `G(qz)`, `z^k G(z)`, `G(1/z)` are
holomorphic. -/
theorem laurent_rules_differentiableOn {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    {q : ℂ} (hq : q ≠ 0) (k : ℤ) :
    DifferentiableOn ℂ (fun z ↦ G (q * z)) {(0 : ℂ)}ᶜ ∧
    DifferentiableOn ℂ (fun z ↦ z ^ k * G z) {(0 : ℂ)}ᶜ ∧
    DifferentiableOn ℂ (fun z ↦ G z⁻¹) {(0 : ℂ)}ᶜ := by
  refine ⟨hG.comp (differentiable_id.const_mul q).differentiableOn fun z hz ↦ mul_ne_zero hq hz,
    DifferentiableOn.mul (fun z hz ↦ ?_) hG,
    hG.comp (differentiableOn_inv) fun z hz ↦ inv_ne_zero hz⟩
  exact (differentiableAt_zpow.mpr (Or.inl hz)).differentiableWithinAt

/-- **Row 10.3.2, last sentence.** A zero-free `G` on `ℂˣ` with `G(qz) = C z^m G(z)`, `m ≥ 0`,
exists only for `m = 0`. -/
theorem quasi_periodic_zero_free {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0) {m : ℕ}
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → G (q * z) = C * z ^ (m : ℤ) * G z)
    (hne : ∀ z : ℂ, z ≠ 0 → G z ≠ 0) : m = 0 := by
  by_contra hm
  exact hne 1 one_ne_zero ((quasi_periodic_rigidity hq0 hq1 hC hG hfe).1
    (Nat.one_le_iff_ne_zero.mpr hm) 1 one_ne_zero)

/-- **Row 10.8.10, the relations between the Lambert series `Σ_i`.** -/
theorem kronecker_sigma_relations {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let S1 : ℂ := ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))
    let S2 : ℂ := ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))
    let S3 : ℂ := ∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))
    let S4 : ℂ := ∑' n : ℤ, (-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2))
    let S5 : ℂ := ∑' n : ℤ, (q ^ 2) ^ n / (1 - q ^ (10 * n + 2))
    let S6 : ℂ := ∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (20 * n + 12))
    let S7 : ℂ := ∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (10 * n + 4))
    let S8 : ℂ := ∑' n : ℤ, (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))
    let S9 : ℂ := ∑' n : ℤ, (q ^ 8) ^ n / (1 - q ^ (20 * n + 4))
    S1 + S2 = 2 * S3 ∧ S1 - S2 = -2 * q * S4 ∧ S1 - S3 = -q * S4 ∧
      S5 - S3 = 2 * q ^ 2 * S6 ∧ S7 + S8 = 2 * S9 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := kronecker_dictionary hq0 hq1
  obtain ⟨r1, r2, r3, r4, r5⟩ := kronecker_relations hq0 hq1
  dsimp only
  rw [← k1, ← k2, ← k3, ← k4, ← k5, ← k6, ← k7, ← k8, ← k9]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination Jprod 10 q * r1
  · linear_combination Jprod 10 q * r2
  · linear_combination Jprod 10 q * r3
  · linear_combination Jprod 10 q * r4
  · linear_combination Jprod 10 q * r5

end MockTheta.MockThetaConjectures.Hickerson

namespace MockTheta.FifthOrderVector.Theta

/-- **Row 11.6.1(b), last sentences.** `(-1/n)` depends only on `n` modulo `4`, and `(2/n) = 1` iff
`n ≡ ±1` modulo `8`, for odd `n`. -/
theorem jacobi_supplements {n : ℕ} (hn : Odd n) :
    (jacobiSym (-1) n = if n % 4 = 1 then 1 else -1) ∧
      (jacobiSym 2 n = 1 ↔ n % 8 = 1 ∨ n % 8 = 7) := by
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  constructor
  · rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_eq_if_mod_four]
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h <;> simp [h, h2]
  · rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight]
    have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h, h2]

/-- **Row 11.6.10, last sentence.** For `c = 0` the right side of the `θ` law is `θ(τ)`. -/
theorem theta_law_of_c_eq_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (τ : ℍ) :
    nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * thetaZero (τ : ℂ) =
      thetaZero (τ : ℂ) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.det_coe
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, h⟩ | ⟨-, h⟩
  · simp [nuTheta, epsD, extJacobiSym, hc, h, sqrtBranch]
  · have hs : sqrtBranch (-1) = I := MockTheta.LerchSums.sqrtBranch_neg_one
    simp [nuTheta, epsD, extJacobiSym, hc, h, hs]

/-- **Row 11.7.9, second equality.** On `Γ(2N²M)` (`N` even) `ν_θ(γ) = (c/d)`. -/
theorem monomial_principal_symbol (m : ThetaMonomial) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * m.N ^ 2 * m.scaleLcm)) :
    nuTheta γ = (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) := by
  have h4 : 4 ∣ 2 * m.N ^ 2 * m.scaleLcm := by
    obtain ⟨b, hb⟩ := m.hN_even
    exact ⟨2 * b ^ 2 * m.scaleLcm, by rw [hb]; ring⟩
  have h1 : ((γ 1 1 : ℤ) : ZMod (2 * m.N ^ 2 * m.scaleLcm)) = 1 :=
    ((CongruenceSubgroup.Gamma_mem).mp hγ).2.2.2
  have h2 : ((4 : ℕ) : ℤ) ∣ γ 1 1 - 1 := by
    have h3 : ((γ 1 1 - 1 : ℤ) : ZMod (2 * m.N ^ 2 * m.scaleLcm)) = 0 := by
      push_cast; rw [h1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact (Int.natCast_dvd_natCast.mpr h4).trans h3
  have : γ 1 1 % 4 = 1 := by push_cast at h2; omega
  simp [nuTheta, epsD, this]

end MockTheta.FifthOrderVector.Theta

namespace MockTheta.ThirdSeventhVectors.Third

/-- **Rows 12.6.2, 12.7.2 and 12.8.3, unconditional.** The laws for the completions of `χ`, `ρ`
(on `Γ(1296)`), `φ`, `ψ` (on `Γ(864)`) and `ν` (on `Γ(864)`), formed from the concrete `ĥ_f` and
`ĥ_ω` of Corollary 12.4.2. -/
theorem chi_rho_phi_psi_nu_principal :
    (∀ γ ∈ CongruenceSubgroup.Gamma 1296, ∀ τ : ℍ,
      slashHalf (fun τ ↦ (1 / 4 : ℂ) * hHat_f τ + (3 / 4 : ℂ) * E_chi τ) γ τ =
        nuTheta γ * ((1 / 4 : ℂ) * hHat_f τ + (3 / 4 : ℂ) * E_chi τ) ∧
      slashHalf (fun τ ↦ (3 / 2 : ℂ) * E_rho τ - (1 / 2 : ℂ) * hHat_omega τ) γ τ =
        nuTheta γ * ((3 / 2 : ℂ) * E_rho τ - (1 / 2 : ℂ) * hHat_omega τ)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ,
      slashHalf (fun τ ↦ (1 / 2 : ℂ) * (ee (1 / 48) * hHat_f (addHalfUHP τ) + E_b τ)) γ τ =
        nuTheta γ * ((1 / 2 : ℂ) * (ee (1 / 48) * hHat_f (addHalfUHP τ) + E_b τ)) ∧
      slashHalf (fun τ ↦ (1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * hHat_f (addHalfUHP τ))) γ τ =
        nuTheta γ * ((1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * hHat_f (addHalfUHP τ))) ∧
      slashHalf (fun τ ↦ E_nu τ - hHat_omega (scaleUHP 2 (by norm_num) τ)) γ τ =
        nuTheta γ * (E_nu τ - hHat_omega (scaleUHP 2 (by norm_num) τ))) := by
  obtain ⟨-, hf, ho⟩ := f_omega_principal
  have h1 := chi_rho_principal hHat_f (fun τ ↦ hHat_f τ - ee (-(1 / 24 : ℂ) * (τ : ℂ)) *
    MockTheta.SeventeenFunctions.ThirdLocal.thirdF (ee (τ : ℂ))) hHat_omega
    (fun τ ↦ hHat_omega τ - ee ((2 / 3 : ℂ) * (τ : ℂ)) *
      MockTheta.SeventeenFunctions.ThirdLocal.thirdOmega (ee (τ : ℂ)))
    (fun τ ↦ by ring) hf (fun τ ↦ by ring) ho
  have h2 := phi_psi_principal hHat_f (fun τ ↦ hHat_f τ - ee (-(1 / 24 : ℂ) * (τ : ℂ)) *
    MockTheta.SeventeenFunctions.ThirdLocal.thirdF (ee (τ : ℂ))) (fun τ ↦ by ring) hf
  have h3 := nu_principal hHat_omega (fun τ ↦ hHat_omega τ - ee ((2 / 3 : ℂ) * (τ : ℂ)) *
      MockTheta.SeventeenFunctions.ThirdLocal.thirdOmega (ee (τ : ℂ))) (fun τ ↦ by ring) ho
  exact ⟨fun γ hγ τ ↦ h1.2.2 γ hγ τ, fun γ hγ τ ↦
    ⟨(h2.2.2 γ hγ τ).1, (h2.2.2 γ hγ τ).2, h3.2 γ hγ τ⟩⟩

end MockTheta.ThirdSeventhVectors.Third
