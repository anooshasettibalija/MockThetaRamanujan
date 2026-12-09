import MockTheta.HarmonicMaass.Defs

/-!
# The total symbols `ε_d`, `(c/d)`, `ν_θ` and the slash on `Γ₀(4)`

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms (Definition 9.2.3, `p8:def:slash`); also `FifthOrderVector`
(Chapter 11), §11.6 (`ν_θ`, row 11.6.5).

The Lean functions `epsD`, `extJacobiSym`, `nuTheta` and `slash` are total.
This file proves that they agree with the definitions of the paper, which are made only for odd
`d` and `γ ∈ Γ₀(4)`. Outside `Γ₀(4)` the Lean functions have values without mathematical meaning,
e.g. `nuTheta S = -i`.

## Main declarations
* `MockTheta.FifthOrderVector.Theta.odd_and_coprime_of_mem_Gamma0_four` — `d` is odd and coprime to `c` on `Γ₀(4)`.
* `MockTheta.FifthOrderVector.Theta.epsD_of_odd` — `ε_d` for odd `d`.
* `MockTheta.FifthOrderVector.Theta.extJacobiSym_eq_one_or_neg_one` — `(c/d) = ±1` for coprime `c, d`.
* `MockTheta.FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four` — `ν_θ(γ)` on `Γ₀(4)` in terms of `(c/d)` and `ε_d`.
* `MockTheta.HarmonicMaass.slash_of_even`, `MockTheta.HarmonicMaass.slash_of_odd_Gamma0_four` — the slash in integral and half-integral weight.
* `MockTheta.HarmonicMaass.slashFactor_one_eq_inv_nuTheta` — the weight-`1/2` slash factor is `ν_θ⁻¹` on `Γ₀(4)`.

## Numbered statements
None; this file proves agreement lemmas for definitions of rows 9.2.3 and 11.6.5 declared
elsewhere. No existing declaration is changed.
-/

open Complex
open scoped MatrixGroups

namespace MockTheta.FifthOrderVector.Theta

/-- For `γ ∈ Γ₀(4)`: `d` is odd and prime to `c`. -/
theorem odd_and_coprime_of_mem_Gamma0_four {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    (4 : ℤ) ∣ γ 1 0 ∧ Odd (γ 1 1) ∧ IsCoprime (γ 1 0) (γ 1 1) := by
  have hc : (4 : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.det_coe
  refine ⟨hc, ?_, ⟨-γ 0 1, γ 0 0, by linarith⟩⟩
  obtain ⟨k, hk⟩ := hc
  rw [← Int.not_even_iff_odd]
  rintro ⟨m, hm⟩
  rw [hk, hm] at hdet
  have : 2 * (γ 0 0 * m - 2 * (γ 0 1 * k)) = 1 := by linear_combination hdet
  omega

/-- `ε_d` for odd `d` (`p13:def:extsymbol`): the only two residues are `1` and `3` modulo `4`,
with values `1` and `i`; and (E1): `ε_d² = ±1`. -/
theorem epsD_of_odd {d : ℤ} (hd : Odd d) :
    (d % 4 = 1 ∧ epsD d = 1 ∧ epsD d ^ 2 = 1) ∨
      (d % 4 = 3 ∧ epsD d = I ∧ epsD d ^ 2 = -1) := by
  obtain ⟨k, rfl⟩ := hd
  have : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases this with h | h
  · left; simp [epsD, h]
  · right; simp [epsD, h]

/-- The two cases of the extended symbol in `p13:def:extsymbol`. -/
theorem extJacobiSym_cases (c d : ℤ) :
    ((0 ≤ c ∨ 0 < d) → extJacobiSym c d = jacobiSym c d.natAbs) ∧
      ((c < 0 ∧ d < 0) → extJacobiSym c d = -jacobiSym c d.natAbs) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [extJacobiSym, h]⟩
  rw [extJacobiSym, ite_eq_right (by omega)]

/-- For coprime `c`, `d` the extended symbol is `±1`. -/
theorem extJacobiSym_eq_one_or_neg_one {c d : ℤ} (h : IsCoprime c d) :
    extJacobiSym c d = 1 ∨ extJacobiSym c d = -1 := by
  have hg : c.gcd (d.natAbs : ℤ) = 1 := by
    have := Int.isCoprime_iff_gcd_eq_one.mp h
    simpa [Int.gcd, Int.natAbs_abs] using this
  have hj := jacobiSym.eq_one_or_neg_one hg
  unfold extJacobiSym
  split_ifs
  · rcases hj with h | h <;> simp [h]
  · exact hj

/-- On `Γ₀(4)`, `ν_θ(γ)` is the paper's `ε_d⁻¹ (c/d)`, with `d` odd and prime to `c`, `ε_d ∈ {1, i}`
according to `d` modulo `4`, and `(c/d) = ±1`; in particular `|ν_θ(γ)| = 1`. -/
theorem nuTheta_of_mem_Gamma0_four {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 1 1) ∧ IsCoprime (γ 1 0) (γ 1 1) ∧
      nuTheta γ = (epsD (γ 1 1))⁻¹ * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ∧
      (γ 1 1 % 4 = 1 → nuTheta γ = (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)) ∧
      (γ 1 1 % 4 = 3 → nuTheta γ = -I * (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)) ∧
      ‖nuTheta γ‖ = 1 := by
  obtain ⟨-, hodd, hco⟩ := odd_and_coprime_of_mem_Gamma0_four hγ
  refine ⟨hodd, hco, rfl, fun h ↦ by simp [nuTheta, epsD, h],
    fun h ↦ by simp [nuTheta, epsD, h], ?_⟩
  rw [nuTheta, norm_mul, norm_inv]
  rcases epsD_of_odd hodd with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
    rcases extJacobiSym_eq_one_or_neg_one hco with h' | h' <;> simp [h, h']

end MockTheta.FifthOrderVector.Theta

namespace MockTheta.HarmonicMaass

open MockTheta.FifthOrderVector.Theta

/-- Integral weight `k` (`k2 = 2k`): on all of `SL₂(ℤ)`, `slash` is `(cτ+d)^{-k} f(γτ)`. -/
theorem slash_of_even (k : ℤ) (f : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) :
    slash (2 * k) f γ τ = jAut γ τ ^ (-k) * f (mob γ τ) := by
  have he : Even (2 * k) := even_two_mul k
  have hk : -(((2 * k : ℤ) : ℂ) / 2) = ((-k : ℤ) : ℂ) := by push_cast; ring
  rw [slash, slashFactor, ite_eq_left he, one_mul, hk, Complex.cpow_intCast]

/-- Half-integral weight `k2 / 2` (`k2` odd) and `γ ∈ Γ₀(4)`: `slash` is the paper's
`(c/d) ε_d^{2k} (cτ+d)^{-k} f(γτ)` with `d` odd and prime to `c`, and the factor is unitary. -/
theorem slash_of_odd_Gamma0_four {k2 : ℤ} (hk : Odd k2) (f : ℂ → ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (τ : ℂ) :
    Odd (γ 1 1) ∧ IsCoprime (γ 1 0) (γ 1 1) ∧
      slash k2 f γ τ = (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) * epsD (γ 1 1) ^ k2 *
        (jAut γ τ ^ (-((k2 : ℂ) / 2)) * f (mob γ τ)) ∧
      ‖slashFactor k2 γ‖ = 1 := by
  obtain ⟨-, hodd, hco⟩ := odd_and_coprime_of_mem_Gamma0_four hγ
  have hne : ¬Even k2 := Int.not_even_iff_odd.mpr hk
  refine ⟨hodd, hco, by rw [slash, slashFactor, ite_eq_right hne], ?_⟩
  rw [slashFactor, ite_eq_right hne, norm_mul, norm_zpow]
  rcases epsD_of_odd hodd with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
    rcases extJacobiSym_eq_one_or_neg_one hco with h' | h' <;> simp [h, h']

/-- In weight `1/2` the slash factor on `Γ₀(4)` is the inverse of the theta multiplier. -/
theorem slashFactor_one_eq_inv_nuTheta {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    slashFactor 1 γ = (nuTheta γ)⁻¹ := by
  obtain ⟨-, -, hco⟩ := odd_and_coprime_of_mem_Gamma0_four hγ
  rw [slashFactor, ite_eq_right (by decide), nuTheta, mul_inv, inv_inv, zpow_one]
  rcases extJacobiSym_eq_one_or_neg_one hco with h' | h' <;> simp [h']

end MockTheta.HarmonicMaass
