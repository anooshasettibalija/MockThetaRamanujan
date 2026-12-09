/-
Copyright (c) 2026 MockTheta Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MockTheta Contributors
-/
import MockTheta.Counterparts.LerchBundleEulerianExplicitLevel
import MockTheta.HarmonicMaass.FullClauses
import MockTheta.HarmonicMaass.Symbols
import MockTheta.HarmonicMaass.DilatedCompletionsR3

/-!
# Harmonic Maass form spaces with a Dirichlet character

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms (Definition 9.2.4, `p8:def:hmf`, l. 24529 and the
Nebentypus clause l. 24543–24544), §9.3 The ξ-operator and shadows (Proposition 9.3.3,
`p8:prop:xishadow`, l. 24813–24827).

Harmonic Maass forms with a Mathlib Dirichlet character `χ : DirichletCharacter ℂ N`
(`MulChar (ZMod N) ℂ`) as Nebentypus, compared with the existing definitions that take an
arbitrary `χ : ℤ → ℂ`.

## Main declarations
* `dirichletToInt` — `fun d : ℤ ↦ χ (d : ZMod N)`, with its character laws.
* `HarmonicMaassFormNebentypus`, `HarmonicMaassFormDirichlet` (and the `MG` versions) — the spaces of Definition 9.2.4 for `Γ₀(N)`, resp. `Γ ∈ {Γ₀(N), Γ₁(N)}`.
* `HarmonicMaassFormNebentypus_eq_HarmonicMaassForm`, `HarmonicMaassFormDirichlet_gamma1_eq` — equality with the existing spaces; on `Γ₁(N)` every character acts trivially.
* `range_dirichletToInt_ssubset_unitNorm` — Dirichlet characters form a strict subset of the unitarity-only guard.
* `exists_guarded_space_ne_all_dirichlet_gamma1` — a degenerate space-level separation (see below).
* `thetaZero_two_mul_mem_HarmonicMaassFormNebentypus`, `dilatedCompletion_mem_HarmonicMaassFormDirichlet` — non-vacuity witnesses.
* `xi_of_harmonic_nebentypus`, `xi_of_harmonic_dirichlet_complete` — Proposition 9.3.3 for these spaces.

## Numbered statements
None; this file adds versions of rows 9.2.4 and 9.3.3 with a Dirichlet character, which are
declared elsewhere.

## Contents

1. **Integer evaluation of Dirichlet characters (`dirichletToInt`) and character laws:**
   - `MockTheta.HarmonicMaass.dirichletToInt` (`fun d : ℤ ↦ χ (d : ZMod N)`);
   - `dirichletToInt_periodic`, `dirichletToInt_mul`, `dirichletToInt_one`,
     `dirichletToInt_eq_zero_iff`, `dirichletToInt_eq_zero_of_not_isCoprime`,
     `dirichletToInt_norm_eq_one`, `dirichletToInt_injective`,
     `dirichletToInt_one_char_of_isCoprime`, and `dirichletToInt_eq_one_of_mem_Gamma1`.

2. **Genuine Nebentypus harmonic Maass form spaces (`9.2.4`, TeX l. `24529–24545`):**
   - `HarmonicMaassFormNebentypus` and `HarmonicMaassFormMGNebentypus` on `Γ₀(N)` with
     `[NeZero N]`, `Odd k2 → 4 ∣ N`, and `χ : DirichletCharacter ℂ N`;
   - `HarmonicMaassFormDirichlet` and `HarmonicMaassFormMGDirichlet` covering both TeX groups
     `Γ ∈ {Γ₀(N), Γ₁(N)}` with `χ : DirichletCharacter ℂ N` (and proving that on `Γ₁(N)` every
     `χ : DirichletCharacter ℂ N` acts trivially since `(γ 1 1 : ZMod N) = 1`, collapsing
     automatically to `HarmonicMaassForm k2 (Γ₁ N) 1`).

3. **Exact agreement and inclusion theorems:**
   - Exact set equality with `HarmonicMaassForm`, `HarmonicMaassFormMG`,
     `Extras.Guarded2.HarmonicMaassFormGuarded`, `Extras.Guarded2.HarmonicMaassFormMGGuarded`,
     and `harmonicSpace ((k2 : ℝ) / 2) Γ (fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor k2 γ)`
     at the same `(group, weight, dirichletToInt χ)`;
   - Inclusion `HarmonicMaassFormNebentypus ⊆ HarmonicMaassFormMGNebentypus` (and for
     `HarmonicMaassFormDirichlet`, matching TeX l. `24540–24541`).

4. **Non-vacuity witnesses and strict separation from the bare `ℤ → ℂ` unitarity guard:**
   - Half-integral weight `1/2` (`k2 = 1`, `Odd 1`) witnesses on `Γ₀(4)` (`θ(τ)` with `χ = 1`)
     and on `Γ₀(8)` (`θ(2τ)` with the nontrivial primitive quadratic character
     `chi8C : DirichletCharacter ℂ 8`, `chi8C ≠ 1`), plus the genuinely non-holomorphic
     (`ξ_{1/2} ≠ 0`) mock-theta completions `ĥ_{M, L}` on `Γ₁(L²)` for all 20 functions;
   - Strict subset inclusion
     `Set.range (dirichletToInt (N := N)) ⊂ {χ₀ : ℤ → ℂ | ∀ d, IsCoprime d N → ‖χ₀ d‖ = 1}`
     for every `[NeZero N]`, explicit `N = 4` witnesses failing vanishing on non-units
     (`fun _ ↦ 1` at `d = 2`), periodicity mod `4` (`fun d ↦ if d = 5 then -1 else 1`, even
     restricted to `{γ 1 1 | γ ∈ Γ₁(4) ≤ Γ₀(4)}`), and multiplicativity
     (`fun d ↦ if d % 4 = 3 then I else ...`), and a `HarmonicMaassFormGuarded` space on
     `Γ₁(4)` not equal to `HarmonicMaassFormDirichlet` for *any* `χ : DirichletCharacter ℂ 4`.
     This last separation is **degenerate**: every member of that guarded space vanishes on
     the upper half-plane (see `exists_guarded_space_ne_all_dirichlet_gamma1`).

5. **Direct instantiation of Proposition `9.3.3` (`xi_of_harmonic_nebentypus` and
   `xi_of_harmonic_dirichlet_complete`):**
   - Derives unitarity on units mod `N` automatically from `dirichletToInt_norm_eq_one` with
     zero manual `‖χ d‖ = 1` hypothesis, while retaining `Odd (4 - k2) → 4 ∣ N`.

## Comparison with existing definitions (stronger vs. equal vs. different)

* **For a fixed genuine character `χ : DirichletCharacter ℂ N` (and valid `(k2, N, Γ)` with
  `[NeZero N]`, `Odd k2 → 4 ∣ N`, `Γ ∈ {Γ₀(N), Γ₁(N)}`): EQUAL as sets of functions `ℂ → ℂ`.**
  `HarmonicMaassFormNebentypus k2 N hN4 χ` is `rfl`-equal to
  `HarmonicMaassForm k2 (CongruenceSubgroup.Gamma0 N) (dirichletToInt χ)` and to
  `Extras.Guarded2.HarmonicMaassFormGuarded` instantiated at `dirichletToInt χ`, and is equal as
  a set to `harmonicSpace ((k2 : ℝ) / 2) (CongruenceSubgroup.Gamma0 N)` with multiplier
  `fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor k2 γ`
  (`HarmonicMaassFormNebentypus_eq_HarmonicMaassForm`, `HarmonicMaassFormNebentypus_eq_Guarded`,
  `HarmonicMaassFormNebentypus_eq_harmonicSpace`). Note that `[NeZero N]` (`N ≥ 1`) and
  `_hN4 : Odd k2 → 4 ∣ N` are type-level domain guards restricting `(k2, N)` to TeX's domain
  (ensuring `(Γ₀(N)).FiniteIndex` and `Odd k2 → Γ ≤ Γ₀(4)` so `slash k2` is never evaluated on
  even lower-right entries in half-integral weight).
* **As a parameter/domain constraint on `χ`: STRICTLY STRONGER (narrower parameter class) than
  both `HarmonicMaassForm` and `HarmonicMaassFormGuarded`.** At the level of spaces only a
  degenerate separation is proved (see below).
  `HarmonicMaassForm` accepts arbitrary `χ₀ : ℤ → ℂ`, and `HarmonicMaassFormGuarded`
  only requires `∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ₀ d‖ = 1` via an unused proof argument. Taking
  `χ : DirichletCharacter ℂ N` directly enforces periodicity modulo `N`, complete
  multiplicativity, `χ 1 = 1`, vanishing on non-units modulo `N`, and unitarity on units modulo
  `N` by type: `dirichletToInt` injects `DirichletCharacter ℂ N` as a strict subset of
  `{χ₀ : ℤ → ℂ | ∀ d, IsCoprime d (N : ℤ) → ‖χ₀ d‖ = 1}` (`range_dirichletToInt_ssubset_unitNorm`),
  and on `Γ₁(4)` (`k2 = 0`) the old unitarity guard admits a space not equal to
  `HarmonicMaassFormDirichlet` for any `χ : DirichletCharacter ℂ 4`
  (`exists_guarded_space_ne_all_dirichlet_gamma1`). That separation is **degenerate**: the
  guarded space used (`χ₀ d = if d = 5 then -1 else 1`) is `{f | f = 0 on the upper half-plane}`
  (with `γ₅ = [[1,1],[4,5]] = U·T`, `U = [[1,0],[4,1]]`, `T = [[1,1],[0,1]]` in `Γ₁(4)`, both
  with `d = 1`, weight `0` gives `f = -f` on `ℍ`), so it only shows
  `{f | f = 0 on ℍ} ≠ HarmonicMaassFormDirichlet 0 4 _ Γ₁(4) _ χ` (the constant `1` lies in the
  latter). No non-zero guarded space differing from every Dirichlet space is exhibited.

No existing declaration is modified.
-/

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane

namespace MockTheta.HarmonicMaass

open MockTheta.FifthOrderVector.Theta (ee thetaZero nuTheta odd_and_coprime_of_mem_Gamma0_four)

/-! ============================================================================
    SECTION 1 — Integer evaluation of `DirichletCharacter ℂ N` and character laws
    ============================================================================ -/

/-- The integer-argument Nebentypus map `d ↦ χ (d : ZMod N)` induced by a genuine Mathlib
Dirichlet character `χ : DirichletCharacter ℂ N` (`MulChar (ZMod N) ℂ`). -/
def dirichletToInt {N : ℕ} (χ : DirichletCharacter ℂ N) : ℤ → ℂ :=
  fun d ↦ χ (d : ZMod N)

@[simp]
theorem dirichletToInt_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) :
    dirichletToInt χ d = χ (d : ZMod N) :=
  rfl

/-- Periodicity modulo `N`: `dirichletToInt χ (d + N) = dirichletToInt χ d`. -/
theorem dirichletToInt_periodic {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) :
    dirichletToInt χ (d + N) = dirichletToInt χ d := by
  simp [dirichletToInt]

/-- Complete multiplicativity on `ℤ`:
`dirichletToInt χ (a * b) = dirichletToInt χ a * dirichletToInt χ b`. -/
theorem dirichletToInt_mul {N : ℕ} (χ : DirichletCharacter ℂ N) (a b : ℤ) :
    dirichletToInt χ (a * b) = dirichletToInt χ a * dirichletToInt χ b := by
  simp [dirichletToInt, map_mul]

/-- Normalization at `1`: `dirichletToInt χ 1 = 1`. -/
@[simp]
theorem dirichletToInt_one {N : ℕ} (χ : DirichletCharacter ℂ N) :
    dirichletToInt χ 1 = 1 := by
  simp [dirichletToInt]

/-- Exact vanishing characterization: `dirichletToInt χ d = 0 ↔ ¬ IsCoprime d (N : ℤ)`. -/
theorem dirichletToInt_eq_zero_iff {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) :
    dirichletToInt χ d = 0 ↔ ¬ IsCoprime d (N : ℤ) :=
  DirichletCharacter.apply_eq_zero_iff χ d

/-- Vanishing on integers not coprime to `N`: `¬ IsCoprime d (N : ℤ) → dirichletToInt χ d = 0`. -/
theorem dirichletToInt_eq_zero_of_not_isCoprime {N : ℕ} (χ : DirichletCharacter ℂ N) {d : ℤ}
    (hd : ¬ IsCoprime d (N : ℤ)) :
    dirichletToInt χ d = 0 :=
  (DirichletCharacter.apply_eq_zero_iff χ d).mpr hd

/-- Unitarity on integers coprime to `N`: `IsCoprime d (N : ℤ) → ‖dirichletToInt χ d‖ = 1`. -/
theorem dirichletToInt_norm_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {d : ℤ}
    (hd : IsCoprime d (N : ℤ)) :
    ‖dirichletToInt χ d‖ = 1 := by
  simpa [dirichletToInt] using DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfIsCoprime d hd)

/-- `dirichletToInt` is injective: distinct Dirichlet characters modulo `N` induce distinct
functions `ℤ → ℂ`. -/
theorem dirichletToInt_injective {N : ℕ} :
    Function.Injective (dirichletToInt (N := N)) := by
  intro χ₁ χ₂ h
  apply MulChar.ext'
  intro x
  obtain rfl | hN := eq_or_ne N 0
  · exact congrFun h x
  · have : NeZero N := ⟨hN⟩
    have hx := congrFun h (x.val : ℤ)
    simpa [dirichletToInt] using hx

/-- The trivial Dirichlet character `1 : DirichletCharacter ℂ N` evaluates to `1` at every integer
coprime to `N`. -/
theorem dirichletToInt_one_char_of_isCoprime {N : ℕ} {d : ℤ} (hd : IsCoprime d (N : ℤ)) :
    dirichletToInt (1 : DirichletCharacter ℂ N) d = 1 := by
  simpa [dirichletToInt] using MulChar.one_apply_coe (ZMod.unitOfIsCoprime d hd)

/-- Every matrix `γ ∈ Γ₁(N)` has `(γ 1 1 : ZMod N) = 1`, so *every* `χ : DirichletCharacter ℂ N`
evaluates to `1` on `γ 1 1`. -/
theorem dirichletToInt_eq_one_of_mem_Gamma1 {N : ℕ} (χ : DirichletCharacter ℂ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    dirichletToInt χ (γ 1 1) = 1 := by
  have hd : (γ 1 1 : ZMod N) = 1 := ((CongruenceSubgroup.Gamma1_mem N γ).mp hγ).2.1
  simp [dirichletToInt, hd]

private lemma gamma_entry_isCoprime {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    (N : ℤ) ∣ γ 1 0 ∧ IsCoprime (γ 1 1) (N : ℤ) := by
  have hdvd : (N : ℤ) ∣ γ 1 0 := by
    rcases hΓ with rfl | rfl
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp
        ((CongruenceSubgroup.Gamma0_mem).mp hγ)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp
        ((CongruenceSubgroup.Gamma1_mem N γ).mp hγ).2.2
  obtain ⟨t, ht⟩ := hdvd
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  exact ⟨⟨t, ht⟩, ⟨γ 0 0, -(γ 0 1 * t), by rw [ht] at hdet; linear_combination hdet⟩⟩

/-! ============================================================================
    SECTION 2 — Genuine Nebentypus Harmonic Maass Form Spaces (Row 9.2.4)
    ============================================================================ -/

/-- **Definition 9.2.4 (`p8:def:hmf`, TeX l. `24529` and l. `24543–24544`, `Γ₀(N)` Nebentypus).**
Weight `k = k2 / 2` harmonic Maass forms `H_k(Γ₀(N), χ)` on `Γ₀(N)` (`N ≥ 1` via `[NeZero N]`,
`4 ∣ N` when `k ∈ 1/2 + ℤ` via `Odd k2 → 4 ∣ N`) with a genuine Mathlib Dirichlet character
`χ : DirichletCharacter ℂ N`:
(i) smooth on `ℍ` and `f |_k γ = χ(d) f` for all `γ ∈ Γ₀(N)`;
(ii) `Δ_k f = 0` on `ℍ`;
(iii) finite exponential principal part with `O(e^{-ε v})` decay at every cusp. -/
def HarmonicMaassFormNebentypus (k2 : ℤ) (N : ℕ) [NeZero N]
    (_hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt ((k2 : ℝ) / 2) f A P)}

/-- **Definition 9.2.4 (`p8:def:hmf`, TeX l. `24539–24544`, manageable growth on `Γ₀(N)`).**
The larger space `𝓗_k(Γ₀(N), χ)` of weight `k = k2 / 2` harmonic Maass forms of manageable
growth `O(e^{ε v})` at every cusp on `Γ₀(N)` with genuine Dirichlet character
`χ : DirichletCharacter ℂ N`. -/
def HarmonicMaassFormMGNebentypus (k2 : ℤ) (N : ℕ) [NeZero N]
    (_hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), GrowthCondAt ((k2 : ℝ) / 2) f A)}

/-- **Definition 9.2.4 (`p8:def:hmf`, TeX l. `24529–24545`, unified for `Γ₀(N)` and `Γ₁(N)`).**
Weight `k = k2 / 2` harmonic Maass forms on `Γ ∈ {Γ₀(N), Γ₁(N)}` (`[NeZero N]`,
`Odd k2 → 4 ∣ N`) with `χ : DirichletCharacter ℂ N`. On `Γ₀(N)` this is `H_k(Γ₀(N), χ)`
(`HarmonicMaassFormNebentypus`); on `Γ₁(N)`, `(γ 1 1 : ZMod N) = 1` forces `χ (γ 1 1) = 1` for
every `χ`, yielding `H_k(Γ₁(N))` (`HarmonicMaassFormDirichlet_gamma1_eq`). -/
def HarmonicMaassFormDirichlet (k2 : ℤ) (N : ℕ) [NeZero N]
    (_hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (_hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ Γ, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt ((k2 : ℝ) / 2) f A P)}

/-- **Definition 9.2.4 (`p8:def:hmf`, TeX l. `24539–24545`, manageable growth on `Γ₀`/`Γ₁`).**
Manageable-growth harmonic Maass forms `𝓗_k(Γ, χ)` for `Γ ∈ {Γ₀(N), Γ₁(N)}` and
`χ : DirichletCharacter ℂ N`. -/
def HarmonicMaassFormMGDirichlet (k2 : ℤ) (N : ℕ) [NeZero N]
    (_hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (_hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) : Set (ℂ → ℂ) :=
  {f | ContDiffOn ℝ ∞ f uhp ∧
    (∀ γ ∈ Γ, ∀ τ ∈ uhp, slash k2 f γ τ = χ (γ 1 1) * f τ) ∧
    (∀ τ ∈ uhp, hyperbolicLaplacian ((k2 : ℝ) / 2) f τ = 0) ∧
    (∀ A : SL(2, ℤ), GrowthCondAt ((k2 : ℝ) / 2) f A)}

/-! ============================================================================
    SECTION 3 — Exact agreement and inclusion theorems
    ============================================================================ -/

/-- Exact set equality of `HarmonicMaassFormNebentypus` with `HarmonicMaassForm` at
`(k2, Γ₀(N), dirichletToInt χ)` for any fixed `χ : DirichletCharacter ℂ N`. -/
theorem HarmonicMaassFormNebentypus_eq_HarmonicMaassForm (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormNebentypus k2 N hN4 χ =
      HarmonicMaassForm k2 (CongruenceSubgroup.Gamma0 N) (dirichletToInt χ) :=
  rfl

/-- Exact set equality of `HarmonicMaassFormMGNebentypus` with `HarmonicMaassFormMG` at
`(k2, Γ₀(N), dirichletToInt χ)` for any fixed `χ : DirichletCharacter ℂ N`. -/
theorem HarmonicMaassFormMGNebentypus_eq_HarmonicMaassFormMG (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormMGNebentypus k2 N hN4 χ =
      HarmonicMaassFormMG k2 (CongruenceSubgroup.Gamma0 N) (dirichletToInt χ) :=
  rfl

/-- Exact set equality of `HarmonicMaassFormDirichlet` with `HarmonicMaassForm` at
`(k2, Γ, dirichletToInt χ)`. -/
theorem HarmonicMaassFormDirichlet_eq_HarmonicMaassForm (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 Γ hΓ χ =
      HarmonicMaassForm k2 Γ (dirichletToInt χ) :=
  rfl

/-- Exact set equality of `HarmonicMaassFormMGDirichlet` with `HarmonicMaassFormMG` at
`(k2, Γ, dirichletToInt χ)`. -/
theorem HarmonicMaassFormMGDirichlet_eq_HarmonicMaassFormMG (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormMGDirichlet k2 N hN4 Γ hΓ χ =
      HarmonicMaassFormMG k2 Γ (dirichletToInt χ) :=
  rfl

/-- Specialization of `HarmonicMaassFormDirichlet` to `Γ₀(N)` recovers
`HarmonicMaassFormNebentypus`. -/
theorem HarmonicMaassFormDirichlet_gamma0_eq (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 (CongruenceSubgroup.Gamma0 N) (Or.inl rfl) χ =
      HarmonicMaassFormNebentypus k2 N hN4 χ :=
  rfl

/-- On `Γ₁(N)`, *every* `χ : DirichletCharacter ℂ N` gives the exact trivial-Nebentypus space
`HarmonicMaassForm k2 (Γ₁ N) 1` (`H_k(Γ₁(N))` of TeX l. `24529`), because `(γ 1 1 : ZMod N) = 1`
for all `γ ∈ Γ₁(N)`. -/
theorem HarmonicMaassFormDirichlet_gamma1_eq (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 (CongruenceSubgroup.Gamma1 N) (Or.inr rfl) χ =
      HarmonicMaassForm k2 (CongruenceSubgroup.Gamma1 N) 1 := by
  ext f
  simp only [HarmonicMaassFormDirichlet, HarmonicMaassForm, Set.mem_ofPred_eq, Pi.one_apply]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun γ hγ ↦ ?_
  have h1 : χ (γ 1 1 : ZMod N) = 1 := dirichletToInt_eq_one_of_mem_Gamma1 χ hγ
  simp [h1]

/-- For the principal character `1 : DirichletCharacter ℂ N` on `Γ₀(N)`,
`HarmonicMaassFormNebentypus k2 N hN4 1` equals `HarmonicMaassForm k2 (Γ₀ N) 1` (`H_k(Γ₀(N))`
with no Nebentypus, even though `dirichletToInt 1` vanishes on integers not coprime to `N` when
`N > 1`), because every `γ ∈ Γ₀(N)` satisfies `IsCoprime (γ 1 1) N`. -/
theorem HarmonicMaassFormNebentypus_one_eq (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) :
    HarmonicMaassFormNebentypus k2 N hN4 1 =
      HarmonicMaassForm k2 (CongruenceSubgroup.Gamma0 N) 1 := by
  ext f
  simp only [HarmonicMaassFormNebentypus, HarmonicMaassForm, Set.mem_ofPred_eq, Pi.one_apply]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun γ hγ ↦ ?_
  have hcop : IsCoprime (γ 1 1) (N : ℤ) := (gamma_entry_isCoprime (Or.inl rfl) hγ).2
  have h1 : (1 : DirichletCharacter ℂ N) (γ 1 1 : ZMod N) = 1 :=
    dirichletToInt_one_char_of_isCoprime hcop
  simp [h1]

/-- Exact agreement of `HarmonicMaassFormNebentypus` with
`Extras.Guarded2.HarmonicMaassFormGuarded` when instantiated at `dirichletToInt χ` (with
unitarity supplied automatically by `dirichletToInt_norm_eq_one`). -/
theorem HarmonicMaassFormNebentypus_eq_Guarded (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormNebentypus k2 N hN4 χ =
      Extras.Guarded2.HarmonicMaassFormGuarded k2 N (Nat.pos_of_ne_zero (NeZero.ne N)) hN4
        (CongruenceSubgroup.Gamma0 N) (Or.inl rfl) (dirichletToInt χ)
        (fun _ hd ↦ dirichletToInt_norm_eq_one χ hd) :=
  rfl

/-- Exact agreement of `HarmonicMaassFormDirichlet` with
`Extras.Guarded2.HarmonicMaassFormGuarded` for both `Γ₀(N)` and `Γ₁(N)`. -/
theorem HarmonicMaassFormDirichlet_eq_Guarded (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 Γ hΓ χ =
      Extras.Guarded2.HarmonicMaassFormGuarded k2 N (Nat.pos_of_ne_zero (NeZero.ne N)) hN4 Γ hΓ
        (dirichletToInt χ) (fun _ hd ↦ dirichletToInt_norm_eq_one χ hd) :=
  rfl

/-- Exact agreement of `HarmonicMaassFormMGDirichlet` with
`Extras.Guarded2.HarmonicMaassFormMGGuarded`. -/
theorem HarmonicMaassFormMGDirichlet_eq_Guarded (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormMGDirichlet k2 N hN4 Γ hΓ χ =
      Extras.Guarded2.HarmonicMaassFormMGGuarded k2 N (Nat.pos_of_ne_zero (NeZero.ne N)) hN4 Γ hΓ
        (dirichletToInt χ) (fun _ hd ↦ dirichletToInt_norm_eq_one χ hd) :=
  rfl

/-- Exact agreement of `HarmonicMaassFormDirichlet` with the naive-slash `harmonicSpace` of TeX
Remark `p8:rem:cuspconv` (l. `24568–24570`), using `hN4` and `slash_of_odd_Gamma0_four` so that
`slashFactor` is evaluated exclusively on `Γ₀(4)` when `k2` is odd. -/
theorem HarmonicMaassFormDirichlet_eq_harmonicSpace (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 Γ hΓ χ =
      harmonicSpace ((k2 : ℝ) / 2) Γ (fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor k2 γ) := by
  have hsf_norm : ∀ γ ∈ Γ, ‖slashFactor k2 γ‖ = 1 := by
    intro γ hγ
    rcases Int.even_or_odd k2 with heven | hodd
    · simp [slashFactor, ite_eq_left heven]
    · have hdvdN : (N : ℤ) ∣ γ 1 0 := (gamma_entry_isCoprime hΓ hγ).1
      have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr (hN4 hodd)) hdvdN
      exact (slash_of_odd_Gamma0_four hodd (fun _ ↦ 0) hγ4 0).2.2.2
  have hslash_rel : ∀ (f : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ),
      slash k2 f γ τ = slashFactor k2 γ * slashR ((k2 : ℝ) / 2) f γ τ := by
    intro f γ τ
    unfold slash slashR
    congr 3
    push_cast
    ring
  ext f
  simp only [HarmonicMaassFormDirichlet, harmonicSpace, HasWeightMultiplier, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun γ hγ ↦ ?_
  have hcop : IsCoprime (γ 1 1) (N : ℤ) := (gamma_entry_isCoprime hΓ hγ).2
  have hnorm_lam : ‖dirichletToInt χ (γ 1 1) / slashFactor k2 γ‖ = 1 := by
    rw [norm_div, dirichletToInt_norm_eq_one χ hcop, hsf_norm γ hγ, div_one]
  have hsf_ne : slashFactor k2 γ ≠ 0 := by
    intro h0
    have h1 := hsf_norm γ hγ
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  constructor
  · intro h
    refine ⟨hnorm_lam, fun τ' hτ' ↦ ?_⟩
    have h1 := h τ' hτ'
    rw [hslash_rel] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hsf_ne]
    simpa [dirichletToInt, mul_comm] using h1
  · intro h τ hτ
    have h1 := h.2 τ hτ
    rw [hslash_rel, h1]
    field_simp [hsf_ne]
    simp [dirichletToInt, mul_comm]

/-- Exact agreement of `HarmonicMaassFormNebentypus` with `harmonicSpace` on `Γ₀(N)`. -/
theorem HarmonicMaassFormNebentypus_eq_harmonicSpace (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormNebentypus k2 N hN4 χ =
      harmonicSpace ((k2 : ℝ) / 2) (CongruenceSubgroup.Gamma0 N)
        (fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor k2 γ) :=
  HarmonicMaassFormDirichlet_eq_harmonicSpace k2 N hN4
    (CongruenceSubgroup.Gamma0 N) (Or.inl rfl) χ

private lemma norm_ee_ofReal_mul (ν : ℝ) (τ : ℂ) :
    ‖ee ((ν : ℂ) * τ)‖ = Real.exp (2 * π * (-ν) * τ.im) := by
  unfold ee
  rw [Complex.norm_exp]
  refine congrArg Real.exp ?_
  rw [← Complex.ofReal_ofNat 2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, sub_zero, zero_mul, mul_one, zero_sub]
  ring

private lemma finExpSum_eval_growth (P : FinExpSum) :
    ∃ D B : ℝ, 0 < B ∧ ∀ τ : ℂ, 0 ≤ τ.im → ‖P.eval τ‖ ≤ D * Real.exp (B * τ.im) := by
  let Bexp : ℝ := 1 + ∑ ν ∈ P.exps, 2 * π * (-ν)
  have h2pi : (0 : ℝ) ≤ 2 * π := mul_nonneg two_pos.le Real.pi_pos.le
  have hterm_nonneg : ∀ μ ∈ P.exps, 0 ≤ 2 * π * (-μ) := fun μ hμ ↦
    mul_nonneg h2pi (neg_nonneg.mpr (P.exps_nonpos μ hμ))
  have hBpos : 0 < Bexp := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hterm_nonneg)
  refine ⟨∑ ν ∈ P.exps, ‖P.coeff ν‖, Bexp, hBpos, fun τ hv ↦ ?_⟩
  calc ‖P.eval τ‖
      = ‖∑ ν ∈ P.exps, P.coeff ν * ee ((ν : ℂ) * τ)‖ := rfl
    _ ≤ ∑ ν ∈ P.exps, ‖P.coeff ν * ee ((ν : ℂ) * τ)‖ :=
        norm_sum_le P.exps (fun ν ↦ P.coeff ν * ee ((ν : ℂ) * τ))
    _ ≤ ∑ ν ∈ P.exps, ‖P.coeff ν‖ * Real.exp (Bexp * τ.im) := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [norm_mul, norm_ee_ofReal_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg (P.coeff ν))
        have hle_sum : 2 * π * (-ν) ≤ ∑ μ ∈ P.exps, 2 * π * (-μ) :=
          Finset.single_le_sum (f := fun μ : ℝ ↦ 2 * π * (-μ)) hterm_nonneg hν
        exact mul_le_mul_of_nonneg_right
          (hle_sum.trans (le_add_of_nonneg_left zero_le_one)) hv
    _ = (∑ ν ∈ P.exps, ‖P.coeff ν‖) * Real.exp (Bexp * τ.im) :=
        (Finset.sum_mul P.exps (fun ν ↦ ‖P.coeff ν‖) (Real.exp (Bexp * τ.im))).symm

private lemma growth_triangle_aux {u v : ℂ} {C D ε B y : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hB : 0 < B) (hy : 0 < y)
    (hdiff : ‖u - v‖ ≤ C * Real.exp (-ε * y))
    (hP : ‖v‖ ≤ D * Real.exp (B * y)) :
    ‖u‖ ≤ (C + D) * Real.exp (B * y) := by
  have hrem : C * Real.exp (-ε * y) ≤ C * Real.exp (B * y) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    exact le_of_lt ((mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hy).trans (mul_pos hB hy))
  have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    have h := dist_triangle u v 0
    rwa [dist_zero_right, dist_zero_right, dist_eq_norm] at h
  linarith only [htri, hdiff, hP, hrem, add_mul C D (Real.exp (B * y))]

/-- Any cusp expansion with exponential decay (`CuspCondAt`) implies manageable growth
(`GrowthCondAt`, TeX l. `24539–24541`). -/
theorem CuspCondAt.toGrowthCondAt {w : ℝ} {f : ℂ → ℂ} {A : SL(2, ℤ)} {P : FinExpSum}
    (hcusp : CuspCondAt w f A P) : GrowthCondAt w f A := by
  obtain ⟨C, ε, y₀, hε, hy₀, hbd⟩ := hcusp
  obtain ⟨D, B, hBpos, hP⟩ := finExpSum_eval_growth P
  have hy0_im : y₀ ≤ ((y₀ : ℂ) * I).im := by simp
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hbd ((y₀ : ℂ) * I) hy0_im)) (Real.exp_pos _)
  refine ⟨C + D, B, y₀, hBpos, hy₀, fun τ hτ ↦ ?_⟩
  have hv_pos : 0 < τ.im := lt_of_lt_of_le one_pos (hy₀.trans hτ)
  exact growth_triangle_aux hC0 hε hBpos hv_pos (hbd τ hτ) (hP τ hv_pos.le)

/-- Every harmonic Maass form in `HarmonicMaassFormDirichlet` has manageable growth
(`H_k(Γ, χ) ⊆ 𝓗_k(Γ, χ)`, TeX l. `24539–24541`). -/
theorem HarmonicMaassFormDirichlet_subset_MG (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormDirichlet k2 N hN4 Γ hΓ χ ⊆
      HarmonicMaassFormMGDirichlet k2 N hN4 Γ hΓ χ :=
  fun _ ⟨hcd, hsl, hΔ, hcusp⟩ ↦
    ⟨hcd, hsl, hΔ, fun A ↦ let ⟨_, hP⟩ := hcusp A; hP.toGrowthCondAt⟩

/-- Inclusion `H_k(Γ₀(N), χ) ⊆ 𝓗_k(Γ₀(N), χ)` on `Γ₀(N)`. -/
theorem HarmonicMaassFormNebentypus_subset_MG (k2 : ℤ) (N : ℕ) [NeZero N]
    (hN4 : Odd k2 → 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    HarmonicMaassFormNebentypus k2 N hN4 χ ⊆
      HarmonicMaassFormMGNebentypus k2 N hN4 χ :=
  HarmonicMaassFormDirichlet_subset_MG k2 N hN4
    (CongruenceSubgroup.Gamma0 N) (Or.inl rfl) χ

/-! ============================================================================
    SECTION 4 — Strict separation from the bare `ℤ → ℂ` unitarity guard
                and non-vacuity witnesses
    ============================================================================ -/

/-- The nontrivial primitive quadratic Dirichlet character modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`,
`χ₄(0) = χ₄(2) = 0`), valued in `ℂ`. -/
def chi4C : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The nontrivial primitive quadratic Dirichlet character modulo `8` (`χ₈(±1) = 1`, `χ₈(±3) = -1`,
`χ₈(even) = 0`), valued in `ℂ`. -/
def chi8C : DirichletCharacter ℂ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

theorem chi4C_ne_one : chi4C ≠ 1 := by
  intro h
  have h3 := congr($h 3)
  have h4_val : ZMod.χ₄ 3 = -1 := by decide
  have hl : chi4C 3 = -1 := by
    change ((ZMod.χ₄ 3 : ℤ) : ℂ) = -1
    rw [h4_val]
    norm_num
  have hr : (1 : DirichletCharacter ℂ 4) 3 = 1 :=
    MulChar.one_apply (show IsUnit (3 : ZMod 4) from ⟨⟨3, 3, by decide, by decide⟩, rfl⟩)
  rw [hl, hr] at h3
  norm_num at h3

theorem chi8C_ne_one : chi8C ≠ 1 := by
  intro h
  have h3 := congr($h 3)
  have h8_val : ZMod.χ₈ 3 = -1 := by decide
  have hl : chi8C 3 = -1 := by
    change ((ZMod.χ₈ 3 : ℤ) : ℂ) = -1
    rw [h8_val]
    norm_num
  have hr : (1 : DirichletCharacter ℂ 8) 3 = 1 :=
    MulChar.one_apply (show IsUnit (3 : ZMod 8) from ⟨⟨3, 3, by decide, by decide⟩, rfl⟩)
  rw [hl, hr] at h3
  norm_num at h3

/-- **Strict parameter-class separation for every `N ≥ 1`:**
the image `Set.range (dirichletToInt (N := N))` of genuine `DirichletCharacter ℂ N`s is a
**strict subset** of the bare `ℤ → ℂ` unitarity-on-units guard
`{χ₀ : ℤ → ℂ | ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ₀ d‖ = 1}`. -/
theorem range_dirichletToInt_ssubset_unitNorm (N : ℕ) [NeZero N] :
    Set.range (dirichletToInt (N := N)) ⊂
      {χ₀ : ℤ → ℂ | ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ₀ d‖ = 1} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨χ, rfl⟩ d hd
    exact dirichletToInt_norm_eq_one χ hd
  · intro hEq
    have hmem : (fun _ : ℤ ↦ (-1 : ℂ)) ∈
        {χ₀ : ℤ → ℂ | ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ₀ d‖ = 1} := by
      intro d _; simp
    rw [← hEq] at hmem
    obtain ⟨χ, hχ⟩ := hmem
    have h1 := congrFun hχ 1
    rw [dirichletToInt_one] at h1
    norm_num at h1

/-- **Explicit `N = 4` strict-separation witnesses:**
each of the three defining character properties beyond unit-norm on `(ℤ/4ℤ)ˣ` fails for an
explicit `χ₀ : ℤ → ℂ` satisfying `∀ d : ℤ, IsCoprime d 4 → ‖χ₀ d‖ = 1` and `χ₀ 1 = 1`:
1. `fun _ ↦ 1` is periodic mod `4` and completely multiplicative, but fails vanishing at `d = 2`
   and is not `dirichletToInt χ` for any `χ : DirichletCharacter ℂ 4`;
2. `fun d ↦ if d = 5 then -1 else 1` fails periodicity mod `4` (`5 ≡ 1 (mod 4)`), and does not
   even agree with `dirichletToInt χ` on `{γ 1 1 | γ ∈ Γ₁(4)}` (hence nor on
   `{γ 1 1 | γ ∈ Γ₀(4)}`) for any `χ : DirichletCharacter ℂ 4`;
3. `fun d ↦ if d % 4 = 3 then I else if d % 4 = 1 then 1 else 0` is periodic mod `4`, vanishes
   on non-units mod `4`, and has norm `1` on units mod `4`, yet fails multiplicativity
   (`3 * 3 = 9`) and is not `dirichletToInt χ` for any `χ : DirichletCharacter ℂ 4`. -/
theorem exists_unitNorm_not_dirichletCharacter_mod_four :
    ((∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖(fun _ : ℤ ↦ (1 : ℂ)) d‖ = 1) ∧
      ¬ ∃ χ : DirichletCharacter ℂ 4, dirichletToInt χ = fun _ : ℤ ↦ (1 : ℂ)) ∧
    (let χ_nonper : ℤ → ℂ := fun d ↦ if d = 5 then -1 else 1;
      (∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖χ_nonper d‖ = 1) ∧
      (¬ ∃ χ : DirichletCharacter ℂ 4, dirichletToInt χ = χ_nonper) ∧
      (¬ ∃ χ : DirichletCharacter ℂ 4,
        ∀ γ ∈ CongruenceSubgroup.Gamma1 4, dirichletToInt χ (γ 1 1) = χ_nonper (γ 1 1))) ∧
    (let χ_nonmult : ℤ → ℂ := fun d ↦ if d % 4 = 3 then I else if d % 4 = 1 then 1 else 0;
      Function.Periodic χ_nonmult 4 ∧
      (∀ d : ℤ, ¬ IsCoprime d (4 : ℤ) → χ_nonmult d = 0) ∧
      (∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖χ_nonmult d‖ = 1) ∧
      ¬ ∃ χ : DirichletCharacter ℂ 4, dirichletToInt χ = χ_nonmult) := by
  refine ⟨⟨fun _ _ ↦ norm_one, ?_⟩, ?_, ?_⟩
  · rintro ⟨χ, hχ⟩
    have hnotcop : ¬ IsCoprime (2 : ℤ) (4 : ℤ) := by
      rintro ⟨u, v, huv⟩; omega
    have h2 := congrFun hχ 2
    rw [dirichletToInt_eq_zero_of_not_isCoprime χ hnotcop] at h2
    exact zero_ne_one h2
  · intro χ_nonper
    have hnorm : ∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖χ_nonper d‖ = 1 := by
      intro d _
      dsimp only [χ_nonper]
      split_ifs <;> simp
    have hno_gamma1 : ¬ ∃ χ : DirichletCharacter ℂ 4,
        ∀ γ ∈ CongruenceSubgroup.Gamma1 4, dirichletToInt χ (γ 1 1) = χ_nonper (γ 1 1) := by
      rintro ⟨χ, hχ⟩
      let γ5 : SL(2, ℤ) := ⟨!![1, 1; 4, 5], by decide⟩
      have hγ5 : γ5 ∈ CongruenceSubgroup.Gamma1 4 := by
        rw [CongruenceSubgroup.Gamma1_mem]
        exact ⟨by decide, by decide, by decide⟩
      have hval := hχ γ5 hγ5
      rw [dirichletToInt_eq_one_of_mem_Gamma1 χ hγ5] at hval
      have hr : χ_nonper (γ5 1 1) = -1 := by
        change (if (5 : ℤ) = 5 then (-1 : ℂ) else 1) = -1
        simp
      rw [hr] at hval
      norm_num at hval
    exact ⟨hnorm, fun ⟨χ, hχ⟩ ↦ hno_gamma1 ⟨χ, fun γ _ ↦ congrFun hχ (γ 1 1)⟩, hno_gamma1⟩
  · intro χ_nonmult
    have hper : Function.Periodic χ_nonmult 4 := by
      intro d
      dsimp only [χ_nonmult]
      rw [Int.add_emod_right]
    have hzero : ∀ d : ℤ, ¬ IsCoprime d (4 : ℤ) → χ_nonmult d = 0 := by
      intro d hncop
      have heven : d % 4 = 0 ∨ d % 4 = 2 := by
        by_contra hodd
        have h13 : d % 4 = 1 ∨ d % 4 = 3 := by omega
        apply hncop
        rcases h13 with h1 | h3
        · exact ⟨1, -(d / 4), by omega⟩
        · exact ⟨-1, d / 4 + 1, by omega⟩
      dsimp only [χ_nonmult]
      rcases heven with h0 | h2
      · simp [h0]
      · simp [h2]
    have hnorm : ∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖χ_nonmult d‖ = 1 := by
      intro d hcop
      have h13 : d % 4 = 1 ∨ d % 4 = 3 := by
        by_contra hnot13
        have hk : ∃ k : ℤ, d = 2 * k := ⟨d / 2, by omega⟩
        obtain ⟨k, rfl⟩ := hk
        obtain ⟨u, v, huv⟩ := hcop
        have h2 : 2 * (u * k + 2 * v) = 1 := by
          linear_combination huv
        omega
      dsimp only [χ_nonmult]
      rcases h13 with h1 | h3
      · simp [h1]
      · simp [h3]
    refine ⟨hper, hzero, hnorm, ?_⟩
    rintro ⟨χ, hχ⟩
    have hmul := dirichletToInt_mul χ 3 3
    rw [hχ] at hmul
    have h9 : χ_nonmult (3 * 3) = 1 := by dsimp only [χ_nonmult]; norm_num
    have h3 : χ_nonmult 3 = I := by dsimp only [χ_nonmult]; norm_num
    rw [h9, h3, I_mul_I] at hmul
    norm_num at hmul

/-- Constant function `1` is a weight-`0` harmonic Maass form on `Γ₀(N)` and `Γ₁(N)` (`χ = 1`). -/
theorem const_one_mem_HarmonicMaassFormDirichlet_zero (N : ℕ) [NeZero N]
    (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N) :
    (fun _ : ℂ ↦ (1 : ℂ)) ∈
      HarmonicMaassFormDirichlet 0 N
        (fun h ↦ (Int.not_odd_iff_even.mpr ⟨0, rfl⟩ h).elim) Γ hΓ 1 := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro γ hγ τ _
    have hcop : IsCoprime (γ 1 1) (N : ℤ) := (gamma_entry_isCoprime hΓ hγ).2
    have h1 : (1 : DirichletCharacter ℂ N) (γ 1 1 : ZMod N) = 1 :=
      dirichletToInt_one_char_of_isCoprime hcop
    have hsl : slash 0 (fun _ : ℂ ↦ (1 : ℂ)) γ τ = 1 := by
      have := slash_of_even 0 (fun _ : ℂ ↦ (1 : ℂ)) γ τ
      simpa using this
    rw [hsl, h1, mul_one]
  · intro τ _
    have hU : partialU (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
      funext z; simp [partialU]
    have hV : partialV (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
      funext z; simp [partialV]
    simp [hyperbolicLaplacian, hU, hV, partialU, partialV]
  · intro A
    let P0 : FinExpSum := ⟨{0}, fun _ ↦ 1, fun ν hν ↦ (Finset.mem_singleton.mp hν).le⟩
    refine ⟨P0, 1, 1, 1, one_pos, le_rfl, fun τ _ ↦ ?_⟩
    have hslR : slashR (((0 : ℤ) : ℝ) / 2) (fun _ : ℂ ↦ (1 : ℂ)) A τ = 1 := by
      simp [slashR]
    have hP : P0.eval τ = 1 := by
      simp [P0, FinExpSum.eval, ee]
    rw [hslR, hP, sub_self, norm_zero]
    positivity

/-- **Degenerate separation on `Γ₁(4)`, `k2 = 0`:** for `χ₀ d = if d = 5 then -1 else 1` the
guarded space is `≠ HarmonicMaassFormDirichlet … χ` for every `χ : DirichletCharacter ℂ 4`. It is
`{f | f = 0 on ℍ}` (`γ₅ = [[1,1],[4,5]] = U·T`, `U, T ∈ Γ₁(4)` with `d = 1`, so `f = -f` on `ℍ`);
only the constant `1` separates it; no non-zero guarded space outside Dirichlet ones is shown. -/
theorem exists_guarded_space_ne_all_dirichlet_gamma1 :
    ∃ (χ₀ : ℤ → ℂ) (hχ₀ : ∀ d : ℤ, IsCoprime d (4 : ℤ) → ‖χ₀ d‖ = 1),
      ∀ χ : DirichletCharacter ℂ 4,
        Extras.Guarded2.HarmonicMaassFormGuarded 0 4 (by norm_num)
          (fun h ↦ (Int.not_odd_iff_even.mpr ⟨0, rfl⟩ h).elim)
          (CongruenceSubgroup.Gamma1 4) (Or.inr rfl) χ₀ hχ₀ ≠
        HarmonicMaassFormDirichlet 0 4
          (fun h ↦ (Int.not_odd_iff_even.mpr ⟨0, rfl⟩ h).elim)
          (CongruenceSubgroup.Gamma1 4) (Or.inr rfl) χ := by
  refine ⟨fun d ↦ if d = 5 then -1 else 1,
    fun d _ ↦ by dsimp; split_ifs <;> simp, fun χ hEq ↦ ?_⟩
  have h0even : Odd (0 : ℤ) → 4 ∣ 4 :=
    fun h ↦ (Int.not_odd_iff_even.mpr ⟨0, rfl⟩ h).elim
  have h1_in_dir : (fun _ : ℂ ↦ (1 : ℂ)) ∈
      HarmonicMaassFormDirichlet 0 4 h0even
        (CongruenceSubgroup.Gamma1 4) (Or.inr rfl) χ := by
    rw [HarmonicMaassFormDirichlet_gamma1_eq,
      ← HarmonicMaassFormDirichlet_gamma1_eq 0 4 h0even (1 : DirichletCharacter ℂ 4)]
    exact const_one_mem_HarmonicMaassFormDirichlet_zero 4
      (CongruenceSubgroup.Gamma1 4) (Or.inr rfl)
  rw [← hEq] at h1_in_dir
  let γ5 : SL(2, ℤ) := ⟨!![1, 1; 4, 5], by decide⟩
  have hγ5 : γ5 ∈ CongruenceSubgroup.Gamma1 4 := by
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩
  have hI : (I : ℂ) ∈ uhp := by simp [uhp]
  have hsl := h1_in_dir.2.1 γ5 hγ5 I hI
  have hsl_one : slash 0 (fun _ : ℂ ↦ (1 : ℂ)) γ5 I = 1 := by
    simpa using slash_of_even 0 (fun _ : ℂ ↦ (1 : ℂ)) γ5 I
  have hγ5_d : γ5 1 1 = 5 := rfl
  rw [hsl_one, hγ5_d] at hsl
  norm_num at hsl

private lemma cpow_neg_half_mul_sqrtBranch {w : ℂ} (hw : w ≠ 0) :
    w ^ (-((1 : ℂ) / 2)) * LerchSums.sqrtBranch w = 1 := by
  rw [Complex.cpow_def_of_ne_zero hw, LerchSums.sqrtBranch_eq_exp hw, ← Complex.exp_add]
  have h0 : Complex.log w * (-((1 : ℂ) / 2)) + Complex.log w / 2 = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma exists_uhp_thetaZero_ne_zero : ∃ z : ℍ, thetaZero (z : ℂ) ≠ 0 := by
  obtain ⟨w, hw⟩ := (SeventeenFunctions.R2.theta_cusp_expansion (σ := ModularGroup.S) (by decide)).2.2.1
  unfold FifthOrderVector.Theta.slashHalf at hw
  exact ⟨ModularGroup.S • w, right_ne_zero_of_mul hw⟩

private lemma chi8_neg (x : ZMod 8) : ZMod.χ₈ (-x) = ZMod.χ₈ x := by
  fin_cases x <;> decide

/-- **Non-vacuity witness 1 (half-integral weight `k = 1/2`, `Odd 1`, `Γ₀(4)`, `χ = 1`):**
the classical theta function `θ(τ) = ∑_{n ∈ ℤ} q^{n²}` (extended by `0` off `ℍ`) belongs to
`HarmonicMaassFormNebentypus 1 4 _ 1` and is non-zero on `ℍ`. -/
theorem thetaZero_mem_HarmonicMaassFormNebentypus :
    let fθ : ℂ → ℂ := fun z ↦ if 0 < z.im then thetaZero z else 0
    (∃ τ ∈ uhp, fθ τ ≠ 0) ∧
      fθ ∈ HarmonicMaassFormNebentypus 1 4 (fun _ ↦ dvd_refl 4) 1 := by
  intro fθ
  obtain ⟨z0, hz0_ne⟩ := exists_uhp_thetaZero_ne_zero
  have hz0_im : 0 < (z0 : ℂ).im := z0.im_pos
  have hne : ∃ τ ∈ uhp, fθ τ ≠ 0 :=
    ⟨(z0 : ℂ), hz0_im, by dsimp only [fθ]; rw [ite_eq_left hz0_im]; exact hz0_ne⟩
  refine ⟨hne, ?_⟩
  have hθ_cut : SeventeenFunctions.WeaklyHolomorphicCutter 1 (fun z : ℍ ↦ thetaZero (z : ℂ)) :=
    (SeventeenFunctions.R2.theta_cusp_expansion (σ := ModularGroup.S) (by decide)).2.2.2
  obtain ⟨Γ', vg, hwhf⟩ := ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm hθ_cut
  have hfn_eq : (fun τ : ℂ ↦ if h : 0 < τ.im then thetaZero (⟨τ, h⟩ : ℍ) else 0) = fθ := by
    funext τ
    dsimp only [fθ]
    split_ifs <;> rfl
  have hwhf' : WeaklyHolomorphicForm (((1 : ℤ) : ℝ) / 2) Γ' vg fθ := hfn_eq ▸ hwhf
  obtain ⟨hcd, _, hΔ, hcusp⟩ := weaklyHolomorphicForm_mem_harmonicSpace hwhf'
  refine ⟨hcd, ?_, hΔ, hcusp⟩
  intro γ hγ τ hτ
  have hτ_im : 0 < τ.im := hτ
  let z : ℍ := ⟨τ, hτ_im⟩
  have hmob_eq : mob γ τ = ((γ • z : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
  have hmob_im : 0 < (mob γ τ).im := by
    rw [hmob_eq]; exact (γ • z).im_pos
  have hf_mob : fθ (mob γ τ) = thetaZero ((γ • z : ℍ) : ℂ) := by
    dsimp only [fθ]; rw [ite_eq_left hmob_im, hmob_eq]
  have hf_τ : fθ τ = thetaZero τ := by
    dsimp only [fθ]; rw [ite_eq_left hτ_im]
  have hlaw := FifthOrderVector.Theta.theta_gamma0_four hγ z
  have hj_ne : jAut γ τ ≠ 0 := LerchSums.j_ne_zero γ z
  have hsf : slashFactor 1 γ = (nuTheta γ)⁻¹ := slashFactor_one_eq_inv_nuTheta hγ
  have hnu_ne : nuTheta γ ≠ 0 := by
    intro h0
    have h1 := (FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four hγ).2.2.2.2.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hcop : IsCoprime (γ 1 1) (4 : ℤ) := (gamma_entry_isCoprime (Or.inl rfl) hγ).2
  have hchar : (1 : DirichletCharacter ℂ 4) (γ 1 1 : ZMod 4) = 1 :=
    dirichletToInt_one_char_of_isCoprime hcop
  unfold slash
  rw [hsf, hf_mob, hlaw, hf_τ, hchar, one_mul]
  change (nuTheta γ)⁻¹ * (jAut γ τ ^ (-((1 : ℂ) / 2)) *
    (nuTheta γ * LerchSums.sqrtBranch (jAut γ τ) * thetaZero τ)) = thetaZero τ
  calc (nuTheta γ)⁻¹ * (jAut γ τ ^ (-((1 : ℂ) / 2)) *
        (nuTheta γ * LerchSums.sqrtBranch (jAut γ τ) * thetaZero τ))
      = ((nuTheta γ)⁻¹ * nuTheta γ) *
          (jAut γ τ ^ (-((1 : ℂ) / 2)) * LerchSums.sqrtBranch (jAut γ τ)) * thetaZero τ := by ring
    _ = 1 * 1 * thetaZero τ := by
        rw [inv_mul_cancel₀ hnu_ne, cpow_neg_half_mul_sqrtBranch hj_ne]
    _ = thetaZero τ := by ring

/-- **Non-vacuity witness 2 (half-integral weight `k = 1/2`, `Odd 1`, `Γ₀(8)`, nontrivial
Nebentypus `chi8C ≠ 1`):**
`θ(2τ)` belongs to `HarmonicMaassFormNebentypus 1 8 _ chi8C`, where
`chi8C : DirichletCharacter ℂ 8` is the nontrivial primitive quadratic Dirichlet character modulo
`8` (`chi8C ≠ 1`), and is non-zero on `ℍ`. -/
theorem thetaZero_two_mul_mem_HarmonicMaassFormNebentypus :
    let fθ2 : ℂ → ℂ := fun z ↦ if 0 < z.im then thetaZero (2 * z) else 0
    chi8C ≠ 1 ∧ (∃ τ ∈ uhp, fθ2 τ ≠ 0) ∧
      fθ2 ∈ HarmonicMaassFormNebentypus 1 8 (fun _ ↦ ⟨2, rfl⟩) chi8C := by
  intro fθ2
  obtain ⟨z0, hz0_ne⟩ := exists_uhp_thetaZero_ne_zero
  have hz0_half_im : 0 < ((z0 : ℂ) / 2).im := by
    rw [Complex.div_ofNat_im]
    exact half_pos z0.im_pos
  have hne : ∃ τ ∈ uhp, fθ2 τ ≠ 0 := by
    refine ⟨(z0 : ℂ) / 2, hz0_half_im, ?_⟩
    dsimp only [fθ2]
    rw [ite_eq_left hz0_half_im, show (2 : ℂ) * ((z0 : ℂ) / 2) = (z0 : ℂ) by ring]
    exact hz0_ne
  refine ⟨chi8C_ne_one, hne, ?_⟩
  have hθ_cut : SeventeenFunctions.WeaklyHolomorphicCutter 1 (fun z : ℍ ↦ thetaZero (z : ℂ)) :=
    (SeventeenFunctions.R2.theta_cusp_expansion (σ := ModularGroup.S) (by decide)).2.2.2
  have hθ2_cut : SeventeenFunctions.WeaklyHolomorphicCutter 1
      (fun z : ℍ ↦ thetaZero ((FifthOrderVector.Theta.scaleUHP 2 (by norm_num) z : ℍ) : ℂ)) :=
    (SeventeenFunctions.cutterClass_closed hθ_cut (by norm_num : 0 < 2) 0).1
  obtain ⟨Γ', vg, hwhf⟩ := ThirdOrder.weaklyHolomorphicCutter_to_weaklyHolomorphicForm hθ2_cut
  have hfn_eq : (fun τ : ℂ ↦ if h : 0 < τ.im then
      thetaZero ((FifthOrderVector.Theta.scaleUHP 2 (by norm_num) ⟨τ, h⟩ : ℍ) : ℂ) else 0) = fθ2 := by
    funext τ
    dsimp only [fθ2]
    split_ifs <;> rfl
  have hwhf' : WeaklyHolomorphicForm (((1 : ℤ) : ℝ) / 2) Γ' vg fθ2 := hfn_eq ▸ hwhf
  obtain ⟨hcd, _, hΔ, hcusp⟩ := weaklyHolomorphicForm_mem_harmonicSpace hwhf'
  refine ⟨hcd, ?_, hΔ, hcusp⟩
  intro γ hγ τ hτ
  have hτ_im : 0 < τ.im := hτ
  have hdvd8 : (8 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 8).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
  obtain ⟨m, hm⟩ := hdvd8
  have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨2 * m, by omega⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 2 * γ 0 1; 4 * m, γ 1 1], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hm] at hdet
    linear_combination hdet⟩
  have hγ'4 : γ' ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨m, rfl⟩
  let z : ℍ := ⟨τ, hτ_im⟩
  let z2 : ℍ := FifthOrderVector.Theta.scaleUHP 2 (by norm_num) z
  have hj_ne : jAut γ τ ≠ 0 := LerchSums.j_ne_zero γ z
  have hj'_eq : jAut γ' (2 * τ) = jAut γ τ := by
    unfold jAut
    have h10 : γ' 1 0 = 4 * m := rfl
    have h11 : γ' 1 1 = γ 1 1 := rfl
    rw [h10, h11, hm]
    push_cast
    ring
  have hmob_eq : mob γ τ = ((γ • z : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
  have hmob_im : 0 < (mob γ τ).im := by
    rw [hmob_eq]; exact (γ • z).im_pos
  have h2mob : 2 * mob γ τ = ((γ' • z2 : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change 2 * (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / jAut γ τ) =
      ((γ' 0 0 : ℂ) * (2 * τ) + (γ' 0 1 : ℂ)) / jAut γ' (2 * τ)
    rw [hj'_eq]
    have h00 : γ' 0 0 = γ 0 0 := rfl
    have h01 : γ' 0 1 = 2 * γ 0 1 := rfl
    rw [h00, h01]
    push_cast
    ring
  have hf_mob : fθ2 (mob γ τ) = thetaZero ((γ' • z2 : ℍ) : ℂ) := by
    dsimp only [fθ2]; rw [ite_eq_left hmob_im, h2mob]
  have hf_τ : fθ2 τ = thetaZero (2 * τ) := by
    dsimp only [fθ2]; rw [ite_eq_left hτ_im]
  have hlaw := FifthOrderVector.Theta.theta_gamma0_four hγ'4 z2
  have hsf : slashFactor 1 γ = (nuTheta γ)⁻¹ := slashFactor_one_eq_inv_nuTheta hγ4
  obtain ⟨_, hodd_d, hco⟩ := odd_and_coprime_of_mem_Gamma0_four hγ4
  have hodd_nat : Odd (γ 1 1).natAbs := Int.natAbs_odd.mpr hodd_d
  have hext_rel : FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) =
      ZMod.χ₈ (γ 1 1) * FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) := by
    have hc_eq : γ 1 0 = 2 * (4 * m) := by omega
    have hsign_iff : (2 * (4 * m) < 0 ∧ γ 1 1 < 0) ↔ (4 * m < 0 ∧ γ 1 1 < 0) := by
      constructor <;> (intro h; omega)
    have hjac2 : jacobiSym 2 (γ 1 1).natAbs = ZMod.χ₈ (γ 1 1) := by
      rw [jacobiSym.at_two hodd_nat]
      rcases le_or_gt 0 (γ 1 1) with hd0 | hd0
      · have hcast : ((γ 1 1).natAbs : ℤ) = γ 1 1 := Int.natAbs_of_nonneg hd0
        rw [← Int.cast_natCast, hcast]
      · have hcast : ((γ 1 1).natAbs : ℤ) = -γ 1 1 := Int.ofNat_natAbs_of_nonpos hd0.le
        rw [← Int.cast_natCast, hcast, Int.cast_neg, chi8_neg]
    rw [hc_eq]
    unfold FifthOrderVector.Theta.extJacobiSym
    rw [jacobiSym.mul_left, hjac2]
    by_cases hs : 4 * m < 0 ∧ γ 1 1 < 0
    · rw [ite_eq_left (hsign_iff.mpr hs), ite_eq_left hs]; ring
    · rw [ite_eq_right (mt hsign_iff.mp hs), ite_eq_right hs]
  have hnu_ratio : (nuTheta γ)⁻¹ * nuTheta γ' = chi8C (γ 1 1) := by
    have hsq2 : (ZMod.χ₈ (γ 1 1) : ℂ) ^ 2 = 1 := by
      have hodd_rem : γ 1 1 % 2 ≠ 0 := by
        obtain ⟨k, hk⟩ := hodd_d; omega
      rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right hodd_rem]
      split_ifs <;> norm_num
    have hchi_eq : chi8C (γ 1 1) = (ZMod.χ₈ (γ 1 1) : ℂ) := rfl
    have heps_ne : FifthOrderVector.Theta.epsD (γ 1 1) ≠ 0 := by
      rcases FifthOrderVector.Theta.epsD_of_odd hodd_d with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [h]
    have hext_ne : (FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ≠ 0 := by
      rcases FifthOrderVector.Theta.extJacobiSym_eq_one_or_neg_one hco with h | h <;> simp [h]
    unfold nuTheta
    have h10' : γ' 1 0 = 4 * m := rfl
    have h11' : γ' 1 1 = γ 1 1 := rfl
    rw [h10', h11', hchi_eq]
    have hextC : (FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) =
        (ZMod.χ₈ (γ 1 1) : ℂ) * (FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) : ℂ) := by
      exact_mod_cast hext_rel
    rw [mul_inv, inv_inv]
    calc FifthOrderVector.Theta.epsD (γ 1 1) * (FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)⁻¹ *
          ((FifthOrderVector.Theta.epsD (γ 1 1))⁻¹ * (FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) : ℂ))
        = (FifthOrderVector.Theta.epsD (γ 1 1) * (FifthOrderVector.Theta.epsD (γ 1 1))⁻¹) *
            ((FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)⁻¹ *
              (FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) : ℂ)) := by ring
      _ = (FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ)⁻¹ *
            (FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) : ℂ) := by
          rw [mul_inv_cancel₀ heps_ne, one_mul]
      _ = (ZMod.χ₈ (γ 1 1) : ℂ) := by
          rw [inv_mul_eq_iff_eq_mul₀ hext_ne, hextC]
          linear_combination -(FifthOrderVector.Theta.extJacobiSym (4 * m) (γ 1 1) : ℂ) * hsq2
  unfold slash
  rw [hsf, hf_mob, hlaw, hf_τ]
  have hj_law : ((γ' 1 0 : ℂ) * (z2 : ℂ) + (γ' 1 1 : ℂ)) = jAut γ τ := hj'_eq
  rw [hj_law]
  change (nuTheta γ)⁻¹ * (jAut γ τ ^ (-((1 : ℂ) / 2)) *
      (nuTheta γ' * LerchSums.sqrtBranch (jAut γ τ) * thetaZero (2 * τ))) =
    chi8C (γ 1 1) * thetaZero (2 * τ)
  calc (nuTheta γ)⁻¹ * (jAut γ τ ^ (-((1 : ℂ) / 2)) *
        (nuTheta γ' * LerchSums.sqrtBranch (jAut γ τ) * thetaZero (2 * τ)))
      = ((nuTheta γ)⁻¹ * nuTheta γ') *
          (jAut γ τ ^ (-((1 : ℂ) / 2)) * LerchSums.sqrtBranch (jAut γ τ)) *
            thetaZero (2 * τ) := by ring
    _ = chi8C (γ 1 1) * 1 * thetaZero (2 * τ) := by
        rw [hnu_ratio, cpow_neg_half_mul_sqrtBranch hj_ne]
    _ = chi8C (γ 1 1) * thetaZero (2 * τ) := by ring

theorem four_dvd_sq_of_levelK_dvd (M : SeventeenFunctions.TwentyFn) {L : ℕ} (hKL : M.levelK ∣ L) :
    Odd (1 : ℤ) → 4 ∣ L ^ 2 := fun _ ↦ by
  have h4K : 4 ∣ M.levelK := by cases M <;> decide
  exact dvd_trans h4K (dvd_trans hKL (dvd_pow_self L (by decide)))

/-- **Non-vacuity witness 3 (genuinely non-holomorphic mock-theta completions on `Γ₁(L²)`):**
for every one of the 20 mock theta functions `M : SeventeenFunctions.TwentyFn`, every `L : ℕ` with `[NeZero L]`
and `M.levelK ∣ L`, and *every* `χ : DirichletCharacter ℂ (L ^ 2)`, the dilated completion
`τ ↦ ĥ_M(L τ)` belongs to `HarmonicMaassFormDirichlet 1 (L ^ 2) _ (Γ₁(L ^ 2)) (Or.inr rfl) χ`
and has non-vanishing shadow `ξ_{1/2} ≠ 0` on `ℍ`. -/
theorem dilatedCompletion_mem_HarmonicMaassFormDirichlet (M : SeventeenFunctions.TwentyFn)
    {L : ℕ} [NeZero L] (hKL : M.levelK ∣ L) (χ : DirichletCharacter ℂ (L ^ 2)) :
    (fun τ : ℂ ↦ SeventeenFunctions.completionC M ((L : ℂ) * τ)) ∈
      HarmonicMaassFormDirichlet 1 (L ^ 2) (four_dvd_sq_of_levelK_dvd M hKL)
        (CongruenceSubgroup.Gamma1 (L ^ 2)) (Or.inr rfl) χ ∧
    ∃ τ ∈ uhp, xiOperator (1 / 2) (fun z : ℂ ↦ SeventeenFunctions.completionC M ((L : ℂ) * z)) τ ≠ 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨_, hH, _, ⟨z0, hz0_ne⟩, _⟩ := SeventeenFunctions.completion_dilate_mem_H M hL hKL
  rw [HarmonicMaassFormDirichlet_gamma1_eq]
  refine ⟨hH, (z0 : ℂ), z0.im_pos, ?_⟩
  unfold xiOperator
  unfold ThirdOrder.xiHalf at hz0_ne
  rw [← Real.sqrt_eq_rpow]
  exact hz0_ne

/-! ============================================================================
    SECTION 5 — Proposition 9.3.3 (`xi_of_harmonic_nebentypus` and complete form)
    ============================================================================ -/

@[simp]
theorem odd_four_sub_iff (k2 : ℤ) : Odd (4 - k2) ↔ Odd k2 := by
  constructor <;> (rintro ⟨m, hm⟩; exact ⟨2 - m - 1, by omega⟩)

/-- **Proposition 9.3.3 (`p8:prop:xishadow`, TeX l. `24813–24827`) for
`HarmonicMaassFormNebentypus`:**
for any `0 ≤ k2` (`k = k2 / 2`, in particular `3 ≤ k2` / `k ≥ 3/2`), `[NeZero N]`,
`hN4 : Odd (4 - k2) → 4 ∣ N`, `χ : DirichletCharacter ℂ N`, and
`f ∈ HarmonicMaassFormNebentypus (4 - k2) N hN4 χ`, `ξ_{2-k} f` expands in `S_k(Γ₀(N), conj v)`
with summable non-holomorphic part `f⁻` and `ξ_{2-k} f = 0 ↔ WeaklyHolomorphicForm` — with zero
manual `‖χ d‖ = 1` hypothesis (`dirichletToInt_norm_eq_one` supplies it automatically). -/
theorem xi_of_harmonic_nebentypus {k2 : ℤ} (hk : 0 ≤ k2) {N : ℕ} [NeZero N]
    (hN4 : Odd (4 - k2) → 4 ∣ N) (χ : DirichletCharacter ℂ N)
    {f : ℂ → ℂ} (hf : f ∈ HarmonicMaassFormNebentypus (4 - k2) N hN4 χ) :
    let k : ℝ := (k2 : ℝ) / 2
    let v : SL(2, ℤ) → ℂ := fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor (4 - k2) γ
    ∃ cm : ℕ → ℂ,
      (∀ τ ∈ uhp, Summable (fun n : ℕ ↦ cm n *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))) ∧
      DifferentiableOn ℂ (fun τ ↦ f τ - ∑' n : ℕ, cm n *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) uhp ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -((4 * π) ^ (k - 1) : ℝ) * conj (cm n) *
          ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) * ee (((n : ℂ) + 1) * τ))
        (xiOperator (2 - k) f τ)) ∧
      xiOperator (2 - k) f ∈ cuspForms k (CongruenceSubgroup.Gamma0 N) (fun γ ↦ conj (v γ)) ∧
      ((∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0) ↔
        WeaklyHolomorphicForm (2 - k) (CongruenceSubgroup.Gamma0 N) v f) :=
  xi_of_harmonic_summable hk (Nat.pos_of_ne_zero (NeZero.ne N)) (Or.inl rfl)
    (fun _ hd ↦ dirichletToInt_norm_eq_one χ hd) hf

/-- **Complete Proposition 9.3.3 (`p8:prop:xishadow`) for `HarmonicMaassFormDirichlet`**
(covering both `Γ₀(N)` with `χ` and `Γ₁(N)`, with `hN4 : Odd (4 - k2) → 4 ∣ N` retained and
unitarity derived automatically from `dirichletToInt_norm_eq_one`): bundles
`M^!_{2-k} ⊆ H_{2-k}`, `ker(ξ_{2-k}) = M^!_{2-k}`, and the full `f⁻` / shadow `q`-expansion. -/
theorem xi_of_harmonic_dirichlet_complete {k2 : ℤ} (hk : 0 ≤ k2) {N : ℕ} [NeZero N]
    (hN4 : Odd (4 - k2) → 4 ∣ N) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : DirichletCharacter ℂ N) :
    let k : ℝ := (k2 : ℝ) / 2
    let v : SL(2, ℤ) → ℂ := fun γ ↦ dirichletToInt χ (γ 1 1) / slashFactor (4 - k2) γ
    (∀ f, WeaklyHolomorphicForm (2 - k) Γ v f →
      f ∈ HarmonicMaassFormDirichlet (4 - k2) N hN4 Γ hΓ χ) ∧
    ({f | f ∈ HarmonicMaassFormDirichlet (4 - k2) N hN4 Γ hΓ χ ∧
        ∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0} =
      {f | WeaklyHolomorphicForm (2 - k) Γ v f}) ∧
    (∀ f ∈ HarmonicMaassFormDirichlet (4 - k2) N hN4 Γ hΓ χ,
      ∃ cm : ℕ → ℂ,
        (∀ τ ∈ uhp, Summable (fun n : ℕ ↦ cm n *
          (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))) ∧
        DifferentiableOn ℂ (fun τ ↦ f τ - ∑' n : ℕ, cm n *
          (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) uhp ∧
        (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -((4 * π) ^ (k - 1) : ℝ) * conj (cm n) *
            ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) * ee (((n : ℂ) + 1) * τ))
          (xiOperator (2 - k) f τ)) ∧
        xiOperator (2 - k) f ∈ cuspForms k Γ (fun γ ↦ conj (v γ)) ∧
        ((∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0) ↔ WeaklyHolomorphicForm (2 - k) Γ v f)) :=
  xi_of_harmonic_complete hk (Nat.pos_of_ne_zero (NeZero.ne N)) hΓ
    (fun _ hd ↦ dirichletToInt_norm_eq_one χ hd)

end MockTheta.HarmonicMaass
