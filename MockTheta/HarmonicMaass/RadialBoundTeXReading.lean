/-
Copyright (c) 2026 MockTheta Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MockTheta Contributors
-/
import MockTheta.HarmonicMaass.Core
import MockTheta.HarmonicMaass.DilatedCompletionsR3
import MockTheta.HarmonicMaass.R3Full
import MockTheta.HarmonicMaass.FullClauses

/-!
# The TeX reading of "radially bounded"

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.5 The core theorem (`p8:sec:core`, TeX l. `25042`; Lemma 9.5.3
`p8:lem:Fminusradial`), §9.7 Ramanujan's condition (R3) (Corollary 9.7.2, `p8:cor:final`).

The TeX says: `Φ` on `ℍ` is *radially bounded at `r`* if `sup_{0<t≤1} |Φ(r+it)| < ∞`.
The existing predicate `HarmonicMaass.RadiallyBoundedAt` (`MockTheta/HarmonicMaass/Defs.lean`) only asks for a
bound on some interval `0 < t < t₀`. It is weaker than the TeX for discontinuous `Φ`
(e.g. `Φ(τ) = 1/(τ - r - i/2)`), and agrees with it for `Φ` continuous on `ℍ`.

## Main declarations
* `RadiallyBoundedAtTeX Φ r`: `∃ C, ∀ t, 0 < t → t ≤ 1 → ‖Φ (r + t I)‖ ≤ C` (the TeX reading).
* `RadiallyBoundedAtTeX.radiallyBoundedAt`: TeX ⇒ existing predicate, for every `Φ`.
* `exists_radiallyBoundedAt_not_TeX`: the existing predicate is strictly weaker in general.
* `radiallyBoundedAt_iff_TeX`: for `Φ` continuous on `uhp` the two predicates are equivalent
  (compactness of `[a, 1]`).
* `nonholomorphic_part_radially_bounded_unconditional_TeX`: the statement of TeX strength for row
  `9.5.3` (`p8:lem:Fminusradial`), with the TeX predicate. No continuity hypothesis is needed:
  the non-holomorphic part `F⁻` is bounded on every `{t ≥ t₀}` directly from the expansion of
  `ξ_κ F` (`harmonic_shadow_data`).
* `nonholomorphic_part_radially_bounded_TeX`: the TeX predicate in the conclusion of the older
  conditional theorem `nonholomorphic_part_radially_bounded`. It is NOT Lemma 9.5.3 with the
  hypotheses of the TeX: it keeps the extra hypotheses `h`, `θ`, `0 < h`, `0 ≤ θ < 1`,
  `QuasiPeriodic F h θ`, which the TeX lemma does not have.
* `R3_for_seventeen_TeX`: row `9.7.2` (`p8:cor:final`, `R3_for_seventeen`) with the `(P3)`
  conjunct in the TeX reading; continuity of `F - q^γ (M - c_M)` on `ℍ` is proved here.

## Numbered statements
None; this file adds versions of rows 9.5.3 and 9.7.2 with the TeX reading of "radially bounded",
which are declared elsewhere.

No existing declaration is modified.
-/

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane

namespace MockTheta.HarmonicMaass

open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions (SeventeenFn)
open private series_hol watson_hol from MockTheta.HarmonicMaass.R3Full

/-- **Radially bounded at `r`, TeX reading** (`p8:sec:core`, TeX l. `25042`):
`sup_{0<t≤1} |Φ(r+it)| < ∞`. -/
def RadiallyBoundedAtTeX (Φ : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖Φ ((r : ℂ) + (t : ℂ) * I)‖ ≤ C

/-- The TeX reading implies the existing predicate `RadiallyBoundedAt` (for every `Φ`). -/
theorem RadiallyBoundedAtTeX.radiallyBoundedAt {Φ : ℂ → ℂ} {r : ℝ}
    (h : RadiallyBoundedAtTeX Φ r) : RadiallyBoundedAt Φ r := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, 1, one_pos, fun t ht ht1 ↦ hC t ht ht1.le⟩

/-- A bound near `t = 0` (the existing predicate) plus bounds on every `[t₀, 1]` give the TeX
reading. -/
theorem radiallyBoundedAtTeX_of_far {Φ : ℂ → ℂ} {r : ℝ} (h : RadiallyBoundedAt Φ r)
    (hfar : ∀ t₀ : ℝ, 0 < t₀ → ∃ K : ℝ, ∀ t : ℝ, t₀ ≤ t → t ≤ 1 →
      ‖Φ ((r : ℂ) + (t : ℂ) * I)‖ ≤ K) :
    RadiallyBoundedAtTeX Φ r := by
  obtain ⟨C, t₀, ht₀, hC⟩ := h
  obtain ⟨K, hK⟩ := hfar t₀ ht₀
  refine ⟨max C K, fun t ht ht1 ↦ ?_⟩
  rcases lt_or_ge t t₀ with h | h
  · exact (hC t ht h).trans (le_max_left _ _)
  · exact (hK t h ht1).trans (le_max_right _ _)

/-- **For `Φ` continuous on the upper half-plane, the existing predicate `RadiallyBoundedAt`
and the TeX reading `RadiallyBoundedAtTeX` are equivalent.** -/
theorem radiallyBoundedAt_iff_TeX {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ uhp) (r : ℝ) :
    RadiallyBoundedAt Φ r ↔ RadiallyBoundedAtTeX Φ r := by
  refine ⟨fun h ↦ radiallyBoundedAtTeX_of_far h fun t₀ ht₀ ↦ ?_,
    RadiallyBoundedAtTeX.radiallyBoundedAt⟩
  have hpath : ContinuousOn (fun t : ℝ ↦ Φ ((r : ℂ) + (t : ℂ) * I)) (Icc t₀ 1) := by
    refine hΦ.comp (by fun_prop) fun t ht ↦ ?_
    change 0 < ((r : ℂ) + (t : ℂ) * I).im
    simpa using lt_of_lt_of_le ht₀ ht.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hpath
  exact ⟨K, fun t h0 h1 ↦ hK t ⟨h0, h1⟩⟩

/-- **The two predicates differ in general**: `Φ(τ) = 1/(Im τ - 1/2)` (any value at `Im τ = 1/2`)
satisfies `RadiallyBoundedAt Φ 0` but not `RadiallyBoundedAtTeX Φ 0`. So the existing predicate
is strictly weaker than the TeX reading for discontinuous `Φ`. -/
theorem exists_radiallyBoundedAt_not_TeX :
    ∃ Φ : ℂ → ℂ, RadiallyBoundedAt Φ 0 ∧ ¬ RadiallyBoundedAtTeX Φ 0 := by
  refine ⟨fun τ ↦ ((τ.im - 1 / 2 : ℝ) : ℂ)⁻¹, ⟨4, 1 / 4, by norm_num, fun t ht ht1 ↦ ?_⟩, ?_⟩
  · have him : ((((0 : ℝ) : ℂ) + (t : ℂ) * I)).im = t := by simp
    simp only []
    rw [him, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · rintro ⟨C, hC⟩
    set t : ℝ := 1 / 2 + 1 / (|C| + 2)
    have hpos : 0 < |C| + 2 := by positivity
    have hd : 1 / (|C| + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg C])
    have h0 : 0 < 1 / (|C| + 2) := by positivity
    have := hC t (by positivity) (by simp only [t]; linarith)
    have him : ((((0 : ℝ) : ℂ) + (t : ℂ) * I)).im = t := by simp
    simp only [] at this
    rw [him, show t - 1 / 2 = 1 / (|C| + 2) by simp only [t]; ring, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, one_div, inv_inv] at this
    linarith [le_abs_self C]

/-! ### Row 9.5.3 with the TeX predicate -/

private lemma d16_norm_ee_mul (x : ℝ) (τ : ℂ) :
    ‖ee ((x : ℂ) * τ)‖ = Real.exp (-2 * π * x * τ.im) := by
  unfold ee; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

/-- Away from the real axis the non-holomorphic part is bounded: for every `t₀ > 0` there is `K`
with `‖F⁻(r + it)‖ ≤ K` for all `t ≥ t₀`. -/
private lemma d16_far_bound {κ : ℝ} (hκ : κ < 1) {S : ℂ → ℂ} {h θ : ℝ} (hh : 0 < h)
    (hθ1 : θ < 1) (b : ℕ → ℂ)
    (hbexp : ∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee (((((n : ℝ) + 1 - θ) / h : ℝ) : ℂ) * τ))
      (S τ))
    (hbsum : ∀ v : ℝ, 0 < v →
      Summable (fun n : ℕ ↦ ‖b n‖ * Real.exp (-2 * π * (((n : ℝ) + 1 - θ) / h) * v)))
    (r : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ‖-∫ s in Ioi t, ((s ^ (-κ) : ℝ) : ℂ) *
        conj (S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I))‖ ≤ K := by
  set m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / h with hm
  have hm₀ : 0 < (1 - θ) / h := div_pos (by linarith) hh
  have hmm₀ : ∀ n : ℕ, (1 - θ) / h ≤ m n := fun n ↦ by
    simp only [m]; gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set c : ℝ := 2 * π * ((1 - θ) / h) with hc
  have hc0 : 0 < c := by positivity
  set G := ∑' n, ‖b n‖ * Real.exp (-2 * π * m n * t₀)
  have hG : 0 ≤ G := tsum_nonneg fun _ ↦ by positivity
  -- the expansion bound for `S` above height `t₀`
  have hS : ∀ y : ℝ, t₀ ≤ y →
      ‖S ((r : ℂ) + (y : ℂ) * I)‖ ≤ G * Real.exp (-c * (y - t₀)) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ht₀ hy
    set z := (r : ℂ) + (y : ℂ) * I
    have hzi : z.im = y := by simp [z]
    have hzU : z ∈ uhp := show 0 < z.im by rw [hzi]; exact hy0
    have hsn : Summable (fun n ↦ ‖b n * ee ((m n : ℂ) * z)‖) := by
      refine (hbsum z.im (by rw [hzi]; exact hy0)).congr fun n ↦ ?_
      rw [norm_mul, d16_norm_ee_mul]
    rw [← (hbexp z hzU).tsum_eq]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    rw [← tsum_mul_right]
    refine hsn.tsum_le_tsum (fun n ↦ ?_) ((hbsum t₀ ht₀).mul_right _)
    rw [norm_mul, d16_norm_ee_mul, hzi, mul_assoc (‖b n‖) (Real.exp _) (Real.exp _),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := hmm₀ n
    simp only [hc]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) (sub_nonneg.2 hy)]
  set Kb := G * Real.exp (c * t₀)
  have hKb : 0 ≤ Kb := mul_nonneg hG (Real.exp_pos _).le
  set ψ : ℝ → ℝ := fun s ↦ Kb * (s ^ (-κ) * Real.exp (-c * s))
  have hψint : IntegrableOn ψ (Ioi 0) := by
    have h2 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -κ) (p := 1) (b := c)
      (by linarith) one_pos hc0).const_mul Kb
    simp only [Real.rpow_one] at h2
    exact h2
  have hψ0 : ∀ s, 0 < s → 0 ≤ ψ s := fun s hs ↦
    mul_nonneg hKb (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
  refine ⟨∫ s in Ioi 0, ψ s, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht
  have hpt : ∀ s ∈ Ioi t, ‖((s ^ (-κ) : ℝ) : ℂ) *
      conj (S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I))‖ ≤ ψ s := by
    intro s hs
    have hs' : t < s := hs
    have hs0 : 0 < s := lt_trans ht0 hs'
    rw [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have h1 := hS (2 * s - t) (by linarith)
    have e1 : Real.exp (-c * (2 * s - t - t₀)) ≤ Real.exp (c * t₀) * Real.exp (-c * s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      nlinarith [mul_pos hc0 (sub_pos.2 hs')]
    calc s ^ (-κ) * ‖S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I)‖
        ≤ s ^ (-κ) * (G * Real.exp (-c * (2 * s - t - t₀))) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le _)
      _ ≤ s ^ (-κ) * (G * (Real.exp (c * t₀) * Real.exp (-c * s))) := by gcongr
      _ = ψ s := by simp only [ψ, Kb]; ring
  have hFm : ‖-∫ s in Ioi t, ((s ^ (-κ) : ℝ) : ℂ) *
      conj (S ((r : ℂ) + ((2 * s - t : ℝ) : ℂ) * I))‖ ≤ ∫ s in Ioi t, ψ s := by
    rw [norm_neg]
    refine norm_integral_le_of_norm_le (hψint.mono_set (Ioi_subset_Ioi ht0.le)) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpt)
  have hmono : ∫ s in Ioi t, ψ s ≤ ∫ s in Ioi 0, ψ s :=
    setIntegral_mono_set hψint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs ↦ hψ0 s hs))
      (Filter.Eventually.of_forall (Ioi_subset_Ioi ht0.le))
  exact hFm.trans hmono

/-- The conditional theorem `nonholomorphic_part_radially_bounded` (row 9.5.3,
`p8:lem:Fminusradial`) **with the TeX reading of "radially bounded"**: the same hypotheses and
first two conclusions as `nonholomorphic_part_radially_bounded`, and `F⁻` satisfies
`RadiallyBoundedAtTeX` (`sup_{0<t≤1} |F⁻(r+it)| < ∞`) at every rational `r`. No continuity
hypothesis is needed. This is NOT Lemma 9.5.3 with the hypotheses of the TeX: it keeps the extra
hypotheses `h`, `θ`, `0 < h`, `0 ≤ θ < 1` and `QuasiPeriodic F h θ`, which the TeX lemma does not
have. The statement of TeX strength for row 9.5.3 is
`nonholomorphic_part_radially_bounded_unconditional_TeX`. -/
theorem nonholomorphic_part_radially_bounded_TeX {k2 : ℤ} (hk : k2 ≤ 1)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) {h θ : ℝ} (hh : 0 < h) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hper : QuasiPeriodic F h θ) :
    let κ : ℝ := (k2 : ℝ) / 2
    let S : ℂ → ℂ := xiOperator κ F
    let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / h
    let Fm : ℂ → ℂ := fun τ ↦
      -∫ s in Ioi τ.im, ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))
    (∀ τ ∈ uhp, IntegrableOn (fun s : ℝ ↦
      ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))) (Ioi τ.im)) ∧
    (∃ b : ℕ → ℂ, (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (S τ)) ∧
      ∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
        (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) (Fm τ)) ∧
    (∀ r : ℚ, RadiallyBoundedAtTeX Fm r) := by
  intro κ S m Fm
  obtain ⟨h1, h2, h3⟩ := nonholomorphic_part_radially_bounded hk hΓ hF hh hθ0 hθ1 hper
  refine ⟨h1, h2, fun r ↦ radiallyBoundedAtTeX_of_far (h3 r) fun t₀ ht₀ ↦ ?_⟩
  have hκ : κ < 1 := by
    change (k2 : ℝ) / 2 < 1
    have : (k2 : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith
  obtain ⟨-, -, ⟨b, hbexp, hbsum⟩, -⟩ := harmonic_shadow_data (by omega) hΓ hF hh hθ0 hper
  obtain ⟨K, hK⟩ := d16_far_bound hκ hh hθ1 b hbexp hbsum (r : ℝ) ht₀
  refine ⟨K, fun t ht _ ↦ ?_⟩
  have hre : ((r : ℝ) + (t : ℂ) * I : ℂ).re = r := by simp
  have him : ((r : ℝ) + (t : ℂ) * I : ℂ).im = t := by simp
  have := hK t ht
  simpa only [Fm, hre, him] using this

/-- **Row 9.5.3, unconditional form** (`nonholomorphic_part_radially_bounded_unconditional`)
**with the TeX reading of "radially bounded"**: Lemma 9.5.3 (`p8:lem:Fminusradial`) with the
hypotheses of the TeX (the quasi-period `(h, θ)` at `∞` is derived from `Γ.FiniteIndex`). This is
the statement of TeX strength for row 9.5.3. -/
theorem nonholomorphic_part_radially_bounded_unconditional_TeX {k2 : ℤ} (hk : k2 ≤ 1)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) :
    let κ : ℝ := (k2 : ℝ) / 2
    let S : ℂ → ℂ := xiOperator κ F
    let Fm : ℂ → ℂ := fun τ ↦
      -∫ s in Ioi τ.im, ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))
    ∃ (h : ℕ) (θ : ℝ), IsCuspWidth Γ 1 h ∧ 0 < (h : ℝ) ∧ 0 ≤ θ ∧ θ < 1 ∧
      QuasiPeriodic F h θ ∧
      ((∃ τ ∈ uhp, F τ ≠ 0) → ∀ θ' : ℝ, 0 ≤ θ' → θ' < 1 → QuasiPeriodic F h θ' → θ' = θ) ∧
      let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / (h : ℝ)
      (∀ τ ∈ uhp, IntegrableOn (fun s : ℝ ↦
        ((s ^ (-κ) : ℝ) : ℂ) * conj (S ((τ.re : ℂ) + ((2 * s - τ.im : ℝ) : ℂ) * I))) (Ioi τ.im)) ∧
      (∃ b : ℕ → ℂ, (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (S τ)) ∧
        ∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
          (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) (Fm τ)) ∧
      (∀ r : ℚ, RadiallyBoundedAtTeX Fm r) := by
  intro κ S Fm
  obtain ⟨h, θ, hw, hhpos, hθ0, hθ1, hper, huniq, hint, hb, -⟩ :=
    nonholomorphic_part_radially_bounded_unconditional hk hΓ hF
  obtain ⟨-, -, hrad⟩ := nonholomorphic_part_radially_bounded_TeX hk hΓ hF hhpos hθ0 hθ1 hper
  exact ⟨h, θ, hw, hhpos, hθ0, hθ1, hper, huniq, hint, hb, hrad⟩

/-! ### Row 9.7.2 `(P3)` with the TeX predicate -/

private lemma d16_norm_ee_lt {z : ℂ} (hz : z ∈ uhp) : ‖ee z‖ < 1 := by
  have hz' : 0 < z.im := hz
  unfold ee; rw [Complex.norm_exp]
  have : (2 * π * I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re]
  rw [this]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hz'])

private lemma d16_cont_P3 {F : ℂ → ℂ} {κ : ℝ} {Γ : Subgroup SL(2, ℤ)} {v : SL(2, ℤ) → ℂ}
    (hF : F ∈ harmonicSpace κ Γ v) {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S (Metric.ball 0 1))
    (γ : ℚ) (c : ℂ) :
    ContinuousOn (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (S (ee τ) - c)) uhp := by
  have hFc : ContinuousOn F uhp := hF.1.continuousOn
  have hee : Continuous ee := by unfold ee; fun_prop
  have hSc : ContinuousOn (fun τ ↦ S (ee τ)) uhp :=
    hS.continuousOn.comp hee.continuousOn fun τ hτ ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using d16_norm_ee_lt hτ
  refine hFc.sub (ContinuousOn.mul ?_ (hSc.sub continuousOn_const))
  exact (hee.comp (continuous_const.mul continuous_id)).continuousOn

/-- **Corollary 9.7.2** (`p8:cor:final`, `R3_for_seventeen`) **with `(P3)` in the TeX reading**:
for the seventeen functions and Watson's `ω, ν, ρ`, `F - q^γ (M - c_M)` satisfies
`RadiallyBoundedAtTeX` at every rational `r`. The other three conjuncts are those of
`R3_for_seventeen`. Proof: `F - q^γ (M - c_M)` is continuous on `ℍ`, so
`radiallyBoundedAt_iff_TeX` applies. -/
theorem R3_for_seventeen_TeX :
    (∀ M : SeventeenFn,
      let F : ℂ → ℂ := liftUHP (ThirdSeventhVectors.seventeenCompletion M)
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAtTeX (fun τ ↦ F τ -
        ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift)) r) ∧
      R3Conclusion M.series (M.gammaExp : ℝ) M.constShift) ∧
    (∀ W : WatsonFn,
      let F : ℂ → ℂ := W.completion
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAtTeX (fun τ ↦ F τ -
        ee ((W.gammaExp : ℂ) * τ) * W.series (ee τ)) r) ∧
      R3Conclusion W.series (W.gammaExp : ℝ) 0) := by
  refine ⟨fun M ↦ ?_, fun W ↦ ?_⟩
  · intro F
    obtain ⟨⟨Γ, v, hΓ, hF⟩, h2, h3, h4⟩ := R3_for_seventeen.1 M
    have hc := d16_cont_P3 hF (series_hol M) M.gammaExp M.constShift
    exact ⟨⟨Γ, v, hΓ, hF⟩, h2, fun r ↦ (radiallyBoundedAt_iff_TeX hc r).1 (h3 r), h4⟩
  · intro F
    obtain ⟨⟨Γ, v, hΓ, hF⟩, h2, h3, h4⟩ := R3_for_seventeen.2 W
    have hc := d16_cont_P3 hF (watson_hol W) W.gammaExp 0
    simp only [sub_zero] at hc
    exact ⟨⟨Γ, v, hΓ, hF⟩, h2, fun r ↦ (radiallyBoundedAt_iff_TeX hc r).1 (h3 r), h4⟩

end MockTheta.HarmonicMaass
