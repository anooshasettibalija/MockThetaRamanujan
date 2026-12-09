import MockTheta.SeventeenFunctions.Basic
import MockTheta.SeventeenFunctions.RedundantHypothesesDropped
import MockTheta.SeventeenFunctions.R2DilatedTwenty
import MockTheta.HarmonicMaass.XiOperatorSharp
import MockTheta.HarmonicMaass.R3Full

/-!
# Full-clause counterparts for the seventeen functions

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.2 Ramanujan's letter, and the three conditions; §7.3 The seventeen functions;
§7.7 The master theorem; §7.8 Condition (R1): exponential singularities; §7.9 Condition (R2):
radial limits; §7.10 Condition (R3): the Griffin–Ono–Rolen theorem.

Statements that contain the clauses which the corresponding `SeventeenFunctions` statements omit or weaken
(listed in `docs/KNOWN_DIFFERENCES.md`). Each is a counterpart; the original statement is
unchanged. Topics: convergence of `E₄` and the `j_N` cusp lemma with both equalities;
weakly holomorphic cutters at an explicit level; the explicit 20-row Eulerian table; a strict
form of `RamanujanConditions` with the preamble assumptions; the non-radial reading of the
additive-constant lemma; the full master theorem; sharp (R1) for general `δ`; the intermediate
series of the two limit principles; full seventh order (R2); harmonic Maass form splitting and
the Bruinier–Funke theorem in `SeventeenFunctions` form; type-(N) series; real-weight radial growth; dilation;
and translation-free shadows with their square-class expansion.

## Main declarations
* `E4_Delta_full`, `jN_cusps_full` — rows 7.9.1 and 7.9.3 with all clauses.
* `WeaklyHolomorphicCutterAt`, `exists_cutter_explicit_level`, `R2_explicit_level` — cutters at
  an explicit level (rows 7.9.5, 7.9.7, 7.7.30).
* `twentyEulerianData` — the explicit Eulerian table (row 7.3.6).
* `RamanujanConditionsStrict`, `seventeen_ramanujanConditionsStrict` — row 7.2.5, strict form.
* `all_seventeen_mockModular_full` — the master theorem, full form (row 7.7.3).
* `R1_sharp_general_delta` — row 7.8.2 for general `δ`.
* `seventh_R2_explicit_full` — row 7.9.40, full form.
* `bruinierFunke_part6_full` — row 7.10.3 in `SeventeenFunctions` form.
* `shadow_squareClass_expansion` — row 7.7.13, square-class `q`-expansion table.

## Numbered statements
None; this file contains counterparts of rows declared in other files of this folder, whose
statements are unchanged.
-/

open Complex Real Filter Topology Matrix Set
open scoped MatrixGroups UpperHalfPlane Manifold ComplexConjugate ContDiff
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP thetaZero)
open MockTheta.LerchSums (sqrtBranch Rab unaryTheta)
open MockTheta.ThirdOrder (xiHalf)
open MockTheta.SeventhOrder (F0 F1 F2 F7 G7 H7)
open MockTheta.SeventeenFunctions.R2 (Delta jInv jN)

namespace MockTheta.SeventeenFunctions

open private exists_sl2_cusp slashHalfInt_thetaZero_exp4 slashHalfInt_thetaZero_holo
  periodic_and_bdd_of_hasSum_nat weaklyHolomorphicCutter_to_part8 from MockTheta.SeventeenFunctions.R2Cutter
open private affineUHP_matrix_factor sqrtBranch_ofReal_mul nuTheta_eq_of_mul_c
  nonhol_series_smooth_half nonhol_series_ubar_term nonhol_series_fderiv_summable
  nonhol_series_vanish_coeffs poly_mul_exp_summable dm_gamma from MockTheta.SeventeenFunctions.MockModular
open private eulerian_expNat_eq inv_qPochhammer_moving_even inv_qPochhammer_moving_odd
  from MockTheta.SeventeenFunctions.Defs
open private H7_sl2_slash H7_principal_part_decay G7_radial_tendsto
  from MockTheta.SeventeenFunctions.ExplicitLimits
open private bf_exists_cosetReps bf_exists_cuspReps bf_exists_width bf_qper bf_qper_shift
  bf_slash_one from MockTheta.HarmonicMaass.Pairing

private lemma se_ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [mul_add, Complex.exp_add]

private lemma se_norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-2 * π * z.im) := by
  unfold ee; rw [Complex.norm_exp]
  congr 1; simp [Complex.mul_re]

private lemma se_norm_ee_lt_one {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  rw [se_norm_ee, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-! ### Row 7.9.1 (`p6:lem:E4Delta`): Absolute and locally uniform convergence of `E₄` -/

/-- **Row 7.9.1 (M1), explicit series convergence.** Mathlib's weight-4 Eisenstein series `E₄`
equals `(1/2) ∑_{(c,d) coprime} (c z + d)⁻⁴`, converging absolutely at every `z ∈ ℍ` and
locally uniformly on `ℍ`. -/
theorem E4_sum_convergence :
    (∀ z : ℍ, ModularForm.E₄ z =
      (1 / 2 : ℂ) * ∑' x : EisensteinSeries.gammaSet 1 1 0, EisensteinSeries.eisSummand 4 x z) ∧
    (∀ z : ℍ, Summable (fun x : EisensteinSeries.gammaSet 1 1 0 ↦
      ‖EisensteinSeries.eisSummand 4 x z‖)) ∧
    TendstoLocallyUniformly
      (fun (s : Finset (EisensteinSeries.gammaSet 1 1 0)) (z : ℍ) ↦
        (1 / 2 : ℂ) * ∑ x ∈ s, EisensteinSeries.eisSummand 4 x z)
      (fun z : ℍ ↦ ModularForm.E₄ z) atTop := by
  have hE4_eq : ∀ z : ℍ, ModularForm.E₄ z =
      (1 / 2 : ℂ) * ∑' x : EisensteinSeries.gammaSet 1 1 0, EisensteinSeries.eisSummand 4 x z := by
    intro z
    change ((1 / 2 : ℂ) • EisensteinSeries.eisensteinSeriesSIF (N := 1) 0 4 z) = _
    rw [smul_eq_mul, EisensteinSeries.eisensteinSeriesSIF_apply, eisensteinSeries]
  have habs : ∀ z : ℍ, Summable (fun x : EisensteinSeries.gammaSet 1 1 0 ↦
      ‖EisensteinSeries.eisSummand 4 x z‖) := by
    intro z
    have hk : (2 : ℝ) < ((4 : ℤ) : ℝ) := by norm_num
    have hnorm : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 ↦ ‖x.val‖ ^ (-(4 : ℤ))) := by
      exact_mod_cast (EisensteinSeries.summable_one_div_norm_rpow hk).subtype
        (· ∈ EisensteinSeries.gammaSet 1 1 0)
    have hpos : 0 < (z : ℂ).im := z.im_pos
    have hz_mem : z ∈ UpperHalfPlane.verticalStrip |(z : ℂ).re| (z : ℂ).im :=
      ⟨le_rfl, le_rfl⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (hnorm.mul_left (EisensteinSeries.r ⟨⟨|(z : ℂ).re|, (z : ℂ).im⟩, hpos⟩ ^ (-((4 : ℤ) : ℝ))))
    simpa only [EisensteinSeries.eisSummand, one_div, ← _root_.zpow_neg, norm_zpow,
      ← Real.rpow_intCast, Int.cast_neg] using
      EisensteinSeries.summand_bound_of_mem_verticalStrip (by norm_num : (0 : ℝ) ≤ (4 : ℤ)) x hpos hz_mem
  have hlu : TendstoLocallyUniformly
      (fun (s : Finset (EisensteinSeries.gammaSet 1 1 0)) (z : ℍ) ↦
        (1 / 2 : ℂ) * ∑ x ∈ s, EisensteinSeries.eisSummand 4 x z)
      (fun z : ℍ ↦ ModularForm.E₄ z) atTop := by
    have hbase := EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly
      (k := (4 : ℤ)) (by norm_num) (N := 1) (0 : Fin 2 → ZMod 1)
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hbase ⊢
    intro K hK
    have hK' := hbase K hK
    rw [Metric.tendstoUniformlyOn_iff] at hK' ⊢
    intro ε hε
    filter_upwards [hK' (2 * ε) (by positivity)] with s hs z hz
    rw [hE4_eq z, ← eisensteinSeries]
    have hdist : dist ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 4 z)
        ((1 / 2 : ℂ) * ∑ x ∈ s, EisensteinSeries.eisSummand 4 x z) =
        (1 / 2 : ℝ) * dist (eisensteinSeries (N := 1) 0 4 z)
          (∑ x ∈ s, EisensteinSeries.eisSummand 4 x z) := by
      rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul]
      norm_num
    rw [hdist]
    have hlt := hs z hz
    linarith
  exact ⟨hE4_eq, habs, hlu⟩

/-- **Row 7.9.1 (`p6:lem:E4Delta`), full form.** Combines `R2.E4_Delta` with explicit absolute
and locally uniform convergence of the coprime Eisenstein series sum for `E₄`. -/
theorem E4_Delta_full :
    (DifferentiableOn ℂ (fun z : ℂ ↦ LerchSums.eta z ^ 24) {z : ℂ | 0 < z.im} ∧
      (∀ z : ℍ, Delta z = ee (z : ℂ) * ∏' m : ℕ, (1 - ee (z : ℂ) ^ (m + 1)) ^ 24) ∧
      (∀ z : ℍ, Delta z ≠ 0) ∧
      (∀ (γ : SL(2, ℤ)) (z : ℍ),
        Delta (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 12 * Delta z)) ∧
    ((∀ z : ℍ, ModularForm.E₄ z =
        (1 / 2 : ℂ) * ∑' x : EisensteinSeries.gammaSet 1 1 0, EisensteinSeries.eisSummand 4 x z) ∧
      (∀ z : ℍ, Summable (fun x : EisensteinSeries.gammaSet 1 1 0 ↦
        ‖EisensteinSeries.eisSummand 4 x z‖)) ∧
      TendstoLocallyUniformly
        (fun (s : Finset (EisensteinSeries.gammaSet 1 1 0)) (z : ℍ) ↦
          (1 / 2 : ℂ) * ∑ x ∈ s, EisensteinSeries.eisSummand 4 x z)
        (fun z : ℍ ↦ ModularForm.E₄ z) atTop ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then ModularForm.E₄ ⟨z, hz⟩ else 0)
        {z : ℂ | 0 < z.im} ∧
      (∀ (γ : SL(2, ℤ)) (z : ℍ),
        ModularForm.E₄ (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 4 * ModularForm.E₄ z) ∧
      (∃ C4 : ℝ, 0 < C4 ∧ ∀ z : ℍ, 1 ≤ (z : ℂ).im →
        ‖ModularForm.E₄ z - 1‖ ≤ C4 * ((z : ℂ).im) ^ (-3 : ℤ)) ∧
      (∃ ε4 : ℂ → ℂ, DifferentiableOn ℂ ε4 {q : ℂ | ‖q‖ < 1} ∧ ε4 0 = 1 ∧
        ∀ z : ℍ, ModularForm.E₄ z = ε4 (ee (z : ℂ)))) :=
  ⟨R2.E4_Delta.1, E4_sum_convergence.1, E4_sum_convergence.2.1, E4_sum_convergence.2.2,
    R2.E4_Delta.2⟩

/-! ### Row 7.9.3 (`p6:lem:jN`): First equality of (c) and full `j_N` cusp lemma -/

/-- **Row 7.9.3(c), both equalities.** For `N = k² N₀` and `σ 1 0 = k`,
`j_N(σ w) = j(w / N₀ + d / (k N₀)) = ε⁻¹ x⁻¹ Ψ(ε x)` with `x = e(w / N₀)`, `ε = e(d / (k N₀))`. -/
theorem jN_cusps_key_identity {N : ℕ} (hN : 0 < N)
    (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0) (hN_eq : N = k ^ 2 * N0) (σ : SL(2, ℤ))
    (hσ10 : σ 1 0 = (k : ℤ)) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} ∧ Ψ 0 = 1 ∧
      ∀ w : ℍ,
        let z : ℍ := ⟨(w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ), by
          have him : ((w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)).im =
              (w : ℂ).im / (N0 : ℝ) := by
            rw [Complex.add_im, ← Complex.ofReal_natCast N0, Complex.div_ofReal_im,
              ← Complex.ofReal_intCast (σ 1 1), ← Complex.ofReal_natCast (k * N0),
              Complex.div_ofReal_im, Complex.ofReal_im, zero_div, add_zero]
          rw [him]; exact div_pos w.im_pos (Nat.cast_pos.mpr hN0)⟩
        let x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
        let ε : ℂ := ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ))
        jN N hN (σ • w) = jInv z ∧ jInv z = ε⁻¹ * x⁻¹ * Ψ (ε * x) := by
  obtain ⟨_, hJ2, ⟨Ψ, hΨ_diff, hΨ_zero, hΨ_eq⟩⟩ := R2.j_facts
  refine ⟨Ψ, hΨ_diff, hΨ_zero, fun w ↦ ?_⟩
  dsimp only
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hN0_ne : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  set z : ℍ := ⟨(w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ), by
    have him : ((w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)).im =
        (w : ℂ).im / (N0 : ℝ) := by
      rw [Complex.add_im, ← Complex.ofReal_natCast N0, Complex.div_ofReal_im,
        ← Complex.ofReal_intCast (σ 1 1), ← Complex.ofReal_natCast (k * N0),
        Complex.div_ofReal_im, Complex.ofReal_im, zero_div, add_zero]
    rw [him]; exact div_pos w.im_pos (Nat.cast_pos.mpr hN0)⟩
  have hz_val : (z : ℂ) = (w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ) := rfl
  let M : ℤ := (k : ℤ) * (N0 : ℤ) * σ 0 0
  let γM : SL(2, ℤ) := ⟨!![M, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩
  have hact : scaleUHP N hN (σ • w) = γM • z := by
    apply UpperHalfPlane.ext
    change (N : ℂ) * ((σ • w : ℍ) : ℂ) = ((γM • z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden_ne : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero σ w
    have hdet : (σ 0 0 : ℂ) * (σ 1 1 : ℂ) - (σ 0 1 : ℂ) * (k : ℂ) = 1 := by
      have h := σ.2; rw [Matrix.det_fin_two, hσ10] at h; exact_mod_cast h
    have hNC : (N : ℂ) = (k : ℂ) ^ 2 * (N0 : ℂ) := by exact_mod_cast hN_eq
    change (N : ℂ) * (((σ 0 0 : ℂ) * (w : ℂ) + (σ 0 1 : ℂ)) /
        ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ))) =
      ((M : ℂ) * (z : ℂ) + (-1 : ℂ)) / ((1 : ℂ) * (z : ℂ) + (0 : ℂ))
    rw [one_mul, add_zero]
    have hz_eq : (z : ℂ) = ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) / ((k : ℂ) * (N0 : ℂ)) := by
      rw [hz_val]; push_cast; field_simp [hk_ne, hN0_ne]
    have hden_k : (σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) = (k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ) := by
      rw [hσ10]; push_cast; rfl
    rw [hden_k] at hden_ne ⊢
    have hMC : (M : ℂ) = (k : ℂ) * (N0 : ℂ) * (σ 0 0 : ℂ) := by
      simp only [M]; push_cast; rfl
    have hnum_rhs : (M : ℂ) * (z : ℂ) + (-1 : ℂ) =
        (σ 0 0 : ℂ) * ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) - 1 := by
      rw [hMC, hz_eq]; field_simp [hk_ne, hN0_ne]; ring
    rw [hnum_rhs, hz_eq, hNC]
    field_simp [hk_ne, hN0_ne, hden_ne]
    linear_combination -hdet
  have h1 : jN N hN (σ • w) = jInv z := by
    unfold jN; rw [hact, hJ2]
  have h2 : jInv z =
      (ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)))⁻¹ * (ee ((w : ℂ) / (N0 : ℂ)))⁻¹ *
        Ψ (ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)) * ee ((w : ℂ) / (N0 : ℂ))) := by
    rw [hΨ_eq z]
    have hzez : ee (z : ℂ) =
        ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)) * ee ((w : ℂ) / (N0 : ℂ)) := by
      rw [hz_val, se_ee_add, mul_comm]
    have hneg : ee (-(z : ℂ)) =
        (ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)))⁻¹ * (ee ((w : ℂ) / (N0 : ℂ)))⁻¹ := by
      have hinv : ee (-(z : ℂ)) = (ee (z : ℂ))⁻¹ := by simp [ee, Complex.exp_neg]
      rw [hinv, hzez, mul_inv, mul_comm]
    rw [hzez, hneg]
  exact ⟨h1, h2⟩

/-- **Row 7.9.3 (`p6:lem:jN`), full form.** Combines (a), explicit (b) (`jN_cusps_explicit`), and
both equalities of (c) (`jN_cusps_key_identity`). -/
theorem jN_cusps_full {N : ℕ} (hN : 0 < N) :
    (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)
        {z : ℂ | 0 < z.im} ∧
      ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, jN N hN (γ • τ) = jN N hN τ) ∧
    (∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ σ' : SL(2, ℤ),
      ∃ (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'), g * D' = N ∧ ∀ w : ℍ,
        jN N hN (σ' • w) = jInv (affineUHP g D' b'' hg hD' w) ∧
        Summable (fun n : ℕ ↦ ‖c n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))‖) ∧
        HasSum (fun n : ℕ ↦ c n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
          ee (((((n : ℤ) - 1) * (g : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))) (jN N hN (σ' • w))) ∧
    (∀ (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0) (_hN_eq : N = k ^ 2 * N0) (σ : SL(2, ℤ)),
      σ 1 0 = (k : ℤ) →
      ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {q : ℂ | ‖q‖ < 1} ∧ Ψ 0 = 1 ∧
        ∀ w : ℍ,
          let z : ℍ := ⟨(w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ), by
            have him : ((w : ℂ) / (N0 : ℂ) + (σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ)).im =
                (w : ℂ).im / (N0 : ℝ) := by
              rw [Complex.add_im, ← Complex.ofReal_natCast N0, Complex.div_ofReal_im,
                ← Complex.ofReal_intCast (σ 1 1), ← Complex.ofReal_natCast (k * N0),
                Complex.div_ofReal_im, Complex.ofReal_im, zero_div, add_zero]
            rw [him]; exact div_pos w.im_pos (Nat.cast_pos.mpr hN0)⟩
          let x : ℂ := ee ((w : ℂ) / (N0 : ℂ))
          let ε : ℂ := ee ((σ 1 1 : ℂ) / ((k * N0 : ℕ) : ℂ))
          jN N hN (σ • w) = jInv z ∧ jInv z = ε⁻¹ * x⁻¹ * Ψ (ε * x)) :=
  ⟨(R2.jN_cusps hN).1, jN_cusps_explicit hN, jN_cusps_key_identity hN⟩

/-! ### Explicit-level cutters: rows 7.9.5, 7.9.7, and 7.7.30 -/

/-- Explicit-level counterpart of `WeaklyHolomorphicCutter k2 g`: records the exact level `N'`
(`0 < N'`, `4 ∣ N'`) on which `(W1)` (on `Γ(N')`) and `(W2)` (cusp `HasSum` with step `1/N'`) hold. -/
def WeaklyHolomorphicCutterAt (k2 : ℤ) (N' : ℕ) (g : ℍ → ℂ) : Prop :=
  DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) {z : ℂ | 0 < z.im} ∧
  0 < N' ∧ 4 ∣ N' ∧
  (∀ A ∈ CongruenceSubgroup.Gamma N', ∀ τ : ℍ,
    g (A • τ) = nuTheta A ^ k2 * (sqrtBranch ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ^ k2 * g τ) ∧
  (∀ σ : SL(2, ℤ), ∃ (rσ : ℚ) (b : ℕ → ℂ),
    ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ b n * ee ((rσ + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ)))
        (slashHalfInt k2 g σ w))

theorem WeaklyHolomorphicCutterAt.toCutter {k2 : ℤ} {N' : ℕ} {g : ℍ → ℂ}
    (hg : WeaklyHolomorphicCutterAt k2 N' g) : WeaklyHolomorphicCutter k2 g :=
  ⟨hg.1, N', hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩

theorem weaklyHolomorphicCutter_iff_exists_at {k2 : ℤ} {g : ℍ → ℂ} :
    WeaklyHolomorphicCutter k2 g ↔ ∃ N' : ℕ, WeaklyHolomorphicCutterAt k2 N' g := by
  constructor
  · rintro ⟨hd, N', hN', h4, hW1, hW2⟩; exact ⟨N', hd, hN', h4, hW1, hW2⟩
  · rintro ⟨_, hg⟩; exact hg.toCutter

set_option maxHeartbeats 600000 in
/-- For any `N > 0` with `4 ∣ N` and any polynomial `p : Polynomial ℂ`, the cutter
`θ_p(τ) = θ(τ) · p(j_N(τ))` satisfies `WeaklyHolomorphicCutterAt 1 N θ_p` (with exact level `N`,
including the `HasSum` cusp expansion with step `1/N` at every `σ' ∈ SL(2, ℤ)`). -/
theorem theta_mul_poly_jN_cutterAt {N : ℕ} (hN : 0 < N) (hN_4 : 4 ∣ N) (p : Polynomial ℂ) :
    WeaklyHolomorphicCutterAt 1 N (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) := by
  obtain ⟨⟨hjN_diff, hjN_inv⟩, hjN_cusp, _⟩ := R2.jN_cusps hN
  have hθ_cut : WeaklyHolomorphicCutter 1 (fun z ↦ thetaZero (z : ℂ)) :=
    (R2.theta_cusp_expansion (σ := ModularGroup.S) (by decide)).2.2.2
  have hθ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z else 0)
      {z : ℂ | 0 < z.im} := hθ_cut.1
  have hθP_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ if hz : 0 < z.im then thetaZero z * p.eval (jN N hN ⟨z, hz⟩) else 0)
      {z : ℂ | 0 < z.im} := by
    have hp_jN : DifferentiableOn ℂ
        (fun z : ℂ ↦ p.eval (if hz : 0 < z.im then jN N hN ⟨z, hz⟩ else 0)) {z : ℂ | 0 < z.im} :=
      p.differentiable.differentiableOn.comp hjN_diff (Set.mapsTo_univ _ _)
    refine (hθ_diff.fun_mul hp_jN).congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    simp only [dite_eq_left hz']
  refine ⟨hθP_diff, hN, hN_4, ?_, ?_⟩
  · intro A hA τ
    have hA0 : A ∈ CongruenceSubgroup.Gamma0 N := by
      rw [CongruenceSubgroup.Gamma0_mem]
      exact ((CongruenceSubgroup.Gamma_mem).mp hA).2.2.1
    have hA4 : A ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hN_4)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma0_mem).mp hA0))
    dsimp only
    rw [zpow_one, zpow_one, hjN_inv A hA0 τ, MockTheta.FifthOrderVector.Theta.theta_gamma0_four hA4 τ]
    ring
  · intro σ'
    obtain ⟨g', D', b'', c_j, hg'_pos, hD'_pos, hmul', hj_sum⟩ := hjN_cusp σ'
    obtain ⟨b_θ, hθ_sum⟩ := slashHalfInt_thetaZero_exp4 σ'
    let J : ℍ → ℂ := fun w ↦ ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) * jN N hN (σ' • w)
    have hJ_sum : ∀ w : ℍ, HasSum (fun n : ℕ ↦
        (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ))) *
          ee (((((n * g' : ℕ) : ℂ) / (D' : ℂ))) * (w : ℂ))) (J w) := by
      intro w
      have h1 := (hj_sum w).mul_left (ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)))
      refine h1.congr_fun fun n ↦ ?_
      have hexp : ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
          ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)) =
          ee (((((n * g' : ℕ) : ℂ) / (D' : ℂ))) * (w : ℂ)) := by
        rw [← se_ee_add]; congr 1
        have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
        push_cast; field_simp [hD'_ne]; ring
      symm
      calc ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
            (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ)) *
              ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ)))
          = (c_j n * ee (((((n : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ))) *
              (ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) *
                ee (((((n : ℤ) - 1) * (g' : ℤ) : ℤ) : ℂ) / (D' : ℂ) * (w : ℂ))) := by ring
        _ = _ := by rw [hexp]
    let c_J : ℕ → ℂ := fun m ↦
      if g' ∣ m then c_j (m / g') * ee ((((((m / g' : ℕ) : ℤ) - 1) * b'' : ℤ) : ℂ) / (D' : ℂ))
      else 0
    have hJ_sumD : ∀ w : ℍ,
        HasSum (fun m : ℕ ↦ c_J m * ee (((m : ℂ) / (D' : ℂ)) * (w : ℂ))) (J w) := by
      intro w
      have hinj : Function.Injective (fun n : ℕ ↦ n * g') :=
        fun a b h ↦ Nat.eq_of_mul_eq_mul_right hg'_pos h
      have hsupp : ∀ m ∉ Set.range (fun n : ℕ ↦ n * g'),
          c_J m * ee (((m : ℂ) / (D' : ℂ)) * (w : ℂ)) = 0 := by
        intro m hm
        have hnd : ¬ g' ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, by linarith⟩
        simp [c_J, hnd]
      rw [← Function.Injective.hasSum_iff hinj hsupp]
      refine (hJ_sum w).congr_fun fun n ↦ ?_
      have hdvd : g' ∣ n * g' := dvd_mul_left g' n
      have hdiv : (n * g') / g' = n := Nat.mul_div_cancel n hg'_pos
      simp only [Function.comp_apply, c_J, ite_eq_left hdvd, hdiv]
    obtain ⟨hJ_perD, hJ_bdd⟩ := periodic_and_bdd_of_hasSum_nat hD'_pos hJ_sumD
    obtain ⟨hθ_per4, hθ_bdd⟩ := periodic_and_bdd_of_hasSum_nat (by norm_num : 0 < 4) hθ_sum
    let d : ℕ := p.natDegree
    let r₀ : ℚ := ((d * g' : ℕ) : ℚ) / (D' : ℚ)
    let H : ℍ → ℂ := fun w ↦
      ee ((r₀ : ℂ) * (w : ℂ)) *
        slashHalfInt 1 (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ' w
    have hH_expr : ∀ w : ℍ, H w =
        slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w *
          ∑ j ∈ Finset.range (d + 1),
            p.coeff j * ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) * (J w) ^ j := by
      intro w
      dsimp only [H, slashHalfInt]
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [J, r₀]
      rw [mul_pow]
      have hexp : ee (((((d * g' : ℕ) : ℚ) / (D' : ℚ) : ℚ) : ℂ) * (w : ℂ)) =
          ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) *
            ee (((g' : ℂ) / (D' : ℂ)) * (w : ℂ)) ^ j := by
        dsimp only [ee]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hdj : ((d - j : ℕ) : ℂ) + (j : ℂ) = (d : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel hjle
        have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
        push_cast; field_simp [hD'_ne]; rw [← hdj]; ring
      rw [hexp]; ring
    have hH_per : Function.Periodic (H ∘ UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
      have hper_mul : ∀ {f : ℍ → ℂ} {M : ℕ} (m : ℕ),
          Function.Periodic (f ∘ UpperHalfPlane.ofComplex) ((M : ℝ) : ℂ) →
          Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (((m * M : ℕ) : ℝ) : ℂ) := by
        intro f M m hf
        simpa [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using hf.nat_mul m
      have hθ_perN : Function.Periodic ((slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ') ∘
          UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
        obtain ⟨qN, hqN⟩ := hN_4
        have h1 := hper_mul qN hθ_per4
        rwa [show qN * 4 = N by linarith] at h1
      have hJ_perN : Function.Periodic (J ∘ UpperHalfPlane.ofComplex) ((N : ℝ) : ℂ) := by
        have h1 := hper_mul g' hJ_perD
        rwa [hmul'] at h1
      intro w
      by_cases hw : 0 < w.im
      · have hw' : 0 < (w + ((N : ℝ) : ℂ)).im := by simpa using hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw']
        rw [hH_expr, hH_expr]
        have hθ_w : slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w + ((N : ℝ) : ℂ), hw'⟩ =
            slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w, hw⟩ := by
          simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
            UpperHalfPlane.ofComplex_apply_of_im_pos hw'] using hθ_perN w
        have hJ_w : J ⟨w + ((N : ℝ) : ℂ), hw'⟩ = J ⟨w, hw⟩ := by
          simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
            UpperHalfPlane.ofComplex_apply_of_im_pos hw'] using hJ_perN w
        rw [hθ_w, hJ_w]
        refine congrArg (slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' ⟨w, hw⟩ * ·) ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine congrArg (fun u ↦ p.coeff j * u * J ⟨w, hw⟩ ^ j) ?_
        dsimp only [ee]
        rw [mul_add, mul_add, Complex.exp_add]
        have hD'_ne : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
        have hNC : ((N : ℝ) : ℂ) = (g' : ℂ) * (D' : ℂ) := by
          rw [Complex.ofReal_natCast]; exact_mod_cast hmul'.symm
        have hmul_int : 2 * π * I * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * ((N : ℝ) : ℂ)) =
            ((((d - j) * g' * g' : ℕ) : ℂ) * (2 * π * I)) := by
          rw [hNC]; push_cast; field_simp [hD'_ne]
        rw [hmul_int, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      · have hw' : ¬ 0 < (w + ((N : ℝ) : ℂ)).im := by simpa using hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
          UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]
    have hH_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hθ_md : DifferentiableOn ℂ
          ((slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ') ∘ UpperHalfPlane.ofComplex)
          {z : ℂ | 0 < z.im} :=
        UpperHalfPlane.mdifferentiable_iff.mp (slashHalfInt_thetaZero_holo σ')
      let mob' : ℂ → ℂ := fun z ↦
        ((σ' 0 0 : ℂ) * z + (σ' 0 1 : ℂ)) / ((σ' 1 0 : ℂ) * z + (σ' 1 1 : ℂ))
      have hmob'_diff : DifferentiableOn ℂ mob' {z : ℂ | 0 < z.im} :=
        ((differentiable_id.const_mul _).add_const _).differentiableOn.fun_div
          ((differentiable_id.const_mul _).add_const _).differentiableOn
          fun z hz ↦ MockTheta.LerchSums.j_ne_zero σ' ⟨z, hz⟩
      have hmob'_maps : Set.MapsTo mob' {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
        have hval : mob' z = ((σ' • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob']
        rw [hval]; exact (σ' • (⟨z, hz⟩ : ℍ)).im_pos
      have hjN_comp : DifferentiableOn ℂ
          (fun z : ℂ ↦ p.eval (if h : 0 < (mob' z).im then jN N hN ⟨mob' z, h⟩ else 0))
          {z : ℂ | 0 < z.im} :=
        p.differentiable.differentiableOn.comp (hjN_diff.comp hmob'_diff hmob'_maps)
          (Set.mapsTo_univ _ _)
      have hee_r : DifferentiableOn ℂ (fun z : ℂ ↦ ee ((r₀ : ℂ) * z)) {z : ℂ | 0 < z.im} :=
        (((differentiable_id.const_mul _).const_mul _).cexp).differentiableOn
      refine ((hee_r.fun_mul hθ_md).fun_mul hjN_comp).congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      have hmz : 0 < (mob' z).im := hmob'_maps hz
      have hact_eq : (⟨mob' z, hmz⟩ : ℍ) = σ' • (⟨z, hz'⟩ : ℍ) := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob']
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz',
        dite_eq_left hmz, hact_eq, H, slashHalfInt]
      ring
    have hH_bdd : UpperHalfPlane.IsBoundedAtImInfty H := by
      rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hθ_bdd hJ_bdd ⊢
      obtain ⟨Cθ, yθ, hCθ⟩ := hθ_bdd
      obtain ⟨CJ, yJ, hCJ⟩ := hJ_bdd
      let B_θ : ℝ := max Cθ 0
      let B_J : ℝ := max CJ 0
      refine ⟨B_θ * ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ * B_J ^ j, max yθ yJ, fun w hw ↦ ?_⟩
      rw [hH_expr w, norm_mul]
      have h1 : ‖slashHalfInt 1 (fun z ↦ thetaZero (z : ℂ)) σ' w‖ ≤ B_θ :=
        (hCθ w (le_trans (le_max_left _ _) hw)).trans (le_max_left _ _)
      have h2 : ‖J w‖ ≤ B_J :=
        (hCJ w (le_trans (le_max_right _ _) hw)).trans (le_max_left _ _)
      have h3 : ‖∑ j ∈ Finset.range (d + 1),
          p.coeff j * ee (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)) * (J w) ^ j‖ ≤
          ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ * B_J ^ j := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_pow, se_norm_ee]
        have hee_le1 : Real.exp (-2 * π * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have him : (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im =
              ((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ)) * (w : ℂ).im := by
            rw [show ((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) =
              (((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ) : ℝ) : ℂ) by push_cast; rfl]
            simp [Complex.mul_im]
          rw [him]
          have hnn : 0 ≤ ((((d - j) * g' : ℕ) : ℝ) / (D' : ℝ)) * (w : ℂ).im :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w.im_pos.le
          nlinarith [Real.pi_pos]
        have hpow_le : ‖J w‖ ^ j ≤ B_J ^ j := pow_le_pow_left₀ (norm_nonneg _) h2 j
        calc ‖p.coeff j‖ * Real.exp (-2 * π * (((((d - j) * g' : ℕ) : ℂ) / (D' : ℂ)) * (w : ℂ)).im) *
              ‖J w‖ ^ j
            ≤ ‖p.coeff j‖ * 1 * B_J ^ j :=
              mul_le_mul (mul_le_mul_of_nonneg_left hee_le1 (norm_nonneg _)) hpow_le
                (pow_nonneg (norm_nonneg _) j) (by positivity)
          _ = ‖p.coeff j‖ * B_J ^ j := by ring
      exact mul_le_mul h1 h3 (norm_nonneg _) (le_max_right _ _)
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let ΦH : ℂ → ℂ := UpperHalfPlane.cuspFunction (N : ℝ) H
    have hΦH_diff : DifferentiableOn ℂ ΦH (Metric.ball (0 : ℂ) 1) := fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact (UpperHalfPlane.differentiableAt_cuspFunction hNR hH_per hH_holo hH_bdd hq).differentiableWithinAt
    have hΦH_eq : ∀ w : ℍ, ΦH (ee ((w : ℂ) / (N : ℂ))) = H w := fun w ↦ by
      have hqp : Function.Periodic.qParam (N : ℝ) (w : ℂ) = ee ((w : ℂ) / (N : ℂ)) := by
        simp [Function.Periodic.qParam, ee]; congr 1; ring
      rw [← hqp]
      exact UpperHalfPlane.eq_cuspFunction (f := H) w hNR.ne' hH_per
    refine ⟨-r₀, fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n ΦH 0, fun w ↦ ?_⟩
    have hq_mem : ee ((w : ℂ) / (N : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      apply se_norm_ee_lt_one
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; exact div_pos w.im_pos hNR
    have htay := Complex.hasSum_taylorSeries_on_ball hΦH_diff hq_mem
    rw [hΦH_eq w] at htay
    have hmul := htay.mul_left (ee (-(r₀ : ℂ) * (w : ℂ)))
    have hH_canc : ee (-(r₀ : ℂ) * (w : ℂ)) * H w =
        slashHalfInt 1 (fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ)) σ' w := by
      dsimp only [H]
      rw [← mul_assoc, ← se_ee_add, show -(r₀ : ℂ) * (w : ℂ) + (r₀ : ℂ) * (w : ℂ) = 0 by ring,
        show ee (0 : ℂ) = 1 by simp [ee], one_mul]
    rw [hH_canc] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [sub_zero, smul_eq_mul]
    have hexp : ee (-(r₀ : ℂ) * (w : ℂ)) * ee ((w : ℂ) / (N : ℂ)) ^ n =
        ee (((-r₀ + (n : ℚ) / (N : ℚ) : ℚ) : ℂ) * (w : ℂ)) := by
      dsimp only [ee]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring

/-- **Row 7.9.5 (`p6:prop:cutter`), full explicit-level form.** Same as `exists_cutter_eventual`,
exposing the explicit level `N' = N = k² N₀` in part (b) (`WeaklyHolomorphicCutterAt 1 (k² N₀) θP`). -/
theorem exists_cutter_explicit_level (σ : SL(2, ℤ)) {k : ℕ} (hk : 0 < k) (hk1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (hE : ∀ ν ∈ E, ν ≤ 0) (C : ℚ → ℂ)
    (N0 : ℕ) (hN0_pos : 0 < N0) (hN0_4 : 4 ∣ N0)
    (hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) (hN : 0 < k ^ 2 * N0) :
    ∃ p : Polynomial ℂ,
      let θP : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
      (DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then θP ⟨z, hz⟩ else 0)
          {z : ℂ | 0 < z.im} ∧
        ∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θP (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θP τ) ∧
      WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θP ∧
      WeaklyHolomorphicCutter 1 θP ∧
      (∃ K : ℝ, 0 < K ∧ ∀ w : ℍ, 1 ≤ (w : ℂ).im →
        ‖slashHalf θP σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
          K * Real.exp (-2 * π * (w : ℂ).im / (N0 : ℝ))) ∧
      ∀ (u : ℍ → ℂ) (εu y₀ K' : ℝ), 0 < εu →
        (∀ w : ℍ, (w : ℂ).re = -((σ 1 1 : ℝ) / (k : ℝ)) → y₀ ≤ (w : ℂ).im →
          ‖slashHalf u σ w - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ))‖ ≤
            K' * Real.exp (-εu * (w : ℂ).im)) →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          u (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht) -
            θP (radialTau ((σ 0 0 : ℚ) / (k : ℚ)) ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨p, ha, hb, hc, hd⟩ := exists_cutter_eventual σ hk hk1 E hE C N0 hN0_pos hN0_4 hN0_int hN
  have hN4 : 4 ∣ k ^ 2 * N0 := dvd_mul_of_dvd_right hN0_4 (k ^ 2)
  exact ⟨p, ha, theta_mul_poly_jN_cutterAt hN hN4 p, hb, hc, hd⟩

/-- **Row 7.9.7 (a)–(c), explicit level `N = k² N₀` form.** For every `M : TwentyFn` and `r : ℚ`,
exposes `σ ∈ SL(2, ℤ)` with `σ(i∞) = r` and `σ 1 0 = k > 0`, principal part `(E, C)` of `ĥ_M`
at `σ`, `N₀ > 0` with `4 ∣ N₀` and `N₀ · E ⊆ ℤ`, exact level `N = k² N₀`, and cutter
`θ_ζ = θ · p(j_{k²N₀})` satisfying `Γ₀(k²N₀)`-modularity, `WeaklyHolomorphicCutterAt 1 (k² N₀) θ_ζ`,
and all three radial limits `-L_ζ`, `-L_ζ + c_M e(γ r)`, `e(-γ r)(-L_ζ) + c_M`. -/
theorem R2_explicit_level (M : TwentyFn) (r : ℚ) :
    ∃ (Lζ : ℂ) (σ : SL(2, ℤ)) (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0)
      (E : Finset ℚ) (C : ℚ → ℂ),
      σ 1 0 = (k : ℤ) ∧ (σ 0 0 : ℚ) / (k : ℚ) = r ∧
      4 ∣ N0 ∧ (∀ ν ∈ E, ν ≤ 0) ∧ (∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) ∧
      HasFinitePrincipalPartAt (completion M) σ E C ∧
      Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 Lζ) ∧
      have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0
      ∃ p : Polynomial ℂ,
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
        (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series M.gammaExp 1 0 (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ))
          (𝓝 (-Lζ + M.constShift * ee ((M.gammaExp : ℂ) * (r : ℂ)))) ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          M.series (ee (radialTau r ht : ℂ)) -
            ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(M.gammaExp : ℂ) * (r : ℂ)) * (-Lζ) + M.constShift)) := by
  obtain ⟨Lζ, hLζ⟩ := (nonholPart_radial_limit M r one_pos).1
  have hLζ' : Tendsto (fun t : ℝ ↦ nonholPart M ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by simpa using hLζ
  have hper' : Tendsto (fun t : ℝ ↦ periodStar (shadowFn M) ((r : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Lζ) := by
    refine hLζ'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have him : 0 < ((r : ℂ) + (t : ℂ) * I).im := by simpa using ht
    exact (shadow_explicit M).2.2.2.1 ⟨_, him⟩
  obtain ⟨σ, hσ0, hσr⟩ := exists_sl2_cusp r
  set k : ℕ := (σ 1 0).natAbs with hkdef
  have hk : 0 < k := Int.natAbs_pos.mpr hσ0.ne'
  have hk1 : σ 1 0 = (k : ℤ) := (Int.natAbs_of_nonneg hσ0.le).symm
  obtain ⟨E, C, hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩ :=
    (completion_hasFinitePrincipalParts M one_pos).1 σ
  have hpp : HasFinitePrincipalPartAt (completion M) σ E C :=
    ⟨hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩
  let N0 : ℕ := 4 * ∏ ν ∈ E, ν.den
  have hN0_pos : 0 < N0 := mul_pos (by norm_num) (Finset.prod_pos fun ν _ ↦ ν.pos)
  have hN0_4 : 4 ∣ N0 := dvd_mul_right 4 _
  have hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ) := by
    intro ν hν
    obtain ⟨t, ht⟩ : ν.den ∣ N0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hν) 4
    refine ⟨(t : ℤ) * ν.num, ?_⟩
    have hnum : (ν.den : ℚ) * ν = (ν.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num ν
    rw [ht]; push_cast; linear_combination (t : ℚ) * hnum
  have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
  obtain ⟨p, ha, hcutAt, -, -, hd⟩ :=
    exists_cutter_explicit_level σ hk hk1 E hE C N0 hN0_pos hN0_4 hN0_int hN
  have hz := hd (completion M) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨Lζ, σ, k, N0, hk, hN0_pos, E, C, hk1, hσr, hN0_4, hE, hN0_int, hpp, hLζ', hper',
    p, ha.2, hcutAt, ?_⟩
  set θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
  have hdiv : Tendsto (fun t : ℝ ↦ t / (2 * π)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * π)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have h1 : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
        θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Lζ)) := by
    have := hz.sub (hLζ'.comp hdiv)
    rw [zero_sub] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    have hrad : (radialTau r ht : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    have hn : nonholPart M (radialTau r ht : ℂ) =
        completion M (radialTau r ht) - M.holoPart (radialTau r ht : ℂ) := by
      have hpos : 0 < ((radialTau r ht : ℍ) : ℂ).im := (radialTau r ht).im_pos
      change completionC M _ - _ = _
      rw [completionC, dite_eq_left hpos]
    have hh : normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) =
        M.holoPart (radialTau r ht : ℂ) := by simp [normalisedH, TwentyFn.holoPart]
    simp only [Function.comp_apply]
    rw [← hrad, hn, hh]; ring
  have hee : ∀ a : ℂ, Tendsto (fun t : ℝ ↦ ee (a * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ee (a * (r : ℂ)))) := fun a ↦ by
    have hc : Continuous (fun t : ℝ ↦ ee (a * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
      unfold ee; fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨h1, ?_, ?_⟩
  · refine (h1.add ((hee (M.gammaExp : ℂ)).const_mul M.constShift)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    change normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) - _ +
      M.constShift * ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) = _
    unfold normalisedH; ring
  · refine (((hee (-(M.gammaExp : ℂ))).mul h1).add_const M.constShift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht]
    change ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * _ + _ = _
    have hmul : ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) *
        ee ((M.gammaExp : ℂ) * (radialTau r ht : ℂ)) = 1 := by
      unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    unfold normalisedH
    rw [Nat.cast_one, one_mul]
    linear_combination (M.series (ee (radialTau r ht : ℂ)) - M.constShift) * hmul

/-- **Row 7.9.7(d), explicit level `N = k² N₀` form.** Dilated `(R2)` for all twenty functions
exposing `N = k² N₀`, `Γ₀(k² N₀)` modularity, and `WeaklyHolomorphicCutterAt 1 (k² N₀) θ_{ζ,L}`. -/
theorem R2_dilated_twenty_explicit_level (M : TwentyFn) (r : ℚ) {L : ℕ} (hL : 0 < L) :
    ∃ (Λ : ℂ) (σ : SL(2, ℤ)) (k N0 : ℕ) (hk : 0 < k) (hN0 : 0 < N0)
      (E : Finset ℚ) (C : ℚ → ℂ),
      σ 1 0 = (k : ℤ) ∧ (σ 0 0 : ℚ) / (k : ℚ) = r ∧
      4 ∣ N0 ∧ (∀ ν ∈ E, ν ≤ 0) ∧ (∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ)) ∧
      HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hL τ)) σ E C ∧
      Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 Λ) ∧
      have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0
      ∃ p : Polynomial ℂ,
        let θζ : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN (k ^ 2 * N0) hN τ)
        (∀ γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * N0), ∀ τ : ℍ,
          θζ (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ τ) ∧
        WeaklyHolomorphicCutterAt 1 (k ^ 2 * N0) θζ ∧
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) -
            θζ (radialTau r ht) else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Λ)) := by
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  obtain ⟨Λ, hΛ⟩ := (nonholPart_radial_limit M r hLq).1
  have hΛ' : Tendsto (fun t : ℝ ↦ nonholPart M ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by simpa using hΛ
  obtain ⟨σ, hσ0, hσr⟩ := exists_sl2_cusp r
  set k : ℕ := (σ 1 0).natAbs
  have hk : 0 < k := Int.natAbs_pos.mpr hσ0.ne'
  have hk1 : σ 1 0 = (k : ℤ) := (Int.natAbs_of_nonneg hσ0.le).symm
  obtain ⟨E, C, hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩ :=
    (completion_hasFinitePrincipalParts M hL).2 σ
  have hpp : HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hL τ)) σ E C :=
    ⟨hE, εu, y₀, Cu, hεu, hy₀, hCu, hbu⟩
  let N0 : ℕ := 4 * ∏ ν ∈ E, ν.den
  have hN0_pos : 0 < N0 := mul_pos (by norm_num) (Finset.prod_pos fun ν _ ↦ ν.pos)
  have hN0_4 : 4 ∣ N0 := dvd_mul_right 4 _
  have hN0_int : ∀ ν ∈ E, ∃ m : ℤ, (N0 : ℚ) * ν = (m : ℚ) := by
    intro ν hν
    obtain ⟨t, ht⟩ : ν.den ∣ N0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hν) 4
    refine ⟨(t : ℤ) * ν.num, ?_⟩
    have hnum : (ν.den : ℚ) * ν = (ν.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num ν
    rw [ht]; push_cast; linear_combination (t : ℚ) * hnum
  have hN : 0 < k ^ 2 * N0 := mul_pos (pow_pos hk 2) hN0_pos
  obtain ⟨p, ha, hcutAt, -, -, hd⟩ :=
    exists_cutter_explicit_level σ hk hk1 E hE C N0 hN0_pos hN0_4 hN0_int hN
  have hz := hd (fun τ ↦ completion M (scaleUHP L hL τ)) εu y₀ Cu hεu fun w _ hw ↦ hbu w hw
  rw [hσr] at hz
  refine ⟨Λ, σ, k, N0, hk, hN0_pos, E, C, hk1, hσr, hN0_4, hE, hN0_int, hpp, hΛ',
    p, ha.2, hcutAt, ?_⟩
  have hdiv : Tendsto (fun t : ℝ ↦ t / (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t / (2 * Real.pi)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (mul_pos two_pos Real.pi_pos)
  have := hz.sub (hΛ'.comp hdiv)
  rw [zero_sub] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [dite_eq_left ht, dite_eq_left ht]
  have hrad : (L : ℂ) * ((r : ℂ) + ((t / (2 * Real.pi) : ℝ) : ℂ) * I) =
      ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := rfl
  have hn : nonholPart M ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
      completion M (scaleUHP L hL (radialTau r ht)) -
        M.holoPart ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := by
    have hpos : 0 < ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ).im :=
      (scaleUHP L hL (radialTau r ht)).im_pos
    change completionC M _ - _ = _
    rw [completionC, dite_eq_left hpos]
  have hh : normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift (radialTau r ht) =
      M.holoPart ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) := by
    simp only [normalisedH, TwentyFn.holoPart]
    have e2 : ((scaleUHP L hL (radialTau r ht) : ℍ) : ℂ) =
        (L : ℂ) * ((radialTau r ht : ℍ) : ℂ) := rfl
    rw [e2]; push_cast; congr 2; ring
  simp only [Function.comp_apply]
  rw [hrad, hn, hh]; ring

/-! ### Row 7.7.30 (`p6:lem:cutterclosed`): `p6:eq:cutterslash` and exact levels `2LN', 2LN', N'` -/

/-- **Row 7.7.30, equation `p6:eq:cutterslash`.** For `α = !![A, B; 0, D]` (`A, D > 0`, `B ∈ ℤ`)
and `σ ∈ SL(2, ℤ)`, with `α σ = σ' β`, `β = !![g₀, b''; 0, D']` (`g₀ D' = A D`),
`((g ∘ α) |_{k₂/2} σ)(w) = (D / D')^{k₂/2} (g |_{k₂/2} σ')((g₀ w + b'') / D')`. -/
theorem cutter_slash_affineUHP (k2 : ℤ) (g : ℍ → ℂ) {A D : ℕ} (B : ℤ) (hA : 0 < A) (hD : 0 < D)
    (σ : SL(2, ℤ)) :
    ∃ (σ' : SL(2, ℤ)) (g₀ D' : ℕ) (B' : ℤ) (hg₀ : 0 < g₀) (hD' : 0 < D'),
      g₀ * D' = A * D ∧
      ∀ w : ℍ,
        slashHalfInt k2 (fun τ ↦ g (affineUHP A D B hA hD τ)) σ w =
          ((Real.sqrt ((D : ℝ) / (D' : ℝ)) : ℝ) : ℂ) ^ k2 *
            slashHalfInt k2 g σ' (affineUHP g₀ D' B' hg₀ hD' w) := by
  obtain ⟨σ', g₀, D', B', hg₀, hD', hmul, hact, hj⟩ := affineUHP_matrix_factor A D B hA hD σ
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD'R : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
  have hratio_pos : (0 : ℝ) < (D : ℝ) / (D' : ℝ) := div_pos hDR hD'R
  set α : ℂ := ((Real.sqrt ((D : ℝ) / (D' : ℝ)) : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hratio_pos).ne'
  refine ⟨σ', g₀, D', B', hg₀, hD', hmul, fun w ↦ ?_⟩
  unfold slashHalfInt
  dsimp only
  rw [hact w, hj w, sqrtBranch_ofReal_mul hratio_pos]
  change _ = α ^ k2 * ((α * _) ^ (-k2) * _)
  rw [mul_zpow, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hα_ne, add_neg_cancel, zpow_zero, one_mul]

private lemma cutterAt_of_affineUHP {k2 : ℤ} {g : ℍ → ℂ} {N' M A D : ℕ} {B : ℤ}
    (hN' : 0 < N') (hM : 0 < M) (hM4 : 4 ∣ M) (hA : 0 < A) (hD : 0 < D)
    (hdiv : N' * (A * D) ∣ M)
    (hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0)
      {z : ℂ | 0 < z.im})
    (hg_cusp : ∀ σ : SL(2, ℤ), ∃ (rσ : ℚ) (b : ℕ → ℂ),
      ∀ w : ℍ,
        HasSum (fun n : ℕ ↦ b n * ee ((rσ + (n : ℚ) / (N' : ℚ) : ℚ) * (w : ℂ)))
          (slashHalfInt k2 g σ w))
    (hW1 : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ,
      g (affineUHP A D B hA hD (γ • τ)) =
        nuTheta γ ^ k2 * (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) ^ k2 *
          g (affineUHP A D B hA hD τ)) :
    WeaklyHolomorphicCutterAt k2 M (fun τ ↦ g (affineUHP A D B hA hD τ)) := by
  refine ⟨?_, hM, hM4, hW1, ?_⟩
  · let φ : ℂ → ℂ := fun z ↦ ((A : ℂ) * z + (B : ℂ)) / (D : ℂ)
    have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} :=
      (((differentiable_id.const_mul _).add_const _).div_const _).differentiableOn
    have hφ_maps : Set.MapsTo φ {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
      fun z hz ↦ (affineUHP A D B hA hD ⟨z, hz⟩).im_pos
    refine (hg_diff.comp hφ_diff hφ_maps).congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    have hφz : 0 < (φ z).im := hφ_maps hz
    simp only [Function.comp_apply, dite_eq_left hz', dite_eq_left hφz]; rfl
  · intro σ
    obtain ⟨σ', g₀, D', B', hg₀, hD', hmul, hslash⟩ := cutter_slash_affineUHP k2 g B hA hD σ
    obtain ⟨rσ', b, hb⟩ := hg_cusp σ'
    set α : ℂ := ((Real.sqrt ((D : ℝ) / (D' : ℝ)) : ℝ) : ℂ)
    have hD'dvd : N' * D' ∣ M := by
      have h1 : D' ∣ A * D := ⟨g₀, by rw [← hmul, mul_comm]⟩
      exact dvd_trans (Nat.mul_dvd_mul_left N' h1) hdiv
    obtain ⟨qM, hqM⟩ := hD'dvd
    have hqM_pos : 0 < qM := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, mul_zero] at hqM; omega
    let step : ℕ := g₀ * qM
    have hstep_pos : 0 < step := mul_pos hg₀ hqM_pos
    let rσ : ℚ := rσ' * (g₀ : ℚ) / (D' : ℚ)
    let b' : ℕ → ℂ := fun k ↦
      if step ∣ k then
        α ^ k2 * b (k / step) *
          ee (((rσ' + ((k / step : ℕ) : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (B' : ℂ) / (D' : ℂ))
      else 0
    refine ⟨rσ, b', fun w ↦ ?_⟩
    rw [hslash w]
    have hbase := (hb (affineUHP g₀ D' B' hg₀ hD' w)).mul_left (α ^ k2)
    have hinj : Function.Injective (fun m : ℕ ↦ m * step) :=
      fun m₁ m₂ h ↦ Nat.eq_of_mul_eq_mul_right hstep_pos h
    have hsupp : ∀ k ∉ Set.range (fun m : ℕ ↦ m * step),
        b' k * ee (((rσ + (k : ℚ) / (M : ℚ) : ℚ) : ℂ) * (w : ℂ)) = 0 := by
      intro k hk
      have hndvd : ¬ step ∣ k := fun ⟨m, hm⟩ ↦ hk ⟨m, by linarith⟩
      simp [b', hndvd]
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    refine hbase.congr_fun fun m ↦ ?_
    have hdvd_m : step ∣ m * step := dvd_mul_left step m
    have hdiv_m : (m * step) / step = m := Nat.mul_div_cancel m hstep_pos
    simp only [Function.comp_apply, b', ite_eq_left hdvd_m, hdiv_m]
    have hD'_neC : (D' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD'.ne'
    have hN'_neC : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    have hMC : (M : ℂ) = (N' : ℂ) * (D' : ℂ) * (qM : ℂ) := by exact_mod_cast hqM
    have hstepC : (step : ℂ) = (g₀ : ℂ) * (qM : ℂ) := by dsimp only [step]; push_cast; ring
    have hexp : ee (((rσ' + (m : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (B' : ℂ) / (D' : ℂ)) *
        ee (((rσ + ((m * step : ℕ) : ℚ) / (M : ℚ) : ℚ) : ℂ) * (w : ℂ)) =
        ee (((rσ' + (m : ℚ) / (N' : ℚ) : ℚ) : ℂ) * (affineUHP g₀ D' B' hg₀ hD' w : ℂ)) := by
      dsimp only [ee, rσ, affineUHP]
      rw [← Complex.exp_add]
      congr 1; push_cast; rw [hstepC, hMC]
      have hqM_neC : (qM : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqM_pos.ne'
      field_simp [hD'_neC, hN'_neC, hqM_neC]; ring
    rw [mul_assoc (α ^ k2 * b m), hexp]; ring

set_option maxHeartbeats 800000 in
/-- **Row 7.7.30 (`p6:lem:cutterclosed`), explicit-level form.** If `g` has weight `k₂/2` and
exact level `N'` (`4 ∣ N'`), then `g(L τ)`, `g(τ / L)`, and `g(τ + n)` are weakly holomorphic
cutters of the same weight with exact levels `2 * L * N'`, `2 * L * N'`, and `N'` respectively. -/
theorem cutterClass_closed_explicit_level {k2 : ℤ} {N' : ℕ} {g : ℍ → ℂ}
    (hg : WeaklyHolomorphicCutterAt k2 N' g) {L : ℕ} (hL : 0 < L) (n : ℤ) :
    WeaklyHolomorphicCutterAt k2 (2 * L * N') (fun τ ↦ g (scaleUHP L hL τ)) ∧
    WeaklyHolomorphicCutterAt k2 (2 * L * N') (fun τ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
      have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
      exact div_pos τ.im_pos hL'⟩) ∧
    WeaklyHolomorphicCutterAt k2 N'
      (fun τ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) := by
  obtain ⟨hg_diff, hN', hN'4, hg_law, hg_cusp⟩ := hg
  have hN'4_copy := hN'4
  obtain ⟨q4, hq4⟩ := hN'4_copy
  have h8_dvd : (8 : ℤ) ∣ ((2 * L * N' : ℕ) : ℤ) := by
    refine ⟨(L : ℤ) * (q4 : ℤ), ?_⟩
    rw [hq4]; push_cast; ring
  have hM_pos : 0 < 2 * L * N' := by positivity
  have hM_4 : 4 ∣ 2 * L * N' := ⟨2 * L * q4, by rw [hq4]; ring⟩
  have hN'M : (N' : ℤ) ∣ ((2 * L * N' : ℕ) : ℤ) := ⟨2 * (L : ℤ), by push_cast; ring⟩
  have hLM : (L : ℤ) ∣ ((2 * L * N' : ℕ) : ℤ) := ⟨2 * (N' : ℤ), by push_cast; ring⟩
  -- Conjunct 1: `g(L τ)` at level `2 * L * N'`
  have h1 : WeaklyHolomorphicCutterAt k2 (2 * L * N') (fun τ ↦ g (scaleUHP L hL τ)) := by
    have hfn : (fun τ ↦ g (scaleUHP L hL τ)) = fun τ ↦ g (affineUHP L 1 0 hL one_pos τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [scaleUHP, affineUHP]
    rw [hfn]
    refine cutterAt_of_affineUHP hN' hM_pos hM_4 hL one_pos
      ⟨2, by ring⟩ hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
    have hb_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ γ 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
    have hc_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
    have hd_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    obtain ⟨qc, hqc⟩ := hc_dvd
    let c' : ℤ := 2 * (N' : ℤ) * qc
    have hc_eq : γ 1 0 = (L : ℤ) * c' := by
      dsimp only [c']; push_cast at hqc; linear_combination hqc
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (L : ℤ) * γ 0 1; c', γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
      linear_combination hdet + γ 0 1 * hc_eq⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod N') = 1
        have h0 : (((γ 0 0 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M ha_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
      · change (((L : ℤ) * γ 0 1 : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_trans hN'M hb_dvd) _
      · change ((c' : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨2 * qc, by dsimp only [c']; ring⟩
      · change ((γ 1 1 : ℤ) : ZMod N') = 1
        have h0 : (((γ 1 1 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M hd_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
    have hact : affineUHP L 1 0 hL one_pos (γ • τ) = γ' • affineUHP L 1 0 hL one_pos τ := by
      apply UpperHalfPlane.ext
      change ((L : ℂ) * ((γ • τ : ℍ) : ℂ) + 0) / 1 = ((γ' • affineUHP L 1 0 hL one_pos τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((L : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) + 0) / 1 =
        ((γ 0 0 : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (((L : ℤ) * γ 0 1 : ℤ) : ℂ)) /
          ((c' : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (γ 1 1 : ℂ))
      have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
      push_cast; rw [hcC]; ring
    have hden : (γ' 1 0 : ℂ) * (affineUHP L 1 0 hL one_pos τ : ℂ) + (γ' 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      change (c' : ℂ) * (((L : ℂ) * (τ : ℂ) + 0) / 1) + (γ 1 1 : ℂ) = _
      have hcC : (γ 1 0 : ℂ) = (L : ℂ) * (c' : ℂ) := by exact_mod_cast hc_eq
      rw [hcC]; ring
    have hd8 : γ 1 1 ≡ 1 [ZMOD 8] := by
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans h8_dvd hd_dvd)
    have hdL : γ 1 1 ≡ 1 [ZMOD (L : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans hLM hd_dvd)
    have hnu : nuTheta γ' = nuTheta γ :=
      (nuTheta_eq_of_mul_c hL (γ₁ := γ) (γ₂ := γ') rfl hc_eq hd8 hdL).symm
    rw [hact, hg_law γ' hγ'_mem, hden, hnu]
  -- Conjunct 2: `g(τ / L)` at level `2 * L * N'`
  have h2 : WeaklyHolomorphicCutterAt k2 (2 * L * N') (fun τ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
      have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
      exact div_pos τ.im_pos hL'⟩) := by
    have hfn : (fun τ : ℍ ↦ g ⟨(τ : ℂ) / (L : ℂ), by
        have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
        rw [← Complex.ofReal_natCast L, Complex.div_ofReal_im]
        exact div_pos τ.im_pos hL'⟩) = fun τ ↦ g (affineUHP 1 L 0 one_pos hL τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [affineUHP]
    rw [hfn]
    refine cutterAt_of_affineUHP hN' hM_pos hM_4 one_pos hL
      ⟨2, by ring⟩ hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    have ha_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.1, sub_self]
    have hb_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ γ 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.1
    have hc_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1
    have hd_dvd : ((2 * L * N' : ℕ) : ℤ) ∣ (γ 1 1 - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmem.2.2.2, sub_self]
    obtain ⟨qb, hqb⟩ := hb_dvd
    let b' : ℤ := 2 * (N' : ℤ) * qb
    have hb_eq : γ 0 1 = (L : ℤ) * b' := by
      dsimp only [b']; push_cast at hqb; linear_combination hqb
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, b'; (L : ℤ) * γ 1 0, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
      linear_combination hdet + γ 1 0 * hb_eq⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((γ 0 0 : ℤ) : ZMod N') = 1
        have h0 : (((γ 0 0 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M ha_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
      · change ((b' : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨2 * qb, by dsimp only [b']; ring⟩
      · change (((L : ℤ) * γ 1 0 : ℤ) : ZMod N') = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_trans hN'M hc_dvd) _
      · change ((γ 1 1 : ℤ) : ZMod N') = 1
        have h0 : (((γ 1 1 - 1 : ℤ) : ZMod N')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hN'M hd_dvd)
        push_cast at h0; exact sub_eq_zero.mp h0
    have hL_neC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hact : affineUHP 1 L 0 one_pos hL (γ • τ) = γ' • affineUHP 1 L 0 one_pos hL τ := by
      apply UpperHalfPlane.ext
      change ((1 : ℂ) * ((γ • τ : ℍ) : ℂ) + 0) / (L : ℂ) =
        ((γ' • affineUHP 1 L 0 one_pos hL τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((1 : ℂ) * (((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) + 0) / (L : ℂ) =
        ((γ 0 0 : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (b' : ℂ)) /
          ((((L : ℤ) * γ 1 0 : ℤ) : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ))
      have hbC : (γ 0 1 : ℂ) = (L : ℂ) * (b' : ℂ) := by exact_mod_cast hb_eq
      have hj_ne : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ τ
      push_cast; rw [hbC]
      have hden_eq : (L : ℂ) * (γ 1 0 : ℂ) * ((1 * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ) =
          (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by field_simp [hL_neC]; ring
      rw [hden_eq]; field_simp [hL_neC, hj_ne]; ring
    have hden : (γ' 1 0 : ℂ) * (affineUHP 1 L 0 one_pos hL τ : ℂ) + (γ' 1 1 : ℂ) =
        (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
      change (((L : ℤ) * γ 1 0 : ℤ) : ℂ) * (((1 : ℂ) * (τ : ℂ) + 0) / (L : ℂ)) + (γ 1 1 : ℂ) = _
      push_cast; field_simp [hL_neC]; ring
    have hd8 : γ' 1 1 ≡ 1 [ZMOD 8] := by
      change γ 1 1 ≡ 1 [ZMOD 8]
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans h8_dvd hd_dvd)
    have hdL : γ' 1 1 ≡ 1 [ZMOD (L : ℤ)] := by
      change γ 1 1 ≡ 1 [ZMOD (L : ℤ)]
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - γ 1 1 = -(γ 1 1 - 1) by ring]
      exact dvd_neg.mpr (dvd_trans hLM hd_dvd)
    have hnu : nuTheta γ' = nuTheta γ :=
      nuTheta_eq_of_mul_c hL (γ₁ := γ') (γ₂ := γ) rfl rfl hd8 hdL
    rw [hact, hg_law γ' hγ'_mem, hden, hnu]
  -- Conjunct 3: `g(τ + n)` at level `N'`
  have h3 : WeaklyHolomorphicCutterAt k2 N'
      (fun τ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) := by
    have hfn : (fun τ : ℍ ↦ g ⟨(τ : ℂ) + (n : ℂ), by simpa using τ.im_pos⟩) =
        fun τ ↦ g (affineUHP 1 1 n one_pos one_pos τ) := by
      funext τ; congr 1; apply UpperHalfPlane.ext; simp [affineUHP]
    rw [hfn]
    have hθ_shift : ∀ (k : ℤ) (w : ℍ), thetaZero ((w : ℂ) + (k : ℂ)) = thetaZero (w : ℂ) := by
      intro k w
      have hT := MockTheta.FifthOrderVector.Theta.theta_T_W_V.1
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        let w' : ℍ := ⟨(w : ℂ) + (m : ℂ), by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + (((m : ℤ) + 1 : ℤ) : ℂ) = (w' : ℂ) + 1 := by
          change _ = ((w : ℂ) + (m : ℂ)) + 1; push_cast; ring
        rw [h1, hT w']; exact ih
      | pred m ih =>
        let w' : ℍ := ⟨(w : ℂ) - (m : ℂ) - 1, by simpa using w.im_pos⟩
        have h1 : (w : ℂ) + ((-(m : ℤ) - 1 : ℤ) : ℂ) = (w' : ℂ) := by
          change _ = (w : ℂ) - (m : ℂ) - 1; push_cast; ring
        have h2 : (w' : ℂ) + 1 = (w : ℂ) + ((-(m : ℤ) : ℤ) : ℂ) := by
          change (w : ℂ) - (m : ℂ) - 1 + 1 = _; push_cast; ring
        rw [h1, ← hT w', h2]; exact ih
    have hθI_ne : thetaZero (UpperHalfPlane.I : ℂ) ≠ 0 := by
      intro h0
      have hhr : Summable (fun m : ℤ ↦ Real.exp (-2 * π * (m : ℝ) ^ 2)) := by
        have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1)) ^ k) :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
        have hnat : Summable (fun k : ℕ ↦ Real.exp (-2 * π * (k : ℝ) ^ 2)) := by
          refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hpi : (3 : ℝ) < π := Real.pi_gt_three
          have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
            rcases k with _ | k
            · simp
            · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              nlinarith
          nlinarith
        exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
      have hterm : ∀ m : ℤ,
          ee ((((m : ℝ) + 0 : ℝ) : ℂ) ^ 2 * (2 * (UpperHalfPlane.I : ℂ)) / 2 +
            (((m : ℝ) + 0 : ℝ) : ℂ) * (0 : ℂ)) =
            ((Real.exp (-2 * π * (m : ℝ) ^ 2) : ℝ) : ℂ) := fun m ↦ by
        simp only [ee, Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; rw [I_sq]; ring
      have hsum : HasSum (fun m : ℤ ↦ ((Real.exp (-2 * π * (m : ℝ) ^ 2) : ℝ) : ℂ))
          (thetaZero (UpperHalfPlane.I : ℂ)) := by
        unfold thetaZero MockTheta.FifthOrderVector.Theta.thetaChar
        simp_rw [hterm]
        exact (Complex.ofRealCLM.summable hhr).hasSum
      have hre := Complex.reCLM.hasSum hsum
      have hre' : HasSum (fun m : ℤ ↦ Real.exp (-2 * π * (m : ℝ) ^ 2)) 0 := by
        rw [h0, map_zero] at hre
        exact hre.congr_fun fun m ↦ by simp only [Complex.reCLM_apply, Complex.ofReal_re]
      have hle := hre'.summable.le_tsum (0 : ℤ) fun m _ ↦ (Real.exp_pos _).le
      rw [hre'.tsum_eq] at hle
      linarith [Real.exp_pos (-2 * π * ((0 : ℤ) : ℝ) ^ 2)]
    refine cutterAt_of_affineUHP hN' hN' hN'4 one_pos one_pos (by simp) hg_diff hg_cusp fun γ hγ τ ↦ ?_
    have hmem := (CongruenceSubgroup.Gamma_mem).mp hγ
    let γ' : SL(2, ℤ) :=
      ⟨!![γ 0 0 + n * γ 1 0, γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0;
          γ 1 0, γ 1 1 - n * γ 1 0], by
        rw [Matrix.det_fin_two_of]
        have hdet := γ.2; rw [Matrix.det_fin_two] at hdet; linear_combination hdet⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma N' := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (((γ 0 0 + n * γ 1 0 : ℤ) : ZMod N')) = 1
        push_cast; rw [hmem.1, hmem.2.2.1]; ring
      · change (((γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0 : ℤ) : ZMod N')) = 0
        push_cast; rw [hmem.2.1, hmem.2.2.2, hmem.1, hmem.2.2.1]; ring
      · exact hmem.2.2.1
      · change (((γ 1 1 - n * γ 1 0 : ℤ) : ZMod N')) = 1
        push_cast; rw [hmem.2.2.2, hmem.2.2.1]; ring
    have hγ'00 : γ' 0 0 = γ 0 0 + n * γ 1 0 := rfl
    have hγ'01 : γ' 0 1 = γ 0 1 + n * (γ 1 1 - γ 0 0) - n ^ 2 * γ 1 0 := rfl
    have hγ'10 : γ' 1 0 = γ 1 0 := rfl
    have hγ'11 : γ' 1 1 = γ 1 1 - n * γ 1 0 := rfl
    have hact : ∀ w : ℍ,
        affineUHP 1 1 n one_pos one_pos (γ • w) = γ' • affineUHP 1 1 n one_pos one_pos w := by
      intro w
      apply UpperHalfPlane.ext
      have haff : ∀ u : ℍ, (affineUHP 1 1 n one_pos one_pos u : ℂ) = (u : ℂ) + (n : ℂ) :=
        fun u ↦ by change ((1 : ℂ) * (u : ℂ) + (n : ℂ)) / 1 = _; ring
      rw [haff]
      have hL_eq : ((γ • w : ℍ) : ℂ) =
          ((γ 0 0 : ℂ) * (w : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      have hR_eq : ((γ' • affineUHP 1 1 n one_pos one_pos w : ℍ) : ℂ) =
          ((γ' 0 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 0 1 : ℂ)) /
            ((γ' 1 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 1 1 : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
      rw [hL_eq, hR_eq, haff, hγ'00, hγ'01, hγ'10, hγ'11]
      have hj_ne : (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ w
      push_cast
      have hden_eq : (γ 1 0 : ℂ) * ((w : ℂ) + (n : ℂ)) + ((γ 1 1 : ℂ) - (n : ℂ) * (γ 1 0 : ℂ)) =
          (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := by ring
      rw [hden_eq, eq_div_iff hj_ne, add_mul, div_mul_cancel₀ _ hj_ne]; ring
    have hden : ∀ w : ℍ,
        (γ' 1 0 : ℂ) * (affineUHP 1 1 n one_pos one_pos w : ℂ) + (γ' 1 1 : ℂ) =
          (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := fun w ↦ by
      rw [hγ'10, hγ'11]
      change (γ 1 0 : ℂ) * (((1 : ℂ) * (w : ℂ) + (n : ℂ)) / 1) +
        (((γ 1 1 - n * γ 1 0 : ℤ) : ℂ)) = _
      push_cast; ring
    have hnu : nuTheta γ' = nuTheta γ := by
      have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hN'4)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmem.2.2.1)
      have hγ'4 : γ' ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hN'4)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma_mem).mp hγ'_mem).2.2.1)
      have haff_I : (affineUHP 1 1 n one_pos one_pos UpperHalfPlane.I : ℂ) =
          (UpperHalfPlane.I : ℂ) + (n : ℂ) := by
        change ((1 : ℂ) * (UpperHalfPlane.I : ℂ) + (n : ℂ)) / 1 = _; ring
      have haff_γI : (affineUHP 1 1 n one_pos one_pos (γ • UpperHalfPlane.I) : ℂ) =
          ((γ • UpperHalfPlane.I : ℍ) : ℂ) + (n : ℂ) := by
        change ((1 : ℂ) * ((γ • UpperHalfPlane.I : ℍ) : ℂ) + (n : ℂ)) / 1 = _; ring
      have hL1 := MockTheta.FifthOrderVector.Theta.theta_gamma0_four hγ4 UpperHalfPlane.I
      have hR1 := MockTheta.FifthOrderVector.Theta.theta_gamma0_four hγ'4
        (affineUHP 1 1 n one_pos one_pos UpperHalfPlane.I)
      rw [← hact UpperHalfPlane.I, haff_γI, hθ_shift n (γ • UpperHalfPlane.I),
        hden UpperHalfPlane.I, haff_I, hθ_shift n UpperHalfPlane.I, hL1] at hR1
      have hsb_ne : sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
        MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ UpperHalfPlane.I)
      have hprod_ne : sqrtBranch ((γ 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (γ 1 1 : ℂ)) *
          thetaZero (UpperHalfPlane.I : ℂ) ≠ 0 := mul_ne_zero hsb_ne hθI_ne
      exact mul_right_cancel₀ hprod_ne (by linear_combination -hR1)
    rw [hact τ, hg_law γ' hγ'_mem, hden τ, hnu]
  exact ⟨h1, h2, h3⟩

/-! ### Row 7.3.6 (`p6:lem:eulerall`): Explicit 20-row Eulerian table -/

/-- Positive `q`-Pochhammer factor `(q^u; q^m)_{n + s}` for the explicit 20-row Eulerian table. -/
def mkPosEulerianFactor (u m s : ℕ) (hm : 0 < m) : EulerianFactor :=
  { c := 1, hc_root := ⟨1, Nat.one_pos, one_pow 1⟩, u := u, m := m, hm_pos := hm, s := s }

/-- Negative `q`-Pochhammer factor `(-q^u; q^m)_{n + s}` for the explicit 20-row Eulerian table. -/
def mkNegEulerianFactor (u m s : ℕ) (hm : 0 < m) : EulerianFactor :=
  { c := -1, hc_root := ⟨2, by norm_num, by norm_num⟩, u := u, m := m, hm_pos := hm, s := s }

private lemma hden_pos_ef {f : EulerianFactor} {u m s : ℕ} {hm : 0 < m} (hu : u ≠ 0)
    (hf : f = mkPosEulerianFactor u m s hm) : ¬(f.c = 1 ∧ f.u = 0) := by
  subst hf; simp [mkPosEulerianFactor, hu]

private lemma hden_neg_ef {f : EulerianFactor} {u m s : ℕ} {hm : 0 < m}
    (hf : f = mkNegEulerianFactor u m s hm) : ¬(f.c = 1 ∧ f.u = 0) := by
  subst hf; norm_num [mkNegEulerianFactor]

private lemma tri_succ_succ (n : ℕ) :
    (1 : ℚ) / 2 * (n : ℚ) ^ 2 + (3 : ℚ) / 2 * (n : ℚ) + (2 : ℚ) / 2 =
      (((n + 1) * (n + 2) / 2 : ℕ) : ℚ) := by
  have hev : 2 ∣ (n + 1) * (n + 2) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  have hcast : (((n + 1) * (n + 2) / 2 : ℕ) : ℚ) * 2 =
      ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hev
  push_cast at hcast ⊢; linarith

private lemma tri_self_succ (n : ℕ) :
    (1 : ℚ) / 2 * (n : ℚ) ^ 2 + (1 : ℚ) / 2 * (n : ℚ) + (0 : ℚ) / 2 =
      ((n * (n + 1) / 2 : ℕ) : ℚ) := by
  have hev : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hcast : ((n * (n + 1) / 2 : ℕ) : ℚ) * 2 = (n : ℚ) * ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hev
  push_cast at hcast ⊢; linarith

/-- **Row 7.3.6 (`p6:lem:eulerall`), explicit 20-row table.** Maps each of the 20 mock theta
functions to its explicit `EulerianTerm` `(e(n), num, den)`. -/
def twentyEulerianData : TwentyFn → EulerianTerm
  | .f =>
      let f1 := mkNegEulerianFactor 1 1 0 Nat.one_pos
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1, f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> exact hden_neg_ef rfl⟩
  | .phi =>
      let f1 := mkNegEulerianFactor 2 2 0 (by norm_num)
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_neg_ef hf⟩
  | .psi =>
      let f1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      ⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_pos_ef one_ne_zero hf⟩
  | .chi =>
      let fn := mkNegEulerianFactor 1 1 0 Nat.one_pos
      let fd := mkNegEulerianFactor 3 3 0 (by norm_num)
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [fn], [fd],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_neg_ef hf⟩
  | .omega =>
      let f1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      ⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
        [], [f1, f1], fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> exact hden_pos_ef one_ne_zero rfl⟩
  | .nu =>
      let f1 := mkNegEulerianFactor 1 2 1 (by norm_num)
      ⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_neg_ef hf⟩
  | .rho =>
      let fn := mkPosEulerianFactor 1 2 1 (by norm_num)
      let fd := mkPosEulerianFactor 3 6 1 (by norm_num)
      ⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
        [fn], [fd], fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_pos_ef (by norm_num) hf⟩
  | .f0 =>
      let f1 := mkNegEulerianFactor 1 1 0 Nat.one_pos
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_neg_ef hf⟩
  | .F0 =>
      let f1 := mkPosEulerianFactor 1 2 0 (by norm_num)
      ⟨4, 0, 0, fun n ↦ ⟨2 * n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_pos_ef one_ne_zero hf⟩
  | .phi0 =>
      let f1 := mkNegEulerianFactor 1 2 0 (by norm_num)
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [f1], [],
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | .psi0 =>
      let f1 := mkNegEulerianFactor 1 1 0 Nat.one_pos
      ⟨1, 3, 2, fun n ↦ ⟨(n + 1) * (n + 2) / 2, tri_succ_succ n⟩, Or.inl (by norm_num), [f1], [],
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | .chi0 =>
      let fn := mkPosEulerianFactor 1 1 0 Nat.one_pos
      let fd1 := mkPosEulerianFactor 1 2 0 (by norm_num)
      let fd2 := mkPosEulerianFactor 2 2 0 (by norm_num)
      ⟨0, 2, 0, fun n ↦ ⟨n, by push_cast; ring⟩, Or.inr (by norm_num), [fn], [fd1, fd2],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hden_pos_ef one_ne_zero rfl
          · exact hden_pos_ef two_ne_zero rfl⟩
  | .f1 =>
      let f1 := mkNegEulerianFactor 1 1 0 Nat.one_pos
      ⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num), [], [f1],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_neg_ef hf⟩
  | .F1 =>
      let f1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      ⟨4, 4, 0, fun n ↦ ⟨2 * n ^ 2 + 2 * n, by push_cast; ring⟩, Or.inl (by norm_num),
        [], [f1], fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          exact hden_pos_ef one_ne_zero hf⟩
  | .phi1 =>
      let f1 := mkNegEulerianFactor 1 2 0 (by norm_num)
      ⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [f1], [],
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | .psi1 =>
      let f1 := mkNegEulerianFactor 1 1 0 Nat.one_pos
      ⟨1, 1, 0, fun n ↦ ⟨n * (n + 1) / 2, tri_self_succ n⟩, Or.inl (by norm_num), [f1], [],
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | .chi1 =>
      let fn := mkPosEulerianFactor 1 1 0 Nat.one_pos
      let fd1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      let fd2 := mkPosEulerianFactor 2 2 0 (by norm_num)
      ⟨0, 2, 0, fun n ↦ ⟨n, by push_cast; ring⟩, Or.inr (by norm_num), [fn], [fd1, fd2],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hden_pos_ef one_ne_zero rfl
          · exact hden_pos_ef two_ne_zero rfl⟩
  | .sevF0 =>
      let fn := mkPosEulerianFactor 1 1 0 Nat.one_pos
      let fd1 := mkPosEulerianFactor 1 2 0 (by norm_num)
      let fd2 := mkPosEulerianFactor 2 2 0 (by norm_num)
      ⟨2, 0, 0, fun n ↦ ⟨n ^ 2, by push_cast; ring⟩, Or.inl (by norm_num), [fn], [fd1, fd2],
        fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hden_pos_ef one_ne_zero rfl
          · exact hden_pos_ef two_ne_zero rfl⟩
  | .sevF1 =>
      let fn := mkPosEulerianFactor 1 1 0 Nat.one_pos
      let fd1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      let fd2 := mkPosEulerianFactor 2 2 0 (by norm_num)
      ⟨2, 4, 2, fun n ↦ ⟨(n + 1) ^ 2, by push_cast; ring⟩, Or.inl (by norm_num),
        [fn], [fd1, fd2], fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hden_pos_ef one_ne_zero rfl
          · exact hden_pos_ef two_ne_zero rfl⟩
  | .sevF2 =>
      let fn := mkPosEulerianFactor 1 1 0 Nat.one_pos
      let fd1 := mkPosEulerianFactor 1 2 1 (by norm_num)
      let fd2 := mkPosEulerianFactor 2 2 0 (by norm_num)
      ⟨2, 2, 0, fun n ↦ ⟨n ^ 2 + n, by push_cast; ring⟩, Or.inl (by norm_num),
        [fn], [fd1, fd2], fun _ hf ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hden_pos_ef one_ne_zero rfl
          · exact hden_pos_ef two_ne_zero rfl⟩

/-- **Row 7.3.6 (`p6:lem:eulerall`), explicit evaluation.** Every one of the twenty mock theta
functions equals `(twentyEulerianData M).eval q` for all `‖q‖ < 1`. -/
theorem twentyEulerianData_eval (M : TwentyFn) :
    ∀ q : ℂ, ‖q‖ < 1 → M.series q = (twentyEulerianData M).eval q := by
  intro q hq
  cases M
  · -- f
    simp only [TwentyFn.series, thirdOrder_f_eq_thirdF, ThirdLocal.thirdF, twentyEulerianData,
      EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor, sq]
  · -- phi
    simp only [TwentyFn.series, thirdOrder_phi_eq_thirdPhi, ThirdLocal.thirdPhi, twentyEulerianData,
      EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- psi
    simp only [TwentyFn.series, thirdOrder_psi_eq_thirdPsi, ThirdLocal.thirdPsi, twentyEulerianData,
      EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp [mkPosEulerianFactor]
  · -- chi
    simp only [TwentyFn.series, thirdOrder_chi_eq_thirdChi hq, (chi_product_form hq).2,
      ThirdLocal.thirdChiProd, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- f0
    simp only [TwentyFn.series, Fifth.f0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- f1
    simp only [TwentyFn.series, Fifth.f1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- F0
    simp only [TwentyFn.series, Fifth.F0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2) (by push_cast; ring)]
    simp [mkPosEulerianFactor]
  · -- F1
    simp only [TwentyFn.series, Fifth.F1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [mkPosEulerianFactor]
  · -- phi0
    simp only [TwentyFn.series, Fifth.phi0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- phi1
    simp only [TwentyFn.series, Fifth.phi1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp [mkNegEulerianFactor]
  · -- psi0
    simp only [TwentyFn.series, Fifth.psi0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) * (n + 2) / 2) (tri_succ_succ n)]
    simp [mkNegEulerianFactor]
  · -- psi1
    simp only [TwentyFn.series, Fifth.psi1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n * (n + 1) / 2) (tri_self_succ n)]
    simp [mkNegEulerianFactor]
  · -- chi0
    simp only [TwentyFn.series, Fifth.chi0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n n (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mkPosEulerianFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_even hq n, mul_div_assoc]
  · -- chi1
    simp only [TwentyFn.series, Fifth.chi1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n n (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mkPosEulerianFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]
  · -- sevF0
    simp only [TwentyFn.series, MockTheta.SeventhOrder.F0, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mkPosEulerianFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_even hq n, mul_div_assoc]
  · -- sevF1
    simp only [TwentyFn.series, MockTheta.SeventhOrder.F1, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n ((n + 1) ^ 2) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mkPosEulerianFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]
  · -- sevF2
    simp only [TwentyFn.series, MockTheta.SeventhOrder.F2, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mkPosEulerianFactor, one_mul, pow_one, add_zero]
    rw [div_eq_mul_one_div, inv_qPochhammer_moving_odd hq n, mul_div_assoc]
  · -- omega
    simp only [TwentyFn.series, thirdOrder_omega_eq_thirdOmega, ThirdLocal.thirdOmega,
      twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [mkPosEulerianFactor, sq]
  · -- rho
    simp only [TwentyFn.series, thirdOrder_rho_eq_thirdRho hq, (rho_product_form hq).2,
      ThirdLocal.thirdRhoProd, twentyEulerianData, EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (2 * n ^ 2 + 2 * n) (by push_cast; ring)]
    simp [mkPosEulerianFactor]
  · -- nu
    simp only [TwentyFn.series, thirdOrder_nu_eq_thirdNu, ThirdLocal.thirdNu, twentyEulerianData,
      EulerianTerm.eval]
    refine tsum_congr fun n ↦ ?_
    rw [eulerian_expNat_eq _ n (n ^ 2 + n) (by push_cast; ring)]
    simp [mkNegEulerianFactor]

/-! ### Row 7.2.5 (`p6:def:R123`): Strict `RamanujanConditions` with preamble assumptions -/

/-- **Row 7.2.5 (`p6:def:R123`), strict form.** Bundles the preamble assumptions of Definition 7.2.5
(`IsEulerian M`, holomorphy on `{‖q‖ < 1}`, `0 < δ`) with `RamanujanConditions M γ δ cM`. -/
def RamanujanConditionsStrict (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (cM : ℂ) : Prop :=
  IsEulerian M ∧ DifferentiableOn ℂ M {q : ℂ | ‖q‖ < 1} ∧ 0 < δ ∧ RamanujanConditions M γ δ cM

private lemma twentyFn_isEulerian (M : TwentyFn) : IsEulerian M.series :=
  ⟨[twentyEulerianData M], fun q hq ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact twentyEulerianData_eval M q hq⟩

private lemma twentyFn_differentiableOn (M : TwentyFn) :
    DifferentiableOn ℂ M.series {q : ℂ | ‖q‖ < 1} := by
  have hall := all_converge.2
  cases M with
  | f => exact hall _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_f_eq_thirdF])
  | phi => exact hall _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_phi_eq_thirdPhi])
  | psi => exact hall _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_psi_eq_thirdPsi])
  | chi =>
    exact (hall ThirdLocal.thirdChiProd (by simp [allTwentySeries])).congr fun q hq ↦ by
      simp only [TwentyFn.series]; rw [thirdOrder_chi_eq_thirdChi hq, (chi_product_form hq).2]
  | omega =>
    exact (hall ThirdLocal.thirdOmega (by simp [allTwentySeries])).congr fun q _ ↦ by
      simp [TwentyFn.series, thirdOrder_omega_eq_thirdOmega]
  | nu =>
    exact (hall ThirdLocal.thirdNu (by simp [allTwentySeries])).congr fun q _ ↦ by
      simp [TwentyFn.series, thirdOrder_nu_eq_thirdNu]
  | rho =>
    exact (hall ThirdLocal.thirdRhoProd (by simp [allTwentySeries])).congr fun q hq ↦ by
      simp only [TwentyFn.series]; rw [thirdOrder_rho_eq_thirdRho hq, (rho_product_form hq).2]
  | f0 | f1 | F0 | F1 | phi0 | phi1 | psi0 | psi1 | chi0 | chi1 | sevF0 | sevF1 | sevF2 =>
    exact hall _ (by simp [allTwentySeries, TwentyFn.series])

/-- **Row 7.2.5 (`p6:def:R123`), strict form for all 17 functions.** Proves
`RamanujanConditionsStrict` for every `M : SeventeenFn` (both `M.series` and `(ofSeventeen M).series`,
with and without `c_M`, and for every dilation `L ≥ 1`). -/
theorem seventeen_ramanujanConditionsStrict (M : SeventeenFn) :
    let M20 := TwentyFn.ofSeventeen M
    RamanujanConditionsStrict M20.series M.gammaExp 1 M.constShift ∧
    RamanujanConditionsStrict M20.series M.gammaExp 1 0 ∧
    (∀ L : ℕ, 0 < L → M.levelK ∣ L →
      RamanujanConditionsStrict M20.series ((L : ℚ) * M.gammaExp) L M.constShift ∧
      RamanujanConditionsStrict M20.series ((L : ℚ) * M.gammaExp) L 0) := by
  obtain ⟨heul, hdiff, h1, h2, hdil⟩ := seventeen_are_RamanujanMock M
  exact ⟨⟨heul, hdiff, one_pos, h1⟩, ⟨heul, hdiff, one_pos, h2⟩,
    fun L hL hKL ↦ ⟨⟨heul, hdiff, hL, (hdil hL hKL).1⟩, ⟨heul, hdiff, hL, (hdil hL hKL).2⟩⟩⟩

/-- **Row 7.2.5 (`p6:def:R123`), strict form for all 20 functions** (including Watson's `ω, ρ, ν`). -/
theorem twenty_ramanujanConditionsStrict (M : TwentyFn) :
    RamanujanConditionsStrict M.series M.gammaExp 1 M.constShift ∧
    RamanujanConditionsStrict M.series M.gammaExp 1 0 := by
  have heul := twentyFn_isEulerian M
  have hdiff := twentyFn_differentiableOn M
  have hRC : RamanujanConditions M.series M.gammaExp 1 M.constShift := by
    refine ⟨?_, ?_, ?_⟩
    · have hR1 := (all_seventeen_R1 M).1
      have hsub : {r : ℚ | 0 < r ∧ r < 1 ∧
            IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r} ⊆
          {r : ℚ | 0 ≤ r ∧ r < 1 ∧
            IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r} :=
        fun _ hr ↦ ⟨hr.1.le, hr.2⟩
      exact hR1.mono hsub
    · intro r _ _
      obtain ⟨Lζ, -, -, N, hN, p, -, -, hcut, hlim, -, -⟩ := R2_explicit M r
      exact ⟨1, fun τ ↦ thetaZero (τ : ℂ) * p.eval (jN N hN τ), -Lζ, hcut, hlim⟩
    · intro k2 g hcut hall
      obtain ⟨Γ', v, hΓ', hg8⟩ := weaklyHolomorphicCutter_to_part8 hcut
      have hg8_wh : MockTheta.HarmonicMaass.WeaklyHolomorphicForm ((k2 : ℝ) / 2) Γ' v
          (fun z ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) :=
        ⟨hΓ', hg8.1, hg8.2.1, hg8.2.2⟩
      have hR3 : MockTheta.HarmonicMaass.R3ConclusionFull M.series (M.gammaExp : ℝ) M.constShift 1 := by
        cases M with
        | f => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .f
        | phi => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .phi
        | psi => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .psi
        | chi =>
          have h := MockTheta.HarmonicMaass.R3_full_for_seventeen .chi
          intro lam Γ'' vg g' hg' c a b hab
          have heq : ∀ τ : ℂ, 0 < τ.im →
              (TwentyFn.chi).series (ee τ ^ 1) = (SeventeenFn.chi).series (ee τ ^ 1) := by
            intro τ hτ
            rw [pow_one]
            exact TwentyFn.series_ofSeventeen .chi (se_norm_ee_lt_one hτ)
          have hcongr := h lam Γ'' vg g' hg' c a b hab
          have hExp_eq : ∀ (f₁ f₂ : ℂ → ℂ) (r : ℚ),
              (∀ τ : ℂ, 0 < τ.im → f₁ τ = f₂ τ) →
              MockTheta.HarmonicMaass.HasExpSingAt f₁ r → MockTheta.HarmonicMaass.HasExpSingAt f₂ r := by
            intro f₁ f₂ r h12 ⟨c₀, t₀, hc₀, ht₀, hf₁⟩
            refine ⟨c₀, t₀, hc₀, ht₀, fun t ht htt ↦ ?_⟩
            have him : 0 < (((r : ℝ) : ℂ) + (t : ℂ) * I).im := by simp [ht]
            rw [← h12 _ him]; exact hf₁ t ht htt
          have hγ_chi : SeventeenFn.chi.gammaExp = TwentyFn.chi.gammaExp := rfl
          have hc_chi : SeventeenFn.chi.constShift = TwentyFn.chi.constShift := rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · obtain ⟨r, hr, hs⟩ := hcongr.1
            exact ⟨r, hr, hExp_eq _ _ r (fun τ hτ ↦ by rw [heq τ hτ, hγ_chi, hc_chi]) hs⟩
          · obtain ⟨r, hr, hs⟩ := hcongr.2.1
            exact ⟨r, hr, hExp_eq _ _ r (fun τ hτ ↦ by rw [heq τ hτ]) hs⟩
          · obtain ⟨r, hr, hs⟩ := hcongr.2.2.1
            exact ⟨r, hr, hExp_eq _ _ r (fun τ hτ ↦ by rw [heq τ hτ, hγ_chi]) hs⟩
          · obtain ⟨r, hr, hs⟩ := hcongr.2.2.2
            exact ⟨r, hr, hExp_eq _ _ r (fun τ hτ ↦ by rw [heq τ hτ, hc_chi]) hs⟩
        | f0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .f0
        | f1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .f1
        | F0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .F0
        | F1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .F1
        | phi0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .phi0
        | phi1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .phi1
        | psi0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .psi0
        | psi1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .psi1
        | chi0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .chi0
        | chi1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .chi1
        | sevF0 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .sevF0
        | sevF1 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .sevF1
        | sevF2 => exact MockTheta.HarmonicMaass.R3_full_for_seventeen .sevF2
        | omega => exact MockTheta.HarmonicMaass.R3_full_for_watson .omega
        | rho => exact MockTheta.HarmonicMaass.R3_full_for_watson .rho
        | nu => exact MockTheta.HarmonicMaass.R3_full_for_watson .nu
      obtain ⟨r, hr, hsing⟩ := (hR3 ((k2 : ℝ) / 2) Γ' v
        (fun z ↦ if hz : 0 < z.im then g ⟨z, hz⟩ else 0) hg8_wh 0 0 1 zero_lt_one).1
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast hr.1.le
      have hr1 : r < (1 : ℚ) := by exact_mod_cast hr.2
      obtain ⟨C, t₀, ht₀, hC⟩ := hall r hr0 hr1
      obtain ⟨c₀, t₁, hc₀, ht₁, hE⟩ := hsing
      have h2π : (0 : ℝ) < 2 * π := by positivity
      have hlog_pos : 0 < Real.log (max C 0 + 2) + 1 := by
        have : 0 ≤ Real.log (max C 0 + 2) := Real.log_nonneg (by linarith [le_max_right C 0])
        linarith
      have hmin_pos : 0 < min (t₀ / (2 * π)) (min t₁ (c₀ / (Real.log (max C 0 + 2) + 1))) :=
        lt_min (div_pos ht₀ h2π) (lt_min ht₁ (div_pos hc₀ hlog_pos))
      let t_small : ℝ := min (t₀ / (2 * π)) (min t₁ (c₀ / (Real.log (max C 0 + 2) + 1))) / 2
      have hts_pos : 0 < t_small := half_pos hmin_pos
      have hts_lt_min : t_small < min (t₀ / (2 * π)) (min t₁ (c₀ / (Real.log (max C 0 + 2) + 1))) :=
        half_lt_self hmin_pos
      have hts_t1 : t_small < t₁ :=
        lt_of_lt_of_le hts_lt_min (le_trans (min_le_right _ _) (min_le_left _ _))
      have hts_t0 : 2 * π * t_small < t₀ := by
        have h1 : t_small < t₀ / (2 * π) := lt_of_lt_of_le hts_lt_min (min_le_left _ _)
        have h2 := (lt_div_iff₀ h2π).mp h1
        linarith
      have hts_log : t_small < c₀ / (Real.log (max C 0 + 2) + 1) :=
        lt_of_lt_of_le hts_lt_min (le_trans (min_le_right _ _) (min_le_right _ _))
      have hlo := hE t_small hts_pos hts_t1
      have hhi := hC (2 * π * t_small) (mul_pos h2π hts_pos) hts_t0
      have hrad_eq : radialTau r (mul_pos h2π hts_pos) =
          ⟨((r : ℝ) : ℂ) + (t_small : ℂ) * I, by simp [hts_pos]⟩ := by
        apply UpperHalfPlane.ext
        change (r : ℂ) + ((2 * π * t_small / (2 * π) : ℝ) : ℂ) * I =
          ((r : ℝ) : ℂ) + (t_small : ℂ) * I
        rw [mul_div_cancel_left₀ _ h2π.ne', Complex.ofReal_ratCast]
      have hval_eq :
          ee ((((1 : ℕ) * (M.gammaExp : ℝ) : ℝ) : ℂ) * (((r : ℝ) : ℂ) + (t_small : ℂ) * I)) *
              (M.series (ee (((r : ℝ) : ℂ) + (t_small : ℂ) * I) ^ 1) - M.constShift) -
            (if hz : 0 < (((r : ℝ) : ℂ) + (t_small : ℂ) * I).im then g ⟨_, hz⟩ else 0) =
          normalisedH M.series M.gammaExp 1 M.constShift (radialTau r (mul_pos h2π hts_pos)) -
            g (radialTau r (mul_pos h2π hts_pos)) := by
        have him : 0 < (((r : ℝ) : ℂ) + (t_small : ℂ) * I).im := by simp [hts_pos]
        rw [dite_eq_left him, hrad_eq]
        unfold normalisedH
        simp only [Nat.cast_one, one_mul, pow_one, Complex.ofReal_ratCast]
      dsimp only at hlo
      rw [hval_eq] at hlo
      have hlog_lt : Real.log (max C 0 + 2) < c₀ / t_small := by
        have h1 : t_small * (Real.log (max C 0 + 2) + 1) < c₀ := by
          have := (lt_div_iff₀ hlog_pos).mp hts_log; linarith
        have h2 : Real.log (max C 0 + 2) + 1 < c₀ / t_small := (lt_div_iff₀ hts_pos).mpr (by linarith)
        linarith
      have hexp_gt : max C 0 + 2 < Real.exp (c₀ / t_small) := by
        rw [← Real.exp_log (by linarith [le_max_right C 0] : (0 : ℝ) < max C 0 + 2)]
        exact Real.exp_lt_exp.mpr hlog_lt
      linarith [le_max_left C 0]
  exact ⟨⟨heul, hdiff, one_pos, hRC⟩,
    ⟨heul, hdiff, one_pos, (RamanujanConditions.addConst_clean M.series M.gammaExp 1 M.constShift).2.2.2.2.2.mp hRC⟩⟩

/-! ### Row 7.7.5 (`p6:lem:addconst`): Non-radial unit-disc neighborhood reading in (d) -/

/-- **Row 7.7.5 (`p6:lem:addconst`), full form.** Combines `RamanujanConditions.addConst_clean`
with the non-radial upper-half-plane / unit-disc neighborhood reading (`Im τ → 0⁺`, `Re τ → r`):
`D(τ) → c e(γ r)` along any approach in `ℍ`, and `h - g = O(1)` near `r` in `ℍ` iff `h' - g = O(1)`. -/
theorem RamanujanConditions.addConst_full (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) :
    let h : ℍ → ℂ := normalisedH M γ δ c
    let h' : ℍ → ℂ := normalisedH M γ δ 0
    let D : ℍ → ℂ := fun τ ↦ c * ee ((γ : ℂ) * (τ : ℂ))
    (∀ τ : ℍ, (τ : ℂ).im ≤ 1 → ‖D τ‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)) ∧
    (∀ r : ℚ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then D (radialTau r ht) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ r : ℚ, Tendsto (fun z : ℂ ↦ c * ee ((γ : ℂ) * z))
      (𝓝[{z : ℂ | 0 < z.im}] (r : ℂ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ r : ℚ, IsExponentialSingularityUHP h r ↔ IsExponentialSingularityUHP h' r) ∧
    (∀ (θ : ℍ → ℂ) (r : ℚ) (L : ℂ),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h' (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C) ↔
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C)) ∧
    (∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ τ : ℍ, ‖(τ : ℂ) - (r : ℂ)‖ < δ₀ → ‖h τ - g τ‖ ≤ C) ↔
      (∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ τ : ℍ, ‖(τ : ℂ) - (r : ℂ)‖ < δ₀ → ‖h' τ - g τ‖ ≤ C)) ∧
    (RamanujanConditions M γ δ c ↔ RamanujanConditions M γ δ 0) := by
  intro h h' D
  obtain ⟨hD_bd, hD_rad, hExp, hR2, hBdd_rad, hRC⟩ := RamanujanConditions.addConst_clean M γ δ c
  have hD_nonrad : ∀ r : ℚ, Tendsto (fun z : ℂ ↦ c * ee ((γ : ℂ) * z))
      (𝓝[{z : ℂ | 0 < z.im}] (r : ℂ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ)))) := fun r ↦ by
    have hc : Continuous (fun z : ℂ ↦ c * ee ((γ : ℂ) * z)) := by unfold ee; fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hBdd_nonrad : ∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ τ : ℍ, ‖(τ : ℂ) - (r : ℂ)‖ < δ₀ → ‖h τ - g τ‖ ≤ C) ↔
      (∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ τ : ℍ, ‖(τ : ℂ) - (r : ℂ)‖ < δ₀ → ‖h' τ - g τ‖ ≤ C) := by
    intro g r
    have hdiff : ∀ τ : ℍ, h τ = h' τ - D τ := fun τ ↦ by simp only [h, h', D, normalisedH]; ring
    have him_le : ∀ τ : ℍ, ‖(τ : ℂ) - (r : ℂ)‖ < 1 → (τ : ℂ).im ≤ 1 := fun τ hτ ↦ by
      have h1 : (τ : ℂ).im = ((τ : ℂ) - (r : ℂ)).im := by simp
      rw [h1]
      exact (Complex.im_le_norm _).trans hτ.le
    constructor
    · rintro ⟨C, δ₀, hδ₀, hC⟩
      refine ⟨C + ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|), min δ₀ 1, lt_min hδ₀ one_pos, fun τ hτ ↦ ?_⟩
      have h1 := hC τ (lt_of_lt_of_le hτ (min_le_left _ _))
      have h2 := hD_bd τ (him_le τ (lt_of_lt_of_le hτ (min_le_right _ _)))
      have heq : h' τ - g τ = (h τ - g τ) + D τ := by rw [hdiff]; ring
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · rintro ⟨C, δ₀, hδ₀, hC⟩
      refine ⟨C + ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|), min δ₀ 1, lt_min hδ₀ one_pos, fun τ hτ ↦ ?_⟩
      have h1 := hC τ (lt_of_lt_of_le hτ (min_le_left _ _))
      have h2 := hD_bd τ (him_le τ (lt_of_lt_of_le hτ (min_le_right _ _)))
      have heq : h τ - g τ = (h' τ - g τ) - D τ := by rw [hdiff]; ring
      rw [heq]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  exact ⟨hD_bd, hD_rad, hD_nonrad, hExp, hR2, hBdd_rad, hBdd_nonrad, hRC⟩

/-! ### Row 7.7.3 (`p6:thm:master`): Full master theorem with dilated `Γ₁(L²)` and `(R1)–(R3)` transfer -/

/-- **Row 7.7.3 (`p6:thm:master`), full form.** Combines `all_seventeen_mockModular` with the
dilated `Γ₁(L²)` harmonic Maass form clause (`7.7.28`) and the `(R1)–(R3)` transfer between
`h_M = q^γ(M(q^δ) - c_M)` and `q^γ M(q^δ)` (`7.7.5`). -/
theorem all_seventeen_mockModular_full (M : TwentyFn) :
    IsMockModular (CongruenceSubgroup.Gamma M.levelK) (fun γ ↦ nuTheta γ.1)
      (shadowFn M) M.holoPart ∧
    (∀ τ : ℍ, completion M τ = M.holoPart (τ : ℂ) + periodStar (shadowFn M) (τ : ℂ)) ∧
    (∀ τ : ℍ, xiHalf (completionC M) (τ : ℂ) = shadowFn M (τ : ℂ)) ∧
    (∃ τ : ℍ, shadowFn M (τ : ℂ) ≠ 0) ∧
    (∀ (L : ℕ), 0 < L → M.levelK ∣ L →
      let hHatL : ℂ → ℂ := fun z ↦ completionC M ((L : ℂ) * z)
      (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
      hHatL ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
      (∀ τ : ℍ, xiHalf hHatL (τ : ℂ) = (Real.sqrt L : ℂ) * shadowFn M ((L : ℂ) * (τ : ℂ))) ∧
      (∃ τ : ℍ, xiHalf hHatL (τ : ℂ) ≠ 0)) ∧
    (∀ δ : ℕ, RamanujanConditions M.series M.gammaExp δ M.constShift ↔
      RamanujanConditions M.series M.gammaExp δ 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_seventeen_mockModular M
  refine ⟨h1, h2, h3, h4, fun L hL hKL ↦ ?_, fun δ ↦ ?_⟩
  · obtain ⟨ha, hb, hc, hd, -⟩ := completion_dilate_mem_H M hL hKL
    exact ⟨ha, hb, hc, hd⟩
  · exact (RamanujanConditions.addConst_clean M.series M.gammaExp δ M.constShift).2.2.2.2.2

/-! ### Row 7.8.2 (`p6:prop:R1sharp`): `|M(ζ^δ e^{-δt})| = (1 + o(1)) |h_M(ζ e^{-t})|` and general `δ` -/

/-- **Row 7.8.2, general `δ` transfer.** For any function `M : ℂ → ℂ`, `γ : ℚ`, `δ ≥ 1`, `cM : ℂ`,
and rational `r`, whenever `‖h_M(τ_t)‖ → ∞` as `t → 0⁺`,
`|M(ζ^δ e^{-δ t})| / |h_M(τ_t)| → 1`; and if `t log |h_M(τ_t)| → κ`, then
`t' log |M(ζ^δ e^{-t'})| → δ κ`. -/
theorem R1_sharp_general_delta (M : ℂ → ℂ) (γ : ℚ) {δ : ℕ} (hδ : 0 < δ) (cM : ℂ) (r : ℚ)
    (hinf : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ /
        ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (∀ κ : ℝ,
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        t * Real.log ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0) (𝓝[>] (0 : ℝ)) (𝓝 κ) →
      Tendsto (fun t' : ℝ ↦ t' * Real.log ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(t' : ℂ)))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ((δ : ℝ) * κ))) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hee_δ : ∀ (t : ℝ) (ht : 0 < t),
      ee ((δ : ℂ) * (radialTau r ht : ℂ)) =
        ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)) := fun t ht ↦ by
    unfold ee radialTau
    rw [← Complex.exp_add]
    congr 1; push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]; ring
  have hnorm_γ : ∀ (t : ℝ) (ht : 0 < t),
      ‖ee ((γ : ℂ) * (radialTau r ht : ℂ))‖ = Real.exp (-(γ : ℝ) * t) := fun t ht ↦ by
    rw [se_norm_ee]
    congr 1
    have hγc : (γ : ℂ) = ((γ : ℝ) : ℂ) := by norm_cast
    rw [hγc]
    change -2 * π * (((γ : ℝ) : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)).im = _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.ratCast_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      zero_mul]
    field_simp [Real.pi_ne_zero]
  have hratio : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ /
        ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp ((γ : ℝ) * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp ((γ : ℝ) * t)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hinv_lim : Tendsto (fun t : ℝ ↦ ‖cM‖ / (if ht : 0 < t then
        ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hinf
    have hlo_lim : Tendsto (fun t : ℝ ↦ Real.exp ((γ : ℝ) * t) -
        ‖cM‖ / (if ht : 0 < t then ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using hexp_lim.sub hinv_lim
    have hhi_lim : Tendsto (fun t : ℝ ↦ Real.exp ((γ : ℝ) * t) +
        ‖cM‖ / (if ht : 0 < t then ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using hexp_lim.add hinv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hinf.eventually (eventually_gt_atTop (0 : ℝ))] with t
        (ht : 0 < t) hpos
      simp only [dite_eq_left ht] at hpos ⊢
      have hM_eq : M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ))) =
          (ee ((γ : ℂ) * (radialTau r ht : ℂ)))⁻¹ * normalisedH M γ δ cM (radialTau r ht) + cM := by
        unfold normalisedH; rw [← hee_δ t ht]
        have he_ne : ee ((γ : ℂ) * (radialTau r ht : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        rw [inv_mul_cancel_left₀ he_ne, sub_add_cancel]
      have htri : ‖(ee ((γ : ℂ) * (radialTau r ht : ℂ)))⁻¹ *
            normalisedH M γ δ cM (radialTau r ht)‖ - ‖cM‖ ≤
          ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ := by
        rw [hM_eq]
        have := norm_sub_le ((ee ((γ : ℂ) * (radialTau r ht : ℂ)))⁻¹ *
          normalisedH M γ δ cM (radialTau r ht) + cM) cM
        simpa using sub_le_iff_le_add.mpr this
      rw [norm_mul, norm_inv, hnorm_γ t ht, ← Real.exp_neg, neg_mul, neg_neg] at htri
      rw [sub_div' hpos.ne', div_le_div_iff_of_pos_right hpos]
      linarith
    · filter_upwards [self_mem_nhdsWithin, hinf.eventually (eventually_gt_atTop (0 : ℝ))] with t
        (ht : 0 < t) hpos
      simp only [dite_eq_left ht] at hpos ⊢
      have hM_eq : M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ))) =
          (ee ((γ : ℂ) * (radialTau r ht : ℂ)))⁻¹ * normalisedH M γ δ cM (radialTau r ht) + cM := by
        unfold normalisedH; rw [← hee_δ t ht]
        have he_ne : ee ((γ : ℂ) * (radialTau r ht : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        rw [inv_mul_cancel_left₀ he_ne, sub_add_cancel]
      have htri : ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ ≤
          ‖(ee ((γ : ℂ) * (radialTau r ht : ℂ)))⁻¹ *
            normalisedH M γ δ cM (radialTau r ht)‖ + ‖cM‖ := by
        rw [hM_eq]; exact norm_add_le _ _
      rw [norm_mul, norm_inv, hnorm_γ t ht, ← Real.exp_neg, neg_mul, neg_neg] at htri
      rw [add_div' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
      linarith
  refine ⟨hratio, fun κ hκ ↦ ?_⟩
  have hlog_ratio : Tendsto (fun t : ℝ ↦ t * Real.log (if ht : 0 < t then
      ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ /
        ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log (if ht : 0 < t then
        ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ /
          ‖normalisedH M γ δ cM (radialTau r ht)‖ else 0)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog1
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.mul hlog1
  have hM_log : Tendsto (fun t : ℝ ↦ t * Real.log
      ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
    have hsum := hκ.add hlog_ratio
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hinf.eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (Ioi_mem_nhds one_pos)] with t (ht : 0 < t) hhpos hrpos
    simp only [dite_eq_left ht] at hhpos hrpos ⊢
    have hMpos : 0 < ‖M (ee ((δ : ℂ) * (r : ℂ)) * cexp (-(((δ : ℝ) * t : ℝ) : ℂ)))‖ := by
      have := mul_pos hrpos hhpos
      rwa [div_mul_cancel₀ _ hhpos.ne'] at this
    rw [Real.log_div hMpos.ne' hhpos.ne']; ring
  have hdiv_δ : Tendsto (fun t' : ℝ ↦ t' / (δ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t' : ℝ ↦ t' / (δ : ℝ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t' (ht' : 0 < t')
      exact div_pos ht' hδR
  have hcomp := (hM_log.comp hdiv_δ).const_mul (δ : ℝ)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t' _
  simp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ hδR.ne', ← mul_assoc, mul_div_cancel₀ _ hδR.ne']

/-- **Row 7.8.2 (`p6:prop:R1sharp`), `δ = 1` instantiation for `M : TwentyFn`.** When `μ > 0`,
`|M(ζ e^{-t})| / |h_M(τ_t)| → 1` and `t log |M(ζ e^{-t})| → κ` as `t → 0⁺` for the `δ = 1`
normalisation `h_M = normalisedH M.series M.gammaExp 1 M.constShift` (`ζ = e(h/k)`).
Note: this theorem is stated for `δ = 1` only; for general dilation `δ > 0` (`δ : ℕ`),
see `SeventeenFunctions.R1_sharp_general_delta` above (proved for arbitrary `M : ℂ → ℂ` under the hypothesis
`‖h_M(τ_t)‖ → ∞`, not instantiated here for `TwentyFn` at `δ > 1`). -/
theorem R1_sharp_M_ratio (M : TwentyFn) {h : ℤ} {k : ℕ} (hk : 0 < k) (hcop : Int.gcd h k = 1)
    (σ : SL(2, ℤ)) (hσ0 : σ 0 0 = h) (hσ1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (C : ℚ → ℂ)
    (hpp : HasFinitePrincipalPartAt (completion M) σ E C)
    (hμ : 0 < maxPoleOrder E C) :
    let r : ℚ := (h : ℚ) / (k : ℚ)
    let κ : ℝ := 4 * π ^ 2 * (maxPoleOrder E C : ℝ) / (k : ℝ) ^ 2
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ‖M.series (ee (r : ℂ) * cexp (-(t : ℂ)))‖ /
        ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ t * Real.log ‖M.series (ee (r : ℂ) * cexp (-(t : ℂ)))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
  intro r κ
  obtain ⟨hsim, htlog, _⟩ := (R1_sharp M hk hcop σ hσ0 hσ1 E C hpp).1 hμ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hμR : (0 : ℝ) < (maxPoleOrder E C : ℝ) := by exact_mod_cast hμ
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hinf : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ else 0)
      (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hlt : Tendsto (fun t : ℝ ↦ (κ / 2) / t) (𝓝[>] (0 : ℝ)) atTop := by
      have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop (half_pos hκ_pos)
    have hev1 := htlog.eventually (Ioi_mem_nhds (by linarith : κ / 2 < κ))
    have hev2 := hlt.eventually (eventually_gt_atTop (Real.log (max B 1)))
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t (ht : 0 < t) h1 h2
    simp only [dite_eq_left ht] at h1 ⊢
    have hlog_gt : Real.log (max B 1) <
        Real.log ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ := by
      have : (κ / 2) / t <
          Real.log ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ :=
        (div_lt_iff₀ ht).mpr (by linarith)
      linarith
    have hnorm_pos : 0 < ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ := by
      by_contra hle
      push Not at hle
      have h0 : ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      rw [h0, Real.log_zero] at hlog_gt
      have hnn : 0 ≤ Real.log (max B 1) := Real.log_nonneg (le_max_right B 1)
      linarith
    have hlt_exp : max B 1 < ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖ := by
      rw [← Real.exp_log (by linarith [le_max_right B 1] : (0 : ℝ) < max B 1),
        ← Real.exp_log hnorm_pos]
      exact Real.exp_lt_exp.mpr hlog_gt
    exact (le_max_left B 1).trans hlt_exp.le
  obtain ⟨hg1, hg2⟩ := R1_sharp_general_delta M.series M.gammaExp one_pos M.constShift r hinf
  refine ⟨?_, ?_⟩
  · refine hg1.congr fun t ↦ ?_
    simp only [Nat.cast_one, one_mul]
  · have hg2' := hg2 κ htlog
    simp only [Nat.cast_one, one_mul] at hg2'
    exact hg2'

/-! ### Row 7.9.34 (`p6:prop:twolimit`): Intermediate infinite-series equalities at `t = 0` -/

/-- **Row 7.9.34 (`p6:prop:twolimit`), full form.** Exposes the intermediate infinite-series
equalities at `t = 0`:
(A) `blockProd y κ κ' n 0 = 0` for `n ≥ N`, and
    `HasSum (fun n ↦ w0 n * blockProd y κ κ' n 0) (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0)`;
(B) absolute convergence and
    `HasSum (fun n ↦ w0 n / blockProd y κ κ' (n + shift) 0) (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' (n + shift) 0)`
    for `shift ∈ {0, 1}`, together with the radial limits from `two_limit_principles`. -/
theorem two_limit_principles_full {N κ κ' : ℕ} (hN : 1 ≤ N)
    (hκ : κ = 1 ∨ κ = 2) (hκ' : κ' = 0 ∨ κ' = 1) (hκle : κ' ≤ κ)
    (y : ℕ → ℂ) (hy_per : ∀ j : ℕ, y (j + N) = y j)
    (hy_inj : Set.InjOn y (Finset.Icc 1 N : Set ℕ))
    (w : ℕ → ℝ → ℂ) (w0 : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (hw_bd : ∀ (n : ℕ) (t : ℝ), 0 < t → ‖w n t‖ ≤ Real.exp (-c * t * (n : ℝ) ^ 2))
    (hw_lim : ∀ n : ℕ, Tendsto (w n) (𝓝[>] (0 : ℝ)) (𝓝 (w0 n))) :
    ((∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ N) →
      (∀ n : ℕ, N ≤ n → blockProd y κ κ' n 0 = 0) ∧
      HasSum (fun n : ℕ ↦ w0 n * blockProd y κ κ' n 0)
        (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t * blockProd y κ κ' n t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑' n : ℕ, w0 n * blockProd y κ κ' n 0))) ∧
    ((∀ j ∈ Finset.Icc 1 N, y j ^ N = (-1 : ℂ) ^ (N + 1)) →
      (∀ n : ℕ, w0 (n + N) = w0 n) →
      Summable (fun n : ℕ ↦ ‖w0 n / blockProd y κ κ' n 0‖) ∧
      HasSum (fun n : ℕ ↦ w0 n / blockProd y κ κ' n 0)
        (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' n 0) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t / blockProd y κ κ' n t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑' n : ℕ, w0 n / blockProd y κ κ' n 0)) ∧
      Summable (fun n : ℕ ↦ ‖w0 n / blockProd y κ κ' (n + 1) 0‖) ∧
      HasSum (fun n : ℕ ↦ w0 n / blockProd y κ κ' (n + 1) 0)
        (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' (n + 1) 0) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, w n t / blockProd y κ κ' (n + 1) t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑' n : ℕ, w0 n / blockProd y κ κ' (n + 1) 0))) := by
  obtain ⟨hA_orig, hB_orig⟩ :=
    two_limit_principles hN hκ hκ' hκle y hy_per hy_inj w w0 c hc hw_bd hw_lim
  constructor
  · intro hy_root
    -- Show `-1 ∈ y '' Icc 1 N`, so `blockProd y κ κ' n 0 = 0` for `n ≥ N`.
    have hneg1_mem : ∃ j ∈ Finset.Icc 1 N, y j = -1 := by
      let P : Polynomial ℂ := Polynomial.X ^ N - Polynomial.C ((-1 : ℂ) ^ N)
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcN : P.coeff N = 1 := by
          dsimp only [P]
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
            if_neg (by omega), sub_zero]
        rw [h0, Polynomial.coeff_zero] at hcN; norm_num at hcN
      have hP_deg : P.natDegree ≤ N := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      have hroots_sub : (Finset.Icc 1 N).image y ⊆ P.roots.toFinset := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        simp [P, hy_root j hj]
      have hcard_img : ((Finset.Icc 1 N).image y).card = N := by
        rw [Finset.card_image_of_injOn hy_inj]; simp
      have hcard_roots : P.roots.toFinset.card ≤ N :=
        (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg)
      have heq_set : (Finset.Icc 1 N).image y = P.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hroots_sub (by omega)
      have hneg1_root : (-1 : ℂ) ∈ P.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        simp [P]
      rw [← heq_set] at hneg1_root
      exact Finset.mem_image.mp hneg1_root
    have hP_zero : ∀ n : ℕ, N ≤ n → blockProd y κ κ' n 0 = 0 := by
      intro n hn
      obtain ⟨j, hj, hyj⟩ := hneg1_mem
      unfold blockProd
      refine Finset.prod_eq_zero (i := j) ?_ ?_
      · rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hn⟩
      · simp [hyj]
    have hhas : HasSum (fun n : ℕ ↦ w0 n * blockProd y κ κ' n 0)
        (∑ n ∈ Finset.range N, w0 n * blockProd y κ κ' n 0) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hP_zero n hn, mul_zero]
    refine ⟨hP_zero, hhas, ?_⟩
    rw [hhas.tsum_eq]
    exact hA_orig hy_root
  · intro hy_root hw0_per
    obtain ⟨_, hP0_ne, hP0_double⟩ :=
      pochhammer_block_lower hN hκ hκ' hκle y hy_per hy_inj hy_root
    have hw0_mul : ∀ j r : ℕ, w0 (j * N + r) = w0 r := fun j r ↦ by
      induction j with
      | zero => simp
      | succ j ih => rw [show (j + 1) * N + r = (j * N + r) + N by ring, hw0_per, ih]
    have hP0_mul : ∀ shift j r : ℕ,
        blockProd y κ κ' (j * N + r + shift) 0 = (2 : ℂ) ^ j * blockProd y κ κ' (r + shift) 0 := by
      intro shift j r
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show (j + 1) * N + r + shift = (j * N + r + shift) + N by ring, hP0_double, ih,
          pow_succ']; ring
    have hshift_eval : ∀ shift : ℕ,
        Summable (fun n : ℕ ↦ ‖w0 n / blockProd y κ κ' (n + shift) 0‖) ∧
        HasSum (fun n : ℕ ↦ w0 n / blockProd y κ κ' (n + shift) 0)
          (2 * ∑ n ∈ Finset.range N, w0 n / blockProd y κ κ' (n + shift) 0) := by
      intro shift
      let e : (Σ _ : Fin N, ℕ) ≃ ℕ :=
        { toFun := fun p ↦ p.2 * N + p.1.1
          invFun := fun n ↦ ⟨⟨n % N, Nat.mod_lt n (by omega)⟩, n / N⟩
          left_inv := fun ⟨⟨r, hr⟩, j⟩ ↦ by
            apply Sigma.ext
            · apply Fin.ext; simp [Nat.mod_eq_of_lt hr]
            · simp only [heq_eq_eq]
              rw [add_comm, Nat.add_mul_div_right r j (by omega), Nat.div_eq_of_lt hr, zero_add]
          right_inv := fun n ↦ by dsimp only; rw [mul_comm]; exact Nat.div_add_mod n N }
      have hterm_eq : ∀ (r : Fin N) (j : ℕ),
          w0 (e ⟨r, j⟩) / blockProd y κ κ' (e ⟨r, j⟩ + shift) 0 =
            ((1 / 2 : ℂ) ^ j) * (w0 r.1 / blockProd y κ κ' (r.1 + shift) 0) := by
        intro r j
        change w0 (j * N + r.1) / blockProd y κ κ' (j * N + r.1 + shift) 0 = _
        rw [hw0_mul, hP0_mul]
        have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
        field_simp [hP0_ne (r.1 + shift), h2j]
        rw [mul_assoc, ← mul_pow]; norm_num
      have habs_sigma : Summable (fun p : Σ _ : Fin N, ℕ ↦
          ‖w0 (e p) / blockProd y κ κ' (e p + shift) 0‖) := by
        rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
        refine ⟨fun r ↦ ?_, (hasSum_fintype _).summable⟩
        have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j *
            ‖w0 r.1 / blockProd y κ κ' (r.1 + shift) 0‖) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
        refine hgeom.congr fun j ↦ ?_
        rw [hterm_eq r j, norm_mul, norm_pow]; norm_num
      have habs : Summable (fun n : ℕ ↦ ‖w0 n / blockProd y κ κ' (n + shift) 0‖) :=
        (e.summable_iff (f := fun n ↦ ‖w0 n / blockProd y κ κ' (n + shift) 0‖)).mp habs_sigma
      have hsum_full : Summable (fun n : ℕ ↦ w0 n / blockProd y κ κ' (n + shift) 0) :=
        habs.of_norm
      have hsig : HasSum (fun p : Σ _ : Fin N, ℕ ↦
          w0 (e p) / blockProd y κ κ' (e p + shift) 0)
          (∑' n : ℕ, w0 n / blockProd y κ κ' (n + shift) 0) :=
        (e.hasSum_iff (f := fun n ↦ w0 n / blockProd y κ κ' (n + shift) 0)).mpr hsum_full.hasSum
      have hinner : ∀ r : Fin N, HasSum (fun j : ℕ ↦
          w0 (e ⟨r, j⟩) / blockProd y κ κ' (e ⟨r, j⟩ + shift) 0)
          (2 * (w0 r.1 / blockProd y κ κ' (r.1 + shift) 0)) := by
        intro r
        have hgeom : HasSum (fun j : ℕ ↦ ((1 / 2 : ℂ) ^ j)) 2 := by
          have h := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
          rw [show (1 - (1 / 2 : ℂ))⁻¹ = 2 by norm_num] at h; exact h
        exact (hgeom.mul_right _).congr_fun fun j ↦ hterm_eq r j
      have hfin := hsig.sigma hinner
      have hval : (∑' n : ℕ, w0 n / blockProd y κ κ' (n + shift) 0) =
          2 * ∑ r ∈ Finset.range N, w0 r / blockProd y κ κ' (r + shift) 0 := by
        rw [hfin.unique (hasSum_fintype _), ← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ w0 r / blockProd y κ κ' (r + shift) 0) N
      exact ⟨habs, hval ▸ hsum_full.hasSum⟩
    obtain ⟨hB0, hB1⟩ := hB_orig hy_root hw0_per
    obtain ⟨hs0, hh0⟩ := hshift_eval 0
    obtain ⟨hs1, hh1⟩ := hshift_eval 1
    simp only [add_zero] at hs0 hh0
    exact ⟨hs0, hh0, by rw [hh0.tsum_eq]; exact hB0, hs1, hh1, by rw [hh1.tsum_eq]; exact hB1⟩

/-! ### Row 7.9.40 (`p6:thm:seventhradial`): Full seventh-order `(R2)` with `ϖ_ζ` and no constant term -/

/-- **Row 7.9.40 (`p6:thm:seventhradial`), full form.**
(1) For every `σ ∈ SL(2, ℤ)` (no `0 < σ 1 0` needed), unitary `A_σ` with `H₇(σ w) = √(cw+d) A_σ H₇(w)`;
(2) For `σ(i∞) = h / k` (`k > 0`, no redundant `hcop`), with `u = A_σ e₁` and
    `ϖ_ζ(τ) = √(kw+d) u e(-w/168)` (`w = σ⁻¹ τ`):
    - `H₇` has principal part `u e(-w/168)` at `σ` with no constant term (`E = {-1/168}`);
    - `θ_{ζ,j}(τ) = θ(τ) p_j(j(168 k² τ))` satisfies the `Γ₀(168 k²)` law and
      `WeaklyHolomorphicCutterAt 1 (168 * k ^ 2) (θζ j)`;
    - `ϖ_ζ(τ_t) - θ_ζ(τ_t) → 0`;
    - `F₇(τ_t) - θ_ζ(τ_t) → G₇(h/k)` and `F₇(τ_t) - ϖ_ζ(τ_t) → G₇(h/k)`;
(3) Equivalent unnormalised limits for `(ℱ₀, ℱ₂, ℱ₁)`. -/
theorem seventh_R2_explicit_full :
    (∀ σ : SL(2, ℤ),
      ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ,
        Aσᴴ * Aσ = 1 ∧
        ∀ w : ℍ,
          H7 ((σ • w : ℍ) : ℂ) =
            sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ))) ∧
    (∀ (h : ℤ) (k : ℕ) (hk : 0 < k) (σ : SL(2, ℤ)),
      σ 0 0 = h → σ 1 0 = (k : ℤ) →
      have hN : 0 < 168 * k ^ 2 := mul_pos (by norm_num) (pow_pos hk 2)
      let α : Fin 3 → ℚ := ![-(1 / 168), 47 / 168, -(25 / 168)]
      let ser : Fin 3 → (ℂ → ℂ) := ![F0, F2, F1]
      ∃ (Aσ : Matrix (Fin 3) (Fin 3) ℂ) (p : Fin 3 → Polynomial ℂ),
        Aσᴴ * Aσ = 1 ∧
        (∀ w : ℍ, H7 ((σ • w : ℍ) : ℂ) =
          sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ))) ∧
        let u : Fin 3 → ℂ := fun j ↦ Aσ j 0
        let varpi : Fin 3 → ℍ → ℂ := fun j τ ↦
          let w : ℍ := σ⁻¹ • τ
          sqrtBranch ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) * u j * ee (-(1 / 168 : ℂ) * (w : ℂ))
        let θζ : Fin 3 → ℍ → ℂ := fun j τ ↦
          thetaZero (τ : ℂ) * (p j).eval (jN (168 * k ^ 2) hN τ)
        (∀ j : Fin 3, HasFinitePrincipalPartAt (fun τ ↦ H7 (τ : ℂ) j) σ
          {-(1 / 168)} (fun _ ↦ u j)) ∧
        (∀ j : Fin 3,
          (∀ γ ∈ CongruenceSubgroup.Gamma0 (168 * k ^ 2), ∀ τ : ℍ,
            θζ j (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θζ j τ) ∧
          WeaklyHolomorphicCutterAt 1 (168 * k ^ 2) (θζ j)) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            varpi j (radialTau ((h : ℚ) / (k : ℚ)) ht) -
              θζ j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
              θζ j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j))) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
              varpi j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j))) ∧
        (∀ j : Fin 3,
          Tendsto (fun t : ℝ ↦ if ht : 0 < t then
            ser j (ee (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) -
              ee (-(α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
                θζ j (radialTau ((h : ℚ) / (k : ℚ)) ht)
            else 0) (𝓝[>] (0 : ℝ))
            (𝓝 (ee (-(α j : ℂ) * ((h : ℂ) / (k : ℂ))) * G7Limit h k j)))) := by
  refine ⟨seventh_R2_explicit_part1_clean, ?_⟩
  intro h k hk σ hσ0 hσ1
  have hN : 0 < 168 * k ^ 2 := mul_pos (by norm_num) (pow_pos hk 2)
  have hN' : 0 < k ^ 2 * 168 := mul_pos (pow_pos hk 2) (by norm_num)
  have hjN_eq : ∀ τ : ℍ, jN (k ^ 2 * 168) hN' τ = jN (168 * k ^ 2) hN τ := fun τ ↦ by
    unfold jN; congr 1; apply UpperHalfPlane.ext
    change (((k ^ 2 * 168 : ℕ) : ℂ) * (τ : ℂ)) = (((168 * k ^ 2 : ℕ) : ℂ) * (τ : ℂ))
    push_cast; ring
  obtain ⟨Aσ, hU, hsl⟩ := H7_sl2_slash σ
  have hH7_law : ∀ w : ℍ, H7 ((σ • w : ℍ) : ℂ) =
      sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ)) := by
    intro w; funext j
    have h1 := hsl w j
    unfold slashHalf at h1
    have hsb : sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ w)
    rw [Pi.smul_apply, smul_eq_mul]
    calc H7 ((σ • w : ℍ) : ℂ) j
        = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) *
            ((sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)))⁻¹ * H7 ((σ • w : ℍ) : ℂ) j) := by
          field_simp [hsb]
      _ = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) * (Aσ *ᵥ H7 (w : ℂ)) j := by rw [h1]
  obtain ⟨K', ε, hK', hε, hdec⟩ := H7_principal_part_decay
  have hE : ∀ ν ∈ ({-(1 / 168)} : Finset ℚ), ν ≤ 0 := by intro ν hν; simp at hν; linarith
  have hN0_int : ∀ ν ∈ ({-(1 / 168)} : Finset ℚ), ∃ m : ℤ, (168 : ℚ) * ν = (m : ℚ) := by
    intro ν hν; simp at hν; rw [hν]; exact ⟨-1, by norm_num⟩
  have hpp_H7 : ∀ j : Fin 3,
      HasFinitePrincipalPartAt (fun τ ↦ H7 (τ : ℂ) j) σ {-(1 / 168)} (fun _ ↦ Aσ j 0) := by
    intro j
    refine ⟨hE, ε, 1, (‖Aσ j 0‖ + ‖Aσ j 1‖ + ‖Aσ j 2‖ + 1) * K', hε, one_pos, by positivity,
      fun w hw ↦ ?_⟩
    obtain ⟨hd0, hd1, hd2⟩ := hdec w hw
    rw [hsl w j, Finset.sum_singleton, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hcast_nu : (((-(1 / 168) : ℚ) : ℂ) * (w : ℂ)) = -(1 / 168 : ℂ) * (w : ℂ) := by
      push_cast; ring
    rw [hcast_nu]
    have hrearr : Aσ j 0 * H7 (w : ℂ) 0 + Aσ j 1 * H7 (w : ℂ) 1 + Aσ j 2 * H7 (w : ℂ) 2 -
          Aσ j 0 * ee (-(1 / 168 : ℂ) * (w : ℂ)) =
        Aσ j 0 * (H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))) +
          Aσ j 1 * H7 (w : ℂ) 1 + Aσ j 2 * H7 (w : ℂ) 2 := by ring
    rw [hrearr]
    calc ‖Aσ j 0 * (H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))) +
            Aσ j 1 * H7 (w : ℂ) 1 + Aσ j 2 * H7 (w : ℂ) 2‖
        ≤ ‖Aσ j 0 * (H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))) +
            Aσ j 1 * H7 (w : ℂ) 1‖ + ‖Aσ j 2 * H7 (w : ℂ) 2‖ := norm_add_le _ _
      _ ≤ ‖Aσ j 0 * (H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ)))‖ +
            ‖Aσ j 1 * H7 (w : ℂ) 1‖ + ‖Aσ j 2 * H7 (w : ℂ) 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖Aσ j 0‖ * ‖H7 (w : ℂ) 0 - ee (-(1 / 168 : ℂ) * (w : ℂ))‖ +
            ‖Aσ j 1‖ * ‖H7 (w : ℂ) 1‖ + ‖Aσ j 2‖ * ‖H7 (w : ℂ) 2‖ := by
          simp only [norm_mul]
      _ ≤ ‖Aσ j 0‖ * (K' * Real.exp (-ε * (w : ℂ).im)) +
            ‖Aσ j 1‖ * (K' * Real.exp (-ε * (w : ℂ).im)) +
            ‖Aσ j 2‖ * (K' * Real.exp (-ε * (w : ℂ).im)) := by
          gcongr
      _ ≤ (‖Aσ j 0‖ + ‖Aσ j 1‖ + ‖Aσ j 2‖ + 1) * K' * Real.exp (-ε * (w : ℂ).im) := by
          have h0 : 0 < K' * Real.exp (-ε * (w : ℂ).im) := mul_pos hK' (Real.exp_pos _)
          nlinarith
  let varpi : Fin 3 → ℍ → ℂ := fun j τ ↦
    let w : ℍ := σ⁻¹ • τ
    sqrtBranch ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) * Aσ j 0 * ee (-(1 / 168 : ℂ) * (w : ℂ))
  have hslash_varpi : ∀ (j : Fin 3) (w : ℍ),
      slashHalf (varpi j) σ w = ∑ ν ∈ ({-(1 / 168)} : Finset ℚ), Aσ j 0 * ee ((ν : ℂ) * (w : ℂ)) := by
    intro j w
    unfold slashHalf varpi
    rw [inv_smul_smul, Finset.sum_singleton, hσ1]
    have hsb : sqrtBranch ((k : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) ≠ 0 := by
      have hne := MockTheta.LerchSums.j_ne_zero σ w
      rw [hσ1] at hne
      exact MockTheta.LerchSums.sqrtBranch_ne_zero (by exact_mod_cast hne)
    have hcast : (((-(1 / 168 : ℚ) : ℚ) : ℂ) * (w : ℂ)) = -(1 / 168 : ℂ) * (w : ℂ) := by
      push_cast; ring
    rw [hcast]; push_cast; field_simp [hsb]
  have hcut_j : ∀ j : Fin 3, ∃ pj : Polynomial ℂ,
      let θj : ℍ → ℂ := fun τ ↦ thetaZero (τ : ℂ) * pj.eval (jN (168 * k ^ 2) hN τ)
      (∀ γ ∈ CongruenceSubgroup.Gamma0 (168 * k ^ 2), ∀ τ : ℍ,
        θj (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * θj τ) ∧
      WeaklyHolomorphicCutterAt 1 (168 * k ^ 2) θj ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        varpi j (radialTau ((h : ℚ) / (k : ℚ)) ht) - θj (radialTau ((h : ℚ) / (k : ℚ)) ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        H7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j - θj (radialTau ((h : ℚ) / (k : ℚ)) ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro j
    obtain ⟨pj, ha, _, _, _, hd⟩ := exists_cutter_explicit_level σ hk hσ1 {-(1 / 168)} hE
      (fun _ ↦ Aσ j 0) 168 (by norm_num) (by norm_num) hN0_int hN'
    have hθ_eq : (fun τ : ℍ ↦ thetaZero (τ : ℂ) * pj.eval (jN (k ^ 2 * 168) hN' τ)) =
        fun τ : ℍ ↦ thetaZero (τ : ℂ) * pj.eval (jN (168 * k ^ 2) hN τ) := funext fun τ ↦ by
      rw [hjN_eq τ]
    have hlim_v := hd (varpi j) 1 1 1 one_pos fun w _ _ ↦ by
      rw [hslash_varpi j w, sub_self, norm_zero]; positivity
    obtain ⟨_, ε', y₀, C', hε', _, _, hbu⟩ := hpp_H7 j
    have hlim_H := hd (fun τ ↦ H7 (τ : ℂ) j) ε' y₀ C' hε' fun w _ hw ↦ hbu w hw
    have hN_comm : k ^ 2 * 168 = 168 * k ^ 2 := mul_comm _ _
    have h4_168k : 4 ∣ 168 * k ^ 2 := ⟨42 * k ^ 2, by ring⟩
    refine ⟨pj, ?_, theta_mul_poly_jN_cutterAt hN h4_168k pj, ?_, ?_⟩
    · intro γ hγ τ
      have hγ' : γ ∈ CongruenceSubgroup.Gamma0 (k ^ 2 * 168) := by rwa [hN_comm]
      have hlaw := ha.2 γ hγ' τ
      simpa only [hjN_eq] using hlaw
    · rw [hσ0] at hlim_v
      simpa only [hjN_eq] using hlim_v
    · rw [hσ0] at hlim_H
      simpa only [hjN_eq] using hlim_H
  choose p hp_law hp_cut hp_vlim hp_Hlim using hcut_j
  refine ⟨Aσ, p, hU, hH7_law, hpp_H7, fun j ↦ ⟨hp_law j, hp_cut j⟩, hp_vlim, ?_, ?_, ?_⟩
  · intro j
    have hsum := (hp_Hlim j).add (G7_radial_tendsto h k hk j)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht]
    have hF := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 (radialTau ((h : ℚ) / (k : ℚ)) ht).im_pos) j
    simp only [Pi.add_apply] at hF; rw [hF]; ring
  · intro j
    have hF_θ : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
          thetaZero (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) *
            (p j).eval (jN (168 * k ^ 2) hN (radialTau ((h : ℚ) / (k : ℚ)) ht)) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j)) := by
      have hsum := (hp_Hlim j).add (G7_radial_tendsto h k hk j)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dif_pos ht]
      have hF := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 (radialTau ((h : ℚ) / (k : ℚ)) ht).im_pos) j
      simp only [Pi.add_apply] at hF; rw [hF]; ring
    have hsub := hF_θ.sub (hp_vlim j)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht, varpi]; ring
  · intro j
    let α : Fin 3 → ℚ := ![-(1 / 168), 47 / 168, -(25 / 168)]
    let ser : Fin 3 → (ℂ → ℂ) := ![F0, F2, F1]
    have hF_lim : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j -
          thetaZero (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) *
            (p j).eval (jN (168 * k ^ 2) hN (radialTau ((h : ℚ) / (k : ℚ)) ht)) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (G7Limit h k j)) := by
      have hsum := (hp_Hlim j).add (G7_radial_tendsto h k hk j)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dif_pos ht]
      have hF := congrFun (MockTheta.SeventhOrder.F7_eq_H7_add_G7 (radialTau ((h : ℚ) / (k : ℚ)) ht).im_pos) j
      simp only [Pi.add_apply] at hF; rw [hF]; ring
    have hee_lim : Tendsto (fun t : ℝ ↦
        ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (ee (-(α j : ℂ) * ((h : ℂ) / (k : ℂ))))) := by
      have hc : Continuous (fun t : ℝ ↦
          ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))) := by
        unfold ee; fun_prop
      have hlim0 : Tendsto (fun t : ℝ ↦
          ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (ee (-(α j : ℂ) * ((((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((0 / (2 * π) : ℝ) : ℂ) * I)))) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      convert hlim0 using 2; push_cast; ring
    refine (hee_lim.mul hF_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dif_pos ht]
    have hrad : (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) =
        (((h : ℚ) / (k : ℚ) : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl
    rw [← hrad]
    have hF7_j : F7 (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ) j =
        ee ((α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
          ser j (ee (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) := by
      fin_cases j
      · change cexp (2 * π * I * (-1 / 168 : ℂ) * _) * F0 (cexp (2 * π * I * _)) =
          ee (((-(1 / 168 : ℚ) : ℚ) : ℂ) * _) * F0 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      · change cexp (2 * π * I * (47 / 168 : ℂ) * _) * F2 (cexp (2 * π * I * _)) =
          ee ((((47 / 168 : ℚ) : ℚ) : ℂ) * _) * F2 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
      · change cexp (2 * π * I * (-25 / 168 : ℂ) * _) * F1 (cexp (2 * π * I * _)) =
          ee (((-(25 / 168 : ℚ) : ℚ) : ℂ) * _) * F1 (ee _)
        unfold ee; exact congrArg₂ (· * ·) (congrArg cexp (by push_cast; ring)) rfl
    have hmul1 : ee (-(α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) *
        ee ((α j : ℂ) * (radialTau ((h : ℚ) / (k : ℚ)) ht : ℂ)) = 1 := by
      unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    rw [hF7_j, mul_sub, ← mul_assoc, hmul1, one_mul]

/-! ### Row 7.10.1 (`p6:def:hwmf`): Splitting `F = F⁺ + F⁻` and Precisions (ii)–(iii) -/

set_option maxHeartbeats 600000 in
/-- **Row 7.10.1 (`p6:def:hwmf`), full `SeventeenFunctions` summary.**
Bundles:
1. The `F = F⁺ + F⁻` Fourier splitting at `∞` (`9.2.12`) for every `F ∈ H_{k₂/2}(Γ₁(N))`
   (`k₂ ≤ 4`, `0 < N`, `Odd k₂ → 4 ∣ N`), with `h = 1, θ = 0` derived automatically from
   `T ∈ Γ₁(N)`;
2. Precision (ii): every completion `ĥ_M` (`M : TwentyFn`) lies in `H_{1/2}(Γ(K_M), ν_θ)`;
3. Precision (iii): every dilate `ĥ_M(L ·)` (`K_M ∣ L`, `0 < L`) lies in `H_{1/2}(Γ₁(L²))`. -/
theorem harmonicMaassForm_part6_summary :
    (∀ (k2 : ℤ), k2 ≤ 4 → ∀ (N : ℕ), 0 < N → (Odd k2 → 4 ∣ N) →
      ∀ (F : ℂ → ℂ),
        F ∈ MockTheta.HarmonicMaass.HarmonicMaassForm k2 (CongruenceSubgroup.Gamma1 N) (fun _ ↦ 1) →
        let κ : ℝ := (k2 : ℝ) / 2
        ∃ b : ℕ → ℂ,
          (∀ τ ∈ MockTheta.HarmonicMaass.uhp,
            HasSum (fun n : ℕ ↦ b n * ee (((n + 1 : ℕ) : ℂ) * τ))
              (MockTheta.HarmonicMaass.xiOperator κ F τ)) ∧
          let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
            -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ (κ - 1) : ℝ) *
              (MockTheta.HarmonicMaass.incGamma (1 - κ) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
              ee (-(((n + 1 : ℕ) : ℂ)) * τ)
          let Fp : ℂ → ℂ := fun τ ↦ F τ - Fm τ
          (∀ τ ∈ MockTheta.HarmonicMaass.uhp, F τ = Fp τ + Fm τ) ∧
          DifferentiableOn ℂ Fp MockTheta.HarmonicMaass.uhp ∧
          MockTheta.HarmonicMaass.QuasiPeriodic Fp 1 0 ∧
          MockTheta.HarmonicMaass.QuasiPeriodic Fm 1 0 ∧
          (∀ P : MockTheta.HarmonicMaass.FinExpSum, MockTheta.HarmonicMaass.CuspCondAt κ F 1 P →
            ∀ n : ℤ, n ≤ 0 → MockTheta.HarmonicMaass.qperCoeff Fp 1 (n : ℝ) 1 = P.c (n : ℝ))) ∧
    (∀ M : TwentyFn,
      completionC M ∈ MockTheta.HarmonicMaass.harmonicSpace (1 / 2)
        (CongruenceSubgroup.Gamma M.levelK) nuTheta) ∧
    (∀ (M : TwentyFn) (L : ℕ), 0 < L → M.levelK ∣ L →
      (fun z ↦ completionC M ((L : ℂ) * z)) ∈
        MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k2 hk2 N hN hN4 F hF
    haveI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨hFs, hFslash, hFΔ, hFcusp⟩ := hF
    let v : SL(2, ℤ) → ℂ := fun γ ↦ if Even k2 then 1 else nuTheta γ ^ k2
    have hF_mem : F ∈ MockTheta.HarmonicMaass.harmonicSpace ((k2 : ℝ) / 2)
        (CongruenceSubgroup.Gamma1 N) v := by
      refine ⟨hFs, fun γ hγ ↦ ?_, hFΔ, hFcusp⟩
      by_cases hev : Even k2
      · refine ⟨by simp [v, hev], fun τ hτ ↦ ?_⟩
        have h := hFslash γ hγ τ hτ
        simp only [MockTheta.HarmonicMaass.slash, MockTheta.HarmonicMaass.slashFactor, hev, ↓reduceIte, one_mul,
          v] at h ⊢
        rw [MockTheta.HarmonicMaass.slashR]
        simpa [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat] using h
      · have hodd : Odd k2 := Int.not_even_iff_odd.mp hev
        have hγ0 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
          have h0 := CongruenceSubgroup.Gamma1_in_Gamma0 N hγ
          rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
          exact dvd_trans (Int.natCast_dvd_natCast.mpr (hN4 hodd)) h0
        have hnu1 := (MockTheta.FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four hγ0).2.2.2.2.2
        have hne : nuTheta γ ≠ 0 := fun h0 ↦ by simp [h0] at hnu1
        refine ⟨by simp [v, hev, norm_zpow, hnu1], fun τ hτ ↦ ?_⟩
        have h := hFslash γ hγ τ hτ
        have hsf : MockTheta.HarmonicMaass.slashFactor k2 γ = (nuTheta γ ^ k2)⁻¹ := by
          have h1 := MockTheta.HarmonicMaass.slashFactor_one_eq_inv_nuTheta hγ0
          unfold MockTheta.HarmonicMaass.slashFactor at h1 ⊢
          rw [ite_eq_right (show ¬Even (1 : ℤ) by decide), zpow_one] at h1
          rw [ite_eq_right hev]
          have hmul : ((MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) *
              MockTheta.FifthOrderVector.Theta.epsD (γ 1 1)) ^ k2 =
              (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) *
                MockTheta.FifthOrderVector.Theta.epsD (γ 1 1) ^ k2 := by
            rw [mul_zpow]
            have hjac : (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ k2 =
                (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) := by
              have hsq : (MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 := by
                have hgcd : (γ 1 0).gcd (γ 1 1) = 1 := by
                  have hdet := γ.2; rw [Matrix.det_fin_two] at hdet
                  exact Int.isCoprime_iff_gcd_eq_one.1 ⟨-(γ 0 1), γ 0 0, by linarith⟩
                have : MockTheta.FifthOrderVector.Theta.extJacobiSym (γ 1 0) (γ 1 1) ^ 2 = 1 := by
                  unfold MockTheta.FifthOrderVector.Theta.extJacobiSym
                  have hgcd' : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
                    simpa [Int.gcd, Int.natAbs_abs] using hgcd
                  split_ifs <;> simp [jacobiSym.sq_one hgcd']
                exact_mod_cast this
              obtain ⟨m, rfl⟩ := hodd
              rw [zpow_add₀ (by intro h0; rw [h0] at hsq; norm_num at hsq), zpow_one,
                _root_.zpow_mul, zpow_ofNat, hsq, _root_.one_zpow, one_mul]
            rw [hjac]
          rw [← hmul, h1, _root_.inv_zpow]
        simp only [MockTheta.HarmonicMaass.slash, hsf, one_mul] at h
        simp only [v, ite_eq_right hev]
        rw [MockTheta.HarmonicMaass.slashR]
        have hne' : nuTheta γ ^ k2 ≠ 0 := zpow_ne_zero k2 hne
        have hcast : (-(((k2 : ℝ) / 2 : ℝ) : ℂ)) = -((k2 : ℂ) / 2) := by push_cast; ring
        rw [hcast]
        exact inv_mul_eq_iff_eq_mul₀ hne' |>.mp h
    have hT_mem : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 N := by
      rw [CongruenceSubgroup.Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩ <;> simp [ModularGroup.T]
    have hper : MockTheta.HarmonicMaass.QuasiPeriodic (MockTheta.HarmonicMaass.slashR ((k2 : ℝ) / 2) F 1) 1 0 := by
      rw [bf_slash_one]
      intro τ hτ
      have h := hFslash ModularGroup.T hT_mem τ hτ
      have hsfT : MockTheta.HarmonicMaass.slashFactor k2 ModularGroup.T = 1 := by
        unfold MockTheta.HarmonicMaass.slashFactor
        split_ifs
        · rfl
        · have h10 : ModularGroup.T 1 0 = 0 := rfl
          have h11 : ModularGroup.T 1 1 = 1 := rfl
          rw [h10, h11]
          simp [MockTheta.FifthOrderVector.Theta.extJacobiSym, MockTheta.FifthOrderVector.Theta.epsD]
      have hjT : MockTheta.HarmonicMaass.jAut ModularGroup.T τ = 1 := by
        simp [MockTheta.HarmonicMaass.jAut, ModularGroup.T]
      have hmobT : MockTheta.HarmonicMaass.mob ModularGroup.T τ = τ + 1 := by
        simp [MockTheta.HarmonicMaass.mob, MockTheta.HarmonicMaass.jAut, ModularGroup.T]
      simp only [MockTheta.HarmonicMaass.slash, hsfT, hjT, hmobT, Complex.one_cpow, one_mul] at h
      have hee0 : ee (0 : ℂ) = 1 := by simp [ee]
      simpa [hee0] using h
    have hfour := MockTheta.HarmonicMaass.HarmonicMaassForm.fourier hk2 inferInstance hF_mem 1
      one_pos le_rfl one_pos hper
    obtain ⟨_, b, hb, ⟨_, _, hFm_per, _⟩, hFp_diff, hFp_per, hFp_coeff⟩ := hfour
    have hFm_eq : (fun τ : ℂ ↦ ∑' n : ℕ,
        -(conj (b n)) * ((4 * π * (((n : ℝ) + 1 - 0) / 1)) ^ ((k2 : ℝ) / 2 - 1) : ℝ) *
          (MockTheta.HarmonicMaass.incGamma (1 - (k2 : ℝ) / 2) (4 * π * (((n : ℝ) + 1 - 0) / 1) * τ.im) : ℂ) *
          ee (-((((n : ℝ) + 1 - 0) / 1 : ℝ) : ℂ) * τ)) =
      fun τ : ℂ ↦ ∑' n : ℕ,
        -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ ((k2 : ℝ) / 2 - 1) : ℝ) *
          (MockTheta.HarmonicMaass.incGamma (1 - (k2 : ℝ) / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
          ee (-(((n + 1 : ℕ) : ℂ)) * τ) := by
      funext τ; refine tsum_congr fun n ↦ ?_
      have hm : (((n : ℝ) + 1 - 0) / 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hm]; push_cast; rfl
    rw [bf_slash_one, hFm_eq] at hFp_diff hFp_per hFp_coeff
    rw [hFm_eq] at hFm_per
    refine ⟨b, fun τ hτ ↦ ?_, fun τ _ ↦ by ring, hFp_diff, hFp_per, hFm_per, fun P hP n hn ↦ ?_⟩
    · have h1 := hb τ hτ
      rw [bf_slash_one] at h1
      refine h1.congr_fun fun n ↦ ?_
      congr 2; push_cast; ring
    · have h1 := hFp_coeff P hP n (by simp [hn])
      simpa using h1
  · intro M
    have h4K : 4 ∣ M.levelK := by cases M <;> decide
    have hKpos : 0 < M.levelK := by cases M <;> decide
    have hsmooth : ContDiffOn ℝ ∞ (completionC M) MockTheta.HarmonicMaass.uhp := by
      have hN := (AdmissibleCompletion.nonhol_series.2.1 (nonholPart M) (nonholPart_typeN M)).1
      have hH : ContDiffOn ℝ ∞ M.holoPart {z : ℂ | 0 < z.im} :=
        ((shadow_explicit M).1.contDiffOn (isOpen_lt continuous_const Complex.continuous_im)).restrict_scalars ℝ
      refine (hH.add hN).congr fun z hz ↦ ?_
      have hz' : 0 < z.im := hz
      change completionC M z = M.holoPart z + nonholPart M z
      unfold nonholPart; ring
    have hwm : MockTheta.HarmonicMaass.HasWeightMultiplier (1 / 2)
        (CongruenceSubgroup.Gamma M.levelK) nuTheta (completionC M) := by
      intro γ hγ
      have hγ0 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
        rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr h4K)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((CongruenceSubgroup.Gamma_mem).mp hγ).2.2.1)
      have hnu1 := (MockTheta.FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four hγ0).2.2.2.2.2
      refine ⟨hnu1, fun τ hτ ↦ ?_⟩
      have hτ' : 0 < τ.im := hτ
      set w : ℍ := ⟨τ, hτ'⟩
      have hlaw := (completion_level M).2.2.1 γ hγ w
      have hmob : MockTheta.HarmonicMaass.mob γ τ = ((γ • w : ℍ) : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
      have hc1 : completionC M (MockTheta.HarmonicMaass.mob γ τ) = completion M (γ • w) := by
        unfold completionC; rw [hmob]
        split_ifs with h
        · rfl
        · exact absurd (γ • w).coe_im_pos h
      have hc2 : completionC M τ = completion M w := by
        unfold completionC; simp [hτ', w]
      rw [MockTheta.HarmonicMaass.slashR, hc1, hc2, hlaw]
      have hj : MockTheta.HarmonicMaass.jAut γ τ ≠ 0 := MockTheta.LerchSums.j_ne_zero γ w
      have hcpow : MockTheta.HarmonicMaass.jAut γ τ ^ (-((1 / 2 : ℝ) : ℂ)) *
          sqrtBranch ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ)) = 1 := by
        have hjj : MockTheta.HarmonicMaass.jAut γ τ = (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := rfl
        rw [← hjj, MockTheta.LerchSums.sqrtBranch_eq_exp hj, Complex.cpow_def_of_ne_zero hj,
          ← Complex.exp_add]
        have : Complex.log (MockTheta.HarmonicMaass.jAut γ τ) * -((1 / 2 : ℝ) : ℂ) +
            Complex.log (MockTheta.HarmonicMaass.jAut γ τ) / 2 = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      have hjj : MockTheta.HarmonicMaass.jAut γ τ = (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) := rfl
      calc MockTheta.HarmonicMaass.jAut γ τ ^ (-((1 / 2 : ℝ) : ℂ)) *
            (nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ)) * completion M w)
          = nuTheta γ * (MockTheta.HarmonicMaass.jAut γ τ ^ (-((1 / 2 : ℝ) : ℂ)) *
              sqrtBranch ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ))) * completion M w := by ring
        _ = nuTheta γ * completion M w := by rw [hcpow, mul_one]
    have hΔ : ∀ τ ∈ MockTheta.HarmonicMaass.uhp,
        MockTheta.HarmonicMaass.hyperbolicLaplacian (1 / 2) (completionC M) τ = 0 := fun τ hτ ↦
      (completion_harmonic M one_pos ⟨τ, hτ⟩).1
    have hcusp : ∀ A : SL(2, ℤ), ∃ P : MockTheta.HarmonicMaass.FinExpSum,
        MockTheta.HarmonicMaass.CuspCondAt (1 / 2) (completionC M) A P := by
      intro A
      classical
      obtain ⟨E, p, hneg, ε, y₀, C, hε, hy₀, hC, hb⟩ :=
        (completion_hasFinitePrincipalParts M one_pos).1 A
      let P : MockTheta.HarmonicMaass.FinExpSum :=
        ⟨E.image (fun ν : ℚ ↦ (ν : ℝ)),
          fun x ↦ if h : ∃ ν ∈ E, (ν : ℝ) = x then p (Classical.choose h) else 0,
          fun x hx ↦ by
            obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
            exact_mod_cast hneg ν hν⟩
      have hev : ∀ τ : ℂ, P.eval τ = ∑ ν ∈ E, p ν * ee ((ν : ℂ) * τ) := fun τ ↦ by
        show ∑ x ∈ E.image (fun ν : ℚ ↦ (ν : ℝ)), P.coeff x * ee ((x : ℂ) * τ) = _
        rw [Finset.sum_image fun a _ b _ h ↦ Rat.cast_injective h]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) := ⟨ν, hν, rfl⟩
        show (if h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) then p (Classical.choose h) else 0) *
          ee (((ν : ℝ) : ℂ) * τ) = _
        rw [dite_eq_left h]
        have hch : Classical.choose h = ν := Rat.cast_injective (Classical.choose_spec h).2
        rw [hch]; push_cast; rfl
      refine ⟨P, C, ε, max y₀ 1, hε, le_max_right _ _, fun τ hτ ↦ ?_⟩
      have hτpos : 0 < τ.im := lt_of_lt_of_le hy₀ ((le_max_left _ _).trans hτ)
      set w : ℍ := ⟨τ, hτpos⟩
      have hbw := hb w ((le_max_left _ _).trans hτ)
      rw [hev]
      convert hbw using 3
      unfold MockTheta.HarmonicMaass.slashR slashHalf
      have hmob : MockTheta.HarmonicMaass.mob A τ = ((A • w : ℍ) : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; rfl
      have hcA : completionC M (MockTheta.HarmonicMaass.mob A τ) = completion M (A • w) := by
        unfold completionC; rw [hmob]
        split_ifs with h
        · rfl
        · exact absurd (A • w).coe_im_pos h
      rw [hcA]
      congr 1
      have hj : MockTheta.HarmonicMaass.jAut A τ ≠ 0 := MockTheta.LerchSums.j_ne_zero A w
      have hjj : MockTheta.HarmonicMaass.jAut A τ = (A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ) := rfl
      have hcpow : MockTheta.HarmonicMaass.jAut A τ ^ (-((1 / 2 : ℝ) : ℂ)) *
          sqrtBranch ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)) = 1 := by
        rw [← hjj, MockTheta.LerchSums.sqrtBranch_eq_exp hj, Complex.cpow_def_of_ne_zero hj,
          ← Complex.exp_add]
        have : Complex.log (MockTheta.HarmonicMaass.jAut A τ) * -((1 / 2 : ℝ) : ℂ) +
            Complex.log (MockTheta.HarmonicMaass.jAut A τ) / 2 = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      exact eq_inv_of_mul_eq_one_left hcpow
    exact ⟨hsmooth, hwm, hΔ, hcusp⟩
  · intro M L hL hKL
    exact (completion_dilate_mem_H M hL hKL).2.1

/-! ### Row 7.10.3 (`p6:thm:bfpairing`): Full Bruinier–Funke theorem (`ξ : H → S`, pairing, non-trivial PP) -/

/-- **Row 7.10.3 (`p6:thm:bfpairing`), full `SeventeenFunctions` theorem.** For any finite-index `Γ ≤ SL₂(ℤ)`,
`k = k₂/2 ≥ 3/2`, and `f ∈ H_{2-k}(Γ, λ)`:
(a) `ξ_{2-k} f ∈ S_k(Γ, conj λ)` (`9.2.9` / `9.2.12`);
(b) For every `g ∈ M_k(Γ, conj λ)`, there exist cusp representatives `As`, cusp widths `h`,
    coset representatives `γs` (`m > 0`), and singular parts `P` such that `h_i / m > 0`, the
    Petersson integrals converge, and the Bruinier–Funke coefficient formula (`9.4.4`) holds;
(c) If `ξ_{2-k} f ≠ 0`, then `f` has a non-constant principal part at some cusp (`9.4.6`). -/
theorem bruinierFunke_part6_full {k2 : ℤ} (hk : 3 ≤ k2) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lamf : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ MockTheta.HarmonicMaass.harmonicSpace (2 - (k2 : ℝ) / 2) Γ lamf) :
    let k : ℝ := (k2 : ℝ) / 2
    MockTheta.HarmonicMaass.xiOperator (2 - k) f ∈
      MockTheta.HarmonicMaass.cuspForms k Γ (fun γ ↦ conj (lamf γ)) ∧
    (∀ g : ℂ → ℂ, g ∈ MockTheta.HarmonicMaass.holoForms k Γ (fun γ ↦ conj (lamf γ)) →
      ∃ (s : ℕ) (As : Fin s → SL(2, ℤ)) (h : Fin s → ℕ) (m : ℕ) (γs : Fin m → SL(2, ℤ))
        (P : Fin s → MockTheta.HarmonicMaass.FinExpSum),
        MockTheta.HarmonicMaass.IsCuspReps Γ As ∧
        (∀ i, MockTheta.HarmonicMaass.IsCuspWidth Γ (As i) (h i)) ∧
        MockTheta.HarmonicMaass.IsCosetReps Γ γs ∧
        (∀ i, MockTheta.HarmonicMaass.CuspCondAt (2 - k) f (As i) (P i)) ∧
        (∀ i, 0 < (h i : ℝ) / (m : ℝ)) ∧
        (∀ j, MeasureTheory.IntegrableOn
          (MockTheta.HarmonicMaass.peterssonIntegrand k g (MockTheta.HarmonicMaass.xiOperator (2 - k) f) (γs j))
          MockTheta.HarmonicMaass.fdSet) ∧
        MockTheta.HarmonicMaass.bruinierFunkePairing k γs g f =
          ((1 / m : ℝ) : ℂ) * ∑ i, (h i : ℂ) * ∑ ν ∈ (P i).exps,
            MockTheta.HarmonicMaass.qperCoeff (MockTheta.HarmonicMaass.slashR k g (As i)) (h i) (-ν) 1 *
              (P i).coeff ν) ∧
    ((∃ τ ∈ MockTheta.HarmonicMaass.uhp, MockTheta.HarmonicMaass.xiOperator (2 - k) f τ ≠ 0) →
      ∃ (A : SL(2, ℤ)) (P : MockTheta.HarmonicMaass.FinExpSum),
        MockTheta.HarmonicMaass.CuspCondAt (2 - k) f A P ∧
        ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0) := by
  intro k
  have hfs := hf.1
  have hfw := hf.2.1
  have hcusp := hf.2.2.2
  have hSw : MockTheta.HarmonicMaass.HasWeightMultiplier k Γ (fun γ ↦ conj (lamf γ))
      (MockTheta.HarmonicMaass.xiOperator (2 - k) f) := by
    have := MockTheta.HarmonicMaass.xiOperator_slash.2.2.1 (2 - k) Γ lamf hfs hfw
    rwa [sub_sub_cancel] at this
  have hdual : ∀ γ ∈ Γ, conj (lamf γ) * lamf γ = 1 := fun γ hγ ↦ by
    rw [Complex.conj_mul', (hfw γ hγ).1]; simp
  have hScusp : MockTheta.HarmonicMaass.xiOperator (2 - k) f ∈
      MockTheta.HarmonicMaass.cuspForms k Γ (fun γ ↦ conj (lamf γ)) := by
    obtain ⟨w, hw⟩ := bf_exists_width hΓ 1
    obtain ⟨θ₀, hθf, -⟩ := bf_qper hdual hSw hfw hw.1.2
    rw [bf_slash_one] at hθf
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw.1.1
    have e1 : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - k := by dsimp only [k]; push_cast; ring
    have hf4 : f ∈ MockTheta.HarmonicMaass.harmonicSpace (((4 - k2 : ℤ) : ℝ) / 2) Γ lamf := by
      rw [e1]; exact hf
    have hper4 : MockTheta.HarmonicMaass.QuasiPeriodic
        (MockTheta.HarmonicMaass.slashR (((4 - k2 : ℤ) : ℝ) / 2) f 1) w (Int.fract θ₀) := by
      rw [bf_slash_one]; exact bf_qper_shift hθf
    have hfour := MockTheta.HarmonicMaass.HarmonicMaassForm.fourier (by omega : 4 - k2 ≤ 4) hΓ hf4 1 hw0
      (Int.fract_nonneg θ₀) (Int.fract_lt_one θ₀) hper4
    have hS := hfour.1.2.2.2
    simpa only [e1, sub_sub_cancel] using hS
  refine ⟨hScusp, fun g hg ↦ ?_,
    MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow hk hΓ hf⟩
  obtain ⟨m, γs, hγs⟩ := bf_exists_cosetReps hΓ
  obtain ⟨s, As, hAs⟩ := bf_exists_cuspReps hΓ
  choose h hh using fun i ↦ bf_exists_width hΓ (As i)
  choose P hP using fun i ↦ hcusp (As i)
  obtain ⟨hint, heq⟩ := MockTheta.HarmonicMaass.bruinierFunke_coeff hk hΓ hdual hg hf hAs hh hγs hP
  have hm_pos : 0 < m := by
    obtain ⟨j, -, -⟩ := hγs 1
    exact Fin.pos j
  have hpos_ratio : ∀ i, 0 < (h i : ℝ) / (m : ℝ) := fun i ↦
    div_pos (by exact_mod_cast (hh i).1.1) (by exact_mod_cast hm_pos)
  exact ⟨s, As, h, m, γs, P, hAs, hh, hγs, hP, hpos_ratio, hint, heq⟩

/-! ### Row 7.7.26 (`p6:lem:Nseries`): Decay bounds, termwise `∂_τ̄`/`ξ_{1/2}`, `ξ(g*) = g^c`, `N(βτ)` -/

set_option maxHeartbeats 1200000 in
/-- **Row 7.7.26 (`p6:lem:Nseries`), explicit analytic clauses.** For any type-(N) series
`N(τ) = ∑_{n ≥ 1} c(n) Γ(1/2, 4π (n/Q) v) e(-(n/Q) τ)` with `|c(n)| ≤ C (1 + n/Q)^A`:
(1) exponential decay `|N(τ)| ≤ C' e^{-2π v / Q}` for `v ≥ 1`;
(2) termwise `HasSum` for `∂_τ̄ N` and `ξ_{1/2} N`;
(3) exponential decay `|ξ_{1/2}(h + N)(τ)| ≤ C'' e^{-2π v / Q}` for `v ≥ 1` and holomorphic `h`;
(4) vanishing equivalence `(∀ τ, ξ_{1/2} N τ = 0) ↔ (∀ τ, N τ = 0) ∧ (∀ n ≥ 1, c n = 0)`;
(5) explicit `HasSum` display for `N((a' τ + b') / d')` (`a', d' > 0`, `b' ∈ ℚ`). -/
theorem AdmissibleCompletion.nonhol_series_explicit
    {Q : ℕ} (hQ : 0 < Q) {c : ℕ → ℂ} {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A)
    {N : ℂ → ℂ}
    (hN : ∀ τ : ℍ,
      let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
      HasSum (fun n : ℕ ↦
        c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))) (N (τ : ℂ))) :
    let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
    -- (1) Decay of N
    (∃ C' : ℝ, 0 < C' ∧ ∀ τ : ℍ, 1 ≤ (τ : ℂ).im →
      ‖N (τ : ℂ)‖ ≤ C' * Real.exp (-2 * π * (τ : ℂ).im / (Q : ℝ))) ∧
    -- (2a) Termwise ∂_τ̄ N
    (∀ τ : ℍ,
      HasSum (fun n : ℕ ↦
        -I * ((Real.sqrt (τ : ℂ).im : ℝ) : ℂ)⁻¹ * c (n + 1) *
          (Real.sqrt (π * m n) : ℂ) * conj (ee ((m n : ℂ) * (τ : ℂ))))
        (MockTheta.LerchSums.wirtingerUBar N (τ : ℂ))) ∧
    -- (2b) Termwise ξ_{1/2} N
    (∀ τ : ℍ,
      HasSum (fun n : ℕ ↦
        -2 * conj (c (n + 1)) * (Real.sqrt (π * m n) : ℂ) * ee ((m n : ℂ) * (τ : ℂ)))
        (xiHalf N (τ : ℂ))) ∧
    -- (3) Decay of s = ξ_{1/2}(h + N)
    (∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      ∃ C'' : ℝ, 0 < C'' ∧ ∀ τ : ℍ, 1 ≤ (τ : ℂ).im →
        ‖xiHalf (fun z ↦ h z + N z) (τ : ℂ)‖ ≤ C'' * Real.exp (-2 * π * (τ : ℂ).im / (Q : ℝ))) ∧
    -- (4) Vanishing equivalence with coefficients
    ((∀ τ : ℍ, xiHalf N (τ : ℂ) = 0) ↔
      (∀ τ : ℍ, N (τ : ℂ) = 0) ∧ (∀ n : ℕ, 1 ≤ n → c n = 0)) ∧
    -- (5) Explicit N(β τ) display
    (∀ (a' d' b' : ℚ) (ha' : 0 < a') (hd' : 0 < d') (τ : ℍ),
      HasSum (fun n : ℕ ↦
        c (n + 1) * ee (-(m n : ℂ) * ((b' : ℂ) / (d' : ℂ))) *
          (MockTheta.HarmonicMaass.incGamma (1 / 2)
            (4 * π * (m n * ((a' : ℝ) / (d' : ℝ))) * (τ : ℂ).im) : ℂ) *
          ee (-((m n * ((a' : ℝ) / (d' : ℝ)) : ℝ) : ℂ) * (τ : ℂ)))
        (N (((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ)))) := by
  intro m
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hm_pos : ∀ n : ℕ, 0 < m n := fun n ↦ by dsimp only [m]; positivity
  have hm_ge : ∀ n : ℕ, 1 / (Q : ℝ) ≤ m n := fun n ↦ by
    dsimp only [m]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos n) hQr.le
  -- (1) Decay of `N`: use `incGamma_le (1/2) hx₀`
  have hN_decay : ∃ C' : ℝ, 0 < C' ∧ ∀ τ : ℍ, 1 ≤ (τ : ℂ).im →
      ‖N (τ : ℂ)‖ ≤ C' * Real.exp (-2 * π * (τ : ℂ).im / (Q : ℝ)) := by
    have hx₀ : (0 : ℝ) < 4 * π / (Q : ℝ) := by positivity
    obtain ⟨Cg0, hCg0⟩ := MockTheta.HarmonicMaass.incGamma_le (1 / 2) hx₀
    let Cg : ℝ := max Cg0 0
    have hCg_nn : 0 ≤ Cg := le_max_right Cg0 0
    have hCg : ∀ x : ℝ, 4 * π / (Q : ℝ) ≤ x →
        |MockTheta.HarmonicMaass.incGamma (1 / 2) x| ≤ Cg * (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-x)) := by
      intro x hx
      have hnn : 0 ≤ MockTheta.HarmonicMaass.incGamma (1 / 2) x := by
        unfold MockTheta.HarmonicMaass.incGamma
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := lt_trans (lt_of_lt_of_le hx₀ hx) ht
          positivity
      rw [abs_of_nonneg hnn]
      exact (hCg0 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left Cg0 0) (by
        have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx; positivity))
    have hsum_bd : Summable (fun n : ℕ ↦ (1 + m n) ^ A * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
      have h1 := (poly_mul_exp_summable hQ hA (by positivity : (0 : ℝ) < 2 * π)).mul_left
        (Real.exp (2 * π / (Q : ℝ)))
      refine h1.congr fun n ↦ ?_
      dsimp only [m]; rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
    refine ⟨C * Cg * (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (∑' n : ℕ, (1 + m n) ^ A * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) + 1, by
      have : 0 ≤ ∑' n : ℕ, (1 + m n) ^ A * Real.exp (-2 * π * (m n - 1 / (Q : ℝ))) :=
        tsum_nonneg fun n ↦ by positivity
      positivity, fun τ hτ1 ↦ ?_⟩
    set v : ℝ := (τ : ℂ).im
    have hv_pos : 0 < v := by linarith
    have hterm_bd : ∀ n : ℕ,
        ‖c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * v) : ℂ) *
            ee (-(m n : ℂ) * (τ : ℂ))‖ ≤
          (C * Cg * (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * v / (Q : ℝ))) *
            ((1 + m n) ^ A * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
      intro n
      have hx_ge : 4 * π / (Q : ℝ) ≤ 4 * π * m n * v := by
        have h1 : 1 / (Q : ℝ) ≤ m n * v := by
          calc 1 / (Q : ℝ) ≤ m n := hm_ge n
            _ = m n * 1 := (mul_one _).symm
            _ ≤ m n * v := mul_le_mul_of_nonneg_left hτ1 (hm_pos n).le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * π)
        rw [mul_div_assoc', mul_one, ← mul_assoc] at h2
        exact h2
      have hig := hCg (4 * π * m n * v) hx_ge
      have hrp_le : (4 * π * m n * v) ^ ((1 / 2 : ℝ) - 1) ≤ (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
        exact Real.rpow_le_rpow_of_nonpos hx₀ hx_ge (by norm_num)
      have hee_n : ‖ee (-(m n : ℂ) * (τ : ℂ))‖ = Real.exp (2 * π * m n * v) := by
        rw [se_norm_ee]; congr 1
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, neg_zero, zero_mul, add_zero]
        ring
      have hexp_split : Real.exp (-(4 * π * m n * v)) * Real.exp (2 * π * m n * v) ≤
          Real.exp (-2 * π * v / (Q : ℝ)) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiff_nn : 0 ≤ m n - 1 / (Q : ℝ) := sub_nonneg.mpr (hm_ge n)
        have hv1 : 0 ≤ v - 1 := sub_nonneg.mpr hτ1
        have hident : (-2 * π * v / (Q : ℝ) + -2 * π * (m n - 1 / (Q : ℝ))) -
            (-(4 * π * m n * v) + 2 * π * m n * v) =
            2 * π * (m n - 1 / (Q : ℝ)) * (v - 1) := by ring
        have hnn : 0 ≤ 2 * π * (m n - 1 / (Q : ℝ)) * (v - 1) := by positivity
        linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hee_n]
      have h1 : ‖c (n + 1)‖ ≤ C * (1 + m n) ^ A := hc (n + 1) (Nat.succ_pos n)
      calc ‖c (n + 1)‖ * |MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * v)| *
              Real.exp (2 * π * m n * v)
          ≤ (C * (1 + m n) ^ A) *
              (Cg * ((4 * π * m n * v) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(4 * π * m n * v)))) *
              Real.exp (2 * π * m n * v) := by
            gcongr
        _ ≤ (C * (1 + m n) ^ A) *
              (Cg * ((4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * m n * v)))) *
              Real.exp (2 * π * m n * v) := by
            gcongr
        _ = (C * Cg * (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ))) * (1 + m n) ^ A *
              (Real.exp (-(4 * π * m n * v)) * Real.exp (2 * π * m n * v)) := by ring
        _ ≤ (C * Cg * (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ))) * (1 + m n) ^ A *
              (Real.exp (-2 * π * v / (Q : ℝ)) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
            gcongr
        _ = _ := by ring
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖c (n + 1) *
        (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * v) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hsum_bd.mul_left _)
    have hle := norm_tsum_le_tsum_norm hnorm_sum
    rw [(hN τ).tsum_eq] at hle
    have htsum_le : (∑' n : ℕ, ‖c (n + 1) *
        (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * v) : ℂ) *
          ee (-(m n : ℂ) * (τ : ℂ))‖) ≤
        (C * Cg * (4 * π / (Q : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * v / (Q : ℝ))) *
          ∑' n : ℕ, (1 + m n) ^ A * Real.exp (-2 * π * (m n - 1 / (Q : ℝ))) := by
      rw [← tsum_mul_left]
      exact hnorm_sum.tsum_le_tsum hterm_bd (hsum_bd.mul_left _)
    have h1 := hle.trans htsum_le
    have hexp_pos : 0 < Real.exp (-2 * π * v / (Q : ℝ)) := Real.exp_pos _
    nlinarith
  -- Termwise derivatives: `wirtingerUBar` and `xiHalf`
  let term : ℕ → ℂ → ℂ := fun n z ↦
    c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * z.im) : ℂ) *
      ee (-(m n : ℂ) * z)
  have hUhp_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hN_fderiv : ∀ z : ℂ, 0 < z.im → HasFDerivAt N (∑' n, fderiv ℝ (term n) z) z := by
    intro z hz
    have hy₀ : 0 < z.im / 2 := half_pos hz
    have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := by change z.im / 2 < z.im; linarith
    have hfd := (nonhol_series_smooth_half hQ hC hA hc hy₀).2 z hzU
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hUhp_open.mem_nhds hz] with w hw
    exact (hN ⟨w, hw⟩).tsum_eq.symm
  have hubar : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦
        -I * ((Real.sqrt (τ : ℂ).im : ℝ) : ℂ)⁻¹ * c (n + 1) *
          (Real.sqrt (π * m n) : ℂ) * conj (ee ((m n : ℂ) * (τ : ℂ))))
        (MockTheta.LerchSums.wirtingerUBar N (τ : ℂ)) := by
    intro τ
    have hfd := hN_fderiv (τ : ℂ) τ.im_pos
    have hsum_L : HasSum (fun n ↦ fderiv ℝ (term n) (τ : ℂ)) (fderiv ℝ N (τ : ℂ)) := by
      rw [hfd.fderiv]
      exact (nonhol_series_fderiv_summable hQ hC hA hc τ.im_pos).hasSum
    let evalUbar : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
      (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
        I • ContinuousLinearMap.apply ℝ ℂ I)
    have heval_eq : ∀ f : ℂ → ℂ, evalUbar (fderiv ℝ f (τ : ℂ)) =
        MockTheta.LerchSums.wirtingerUBar f (τ : ℂ) := fun f ↦ by
      simp only [evalUbar, MockTheta.LerchSums.wirtingerUBar, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
    have hsum_ubar : HasSum (fun n ↦ MockTheta.LerchSums.wirtingerUBar (term n) (τ : ℂ))
        (MockTheta.LerchSums.wirtingerUBar N (τ : ℂ)) := by
      rw [← heval_eq N]
      exact (hsum_L.map evalUbar evalUbar.continuous).congr_fun fun n ↦ (heval_eq (term n)).symm
    refine hsum_ubar.congr_fun fun n ↦ ?_
    rw [nonhol_series_ubar_term (hm_pos n) (c (n + 1)) τ.im_pos]
    have hsq4 : Real.sqrt (4 * π * m n) = 2 * Real.sqrt (π * m n) := by
      rw [show 4 * π * m n = 2 ^ 2 * (π * m n) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hconj_ee : ee (-(m n : ℂ) * conj (τ : ℂ)) = conj (ee ((m n : ℂ) * (τ : ℂ))) := by
      dsimp only [ee]; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hsq4, hconj_ee]; push_cast; ring
  have hxi_sum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦
        -2 * conj (c (n + 1)) * (Real.sqrt (π * m n) : ℂ) * ee ((m n : ℂ) * (τ : ℂ)))
        (xiHalf N (τ : ℂ)) := by
    intro τ
    let xiMap : ℂ →L[ℝ] ℂ :=
      (2 * I * (Real.sqrt (τ : ℂ).im : ℂ)) • Complex.conjCLE.toContinuousLinearMap
    have hxi_apply : ∀ w : ℂ, xiMap w = 2 * I * (Real.sqrt (τ : ℂ).im : ℂ) * conj w := fun w ↦ by
      simp [xiMap]
    have hsum := (hubar τ).map xiMap xiMap.continuous
    rw [hxi_apply] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hxi_apply]
    have hsqz : (Real.sqrt (τ : ℂ).im : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 τ.im_pos).ne'
    simp only [map_mul, map_neg, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
      starRingEnd_self_apply]
    field_simp [hsqz]
    ring_nf
    rw [Complex.I_sq]; ring
  have hxi_add : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → ∀ τ : ℍ,
      xiHalf (fun z ↦ h z + N z) (τ : ℂ) = xiHalf N (τ : ℂ) := by
    intro h hh τ
    have hh_at : DifferentiableAt ℂ h (τ : ℂ) := hh.differentiableAt (hUhp_open.mem_nhds τ.im_pos)
    have hN_at : DifferentiableAt ℝ N (τ : ℂ) := (hN_fderiv (τ : ℂ) τ.im_pos).differentiableAt
    have hfd : HasFDerivAt (fun z ↦ h z + N z) (fderiv ℝ h (τ : ℂ) + fderiv ℝ N (τ : ℂ)) (τ : ℂ) :=
      (hh_at.restrictScalars ℝ).hasFDerivAt.add hN_at.hasFDerivAt
    have hh0 := MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hh_at
    unfold xiHalf MockTheta.LerchSums.wirtingerUBar at hh0 ⊢
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.add_apply]
    congr 2
    linear_combination hh0
  -- (3) Decay of `s = ξ_{1/2}(h + N)`
  have hs_decay : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} →
      ∃ C'' : ℝ, 0 < C'' ∧ ∀ τ : ℍ, 1 ≤ (τ : ℂ).im →
        ‖xiHalf (fun z ↦ h z + N z) (τ : ℂ)‖ ≤ C'' * Real.exp (-2 * π * (τ : ℂ).im / (Q : ℝ)) := by
    intro h hh
    have hsum_bd : Summable (fun n : ℕ ↦
        (1 + m n) ^ (A + 1) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
      have h1 := (poly_mul_exp_summable hQ (by linarith : 0 ≤ A + 1)
        (by positivity : (0 : ℝ) < 2 * π)).mul_left (Real.exp (2 * π / (Q : ℝ)))
      refine h1.congr fun n ↦ ?_
      dsimp only [m]; rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
    refine ⟨2 * C * Real.sqrt π *
        (∑' n : ℕ, (1 + m n) ^ (A + 1) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) + 1, by
      have : 0 ≤ ∑' n : ℕ, (1 + m n) ^ (A + 1) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ))) :=
        tsum_nonneg fun n ↦ by positivity
      positivity, fun τ hτ1 ↦ ?_⟩
    rw [hxi_add h hh τ]
    set v : ℝ := (τ : ℂ).im
    have hterm_bd : ∀ n : ℕ,
        ‖-2 * conj (c (n + 1)) * (Real.sqrt (π * m n) : ℂ) * ee ((m n : ℂ) * (τ : ℂ))‖ ≤
          (2 * C * Real.sqrt π * Real.exp (-2 * π * v / (Q : ℝ))) *
            ((1 + m n) ^ (A + 1) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
      intro n
      have hsq_le : Real.sqrt (m n) ≤ 1 + m n := by
        have hmn := hm_pos n
        rcases le_or_gt (m n) 1 with hle | hgt
        · linarith [Real.sqrt_le_one.2 hle]
        · have hsq : Real.sqrt (m n) ≤ m n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
          linarith
      have hee_n : ‖ee ((m n : ℂ) * (τ : ℂ))‖ = Real.exp (-2 * π * m n * v) := by
        rw [se_norm_ee]; congr 1
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        ring
      have hexp_le : Real.exp (-2 * π * m n * v) ≤
          Real.exp (-2 * π * v / (Q : ℝ)) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ))) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hdiff_nn : 0 ≤ m n - 1 / (Q : ℝ) := sub_nonneg.mpr (hm_ge n)
        have hv1 : 0 ≤ v - 1 := sub_nonneg.mpr hτ1
        have hident : (-2 * π * v / (Q : ℝ) + -2 * π * (m n - 1 / (Q : ℝ))) -
            (-2 * π * m n * v) =
            2 * π * (m n - 1 / (Q : ℝ)) * (v - 1) := by ring
        have hnn : 0 ≤ 2 * π * (m n - 1 / (Q : ℝ)) * (v - 1) := by positivity
        linarith
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul Real.pi_pos.le,
        hee_n]
      have hrpow : (1 + m n) ^ A * (1 + m n) = (1 + m n) ^ (A + 1) := by
        rw [Real.rpow_add (by linarith [hm_pos n]), Real.rpow_one]
      calc 2 * ‖c (n + 1)‖ * (Real.sqrt π * Real.sqrt (m n)) * Real.exp (-2 * π * m n * v)
          ≤ 2 * (C * (1 + m n) ^ A) * (Real.sqrt π * (1 + m n)) *
              (Real.exp (-2 * π * v / (Q : ℝ)) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by
            gcongr; exact hc (n + 1) (Nat.succ_pos n)
        _ = 2 * C * Real.sqrt π * Real.exp (-2 * π * v / (Q : ℝ)) *
              (((1 + m n) ^ A * (1 + m n)) * Real.exp (-2 * π * (m n - 1 / (Q : ℝ)))) := by ring
        _ = _ := by rw [hrpow]
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖-2 * conj (c (n + 1)) * (Real.sqrt (π * m n) : ℂ) * ee ((m n : ℂ) * (τ : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hsum_bd.mul_left _)
    have hle := norm_tsum_le_tsum_norm hnorm_sum
    rw [(hxi_sum τ).tsum_eq] at hle
    have htsum_le := hnorm_sum.tsum_le_tsum hterm_bd (hsum_bd.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have h1 := hle.trans htsum_le
    have hexp_pos : 0 < Real.exp (-2 * π * v / (Q : ℝ)) := Real.exp_pos _
    nlinarith
  -- (4) Vanishing equivalence
  have hvan : (∀ τ : ℍ, xiHalf N (τ : ℂ) = 0) ↔
      (∀ τ : ℍ, N (τ : ℂ) = 0) ∧ (∀ n : ℕ, 1 ≤ n → c n = 0) := by
    constructor
    · intro hxi0
      have hc0 : ∀ n : ℕ, 1 ≤ n → c n = 0 := by
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        let a : ℕ → ℂ := fun j ↦ -2 * conj (c (j + 1)) * (Real.sqrt (π * m j) : ℂ)
        have ha_bd : ∀ j : ℕ, ‖a j‖ ≤ (2 * C * Real.sqrt π) * (1 + m j) ^ (A + 1) := fun j ↦ by
          have hsq_le : Real.sqrt (m j) ≤ 1 + m j := by
            have hmj := hm_pos j
            rcases le_or_gt (m j) 1 with hle | hgt
            · linarith [Real.sqrt_le_one.2 hle]
            · have hsq : Real.sqrt (m j) ≤ m j := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
              linarith
          have hrpow : (1 + m j) ^ A * (1 + m j) = (1 + m j) ^ (A + 1) := by
            rw [Real.rpow_add (by linarith [hm_pos j]), Real.rpow_one]
          dsimp only [a]
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sqrt_mul Real.pi_pos.le]
          calc 2 * ‖c (j + 1)‖ * (Real.sqrt π * Real.sqrt (m j))
              ≤ 2 * (C * (1 + m j) ^ A) * (Real.sqrt π * (1 + m j)) := by
                gcongr; exact hc (j + 1) (Nat.succ_pos j)
            _ = 2 * C * Real.sqrt π * ((1 + m j) ^ A * (1 + m j)) := by ring
            _ = _ := by rw [hrpow]
        have ha0 := nonhol_series_vanish_coeffs hQ (by positivity) (by linarith) ha_bd fun y hy ↦ by
          let τy : ℍ := ⟨(y : ℂ) * I, by simp [hy]⟩
          have hs := hxi_sum τy
          rw [hxi0 τy] at hs
          exact hs
        have hak := ha0 k
        dsimp only [a] at hak
        have hsq_ne : (Real.sqrt (π * m k) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos Real.pi_pos (hm_pos k))).ne'
        have h2_ne : (-2 : ℂ) ≠ 0 := by norm_num
        have hconj0 : conj (c (k + 1)) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hak).resolve_right hsq_ne)).resolve_left h2_ne
        exact (map_eq_zero _).mp hconj0
      refine ⟨fun τ ↦ ?_, hc0⟩
      have hs := hN τ
      have hzero : HasSum (fun n : ℕ ↦
          c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (τ : ℂ).im) : ℂ) *
            ee (-(m n : ℂ) * (τ : ℂ))) 0 := by
        convert hasSum_zero using 1; ext n; rw [hc0 (n + 1) (Nat.succ_pos n)]; simp
      exact hs.unique hzero
    · rintro ⟨_, hc0⟩ τ
      have hs := hxi_sum τ
      have hzero : HasSum (fun n : ℕ ↦
          -2 * conj (c (n + 1)) * (Real.sqrt (π * m n) : ℂ) * ee ((m n : ℂ) * (τ : ℂ))) 0 := by
        convert hasSum_zero using 1; ext n; rw [hc0 (n + 1) (Nat.succ_pos n)]; simp
      exact hs.unique hzero
  -- (5) Explicit `N(β τ)` display
  have hbeta : ∀ (a' d' b' : ℚ) (ha' : 0 < a') (hd' : 0 < d') (τ : ℍ),
      HasSum (fun n : ℕ ↦
        c (n + 1) * ee (-(m n : ℂ) * ((b' : ℂ) / (d' : ℂ))) *
          (MockTheta.HarmonicMaass.incGamma (1 / 2)
            (4 * π * (m n * ((a' : ℝ) / (d' : ℝ))) * (τ : ℂ).im) : ℂ) *
          ee (-((m n * ((a' : ℝ) / (d' : ℝ)) : ℝ) : ℂ) * (τ : ℂ)))
        (N (((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ))) := by
    intro a' d' b' ha' hd' τ
    have haR : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'
    have hdR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
    have hdC : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    have him : (((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ)).im =
        ((a' : ℝ) / (d' : ℝ)) * (τ : ℂ).im := by
      have haC : (a' : ℂ) = ((a' : ℝ) : ℂ) := by norm_cast
      have hbC : (b' : ℂ) = ((b' : ℝ) : ℂ) := by norm_cast
      have hdC' : (d' : ℂ) = ((d' : ℝ) : ℂ) := by norm_cast
      rw [haC, hbC, hdC', Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      ring
    let τ' : ℍ := ⟨((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ), by
      rw [him]; exact mul_pos (div_pos haR hdR) τ.im_pos⟩
    refine (hN τ').congr_fun fun n ↦ ?_
    have hτ'im : (τ' : ℂ).im = ((a' : ℝ) / (d' : ℝ)) * (τ : ℂ).im := him
    have hτ'val : (τ' : ℂ) = ((a' : ℂ) * (τ : ℂ) + (b' : ℂ)) / (d' : ℂ) := rfl
    have hee_eq : ee (-(m n : ℂ) * (τ' : ℂ)) =
        ee (-(m n : ℂ) * ((b' : ℂ) / (d' : ℂ))) *
          ee (-((m n * ((a' : ℝ) / (d' : ℝ)) : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← se_ee_add, hτ'val]; congr 1
      push_cast; field_simp [hdC]; ring
    dsimp only
    rw [show (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) = m n from rfl, hτ'im, hee_eq]
    have harg : 4 * π * m n * ((a' : ℝ) / (d' : ℝ) * (τ : ℂ).im) =
        4 * π * (m n * ((a' : ℝ) / (d' : ℝ))) * (τ : ℂ).im := by ring
    rw [harg]; ring
  exact ⟨hN_decay, hubar, hxi_sum, hs_decay, hvan, hbeta⟩

/-- **Row 7.7.26(b), `ξ_{1/2}(g*) = g^c`.** For `gstar` of part (a),
`ξ_{1/2}(gstar)(τ) = ∑_{n ≥ 0} conj (β(n+1)) e((n+1)/Q · τ) = conj (gfrak (-conj τ))`. -/
theorem AdmissibleCompletion.xiHalf_gstar_eq_holoConj
    {Q : ℕ} (hQ : 0 < Q) (β : ℕ → ℂ) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hβ : ∀ n : ℕ, 1 ≤ n → ‖β n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) :
    let m : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (Q : ℝ)
    let gfrak : ℂ → ℂ := fun z ↦ ∑' n : ℕ, β (n + 1) * ee ((m n : ℂ) * z)
    let gstar : ℂ → ℂ := fun τ ↦
      (I / (Real.sqrt 2 : ℂ)) *
        MockTheta.LerchSums.verticalRayIntegral (fun z ↦ gfrak z / sqrtBranch (-I * (z + τ))) (-conj τ)
    ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ conj (β (n + 1)) * ee ((m n : ℂ) * (τ : ℂ))) (xiHalf gstar (τ : ℂ)) ∧
      xiHalf gstar (τ : ℂ) = conj (gfrak (-conj (τ : ℂ))) := by
  intro m gfrak gstar τ
  have hA_part := AdmissibleCompletion.nonhol_series.1 Q hQ β C A hC hA hβ
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let c : ℕ → ℂ := fun n ↦ -β n * ((Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))) : ℝ) : ℂ)⁻¹
  have hc_bd : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤
      (C * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹) * (1 + (n : ℝ) / (Q : ℝ)) ^ A := by
    intro n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4p : 0 < 4 * π / (Q : ℝ) := by positivity
    have hle : 4 * π / (Q : ℝ) ≤ 4 * π * ((n : ℝ) / (Q : ℝ)) := by
      have h1 : 1 / (Q : ℝ) ≤ (n : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right hnR hQr.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * π)
      rwa [mul_div_assoc', mul_one] at h2
    have hsq_inv : (Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))))⁻¹ ≤ (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr h4p) (Real.sqrt_le_sqrt hle)
    dsimp only [c]
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖β n‖ * (Real.sqrt (4 * π * ((n : ℝ) / (Q : ℝ))))⁻¹
        ≤ (C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) * (Real.sqrt (4 * π / (Q : ℝ)))⁻¹ :=
          mul_le_mul (hβ n hn) hsq_inv (by positivity) (by positivity)
      _ = _ := by ring
  have hsum_c : ∀ w : ℍ, HasSum (fun n : ℕ ↦
      c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * m n * (w : ℂ).im) : ℂ) *
        ee (-(m n : ℂ) * (w : ℂ))) (gstar (w : ℂ)) := fun w ↦ by
    refine (hA_part.2 w).congr_fun fun n ↦ ?_
    simp only [c, m, Nat.cast_add, Nat.cast_one]
  have hxi := (AdmissibleCompletion.nonhol_series_explicit hQ (by positivity) hA hc_bd hsum_c).2.2.1 τ
  have hxi_β : HasSum (fun n : ℕ ↦ conj (β (n + 1)) * ee ((m n : ℂ) * (τ : ℂ)))
      (xiHalf gstar (τ : ℂ)) := by
    refine hxi.congr_fun fun n ↦ ?_
    have hm_pos : 0 < m n := by dsimp only [m]; positivity
    have hsq4 : Real.sqrt (4 * π * m n) = 2 * Real.sqrt (π * m n) := by
      rw [show 4 * π * m n = 2 ^ 2 * (π * m n) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsq_ne : (Real.sqrt (π * m n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos Real.pi_pos hm_pos)).ne'
    have hcm_eq : c (n + 1) = -β (n + 1) * ((Real.sqrt (4 * π * m n) : ℝ) : ℂ)⁻¹ := rfl
    symm
    dsimp only
    rw [show (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) = m n from rfl, hcm_eq, hsq4]
    simp only [map_mul, map_neg, map_inv₀, Complex.conj_ofReal]
    push_cast
    field_simp [hsq_ne]
  refine ⟨hxi_β, ?_⟩
  have hconj_sum : HasSum (fun n : ℕ ↦ conj (β (n + 1) * ee ((m n : ℂ) * (-conj (τ : ℂ)))))
      (conj (gfrak (-conj (τ : ℂ)))) := by
    have hsumm : Summable (fun n : ℕ ↦ β (n + 1) * ee ((m n : ℂ) * (-conj (τ : ℂ)))) := by
      have hterm_norm : ∀ n : ℕ,
          ‖β (n + 1) * ee ((m n : ℂ) * (-conj (τ : ℂ)))‖ ≤
            C * ((1 + m n) ^ A * Real.exp (-2 * π * (τ : ℂ).im * m n)) := by
        intro n
        rw [norm_mul, se_norm_ee]
        have him : ((m n : ℂ) * (-conj (τ : ℂ))).im = m n * (τ : ℂ).im := by
          simp [Complex.mul_im]
        rw [him]
        have h1 := hβ (n + 1) (Nat.succ_pos n)
        have h2 : Real.exp (-2 * π * (m n * (τ : ℂ).im)) = Real.exp (-2 * π * (τ : ℂ).im * m n) := by
          congr 1; ring
        rw [h2]
        calc ‖β (n + 1)‖ * Real.exp (-2 * π * (τ : ℂ).im * m n)
            ≤ C * (1 + m n) ^ A * Real.exp (-2 * π * (τ : ℂ).im * m n) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = _ := by ring
      have hδ : 0 < 2 * π * (τ : ℂ).im := mul_pos (mul_pos two_pos Real.pi_pos) τ.im_pos
      exact Summable.of_norm_bounded
        ((poly_mul_exp_summable hQ hA hδ).mul_left C)
        (fun n ↦ by simpa [m, mul_assoc] using hterm_norm n)
    exact (hsumm.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).congr_fun fun n ↦ rfl
  have hconj_eq : (fun n : ℕ ↦ conj (β (n + 1) * ee ((m n : ℂ) * (-conj (τ : ℂ))))) =
      fun n : ℕ ↦ conj (β (n + 1)) * ee ((m n : ℂ) * (τ : ℂ)) := by
    funext n
    rw [map_mul]
    congr 1
    dsimp only [ee]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      starRingEnd_self_apply]
    ring
  rw [hconj_eq] at hconj_sum
  exact hxi_β.unique hconj_sum

/-! ### Row 7.7.27 (`p6:lem:radialgrowth`): Real weights, third equation of `p6:eq:wpoint`, refined `μ = 0` -/

/-- Real-weight slash `(g |_λ σ)(w) = (c w + d)^{-λ} g(σ • w)` (principal complex power). -/
noncomputable def slashReal (lam : ℝ) (g : ℍ → ℂ) (σ : SL(2, ℤ)) (w : ℍ) : ℂ :=
  ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) ^ (-(lam : ℂ)) * g (σ • w)

set_option maxHeartbeats 1200000 in
/-- **Row 7.7.27 (`p6:lem:radialgrowth`), full real-weight form.**
Generalises `radial_growth_of_principal_part` to arbitrary real weights `lam : ℝ`, drops the
redundant `hcop` hypothesis, includes all three equations of `p6:eq:wpoint`, and proves the
refined `μ = 0` expansion `E(τ_t) = (2πi/(kt))^λ (C(0) + O(e^{-2πε/(k²t)}))` and
`C(0) = 0 → E(τ_t) → 0`. -/
theorem radial_growth_of_principal_part_real (Efn : ℍ → ℂ) (lam : ℝ)
    {h₀ : ℤ} {k : ℕ} (hk : 0 < k)
    (σ : SL(2, ℤ)) (hσ0 : σ 0 0 = h₀) (hσ1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (C : ℚ → ℂ) (hE : ∀ ν ∈ E, ν ≤ 0)
    (ε y₀ M : ℝ) (hε : 0 < ε) (hy₀ : 0 < y₀) (hM : 0 < M)
    (hrem : ∀ (t : ℝ) (ht : 0 < t),
      let wt : ℍ := σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      y₀ ≤ (wt : ℂ).im →
        ‖slashReal lam Efn σ wt - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (wt : ℂ))‖ ≤
          M * Real.exp (-ε * (wt : ℂ).im)) :
    let μ : ℚ := maxPoleOrder E C
    -- All three equations of `p6:eq:wpoint`
    (∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      (wt : ℂ) = -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) ∧
      (k : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ)) ∧
      Efn τt = ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) * slashReal lam Efn σ wt) ∧
    -- Part (a): `μ > 0`
    (0 < μ →
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ c : ℝ, c < 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2 →
        ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
          Real.exp (c / t) ≤ ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖) ∧
    -- Part (b): `μ = 0` (refined expansion + O(t^{-λ}) + C(0) = 0 → E(τ_t) → 0)
    (μ = 0 →
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) /
            ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) -
            (if (0 : ℚ) ∈ E then C 0 else 0)‖ ≤
          M * Real.exp (-2 * π * ε / ((k : ℝ) ^ 2 * t))) ∧
      (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-lam)) ∧
      ((0 : ℚ) ∉ E ∨ C 0 = 0 →
        Tendsto (fun t : ℝ ↦ if ht : 0 < t then Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 0))) := by
  classical
  intro μ
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcop : Int.gcd h₀ k = 1 := by
    have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact σ.2
    rw [hσ0, hσ1] at hdet
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨σ 1 1, -σ 0 1, by linarith⟩
  have hwt12 : ∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      (wt : ℂ) = -((σ 1 1 : ℂ) / (k : ℂ)) + (((2 * π / ((k : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) ∧
      (k : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ)) := fun t ht ↦
    (radial_growth_of_principal_part (fun _ ↦ 0) 0 hk hcop σ hσ0 hσ1 ∅ 0 (by simp)
      ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ ↦ by
        simp only [slashHalfInt, mul_zero, Finset.sum_empty, sub_zero, norm_zero]
        positivity⟩).1 t ht
  have hden_ne : ∀ (t : ℝ) (ht : 0 < t), (2 * π * I) / ((k : ℂ) * (t : ℂ)) ≠ 0 := fun t ht ↦
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      I_ne_zero) (mul_ne_zero hkC (by exact_mod_cast ht.ne'))
  have hcpow_ne : ∀ (t : ℝ) (ht : 0 < t),
      ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) ≠ 0 := fun t ht ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (hden_ne t ht))
  have hcpow_norm : ∀ (t : ℝ) (ht : 0 < t),
      ‖((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ)‖ = (2 * π / ((k : ℝ) * t)) ^ lam := by
    intro t ht
    have hnorm : ‖(2 * π * I) / ((k : ℂ) * (t : ℂ))‖ = 2 * π / ((k : ℝ) * t) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [Complex.cpow_def_of_ne_zero (hden_ne t ht), Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re, hnorm,
      Real.rpow_def_of_pos (by positivity)]
  have hwt3 : ∀ (t : ℝ) (ht : 0 < t),
      let τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      let wt : ℍ := σ⁻¹ • τt
      Efn τt = ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) * slashReal lam Efn σ wt := by
    intro t ht τt wt
    have hact : σ • wt = τt := smul_inv_smul σ τt
    have hden : (σ 1 0 : ℂ) * (wt : ℂ) + (σ 1 1 : ℂ) = (2 * π * I) / ((k : ℂ) * (t : ℂ)) := by
      rw [hσ1]; exact (hwt12 t ht).2
    unfold slashReal
    rw [hact, hden, ← mul_assoc, ← Complex.cpow_add _ _ (hden_ne t ht), add_neg_cancel,
      Complex.cpow_zero, one_mul]
  have hwt_im : ∀ (t : ℝ) (ht : 0 < t),
      ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ).im = 2 * π / ((k : ℝ) ^ 2 * t) := by
    intro t ht
    rw [(hwt12 t ht).1]
    have hrat : ((σ 1 1 : ℂ) / (k : ℂ)).im = 0 := by
      rw [show (σ 1 1 : ℂ) / (k : ℂ) = (((σ 1 1 : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, hrat, neg_zero, zero_add]
  have hee_norm : ∀ (ν : ℚ) (t : ℝ) (ht : 0 < t),
      ‖ee ((ν : ℂ) * ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ))‖ =
        Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := fun ν t ht ↦ by
    rw [se_norm_ee]; congr 1
    have hνc : (ν : ℂ) = ((ν : ℝ) : ℂ) := by norm_cast
    rw [hνc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hwt_im t ht]
    ring
  have him_tend : Tendsto (fun t : ℝ ↦ 2 * π / ((k : ℝ) ^ 2 * t)) (𝓝[>] (0 : ℝ)) atTop := by
    have h2 : Tendsto (fun t : ℝ ↦ (2 * π / (k : ℝ) ^ 2) * t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    exact h2.congr fun t ↦ by ring
  refine ⟨fun t ht ↦ ⟨(hwt12 t ht).1, (hwt12 t ht).2, hwt3 t ht⟩, ?_, ?_⟩
  · -- Part (a): `μ > 0`
    intro hμ_pos
    letI : DecidablePred (fun ν : ℚ ↦ C ν ≠ 0) := Classical.decPred _
    have hmax_le : ∀ ν ∈ E, C ν ≠ 0 → -ν ≤ μ := fun ν hνE hCν ↦
      Finset.le_max' _ (-ν) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hνE, hCν⟩)))
    have hnegμ_mem : -μ ∈ E ∧ C (-μ) ≠ 0 := by
      have hmem : μ ∈ insert (0 : ℚ) ((E.filter (fun ν ↦ C ν ≠ 0)).image (fun ν ↦ -ν)) :=
        Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hmem with h0 | hS
      · linarith
      · obtain ⟨ν, hν, hνeq⟩ := Finset.mem_image.mp hS
        have hν_eq : ν = -μ := by linarith
        subst hν_eq; exact Finset.mem_filter.mp hν
    have hCμ_pos : 0 < ‖C (-μ)‖ := norm_pos_iff.mpr hnegμ_mem.2
    have hother_pos : ∀ ν ∈ E.erase (-μ), C ν ≠ 0 → 0 < (ν : ℝ) + (μ : ℝ) := by
      intro ν hν hCν
      have hlt : -ν < μ := lt_of_le_of_ne (hmax_le ν (Finset.mem_of_mem_erase hν) hCν)
        fun h ↦ Finset.ne_of_mem_erase hν (by linarith)
      have hltR : -(ν : ℝ) < (μ : ℝ) := by exact_mod_cast hlt
      linarith
    have hratio : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      let err : ℝ → ℝ := fun t ↦
        (∑ ν ∈ E.erase (-μ), (‖C ν‖ / ‖C (-μ)‖) *
            Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t))) +
        (M / ‖C (-μ)‖) *
          Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t)))
      have herr_tend : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsum_tend : Tendsto (fun t : ℝ ↦
            ∑ ν ∈ E.erase (-μ), (‖C ν‖ / ‖C (-μ)‖) *
              Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hterm : ∀ ν ∈ E.erase (-μ), Tendsto (fun t : ℝ ↦
              (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            intro ν hν
            by_cases hCν : C ν = 0
            · simp [hCν]
            · have hpos := hother_pos ν hν hCν
              have harg : Tendsto (fun t : ℝ ↦ -(2 * π * ((ν : ℝ) + (μ : ℝ))) *
                  (2 * π / ((k : ℝ) ^ 2 * t))) (𝓝[>] (0 : ℝ)) atBot :=
                Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) him_tend
              have hexp : Tendsto (fun t : ℝ ↦
                  Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
                  (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                convert Real.tendsto_exp_atBot.comp harg using 1
                ext t; simp only [Function.comp_apply]; congr 1; ring
              simpa using hexp.const_mul (‖C ν‖ / ‖C (-μ)‖)
          suffices ∀ T : Finset ℚ, (∀ ν ∈ T, Tendsto (fun t : ℝ ↦
              (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
              (𝓝[>] (0 : ℝ)) (𝓝 0)) →
              Tendsto (fun t : ℝ ↦ ∑ ν ∈ T, (‖C ν‖ / ‖C (-μ)‖) *
                Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)))
                (𝓝[>] (0 : ℝ)) (𝓝 0) from this _ hterm
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a s has ih =>
            intro hall
            have h1 := hall a (Finset.mem_insert_self a s)
            have h2 := ih fun ν hν ↦ hall ν (Finset.mem_insert_of_mem hν)
            simpa [Finset.sum_insert has] using h1.add h2
        have hrem_tend : Tendsto (fun t : ℝ ↦ (M / ‖C (-μ)‖) *
            Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t))))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hμR : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ_pos
          have harg := Tendsto.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (by positivity : 0 < ε + 2 * π * (μ : ℝ))) him_tend
          simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (M / ‖C (-μ)‖)
        have hadd := hsum_tend.add hrem_tend
        rw [add_zero] at hadd
        exact hadd.congr fun t ↦ by rfl
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tend
      have hy_ev := him_tend.eventually (eventually_ge_atTop y₀)
      filter_upwards [self_mem_nhdsWithin, hy_ev] with t (ht : 0 < t) hy
      rw [dite_eq_left ht]
      set τt : ℍ := radialTau ((h₀ : ℚ) / (k : ℚ)) ht
      set wt : ℍ := σ⁻¹ • τt
      have hbd := hrem t ht (by rw [hwt_im t ht]; exact hy)
      rw [hwt_im t ht] at hbd
      have hlead_norm : ‖C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ =
          ‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) := by
        rw [norm_mul, hee_norm (-μ) t ht]; push_cast; ring_nf
      have hlead_pos : 0 < ‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) :=
        mul_pos hCμ_pos (Real.exp_pos _)
      have hE_norm : ‖Efn τt‖ = ((2 * π / ((k : ℝ) * t)) ^ lam) * ‖slashReal lam Efn σ wt‖ := by
        rw [hwt3 t ht, norm_mul, hcpow_norm t ht]
      have hfac_pos : 0 < (2 * π / ((k : ℝ) * t)) ^ lam := Real.rpow_pos_of_pos (by positivity) lam
      have hdiv_eq : ‖Efn τt‖ / (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) *
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) - 1 =
          (‖slashReal lam Efn σ wt‖ -
              ‖C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖) /
            (‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) := by
        rw [hE_norm, hlead_norm]
        field_simp [hfac_pos.ne', hCμ_pos.ne', (Real.exp_pos _).ne']
      rw [hdiv_eq, Real.norm_eq_abs, abs_div, abs_of_pos hlead_pos]
      have htri : |‖slashReal lam Efn σ wt‖ - ‖C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖| ≤
          ‖slashReal lam Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ :=
        abs_norm_sub_norm_le _ _
      have hsplit : slashReal lam Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ)) =
          (slashReal lam Efn σ wt - ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (wt : ℂ))) +
            ∑ ν ∈ E.erase (-μ), C ν * ee ((ν : ℂ) * (wt : ℂ)) := by
        rw [← Finset.add_sum_erase E _ hnegμ_mem.1]; ring
      have hdiff_le : ‖slashReal lam Efn σ wt - C (-μ) * ee (((-μ : ℚ) : ℂ) * (wt : ℂ))‖ ≤
          M * Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) +
            ∑ ν ∈ E.erase (-μ), ‖C ν‖ * Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) := by
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add hbd ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
        rw [norm_mul, hee_norm ν t ht]
      refine (div_le_div_of_nonneg_right (htri.trans hdiff_le) hlead_pos.le).trans_eq ?_
      rw [add_div, Finset.sum_div, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hexp : Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) /
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) =
            Real.exp (-4 * π ^ 2 * ((ν : ℝ) + (μ : ℝ)) / ((k : ℝ) ^ 2 * t)) := by
          rw [← Real.exp_sub]; congr 1; ring
        calc ‖C ν‖ * Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) /
              (‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
            = (‖C ν‖ / ‖C (-μ)‖) * (Real.exp (-4 * π ^ 2 * (ν : ℝ) / ((k : ℝ) ^ 2 * t)) /
                Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) := by ring
          _ = _ := by rw [hexp]
      · have hexp : Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) /
            Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)) =
            Real.exp (-(ε + 2 * π * (μ : ℝ)) * (2 * π / ((k : ℝ) ^ 2 * t))) := by
          rw [← Real.exp_sub]; congr 1; ring
        calc M * Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) /
              (‖C (-μ)‖ * Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t)))
            = (M / ‖C (-μ)‖) * (Real.exp (-ε * (2 * π / ((k : ℝ) ^ 2 * t))) /
                Real.exp (4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t))) := by ring
          _ = _ := by rw [hexp]
    refine ⟨hratio, fun c hc ↦ ?_⟩
    set κ : ℝ := 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2
    have hδ : 0 < κ - c := sub_pos.mpr hc
    have hlow : Tendsto (fun t : ℝ ↦ (‖C (-μ)‖ / 2) * ((2 * π / ((k : ℝ) * t)) ^ lam) *
        Real.exp ((κ - c) / t)) (𝓝[>] (0 : ℝ)) atTop := by
      have hu : Tendsto (fun t : ℝ ↦ (2 * π / ((k : ℝ) * t))) (𝓝[>] (0 : ℝ)) atTop := by
        have := Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π / (k : ℝ))
          tendsto_inv_nhdsGT_zero
        exact this.congr fun t ↦ by ring
      have hcomp : Tendsto (fun x : ℝ ↦ x ^ lam * Real.exp (((κ - c) * (k : ℝ) / (2 * π)) * x))
          atTop atTop := by
        have hpos_a : 0 < (κ - c) * (k : ℝ) / (2 * π) := by positivity
        have h0 : Tendsto (fun x : ℝ ↦ x ^ (-lam) *
            Real.exp (-(((κ - c) * (k : ℝ) / (2 * π)) * x))) atTop (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-lam) _ hpos_a).congr
            fun x ↦ by congr 2; ring, ?_⟩
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
        refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply]
        rw [_root_.mul_inv_rev, Real.rpow_neg hx.le, inv_inv, ← Real.exp_neg, neg_neg, mul_comm]
      have h2 := (hcomp.comp hu).const_mul_atTop (half_pos hCμ_pos)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply]
      have harg : (κ - c) * (k : ℝ) / (2 * π) * (2 * π / ((k : ℝ) * t)) = (κ - c) / t := by
        field_simp [hkR.ne', Real.pi_ne_zero, ht.ne']
      rw [harg]; ring
    have hev1 := hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev2 := hlow.eventually (eventually_ge_atTop (1 : ℝ))
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ ht : 0 < t, Real.exp (c / t) ≤ ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t (ht : 0 < t) h1 h2 _
      rw [dite_eq_left ht] at h1
      have hκt : 4 * π ^ 2 * (μ : ℝ) / ((k : ℝ) ^ 2 * t) = κ / t := by dsimp only [κ]; ring
      rw [hκt] at h1
      have hden_pos : 0 < ‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp (κ / t) :=
        mul_pos (mul_pos hCμ_pos (Real.rpow_pos_of_pos (by positivity) lam)) (Real.exp_pos _)
      have hle1 : (1 / 2 : ℝ) * (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp (κ / t)) ≤
          ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ := by
        have := (lt_div_iff₀ hden_pos).mp h1; linarith
      have hexp_split : Real.exp (κ / t) = Real.exp ((κ - c) / t) * Real.exp (c / t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : Real.exp (c / t) ≤
          (1 / 2 : ℝ) * (‖C (-μ)‖ * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp (κ / t)) := by
        rw [hexp_split]
        calc Real.exp (c / t) = 1 * Real.exp (c / t) := (one_mul _).symm
          _ ≤ ((‖C (-μ)‖ / 2) * ((2 * π / ((k : ℝ) * t)) ^ lam) * Real.exp ((κ - c) / t)) *
                Real.exp (c / t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = _ := by ring
      exact hprod.trans hle1
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    exact ⟨t₀, ht₀, fun t ht hlt ↦ hsub ⟨ht, hlt⟩ ht⟩
  · -- Part (b): `μ = 0`
    intro hμ0
    have hP_const : ∀ w : ℍ,
        ∑ ν ∈ E, C ν * ee ((ν : ℂ) * (w : ℂ)) = if (0 : ℚ) ∈ E then C 0 else 0 := by
      intro w
      have hzero : ∀ ν ∈ E, ν ≠ 0 → C ν * ee ((ν : ℂ) * (w : ℂ)) = 0 := by
        intro ν hν hne
        have hlt : ν < 0 := lt_of_le_of_ne (hE ν hν) hne
        have hC0 : C ν = 0 := by
          by_contra hCne
          letI : DecidablePred (fun ν : ℚ ↦ C ν ≠ 0) := Classical.decPred _
          have hle : -ν ≤ μ := Finset.le_max' _ (-ν) (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hν, hCne⟩)))
          linarith
        rw [hC0, zero_mul]
      by_cases h0 : (0 : ℚ) ∈ E
      · rw [if_pos h0, ← Finset.add_sum_erase _ _ h0,
          Finset.sum_eq_zero fun ν hν ↦ hzero ν (Finset.mem_of_mem_erase hν) (Finset.ne_of_mem_erase hν),
          add_zero]
        simp [ee]
      · rw [if_neg h0]
        exact Finset.sum_eq_zero fun ν hν ↦ hzero ν hν (fun h ↦ h0 (h ▸ hν))
    let t₀ : ℝ := 2 * π / ((k : ℝ) ^ 2 * y₀)
    have ht₀_pos : 0 < t₀ := by positivity
    have href : ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) /
            ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) -
            (if (0 : ℚ) ∈ E then C 0 else 0)‖ ≤
          M * Real.exp (-2 * π * ε / ((k : ℝ) ^ 2 * t)) := by
      intro t ht hlt
      have hy : y₀ ≤ ((σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht : ℍ) : ℂ).im := by
        rw [hwt_im t ht]
        dsimp only [t₀] at hlt
        rw [lt_div_iff₀ (by positivity)] at hlt
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hdiv : Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) /
            ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ) =
          slashReal lam Efn σ (σ⁻¹ • radialTau ((h₀ : ℚ) / (k : ℚ)) ht) := by
        rw [hwt3 t ht, mul_div_cancel_left₀ _ (hcpow_ne t ht)]
      rw [hdiv, ← hP_const]
      have hb := hrem t ht hy
      rw [hwt_im t ht] at hb
      refine hb.trans_eq (by congr 2; ring)
    have hO : ∃ B t₁ : ℝ, 0 < t₁ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₁ →
        ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-lam) := by
      let c0 : ℂ := if (0 : ℚ) ∈ E then C 0 else 0
      refine ⟨(‖c0‖ + M) * (2 * π / (k : ℝ)) ^ lam, t₀, ht₀_pos, fun t ht hlt ↦ ?_⟩
      have h1 := href t ht hlt
      have hexp1 : Real.exp (-2 * π * ε / ((k : ℝ) ^ 2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (by positivity))
      have h2 : ‖Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) /
            ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ)‖ ≤ ‖c0‖ + M := by
        have htri := norm_le_norm_add_norm_sub'
          (Efn (radialTau ((h₀ : ℚ) / (k : ℚ)) ht) /
            ((2 * π * I) / ((k : ℂ) * (t : ℂ))) ^ (lam : ℂ)) c0
        have hM1 : M * Real.exp (-2 * π * ε / ((k : ℝ) ^ 2 * t)) ≤ M := by nlinarith
        linarith
      rw [norm_div, hcpow_norm t ht, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) lam)] at h2
      have hrpow_split : (2 * π / ((k : ℝ) * t)) ^ lam = (2 * π / (k : ℝ)) ^ lam * t ^ (-lam) := by
        rw [show 2 * π / ((k : ℝ) * t) = (2 * π / (k : ℝ)) * t⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht.le, Real.rpow_neg ht.le]
      rw [hrpow_split] at h2
      linarith
    refine ⟨⟨t₀, ht₀_pos, href⟩, hO, fun hC0 ↦ ?_⟩
    have hc0_eq : (if (0 : ℚ) ∈ E then C 0 else 0) = 0 := by
      rcases hC0 with hnot | hval
      · simp [hnot]
      · split_ifs <;> simp [hval]
    have hdom : Tendsto (fun t : ℝ ↦ M * ((2 * π / ((k : ℝ) * t)) ^ lam) *
        Real.exp (-2 * π * ε / ((k : ℝ) ^ 2 * t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu : Tendsto (fun t : ℝ ↦ 2 * π / ((k : ℝ) * t)) (𝓝[>] (0 : ℝ)) atTop := by
        have := Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π / (k : ℝ))
          tendsto_inv_nhdsGT_zero
        exact this.congr fun t ↦ by ring
      have hpos_a : 0 < ε / (k : ℝ) := div_pos hε hkR
      have hlim_x : Tendsto (fun x : ℝ ↦ x ^ lam * Real.exp (-(ε / (k : ℝ)) * x)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero lam (ε / (k : ℝ)) hpos_a
      have h2 := (hlim_x.comp hu).const_mul M
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply]
      have harg : -(ε / (k : ℝ)) * (2 * π / ((k : ℝ) * t)) = -2 * π * ε / ((k : ℝ) ^ 2 * t) := by
        field_simp [hkR.ne', ht.ne']
      rw [harg]; ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ⟨ht, hlt⟩
    rw [dite_eq_left ht]
    have h1 := href t ht hlt
    rw [hc0_eq, sub_zero, norm_div, hcpow_norm t ht,
      div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) lam)] at h1
    linarith

/-! ### Row 7.7.28 (`p6:prop:dilate`): `1/K_M`-support, `1`-periodicity, `F⁺/F⁻` splitting, principal-part transfer -/

/-- Helper: `HarmonicMaass.xiOperator (1 / 2)` agrees with `xiHalf` on `ℍ`. -/
private lemma xiOperator_half_eq_xiHalf (f : ℂ → ℂ) (τ : ℍ) :
    MockTheta.HarmonicMaass.xiOperator (1 / 2) f (τ : ℂ) = xiHalf f (τ : ℂ) := by
  unfold MockTheta.HarmonicMaass.xiOperator xiHalf
  rw [Real.sqrt_eq_rpow]

/-- Helper: uniqueness of Fourier coefficients of a `1`-periodic cusp-form series on `ℍ`. -/
private lemma hasSum_ee_nat_unique {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ τ ∈ MockTheta.HarmonicMaass.uhp, HasSum (fun n : ℕ ↦ a n * ee (((n + 1 : ℕ) : ℂ) * τ)) (f τ))
    (hb : ∀ τ ∈ MockTheta.HarmonicMaass.uhp, HasSum (fun n : ℕ ↦ b n * ee (((n + 1 : ℕ) : ℂ) * τ)) (f τ)) :
    a = b := by
  have hdiff : ∀ τ ∈ MockTheta.HarmonicMaass.uhp,
      HasSum (fun n : ℕ ↦ (a n - b n) * ee (((n + 1 : ℕ) : ℂ) * τ)) 0 := fun τ hτ ↦ by
    have h := (ha τ hτ).sub (hb τ hτ)
    rw [sub_self] at h
    exact h.congr_fun fun n ↦ sub_mul (a n) (b n) _
  have hI : (I : ℂ) ∈ MockTheta.HarmonicMaass.uhp := by simp [MockTheta.HarmonicMaass.uhp]
  have htend0 : Tendsto (fun n : ℕ ↦ (a n - b n) * ee (((n + 1 : ℕ) : ℂ) * I)) atTop (𝓝 0) :=
    (hdiff I hI).summable.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend0.eventually (Metric.ball_mem_nhds 0 one_pos))
  let B₀ : ℝ := 1 + ∑ n ∈ Finset.range N₀, ‖(a n - b n) * ee (((n + 1 : ℕ) : ℂ) * I)‖
  have hB₀_nn : 0 ≤ B₀ := by
    have : 0 ≤ ∑ n ∈ Finset.range N₀, ‖(a n - b n) * ee (((n + 1 : ℕ) : ℂ) * I)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hbd : ∀ n : ℕ, ‖a n - b n‖ * Real.exp (-2 * π * ((n + 1 : ℕ) : ℝ)) ≤ B₀ := fun n ↦ by
    have heeI : ‖ee (((n + 1 : ℕ) : ℂ) * I)‖ = Real.exp (-2 * π * ((n + 1 : ℕ) : ℝ)) := by
      rw [se_norm_ee]; congr 1
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero]
    rw [← heeI, ← norm_mul]
    by_cases hn : N₀ ≤ n
    · have h1 := hN₀ n hn
      rw [dist_zero_right] at h1
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, ‖(a m - b m) * ee (((m + 1 : ℕ) : ℂ) * I)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      let termN : ℕ → ℝ := fun m ↦ ‖(a m - b m) * ee (((m + 1 : ℕ) : ℂ) * I)‖
      have hle : termN n ≤ ∑ m ∈ Finset.range N₀, termN m :=
        Finset.single_le_sum (f := termN) (fun _ _ ↦ norm_nonneg _) hmem
      change termN n ≤ 1 + ∑ m ∈ Finset.range N₀, termN m
      linarith
  let d : ℕ → ℂ := fun n ↦ (a n - b n) * ((Real.exp (-2 * π * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  have hd_bd : ∀ n : ℕ, ‖d n‖ ≤ B₀ * (1 + ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (0 : ℝ) := fun n ↦ by
    rw [Real.rpow_zero, mul_one]
    dsimp only [d]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbd n
  have hd_sum : ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ ↦ d n * ee (((((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * ((y : ℂ) * I))) 0 := by
    intro y hy
    have hτ : (((y + 1 : ℝ) : ℂ) * I) ∈ MockTheta.HarmonicMaass.uhp := by
      simp [MockTheta.HarmonicMaass.uhp]; linarith
    refine (hdiff (((y + 1 : ℝ) : ℂ) * I) hτ).congr_fun fun n ↦ ?_
    dsimp only [d]
    rw [mul_assoc]; congr 1
    simp only [Nat.cast_one, div_one, Complex.ofReal_natCast, ee]
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hd0 := nonhol_series_vanish_coeffs (Q := 1) one_pos (K := B₀) (B := 0) hB₀_nn le_rfl hd_bd hd_sum
  funext n
  have hdn := hd0 n
  dsimp only [d] at hdn
  have hexp_ne : ((Real.exp (-2 * π * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdn).resolve_right hexp_ne)

/-- Helper: reindex a `ℕ`-indexed `HasSum` supported on `{k | Q ∣ (k + 1) * L}` by `k ↦ (k + 1) * L / Q - 1`. -/
private lemma reindex_hasSum_mul_div {Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    {g₁ g₂ : ℕ → ℂ} {s : ℂ}
    (hs : HasSum g₁ s)
    (hsupp : ∀ k : ℕ, g₁ k ≠ 0 → Q ∣ (k + 1) * L)
    (heq : ∀ n : ℕ, g₂ n = if L ∣ (n + 1) * Q then g₁ ((n + 1) * Q / L - 1) else 0) :
    HasSum g₂ s := by
  let supp₁ : Set ℕ := Function.support g₁
  let φ : supp₁ → ℕ := fun ⟨k, _⟩ ↦ (k + 1) * L / Q - 1
  have hpos_div : ∀ k : ℕ, Q ∣ (k + 1) * L → 1 ≤ (k + 1) * L / Q := fun k hd ↦ by
    obtain ⟨m, hm⟩ := hd
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hm; exact (Nat.mul_pos (Nat.succ_pos k) hL).ne' hm
    rw [hm, Nat.mul_div_cancel_left _ hQ]; exact hmpos
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
    apply Subtype.ext
    have hd₁ := hsupp k₁ hk₁
    have hd₂ := hsupp k₂ hk₂
    have hp₁ := hpos_div k₁ hd₁
    have hp₂ := hpos_div k₂ hd₂
    have h1 : (k₁ + 1) * L / Q = (k₂ + 1) * L / Q := by dsimp only [φ] at h; omega
    have h2 : (k₁ + 1) * L = (k₂ + 1) * L := by
      rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, h1]
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hL h2)
  have hcomp_eq : ∀ x : supp₁, g₂ (φ x) = g₁ x.1 := by
    rintro ⟨k, hk⟩
    have hd := hsupp k hk
    have hp := hpos_div k hd
    have hsucc : φ ⟨k, hk⟩ + 1 = (k + 1) * L / Q := Nat.sub_add_cancel hp
    have hmulQ : (φ ⟨k, hk⟩ + 1) * Q = (k + 1) * L := by rw [hsucc, Nat.div_mul_cancel hd]
    have hdvdL : L ∣ (φ ⟨k, hk⟩ + 1) * Q := ⟨k + 1, by rw [hmulQ, mul_comm]⟩
    rw [heq, ite_eq_left hdvdL, hmulQ, Nat.mul_div_cancel _ hL, Nat.add_sub_cancel]
  have hout : ∀ n : ℕ, n ∉ Set.range φ → g₂ n = 0 := by
    intro n hn
    by_contra hne
    rw [heq] at hne
    split_ifs at hne with hdvd
    · have hk_pos : 1 ≤ (n + 1) * Q / L := by
        obtain ⟨k, hk⟩ := hdvd
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
          rw [h, mul_zero] at hk; exact (Nat.mul_pos (Nat.succ_pos n) hQ).ne' hk
        rw [hk, Nat.mul_div_cancel_left _ hL]; exact hkpos
      set k := (n + 1) * Q / L - 1
      have hk1 : k + 1 = (n + 1) * Q / L := Nat.sub_add_cancel hk_pos
      apply hn
      refine ⟨⟨k, hne⟩, ?_⟩
      dsimp only [φ]
      rw [hk1, Nat.div_mul_cancel hdvd, Nat.mul_div_cancel _ hQ, Nat.add_sub_cancel]
    · exact hne rfl
  have hsum_sub : HasSum (fun x : supp₁ ↦ g₂ (φ x)) s :=
    ((hasSum_subtype_support).mpr hs).congr_fun fun x ↦ hcomp_eq x
  exact (hφ_inj.hasSum_iff hout).mp hsum_sub

set_option maxHeartbeats 1200000 in
/-- **Row 7.7.28 (`p6:prop:dilate`), full proposition.**
For any `M : TwentyFn` and positive multiple `L` of `M.levelK`, let
`hHatL(τ) = ĥ_M(L τ)`, `hML(τ) = h_M(L τ)`, `NML(τ) = N_M(L τ)`. Then:
(a) `N_M` is of type `(N)` with coefficients vanishing unless `Q ∣ n * K_M`; `h_M` and `N_M`
    have period `K_M`; consequently `h_{M,L}` and `N_{M,L}` have period `1`,
    `h_{M,L}(τ) = q^{Lγ}(M(q^L) - c_M)` with `Lγ ∈ ℤ`, and `N_{M,L}` has an integral-index
    type-(N) expansion over `n ≥ 1`;
(b) `ĥ_{M,L} ∈ H_{1/2}(Γ₁(L²))`;
(c) In the Fourier splitting `ĥ_{M,L} = F⁺ + F⁻` of `HarmonicMaass.HarmonicMaassForm.fourier`,
    `F⁺ = h_{M,L}` and `F⁻ = N_{M,L}` (both existentially and for every such Fourier coefficient
    sequence `b`), and `ξ_{1/2} ĥ_{M,L}(τ) = √L g_M(L τ) ≠ 0`;
(d) Cusp-slash identity `p6:eq:dilslash`, explicit principal-part transfer at every cusp `ϱ`,
    and non-constant principal part iff `ĥ_M` has a non-constant principal part at `σ'`. -/
theorem completion_dilate_mem_H_full (M : TwentyFn) {L : ℕ} (hLpos : 0 < L) (hKL : M.levelK ∣ L) :
    let hHatL : ℂ → ℂ := fun z ↦ completionC M ((L : ℂ) * z)
    let hML : ℂ → ℂ := fun z ↦ M.holoPart ((L : ℂ) * z)
    let NML : ℂ → ℂ := fun z ↦ nonholPart M ((L : ℂ) * z)
    -- (a) 1/K_M-support, K_M-periodicity, 1-periodicity, integral-index formulas
    ((∃ (Q : ℕ) (_ : 0 < Q) (c : ℕ → ℂ) (C A : ℝ),
        0 ≤ C ∧ 0 ≤ A ∧
        (∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C * (1 + (n : ℝ) / (Q : ℝ)) ^ A) ∧
        (∀ τ : ℍ, HasSum (fun n : ℕ ↦
          c (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
            (4 * π * (((n + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ : ℂ).im) : ℂ) *
            ee (-((((n + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τ : ℂ))) (nonholPart M (τ : ℂ))) ∧
        (∀ n : ℕ, 1 ≤ n → c n ≠ 0 → Q ∣ n * M.levelK)) ∧
      (∀ τ : ℍ, M.holoPart ((τ : ℂ) + (M.levelK : ℂ)) = M.holoPart (τ : ℂ) ∧
        nonholPart M ((τ : ℂ) + (M.levelK : ℂ)) = nonholPart M (τ : ℂ)) ∧
      (∀ τ : ℍ, hML ((τ : ℂ) + 1) = hML (τ : ℂ) ∧ NML ((τ : ℂ) + 1) = NML (τ : ℂ)) ∧
      (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
      (∀ τ : ℍ, hML (τ : ℂ) = normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift τ) ∧
      (∃ cL : ℕ → ℂ, ∀ τ : ℍ, HasSum (fun n : ℕ ↦
        cL (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * (τ : ℂ).im) : ℂ) *
          ee (-(((n + 1 : ℕ) : ℂ)) * (τ : ℂ))) (NML (τ : ℂ)))) ∧
    -- (b) Membership in H_{1/2}(Γ₁(L²))
    hHatL ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    -- (c) Fourier splitting F⁺ = h_{M,L}, F⁻ = N_{M,L}, and shadow formula
    ((∃ b : ℕ → ℂ,
        (∀ τ ∈ MockTheta.HarmonicMaass.uhp,
          HasSum (fun n : ℕ ↦ b n * ee (((n + 1 : ℕ) : ℂ) * τ))
            (MockTheta.HarmonicMaass.xiOperator (1 / 2) hHatL τ)) ∧
        (let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
          -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) : ℝ) *
            (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            ee (-(((n + 1 : ℕ) : ℂ)) * τ)
         ∀ τ ∈ MockTheta.HarmonicMaass.uhp, hHatL τ - Fm τ = hML τ ∧ Fm τ = NML τ)) ∧
      (∀ b : ℕ → ℂ,
        (∀ τ ∈ MockTheta.HarmonicMaass.uhp,
          HasSum (fun n : ℕ ↦ b n * ee (((n + 1 : ℕ) : ℂ) * τ))
            (MockTheta.HarmonicMaass.xiOperator (1 / 2) hHatL τ)) →
        let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
          -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) : ℝ) *
            (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            ee (-(((n + 1 : ℕ) : ℂ)) * τ)
        ∀ τ ∈ MockTheta.HarmonicMaass.uhp, hHatL τ - Fm τ = hML τ ∧ Fm τ = NML τ) ∧
      (∀ τ : ℍ, xiHalf hHatL (τ : ℂ) = (Real.sqrt L : ℂ) * shadowFn M ((L : ℂ) * (τ : ℂ))) ∧
      (∃ τ : ℍ, xiHalf hHatL (τ : ℂ) ≠ 0)) ∧
    -- (d) Cusp slash & principal-part transfer
    (∀ ϱ : SL(2, ℤ), ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      (∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * slashHalf u σ' (affineUHP g D' b'' hg hD' w)) ∧
      (∀ (E : Finset ℚ) (p : ℚ → ℂ),
        HasFinitePrincipalPartAt (completion M) σ' E p →
        let E' : Finset ℚ := E.image (fun ν ↦ ν * (g : ℚ) / (D' : ℚ))
        let p' : ℚ → ℂ := fun μ ↦
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * p (μ * (D' : ℚ) / (g : ℚ)) *
            ee (((μ * (D' : ℚ) / (g : ℚ) : ℚ) : ℂ) * ((b'' : ℂ) / (D' : ℂ)))
        HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hLpos τ)) ϱ E' p' ∧
        ((∃ μ ∈ E', μ < 0 ∧ p' μ ≠ 0) ↔ (∃ ν ∈ E, ν < 0 ∧ p ν ≠ 0)))) := by
  intro hHatL hML NML
  have hbase := completion_dilate_mem_H M hLpos hKL
  have hKpos : 0 < M.levelK := by cases M <;> decide
  have h4K : 4 ∣ M.levelK := by cases M <;> decide
  -- K_M-periodicity of h_M
  obtain ⟨zK, hzK⟩ := dm_gamma M (dvd_refl M.levelK)
  have hh_perK : ∀ τ : ℍ, M.holoPart ((τ : ℂ) + (M.levelK : ℂ)) = M.holoPart (τ : ℂ) := by
    intro τ
    unfold TwentyFn.holoPart
    have heeK : ee ((τ : ℂ) + (M.levelK : ℂ)) = ee (τ : ℂ) := by
      rw [se_ee_add]
      have h1 : ee (M.levelK : ℂ) = 1 := by
        rw [ee, mul_comm]; exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (M.levelK : ℤ)
      rw [h1, mul_one]
    have hγK : ee ((M.gammaExp : ℂ) * ((τ : ℂ) + (M.levelK : ℂ))) =
        ee ((M.gammaExp : ℂ) * (τ : ℂ)) := by
      rw [mul_add, se_ee_add]
      have hmul : (M.gammaExp : ℂ) * (M.levelK : ℂ) = (zK : ℂ) := by
        have h1 : (M.levelK : ℂ) * (M.gammaExp : ℂ) = (zK : ℂ) := by exact_mod_cast hzK
        rw [mul_comm, h1]
      rw [hmul]
      have h1 : ee (zK : ℂ) = 1 := by
        rw [ee, mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I zK
      rw [h1, mul_one]
    rw [heeK, hγK]
  -- K_M-periodicity of ĥ_M (using T^{K_M} ∈ Γ(K_M))
  have hcomp_perK : ∀ τ : ℍ, completionC M ((τ : ℂ) + (M.levelK : ℂ)) = completionC M (τ : ℂ) := by
    intro τ
    let TK : SL(2, ℤ) :=
      ⟨!![1, (M.levelK : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    have hTK_mem : TK ∈ CongruenceSubgroup.Gamma M.levelK := by
      rw [CongruenceSubgroup.Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [TK]
    have hnu1 : nuTheta TK = 1 := by
      have h10 : TK 1 0 = 0 := rfl
      have h11 : TK 1 1 = 1 := rfl
      unfold nuTheta
      rw [h10, h11]
      simp [MockTheta.FifthOrderVector.Theta.extJacobiSym, MockTheta.FifthOrderVector.Theta.epsD]
    have hlaw := (completion_level M).2.2.1 TK hTK_mem τ
    have h10 : TK 1 0 = 0 := rfl
    have h11 : TK 1 1 = 1 := rfl
    have hsq1 : sqrtBranch ((TK 1 0 : ℂ) * (τ : ℂ) + (TK 1 1 : ℂ)) = 1 := by
      rw [h10, h11]; simp [sqrtBranch]
    rw [hnu1, hsq1, one_mul, one_mul] at hlaw
    have hact : ((TK • τ : ℍ) : ℂ) = (τ : ℂ) + (M.levelK : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : TK 0 0 = 1 := rfl
      have h01 : TK 0 1 = (M.levelK : ℤ) := rfl
      simp [h00, h01, h10, h11]
    have hτK : 0 < ((τ : ℂ) + (M.levelK : ℂ)).im := by simpa using τ.im_pos
    have hsub : (⟨(τ : ℂ) + (M.levelK : ℂ), hτK⟩ : ℍ) = TK • τ := UpperHalfPlane.ext hact.symm
    unfold completionC
    simp only [hτK, τ.coe_im_pos, ↓reduceDIte, hsub, hlaw]
  -- K_M-periodicity of N_M
  have hN_perK : ∀ τ : ℍ, nonholPart M ((τ : ℂ) + (M.levelK : ℂ)) = nonholPart M (τ : ℂ) := fun τ ↦ by
    unfold nonholPart
    rw [hcomp_perK τ, hh_perK τ]
  -- 1/K_M-support of N_M from `nonholPart_typeN` and `nonhol_series_explicit`
  obtain ⟨Q, hQ, c, C, A, hC, hA, hc, hN_sum⟩ := nonholPart_typeN M
  have hQ_dvd : ∀ n : ℕ, 1 ≤ n → c n ≠ 0 → Q ∣ n * M.levelK := by
    intro n hn hcn
    let cdiff : ℕ → ℂ := fun k ↦
      c k * (ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) - 1)
    have hcdiff_bd : ∀ k : ℕ, 1 ≤ k → ‖cdiff k‖ ≤ (2 * C) * (1 + (k : ℝ) / (Q : ℝ)) ^ A := by
      intro k hk
      dsimp only [cdiff]
      have hee1 : ‖ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ))‖ = 1 := by
        rw [se_norm_ee]
        have him : (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)).im = 0 := by
          simp [Complex.mul_im]
        rw [him]; simp
      have htri : ‖ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) - 1‖ ≤ 2 := by
        calc ‖ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) - 1‖
            ≤ ‖ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hee1, norm_one]; norm_num
      rw [norm_mul]
      calc ‖c k‖ * ‖ee (-(((k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) - 1‖
          ≤ (C * (1 + (k : ℝ) / (Q : ℝ)) ^ A) * 2 :=
            mul_le_mul (hc k hk) htri (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hcdiff_sum : ∀ τ : ℍ, HasSum (fun k : ℕ ↦
        cdiff (k + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
          (4 * π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) * (τ : ℂ).im) : ℂ) *
          ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τ : ℂ))) (0 : ℂ) := by
      intro τ
      have hτK : 0 < ((τ : ℂ) + (M.levelK : ℂ)).im := by simpa using τ.im_pos
      let τK : ℍ := ⟨(τ : ℂ) + (M.levelK : ℂ), hτK⟩
      have h1 := hN_sum τK
      have h2 := hN_sum τ
      have hsub := h1.sub h2
      have hval : nonholPart M (τK : ℂ) - nonholPart M (τ : ℂ) = 0 := by
        change nonholPart M ((τ : ℂ) + (M.levelK : ℂ)) - nonholPart M (τ : ℂ) = 0
        rw [hN_perK τ, sub_self]
      rw [hval] at hsub
      refine hsub.congr_fun fun k ↦ ?_
      have him : (τK : ℂ).im = (τ : ℂ).im := by simp [τK]
      have hee_shift : ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τK : ℂ)) =
          ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) *
            ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
        change ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((τ : ℂ) + (M.levelK : ℂ))) = _
        rw [mul_add, se_ee_add, mul_comm]
      dsimp only [cdiff]
      rw [him, hee_shift]
      ring
    have hvan := (AdmissibleCompletion.nonhol_series_explicit (N := fun _ ↦ (0 : ℂ)) hQ
      (by positivity : 0 ≤ 2 * C) hA hcdiff_bd hcdiff_sum).2.2.2.2.1
    have hcdiff0 : cdiff n = 0 := (hvan.mp fun τ ↦ by
      have h0 : xiHalf (fun _ : ℂ ↦ (0 : ℂ)) (τ : ℂ) = 0 := by
        simp [xiHalf, MockTheta.LerchSums.wirtingerUBar]
      exact h0).2 n hn
    have hee_eq1 : ee (-(((n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcdiff0).resolve_left hcn)
    -- `ee (- (n * K / Q)) = 1 → ∃ m : ℤ, -(n * K / Q : ℝ) = m`
    unfold ee at hee_eq1
    rw [Complex.exp_eq_one_iff] at hee_eq1
    obtain ⟨m, hm⟩ := hee_eq1
    have h2pi_ne : (2 : ℂ) * π * I ≠ 0 := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
    have hrat : -(((n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ) = (m : ℂ) := by
      have : (2 * π * I) * (-(((n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) =
          (2 * π * I) * (m : ℂ) := by
        calc (2 * π * I) * (-(((n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ))
            = 2 * π * I * (-(((n : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (M.levelK : ℂ)) := rfl
          _ = (m : ℂ) * (2 * π * I) := hm
          _ = (2 * π * I) * (m : ℂ) := by ring
      exact mul_left_cancel₀ h2pi_ne this
    have hreal : -((n : ℝ) / (Q : ℝ)) * (M.levelK : ℝ) = (m : ℝ) := by
      have hre := congrArg Complex.re hrat
      simpa using hre
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hintR : -((n * M.levelK : ℕ) : ℝ) = ((m * (Q : ℤ)) : ℝ) := by
      have := congrArg (· * (Q : ℝ)) hreal
      field_simp [hQr] at this
      push_cast; linarith
    have hintZ : -((n * M.levelK : ℕ) : ℤ) = m * (Q : ℤ) := by exact_mod_cast hintR
    have hdvdZ : (Q : ℤ) ∣ ((n * M.levelK : ℕ) : ℤ) := ⟨-m, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hdvdZ
  -- 1-periodicity of `hML` and `NML`
  have hKL_copy := hKL
  obtain ⟨rL, hrL⟩ := hKL_copy
  have h1per : ∀ τ : ℍ, hML ((τ : ℂ) + 1) = hML (τ : ℂ) ∧ NML ((τ : ℂ) + 1) = NML (τ : ℂ) := by
    intro τ
    have hshift : ∀ k : ℕ, ∀ w : ℍ,
        M.holoPart ((w : ℂ) + (k : ℂ) * (M.levelK : ℂ)) = M.holoPart (w : ℂ) ∧
        nonholPart M ((w : ℂ) + (k : ℂ) * (M.levelK : ℂ)) = nonholPart M (w : ℂ) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        have hw1 : 0 < ((w : ℂ) + (k : ℂ) * (M.levelK : ℂ)).im := by simpa using w.im_pos
        let w1 : ℍ := ⟨(w : ℂ) + (k : ℂ) * (M.levelK : ℂ), hw1⟩
        have heq : (w : ℂ) + ((k + 1 : ℕ) : ℂ) * (M.levelK : ℂ) = (w1 : ℂ) + (M.levelK : ℂ) := by
          dsimp only [w1]; push_cast; ring
        rw [heq, hh_perK w1, hN_perK w1]
        exact ih w
    have hLτ : 0 < ((L : ℂ) * (τ : ℂ)).im := by
      rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos (Nat.cast_pos.mpr hLpos) τ.im_pos
    let w : ℍ := ⟨(L : ℂ) * (τ : ℂ), hLτ⟩
    have harg : (L : ℂ) * ((τ : ℂ) + 1) = (w : ℂ) + (rL : ℂ) * (M.levelK : ℂ) := by
      dsimp only [w]; rw [hrL]; push_cast; ring
    dsimp only [hML, NML]
    rw [harg]
    exact hshift rL w
  -- Formula `hML τ = normalisedH M.series (L * γ) L c_M τ`
  have hhML_eq : ∀ τ : ℍ,
      hML (τ : ℂ) = normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift τ := fun τ ↦ by
    dsimp only [hML]
    unfold TwentyFn.holoPart normalisedH
    congr 1
    congr 1; push_cast; ring
  -- Integral-index expansion of `NML`
  let cL : ℕ → ℂ := fun m ↦ if L ∣ m * Q then c (m * Q / L) else 0
  have hcL_bd : ∀ m : ℕ, 1 ≤ m → ‖cL m‖ ≤ C * (1 + (m : ℝ) / (1 : ℕ)) ^ A := by
    intro m hm
    dsimp only [cL]
    split_ifs with hdvd
    · have hk_pos : 1 ≤ m * Q / L := by
        obtain ⟨k, hk⟩ := hdvd
        have hmQ : 0 < m * Q := Nat.mul_pos hm hQ
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hk; exact hmQ.ne' hk
        rw [hk, Nat.mul_div_cancel_left _ hLpos]; exact hkpos
      have hk_eq : ((m * Q / L : ℕ) : ℝ) / (Q : ℝ) = (m : ℝ) / (L : ℝ) := by
        have h1 : (m * Q / L) * L = m * Q := Nat.div_mul_cancel hdvd
        have h1R : ((m * Q / L : ℕ) : ℝ) * (L : ℝ) = (m : ℝ) * (Q : ℝ) := by exact_mod_cast h1
        have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
        have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
        field_simp [hQr, hLr]; linarith
      have h1 := hc (m * Q / L) hk_pos
      rw [hk_eq] at h1
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
      have hdiv_le : (m : ℝ) / (L : ℝ) ≤ (m : ℝ) / (1 : ℕ) := by
        rw [Nat.cast_one, div_one]; exact div_le_self (by positivity) hLge1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hA) hC)
    · simp; positivity
  have hNML_sum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦
      cL (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * (τ : ℂ).im) : ℂ) *
        ee (-(((n + 1 : ℕ) : ℂ)) * (τ : ℂ))) (NML (τ : ℂ)) := by
    intro τ
    have hLτ : 0 < ((L : ℂ) * (τ : ℂ)).im := by
      rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos (Nat.cast_pos.mpr hLpos) τ.im_pos
    let Lτ : ℍ := ⟨(L : ℂ) * (τ : ℂ), hLτ⟩
    have hbase_sum := hN_sum Lτ
    have hLτ_im : (Lτ : ℂ).im = (L : ℝ) * (τ : ℂ).im := by
      dsimp only [Lτ]
      rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    let g₁ : ℕ → ℂ := fun k ↦
      c (k + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
        (4 * π * (((k + 1 : ℕ) : ℝ) / (Q : ℝ)) * (Lτ : ℂ).im) : ℂ) *
        ee (-((((k + 1 : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (Lτ : ℂ))
    let g₂ : ℕ → ℂ := fun n ↦
      cL (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * (τ : ℂ).im) : ℂ) *
        ee (-(((n + 1 : ℕ) : ℂ)) * (τ : ℂ))
    have hsupp : ∀ k : ℕ, g₁ k ≠ 0 → Q ∣ (k + 1) * L := fun k hk ↦ by
      have hck : c (k + 1) ≠ 0 := by
        intro h0; apply hk; dsimp only [g₁]; rw [h0, zero_mul, zero_mul]
      exact dvd_trans (hQ_dvd (k + 1) (Nat.succ_pos k) hck) (mul_dvd_mul_left (k + 1) hKL)
    have heq_f : ∀ n : ℕ, g₂ n = if L ∣ (n + 1) * Q then g₁ ((n + 1) * Q / L - 1) else 0 := by
      intro n
      dsimp only [g₂, cL]
      split_ifs with hdvd
      · have hk_pos : 1 ≤ (n + 1) * Q / L := by
          obtain ⟨k, hk⟩ := hdvd
          have h0 : 0 < (n + 1) * Q := Nat.mul_pos (Nat.succ_pos n) hQ
          have hkpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
            rw [h, mul_zero] at hk; exact h0.ne' hk
          rw [hk, Nat.mul_div_cancel_left _ hLpos]; exact hkpos
        have hk1 : (n + 1) * Q / L - 1 + 1 = (n + 1) * Q / L := Nat.sub_add_cancel hk_pos
        have hrat : ((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ)) * (L : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          have h1 : ((n + 1) * Q / L) * L = (n + 1) * Q := Nat.div_mul_cancel hdvd
          have h1R : (((n + 1) * Q / L : ℕ) : ℝ) * (L : ℝ) = ((n + 1 : ℕ) : ℝ) * (Q : ℝ) := by
            exact_mod_cast h1
          have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
          field_simp [hQr]; linarith
        dsimp only [g₁]
        rw [hk1, hLτ_im]
        have harg1 : 4 * π * ((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ)) * ((L : ℝ) * (τ : ℂ).im) =
            4 * π * ((n + 1 : ℕ) : ℝ) * (τ : ℂ).im := by
          rw [← mul_assoc (4 * π * _), mul_assoc (4 * π), hrat]
        have harg2 : -(((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((L : ℂ) * (τ : ℂ)) =
            -(((n + 1 : ℕ) : ℂ)) * (τ : ℂ) := by
          have hratC : (((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (L : ℂ) =
              ((n + 1 : ℕ) : ℂ) := by exact_mod_cast hrat
          calc -(((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((L : ℂ) * (τ : ℂ))
              = -((((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * (L : ℂ)) * (τ : ℂ) := by ring
            _ = -(((n + 1 : ℕ) : ℂ)) * (τ : ℂ) := by rw [hratC]
        change _ = c ((n + 1) * Q / L) * (MockTheta.HarmonicMaass.incGamma (1 / 2) _ : ℂ) *
          ee (-(((((n + 1) * Q / L : ℕ) : ℝ) / (Q : ℝ) : ℝ) : ℂ) * ((L : ℂ) * (τ : ℂ)))
        rw [harg1, harg2]
      · simp
    exact reindex_hasSum_mul_div hQ hLpos hbase_sum hsupp heq_f
  -- Part (c): Fourier splitting `F⁺ = hML`, `F⁻ = NML`
  let b₀ : ℕ → ℂ := fun n ↦ -2 * conj (cL (n + 1)) * (Real.sqrt (π * ((n + 1 : ℕ) : ℝ)) : ℂ)
  have hNML_sum_Q1 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦
      cL (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2)
        (4 * π * (((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (τ : ℂ).im) : ℂ) *
        ee (-((((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ))) (NML (τ : ℂ)) := fun τ ↦ by
    refine (hNML_sum τ).congr_fun fun n ↦ ?_
    simp
  have hxi_NML := (AdmissibleCompletion.nonhol_series_explicit one_pos hC hA hcL_bd hNML_sum_Q1).2.2.1
  have hhML_holo : DifferentiableOn ℂ hML {z : ℂ | 0 < z.im} := by
    have hH := (shadow_explicit M).1
    have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ (L : ℂ) * z) {z : ℂ | 0 < z.im} :=
      (differentiable_const _).mul differentiable_id |>.differentiableOn
    refine hH.comp hmul fun z hz ↦ ?_
    change 0 < ((L : ℂ) * z).im
    rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hLpos) hz
  have hHatL_split : ∀ z : ℂ, hHatL z = hML z + NML z := fun z ↦ by
    dsimp only [hHatL, hML, NML]; unfold nonholPart; ring
  have hb₀_sum : ∀ τ ∈ MockTheta.HarmonicMaass.uhp,
      HasSum (fun n : ℕ ↦ b₀ n * ee (((n + 1 : ℕ) : ℂ) * τ))
        (MockTheta.HarmonicMaass.xiOperator (1 / 2) hHatL τ) := by
    intro τ hτ
    let w : ℍ := ⟨τ, hτ⟩
    rw [xiOperator_half_eq_xiHalf hHatL w]
    have hxi_eq : xiHalf hHatL (w : ℂ) = xiHalf NML (w : ℂ) := by
      have h1 := (AdmissibleCompletion.nonhol_series_explicit one_pos hC hA hcL_bd hNML_sum_Q1)
      -- Use `wirtingerUBar` linearity directly
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hh_at : DifferentiableAt ℂ hML τ := hhML_holo.differentiableAt (hopen.mem_nhds hτ)
      have hN_at : DifferentiableAt ℝ NML τ := by
        have hN_sm := (AdmissibleCompletion.nonhol_series.2.1 NML
          ⟨1, one_pos, cL, C, A, hC, hA, hcL_bd, hNML_sum_Q1⟩).1
        exact (hN_sm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hτ)
      have hfd : HasFDerivAt hHatL (fderiv ℝ hML τ + fderiv ℝ NML τ) τ := by
        have h1' : HasFDerivAt (fun z ↦ hML z + NML z) (fderiv ℝ hML τ + fderiv ℝ NML τ) τ :=
          (hh_at.restrictScalars ℝ).hasFDerivAt.add hN_at.hasFDerivAt
        exact h1'.congr_of_eventuallyEq (Eventually.of_forall hHatL_split)
      have hh0 := MockTheta.LerchSums.wirtingerUBar_eq_zero_of_differentiableAt hh_at
      unfold xiHalf MockTheta.LerchSums.wirtingerUBar at hh0 ⊢
      dsimp only [w]
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.add_apply]
      congr 2; linear_combination hh0
    rw [hxi_eq]
    refine (hxi_NML w).congr_fun fun n ↦ ?_
    dsimp only [b₀, w]; simp
  have hFm_eq_NML : ∀ (b : ℕ → ℂ),
      (∀ τ ∈ MockTheta.HarmonicMaass.uhp,
        HasSum (fun n : ℕ ↦ b n * ee (((n + 1 : ℕ) : ℂ) * τ))
          (MockTheta.HarmonicMaass.xiOperator (1 / 2) hHatL τ)) →
      let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
        -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) : ℝ) *
          (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
          ee (-(((n + 1 : ℕ) : ℂ)) * τ)
      ∀ τ ∈ MockTheta.HarmonicMaass.uhp, hHatL τ - Fm τ = hML τ ∧ Fm τ = NML τ := by
    intro b hb Fm τ hτ
    have hbb₀ : b = b₀ := hasSum_ee_nat_unique hb hb₀_sum
    have hFm_val : Fm τ = NML τ := by
      have hterm : ∀ n : ℕ,
          -(conj (b n)) * ((4 * π * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) : ℝ) *
            (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            ee (-(((n + 1 : ℕ) : ℂ)) * τ) =
          cL (n + 1) * (MockTheta.HarmonicMaass.incGamma (1 / 2) (4 * π * ((n + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            ee (-(((n + 1 : ℕ) : ℂ)) * τ) := by
        intro n
        rw [hbb₀]
        dsimp only [b₀]
        have hpos : (0 : ℝ) < π * ((n + 1 : ℕ) : ℝ) := by positivity
        have hrp : (4 * π * ((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
            (2 * Real.sqrt (π * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
            show 4 * π * ((n + 1 : ℕ) : ℝ) = 2 ^ 2 * (π * ((n + 1 : ℕ) : ℝ)) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have hsq_ne : (Real.sqrt (π * ((n + 1 : ℕ) : ℝ)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
        rw [hrp]
        simp only [map_mul, map_neg, map_ofNat, starRingEnd_self_apply, Complex.conj_ofReal]
        push_cast
        field_simp [hsq_ne]
      dsimp only [Fm]
      rw [tsum_congr hterm]
      exact (hNML_sum ⟨τ, hτ⟩).tsum_eq
    refine ⟨?_, hFm_val⟩
    rw [hFm_val, hHatL_split τ]; ring
  -- Part (d): principal-part transfer
  have hpart_d : ∀ ϱ : SL(2, ℤ), ∃ (σ' : SL(2, ℤ)) (g D' : ℕ) (b'' : ℤ) (hg : 0 < g) (hD' : 0 < D'),
      g * D' = L ∧
      (∀ (u : ℍ → ℂ) (w : ℍ),
        slashHalf (fun τ ↦ u (scaleUHP L hLpos τ)) ϱ w =
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * slashHalf u σ' (affineUHP g D' b'' hg hD' w)) ∧
      (∀ (E : Finset ℚ) (p : ℚ → ℂ),
        HasFinitePrincipalPartAt (completion M) σ' E p →
        let E' : Finset ℚ := E.image (fun ν ↦ ν * (g : ℚ) / (D' : ℚ))
        let p' : ℚ → ℂ := fun μ ↦
          ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * p (μ * (D' : ℚ) / (g : ℚ)) *
            ee (((μ * (D' : ℚ) / (g : ℚ) : ℚ) : ℂ) * ((b'' : ℂ) / (D' : ℂ)))
        HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hLpos τ)) ϱ E' p' ∧
        ((∃ μ ∈ E', μ < 0 ∧ p' μ ≠ 0) ↔ (∃ ν ∈ E, ν < 0 ∧ p ν ≠ 0))) := by
    intro ϱ
    obtain ⟨σ', g, D', b'', hg, hD', hgD', hslash⟩ := hbase.2.2.2.2 ϱ
    refine ⟨σ', g, D', b'', hg, hD', hgD', hslash, fun E p hpp ↦ ?_⟩
    obtain ⟨hE, ε, y₀, C₀, hε, hy₀, hC₀, hbd⟩ := hpp
    have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
    have hD'Q : (0 : ℚ) < (D' : ℚ) := Nat.cast_pos.mpr hD'
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
    have hD'R : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'
    have hinj : Function.Injective (fun ν : ℚ ↦ ν * (g : ℚ) / (D' : ℚ)) := fun ν₁ ν₂ h ↦ by
      have h1 : ν₁ * ((g : ℚ) / (D' : ℚ)) = ν₂ * ((g : ℚ) / (D' : ℚ)) := by
        simpa [mul_div_assoc] using h
      exact mul_right_cancel₀ (div_pos hgQ hD'Q).ne' h1
    have hinv : ∀ ν : ℚ, (ν * (g : ℚ) / (D' : ℚ)) * (D' : ℚ) / (g : ℚ) = ν := fun ν ↦ by
      field_simp [hgQ.ne', hD'Q.ne']
    let E' : Finset ℚ := E.image (fun ν ↦ ν * (g : ℚ) / (D' : ℚ))
    let p' : ℚ → ℂ := fun μ ↦
      ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * p (μ * (D' : ℚ) / (g : ℚ)) *
        ee (((μ * (D' : ℚ) / (g : ℚ) : ℚ) : ℂ) * ((b'' : ℂ) / (D' : ℂ)))
    have hpp' : HasFinitePrincipalPartAt (fun τ ↦ completion M (scaleUHP L hLpos τ)) ϱ E' p' := by
      refine ⟨?_, ε * ((g : ℝ) / (D' : ℝ)), y₀ * ((D' : ℝ) / (g : ℝ)),
        C₀ * (Real.sqrt D')⁻¹, by positivity, by positivity, by positivity, fun w hw ↦ ?_⟩
      · intro μ hμ
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hE ν hν) hgQ.le) hD'Q.le
      · let w' : ℍ := affineUHP g D' b'' hg hD' w
        have hw'_im : (w' : ℂ).im = ((g : ℝ) / (D' : ℝ)) * (w : ℂ).im := by
          dsimp only [w', affineUHP]
          rw [← Complex.ofReal_natCast D', Complex.div_ofReal_im]
          simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
            zero_mul, add_zero, Complex.intCast_im]
          ring
        have hw'_ge : y₀ ≤ (w' : ℂ).im := by
          rw [hw'_im]
          have := mul_le_mul_of_nonneg_left hw (div_pos hgR hD'R).le
          calc y₀ = ((g : ℝ) / (D' : ℝ)) * (y₀ * ((D' : ℝ) / (g : ℝ))) := by
                field_simp [hgR.ne', hD'R.ne']
            _ ≤ ((g : ℝ) / (D' : ℝ)) * (w : ℂ).im := this
        have hsum_eq : ∑ μ ∈ E', p' μ * ee ((μ : ℂ) * (w : ℂ)) =
            ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w' : ℂ)) := by
          dsimp only [E']
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          dsimp only [p']
          rw [hinv ν, mul_assoc, mul_assoc]
          congr 1; congr 1
          rw [← se_ee_add]; congr 1
          dsimp only [w', affineUHP]
          push_cast
          have hD'C : (D' : ℂ) ≠ 0 := by exact_mod_cast hD'.ne'
          field_simp [hD'C]; ring
        rw [hslash (completion M) w, hsum_eq, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hb := hbd w' hw'_ge
        rw [hw'_im] at hb
        calc (Real.sqrt D')⁻¹ * ‖slashHalf (completion M) σ' w' -
                ∑ ν ∈ E, p ν * ee ((ν : ℂ) * (w' : ℂ))‖
            ≤ (Real.sqrt D')⁻¹ * (C₀ * Real.exp (-ε * (((g : ℝ) / (D' : ℝ)) * (w : ℂ).im))) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = C₀ * (Real.sqrt D')⁻¹ * Real.exp (-(ε * ((g : ℝ) / (D' : ℝ))) * (w : ℂ).im) := by
              rw [show -ε * ((g : ℝ) / (D' : ℝ) * (w : ℂ).im) =
                -(ε * ((g : ℝ) / (D' : ℝ))) * (w : ℂ).im by ring]
              ring
    refine ⟨hpp', ?_⟩
    have hfac_ne : ∀ ν : ℚ,
        ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * ee ((ν : ℂ) * ((b'' : ℂ) / (D' : ℂ))) ≠ 0 := fun ν ↦
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hD'R).ne'))
        (Complex.exp_ne_zero _)
    constructor
    · rintro ⟨μ, hμ, hμneg, hp'ne⟩
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
      refine ⟨ν, hν, ?_, ?_⟩
      · by_contra hnn; push_neg at hnn
        have : 0 ≤ ν * (g : ℚ) / (D' : ℚ) := div_nonneg (mul_nonneg hnn hgQ.le) hD'Q.le
        linarith
      · intro hp0; apply hp'ne; dsimp only [p']; rw [hinv ν, hp0, mul_zero, zero_mul]
    · rintro ⟨ν, hν, hνneg, hpne⟩
      refine ⟨ν * (g : ℚ) / (D' : ℚ), Finset.mem_image_of_mem _ hν,
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hνneg hgQ) hD'Q, ?_⟩
      dsimp only [p']; rw [hinv ν]
      have hre : ((Real.sqrt D' : ℝ) : ℂ)⁻¹ * p ν * ee ((ν : ℂ) * ((b'' : ℂ) / (D' : ℂ))) =
          p ν * (((Real.sqrt D' : ℝ) : ℂ)⁻¹ * ee ((ν : ℂ) * ((b'' : ℂ) / (D' : ℂ)))) := by ring
      rw [hre]
      exact mul_ne_zero hpne (hfac_ne ν)
  exact ⟨⟨⟨Q, hQ, c, C, A, hC, hA, hc, hN_sum, hQ_dvd⟩,
      fun τ ↦ ⟨hh_perK τ, hN_perK τ⟩, h1per, hbase.1, hhML_eq, ⟨cL, hNML_sum⟩⟩,
    hbase.2.1,
    ⟨⟨b₀, hb₀_sum, hFm_eq_NML b₀ hb₀_sum⟩, hFm_eq_NML, hbase.2.2.1, hbase.2.2.2.1⟩,
    hpart_d⟩

/-! ### Row 7.7.13 (`p6:thm:shadows`): Translation-free `g_φ`/`g_ψ` and square-class `q`-expansion table -/

/-- Helper: splitting a `ℤ`-indexed summable series mod `4` (`n = 4k + j`, `j ∈ Fin 4`). -/
private lemma tsum_int_mod_four {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n =
      (∑' k : ℤ, f (4 * k)) + (∑' k : ℤ, f (4 * k + 1)) +
      (∑' k : ℤ, f (4 * k + 2)) + (∑' k : ℤ, f (4 * k + 3)) := by
  let e : Fin 4 × ℤ ≃ ℤ :=
    { toFun := fun p ↦ 4 * p.2 + (p.1.val : ℤ)
      invFun := fun n ↦ (⟨(n % 4).toNat, by omega⟩, n / 4)
      left_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp; omega
        · dsimp; omega
      right_inv := fun n ↦ by dsimp; omega }
  have h1 : ∑' n : ℤ, f n = ∑' p : Fin 4 × ℤ, f (e p) := (e.tsum_eq f).symm
  have hs : Summable (fun p : Fin 4 × ℤ ↦ f (e p)) := (e.summable_iff).mpr hf
  have h2 : ∑' p : Fin 4 × ℤ, f (e p) = ∑ j : Fin 4, ∑' k : ℤ, f (e (j, k)) := by
    rw [hs.tsum_prod' (fun j ↦ hs.comp_injective (fun k₁ k₂ h ↦ by injection h)), tsum_fintype]
  rw [h1, h2, Fin.sum_univ_four]
  simp [e]

/-- **Row 7.7.13 (`p6:thm:shadows`), translation-free rewrite of `g_φ`.**
`g_φ(τ) = 4√6 (g_{1/24, 0}(48τ) + g_{7/24, 0}(48τ) - g_{13/24, 0}(48τ) - g_{19/24, 0}(48τ))`. -/
theorem shadow_phi_translation_free (τ : ℍ) :
    shadowFn .phi (τ : ℂ) = 4 * (Real.sqrt 6 : ℂ) *
      (MockTheta.LerchSums.unaryTheta (1 / 24) 0 (48 * (τ : ℂ)) +
       MockTheta.LerchSums.unaryTheta (7 / 24) 0 (48 * (τ : ℂ)) -
       MockTheta.LerchSums.unaryTheta (13 / 24) 0 (48 * (τ : ℂ)) -
       MockTheta.LerchSums.unaryTheta (19 / 24) 0 (48 * (τ : ℂ))) := by
  have him : 0 < (3 * (τ : ℂ) + 3 / 2).im := by
    rw [Complex.add_im, Complex.mul_im]
    norm_num
    exact τ.im_pos
  have hs : Summable (fun n : ℤ ↦ MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 n (3 * (τ : ℂ) + 3 / 2)) :=
    (MockTheta.LerchSums.unaryTheta_summable (1 / 6) 0 him).of_norm
  have hterm : ∀ (j : ℕ) (s : ℂ) (a : ℝ) (k : ℤ),
      (j = 0 ∧ s = 1 ∧ a = 1 / 24 ∨
       j = 1 ∧ s = 1 ∧ a = 7 / 24 ∨
       j = 2 ∧ s = -1 ∧ a = 13 / 24 ∨
       j = 3 ∧ s = -1 ∧ a = 19 / 24) →
      ee (-(1 / 48)) * MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + (j : ℤ)) (3 * (τ : ℂ) + 3 / 2) =
        4 * s * MockTheta.LerchSums.unaryThetaTerm a 0 k (48 * (τ : ℂ)) := by
    intro j s a k hcase
    unfold MockTheta.LerchSums.unaryThetaTerm ee
    have hpow : ∀ m : ℤ, Complex.exp (2 * π * I * (m : ℂ)) = 1 := fun m ↦ by
      rw [mul_comm (2 * π * I) (m : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hodd : ∀ m : ℤ, Complex.exp (π * I * ((2 * m + 1 : ℤ) : ℂ)) = -1 := fun m ↦ by
      have h1 : π * I * ((2 * m + 1 : ℤ) : ℂ) = 2 * π * I * (m : ℂ) + π * I := by push_cast; ring
      rw [h1, Complex.exp_add, hpow m, one_mul, Complex.exp_pi_mul_I]
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hlin : ((((4 * k + (0 : ℕ) : ℤ) : ℝ) + (1 / 6 : ℝ) : ℝ) : ℂ) =
          4 * (((k : ℝ) + (1 / 24 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hexp : 2 * π * I * -(1 / 48) +
            (π * I * (4 * (((k : ℝ) + (1 / 24 : ℝ) : ℝ) : ℂ)) ^ 2 * (3 * (τ : ℂ) + 3 / 2) +
              2 * π * I * (4 * (((k : ℝ) + (1 / 24 : ℝ) : ℝ) : ℂ)) * ((0 : ℝ) : ℂ)) =
          (π * I * (((k : ℝ) + (1 / 24 : ℝ) : ℝ) : ℂ) ^ 2 * (48 * (τ : ℂ)) +
            2 * π * I * (((k : ℝ) + (1 / 24 : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
            2 * π * I * ((k * (12 * k + 1) : ℤ) : ℂ) := by push_cast; ring
      rw [hlin, hexp, Complex.exp_add, hpow, mul_one]; ring
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hlin : ((((4 * k + (1 : ℕ) : ℤ) : ℝ) + (1 / 6 : ℝ) : ℝ) : ℂ) =
          4 * (((k : ℝ) + (7 / 24 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hexp : 2 * π * I * -(1 / 48) +
            (π * I * (4 * (((k : ℝ) + (7 / 24 : ℝ) : ℝ) : ℂ)) ^ 2 * (3 * (τ : ℂ) + 3 / 2) +
              2 * π * I * (4 * (((k : ℝ) + (7 / 24 : ℝ) : ℝ) : ℂ)) * ((0 : ℝ) : ℂ)) =
          (π * I * (((k : ℝ) + (7 / 24 : ℝ) : ℝ) : ℂ) ^ 2 * (48 * (τ : ℂ)) +
            2 * π * I * (((k : ℝ) + (7 / 24 : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
            2 * π * I * (((4 * k + 1) * (3 * k + 1) : ℤ) : ℂ) := by push_cast; ring
      rw [hlin, hexp, Complex.exp_add, hpow, mul_one]; ring
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hlin : ((((4 * k + (2 : ℕ) : ℤ) : ℝ) + (1 / 6 : ℝ) : ℝ) : ℂ) =
          4 * (((k : ℝ) + (13 / 24 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hexp : 2 * π * I * -(1 / 48) +
            (π * I * (4 * (((k : ℝ) + (13 / 24 : ℝ) : ℝ) : ℂ)) ^ 2 * (3 * (τ : ℂ) + 3 / 2) +
              2 * π * I * (4 * (((k : ℝ) + (13 / 24 : ℝ) : ℝ) : ℂ)) * ((0 : ℝ) : ℂ)) =
          (π * I * (((k : ℝ) + (13 / 24 : ℝ) : ℝ) : ℂ) ^ 2 * (48 * (τ : ℂ)) +
            2 * π * I * (((k : ℝ) + (13 / 24 : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
            π * I * ((2 * (12 * k ^ 2 + 13 * k + 3) + 1 : ℤ) : ℂ) := by push_cast; ring
      rw [hlin, hexp, Complex.exp_add, hodd]; ring
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      have hlin : ((((4 * k + (3 : ℕ) : ℤ) : ℝ) + (1 / 6 : ℝ) : ℝ) : ℂ) =
          4 * (((k : ℝ) + (19 / 24 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hexp : 2 * π * I * -(1 / 48) +
            (π * I * (4 * (((k : ℝ) + (19 / 24 : ℝ) : ℝ) : ℂ)) ^ 2 * (3 * (τ : ℂ) + 3 / 2) +
              2 * π * I * (4 * (((k : ℝ) + (19 / 24 : ℝ) : ℝ) : ℂ)) * ((0 : ℝ) : ℂ)) =
          (π * I * (((k : ℝ) + (19 / 24 : ℝ) : ℝ) : ℂ) ^ 2 * (48 * (τ : ℂ)) +
            2 * π * I * (((k : ℝ) + (19 / 24 : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
            π * I * ((2 * (12 * k ^ 2 + 19 * k + 7) + 1 : ℤ) : ℂ) := by push_cast; ring
      rw [hlin, hexp, Complex.exp_add, hodd]; ring
  dsimp only [shadowFn]
  rw [mul_assoc, MockTheta.LerchSums.unaryTheta, ← tsum_mul_left, tsum_int_mod_four (hs.mul_left _)]
  have hs0 : (∑' k : ℤ, ee (-(1 / 48)) *
      MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k) (3 * (τ : ℂ) + 3 / 2)) =
      4 * MockTheta.LerchSums.unaryTheta (1 / 24) 0 (48 * (τ : ℂ)) := by
    rw [MockTheta.LerchSums.unaryTheta, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simpa using hterm 0 1 (1 / 24) k (Or.inl ⟨rfl, rfl, rfl⟩)
  have hs1 : (∑' k : ℤ, ee (-(1 / 48)) *
      MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + 1) (3 * (τ : ℂ) + 3 / 2)) =
      4 * MockTheta.LerchSums.unaryTheta (7 / 24) 0 (48 * (τ : ℂ)) := by
    rw [MockTheta.LerchSums.unaryTheta, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simpa using hterm 1 1 (7 / 24) k (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hs2 : (∑' k : ℤ, ee (-(1 / 48)) *
      MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + 2) (3 * (τ : ℂ) + 3 / 2)) =
      -(4 * MockTheta.LerchSums.unaryTheta (13 / 24) 0 (48 * (τ : ℂ))) := by
    rw [MockTheta.LerchSums.unaryTheta, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    have h := hterm 2 (-1) (13 / 24) k (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    simpa [neg_mul] using h
  have hs3 : (∑' k : ℤ, ee (-(1 / 48)) *
      MockTheta.LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + 3) (3 * (τ : ℂ) + 3 / 2)) =
      -(4 * MockTheta.LerchSums.unaryTheta (19 / 24) 0 (48 * (τ : ℂ))) := by
    rw [MockTheta.LerchSums.unaryTheta, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    have h := hterm 3 (-1) (19 / 24) k (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    simpa [neg_mul] using h
  rw [hs0, hs1, hs2, hs3]; ring

/-- **Row 7.7.13 (`p6:thm:shadows`), translation-free rewrite of `g_ψ`.** -/
theorem shadow_psi_translation_free (τ : ℍ) :
    shadowFn .psi (τ : ℂ) = -2 * (Real.sqrt 6 : ℂ) *
      (MockTheta.LerchSums.unaryTheta (1 / 24) 0 (48 * (τ : ℂ)) +
       MockTheta.LerchSums.unaryTheta (7 / 24) 0 (48 * (τ : ℂ)) -
       MockTheta.LerchSums.unaryTheta (13 / 24) 0 (48 * (τ : ℂ)) -
       MockTheta.LerchSums.unaryTheta (19 / 24) 0 (48 * (τ : ℂ))) := by
  have hrel : shadowFn .psi (τ : ℂ) = -(1 / 2 : ℂ) * shadowFn .phi (τ : ℂ) := by
    dsimp only [shadowFn]; ring
  rw [hrel, shadow_phi_translation_free τ]; ring

/-- Denominator `D_M ∈ ℚ_{>0}` in the shadow square-class expansion table (`p6:thm:shadows`). -/
def shadowD : TwentyFn → ℚ
  | .f | .phi | .psi | .chi => 24
  | .omega | .rho => 3
  | .nu => 3 / 2
  | .f0 | .psi0 | .f1 | .psi1 => 60
  | .F0 | .phi0 | .chi0 | .F1 | .phi1 | .chi1 => 120
  | .sevF0 | .sevF2 | .sevF1 => 168

/-- Modulus `L_M` in the shadow square-class expansion table (`p6:thm:shadows`). -/
def shadowMod : TwentyFn → ℕ
  | .f | .phi | .psi | .chi => 6
  | .omega | .rho | .nu => 3
  | .f0 | .psi0 | .f1 | .psi1 => 30
  | .F0 | .phi0 | .chi0 | .F1 | .phi1 | .chi1 => 60
  | .sevF0 | .sevF2 | .sevF1 => 42

/-- Residue set `S_M ⊆ {1, …, L_M - 1}` in the shadow square-class table (`p6:thm:shadows`). -/
def shadowResidues : TwentyFn → Finset ℕ
  | .f | .phi | .psi | .chi => {1}
  | .omega | .rho | .nu => {1}
  | .f0 | .psi0 => {1, 11}
  | .f1 | .psi1 => {13, 23}
  | .F0 | .phi0 | .chi0 => {19, 29, 49, 59}
  | .F1 | .phi1 | .chi1 => {13, 23, 43, 53}
  | .sevF0 => {13, 41}
  | .sevF2 => {11, 25}
  | .sevF1 => {23, 37}

/-- Helper: general square-class `q`-expansion for a linear combination of `unaryTheta` functions
`∑ t ∈ terms, t.1 * unaryTheta (t.2.1 / L') t.2.2 (m * τ)` whose residue classes mod `L'`
partition `{n : ℤ | (n % L).toNat ∈ S}`. -/
private lemma unaryTheta_lincomb_squareClass
    {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L') {D m : ℚ} (hD : 0 < D) (hm : 0 < m)
    (hDm : (m : ℝ) / (2 * (L' : ℝ) ^ 2) = 1 / (D : ℝ))
    (S : Finset ℕ) (hS_lt : ∀ s ∈ S, s < L)
    (hS_disj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, (s₁ + s₂) % L ≠ 0)
    (terms : List (ℂ × ℕ × ℝ))
    (h_cne : ∀ t ∈ terms, t.1 ≠ 0)
    (h_srange : ∀ t ∈ terms, 0 < t.2.1 ∧ t.2.1 < L')
    (h_nodup : (terms.map (fun t ↦ t.2.1)).Nodup)
    (h_part : ∀ n : ℤ, (∃ t ∈ terms, n % (L' : ℤ) = (t.2.1 : ℤ)) ↔ (n % (L : ℤ)).toNat ∈ S) :
    ∃ β : ℤ → ℂ,
      (∀ n : ℤ, (n % (L : ℤ)).toNat ∈ S → β n ≠ 0) ∧
      (∀ n : ℤ, (n % (L : ℤ)).toNat ∉ S → β n = 0) ∧
      (∀ n₁ n₂ : ℤ, (n₁ % (L : ℤ)).toNat ∈ S → (n₂ % (L : ℤ)).toNat ∈ S →
        ((n₁ : ℚ) ^ 2 / D = (n₂ : ℚ) ^ 2 / D) → n₁ = n₂) ∧
      (∀ τ : ℍ, HasSum (fun n : ℤ ↦ β n * ee (((n : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)))
        ((terms.map (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta
          ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 ((m : ℂ) * (τ : ℂ)))).sum)) := by
  let β : ℤ → ℂ := fun n ↦
    (terms.map (fun t ↦
      if n % (L' : ℤ) = (t.2.1 : ℤ) then
        t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
          ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ))
      else 0)).sum
  have hβ_single : ∀ (n : ℤ) (t : ℂ × ℕ × ℝ), t ∈ terms → n % (L' : ℤ) = (t.2.1 : ℤ) →
      β n = t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
        ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ)) := by
    intro n t ht hmod
    have haux : ∀ (l : List (ℂ × ℕ × ℝ)), (l.map (fun x ↦ x.2.1)).Nodup →
        t ∈ l →
        (l.map (fun x ↦ if n % (L' : ℤ) = (x.2.1 : ℤ) then
          x.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
            ee (((((n : ℝ) / (L' : ℝ)) * x.2.2 : ℝ) : ℂ)) else 0)).sum =
        t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
          ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ)) := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons a rest ih =>
        intro hnd hmem
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [if_pos hmod]
          have hzero : (rest.map (fun x ↦ if n % (L' : ℤ) = (x.2.1 : ℤ) then
              x.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
                ee (((((n : ℝ) / (L' : ℝ)) * x.2.2 : ℝ) : ℂ)) else 0)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have hne : n % (L' : ℤ) ≠ (x.2.1 : ℤ) := by
              intro heq; apply hnd.1
              have hs_eq : t.2.1 = x.2.1 := by exact_mod_cast hmod.symm.trans heq
              rw [hs_eq]; exact List.mem_map_of_mem hx
            rw [if_neg hne]
          rw [hzero, add_zero]
        · have hne : n % (L' : ℤ) ≠ (a.2.1 : ℤ) := by
            intro heq; apply hnd.1
            have hs_eq : a.2.1 = t.2.1 := by exact_mod_cast heq.symm.trans hmod
            rw [hs_eq]; exact List.mem_map_of_mem hrest
          rw [if_neg hne, zero_add]
          exact ih hnd.2 hrest
    exact haux terms h_nodup ht
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨t, ht, hmod⟩ := (h_part n).mpr hn
    rw [hβ_single n t ht hmod]
    have hn_ne : (n : ℝ) ≠ 0 := by
      intro h0
      have hn0 : n = 0 := by exact_mod_cast h0
      rw [hn0, Int.zero_emod] at hmod
      have hpos := (h_srange t ht).1
      omega
    have hL'R : (L' : ℝ) ≠ 0 := by exact_mod_cast hL'.ne'
    have hdiv_ne : (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero hn_ne hL'R)
    exact mul_ne_zero (mul_ne_zero (h_cne t ht) hdiv_ne) (Complex.exp_ne_zero _)
  · intro n hn
    dsimp only [β]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    have hne : n % (L' : ℤ) ≠ (t.2.1 : ℤ) := fun h ↦ hn ((h_part n).mp ⟨t, ht, h⟩)
    rw [if_neg hne]
  · intro n₁ n₂ h₁ h₂ hsq
    have hsq' : (n₁ : ℚ) ^ 2 = (n₂ : ℚ) ^ 2 := (div_left_inj' hD.ne').mp hsq
    have hsqZ : n₁ ^ 2 = n₂ ^ 2 := by exact_mod_cast hsq'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqZ with rfl | rfl
    · rfl
    · exfalso
      set s₁ : ℕ := ((-n₂) % (L : ℤ)).toNat
      set s₂ : ℕ := (n₂ % (L : ℤ)).toNat
      have hL_posZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
      have hs₁_eq : (s₁ : ℤ) = (-n₂) % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hL_posZ.ne')
      have hs₂_eq : (s₂ : ℤ) = n₂ % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hL_posZ.ne')
      have hdvd : (L : ℤ) ∣ ((s₁ : ℤ) + (s₂ : ℤ)) := by
        rw [hs₁_eq, hs₂_eq]
        have h1 : (-n₂) % (L : ℤ) + n₂ % (L : ℤ) ≡ (-n₂) + n₂ [ZMOD (L : ℤ)] :=
          (Int.mod_modEq (-n₂) (L : ℤ)).add (Int.mod_modEq n₂ (L : ℤ))
        rw [neg_add_cancel] at h1
        exact Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using h1)
      have hdvdN : L ∣ s₁ + s₂ := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      exact hS_disj s₁ h₁ s₂ h₂ (Nat.mod_eq_zero_of_dvd hdvdN)
  · intro τ
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmτ_im : 0 < ((m : ℂ) * (τ : ℂ)).im := by
      have hmC : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
      rw [hmC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hmR τ.im_pos
    have hL'R : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'
    -- For each `t = (c, s, b) ∈ terms`, prove `HasSum` for its residue class `n % L' = s`
    have hsingle : ∀ t ∈ terms,
        HasSum (fun n : ℤ ↦
          (if n % (L' : ℤ) = (t.2.1 : ℤ) then
            t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
              ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ))
          else 0) * ee (((n : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)))
        (t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 ((m : ℂ) * (τ : ℂ))) := by
      intro t ht
      obtain ⟨hs0, hsL'⟩ := h_srange t ht
      have htsum_t : HasSum (fun k : ℤ ↦ t.1 * MockTheta.LerchSums.unaryThetaTerm
          ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 k ((m : ℂ) * (τ : ℂ)))
          (t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 ((m : ℂ) * (τ : ℂ))) :=
        ((MockTheta.LerchSums.unaryTheta_summable _ _ hmτ_im).of_norm.hasSum).mul_left t.1
      let φ : ℤ → ℤ := fun k ↦ (L' : ℤ) * k + (t.2.1 : ℤ)
      have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
        dsimp only [φ] at h
        have h1 : (L' : ℤ) * k₁ = (L' : ℤ) * k₂ := by linarith
        exact mul_left_cancel₀ (by exact_mod_cast hL'.ne') h1
      have hout : ∀ n : ℤ, n ∉ Set.range φ →
          (if n % (L' : ℤ) = (t.2.1 : ℤ) then
            t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
              ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ))
          else 0) * ee (((n : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)) = 0 := by
        intro n hn
        have hne : n % (L' : ℤ) ≠ (t.2.1 : ℤ) := by
          intro hmod; apply hn; refine ⟨n / (L' : ℤ), ?_⟩
          dsimp only [φ]; rw [← hmod, Int.mul_ediv_add_emod]
        rw [if_neg hne, zero_mul]
      refine (hφ_inj.hasSum_iff hout).mp ?_
      refine htsum_t.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply]
      have hmod : φ k % (L' : ℤ) = (t.2.1 : ℤ) := by
        dsimp only [φ]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hsL')]
      rw [ite_eq_left hmod]
      unfold MockTheta.LerchSums.unaryThetaTerm ee
      have hL'C : (L' : ℂ) ≠ 0 := by exact_mod_cast hL'.ne'
      have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      have hlin : (((k : ℝ) + (t.2.1 : ℝ) / (L' : ℝ) : ℝ) : ℂ) =
          (((φ k : ℝ) / (L' : ℝ) : ℝ) : ℂ) := by
        dsimp only [φ]; push_cast; field_simp [hL'C]
      have hDmC : (m : ℂ) / (2 * (L' : ℂ) ^ 2) = 1 / (D : ℂ) := by exact_mod_cast hDm
      have hm_eq : (m : ℂ) = 2 * (L' : ℂ) ^ 2 / (D : ℂ) := by
        have h1 := congrArg (· * (2 * (L' : ℂ) ^ 2)) hDmC
        field_simp [hL'C, hDC] at h1
        rw [eq_div_iff hDC]; exact h1
      have hexp : π * I * (((φ k : ℝ) / (L' : ℝ) : ℝ) : ℂ) ^ 2 * ((m : ℂ) * (τ : ℂ)) +
            2 * π * I * (((φ k : ℝ) / (L' : ℝ) : ℝ) : ℂ) * (t.2.2 : ℂ) =
          2 * π * I * ((((φ k : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ) +
            2 * π * I * (((φ k : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)) := by
        rw [hm_eq]; push_cast; field_simp [hL'C, hDC]; ring
      rw [hlin, hexp, Complex.exp_add]; ring
    -- Sum `hsingle` over `terms` by induction on `List`
    have hlist_sum : ∀ (l : List (ℂ × ℕ × ℝ)),
        (∀ t ∈ l, HasSum (fun n : ℤ ↦
          (if n % (L' : ℤ) = (t.2.1 : ℤ) then
            t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
              ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ))
          else 0) * ee (((n : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)))
        (t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 ((m : ℂ) * (τ : ℂ)))) →
        HasSum (fun n : ℤ ↦
          (l.map (fun t ↦
            if n % (L' : ℤ) = (t.2.1 : ℤ) then
              t.1 * (((n : ℝ) / (L' : ℝ) : ℝ) : ℂ) *
                ee (((((n : ℝ) / (L' : ℝ)) * t.2.2 : ℝ) : ℂ))
            else 0)).sum * ee (((n : ℂ) ^ 2 / (D : ℂ)) * (τ : ℂ)))
        ((l.map (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta
          ((t.2.1 : ℝ) / (L' : ℝ)) t.2.2 ((m : ℂ) * (τ : ℂ)))).sum) := by
      intro l
      induction l with
      | nil => intro _; simp [hasSum_zero]
      | cons a rest ih =>
        intro hall
        rw [List.map_cons, List.sum_cons]
        have h1 := hall a List.mem_cons_self
        have h2 := ih fun t ht ↦ hall t (List.mem_cons_of_mem a ht)
        refine (h1.add h2).congr_fun fun n ↦ ?_
        rw [List.map_cons, List.sum_cons, add_mul]
    exact hlist_sum terms hsingle

/-- Helper: `SeventhOrder.zeta N ≠ 0` for any `N : ℕ`. -/
private lemma se_zeta_ne_zero (N : ℕ) : MockTheta.SeventhOrder.zeta N ≠ 0 := by
  unfold MockTheta.SeventhOrder.zeta; exact Complex.exp_ne_zero _

set_option maxHeartbeats 1200000 in
/-- **Row 7.7.13 (`p6:thm:shadows`), explicit square-class `q`-expansion table.**
For EVERY `M : TwentyFn`, with `(D_M, L_M, S_M) = (shadowD M, shadowMod M, shadowResidues M)`:
1. `0 < D_M`, `0 < L_M`, every `s ∈ S_M` satisfies `s < L_M`, and `S_M ∩ (-S_M) = ∅` mod `L_M`;
2. There exists `β_M : ℤ → ℂ` supported on `{n : ℤ | (n % L_M).toNat ∈ S_M}`, nonzero on every
   element of that support, with pairwise distinct exponents `n² / D_M`, such that
   `HasSum (fun n : ℤ ↦ β_M n * ee ((n² / D_M) * τ)) (shadowFn M τ)` for every `τ : ℍ`. -/
theorem shadow_squareClass_expansion (M : TwentyFn) :
    0 < shadowD M ∧ 0 < shadowMod M ∧
    (∀ s ∈ shadowResidues M, s < shadowMod M) ∧
    (∀ s₁ ∈ shadowResidues M, ∀ s₂ ∈ shadowResidues M, (s₁ + s₂) % shadowMod M ≠ 0) ∧
    ∃ β : ℤ → ℂ,
      (∀ n : ℤ, (n % (shadowMod M : ℤ)).toNat ∈ shadowResidues M → β n ≠ 0) ∧
      (∀ n : ℤ, (n % (shadowMod M : ℤ)).toNat ∉ shadowResidues M → β n = 0) ∧
      (∀ n₁ n₂ : ℤ,
        (n₁ % (shadowMod M : ℤ)).toNat ∈ shadowResidues M →
        (n₂ % (shadowMod M : ℤ)).toNat ∈ shadowResidues M →
        ((n₁ : ℚ) ^ 2 / shadowD M = (n₂ : ℚ) ^ 2 / shadowD M) → n₁ = n₂) ∧
      (∀ τ : ℍ, HasSum (fun n : ℤ ↦ β n * ee (((n : ℂ) ^ 2 / (shadowD M : ℂ)) * (τ : ℂ)))
        (shadowFn M (τ : ℂ))) := by
  have hsq_ne : ∀ r : ℝ, 0 < r → ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := fun r hr ↦
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hmeta : 0 < shadowD M ∧ 0 < shadowMod M ∧
      (∀ s ∈ shadowResidues M, s < shadowMod M) ∧
      (∀ s₁ ∈ shadowResidues M, ∀ s₂ ∈ shadowResidues M, (s₁ + s₂) % shadowMod M ≠ 0) := by
    cases M <;> (refine ⟨by norm_num [shadowD], by decide, by decide, by decide⟩)
  refine ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2, ?_⟩
  cases M with
  | f =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 6) (L' := 6) (D := 24) (m := 3)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .f) (by decide) (by decide)
      [(2 * (Real.sqrt 6 : ℂ), 1, 0)]
      (by intro t ht; rcases List.mem_singleton.mp ht with rfl; exact mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num)))
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    simpa [shadowFn, shadowD] using h4 τ
  | chi =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 6) (L' := 6) (D := 24) (m := 3)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .chi) (by decide) (by decide)
      [((1 / 2 : ℂ) * (Real.sqrt 6 : ℂ), 1, 0)]
      (by intro t ht; rcases List.mem_singleton.mp ht with rfl; exact mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num)))
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    simpa [shadowFn, shadowD] using h4 τ
  | phi =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 6) (L' := 24) (D := 24) (m := 48)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .phi) (by decide) (by decide)
      [(4 * (Real.sqrt 6 : ℂ), 1, 0), (4 * (Real.sqrt 6 : ℂ), 7, 0),
       (-(4 * (Real.sqrt 6 : ℂ)), 13, 0), (-(4 * (Real.sqrt 6 : ℂ)), 19, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            simp [hsq_ne 6 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .phi (τ : ℂ) = ([(4 * (Real.sqrt 6 : ℂ), 1, (0 : ℝ)), (4 * (Real.sqrt 6 : ℂ), 7, 0),
       (-(4 * (Real.sqrt 6 : ℂ)), 13, 0), (-(4 * (Real.sqrt 6 : ℂ)), 19, 0)].map
        (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (24 : ℝ)) t.2.2 (((48 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      rw [shadow_phi_translation_free τ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | psi =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 6) (L' := 24) (D := 24) (m := 48)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .psi) (by decide) (by decide)
      [(-(2 * (Real.sqrt 6 : ℂ)), 1, 0), (-(2 * (Real.sqrt 6 : ℂ)), 7, 0),
       (2 * (Real.sqrt 6 : ℂ), 13, 0), (2 * (Real.sqrt 6 : ℂ), 19, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            simp [hsq_ne 6 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .psi (τ : ℂ) = ([(-(2 * (Real.sqrt 6 : ℂ)), 1, (0 : ℝ)), (-(2 * (Real.sqrt 6 : ℂ)), 7, 0),
       (2 * (Real.sqrt 6 : ℂ), 13, 0), (2 * (Real.sqrt 6 : ℂ), 19, 0)].map
        (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (24 : ℝ)) t.2.2 (((48 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      rw [shadow_psi_translation_free τ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | omega =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 3) (L' := 3) (D := 3) (m := 6)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .omega) (by decide) (by decide)
      [(-2 * (Real.sqrt 3 : ℂ) * MockTheta.SeventhOrder.zeta 6, 1, -(1 / 2))]
      (by intro t ht; rcases List.mem_singleton.mp ht with rfl
          exact mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 3 (by norm_num))) (se_zeta_ne_zero 6))
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    simpa [shadowFn, shadowD] using h4 τ
  | rho =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 3) (L' := 3) (D := 3) (m := 6)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .rho) (by decide) (by decide)
      [((Real.sqrt 3 : ℂ) * MockTheta.SeventhOrder.zeta 6, 1, -(1 / 2))]
      (by intro t ht; rcases List.mem_singleton.mp ht with rfl
          exact mul_ne_zero (hsq_ne 3 (by norm_num)) (se_zeta_ne_zero 6))
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    simpa [shadowFn, shadowD] using h4 τ
  | nu =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 3) (L' := 3) (D := 3 / 2) (m := 12)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .nu) (by decide) (by decide)
      [(2 * (Real.sqrt 6 : ℂ) * MockTheta.SeventhOrder.zeta 6, 1, -(1 / 2))]
      (by intro t ht; rcases List.mem_singleton.mp ht with rfl
          exact mul_ne_zero (mul_ne_zero (by norm_num) (hsq_ne 6 (by norm_num))) (se_zeta_ne_zero 6))
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    simpa [shadowFn, shadowD] using h4 τ
  | f0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 30) (L' := 30) (D := 60) (m := 30)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .f0) (by decide) (by decide)
      [(2 * (Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 1, 5 / 2),
       (2 * (Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 11, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 15 (by norm_num), se_zeta_ne_zero 12])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .f0 (τ : ℂ) =
        ([(2 * (Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 1, (5 / 2 : ℝ)),
          (2 * (Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 11, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (30 : ℝ)) t.2.2 (((30 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | f1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 30) (L' := 30) (D := 60) (m := 30)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .f1) (by decide) (by decide)
      [(2 * (Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 13, 5 / 2),
       (2 * (Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 23, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 15 (by norm_num), se_zeta_ne_zero 12])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .f1 (τ : ℂ) =
        ([(2 * (Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 13, (5 / 2 : ℝ)),
          (2 * (Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 23, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (30 : ℝ)) t.2.2 (((30 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | psi0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 30) (L' := 30) (D := 60) (m := 30)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .psi0) (by decide) (by decide)
      [(-(Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 1, 5 / 2),
       (-(Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 11, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 15 (by norm_num), se_zeta_ne_zero 12])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .psi0 (τ : ℂ) =
        ([(-(Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 1, (5 / 2 : ℝ)),
          (-(Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 11, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (30 : ℝ)) t.2.2 (((30 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | psi1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 30) (L' := 30) (D := 60) (m := 30)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .psi1) (by decide) (by decide)
      [(-(Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 13, 5 / 2),
       (-(Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 23, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 15 (by norm_num), se_zeta_ne_zero 12])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .psi1 (τ : ℂ) =
        ([(-(Real.sqrt 15 : ℂ) * (MockTheta.SeventhOrder.zeta 12)⁻¹, 13, (5 / 2 : ℝ)),
          (-(Real.sqrt 15 : ℂ) * MockTheta.SeventhOrder.zeta 12, 23, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (30 : ℝ)) t.2.2 (((30 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | F0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .F0) (by decide) (by decide)
      [(-(Real.sqrt 30 : ℂ), 19, 0), (-(Real.sqrt 30 : ℂ), 29, 0),
       ((Real.sqrt 30 : ℂ), 49, 0), ((Real.sqrt 30 : ℂ), 59, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp [hsq_ne 30 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .F0 (τ : ℂ) =
        ([(-(Real.sqrt 30 : ℂ), 19, (0 : ℝ)), (-(Real.sqrt 30 : ℂ), 29, 0),
          ((Real.sqrt 30 : ℂ), 49, 0), ((Real.sqrt 30 : ℂ), 59, 0)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | F1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .F1) (by decide) (by decide)
      [(-(Real.sqrt 30 : ℂ), 13, 0), (-(Real.sqrt 30 : ℂ), 23, 0),
       ((Real.sqrt 30 : ℂ), 43, 0), ((Real.sqrt 30 : ℂ), 53, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp [hsq_ne 30 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .F1 (τ : ℂ) =
        ([(-(Real.sqrt 30 : ℂ), 13, (0 : ℝ)), (-(Real.sqrt 30 : ℂ), 23, 0),
          ((Real.sqrt 30 : ℂ), 43, 0), ((Real.sqrt 30 : ℂ), 53, 0)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | chi0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .chi0) (by decide) (by decide)
      [(-(3 * (Real.sqrt 30 : ℂ)), 19, 0), (-(3 * (Real.sqrt 30 : ℂ)), 29, 0),
       (3 * (Real.sqrt 30 : ℂ), 49, 0), (3 * (Real.sqrt 30 : ℂ), 59, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp [hsq_ne 30 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .chi0 (τ : ℂ) =
        ([(-(3 * (Real.sqrt 30 : ℂ)), 19, (0 : ℝ)), (-(3 * (Real.sqrt 30 : ℂ)), 29, 0),
          (3 * (Real.sqrt 30 : ℂ), 49, 0), (3 * (Real.sqrt 30 : ℂ), 59, 0)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | chi1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .chi1) (by decide) (by decide)
      [(-(3 * (Real.sqrt 30 : ℂ)), 13, 0), (-(3 * (Real.sqrt 30 : ℂ)), 23, 0),
       (3 * (Real.sqrt 30 : ℂ), 43, 0), (3 * (Real.sqrt 30 : ℂ), 53, 0)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp [hsq_ne 30 (by norm_num)])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .chi1 (τ : ℂ) =
        ([(-(3 * (Real.sqrt 30 : ℂ)), 13, (0 : ℝ)), (-(3 * (Real.sqrt 30 : ℂ)), 23, 0),
          (3 * (Real.sqrt 30 : ℂ), 43, 0), (3 * (Real.sqrt 30 : ℂ), 53, 0)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | phi0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .phi0) (by decide) (by decide)
      [(-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (5 : ℤ), 19, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (-5 : ℤ), 29, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * (MockTheta.SeventhOrder.zeta 24)⁻¹, 49, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24, 59, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            simp [hsq_ne 30 (by norm_num), se_zeta_ne_zero 24])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .phi0 (τ : ℂ) =
        ([(-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (5 : ℤ), 19, (5 / 2 : ℝ)),
          (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (-5 : ℤ), 29, 5 / 2),
          (-(Real.sqrt 30 : ℂ) * (MockTheta.SeventhOrder.zeta 24)⁻¹, 49, 5 / 2),
          (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24, 59, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | phi1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 60) (L' := 60) (D := 120) (m := 60)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .phi1) (by decide) (by decide)
      [(-(Real.sqrt 30 : ℂ) * (MockTheta.SeventhOrder.zeta 24)⁻¹, 13, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24, 23, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (5 : ℤ), 43, 5 / 2),
       (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (-5 : ℤ), 53, 5 / 2)]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            simp [hsq_ne 30 (by norm_num), se_zeta_ne_zero 24])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .phi1 (τ : ℂ) =
        ([(-(Real.sqrt 30 : ℂ) * (MockTheta.SeventhOrder.zeta 24)⁻¹, 13, (5 / 2 : ℝ)),
          (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24, 23, 5 / 2),
          (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (5 : ℤ), 43, 5 / 2),
          (-(Real.sqrt 30 : ℂ) * MockTheta.SeventhOrder.zeta 24 ^ (-5 : ℤ), 53, 5 / 2)].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (60 : ℝ)) t.2.2 (((60 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | sevF0 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 42) (L' := 42) (D := 168) (m := 21)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .sevF0) (by decide) (by decide)
      [(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (13 : ℤ), 13, -(1 / 2)),
       (-(Real.sqrt 42 : ℂ) * (MockTheta.SeventhOrder.zeta 84)⁻¹, 41, -(1 / 2))]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 42 (by norm_num), se_zeta_ne_zero 84])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .sevF0 (τ : ℂ) =
        ([(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (13 : ℤ), 13, (-(1 / 2) : ℝ)),
          (-(Real.sqrt 42 : ℂ) * (MockTheta.SeventhOrder.zeta 84)⁻¹, 41, -(1 / 2))].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (42 : ℝ)) t.2.2 (((21 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | sevF2 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 42) (L' := 42) (D := 168) (m := 21)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .sevF2) (by decide) (by decide)
      [(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (-29 : ℤ), 11, -(5 / 2)),
       (-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (41 : ℤ), 25, -(5 / 2))]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 42 (by norm_num), se_zeta_ne_zero 84])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .sevF2 (τ : ℂ) =
        ([(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (-29 : ℤ), 11, (-(5 / 2) : ℝ)),
          (-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 84 ^ (41 : ℤ), 25, -(5 / 2))].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (42 : ℝ)) t.2.2 (((21 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ
  | sevF1 =>
    obtain ⟨β, h1, h2, h3, h4⟩ := unaryTheta_lincomb_squareClass (L := 42) (L' := 42) (D := 168) (m := 21)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (shadowResidues .sevF1) (by decide) (by decide)
      [(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 28 ^ (-5 : ℤ), 23, -(3 / 2)),
       (-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 28 ^ (9 : ℤ), 37, -(3 / 2))]
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp [hsq_ne 42 (by norm_num), se_zeta_ne_zero 28])
      (by decide) (by decide) (fun n ↦ by simp [shadowResidues]; omega)
    refine ⟨β, h1, h2, h3, fun τ ↦ ?_⟩
    have heq : shadowFn .sevF1 (τ : ℂ) =
        ([(-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 28 ^ (-5 : ℤ), 23, (-(3 / 2) : ℝ)),
          (-(Real.sqrt 42 : ℂ) * MockTheta.SeventhOrder.zeta 28 ^ (9 : ℤ), 37, -(3 / 2))].map
          (fun t ↦ t.1 * MockTheta.LerchSums.unaryTheta ((t.2.1 : ℝ) / (42 : ℝ)) t.2.2 (((21 : ℚ) : ℂ) * (τ : ℂ)))).sum := by
      dsimp only [shadowFn]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      norm_num; ring
    simpa [shadowD, heq] using h4 τ

end MockTheta.SeventeenFunctions
