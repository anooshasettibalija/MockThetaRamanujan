import MockTheta.HarmonicMaass.Symbols
import MockTheta.HarmonicMaass.DilatedCompletionsR3
import MockTheta.SeventeenFunctions.R1AndMainCorollary

/-!
# (R3) with all four constant variants, and (R1) as an equivalence

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.7 Ramanujan's condition (R3); also Chapter 7, §7.8 Condition (R1) and
§7.10 Condition (R3).

Conjuncts of the TeX that the statements of rows 9.7.1, 9.7.2, 7.10.8 and 7.8.1 do not expose:
* the four constant variants of (R3) (`c_M` or `0`; `M` or `M - c_M`) for the seventeen functions
  and for `ω, ν, ρ`, and the same in every dilated normalisation `(Lγ, L)` with `K_M ∣ L`;
* the equivalences behind 7.8.1(b): `h_M`, `q^γ M(q)` and `M` have the same exponential
  singularities.
All proofs are corollaries of existing theorems.

## Main declarations
* `R3ConclusionFull` — all four conclusions of row 9.7.1 for `M`, `γ`, `c_M` and a dilation `L`.
* `R3_full_for_seventeen`, `R3_full_for_watson` — row 9.7.2 with all four constant variants.
* `R3_full_dilated`, `R3_full_dilated_watson` — the same in the dilated normalisations `(Lγ, L)`.
* `WatsonFn.toTwentyFn` — `ω, ν, ρ` in the table of twenty functions.
* `R1_singularity_iff` — row 7.8.1(b) as an equivalence.

## Numbered statements
None; this file adds corollaries of rows 9.7.1, 9.7.2, 7.10.8 and 7.8.1. No existing declaration
is changed.
-/

open Complex Real Filter Topology Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)

namespace MockTheta.HarmonicMaass

open MockTheta.SeventeenFunctions (SeventeenFn)

/-- All four conclusions of row 9.7.1 for `M`, `γ`, `c_M` and the dilation `L` (`L = 1` is the
table normalisation): `h = q^{Lγ}(M(q^L) - c_M)` and `q^{Lγ} M(q^L)` in the normalised reading,
`M(q^L)` and `M(q^L) - c_M` in the unnormalised one, against every weakly holomorphic form of any
real weight on any subgroup of finite index with any unitary multiplier. -/
def R3ConclusionFull (M : ℂ → ℂ) (γ : ℝ) (cM : ℂ) (L : ℕ) : Prop :=
  ∀ (lam : ℝ) (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ) (g : ℂ → ℂ),
    WeaklyHolomorphicForm lam Γ' vg g → ∀ (c a b : ℝ), a < b →
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) * (M (ee τ ^ L) - cM) - g τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ M (ee τ ^ L) - ee ((c : ℂ) * τ) * g τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) * M (ee τ ^ L) - g τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ (M (ee τ ^ L) - cM) - ee ((c : ℂ) * τ) * g τ) r)

private lemma ee_natMul (L : ℕ) (τ : ℂ) : ee ((L : ℂ) * τ) = ee τ ^ L := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma full_of {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M (Metric.ball 0 1)) {γ : ℝ} {cM : ℂ}
    {L : ℕ} (hL : 0 < L)
    (hP1 : ∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ) (F : ℂ → ℂ), Γ.FiniteIndex ∧
      F ∈ harmonicSpace (1 / 2) Γ v ∧ (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      ∀ r : ℚ, RadiallyBoundedAt
        (fun τ ↦ F τ - ee (((L * γ : ℝ) : ℂ) * τ) * (M (ee τ ^ L) - cM)) r) :
    R3ConclusionFull M γ cM L := by
  obtain ⟨Γ, v, F, hΓ, h1, h2, h3⟩ := hP1
  intro lam Γ' vg g hg c a b hab
  have hML : DifferentiableOn ℂ (fun q ↦ M (q ^ L)) (Metric.ball 0 1) := by
    refine hM.comp (differentiable_id.pow L).differentiableOn fun q hq ↦ ?_
    rw [mem_ball_zero_iff] at hq ⊢
    simpa using pow_lt_one₀ (norm_nonneg q) hq hL.ne'
  exact R3_all_seventeen (M := fun q ↦ M (q ^ L)) hML (L * γ) cM hΓ h1 h2 h3 hg c hab

private lemma series_hol (M : SeventeenFn) : DifferentiableOn ℂ M.series (Metric.ball 0 1) := by
  refine ((MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock M).2.1.mono fun q hq ↦ by
    simpa using hq).congr fun q hq ↦ ?_
  exact (MockTheta.SeventeenFunctions.TwentyFn.series_ofSeventeen M (by simpa using hq)).symm

private lemma watson_hol (W : WatsonFn) : DifferentiableOn ℂ W.series (Metric.ball 0 1) := by
  have hall : ∀ f ∈ MockTheta.SeventeenFunctions.allTwentySeries, DifferentiableOn ℂ f {q : ℂ | ‖q‖ < 1} :=
    MockTheta.SeventeenFunctions.all_converge.2
  have hb : Metric.ball (0 : ℂ) 1 ⊆ {q : ℂ | ‖q‖ < 1} := fun q hq ↦ by simpa using hq
  cases W
  · exact ((hall MockTheta.SeventeenFunctions.ThirdLocal.thirdOmega
      (by simp [MockTheta.SeventeenFunctions.allTwentySeries])).congr fun q _ ↦ by
        simp [WatsonFn.series, MockTheta.SeventeenFunctions.thirdOrder_omega_eq_thirdOmega]).mono hb
  · exact ((hall MockTheta.SeventeenFunctions.ThirdLocal.thirdNu
      (by simp [MockTheta.SeventeenFunctions.allTwentySeries])).congr fun q _ ↦ by
        simp [WatsonFn.series, MockTheta.SeventeenFunctions.thirdOrder_nu_eq_thirdNu]).mono hb
  · exact ((hall MockTheta.SeventeenFunctions.ThirdLocal.thirdRhoProd
      (by simp [MockTheta.SeventeenFunctions.allTwentySeries])).congr fun q hq ↦ by
        simp only [WatsonFn.series]
        rw [MockTheta.SeventeenFunctions.thirdOrder_rho_eq_thirdRho hq,
          (MockTheta.SeventeenFunctions.rho_product_form hq).2]).mono hb

/-- **Row 9.7.2 with all four constant variants**, for the seventeen functions. -/
theorem R3_full_for_seventeen (M : SeventeenFn) :
    R3ConclusionFull M.series (M.gammaExp : ℝ) M.constShift 1 := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.1 M
  refine full_of (series_hol M) one_pos ⟨Γ, v, _, hΓ, h1, h2, fun r ↦ ?_⟩
  simpa using h3 r

/-- **Row 9.7.2 with all four constant variants**, for Watson's `ω, ν, ρ` (`c_M = 0`). -/
theorem R3_full_for_watson (W : WatsonFn) :
    R3ConclusionFull W.series (W.gammaExp : ℝ) 0 1 := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.2 W
  refine full_of (watson_hol W) one_pos ⟨Γ, v, _, hΓ, h1, h2, fun r ↦ ?_⟩
  simpa using h3 r

private lemma wirtinger_dil (F : ℂ → ℂ) (L : ℕ) {τ : ℂ}
    (hF : DifferentiableAt ℝ F ((L : ℂ) * τ)) :
    LerchSums.wirtingerUBar (fun z ↦ F ((L : ℂ) * z)) τ =
      (L : ℂ) * LerchSums.wirtingerUBar F ((L : ℂ) * τ) := by
  have hm : HasFDerivAt (fun z : ℂ ↦ (L : ℂ) * z)
      ((L : ℂ) • (ContinuousLinearMap.id ℝ ℂ)) τ := (hasFDerivAt_id τ).const_mul _
  have h := hF.hasFDerivAt.comp τ hm
  have hf : fderiv ℝ (fun z ↦ F ((L : ℂ) * z)) τ =
      (fderiv ℝ F ((L : ℂ) * τ)).comp ((L : ℂ) • (ContinuousLinearMap.id ℝ ℂ)) := h.fderiv
  have hs : ∀ w : ℂ, fderiv ℝ F ((L : ℂ) * τ) ((L : ℂ) * w) =
      (L : ℂ) * fderiv ℝ F ((L : ℂ) * τ) w := fun w ↦ by
    have := (fderiv ℝ F ((L : ℂ) * τ)).map_smul (L : ℝ) w
    simpa [Complex.real_smul] using this
  simp only [LerchSums.wirtingerUBar, hf, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs]
  ring

private lemma xi_dil_ne {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F uhp) {L : ℕ} (hL : 0 < L)
    (h : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) :
    ∃ τ ∈ uhp, xiOperator (1 / 2) (fun z ↦ F ((L : ℂ) * z)) τ ≠ 0 := by
  obtain ⟨τ, hτ, hx⟩ := h
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hτ' : 0 < τ.im := hτ
  have hmul : (L : ℂ) * (τ / L) = τ := mul_div_cancel₀ _ hLc
  have him : (τ / (L : ℂ)).im = τ.im / L := Complex.div_natCast_im τ L
  have hopen : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hmem : τ / (L : ℂ) ∈ uhp := by
    change 0 < (τ / (L : ℂ)).im
    rw [him]; positivity
  refine ⟨τ / L, hmem, ?_⟩
  have hd : DifferentiableAt ℝ F ((L : ℂ) * (τ / L)) := by
    rw [hmul]
    exact (hF.contDiffAt (hopen.mem_nhds hτ)).differentiableAt (by simp)
  have hw : LerchSums.wirtingerUBar F τ ≠ 0 := fun h0 ↦ hx (by simp [xiOperator, h0])
  rw [xiOperator, wirtinger_dil F L hd, hmul]
  refine mul_ne_zero (mul_ne_zero (by simp) ?_) ?_
  · rw [him]
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
  · rw [map_ne_zero]; exact mul_ne_zero hLc hw

private lemma rad_dil {D : ℂ → ℂ} {L : ℕ} (hL : 0 < L)
    (h : ∀ r : ℚ, RadiallyBoundedAt D r) (r : ℚ) :
    RadiallyBoundedAt (fun τ ↦ D ((L : ℂ) * τ)) r := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨C, t₀, ht₀, hC⟩ := h ((L : ℚ) * r)
  refine ⟨C, t₀ / L, by positivity, fun t ht htt ↦ ?_⟩
  have := hC (L * t) (by positivity) (by rw [lt_div_iff₀ hLr] at htt; linarith)
  convert this using 3
  push_cast; ring

private lemma four_dvd_levelK (M : SeventeenFn) : 4 ∣ M.levelK := by
  cases M <;> decide

private lemma harm_mem {f : ℂ → ℂ} {L : ℕ} (h4 : 4 ∣ L)
    (hf : f ∈ HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1)) :
    f ∈ harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma1 (L ^ 2)) FifthOrderVector.Theta.nuTheta := by
  obtain ⟨h1, h2, h3, h5⟩ := hf
  have hcast : ((1 : ℤ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hcast] at h3 h5
  refine ⟨h1, fun γ hγ ↦ ?_, h3, h5⟩
  have hγ0 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    have h0 := CongruenceSubgroup.Gamma1_in_Gamma0 _ hγ
    rw [CongruenceSubgroup.Gamma0_mem] at h0 ⊢
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
    refine dvd_trans ?_ h0
    exact_mod_cast h4.trans (dvd_pow_self L two_ne_zero)
  have hn := (FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four hγ0).2.2.2.2.2
  have hne : FifthOrderVector.Theta.nuTheta γ ≠ 0 := fun h0 ↦ by simp [h0] at hn
  refine ⟨hn, fun τ hτ ↦ ?_⟩
  have h := h2 γ hγ τ hτ
  rw [slash, slashFactor_one_eq_inv_nuTheta hγ0, one_mul] at h
  rw [← h, mul_inv_cancel_left₀ hne, slashR]
  norm_num

/-- **Row 9.7.1 / 7.10.8 in the dilated normalisations** `(Lγ, L)`, `K_M ∣ L`, with all four
constant variants, for the seventeen functions. -/
theorem R3_full_dilated (M : SeventeenFn) {L : ℕ} (hL : 0 < L) (hKL : M.levelK ∣ L) :
    R3ConclusionFull M.series (M.gammaExp : ℝ) M.constShift L := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.1 M
  have : NeZero (L ^ 2) := ⟨(pow_pos hL 2).ne'⟩
  refine full_of (series_hol M) hL ⟨CongruenceSubgroup.Gamma1 (L ^ 2), FifthOrderVector.Theta.nuTheta, _,
    inferInstance, harm_mem ((four_dvd_levelK M).trans hKL)
      (dilated_completion_mem_harmonic M hL hKL).1, xi_dil_ne h1.1 hL h2, fun r ↦ ?_⟩
  have h := rad_dil hL h3 r
  convert h using 2 with τ
  rw [ee_natMul]
  congr 3
  push_cast; ring

/-- The function `ω, ν, ρ` in the table of twenty. -/
def WatsonFn.toTwentyFn : WatsonFn → MockTheta.SeventeenFunctions.TwentyFn
  | .omega => .omega | .nu => .nu | .rho => .rho

private lemma watson_eq (W : WatsonFn) {z : ℂ} (hz : z ∈ uhp) :
    W.completion z = MockTheta.SeventeenFunctions.completionC W.toTwentyFn z := by
  have hz' : 0 < z.im := hz
  rw [MockTheta.SeventeenFunctions.completionC, dite_eq_left hz']
  cases W
  · simp only [WatsonFn.completion, WatsonFn.toTwentyFn, MockTheta.SeventeenFunctions.completion,
      ThirdSeventhVectors.Third.hHat_omega]
  · simp only [WatsonFn.completion, WatsonFn.toTwentyFn, MockTheta.SeventeenFunctions.completion,
      ThirdSeventhVectors.Third.hHat_omega, ThirdSeventhVectors.Third.E_nu, MockTheta.FifthOrderVector.Theta.scaleUHP,
      UpperHalfPlane.coe_mk]
    rw [zpow_neg, div_eq_mul_inv]
    have h4 : (2 : ℂ) * (((2 : ℕ) : ℂ) * z) = 4 * z := by push_cast; ring
    rw [h4]; norm_cast
  · simp only [WatsonFn.completion, WatsonFn.toTwentyFn, MockTheta.SeventeenFunctions.completion,
      ThirdSeventhVectors.Third.hHat_omega, ThirdSeventhVectors.Third.E_rho]
    ring

/-- **Row 9.7.2 in the dilated normalisations** for Watson's `ω, ν, ρ` (`c_M = 0`). -/
theorem R3_full_dilated_watson (W : WatsonFn) {L : ℕ} (hL : 0 < L)
    (hKL : W.toTwentyFn.levelK ∣ L) :
    R3ConclusionFull W.series (W.gammaExp : ℝ) 0 L := by
  obtain ⟨-, -, h3, -⟩ := R3_for_seventeen.2 W
  obtain ⟨-, hm, -, ⟨τ, hx⟩, -⟩ := MockTheta.SeventeenFunctions.completion_dilate_mem_H W.toTwentyFn hL hKL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have : NeZero (L ^ 2) := ⟨(pow_pos hL 2).ne'⟩
  have h4 : 4 ∣ W.toTwentyFn.levelK := by cases W <;> decide
  refine full_of (watson_hol W) hL ⟨CongruenceSubgroup.Gamma1 (L ^ 2), FifthOrderVector.Theta.nuTheta, _,
    inferInstance, harm_mem (h4.trans hKL) hm, ⟨τ, τ.im_pos, ?_⟩, fun r ↦ ?_⟩
  · rw [ThirdOrder.xiHalf, Real.sqrt_eq_rpow] at hx
    exact hx
  · obtain ⟨C, t₀, ht₀, hC⟩ := rad_dil hL h3 r
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    have h := hC t ht htt
    have hz : (L : ℂ) * ((((r : ℚ) : ℝ) : ℂ) + (t : ℂ) * I) ∈ uhp := by
      change 0 < ((L : ℂ) * ((((r : ℚ) : ℝ) : ℂ) + (t : ℂ) * I)).im
      simp
      positivity
    beta_reduce at h
    rw [watson_eq W hz] at h
    convert h using 3
    rw [ee_natMul, sub_zero]
    congr 2
    push_cast; ring

end MockTheta.HarmonicMaass

namespace MockTheta.SeventeenFunctions

private lemma r3f_norm_ee (γ r : ℚ) {t : ℝ} (ht : 0 < t) :
    ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ = Real.exp (-(γ : ℝ) * t) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  simp only [radialTau, UpperHalfPlane.coe_mk]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_div]
  field_simp

private lemma r3f_ee (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ee (((1 : ℕ) : ℂ) * ((radialTau r ht : ℍ) : ℂ)) = ee (r : ℂ) * cexp (-(t : ℂ)) := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  simp only [radialTau, UpperHalfPlane.coe_mk, Nat.cast_one, one_mul]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A two-sided perturbation `y ≥ a x - b` (`a > 0`) preserves exponential growth. -/
private lemma r3f_grow {x y : (t : ℝ) → 0 < t → ℝ} {a b : ℝ} (ha : 0 < a)
    (hx : ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      Real.exp (c / t) ≤ x t ht)
    (hxy : ∀ (t : ℝ) (ht : 0 < t), t < 1 → a * x t ht - b ≤ y t ht) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      Real.exp (c / t) ≤ y t ht := by
  obtain ⟨c, t₀, hc, ht₀, h⟩ := hx
  set K : ℝ := (1 + |b|) / a
  have hK : 0 < K := by positivity
  refine ⟨c / 2, min (min t₀ 1) (c / (2 * K)), by positivity,
    lt_min (lt_min ht₀ one_pos) (by positivity), fun t ht htt ↦ ?_⟩
  have h1 := h t ht (htt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := hxy t ht (htt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 : t < c / (2 * K) := htt.trans_le (min_le_right _ _)
  set X := Real.exp (c / 2 / t)
  have hsq : Real.exp (c / t) = X * X := by rw [← Real.exp_add]; congr 1; ring
  have hKX : K ≤ X := by
    have : K ≤ c / 2 / t := by
      rw [le_div_iff₀ ht]; rw [lt_div_iff₀ (by positivity)] at h3; linarith
    linarith [Real.add_one_le_exp (c / 2 / t)]
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have haK : a * K = 1 + |b| := mul_div_cancel₀ _ ha.ne'
  have h4 : a * (X * X) ≤ a * x t ht := by rw [← hsq]; exact mul_le_mul_of_nonneg_left h1 ha.le
  have h5 : (1 + |b|) * X ≤ a * (X * X) := by
    rw [← haK]; nlinarith [mul_le_mul_of_nonneg_left hKX (mul_nonneg ha.le (by positivity : 0 ≤ X))]
  have h6 : |b| ≤ |b| * X := le_mul_of_one_le_right (abs_nonneg b) hX1
  linarith [le_abs_self b]

/-- The factor `|q^γ|` lies between `e^{-|γ|}` and `e^{|γ|}` for `0 < t < 1`. -/
private lemma r3f_bd (γ r : ℚ) {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    Real.exp (-|(γ : ℝ)|) ≤ ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ ∧
      ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ ≤ Real.exp |(γ : ℝ)| := by
  rw [r3f_norm_ee]
  have h : |-(γ : ℝ) * t| ≤ |(γ : ℝ)| := by
    rw [abs_mul, abs_neg, abs_of_pos ht]
    exact mul_le_of_le_one_right (abs_nonneg _) h1.le
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩

/-- For every function `M`, exponent `γ` and constants `c`, `c'`: `q^γ (M - c)` and `q^γ (M - c')`
have the same exponential singularities. -/
private lemma r3f_const (M : ℂ → ℂ) (γ : ℚ) (c c' : ℂ) (r : ℚ)
    (h : IsExponentialSingularityUHP (normalisedH M γ 1 c) r) :
    IsExponentialSingularityUHP (normalisedH M γ 1 c') r := by
  refine r3f_grow (a := 1) (b := Real.exp |(γ : ℝ)| * ‖c - c'‖) one_pos h fun t ht h1 ↦ ?_
  have e : normalisedH M γ 1 c (radialTau r ht) - normalisedH M γ 1 c' (radialTau r ht) =
      -(ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ)) * (c - c')) := by unfold normalisedH; ring
  have hn := norm_sub_norm_le (normalisedH M γ 1 c (radialTau r ht))
    (normalisedH M γ 1 c' (radialTau r ht))
  rw [e, norm_neg, norm_mul] at hn
  have := mul_le_mul_of_nonneg_right (r3f_bd γ r ht h1).2 (norm_nonneg (c - c'))
  linarith

private lemma r3f_zero_iff (M : ℂ → ℂ) (γ r : ℚ) :
    IsExponentialSingularityUHP (normalisedH M γ 1 0) r ↔
      IsExponentialSingularity M (ee (r : ℂ)) := by
  have e : ∀ (t : ℝ) (ht : 0 < t), ‖normalisedH M γ 1 0 (radialTau r ht)‖ =
      ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ * ‖M (ee (r : ℂ) * cexp (-(t : ℂ)))‖ := by
    intro t ht
    rw [normalisedH, sub_zero, norm_mul, r3f_ee]
  constructor
  · intro h
    have := r3f_grow (a := Real.exp (-|(γ : ℝ)|)) (b := 0)
      (y := fun t _ ↦ ‖M (ee (r : ℂ) * cexp (-(t : ℂ)))‖) (Real.exp_pos _) h fun t ht h1 ↦ by
        rw [e, sub_zero, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (r3f_bd γ r ht h1).2 (norm_nonneg _)
    obtain ⟨c, t₀, hc, ht₀, h'⟩ := this
    exact ⟨c, t₀, hc, ht₀, fun t ht htt ↦ h' t ht htt⟩
  · rintro ⟨c, t₀, hc, ht₀, h⟩
    refine r3f_grow (a := Real.exp (-|(γ : ℝ)|)) (b := 0)
      (x := fun t _ ↦ ‖M (ee (r : ℂ) * cexp (-(t : ℂ)))‖) (Real.exp_pos _)
      ⟨c, t₀, hc, ht₀, fun t ht htt ↦ h t ht htt⟩ fun t ht h1 ↦ ?_
    rw [e, sub_zero]
    exact mul_le_mul_of_nonneg_right (r3f_bd γ r ht h1).1 (norm_nonneg _)

/-- **Row 7.8.1(b) as an equivalence.** For each of the twenty functions and every rational `r`:
`h_M` (constant `c_M`), `q^γ M(q)` and `M` itself have an exponential singularity at `e(r)` at the
same time. -/
theorem R1_singularity_iff (M : TwentyFn) (r : ℚ) :
    (IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r ↔
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 0) r) ∧
    (IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r ↔
      IsExponentialSingularity M.series (ee (r : ℂ))) := by
  have h : IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r ↔
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 0) r :=
    ⟨r3f_const _ _ _ _ r, r3f_const _ _ _ _ r⟩
  exact ⟨h, h.trans (r3f_zero_iff _ _ r)⟩

end MockTheta.SeventeenFunctions
