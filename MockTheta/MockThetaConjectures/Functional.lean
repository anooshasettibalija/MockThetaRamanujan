import MockTheta.MockThetaConjectures.Toolkit

/-!
# Laurent expansions and the functional equation lemma

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.3 A functional equation lemma and four theta identities (first part).

Develops Laurent coefficients of functions holomorphic on an annulus (`p9:lem:laurent`), the
rigidity of quasi-periodic functions (no theta functions of negative degree, and degree `0`
rigidity; `p9:lem:rigid`), the coefficient form of a functional
equation (`p9:lem:coef`), and the zero count for solutions of a functional equation
(`p9:lem:zerocount`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.annulus`, `laurentCoeff` — annuli and Laurent coefficients.
* `MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_annulus` — the Laurent expansion on an annulus.
* `MockTheta.MockThetaConjectures.Hickerson.laurentCoeff_unique` — uniqueness of Laurent coefficients.
* `MockTheta.MockThetaConjectures.Hickerson.quasi_periodic_rigidity` — rigidity of quasi-periodic functions.
* `MockTheta.MockThetaConjectures.Hickerson.coef_functional_equation` — the coefficient form of a functional equation.
* `MockTheta.MockThetaConjectures.Hickerson.zero_count_functional_equation`, `eq_zero_of_card_zeros_gt` — the zero count.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.3.1`, `10.3.2`,
`10.3.3`, `10.3.4`.
-/

open Complex Real Filter Topology BigOperators
open scoped Interval

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Section 10.3: Lemma 10.3.1 — Laurent expansion on an annulus -/

/-- The open annulus `{z ∈ ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

lemma isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The `r`-th Laurent coefficient of `G` on the circle `‖z‖ = ρ`:
`c_r(G; ρ) = (ρ : ℂ) ^ (-r) / (2 * π) * ∫ θ in 0..2π, G (ρ * cexp (θ * I)) * cexp (-I * r * θ)`. -/
noncomputable def laurentCoeff (G : ℂ → ℂ) (r : ℤ) (ρ : ℝ) : ℂ :=
  ((ρ : ℂ) ^ (-r) / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), G (ρ * cexp (θ * I)) * cexp (-I * r * θ)

/-- Relation between `laurentCoeff` and the circle integral `(2πi)⁻¹ ∮_{|z|=ρ} G(z) z^{-r-1} dz`. -/
theorem laurentCoeff_eq_circleIntegral (G : ℂ → ℂ) (r : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    laurentCoeff G r ρ =
      (1 / (2 * Real.pi * I : ℂ)) * ∮ z in C(0, ρ), G z * z ^ (-r - 1) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold laurentCoeff circleIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  rw [deriv_circleMap, circleMap_zero, smul_eq_mul]
  have hz : (ρ : ℂ) * cexp (θ * I) ≠ 0 := mul_ne_zero hρc (Complex.exp_ne_zero _)
  have hpow : ((ρ : ℂ) * cexp (θ * I)) * ((ρ : ℂ) * cexp (θ * I)) ^ (-r - 1) =
      (ρ : ℂ) ^ (-r) * cexp (-I * r * θ) := by
    have h1 : ((ρ : ℂ) * cexp (θ * I)) * ((ρ : ℂ) * cexp (θ * I)) ^ (-r - 1) =
        ((ρ : ℂ) * cexp (θ * I)) ^ (1 + (-r - 1)) := by
      rw [zpow_add₀ hz, zpow_one]
    rw [h1, show (1 : ℤ) + (-r - 1) = -r by omega, mul_zpow, ← Complex.exp_int_mul]
    congr 2; push_cast; ring
  calc ((ρ : ℂ) ^ (-r) / (2 * Real.pi : ℂ)) * (G (ρ * cexp (θ * I)) * cexp (-I * r * θ))
      = (1 / (2 * Real.pi * I : ℂ)) * (I * G (ρ * cexp (θ * I)) *
          ((ρ : ℂ) ^ (-r) * cexp (-I * r * θ))) := by
        field_simp [h2pi, Complex.I_ne_zero]
    _ = (1 / (2 * Real.pi * I : ℂ)) * (I * G (ρ * cexp (θ * I)) *
          (((ρ : ℂ) * cexp (θ * I)) * ((ρ : ℂ) * cexp (θ * I)) ^ (-r - 1))) := by
        rw [hpow]
    _ = (1 / (2 * Real.pi * I : ℂ)) *
          ((ρ : ℂ) * cexp (θ * I) * I * (G (ρ * cexp (θ * I)) *
            ((ρ : ℂ) * cexp (θ * I)) ^ (-r - 1))) := by ring

/-- Part (a) of Lemma 10.3.1: `laurentCoeff G r ρ` is independent of `ρ ∈ (r₁, r₂)`. -/
theorem laurentCoeff_indep {r₁ r₂ : ℝ} {G : ℂ → ℂ}
    (hr₁ : 0 ≤ r₁) (hG : DifferentiableOn ℂ G (annulus r₁ r₂))
    (r : ℤ) {ρ₁ ρ₂ : ℝ} (hρ₁ : r₁ < ρ₁) (hρ₁' : ρ₁ < r₂)
    (hρ₂ : r₁ < ρ₂) (hρ₂' : ρ₂ < r₂) :
    laurentCoeff G r ρ₁ = laurentCoeff G r ρ₂ := by
  have hle : ∀ {a b : ℝ}, r₁ < a → a ≤ b → b < r₂ → laurentCoeff G r a = laurentCoeff G r b := by
    intro a b ha hab hb
    have ha0 : 0 < a := lt_of_le_of_lt hr₁ ha
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    rw [laurentCoeff_eq_circleIntegral G r ha0, laurentCoeff_eq_circleIntegral G r hb0]
    congr 1
    have hsub : Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a ⊆ annulus r₁ r₂ := by
      intro z hz
      simp only [Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hz
      exact ⟨lt_of_lt_of_le ha hz.2, lt_of_le_of_lt hz.1 hb⟩
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ G z * z ^ (-r - 1)) (annulus r₁ r₂) := by
      refine hG.mul (fun z hz ↦ (DifferentiableAt.zpow differentiableAt_id (Or.inl ?_)).differentiableWithinAt)
      exact norm_pos_iff.mp (lt_of_le_of_lt hr₁ hz.1)
    have hcont : ContinuousOn (fun z : ℂ ↦ G z * z ^ (-r - 1))
        (Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a) :=
      hdiff.continuousOn.mono hsub
    have hda : ∀ z ∈ (Metric.ball (0 : ℂ) b \ Metric.closedBall (0 : ℂ) a) \ (∅ : Set ℂ),
        DifferentiableAt ℂ (fun z : ℂ ↦ G z * z ^ (-r - 1)) z := by
      intro z hz
      have hzm : z ∈ annulus r₁ r₂ := by
        simp only [Set.diff_empty, Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall,
          dist_zero_right, not_le] at hz
        exact ⟨lt_trans ha hz.2, lt_trans hz.1 hb⟩
      exact hdiff.differentiableAt ((isOpen_annulus r₁ r₂).mem_nhds hzm)
    exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      ha0 hab Set.countable_empty hcont hda).symm
  rcases le_total ρ₁ ρ₂ with h | h
  · exact hle hρ₁ h hρ₂'
  · exact (hle hρ₂ h hρ₁').symm

/-- Radius independence on the punctured plane `ℂˣ = {0}ᶜ`. -/
theorem laurentCoeff_indep_punctured {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    (r : ℤ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    laurentCoeff G r ρ₁ = laurentCoeff G r ρ₂ := by
  have hsub : annulus 0 (max ρ₁ ρ₂ + 1) ⊆ {(0 : ℂ)}ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact norm_pos_iff.mp hz.1
  exact laurentCoeff_indep le_rfl (hG.mono hsub) r hρ₁
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    hρ₂ (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))

/-- Part (b) of Lemma 10.3.1 (Cauchy's estimate): if `‖G z‖ ≤ M` on `‖z‖ = ρ`, then
`‖laurentCoeff G r ρ‖ ≤ ρ ^ (-r) * M`. -/
theorem laurentCoeff_norm_le {G : ℂ → ℂ} {r : ℤ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ = ρ → ‖G z‖ ≤ M) :
    ‖laurentCoeff G r ρ‖ ≤ ρ ^ (-r) * M := by
  unfold laurentCoeff
  rw [norm_mul, norm_div, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hnorm_2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
  rw [hnorm_2pi]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), G (ρ * cexp (θ * I)) * cexp (-I * r * θ)‖ ≤
      M * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_mul]
    have hnorm_e1 : ‖cexp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hnorm_e2 : ‖cexp (-I * r * θ)‖ = 1 := by
      have : -I * (r : ℂ) * (θ : ℂ) = ((-(r : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_z : ‖(ρ : ℂ) * cexp (θ * I)‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm_e1, mul_one]
    rw [hnorm_e2, mul_one]
    exact hbound _ hnorm_z
  rw [sub_zero, abs_of_pos h2pi_pos] at hint
  have hdiv : ρ ^ (-r) / (2 * Real.pi) * (M * (2 * Real.pi)) = ρ ^ (-r) * M := by
    field_simp [h2pi_pos.ne']
  calc ρ ^ (-r) / (2 * Real.pi) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), G (ρ * cexp (θ * I)) * cexp (-I * r * θ)‖
      ≤ ρ ^ (-r) / (2 * Real.pi) * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg (zpow_nonneg hρ.le _) h2pi_pos.le)
    _ = ρ ^ (-r) * M := hdiv

private lemma exists_sphere_bound {r₁ r₂ : ℝ} {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (annulus r₁ r₂)) {ρ : ℝ} (hρ1 : r₁ < ρ) (hρ2 : ρ < r₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ = ρ → ‖G z‖ ≤ M := by
  have hsub : Metric.sphere (0 : ℂ) ρ ⊆ annulus r₁ r₂ := by
    intro z hz
    simp only [Metric.mem_sphere, dist_zero_right] at hz
    exact ⟨hz ▸ hρ1, hz ▸ hρ2⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
  exact le_trans (hC z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)) (le_max_left _ _)

/-- Geometric majorant for Laurent terms on a closed sub-annulus `a ≤ ‖z‖ ≤ b`. -/
theorem laurentCoeff_geom_bound {r₁ r₂ : ℝ} {G : ℂ → ℂ}
    (hr₁ : 0 ≤ r₁) (hG : DifferentiableOn ℂ G (annulus r₁ r₂))
    {ρ a b : ℝ} (hρ1 : r₁ < ρ) (hρ2 : ρ < r₂)
    (ha : r₁ < a) (hab : a ≤ b) (hb : b < r₂) :
    ∃ (u : ℤ → ℝ), Summable u ∧
      ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → ∀ r : ℤ, ‖laurentCoeff G r ρ * z ^ r‖ ≤ u r := by
  let a' := (r₁ + a) / 2
  let b' := (b + r₂) / 2
  have ha'1 : r₁ < a' := by dsimp only [a']; linarith
  have ha'a : a' < a := by dsimp only [a']; linarith
  have ha'2 : a' < r₂ := by dsimp only [a']; linarith
  have hb'1 : r₁ < b' := by dsimp only [b']; linarith
  have hbb' : b < b' := by dsimp only [b']; linarith
  have hb'2 : b' < r₂ := by dsimp only [b']; linarith
  have ha'0 : 0 < a' := lt_of_le_of_lt hr₁ ha'1
  have ha0 : 0 < a := lt_trans ha'0 ha'a
  have hb'0 : 0 < b' := lt_of_lt_of_le ha0 (le_trans hab hbb'.le)
  obtain ⟨M₁, hM₁, hB₁⟩ := exists_sphere_bound hG ha'1 ha'2
  obtain ⟨M₂, hM₂, hB₂⟩ := exists_sphere_bound hG hb'1 hb'2
  set M := max M₁ M₂
  have hM : 0 ≤ M := le_trans hM₁ (le_max_left _ _)
  set u : ℤ → ℝ := fun r ↦ if 0 ≤ r then M * (b / b') ^ r.toNat else M * (a' / a) ^ (-r).toNat
  refine ⟨u, ?_, ?_⟩
  · rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have hlt : b / b' < 1 := (div_lt_one hb'0).mpr hbb'
      have hnn : 0 ≤ b / b' := div_nonneg (le_trans ha0.le hab) hb'0.le
      simpa [u] using (summable_geometric_of_lt_one hnn hlt).mul_left M
    · have hlt : a' / a < 1 := (div_lt_one ha0).mpr ha'a
      have hnn : 0 ≤ a' / a := div_nonneg ha'0.le ha0.le
      have hgeom : Summable (fun n : ℕ ↦ M * (a' / a) ^ n) :=
        (summable_geometric_of_lt_one hnn hlt).mul_left M
      refine hgeom.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      apply hn
      simp [u, hne]
  · intro z hza hzb r
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha0 hza
    rw [norm_mul, norm_zpow]
    by_cases hr : 0 ≤ r
    · simp only [u, if_pos hr]
      rw [laurentCoeff_indep hr₁ hG r hρ1 hρ2 hb'1 hb'2]
      have hc := laurentCoeff_norm_le hb'0 hM₂ hB₂ (r := r)
      have h1 : ‖laurentCoeff G r b'‖ ≤ b' ^ (-r) * M :=
        le_trans hc (mul_le_mul_of_nonneg_left (le_max_right _ _) (zpow_nonneg hb'0.le _))
      have h2 : ‖z‖ ^ r ≤ b ^ r := by
        rw [← Int.toNat_of_nonneg hr, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ hz0.le hzb _
      calc ‖laurentCoeff G r b'‖ * ‖z‖ ^ r
          ≤ (b' ^ (-r) * M) * b ^ r :=
            mul_le_mul h1 h2 (zpow_nonneg hz0.le _) (mul_nonneg (zpow_nonneg hb'0.le _) hM)
        _ = M * (b / b') ^ r.toNat := by
            conv_lhs => rw [← Int.toNat_of_nonneg hr]
            rw [zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv b b', mul_pow, inv_pow]
            ac_rfl
    · simp only [u, if_neg hr]
      rw [laurentCoeff_indep hr₁ hG r hρ1 hρ2 ha'1 ha'2]
      have hc := laurentCoeff_norm_le ha'0 hM₁ hB₁ (r := r)
      have h1 : ‖laurentCoeff G r a'‖ ≤ a' ^ (-r) * M :=
        le_trans hc (mul_le_mul_of_nonneg_left (le_max_left _ _) (zpow_nonneg ha'0.le _))
      have hneg : 0 ≤ -r := by omega
      have h2 : ‖z‖ ^ r ≤ a ^ r := by
        have hinv : ‖z‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 hza
        rw [show r = -((-r).toNat : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
          ← inv_pow, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hz0.le) hinv _
      calc ‖laurentCoeff G r a'‖ * ‖z‖ ^ r
          ≤ (a' ^ (-r) * M) * a ^ r :=
            mul_le_mul h1 h2 (zpow_nonneg hz0.le _) (mul_nonneg (zpow_nonneg ha'0.le _) hM)
        _ = M * (a' / a) ^ (-r).toNat := by
            conv_lhs => rw [show r = -((-r).toNat : ℤ) by omega]
            rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv a' a, mul_pow, inv_pow]
            ac_rfl

/-- Lift a `2π`-periodic continuous function `φ : ℝ → ℂ` to `C(AddCircle (2 * π), ℂ)`. -/
private noncomputable def toAddCircle2Pi {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hp : Function.Periodic φ (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨hp.lift, continuous_coinduced_dom.2 (by
    change Continuous (hp.lift ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)))
    have : hp.lift ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = φ := funext fun x ↦ hp.lift_coe x
    rw [this]; exact hφ)⟩

private lemma fourierCoeff_toAddCircle2Pi [Fact (0 < 2 * Real.pi)] {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hp : Function.Periodic φ (2 * Real.pi)) (n : ℤ) :
    fourierCoeff (toAddCircle2Pi hφ hp) n =
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * cexp (-I * n * θ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [zero_add, Complex.real_smul, smul_eq_mul, one_div]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [fourier_coe_apply]
  simp only [toAddCircle2Pi, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp [h2pi]

/-- Part (c) of Lemma 10.3.1 (pointwise): the Laurent series sums absolutely to `G(z)` on `annulus r₁ r₂`. -/
theorem laurentCoeff_hasSum {r₁ r₂ : ℝ} {G : ℂ → ℂ}
    (hr₁ : 0 ≤ r₁) (hG : DifferentiableOn ℂ G (annulus r₁ r₂))
    {ρ : ℝ} (hρ1 : r₁ < ρ) (hρ2 : ρ < r₂) {z : ℂ} (hz : z ∈ annulus r₁ r₂) :
    Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) ∧
    HasSum (fun r : ℤ ↦ laurentCoeff G r ρ * z ^ r) (G z) := by
  set r₀ := ‖z‖
  have hr₀1 : r₁ < r₀ := hz.1
  have hr₀2 : r₀ < r₂ := hz.2
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt hr₁ hr₀1
  have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  obtain ⟨u, hu, hbound⟩ := laurentCoeff_geom_bound hr₁ hG hρ1 hρ2 hr₀1 le_rfl hr₀2
  have hsumm_norm : Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) :=
    hu.of_nonneg_of_le (fun r ↦ norm_nonneg _) (fun r ↦ hbound z le_rfl le_rfl r)
  refine ⟨hsumm_norm, ?_⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set φ : ℝ → ℂ := fun θ ↦ G (r₀ * cexp (θ * I))
  have hφ_cont : Continuous φ := by
    have hmap : Continuous (fun θ : ℝ ↦ (r₀ : ℂ) * cexp (θ * I)) :=
      continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp)
    refine hG.continuousOn.comp_continuous hmap fun θ ↦ ?_
    have hnorm : ‖(r₀ : ℂ) * cexp (θ * I)‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨hnorm.symm ▸ hr₀1, hnorm.symm ▸ hr₀2⟩
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
    simp only [φ]
    congr 2
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = θ * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set F := toAddCircle2Pi hφ_cont hφ_per
  have hfc : ∀ n : ℤ, fourierCoeff F n = (r₀ : ℂ) ^ n * laurentCoeff G n ρ := fun n ↦ by
    rw [laurentCoeff_indep hr₁ hG n hρ1 hρ2 hr₀1 hr₀2, fourierCoeff_toAddCircle2Pi, laurentCoeff]
    have hinv : (r₀ : ℂ) ^ n * ((r₀ : ℂ) ^ (-n) / (2 * Real.pi : ℂ)) = 1 / (2 * Real.pi : ℂ) := by
      rw [mul_div_assoc', ← zpow_add₀ hr₀c, add_neg_cancel, zpow_zero]
    rw [← mul_assoc, hinv]
  have hfc_summ : Summable (fourierCoeff F) := by
    refine (hsumm_norm.congr fun n ↦ ?_).of_norm
    rw [hfc n, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hr₀_pos.le, mul_comm]
  have hF_sum := hasSum_fourier_series_of_summable hfc_summ
  have heval : HasSum (fun n : ℤ ↦ (fourierCoeff F n • fourier n) (z.arg : AddCircle (2 * Real.pi)))
      (F (z.arg : AddCircle (2 * Real.pi))) :=
    (ContinuousMap.evalCLM ℂ (z.arg : AddCircle (2 * Real.pi))).hasSum hF_sum
  have hF_val : F (z.arg : AddCircle (2 * Real.pi)) = G z := by
    simp only [F, toAddCircle2Pi, ContinuousMap.coe_mk, Function.Periodic.lift_coe, φ, r₀]
    rw [Complex.norm_mul_exp_arg_mul_I]
  rw [hF_val] at heval
  refine heval.congr_fun fun n ↦ ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply, hfc n]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : cexp (2 * Real.pi * I * n * z.arg / (2 * Real.pi : ℝ)) =
      cexp (z.arg * I) ^ n := by
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; field_simp [h2pi]
  rw [hexp, mul_comm ((r₀ : ℂ) ^ n), mul_assoc, ← mul_zpow]
  congr 2
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Part (c) of Lemma 10.3.1 (uniform convergence on compact subsets `K ⊆ annulus r₁ r₂`). -/
theorem laurentCoeff_tendstoUniformlyOn_compact {r₁ r₂ : ℝ} {G : ℂ → ℂ}
    (hr₁ : 0 ≤ r₁) (hG : DifferentiableOn ℂ G (annulus r₁ r₂))
    {ρ : ℝ} (hρ1 : r₁ < ρ) (hρ2 : ρ < r₂) {K : Set ℂ} (hK : IsCompact K)
    (hKA : K ⊆ annulus r₁ r₂) :
    TendstoUniformlyOn
      (fun (s : Finset ℤ) z ↦ ∑ r ∈ s, laurentCoeff G r ρ * z ^ r) G atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  obtain ⟨z₁, hz₁K, hz₁min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  obtain ⟨z₂, hz₂K, hz₂max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have ha : r₁ < ‖z₁‖ := (hKA hz₁K).1
  have hab : ‖z₁‖ ≤ ‖z₂‖ := hz₁min hz₂K
  have hb : ‖z₂‖ < r₂ := (hKA hz₂K).2
  obtain ⟨u, hu, hbound⟩ := laurentCoeff_geom_bound hr₁ hG hρ1 hρ2 ha hab hb
  have hunif := tendstoUniformlyOn_tsum hu (f := fun r z ↦ laurentCoeff G r ρ * z ^ r)
    (s := K) (fun r z hz ↦ hbound z (hz₁min hz) (hz₂max hz) r)
  refine hunif.congr_right fun z hz ↦ ?_
  exact (laurentCoeff_hasSum hr₁ hG hρ1 hρ2 (hKA hz)).2.tsum_eq

/-- Part (c) on the punctured plane `ℂˣ = {0}ᶜ`. -/
theorem laurentCoeff_hasSum_punctured {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) ∧
    HasSum (fun r : ℤ ↦ laurentCoeff G r ρ * z ^ r) (G z) := by
  have hsub : annulus 0 (max ρ ‖z‖ + 1) ⊆ {(0 : ℂ)}ᶜ := fun w hw ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact norm_pos_iff.mp hw.1
  exact laurentCoeff_hasSum le_rfl (hG.mono hsub) hρ
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    ⟨norm_pos_iff.mpr hz, lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩

/-- Orthogonality of complex exponentials on `[0, 2π]`. -/
private lemma integral_exp_I_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), cexp (I * k * θ) = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · rw [if_neg hk]
    have hc : I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    set F : ℝ → ℂ := fun θ ↦ cexp (I * k * θ) / (I * k)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (cexp (I * k * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ I * (k : ℂ) * (t : ℂ)) (I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (k : ℂ))
      have h2 := (h1.cexp).div_const (I * (k : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun θ : ℝ ↦ cexp (I * k * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.cexp (continuous_const.mul continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : cexp (I * k * (2 * Real.pi : ℂ)) = 1 := by
      rw [show I * (k : ℂ) * (2 * Real.pi : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp only [F, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, h2pi, sub_self]

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t))]
    · rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    · have hfun : (∑ i ∈ t, f i) = fun x ↦ ∑ i ∈ t, f i x := funext fun x ↦ Finset.sum_apply x t f
      rw [← hfun]
      exact IntervalIntegrable.sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Part (d) of Lemma 10.3.1 (uniqueness from uniform convergence of symmetric partial sums on
the circle `‖z‖ = ρ`). -/
theorem laurentCoeff_unique {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℤ → ℂ}
    (hunif : TendstoUniformlyOn
      (fun (N : ℕ) (z : ℂ) ↦ ∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * z ^ r)
      G atTop (Metric.sphere (0 : ℂ) ρ))
    (m : ℤ) : a m = laurentCoeff G m ρ := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG_cont : ContinuousOn G (Metric.sphere (0 : ℂ) ρ) := by
    refine hunif.continuousOn (Filter.Frequently.of_forall fun N ↦ ?_)
    have hsum : ∀ s : Finset ℤ,
        ContinuousOn (fun z : ℂ ↦ ∑ r ∈ s, a r * z ^ r) (Metric.sphere (0 : ℂ) ρ) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert r t hrt ih =>
        simp_rw [Finset.sum_insert hrt]
        refine (ContinuousOn.mul continuousOn_const ?_).add ih
        refine ContinuousOn.zpow₀ continuousOn_id r fun z hz ↦ Or.inl ?_
        simp only [Metric.mem_sphere, dist_zero_right] at hz
        exact norm_pos_iff.mp (hz.symm ▸ hρ)
    exact hsum _
  have hG_int : IntervalIntegrable (fun θ : ℝ ↦ G (ρ * cexp (θ * I)) * cexp (-I * m * θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have h1 : Continuous (fun θ : ℝ ↦ G (ρ * cexp (θ * I))) := by
      refine hG_cont.comp_continuous (continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp))
        fun θ ↦ ?_
      simp only [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : Continuous (fun θ : ℝ ↦ cexp (-I * m * θ)) :=
      (continuous_const.mul continuous_ofReal).cexp
    exact (h1.mul h2).intervalIntegrable _ _
  have hI_tendsto : Tendsto
      (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) * cexp (-I * m * θ))
      atTop (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi),
        G (ρ * cexp (θ * I)) * cexp (-I * m * θ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (4 * Real.pi) := div_pos hε (by positivity)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif (ε / (4 * Real.pi)) hε')
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hS_int : IntervalIntegrable
        (fun θ : ℝ ↦ (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) *
          cexp (-I * m * θ)) MeasureTheory.volume 0 (2 * Real.pi) := by
      have hc : Continuous (fun θ : ℝ ↦
          (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) *
            cexp (-I * m * θ)) := by
        have hsum_cont : ∀ s : Finset ℤ, Continuous (fun θ : ℝ ↦
            ∑ r ∈ s, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert r t hrt ih =>
            simp_rw [Finset.sum_insert hrt]
            refine (continuous_const.mul ?_).add ih
            exact Continuous.zpow₀ (continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp)) r
              fun θ ↦ Or.inl (mul_ne_zero hρc (Complex.exp_ne_zero _))
        exact (hsum_cont _).mul ((continuous_const.mul continuous_ofReal).cexp)
      exact hc.intervalIntegrable _ _
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hS_int hG_int]
    have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) * cexp (-I * m * θ) -
          G (ρ * cexp (θ * I)) * cexp (-I * m * θ))‖ ≤
        (ε / (4 * Real.pi)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [← sub_mul, norm_mul]
      have he : ‖cexp (-I * m * θ)‖ = 1 := by
        rw [show -I * (m : ℂ) * (θ : ℂ) = ((-(m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he, mul_one]
      have hmem : (ρ : ℂ) * cexp (θ * I) ∈ Metric.sphere (0 : ℂ) ρ := by
        simp only [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hdist := hN₀ N hN _ hmem
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist.le
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    have hhalf : (ε / (4 * Real.pi)) * (2 * Real.pi) = ε / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hI_ev : ∀ N : ℕ, m.natAbs ≤ N →
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) * cexp (-I * m * θ)) =
      a m * (ρ : ℂ) ^ m * (2 * Real.pi : ℂ) := by
    intro N hN
    have hrew : ∀ θ : ℝ,
        (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) * cexp (-I * m * θ) =
        ∑ r ∈ Finset.Icc (-(N : ℤ)) N, (a r * (ρ : ℂ) ^ r) * cexp (I * (r - m : ℤ) * θ) := by
      intro θ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_zpow, ← Complex.exp_int_mul]
      have hexp : cexp ((r : ℂ) * (θ * I)) * cexp (-I * m * θ) = cexp (I * (r - m : ℤ) * θ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc a r * ((ρ : ℂ) ^ r * cexp ((r : ℂ) * (θ * I))) * cexp (-I * m * θ)
          = (a r * (ρ : ℂ) ^ r) * (cexp ((r : ℂ) * (θ * I)) * cexp (-I * m * θ)) := by ring
        _ = (a r * (ρ : ℂ) ^ r) * cexp (I * (r - m : ℤ) * θ) := by rw [hexp]
    simp_rw [hrew]
    rw [intervalIntegral_finset_sum_complex]
    · have hterm : ∀ r ∈ Finset.Icc (-(N : ℤ)) N,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (a r * (ρ : ℂ) ^ r) * cexp (I * (r - m : ℤ) * θ)) =
          if r = m then a m * (ρ : ℂ) ^ m * (2 * Real.pi : ℂ) else 0 := by
        intro r _
        rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul (r - m)]
        by_cases hrm : r = m
        · subst hrm; simp
        · have : r - m ≠ 0 := sub_ne_zero.mpr hrm
          simp [hrm, this]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : m ∈ Finset.Icc (-(N : ℤ)) N := by
        rw [Finset.mem_Icc]
        omega
      rw [if_pos hmem]
    · intro r _
      exact (continuous_const.mul ((continuous_const.mul continuous_ofReal).cexp)).intervalIntegrable _ _
  have hconst : Tendsto
      (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * ((ρ : ℂ) * cexp (θ * I)) ^ r) * cexp (-I * m * θ))
      atTop (nhds (a m * (ρ : ℂ) ^ m * (2 * Real.pi : ℂ))) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨m.natAbs, fun N hN ↦ (hI_ev N hN).symm⟩)
  have heq : a m * (ρ : ℂ) ^ m * (2 * Real.pi : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G (ρ * cexp (θ * I)) * cexp (-I * m * θ) :=
    tendsto_nhds_unique hconst hI_tendsto
  unfold laurentCoeff
  rw [← heq]
  have hinv : (ρ : ℂ) ^ (-m) * (ρ : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ hρc, neg_add_cancel, zpow_zero]
  calc a m = a m * ((ρ : ℂ) ^ (-m) * (ρ : ℂ) ^ m) := by rw [hinv, mul_one]
    _ = ((ρ : ℂ) ^ (-m) / (2 * Real.pi : ℂ)) * (a m * (ρ : ℂ) ^ m * (2 * Real.pi : ℂ)) := by
      field_simp [h2pi]

/-- Uniqueness of Laurent coefficients from an absolutely summable Laurent series on `‖z‖ = ρ`. -/
theorem laurentCoeff_unique_of_hasSum {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℤ → ℂ}
    (hsumm : Summable (fun r : ℤ ↦ ‖a r‖ * ρ ^ r))
    (hsum : ∀ z : ℂ, ‖z‖ = ρ → HasSum (fun r : ℤ ↦ a r * z ^ r) (G z))
    (m : ℤ) : a m = laurentCoeff G m ρ := by
  refine laurentCoeff_unique hρ ?_ m
  have hbound : ∀ (r : ℤ) (z : ℂ), z ∈ Metric.sphere (0 : ℂ) ρ → ‖a r * z ^ r‖ ≤ ‖a r‖ * ρ ^ r := by
    intro r z hz
    simp only [Metric.mem_sphere, dist_zero_right] at hz
    rw [norm_mul, norm_zpow, hz]
  have hunif_fin := tendstoUniformlyOn_tsum hsumm hbound
  have hunif_G : TendstoUniformlyOn (fun (s : Finset ℤ) z ↦ ∑ r ∈ s, a r * z ^ r)
      G atTop (Metric.sphere (0 : ℂ) ρ) :=
    hunif_fin.congr_right fun z hz ↦ (hsum z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)).tsum_eq
  rw [Metric.tendstoUniformlyOn_iff] at hunif_G ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_G ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.sup Int.natAbs, fun N hN z hz ↦ ?_⟩
  refine hs₀ (Finset.Icc (-(N : ℤ)) N) ?_ z hz
  intro r hr
  rw [Finset.mem_Icc]
  have hle : r.natAbs ≤ s₀.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hr
  omega

/-- Part (e), rule 1: `c_r(G(q ·)) = q^r c_r(G)` on `ℂˣ`. -/
theorem laurentCoeff_comp_mul {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    {q : ℂ} (hq : q ≠ 0) (r : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    laurentCoeff (fun z ↦ G (q * z)) r ρ = q ^ r * laurentCoeff G r ρ := by
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqρ : 0 < ‖q‖ * ρ := mul_pos hqnorm hρ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hqn_c : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqnorm.ne'
  rw [laurentCoeff_indep_punctured hG r hρ hqρ]
  unfold laurentCoeff
  set f : ℝ → ℂ := fun θ ↦ G ((‖q‖ * ρ : ℝ) * cexp (θ * I)) * cexp (-I * r * θ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f]
    have h1 : cexp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = cexp (θ * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = θ * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : cexp (-I * (r : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) = cexp (-I * r * θ) := by
      rw [show -I * (r : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            -I * r * θ + ((-r : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [h1, h2]
  have hint_rew : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      G (q * (ρ * cexp (θ * I))) * cexp (-I * r * θ)) =
      cexp (I * r * q.arg) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + q.arg)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      rw [intervalIntegral.integral_comp_add_right f q.arg, zero_add]
      simpa [add_comm] using hf_per.intervalIntegral_add_eq q.arg 0
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    congr 1; funext θ
    simp only [f]
    have hqz : q * ((ρ : ℂ) * cexp (θ * I)) =
        ((‖q‖ * ρ : ℝ) : ℂ) * cexp (((θ + q.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
      push_cast
      rw [show ((θ : ℂ) + (q.arg : ℂ)) * I = θ * I + q.arg * I by ring, Complex.exp_add]
      ring
    have hexp : cexp (I * r * q.arg) * cexp (-I * r * ((θ + q.arg : ℝ) : ℂ)) =
        cexp (-I * r * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hqz]
    calc G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (((θ + q.arg : ℝ) : ℂ) * I)) * cexp (-I * r * θ)
        = G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (((θ + q.arg : ℝ) : ℂ) * I)) *
            (cexp (I * r * q.arg) * cexp (-I * r * ((θ + q.arg : ℝ) : ℂ))) := by rw [hexp]
      _ = cexp (I * r * q.arg) *
            (G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (((θ + q.arg : ℝ) : ℂ) * I)) *
              cexp (-I * r * ((θ + q.arg : ℝ) : ℂ))) := by ring
  rw [hint_rew]
  have hqr : q ^ r = (‖q‖ : ℂ) ^ r * cexp (I * r * q.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
    rw [mul_zpow, ← Complex.exp_int_mul]
    congr 2; ring
  have hcast : ((‖q‖ * ρ : ℝ) : ℂ) ^ (-r) = (‖q‖ : ℂ) ^ (-r) * (ρ : ℂ) ^ (-r) := by
    push_cast; rw [mul_zpow]
  have hcancel : (‖q‖ : ℂ) ^ r * (‖q‖ : ℂ) ^ (-r) = 1 := by
    rw [← zpow_add₀ hqn_c, add_neg_cancel, zpow_zero]
  rw [hqr, hcast]
  simp only [f]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc ((ρ : ℂ) ^ (-r) / (2 * Real.pi : ℂ)) * (cexp (I * r * q.arg) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (θ * I)) * cexp (-I * r * θ))
      = ((‖q‖ : ℂ) ^ r * (‖q‖ : ℂ) ^ (-r)) * (((ρ : ℂ) ^ (-r) / (2 * Real.pi : ℂ)) *
          (cexp (I * r * q.arg) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (θ * I)) * cexp (-I * r * θ))) := by
        rw [hcancel, one_mul]
    _ = (‖q‖ : ℂ) ^ r * cexp (I * r * q.arg) *
          ((‖q‖ : ℂ) ^ (-r) * (ρ : ℂ) ^ (-r) / (2 * Real.pi : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              G (((‖q‖ * ρ : ℝ) : ℂ) * cexp (θ * I)) * cexp (-I * r * θ)) := by
        field_simp [h2pi]

/-- Part (e), rule 2: `c_r(z^k G(z)) = c_{r - k}(G)`. -/
theorem laurentCoeff_mul_zpow (G : ℂ → ℂ) (k r : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    laurentCoeff (fun z ↦ z ^ k * G z) r ρ = laurentCoeff G (r - k) ρ := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold laurentCoeff
  have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((ρ : ℂ) * cexp (θ * I)) ^ k * G ((ρ : ℂ) * cexp (θ * I))) * cexp (-I * r * θ)) =
      (ρ : ℂ) ^ k * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        G ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * (r - k : ℤ) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ
    rw [mul_zpow, ← Complex.exp_int_mul]
    have hexp : cexp ((k : ℂ) * (θ * I)) * cexp (-I * r * θ) = cexp (-I * (r - k : ℤ) * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((ρ : ℂ) ^ k * cexp ((k : ℂ) * (θ * I)) * G ((ρ : ℂ) * cexp (θ * I))) * cexp (-I * r * θ)
        = (ρ : ℂ) ^ k * (G ((ρ : ℂ) * cexp (θ * I)) * (cexp ((k : ℂ) * (θ * I)) * cexp (-I * r * θ))) := by
          ring
      _ = (ρ : ℂ) ^ k * (G ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * (r - k : ℤ) * θ)) := by rw [hexp]
  rw [hint, ← mul_assoc, div_mul_eq_mul_div, ← zpow_add₀ hρc, show -r + k = -(r - k) by omega]

/-- Part (e), rule 3: `c_r(G(z⁻¹)) = c_{-r}(G)` on `ℂˣ`. -/
theorem laurentCoeff_comp_inv {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    (r : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    laurentCoeff (fun z ↦ G z⁻¹) r ρ = laurentCoeff G (-r) ρ := by
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  rw [laurentCoeff_indep_punctured hG (-r) hρ hρinv]
  unfold laurentCoeff
  set f : ℝ → ℂ := fun θ ↦ G ((ρ⁻¹ : ℝ) * cexp (θ * I)) * cexp (-I * (-r : ℤ) * θ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f]
    have h1 : cexp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = cexp (θ * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = θ * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : cexp (-I * ((-r : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        cexp (-I * (-r : ℤ) * θ) := by
      rw [show -I * ((-r : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            -I * (-r : ℤ) * θ + (r : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [h1, h2]
  have hint_rew : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      G (((ρ : ℂ) * cexp (θ * I))⁻¹) * cexp (-I * r * θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (-θ)) =
        ∫ θ in (-(2 * Real.pi) : ℝ)..0, f θ := by
      simp
    have hper_eq : (∫ θ in (-(2 * Real.pi) : ℝ)..0, f θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      simpa [neg_add_cancel, zero_add] using hf_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    rw [← hper_eq, ← hneg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f]
    have hinv : ((ρ : ℂ) * cexp (θ * I))⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * cexp (((-θ : ℝ) : ℂ) * I) := by
      rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
      congr 2; push_cast; ring
    have hexp : cexp (-I * r * θ) = cexp (-I * (-r : ℤ) * ((-θ : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hinv, hexp]
  rw [hint_rew]
  have hpow : (ρ : ℂ) ^ (-r) = ((ρ⁻¹ : ℝ) : ℂ) ^ (-(-r)) := by
    rw [neg_neg, Complex.ofReal_inv, inv_zpow, zpow_neg]
  rw [hpow]

/-- **Lemma 10.3.1** (`p9:lem:laurent`). Laurent expansion on an annulus `r₁ < ‖z‖ < r₂` (parts (a)–(e)):
- (a) Radius independence of `laurentCoeff G r ρ`;
- (b) Cauchy's estimate `‖c_r(G; ρ)‖ ≤ ρ^{-r} M`;
- (c) Absolute convergence to `G(z)` and uniform convergence on compact subsets `K ⊆ annulus r₁ r₂`;
- (d) Uniqueness of Laurent coefficients from uniform convergence of symmetric partial sums on `‖z‖ = ρ`;
- (e) Transformation rules on `ℂˣ` under `z ↦ qz`, `z ↦ z^k G(z)`, and `z ↦ G(z⁻¹)`. -/
theorem laurent_expansion_annulus :
    (∀ {r₁ r₂ : ℝ} {G : ℂ → ℂ}, 0 ≤ r₁ → DifferentiableOn ℂ G (annulus r₁ r₂) →
      ∀ (r : ℤ) {ρ₁ ρ₂ : ℝ}, r₁ < ρ₁ → ρ₁ < r₂ → r₁ < ρ₂ → ρ₂ < r₂ →
        laurentCoeff G r ρ₁ = laurentCoeff G r ρ₂) ∧
    (∀ {G : ℂ → ℂ} {r : ℤ} {ρ M : ℝ}, 0 < ρ → 0 ≤ M →
      (∀ z : ℂ, ‖z‖ = ρ → ‖G z‖ ≤ M) → ‖laurentCoeff G r ρ‖ ≤ ρ ^ (-r) * M) ∧
    (∀ {r₁ r₂ : ℝ} {G : ℂ → ℂ}, 0 ≤ r₁ → DifferentiableOn ℂ G (annulus r₁ r₂) →
      ∀ {ρ : ℝ}, r₁ < ρ → ρ < r₂ →
        (∀ z ∈ annulus r₁ r₂,
          Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) ∧
          HasSum (fun r : ℤ ↦ laurentCoeff G r ρ * z ^ r) (G z)) ∧
        (∀ {K : Set ℂ}, IsCompact K → K ⊆ annulus r₁ r₂ →
          TendstoUniformlyOn
            (fun (s : Finset ℤ) z ↦ ∑ r ∈ s, laurentCoeff G r ρ * z ^ r) G atTop K)) ∧
    (∀ {G : ℂ → ℂ} {ρ : ℝ} {a : ℤ → ℂ}, 0 < ρ →
      TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) ↦ ∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * z ^ r)
        G atTop (Metric.sphere (0 : ℂ) ρ) →
      ∀ m : ℤ, a m = laurentCoeff G m ρ) ∧
    (∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G {(0 : ℂ)}ᶜ → ∀ {ρ : ℝ}, 0 < ρ →
      (∀ {q : ℂ}, q ≠ 0 → ∀ r : ℤ,
        laurentCoeff (fun z ↦ G (q * z)) r ρ = q ^ r * laurentCoeff G r ρ) ∧
      (∀ k r : ℤ, laurentCoeff (fun z ↦ z ^ k * G z) r ρ = laurentCoeff G (r - k) ρ) ∧
      (∀ r : ℤ, laurentCoeff (fun z ↦ G z⁻¹) r ρ = laurentCoeff G (-r) ρ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ G hr₁ hG r ρ₁ ρ₂ hρ₁ hρ₁' hρ₂ hρ₂'
    exact laurentCoeff_indep hr₁ hG r hρ₁ hρ₁' hρ₂ hρ₂'
  · intro G r ρ M hρ hM hb
    exact laurentCoeff_norm_le hρ hM hb
  · intro r₁ r₂ G hr₁ hG ρ hρ1 hρ2
    exact ⟨fun _ hz ↦ laurentCoeff_hasSum hr₁ hG hρ1 hρ2 hz,
      fun hK hKA ↦ laurentCoeff_tendstoUniformlyOn_compact hr₁ hG hρ1 hρ2 hK hKA⟩
  · intro G ρ a hρ hu m
    exact laurentCoeff_unique hρ hu m
  · intro G hG ρ hρ
    exact ⟨fun hq r ↦ laurentCoeff_comp_mul hG hq r hρ,
      fun k r ↦ laurentCoeff_mul_zpow _ k r hρ,
      fun r ↦ laurentCoeff_comp_inv hG r hρ⟩

/-! ### Lemma 10.3.2 — Quasi-periodic rigidity (negative degree and degree 0) -/

theorem laurentCoeff_congr_sphere {F G : ℂ → ℂ} (r : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z : ℂ, ‖z‖ = ρ → F z = G z) :
    laurentCoeff F r ρ = laurentCoeff G r ρ := by
  unfold laurentCoeff
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hnorm : ‖(ρ : ℂ) * cexp (θ * I)‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [h _ hnorm]

theorem laurentCoeff_const_mul (C : ℂ) (G : ℂ → ℂ) (r : ℤ) (ρ : ℝ) :
    laurentCoeff (fun z ↦ C * G z) r ρ = C * laurentCoeff G r ρ := by
  unfold laurentCoeff
  have hrew : (fun θ : ℝ ↦ C * G ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * r * θ)) =
      fun θ : ℝ ↦ C * (G ((ρ : ℂ) * cexp (θ * I)) * cexp (-I * r * θ)) := by
    funext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  ring

/-- Strict injectivity of `r ↦ q ^ r` on `ℤ` when `0 < ‖q‖ < 1`. -/
lemma zpow_injective_of_norm_lt_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {r₁ r₂ : ℤ} (h : q ^ r₁ = q ^ r₂) : r₁ = r₂ := by
  have hnorm : ‖q‖ ^ r₁ = ‖q‖ ^ r₂ := by
    simpa only [norm_zpow] using congrArg norm h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1 |>.mpr hlt
    linarith
  · have := zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1 |>.mpr hgt
    linarith

/-- **Lemma 10.3.2** (`p9:lem:rigid`). No theta functions of negative degree; degree `0` rigidity.
Let `0 < ‖q‖ < 1`, `C ≠ 0`, `m : ℕ`, and `G` holomorphic on `ℂˣ` with `G(qz) = C z^m G(z)`.
- (a) If `m ≥ 1`, then `G ≡ 0` on `ℂˣ`.
- (b) If `m = 0`, then either `G ≡ 0` on `ℂˣ`, or there exist a unique `r₀ : ℤ` with `q^r₀ = C`
  and `c ≠ 0` such that `G(z) = c z^r₀` for all `z ≠ 0`. -/
theorem quasi_periodic_rigidity {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0)
    {m : ℕ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → G (q * z) = C * z ^ (m : ℤ) * G z) :
    (1 ≤ m → ∀ z : ℂ, z ≠ 0 → G z = 0) ∧
    (m = 0 →
      (∀ z : ℂ, z ≠ 0 → G z = 0) ∨
      ∃ (r₀ : ℤ) (c : ℂ), c ≠ 0 ∧ q ^ r₀ = C ∧
        (∀ r : ℤ, q ^ r = C → r = r₀) ∧
        (∀ z : ℂ, z ≠ 0 → G z = c * z ^ r₀)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hCnorm : 0 < ‖C‖ := norm_pos_iff.mpr hC
  set c : ℤ → ℂ := fun r ↦ laurentCoeff G r 1
  have hrec : ∀ r : ℤ, q ^ r * c r = C * c (r - m) := fun r ↦ by
    have h1 := laurentCoeff_comp_mul hG hqne r one_pos
    have h2 : laurentCoeff (fun z ↦ G (q * z)) r 1 =
        laurentCoeff (fun z ↦ C * (z ^ (m : ℤ) * G z)) r 1 := by
      refine laurentCoeff_congr_sphere r one_pos fun z hz ↦ ?_
      rw [hfe z (norm_pos_iff.mp (hz.symm ▸ one_pos)), mul_assoc]
    rw [h2, laurentCoeff_const_mul, laurentCoeff_mul_zpow _ (m : ℤ) r one_pos] at h1
    exact h1.symm
  constructor
  · intro hm
    have hzero : ∀ r : ℤ, c r = 0 := by
      intro r
      by_contra hcr
      have hstep : ∀ s : ℤ, c (s - m) = C⁻¹ * q ^ s * c s := fun s ↦ by
        have hs := hrec s
        calc c (s - m) = C⁻¹ * (C * c (s - m)) := by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
          _ = C⁻¹ * (q ^ s * c s) := by rw [← hs]
          _ = C⁻¹ * q ^ s * c s := by ring
      have hne_seq : ∀ k : ℕ, c (r - (k : ℤ) * m) ≠ 0 := by
        intro k
        induction k with
        | zero => simpa using hcr
        | succ k ih =>
          rw [show r - ((k + 1 : ℕ) : ℤ) * m = (r - (k : ℤ) * m) - m by push_cast; ring, hstep]
          exact mul_ne_zero (mul_ne_zero (inv_ne_zero hC) (zpow_ne_zero _ hqne)) ih
      have hinv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 2 * ‖C‖ ≤ (‖q‖⁻¹) ^ N₀ := by
        have ht : Tendsto (fun n : ℕ ↦ (‖q‖⁻¹) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hinv_gt
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (2 * ‖C‖))
        exact ⟨N₀, hN₀ N₀ le_rfl⟩
      set k₀ : ℕ := N₀ + r.natAbs
      have hge_k0 : ∀ k : ℕ, k₀ ≤ k → 2 * ‖C‖ ≤ ‖q‖ ^ (r - (k : ℤ) * m) := by
        intro k hk
        have hexp : (N₀ : ℤ) ≤ (k : ℤ) * m - r := by
          have hk1 : (N₀ : ℤ) + (r.natAbs : ℤ) ≤ (k : ℤ) := by omega
          have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
          have hmul : (k : ℤ) * 1 ≤ (k : ℤ) * (m : ℤ) :=
            mul_le_mul_of_nonneg_left hm1 (Int.natCast_nonneg k)
          have hr_le : r ≤ (r.natAbs : ℤ) := Int.le_natAbs
          linarith
        have h1 : (‖q‖⁻¹) ^ N₀ ≤ (‖q‖⁻¹) ^ ((k : ℤ) * m - r) := by
          rw [← zpow_natCast]
          exact zpow_le_zpow_right₀ hinv_gt.le hexp
        have h2 : (‖q‖⁻¹) ^ ((k : ℤ) * m - r) = ‖q‖ ^ (r - (k : ℤ) * m) := by
          rw [inv_zpow, ← zpow_neg]; congr 1; ring
        linarith
      have hdouble : ∀ j : ℕ, (2 : ℝ) ^ j * ‖c (r - (k₀ : ℤ) * m)‖ ≤
          ‖c (r - ((k₀ + j : ℕ) : ℤ) * m)‖ := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have heq : r - ((k₀ + (j + 1) : ℕ) : ℤ) * m =
              (r - ((k₀ + j : ℕ) : ℤ) * m) - m := by push_cast; ring
          rw [heq, hstep, norm_mul, norm_mul, norm_inv, norm_zpow]
          have hqge := hge_k0 (k₀ + j) (Nat.le_add_right k₀ j)
          have hfac : (2 : ℝ) ≤ ‖C‖⁻¹ * ‖q‖ ^ (r - ((k₀ + j : ℕ) : ℤ) * m) := by
            rw [← div_eq_inv_mul, le_div_iff₀ hCnorm]
            exact hqge
          calc (2 : ℝ) ^ (j + 1) * ‖c (r - (k₀ : ℤ) * m)‖
              = 2 * ((2 : ℝ) ^ j * ‖c (r - (k₀ : ℤ) * m)‖) := by rw [pow_succ']; ring
            _ ≤ (‖C‖⁻¹ * ‖q‖ ^ (r - ((k₀ + j : ℕ) : ℤ) * m)) *
                  ‖c (r - ((k₀ + j : ℕ) : ℤ) * m)‖ :=
                mul_le_mul hfac ih (mul_nonneg (by positivity) (norm_nonneg _)) (by positivity)
      have hsub : annulus 0 2 ⊆ {(0 : ℂ)}ᶜ := fun w hw ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact norm_pos_iff.mp hw.1
      obtain ⟨M, hM, hB⟩ := exists_sphere_bound (hG.mono hsub) zero_lt_one (by norm_num : (1 : ℝ) < 2)
      have hc_bound : ∀ s : ℤ, ‖c s‖ ≤ M := fun s ↦ by
        simpa [c, one_zpow] using laurentCoeff_norm_le one_pos hM hB (r := s)
      have hpos0 : 0 < ‖c (r - (k₀ : ℤ) * m)‖ := norm_pos_iff.mpr (hne_seq k₀)
      have ht2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (ht2.eventually_gt_atTop (M / ‖c (r - (k₀ : ℤ) * m)‖))
      have hgt : M < (2 : ℝ) ^ j * ‖c (r - (k₀ : ℤ) * m)‖ := (div_lt_iff₀ hpos0).mp (hj j le_rfl)
      linarith [hdouble j, hc_bound (r - ((k₀ + j : ℕ) : ℤ) * m)]
    intro z hz
    have hsum := (laurentCoeff_hasSum_punctured hG one_pos hz).2
    have hfun : (fun r : ℤ ↦ laurentCoeff G r 1 * z ^ r) = fun _ ↦ (0 : ℂ) := by
      funext r
      have hr0 : laurentCoeff G r 1 = 0 := hzero r
      simp [hr0]
    rw [hfun] at hsum
    exact hsum.unique hasSum_zero
  · intro hm
    subst hm
    by_cases hall : ∀ r : ℤ, c r = 0
    · left
      intro z hz
      have hsum := (laurentCoeff_hasSum_punctured hG one_pos hz).2
      have hfun : (fun r : ℤ ↦ laurentCoeff G r 1 * z ^ r) = fun _ ↦ (0 : ℂ) := by
        funext r
        have hr0 : laurentCoeff G r 1 = 0 := hall r
        simp [hr0]
      rw [hfun] at hsum
      exact hsum.unique hasSum_zero
    · right
      push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      have hqr₀ : q ^ r₀ = C := by
        have h0 := hrec r₀
        simp only [Nat.cast_zero, sub_zero] at h0
        exact mul_right_cancel₀ hr₀ h0
      have huniq : ∀ r : ℤ, q ^ r = C → r = r₀ := fun r hr ↦
        zpow_injective_of_norm_lt_one hq0 hq1 (hr.trans hqr₀.symm)
      have hother : ∀ r : ℤ, r ≠ r₀ → c r = 0 := fun r hr ↦ by
        have h0 := hrec r
        simp only [Nat.cast_zero, sub_zero] at h0
        have hsub : (q ^ r - C) * c r = 0 := by linear_combination h0
        have hne : q ^ r - C ≠ 0 := sub_ne_zero.mpr fun h ↦ hr (huniq r h)
        exact (mul_eq_zero.mp hsub).resolve_left hne
      refine ⟨r₀, c r₀, hr₀, hqr₀, huniq, fun z hz ↦ ?_⟩
      have hsum := (laurentCoeff_hasSum_punctured hG one_pos hz).2
      have hite : (fun r : ℤ ↦ laurentCoeff G r 1 * z ^ r) =
          fun r : ℤ ↦ if r = r₀ then c r₀ * z ^ r₀ else 0 := by
        funext r
        by_cases h : r = r₀
        · subst h; simp [c]
        · simp [c, h, hother r h]
      rw [hite] at hsum
      exact hsum.unique (hasSum_ite_eq r₀ (c r₀ * z ^ r₀))

/-! ### Lemma 10.3.3 — Laurent coefficients under `F(qz) = C z^{-n} F(z)` -/

/-- The quotient/remainder bijection `Fin n × ℤ ≃ ℤ` for `n ≥ 1`. -/
private def finIntEquivInt (n : ℕ) (hn : 1 ≤ n) : Fin n × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) + p.2 * (n : ℤ)
  invFun m :=
    (⟨(m % (n : ℤ)).toNat, by
      have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
      omega⟩, m / (n : ℤ))
  left_inv p := by
    ext
    · simp only
      have hr0 : 0 ≤ (p.1 : ℤ) := Int.natCast_nonneg _
      have hrn : (p.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr p.1.isLt
      have hmod : ((p.1 : ℤ) + p.2 * (n : ℤ)) % (n : ℤ) = (p.1 : ℤ) := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrn]
      rw [hmod, Int.toNat_natCast]
    · simp only
      have hr0 : 0 ≤ (p.1 : ℤ) := Int.natCast_nonneg _
      have hrn : (p.1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr p.1.isLt
      have hdiv : ((p.1 : ℤ) + p.2 * (n : ℤ)) / (n : ℤ) = p.2 := by
        rw [Int.add_mul_ediv_right _ _ (by omega : (n : ℤ) ≠ 0), Int.ediv_eq_zero_of_lt hr0 hrn,
          zero_add]
      exact hdiv
  right_inv m := by
    simp only
    have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
    rw [Int.toNat_of_nonneg hnn, mul_comm (m / (n : ℤ)) (n : ℤ)]
    exact Int.emod_add_mul_ediv m (n : ℤ)

private lemma sum_range_odd_pair (m : ℕ) (T : ℕ → ℂ) :
    ∑ r ∈ Finset.range (2 * m + 1), T r =
      T 0 + (∑ r ∈ Finset.Icc 1 m, T r + ∑ r ∈ Finset.Icc 1 m, T (2 * m + 1 - r)) := by
  rw [Finset.sum_range_succ']
  have hrange : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [hrange, Finset.sum_union hdisj, add_comm _ (T 0)]
  have h1 : ∑ x ∈ Finset.range m, T (x + 1) = ∑ r ∈ Finset.Icc 1 m, T r := by
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun r ↦ r - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
    · intro k _; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro k _; rfl
  have h2 : ∑ x ∈ Finset.Ico m (2 * m), T (x + 1) = ∑ r ∈ Finset.Icc 1 m, T (2 * m + 1 - r) := by
    refine Finset.sum_nbij' (fun k ↦ 2 * m - k) (fun r ↦ 2 * m - r) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
  rw [h1, h2]

private lemma int_tri_add_one (k : ℤ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  have hdvd : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by ring⟩
  have hrew : (k + 1) * k = k * (k - 1) + 2 * k := by ring
  rw [hrew, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- **Lemma 10.3.3** (`p9:lem:coef`). Laurent coefficients and theta basis expansion under
`F(qz) = C z^{-n} F(z)` (Hickerson Thm. 1.8(a),(b)). -/
theorem coef_functional_equation {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → F (q * z) = C * z ^ (-(n : ℤ)) * F z) :
    (∀ r : ℤ, laurentCoeff F (r + n) 1 = C⁻¹ * q ^ r * laurentCoeff F r 1) ∧
    (∀ z : ℂ, z ≠ 0 →
      F z = ∑ r ∈ Finset.range n,
        laurentCoeff F r 1 * z ^ (r : ℤ) * j (-C⁻¹ * q ^ (r : ℤ) * z ^ n) (q ^ n)) ∧
    (Odd n → (C = 1 ∨ C = -1) →
      (∀ z : ℂ, z ≠ 0 → F z⁻¹ = -C * z ^ (-(n : ℤ)) * F z) →
      (∀ r : ℤ, laurentCoeff F (n - r) 1 = -C * laurentCoeff F r 1) ∧
      laurentCoeff F 0 1 = 0 ∧
      (∀ z : ℂ, z ≠ 0 →
        F z = ∑ r ∈ Finset.Icc 1 ((n - 1) / 2),
          laurentCoeff F r 1 *
            (z ^ (r : ℤ) * j (-C⁻¹ * q ^ (r : ℤ) * z ^ n) (q ^ n) -
              C * z ^ ((n - r : ℕ) : ℤ) *
                j (-C⁻¹ * q ^ ((n - r : ℕ) : ℤ) * z ^ n) (q ^ n)))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqn0 : 0 < ‖q ^ n‖ := by rw [norm_pow]; exact pow_pos hq0 n
  have hqn1 : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  set c : ℤ → ℂ := fun r ↦ laurentCoeff F r 1
  have hrec : ∀ r : ℤ, c (r + n) = C⁻¹ * q ^ r * c r := fun r ↦ by
    have h1 := laurentCoeff_comp_mul hF hqne r one_pos
    have h2 : laurentCoeff (fun z ↦ F (q * z)) r 1 =
        laurentCoeff (fun z ↦ C * (z ^ (-(n : ℤ)) * F z)) r 1 := by
      refine laurentCoeff_congr_sphere r one_pos fun z hz ↦ ?_
      rw [hfe z (norm_pos_iff.mp (hz.symm ▸ one_pos)), mul_assoc]
    rw [h2, laurentCoeff_const_mul, laurentCoeff_mul_zpow _ (-(n : ℤ)) r one_pos,
      show r - -(n : ℤ) = r + n by ring] at h1
    calc c (r + n) = C⁻¹ * (C * c (r + n)) := by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
      _ = C⁻¹ * (q ^ r * c r) := by rw [h1]
      _ = C⁻¹ * q ^ r * c r := by ring
  have hiter : ∀ (r k : ℤ), c (r + k * n) = C ^ (-k) * q ^ (r * k + (n : ℤ) * (k * (k - 1) / 2)) * c r := by
    intro r k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hrew : r + ((k : ℤ) + 1) * n = (r + (k : ℤ) * n) + n := by ring
      rw [hrew, hrec, ih]
      have htri := int_tri_add_one (k : ℤ)
      have hexpC : C⁻¹ * C ^ (-(k : ℤ)) = C ^ (-((k : ℤ) + 1)) := by
        rw [show -((k : ℤ) + 1) = -1 + -(k : ℤ) by ring, zpow_add₀ hC, zpow_neg_one]
      have hexpq : q ^ (r + (k : ℤ) * n) * q ^ (r * (k : ℤ) + (n : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) =
          q ^ (r * ((k : ℤ) + 1) + (n : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2)) := by
        rw [← zpow_add₀ hqne]
        congr 1
        rw [add_sub_cancel_right, htri]
        ring
      calc C⁻¹ * q ^ (r + (k : ℤ) * n) *
              (C ^ (-(k : ℤ)) * q ^ (r * (k : ℤ) + (n : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) * c r)
          = (C⁻¹ * C ^ (-(k : ℤ))) *
              (q ^ (r + (k : ℤ) * n) *
                q ^ (r * (k : ℤ) + (n : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2))) * c r := by ring
        _ = C ^ (-((k : ℤ) + 1)) *
              q ^ (r * ((k : ℤ) + 1) + (n : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2)) * c r := by
            rw [hexpC, hexpq]
    | pred k ih =>
      have hstep : c (r + (-(k : ℤ) - 1) * n) =
          C * q ^ (-(r + (-(k : ℤ) - 1) * n)) * c (r + -(k : ℤ) * n) := by
        have hrew : r + -(k : ℤ) * n = (r + (-(k : ℤ) - 1) * n) + n := by ring
        have h1 := hrec (r + (-(k : ℤ) - 1) * n)
        rw [← hrew] at h1
        have hqinv : q ^ (-(r + (-(k : ℤ) - 1) * n)) * q ^ (r + (-(k : ℤ) - 1) * n) = 1 := by
          rw [← zpow_add₀ hqne, neg_add_cancel, zpow_zero]
        calc c (r + (-(k : ℤ) - 1) * n)
            = (C * C⁻¹) * (q ^ (-(r + (-(k : ℤ) - 1) * n)) * q ^ (r + (-(k : ℤ) - 1) * n)) *
                c (r + (-(k : ℤ) - 1) * n) := by rw [mul_inv_cancel₀ hC, hqinv, one_mul, one_mul]
          _ = C * q ^ (-(r + (-(k : ℤ) - 1) * n)) *
                (C⁻¹ * q ^ (r + (-(k : ℤ) - 1) * n) * c (r + (-(k : ℤ) - 1) * n)) := by ring
          _ = C * q ^ (-(r + (-(k : ℤ) - 1) * n)) * c (r + -(k : ℤ) * n) := by rw [← h1]
      rw [hstep, ih]
      have htri := int_tri_add_one (-(k : ℤ) - 1)
      have hexpC : C * C ^ (-(-(k : ℤ))) = C ^ (-(-(k : ℤ) - 1)) := by
        rw [show -(-(k : ℤ) - 1) = 1 + -(-(k : ℤ)) by ring, zpow_add₀ hC, zpow_one]
      have hexpq : q ^ (-(r + (-(k : ℤ) - 1) * n)) *
            q ^ (r * -(k : ℤ) + (n : ℤ) * (-(k : ℤ) * (-(k : ℤ) - 1) / 2)) =
          q ^ (r * (-(k : ℤ) - 1) + (n : ℤ) * ((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2)) := by
        rw [← zpow_add₀ hqne]
        congr 1
        have htri' : (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 =
            (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2 + (-(k : ℤ) - 1) := by
          simpa only [sub_add_cancel] using htri
        rw [htri']
        ring
      calc C * q ^ (-(r + (-(k : ℤ) - 1) * n)) *
              (C ^ (-(-(k : ℤ))) *
                q ^ (r * -(k : ℤ) + (n : ℤ) * (-(k : ℤ) * (-(k : ℤ) - 1) / 2)) * c r)
          = (C * C ^ (-(-(k : ℤ)))) *
              (q ^ (-(r + (-(k : ℤ) - 1) * n)) *
                q ^ (r * -(k : ℤ) + (n : ℤ) * (-(k : ℤ) * (-(k : ℤ) - 1) / 2))) * c r := by ring
        _ = C ^ (-(-(k : ℤ) - 1)) *
              q ^ (r * (-(k : ℤ) - 1) + (n : ℤ) * ((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2)) * c r := by
            rw [hexpC, hexpq]
  have hexpand : ∀ z : ℂ, z ≠ 0 →
      F z = ∑ r ∈ Finset.range n,
        c r * z ^ (r : ℤ) * j (-C⁻¹ * q ^ (r : ℤ) * z ^ n) (q ^ n) := by
    intro z hz
    have hpack := laurentCoeff_hasSum_punctured hF one_pos hz
    have hsumm : Summable (fun m : ℤ ↦ c m * z ^ m) := hpack.1.of_norm
    set e := finIntEquivInt n hn
    have hsumm_p : Summable (fun p : Fin n × ℤ ↦ c (e p) * z ^ (e p)) :=
      e.summable_iff.mpr hsumm
    have htsum_eq : F z = ∑' p : Fin n × ℤ, c (e p) * z ^ (e p) := by
      rw [← hpack.2.tsum_eq, ← e.tsum_eq (fun m ↦ c m * z ^ m)]
    rw [htsum_eq, hsumm_p.tsum_prod' (fun r ↦ hsumm_p.comp_injective (Prod.mk_right_injective r)),
      tsum_fintype]
    dsimp only [e, finIntEquivInt, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range
        (fun r : ℕ ↦ ∑' k : ℤ, c ((r : ℤ) + k * (n : ℤ)) * z ^ ((r : ℤ) + k * (n : ℤ)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hxne : -C⁻¹ * q ^ (r : ℤ) * z ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hC)) (zpow_ne_zero _ hqne))
        (pow_ne_zero n hz)
    rw [j_jtp hqn0 hqn1 hxne, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hiter (r : ℤ) k, zpow_add₀ hz, zpow_add₀ hqne]
    have hneg1 : (-1 : ℂ) ^ k * (-C⁻¹ * q ^ (r : ℤ) * z ^ n) ^ k =
        C ^ (-k) * q ^ ((r : ℤ) * k) * z ^ (k * (n : ℤ)) := by
      rw [← mul_zpow, show (-1 : ℂ) * (-C⁻¹ * q ^ (r : ℤ) * z ^ n) =
        C⁻¹ * q ^ (r : ℤ) * z ^ n by ring, mul_zpow, mul_zpow, inv_zpow, ← zpow_neg,
        ← zpow_mul, ← zpow_natCast z n, ← zpow_mul, mul_comm (n : ℤ) k]
    have hqn_pow : (q ^ n) ^ (k * (k - 1) / 2) = q ^ ((n : ℤ) * (k * (k - 1) / 2)) := by
      rw [← zpow_natCast q n, ← zpow_mul]
    rw [hqn_pow]
    calc C ^ (-k) * (q ^ ((r : ℤ) * k) * q ^ ((n : ℤ) * (k * (k - 1) / 2))) * c (r : ℤ) *
            (z ^ (r : ℤ) * z ^ (k * (n : ℤ)))
        = c (r : ℤ) * z ^ (r : ℤ) *
            (q ^ ((n : ℤ) * (k * (k - 1) / 2)) * (C ^ (-k) * q ^ ((r : ℤ) * k) * z ^ (k * (n : ℤ)))) := by
          ring
      _ = c (r : ℤ) * z ^ (r : ℤ) *
            (q ^ ((n : ℤ) * (k * (k - 1) / 2)) * ((-1 : ℂ) ^ k * (-C⁻¹ * q ^ (r : ℤ) * z ^ n) ^ k)) := by
          rw [hneg1]
      _ = c (r : ℤ) * z ^ (r : ℤ) *
            ((-1 : ℂ) ^ k * q ^ ((n : ℤ) * (k * (k - 1) / 2)) * (-C⁻¹ * q ^ (r : ℤ) * z ^ n) ^ k) := by
          ring
  refine ⟨hrec, hexpand, ?_⟩
  intro hodd hCpm hinv
  have hCsq : C * C = 1 := by rcases hCpm with rfl | rfl <;> ring
  have hsym : ∀ r : ℤ, c (n - r) = -C * c r := fun r ↦ by
    have h1 := laurentCoeff_comp_inv hF (-r) one_pos
    rw [neg_neg] at h1
    have h2 : laurentCoeff (fun z ↦ F z⁻¹) (-r) 1 =
        laurentCoeff (fun z ↦ (-C) * (z ^ (-(n : ℤ)) * F z)) (-r) 1 := by
      refine laurentCoeff_congr_sphere (-r) one_pos fun z hz ↦ ?_
      rw [hinv z (norm_pos_iff.mp (hz.symm ▸ one_pos)), mul_assoc]
    rw [h2, laurentCoeff_const_mul, laurentCoeff_mul_zpow _ (-(n : ℤ)) (-r) one_pos,
      show -r - -(n : ℤ) = (n : ℤ) - r by ring] at h1
    calc c (n - r) = (-C) * ((-C) * c (n - r)) := by
          rw [← mul_assoc, show (-C) * (-C) = C * C by ring, hCsq, one_mul]
      _ = -C * c r := by rw [h1]
  have hc0 : c 0 = 0 := by
    have h1 := hsym 0
    have h2 := hrec 0
    simp only [sub_zero, zero_add, zpow_zero, mul_one] at h1 h2
    have h3 : c 0 = -c 0 := by
      calc c 0 = (-C) * (-C * c 0) := by
            rw [← mul_assoc, show (-C) * (-C) = C * C by ring, hCsq, one_mul]
        _ = (-C) * c n := by rw [← h1]
        _ = (-C) * (C⁻¹ * c 0) := by rw [h2]
        _ = -(C * C⁻¹) * c 0 := by ring
        _ = -c 0 := by rw [mul_inv_cancel₀ hC, neg_one_mul]
    have : (2 : ℂ) * c 0 = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  refine ⟨hsym, hc0, fun z hz ↦ ?_⟩
  rw [hexpand z hz]
  obtain ⟨m, hm⟩ := hodd
  have hm_eq : (n - 1) / 2 = m := by omega
  rw [hm_eq]
  set T : ℕ → ℂ := fun r ↦ c r * z ^ (r : ℤ) * j (-C⁻¹ * q ^ (r : ℤ) * z ^ n) (q ^ n)
  have hT0 : T 0 = 0 := by simp [T, hc0]
  have hsplit : ∑ r ∈ Finset.range n, T r =
      T 0 + (∑ r ∈ Finset.Icc 1 m, T r + ∑ r ∈ Finset.Icc 1 m, T (n - r)) := by
    conv_lhs => rw [hm]
    rw [sum_range_odd_pair m T]
    simp only [← hm]
  rw [hsplit, hT0, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := by simp only [Finset.mem_Icc] at hr; omega
  have hcr : c ((n - r : ℕ) : ℤ) = -C * c (r : ℤ) := by
    rw [Nat.cast_sub hrle]; exact hsym (r : ℤ)
  simp only [T, hcr]
  ring

/-! ### Lemma 10.3.4 — Counting zeros of a quasi-periodic holomorphic function -/

/-- The half-open fundamental annulus `{z ∈ ℂ | ‖q‖ * ρ < ‖z‖ ∧ ‖z‖ ≤ ρ}`. -/
def fundAnnulus (q : ℂ) (ρ : ℝ) : Set ℂ :=
  {z : ℂ | ‖q‖ * ρ < ‖z‖ ∧ ‖z‖ ≤ ρ}

private lemma isPreconnected_compl_zero : IsPreconnected ({(0 : ℂ)}ᶜ : Set ℂ) := by
  have hrange : Set.range Complex.exp = {(0 : ℂ)}ᶜ := by
    ext w
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; exact Complex.exp_ne_zero u
    · intro hw; exact ⟨Complex.log w, Complex.exp_log hw⟩
  rw [← hrange, ← Set.image_univ]
  exact isPreconnected_univ.image Complex.exp Complex.continuous_exp.continuousOn

/-- Every `z ≠ 0` decomposes uniquely as `z = q ^ k * w` with `k : ℤ` and `w ∈ fundAnnulus q ρ`. -/
lemma existsUnique_fundAnnulus_decomp {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) :
    ∃! p : ℤ × ℂ, p.2 ∈ fundAnnulus q ρ ∧ z = q ^ p.1 * p.2 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlogq : Real.log ‖q‖ < 0 := Real.log_neg hq0 hq1
  set k : ℤ := ⌊Real.log (‖z‖ / ρ) / Real.log ‖q‖⌋
  have hk_le : (k : ℝ) ≤ Real.log (‖z‖ / ρ) / Real.log ‖q‖ := Int.floor_le _
  have hk_lt : Real.log (‖z‖ / ρ) / Real.log ‖q‖ < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul1 : ((k : ℝ) + 1) * Real.log ‖q‖ < Real.log (‖z‖ / ρ) := by
    have := mul_lt_mul_of_neg_right hk_lt hlogq
    rwa [div_mul_cancel₀ _ hlogq.ne] at this
  have hmul2 : Real.log (‖z‖ / ρ) ≤ (k : ℝ) * Real.log ‖q‖ := by
    have := mul_le_mul_of_nonpos_right hk_le hlogq.le
    rwa [div_mul_cancel₀ _ hlogq.ne] at this
  have hexp_k : Real.exp ((k : ℝ) * Real.log ‖q‖) = ‖q‖ ^ k := by
    rw [mul_comm, ← Real.rpow_def_of_pos hq0, Real.rpow_intCast]
  have hexp_k1 : Real.exp (((k : ℝ) + 1) * Real.log ‖q‖) = ‖q‖ ^ k * ‖q‖ := by
    rw [add_mul, one_mul, Real.exp_add, hexp_k, Real.exp_log hq0]
  have hgt : ‖q‖ ^ k * ‖q‖ < ‖z‖ / ρ := by
    rw [← hexp_k1, ← Real.exp_log (div_pos hz0 hρ)]
    exact Real.exp_lt_exp.mpr hmul1
  have hle : ‖z‖ / ρ ≤ ‖q‖ ^ k := by
    rw [← hexp_k, ← Real.exp_log (div_pos hz0 hρ)]
    exact Real.exp_le_exp.mpr hmul2
  set w : ℂ := z / q ^ k
  have hw_norm : ‖w‖ = ‖z‖ / ‖q‖ ^ k := by rw [norm_div, norm_zpow]
  have hqk_pos : 0 < ‖q‖ ^ k := zpow_pos hq0 k
  have hw_mem : w ∈ fundAnnulus q ρ := by
    refine ⟨?_, ?_⟩
    · rw [hw_norm, lt_div_iff₀ hqk_pos]
      have := (lt_div_iff₀ hρ).mp hgt
      linarith
    · rw [hw_norm, div_le_iff₀ hqk_pos]
      have := (div_le_iff₀ hρ).mp hle
      linarith
  have hw_eq : z = q ^ k * w := by
    simp only [w]; rw [mul_div_cancel₀ _ (zpow_ne_zero k hqne)]
  refine ⟨(k, w), ⟨hw_mem, hw_eq⟩, ?_⟩
  rintro ⟨k', w'⟩ ⟨hw'm, hw'eq⟩
  have hnorm_eq : ‖q‖ ^ k' * ‖w'‖ = ‖q‖ ^ k * ‖w‖ := by
    have h1 : q ^ k' * w' = q ^ k * w := hw'eq.symm.trans hw_eq
    simpa only [norm_mul, norm_zpow] using congrArg norm h1
  have hk_eq : k' = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hle1 : k' + 1 ≤ k := by omega
      have hqp : ‖q‖ ^ k ≤ ‖q‖ ^ (k' + 1) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hle1
      have h1 : ‖q‖ ^ k * ‖w‖ ≤ ‖q‖ ^ (k' + 1) * ρ :=
        mul_le_mul hqp hw_mem.2 (norm_nonneg w) (zpow_nonneg hq0.le _)
      have h2 : ‖q‖ ^ (k' + 1) * ρ = ‖q‖ ^ k' * (‖q‖ * ρ) := by
        rw [zpow_add_one₀ hq0.ne']; ring
      have h3 : ‖q‖ ^ k' * (‖q‖ * ρ) < ‖q‖ ^ k' * ‖w'‖ :=
        mul_lt_mul_of_pos_left hw'm.1 (zpow_pos hq0 k')
      linarith
    · have hle1 : k + 1 ≤ k' := by omega
      have hqp : ‖q‖ ^ k' ≤ ‖q‖ ^ (k + 1) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hle1
      have h1 : ‖q‖ ^ k' * ‖w'‖ ≤ ‖q‖ ^ (k + 1) * ρ :=
        mul_le_mul hqp hw'm.2 (norm_nonneg w') (zpow_nonneg hq0.le _)
      have h2 : ‖q‖ ^ (k + 1) * ρ = ‖q‖ ^ k * (‖q‖ * ρ) := by
        rw [zpow_add_one₀ hq0.ne']; ring
      have h3 : ‖q‖ ^ k * (‖q‖ * ρ) < ‖q‖ ^ k * ‖w‖ :=
        mul_lt_mul_of_pos_left hw_mem.1 (zpow_pos hq0 k)
      linarith
  subst hk_eq
  ext
  · rfl
  · exact mul_left_cancel₀ (zpow_ne_zero k hqne) (hw'eq.symm.trans hw_eq)

/-- Simple zero factorization: if `h` is analytic at `p` with `h p = 0` and `deriv h p ≠ 0`, then
`h z = (z - p) * h₁ z` near `p` with `h₁` analytic and nonzero at `p`. -/
private lemma exists_simple_zero_factor {h : ℂ → ℂ} {p : ℂ} (hh : AnalyticAt ℂ h p)
    (hp0 : h p = 0) (hdp : deriv h p ≠ 0) :
    ∃ h₁ : ℂ → ℂ, AnalyticAt ℂ h₁ p ∧ h₁ p ≠ 0 ∧ ∀ᶠ z in 𝓝 p, h z = (z - p) * h₁ z := by
  have hnot0 : ¬ ∀ᶠ z in 𝓝 p, h z = 0 := fun h0 ↦ by
    have heq : h =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := h0
    exact hdp (by rw [heq.deriv_eq, deriv_const])
  obtain ⟨e, g, hg, hgp, hfac⟩ := (hh.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot0
  have he1 : e = 1 := by
    rcases e with _ | _ | e
    · have h0 : h p = g p := by simpa only [pow_zero, one_smul] using hfac.self_of_nhds
      exact absurd (h0.symm.trans hp0) hgp
    · rfl
    · exfalso
      have hderiv : deriv h p = 0 := by
        have heq : h =ᶠ[𝓝 p] fun z ↦ (z - p) ^ (e + 2) * g z := by
          filter_upwards [hfac] with z hz
          simpa only [smul_eq_mul] using hz
        rw [heq.deriv_eq]
        have h1 : HasDerivAt (fun z : ℂ ↦ (z - p) ^ (e + 2))
            ((e + 2 : ℕ) * (p - p) ^ (e + 1) * 1) p :=
          ((hasDerivAt_id p).sub_const p).pow (e + 2)
        have h2 : HasDerivAt (fun z : ℂ ↦ (z - p) ^ (e + 2) * g z)
            (((e + 2 : ℕ) * (p - p) ^ (e + 1) * 1) * g p + (p - p) ^ (e + 2) * deriv g p) p :=
          h1.mul hg.differentiableAt.hasDerivAt
        simpa [zero_pow (Nat.succ_ne_zero _)] using h2.deriv
      exact hdp hderiv
  subst he1
  exact ⟨g, hg, hgp, by simpa [pow_one, smul_eq_mul] using hfac⟩

/-- Analyticity of `z ↦ j (z / u) q` at any `p ≠ 0` (with `u ≠ 0`). -/
private lemma j_div_analyticAt {q u p : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu : u ≠ 0) (hp : p ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ j (z / u) q) p := by
  have h1 : AnalyticAt ℂ (fun x : ℂ ↦ j x q) (p / u) :=
    ((j_zeros hq0 hq1).1.analyticOnNhd isOpen_compl_singleton) (p / u) (div_ne_zero hp hu)
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ z / u) p := analyticAt_id.div analyticAt_const hu
  exact h1.comp (f := fun z : ℂ ↦ z / u) h2

/-- `j (z / u) q` has a simple zero at `p = q ^ k * u` for `u ≠ 0`, `k : ℤ`. -/
private lemma j_div_simple_zero_factor {q u : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu : u ≠ 0) (k : ℤ) :
    ∃ h₁ : ℂ → ℂ, AnalyticAt ℂ h₁ (q ^ k * u) ∧ h₁ (q ^ k * u) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (q ^ k * u), j (z / u) q = (z - q ^ k * u) * h₁ z := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hp : q ^ k * u ≠ 0 := mul_ne_zero (zpow_ne_zero k hqne) hu
  have hjz := j_zeros hq0 hq1
  set Jq : ℂ → ℂ := fun x ↦ j x q
  have han : AnalyticAt ℂ (fun z : ℂ ↦ Jq (z / u)) (q ^ k * u) :=
    j_div_analyticAt hq0 hq1 hu hp
  have hval : Jq ((q ^ k * u) / u) = 0 := by
    rw [mul_div_cancel_right₀ _ hu]
    exact (hjz.2.1 (zpow_ne_zero k hqne)).mpr ⟨k, rfl⟩
  have hderiv_ne : deriv (fun z : ℂ ↦ Jq (z / u)) (q ^ k * u) ≠ 0 := by
    have h1 : HasDerivAt Jq (deriv Jq (q ^ k)) ((q ^ k * u) / u) := by
      rw [mul_div_cancel_right₀ _ hu]
      exact (hjz.1.differentiableAt (isOpen_compl_singleton.mem_nhds (zpow_ne_zero k hqne))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ z / u) (1 / u) (q ^ k * u) :=
      (hasDerivAt_id (q ^ k * u)).div_const u
    have h3 : HasDerivAt (Jq ∘ fun z : ℂ ↦ z / u) (deriv Jq (q ^ k) * (1 / u)) (q ^ k * u) :=
      h1.comp (q ^ k * u) h2
    change deriv (Jq ∘ fun z : ℂ ↦ z / u) (q ^ k * u) ≠ 0
    rw [h3.deriv]
    exact mul_ne_zero (hjz.2.2.1 k) (one_div_ne_zero hu)
  exact exists_simple_zero_factor han hval hderiv_ne

/-- Helper for finite products of functions with local factorizations `(z - p)^d * g z`. -/
private lemma prod_local_factor {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (d : ι → ℕ) (p : ℂ)
    (hf : ∀ i ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, f i z = (z - p) ^ (d i) * g z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, (∏ i ∈ s, f i z) = (z - p) ^ (∑ i ∈ s, d i) * g z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z ↦ by simp⟩
  | insert a t hat ih =>
    obtain ⟨ga, hga, hgap, hfa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨gt, hgt, hgtp, hft⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨fun z ↦ ga z * gt z, hga.mul hgt, mul_ne_zero hgap hgtp, ?_⟩
    filter_upwards [hfa, hft] with z hza hzt
    rw [Finset.prod_insert hat, Finset.sum_insert hat, hza, hzt, pow_add]
    ring

/-- Order invariance of a quasi-periodic function under `z ↦ q ^ k * z`. -/
private lemma analyticOrderAt_q_zpow_mul {q C : ℂ} (hq0 : 0 < ‖q‖) (hC : C ≠ 0)
    {n : ℕ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → F (q * z) = C * z ^ (-(n : ℤ)) * F z) :
    ∀ (k : ℤ) {p : ℂ}, p ≠ 0 → analyticOrderAt F (q ^ k * p) = analyticOrderAt F p := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hstep : ∀ {p : ℂ}, p ≠ 0 → analyticOrderAt F (q * p) = analyticOrderAt F p := by
    intro p hp
    have hqp : q * p ≠ 0 := mul_ne_zero hqne hp
    have hF_an : AnalyticOnNhd ℂ F {(0 : ℂ)}ᶜ := hF.analyticOnNhd isOpen_compl_singleton
    by_cases h0 : analyticOrderAt F p = ⊤
    · rw [h0]
      rw [analyticOrderAt_eq_top] at h0 ⊢
      have hopen : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
      have hdiv_cont : ContinuousAt (fun w : ℂ ↦ w / q) (q * p) :=
        continuousAt_id.div_const q
      have h1 : ∀ᶠ w in 𝓝 (q * p), F (w / q) = 0 :=
        hdiv_cont.eventually (by simpa [mul_div_cancel_left₀ _ hqne] using h0)
      filter_upwards [h1, hopen.mem_nhds hqp] with w hw hwm
      have hwm' : w ≠ 0 := Set.mem_compl_singleton_iff.mp hwm
      have hfe' := hfe (w / q) (div_ne_zero hwm' hqne)
      rw [mul_div_cancel₀ _ hqne] at hfe'
      rw [hfe', hw, mul_zero]
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h0
      rw [← hd]
      obtain ⟨g, hg, hgp, hfac⟩ := (hF_an p hp).analyticOrderAt_eq_natCast.mp hd.symm
      rw [(hF_an (q * p) hqp).analyticOrderAt_eq_natCast]
      have hdiv_an : AnalyticAt ℂ (fun w : ℂ ↦ w / q) (q * p) :=
        analyticAt_id.div analyticAt_const hqne
      have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ (w / q) ^ (-(n : ℤ))) (q * p) := by
        have : DifferentiableOn ℂ (fun w : ℂ ↦ (w / q) ^ (-(n : ℤ))) {(0 : ℂ)}ᶜ := fun w hw ↦
          (DifferentiableAt.zpow (differentiableAt_id.div_const q)
            (Or.inl (div_ne_zero (Set.mem_compl_singleton_iff.mp hw) hqne))).differentiableWithinAt
        exact (this.analyticOnNhd isOpen_compl_singleton) _ hqp
      have hg_comp : AnalyticAt ℂ (fun w : ℂ ↦ g (w / q)) (q * p) := by
        have hg' : AnalyticAt ℂ g (q * p / q) := by rwa [mul_div_cancel_left₀ _ hqne]
        exact hg'.comp (f := fun w : ℂ ↦ w / q) hdiv_an
      set g' : ℂ → ℂ := fun w ↦ C * (w / q) ^ (-(n : ℤ)) * q⁻¹ ^ d * g (w / q)
      refine ⟨g', ((analyticAt_const.mul hpow_an).mul analyticAt_const).mul hg_comp, ?_, ?_⟩
      · simp only [g', mul_div_cancel_left₀ _ hqne]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC (zpow_ne_zero _ hp))
          (pow_ne_zero d (inv_ne_zero hqne))) hgp
      · have hopen : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
        have hfac' : ∀ᶠ y in 𝓝 (q * p / q), F y = (y - p) ^ d • g y := by
          rwa [mul_div_cancel_left₀ _ hqne]
        have h1 : ∀ᶠ w in 𝓝 (q * p), F (w / q) = (w / q - p) ^ d • g (w / q) :=
          (continuousAt_id.div_const q).eventually hfac'
        filter_upwards [h1, hopen.mem_nhds hqp] with w hw hwm
        have hwm' : w ≠ 0 := Set.mem_compl_singleton_iff.mp hwm
        have hfe' := hfe (w / q) (div_ne_zero hwm' hqne)
        rw [mul_div_cancel₀ _ hqne] at hfe'
        rw [hfe', hw]
        simp only [smul_eq_mul, g']
        have hsub : w / q - p = q⁻¹ * (w - q * p) := by field_simp [hqne]
        rw [hsub, mul_pow]
        ring
  intro k
  induction k using Int.induction_on with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    rw [show q ^ ((k : ℤ) + 1) * p = q * (q ^ (k : ℤ) * p) by rw [zpow_add_one₀ hqne]; ring,
      hstep (mul_ne_zero (zpow_ne_zero _ hqne) hp), ih hp]
  | pred k ih =>
    intro p hp
    have h1 := hstep (p := q ^ (-(k : ℤ) - 1) * p) (mul_ne_zero (zpow_ne_zero _ hqne) hp)
    rw [show q * (q ^ (-(k : ℤ) - 1) * p) = q ^ (-(k : ℤ)) * p by
      rw [← mul_assoc, ← zpow_one_add₀ hqne]; congr 2; ring] at h1
    rw [← h1, ih hp]

/-- **Lemma 10.3.4** (`p9:lem:zerocount`). Counting zeros and theta-product factorization for
holomorphic functions on `ℂˣ` satisfying `F(qz) = C z^{-n} F(z)`. -/
theorem zero_count_functional_equation {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0)
    {n : ℕ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → F (q * z) = C * z ^ (-(n : ℤ)) * F z)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ z : ℂ, z ≠ 0 → F z = 0) ∨
    ∃ (ws : Fin n → ℂ) (c : ℂ) (r : ℤ),
      c ≠ 0 ∧
      (∀ i : Fin n, ws i ∈ fundAnnulus q ρ) ∧
      (∀ w ∈ fundAnnulus q ρ,
        analyticOrderAt F w = ((Finset.univ.filter fun i : Fin n ↦ ws i = w).card : ℕ∞)) ∧
      q ^ r = (-1 : ℂ) ^ n * C / (∏ i : Fin n, ws i) ∧
      (∀ z : ℂ, z ≠ 0 → F z = c * z ^ r * ∏ i : Fin n, j (z / ws i) q) := by
  by_cases hall : ∀ z : ℂ, z ≠ 0 → F z = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨z₁, hz₁ne, hz₁F⟩ := hall
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hF_an : AnalyticOnNhd ℂ F {(0 : ℂ)}ᶜ := hF.analyticOnNhd isOpen_compl_singleton
  have hord_ne_top : ∀ p : ℂ, p ≠ 0 → analyticOrderAt F p ≠ ⊤ := fun p hp htop ↦ by
    have hev : F =ᶠ[𝓝 p] 0 := analyticOrderAt_eq_top.mp htop
    have heq := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_compl_zero hp hev
    exact hz₁F (heq hz₁ne)
  have hF_loc : ∀ p : ℂ, p ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, F z = (z - p) ^ (analyticOrderAt F p).toNat * g z := by
    intro p hp
    have hd : analyticOrderAt F p = ((analyticOrderAt F p).toNat : ℕ∞) :=
      (ENat.coe_toNat (hord_ne_top p hp)).symm
    obtain ⟨g, hg, hgp, hfac⟩ := (hF_an p hp).analyticOrderAt_eq_natCast.mp hd
    exact ⟨g, hg, hgp, by simpa only [smul_eq_mul] using hfac⟩
  -- Finiteness of zeros in `fundAnnulus q ρ`
  set K : Set ℂ := Metric.closedBall 0 ρ \ Metric.ball 0 (‖q‖ * ρ)
  have hK_sub : K ⊆ {(0 : ℂ)}ᶜ := fun z hz ↦ by
    simp only [K, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hz
    exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hq0 hρ) hz.2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) ρ).diff Metric.isOpen_ball
  set Z : Set ℂ := K ∩ {z : ℂ | F z = 0}
  have hZ_comp : IsCompact Z := by
    have hclosed : IsClosed {z : ℂ | z ∈ K ∧ F z = 0} := by
      have hKc : IsClosed K := hK_comp.isClosed
      have hcont : ContinuousOn F K := hF.continuousOn.mono hK_sub
      exact hcont.preimage_isClosed_of_isClosed hKc isClosed_singleton
    exact hK_comp.of_isClosed_subset hclosed Set.inter_subset_left
  have hZ_fin : Z.Finite := by
    have hisol : ∀ p ∈ Z, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ∩ Z ⊆ {p} := by
      intro p hp
      have hpne : p ≠ 0 := hK_sub hp.1
      obtain ⟨g, hg, hgp, hfac⟩ := hF_loc p hpne
      have hne_nhds : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg.continuousAt.eventually_ne hgp
      have hboth : ∀ᶠ z in 𝓝 p, F z = (z - p) ^ (analyticOrderAt F p).toNat * g z ∧ g z ≠ 0 :=
        hfac.and hne_nhds
      obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hboth
      refine ⟨U, hUopen, hpU, fun z ⟨hzU, hzZ⟩ ↦ ?_⟩
      simp only [Set.mem_singleton_iff]
      by_contra hzp
      have ⟨hFz, hgz⟩ := hUsub hzU
      have hzero : F z = 0 := hzZ.2
      rw [hFz] at hzero
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzp)) hgz hzero
    choose U hUopen hpU hUinter using hisol
    obtain ⟨t, ht⟩ := hZ_comp.elim_finite_subcover
      (fun p : Z ↦ U p.1 p.2) (fun p ↦ hUopen p.1 p.2)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hpU z hz⟩)
    have hsub : Z ⊆ (t.image Subtype.val : Set ℂ) := by
      intro z hz
      obtain ⟨p, hpt, hzU⟩ := Set.mem_iUnion₂.mp (ht hz)
      have hzp : z = p.1 := Set.mem_singleton_iff.mp (hUinter p.1 p.2 ⟨hzU, hz⟩)
      subst hzp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hpt)
    exact (t.image Subtype.val).finite_toSet.subset hsub
  have hZA_fin : {z : ℂ | z ∈ fundAnnulus q ρ ∧ F z = 0}.Finite :=
    hZ_fin.subset fun z ⟨hzA, hzF⟩ ↦
      ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzA.2,
        by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hzA.1.le⟩, hzF⟩
  set S : Finset ℂ := hZA_fin.toFinset
  have hS_mem : ∀ u : ℂ, u ∈ S ↔ u ∈ fundAnnulus q ρ ∧ F u = 0 := fun u ↦ by
    simp [S]
  have hS_ne : ∀ u ∈ S, u ≠ 0 := fun u hu ↦
    norm_pos_iff.mp (lt_trans (mul_pos hq0 hρ) ((hS_mem u).mp hu).1.1)
  set ord : ℂ → ℕ := fun u ↦ (analyticOrderAt F u).toNat
  set N : ℕ := ∑ u ∈ S, ord u
  set Θ : ℂ → ℂ := fun z ↦ ∏ u ∈ S, j (z / u) q ^ ord u
  have hord_pos_iff : ∀ p : ℂ, p ≠ 0 → (F p = 0 ↔ 1 ≤ ord p) := by
    intro p hp
    obtain ⟨g, _, hgp, hfac⟩ := hF_loc p hp
    have hval : F p = (p - p) ^ ord p * g p := hfac.self_of_nhds
    simp only [sub_self] at hval
    constructor
    · intro hFp
      by_contra h0
      have hord0 : ord p = 0 := by omega
      rw [hord0, pow_zero, one_mul] at hval
      exact hgp (hval.symm.trans hFp)
    · intro h1
      rw [hval, zero_pow (by omega : ord p ≠ 0), zero_mul]
  -- Local factorization of Θ at every `p ≠ 0`: same exponent `ord p`!
  have hΘ_loc : ∀ p : ℂ, p ≠ 0 → ∃ Θ₁ : ℂ → ℂ, AnalyticAt ℂ Θ₁ p ∧ Θ₁ p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, Θ z = (z - p) ^ ord p * Θ₁ z := by
    intro p hp
    obtain ⟨⟨k, w⟩, ⟨hwA, hpw⟩, huniq⟩ := existsUnique_fundAnnulus_decomp hq0 hq1 hρ hp
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (mul_pos hq0 hρ) hwA.1)
    have hord_eq : ord p = ord w := by
      simp only [ord, hpw, analyticOrderAt_q_zpow_mul hq0 hC hF hfe k hw_ne]
    have hjz := j_zeros hq0 hq1
    have hfactor : ∀ u ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
        ∀ᶠ z in 𝓝 p, j (z / u) q ^ ord u = (z - p) ^ (if u = w then ord w else 0) * g z := by
      intro u hu
      have hu_ne : u ≠ 0 := hS_ne u hu
      have huA : u ∈ fundAnnulus q ρ := ((hS_mem u).mp hu).1
      by_cases huw : u = w
      · subst huw
        rw [if_pos rfl]
        obtain ⟨h₁, hh₁, hh₁p, hfac⟩ := j_div_simple_zero_factor hq0 hq1 hw_ne k
        rw [← hpw] at hh₁ hh₁p hfac
        refine ⟨fun z ↦ h₁ z ^ ord u, hh₁.pow _, pow_ne_zero _ hh₁p, ?_⟩
        filter_upwards [hfac] with z hz
        rw [hz, mul_pow]
      · rw [if_neg huw]
        have hpu_ne : p / u ≠ 0 := div_ne_zero hp hu_ne
        have hj_ne : j (p / u) q ≠ 0 := by
          intro h0
          obtain ⟨m, hm⟩ := (hjz.2.1 hpu_ne).mp h0
          have hpm : p = q ^ m * u := by
            have := (div_eq_iff hu_ne).mp hm
            exact this
          have hpair : (m, u) = (k, w) := huniq (m, u) ⟨huA, hpm⟩
          exact huw (congrArg Prod.snd hpair)
        have hj_an : AnalyticAt ℂ (fun z : ℂ ↦ j (z / u) q) p :=
          j_div_analyticAt hq0 hq1 hu_ne hp
        refine ⟨fun z ↦ j (z / u) q ^ ord u, hj_an.pow _, pow_ne_zero _ hj_ne,
          Filter.Eventually.of_forall fun z ↦ by simp⟩
    obtain ⟨Θ₁, hΘ₁, hΘ₁p, hΘfac⟩ := prod_local_factor S (fun u z ↦ j (z / u) q ^ ord u)
      (fun u ↦ if u = w then ord w else 0) p hfactor
    have hsum_ord : ∑ u ∈ S, (if u = w then ord w else 0) = ord p := by
      rw [hord_eq, Finset.sum_ite_eq']
      by_cases hwS : w ∈ S
      · rw [if_pos hwS]
      · rw [if_neg hwS]
        have hFw : F w ≠ 0 := fun h0 ↦ hwS ((hS_mem w).mpr ⟨hwA, h0⟩)
        have hnot1 : ¬ (1 ≤ ord w) := fun h1 ↦ hFw ((hord_pos_iff w hw_ne).mpr h1)
        omega
    rw [hsum_ord] at hΘfac
    exact ⟨Θ₁, hΘ₁, hΘ₁p, hΘfac⟩
  -- Define `G = F / Θ` extended across removable singularities
  set G : ℂ → ℂ := fun p ↦ if Θ p ≠ 0 then F p / Θ p else limUnder (𝓝[≠] p) (fun z ↦ F z / Θ z)
  have hG_loc : ∀ p : ℂ, p ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      G =ᶠ[𝓝 p] g ∧ F p = G p * Θ p := by
    intro p hp
    obtain ⟨F₁, hF₁, hF₁p, hFfac⟩ := hF_loc p hp
    obtain ⟨Θ₁, hΘ₁, hΘ₁p, hΘfac⟩ := hΘ_loc p hp
    have hquot_an : AnalyticAt ℂ (fun z ↦ F₁ z / Θ₁ z) p := hF₁.div hΘ₁ hΘ₁p
    have hquot_ne : F₁ p / Θ₁ p ≠ 0 := div_ne_zero hF₁p hΘ₁p
    have hΘ₁_ne : ∀ᶠ z in 𝓝 p, Θ₁ z ≠ 0 := hΘ₁.continuousAt.eventually_ne hΘ₁p
    have hratio : ∀ᶠ z in 𝓝[≠] p, F z / Θ z = F₁ z / Θ₁ z := by
      filter_upwards [hFfac.filter_mono nhdsWithin_le_nhds,
        hΘfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hFz hΘz hzp
      have hzp_ne : (z - p) ^ ord p ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzp)
      rw [hFz, hΘz, mul_div_mul_left _ _ hzp_ne]
    have hlim : Tendsto (fun z ↦ F z / Θ z) (𝓝[≠] p) (nhds (F₁ p / Θ₁ p)) :=
      (hquot_an.continuousAt.mono_left nhdsWithin_le_nhds).congr' (hratio.mono fun _ h ↦ h.symm)
    have hGp : G p = F₁ p / Θ₁ p := by
      simp only [G]
      split_ifs with hΘp
      · have hFp := hFfac.self_of_nhds
        have hΘp' := hΘfac.self_of_nhds
        have hord0 : ord p = 0 := by
          by_contra h0
          rw [hΘp', sub_self, zero_pow h0, zero_mul] at hΘp
          exact hΘp rfl
        have hord0' : (analyticOrderAt F p).toNat = 0 := hord0
        rw [hFp, hΘp', hord0, hord0', pow_zero, one_mul, one_mul]
      · exact hlim.limUnder_eq
    have hGeq : G =ᶠ[𝓝 p] fun z ↦ F₁ z / Θ₁ z := by
      filter_upwards [hFfac, hΘfac, hΘ₁_ne] with z hFz hΘz hΘ₁z
      by_cases hzp : z = p
      · subst hzp; exact hGp
      · have hΘzne : Θ z ≠ 0 := by
          rw [hΘz]
          exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzp)) hΘ₁z
        simp only [G, if_pos hΘzne, hFz, hΘz]
        exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hzp))
    have hFGΘ : F p = G p * Θ p := by
      rw [hFfac.self_of_nhds, hΘfac.self_of_nhds, hGp]
      dsimp only [ord]
      field_simp [hΘ₁p]
    exact ⟨fun z ↦ F₁ z / Θ₁ z, hquot_an, hquot_ne, hGeq, hFGΘ⟩
  have hG_diff : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ := fun p hp ↦ by
    obtain ⟨g, hg, _, hGeq, _⟩ := hG_loc p hp
    exact (hg.differentiableAt.congr_of_eventuallyEq hGeq).differentiableWithinAt
  have hG_ne : ∀ p : ℂ, p ≠ 0 → G p ≠ 0 := fun p hp ↦ by
    obtain ⟨g, _, hgp, hGeq, _⟩ := hG_loc p hp
    rw [hGeq.self_of_nhds]; exact hgp
  have hFGΘ : ∀ p : ℂ, p ≠ 0 → F p = G p * Θ p := fun p hp ↦ by
    obtain ⟨_, _, _, _, h⟩ := hG_loc p hp
    exact h
  -- Functional equation for `Θ` and `G`
  set U : ℂ := ∏ u ∈ S, u ^ ord u
  have hU_ne : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ (hS_ne u hu)
  have hΘ_fe : ∀ z : ℂ, z ≠ 0 → Θ (q * z) = (-1 : ℂ) ^ N * U * z ^ (-(N : ℤ)) * Θ z := by
    intro z hz
    simp only [Θ]
    have hterm : ∀ u ∈ S, j (q * z / u) q ^ ord u =
        ((-1 : ℂ) ^ ord u * u ^ ord u * z ^ (-(ord u : ℤ))) * j (z / u) q ^ ord u := by
      intro u hu
      have hu_ne : u ≠ 0 := hS_ne u hu
      have h1 : q * z / u = q * (z / u) := by ring
      rw [h1, j_mul_q hq0 hq1 (div_ne_zero hz hu_ne), mul_pow,
        show -(z / u)⁻¹ = (-1 : ℂ) * u * z⁻¹ by field_simp [hz, hu_ne], mul_pow, mul_pow,
        inv_pow, ← zpow_natCast z, ← zpow_neg]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hprod_z : ∏ u ∈ S, z ^ (-(ord u : ℤ)) = z ^ (-(N : ℤ)) := by
      have hrew : ∀ u ∈ S, z ^ (-(ord u : ℤ)) = (z⁻¹) ^ ord u := fun u _ ↦ by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [Finset.prod_congr rfl hrew, Finset.prod_pow_eq_pow_sum, inv_pow, ← zpow_natCast,
        ← zpow_neg]
    rw [hprod_z]
  set C' : ℂ := (-1 : ℂ) ^ N * C / U
  have hC'_ne : C' ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) hC) hU_ne
  have hG_fe : ∀ z : ℂ, z ≠ 0 → G (q * z) = C' * z ^ ((N : ℤ) - (n : ℤ)) * G z := by
    intro p hp
    have hLHS_cont : ContinuousAt (fun z ↦ G (q * z)) p :=
      (hG_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds (mul_ne_zero hqne hp))).comp
        (continuousAt_const.mul continuousAt_id)
    have hRHS_cont : ContinuousAt (fun z ↦ C' * z ^ ((N : ℤ) - (n : ℤ)) * G z) p :=
      (continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl hp))).mul
        (hG_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hp))
    obtain ⟨Θ₁, hΘ₁, hΘ₁p, hΘfac⟩ := hΘ_loc p hp
    have hev_eq : ∀ᶠ z in 𝓝[≠] p, G (q * z) = C' * z ^ ((N : ℤ) - (n : ℤ)) * G z := by
      filter_upwards [hΘfac.filter_mono nhdsWithin_le_nhds,
        (hΘ₁.continuousAt.eventually_ne hΘ₁p).filter_mono nhdsWithin_le_nhds,
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp),
        self_mem_nhdsWithin] with z hΘz hΘ₁z hz0 hzp
      have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz0
      have hΘzne : Θ z ≠ 0 := by
        rw [hΘz]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzp)) hΘ₁z
      have h1 : G (q * z) * Θ (q * z) = C * z ^ (-(n : ℤ)) * (G z * Θ z) := by
        rw [← hFGΘ (q * z) (mul_ne_zero hqne hzne), ← hFGΘ z hzne, hfe z hzne]
      rw [hΘ_fe z hzne] at h1
      have hfac_ne : (-1 : ℂ) ^ N * U * z ^ (-(N : ℤ)) * Θ z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) hU_ne)
          (zpow_ne_zero _ hzne)) hΘzne
      have h2 : G (q * z) * ((-1 : ℂ) ^ N * U * z ^ (-(N : ℤ)) * Θ z) =
          (C' * z ^ ((N : ℤ) - (n : ℤ)) * G z) * ((-1 : ℂ) ^ N * U * z ^ (-(N : ℤ)) * Θ z) := by
        rw [h1]
        have hzpow : z ^ ((N : ℤ) - (n : ℤ)) * z ^ (-(N : ℤ)) = z ^ (-(n : ℤ)) := by
          rw [← zpow_add₀ hzne]; congr 1; ring
        have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp only [C']
        calc C * z ^ (-(n : ℤ)) * (G z * Θ z)
            = C * ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (U / U) *
                (z ^ ((N : ℤ) - (n : ℤ)) * z ^ (-(N : ℤ))) * G z * Θ z := by
              rw [hsign, div_self hU_ne, hzpow]; ring
          _ = (-1 : ℂ) ^ N * C / U * z ^ ((N : ℤ) - (n : ℤ)) * G z *
                ((-1 : ℂ) ^ N * U * z ^ (-(N : ℤ)) * Θ z) := by
              field_simp [hU_ne]
      exact mul_right_cancel₀ hfac_ne h2
    exact tendsto_nhds_unique (hLHS_cont.mono_left nhdsWithin_le_nhds)
      ((hRHS_cont.mono_left nhdsWithin_le_nhds).congr' (hev_eq.mono fun _ h ↦ h.symm))
  -- Step 3: `N = n` via `quasi_periodic_rigidity`
  have hNn : N = n := by
    rcases lt_trichotomy N n with hlt | heq | hgt
    · exfalso
      set H : ℂ → ℂ := fun z ↦ (G z)⁻¹
      have hH_diff : DifferentiableOn ℂ H {(0 : ℂ)}ᶜ := fun z hz ↦
        ((hG_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hz)).inv
          (hG_ne z (Set.mem_compl_singleton_iff.mp hz))).differentiableWithinAt
      have hH_fe : ∀ z : ℂ, z ≠ 0 → H (q * z) = C'⁻¹ * z ^ ((n - N : ℕ) : ℤ) * H z := fun z hz ↦ by
        simp only [H, hG_fe z hz, mul_inv, ← zpow_neg]
        rw [Nat.cast_sub hlt.le, show -((N : ℤ) - (n : ℤ)) = (n : ℤ) - (N : ℤ) by ring]
      have hH0 := (quasi_periodic_rigidity hq0 hq1 (inv_ne_zero hC'_ne) hH_diff hH_fe).1
        (by omega : 1 ≤ n - N) 1 one_ne_zero
      exact inv_ne_zero (hG_ne 1 one_ne_zero) hH0
    · exact heq
    · exfalso
      have hG_fe' : ∀ z : ℂ, z ≠ 0 → G (q * z) = C' * z ^ ((N - n : ℕ) : ℤ) * G z := fun z hz ↦ by
        rw [hG_fe z hz, Nat.cast_sub hgt.le]
      have hG0 := (quasi_periodic_rigidity hq0 hq1 hC'_ne hG_diff hG_fe').1
        (by omega : 1 ≤ N - n) 1 one_ne_zero
      exact hG_ne 1 one_ne_zero hG0
  -- Step 4: degree 0 rigidity gives `G(z) = c z^r`
  have hG_fe0 : ∀ z : ℂ, z ≠ 0 → G (q * z) = C' * z ^ ((0 : ℕ) : ℤ) * G z := fun z hz ↦ by
    rw [hG_fe z hz, hNn, sub_self, Nat.cast_zero]
  have hrig := (quasi_periodic_rigidity hq0 hq1 hC'_ne hG_diff hG_fe0).2 rfl
  rcases hrig with hG0 | ⟨r, c, hcne, hqr, _, hGeq⟩
  · exact (hG_ne 1 one_ne_zero (hG0 1 one_ne_zero)).elim
  -- Build `ws : Fin n → ℂ` repeating each `u ∈ S` `ord u` times
  set L : List ℂ := S.toList.flatMap fun u ↦ List.replicate (ord u) u
  have hL_len : L.length = n := by
    rw [← hNn]
    have hlen : ∀ l : List ℂ, (l.flatMap fun u ↦ List.replicate (ord u) u).length =
        (l.map ord).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]
    rw [hlen]
    change ((S.toList : Multiset ℂ).map ord).sum = N
    rw [Finset.coe_toList]; rfl
  set ws : Fin n → ℂ := fun i ↦ L.get (i.cast hL_len.symm)
  have hws_prod : ∀ f : ℂ → ℂ, (∏ i : Fin n, f (ws i)) = ∏ u ∈ S, f u ^ ord u := by
    intro f
    have h1 : (∏ i : Fin n, f (ws i)) = (L.map f).prod := by
      rw [← List.prod_ofFn]
      have hofFn : List.ofFn (fun i : Fin n ↦ f (ws i)) = L.map f := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro k hk1 hk2
          simp [ws]
      rw [hofFn]
    rw [h1]
    have hprod : ∀ l : List ℂ, ((l.flatMap fun u ↦ List.replicate (ord u) u).map f).prod =
        (l.map fun u ↦ f u ^ ord u).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.map_append, List.prod_append,
          List.map_replicate, List.prod_replicate, ih]
    rw [hprod]
    change ((S.toList : Multiset ℂ).map fun u ↦ f u ^ ord u).prod = ∏ u ∈ S, f u ^ ord u
    rw [Finset.coe_toList]; rfl
  refine ⟨ws, c, r, hcne, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmem : ws i ∈ L := List.get_mem L _
    simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hmem
    obtain ⟨u, huS, _, rfl⟩ := hmem
    exact ((hS_mem (ws i)).mp huS).1
  · intro w hwA
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (mul_pos hq0 hρ) hwA.1)
    rw [← ENat.natCast_toNat (hord_ne_top w hw_ne)]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ws i = w).card = L.count w := by
      rw [← List.count_ofFn]
      have hofFn : List.ofFn ws = L := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro k hk1 hk2; simp [ws]
      rw [hofFn]
    rw [hcard]
    have hLcount : L.count w = ∑ u ∈ S, if w = u then ord u else 0 := by
      have hcnt : ∀ l : List ℂ, (l.flatMap fun u ↦ List.replicate (ord u) u).count w =
          (l.map fun u ↦ if w = u then ord u else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
          congr 1
          by_cases hwa : w = a
          · subst hwa; simp
          · have hne : a ≠ w := Ne.symm hwa
            simp [hwa, List.count_replicate, hne]
      rw [hcnt]
      change ((S.toList : Multiset ℂ).map fun u ↦ if w = u then ord u else 0).sum =
        ∑ u ∈ S, if w = u then ord u else 0
      rw [Finset.coe_toList]; rfl
    rw [hLcount, Finset.sum_ite_eq]
    by_cases hwS : w ∈ S
    · rw [if_pos hwS]
    · rw [if_neg hwS]
      have hFw : F w ≠ 0 := fun h0 ↦ hwS ((hS_mem w).mpr ⟨hwA, h0⟩)
      have hnot1 : ¬ (1 ≤ ord w) := fun h1 ↦ hFw ((hord_pos_iff w hw_ne).mpr h1)
      change ord w = 0
      omega
  · rw [hqr]
    simp only [C', hNn, U]
    congr 1
    exact (hws_prod id).symm
  · intro z hz
    rw [hFGΘ z hz, hGeq z hz]
    simp only [Θ]
    rw [hws_prod (fun u ↦ j (z / u) q)]

/-- Corollary of Lemma 10.3.4: if a holomorphic function `F` on `ℂˣ` satisfying
`F(qz) = C z^{-n} F(z)` has more than `n` distinct zeros in `fundAnnulus q ρ`, then `F ≡ 0`. -/
theorem eq_zero_of_card_zeros_gt {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0)
    {n : ℕ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → F (q * z) = C * z ^ (-(n : ℤ)) * F z)
    {ρ : ℝ} (hρ : 0 < ρ) {S : Finset ℂ} (hcard : n < S.card)
    (hS : ∀ w ∈ S, w ∈ fundAnnulus q ρ ∧ F w = 0) :
    ∀ z : ℂ, z ≠ 0 → F z = 0 := by
  rcases zero_count_functional_equation hq0 hq1 hC hF hfe hρ with h0 | ⟨ws, _, _, _, _, hord, _, _⟩
  · exact h0
  · exfalso
    have hsub : S ⊆ Finset.univ.image ws := by
      intro w hw
      have ⟨hwA, hFw⟩ := hS w hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (mul_pos hq0 hρ) hwA.1)
      have hcard_pos : 0 < (Finset.univ.filter fun i : Fin n ↦ ws i = w).card := by
        by_contra h0
        have hc0 : (Finset.univ.filter fun i : Fin n ↦ ws i = w).card = 0 := by omega
        have hord0 : analyticOrderAt F w = 0 := by simpa [hc0] using hord w hwA
        have hF_an : AnalyticAt ℂ F w := (hF.analyticOnNhd isOpen_compl_singleton) w hw_ne
        obtain ⟨g, _, hgw, hfac⟩ := hF_an.analyticOrderAt_eq_natCast.mp hord0
        have hval := hfac.self_of_nhds
        simp only [pow_zero, one_smul] at hval
        exact hgw (hval.symm.trans hFw)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hle := Finset.card_le_card hsub
    have hle2 : (Finset.univ.image ws).card ≤ n := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := ws)
    omega

end MockTheta.MockThetaConjectures.Hickerson
