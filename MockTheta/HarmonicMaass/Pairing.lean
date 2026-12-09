import Mathlib
import MockTheta.HarmonicMaass.Defs
import MockTheta.HarmonicMaass.Harmonic

/-!
# The Petersson product and the Bruinier–Funke pairing

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.4 The Bruinier–Funke pairing.

The Petersson product and its properties, Green's formula under a graph, cosets and cusp widths,
the Bruinier–Funke coefficient formula, and "a non-trivial shadow forces a non-trivial principal
part".

## Main declarations
* `IsCuspReps`, `IsCuspWidth` — cusp representatives and cusp widths.
* `petersson_props` — the claims of Definition 9.4.1 (`p8:def:bfpair`).
* `green_under_graph` — Lemma 9.4.2 (`p8:lem:greenFT`).
* `coset_T_orbits` — Lemma 9.4.3 (`p8:lem:cosetorbits`).
* `bruinierFunke_coeff` — Proposition 9.4.4 (`p8:prop:bfcoeff`), the pairing as a finite sum of coefficient products.
* `nontrivial_principal_part_of_nontrivial_shadow` — Lemma 9.4.6 (`p8:lem:bfkey`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.10.3`, `9.4.1`, `9.4.2`,
`9.4.3`, `9.4.4`, `9.4.6`.

Cusps are represented by matrices (`p8:rem:cuspconv`): since `-1 ∈ Γ̂`, the `Γ̂`-orbits on
`ℚ ∪ {∞}` correspond to the double cosets `Γ̂ \ SL₂(ℤ) / ⟨T⟩`, `A ↦ A∞`. An existential form of
`bruinierFunke_coeff` (representatives and singular parts constructed) is
`bruinierFunke_coeff_exists` in `HarmonicMaass/FullClauses.lean`.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee)

/-- `As : Fin s → SL₂(ℤ)` represents the cusps of `Γ`: every `A ∈ SL₂(ℤ)` lies in
`Γ̂ · As i · ⟨T⟩` for exactly one `i` (`A∞ ∈ Γ̂ · (As i)∞`). -/
def IsCuspReps (Γ : Subgroup SL(2, ℤ)) {s : ℕ} (As : Fin s → SL(2, ℤ)) : Prop :=
  ∀ A : SL(2, ℤ), ∃! i : Fin s, ∃ g ∈ hatGamma Γ, ∃ n : ℤ, A = g * As i * ModularGroup.T ^ n

/-- `w` is the width of the cusp `A∞`: the least `w ≥ 1` with `A Tʷ A⁻¹ ∈ Γ̂`. -/
def IsCuspWidth (Γ : Subgroup SL(2, ℤ)) (A : SL(2, ℤ)) (w : ℕ) : Prop :=
  IsLeast {n : ℕ | 1 ≤ n ∧ A * ModularGroup.T ^ (n : ℤ) * A⁻¹ ∈ hatGamma Γ} w

private lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private lemma jAut_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : jAut γ τ ≠ 0 := by
  intro h
  have hτ' : 0 < τ.im := hτ
  have him := congrArg Complex.im h
  simp [jAut] at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h
    simp [jAut, hc] at hre
    have := det_SL γ
    rw [show (γ 1 1 : ℂ) = 0 by exact_mod_cast hre, show (γ 1 0 : ℂ) = 0 by exact_mod_cast hc]
      at this
    simp at this
  · linarith

private lemma mob_im (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    (mob γ τ).im = τ.im / Complex.normSq (jAut γ τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [mob, Complex.div_im]
  simp only [jAut, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_add]
  rw [← sub_div]
  congr 1
  linear_combination τ.im * hdet

private lemma mob_mem (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) : mob γ τ ∈ uhp := by
  show 0 < (mob γ τ).im
  rw [mob_im γ hτ]
  exact div_pos hτ (Complex.normSq_pos.2 (jAut_ne_zero γ hτ))

private lemma hasDerivAt_mob (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    HasDerivAt (mob γ) (1 / jAut γ τ ^ 2) τ := by
  have hj := jAut_ne_zero γ hτ
  have h1 : HasDerivAt (fun z : ℂ ↦ (γ 0 0 : ℂ) * z + γ 0 1) (γ 0 0 : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (jAut γ) (γ 1 0 : ℂ) τ := by
    unfold jAut
    simpa using ((hasDerivAt_id τ).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  refine (h1.div h2 hj).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hj) (pow_ne_zero 2 hj)]
  have := det_SL γ
  simp only [jAut] at hj ⊢
  linear_combination ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * this

private lemma differentiableAt_jAut_cpow (γ : SL(2, ℤ)) (s : ℂ) {τ : ℂ} (hτ : τ ∈ uhp) :
    DifferentiableAt ℂ (fun z ↦ jAut γ z ^ s) τ := by
  by_cases hc : (γ 1 0 : ℂ) = 0
  · have : (fun z ↦ jAut γ z ^ s) = fun _ ↦ (γ 1 1 : ℂ) ^ s := by
      funext z; simp [jAut, hc]
    rw [this]; exact differentiableAt_const _
  · have hτ' : 0 < τ.im := hτ
    have hslit : jAut γ τ ∈ Complex.slitPlane := by
      refine Or.inr ?_
      simp only [jAut, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero]
      exact mul_ne_zero (by exact_mod_cast hc) hτ'.ne'
    have hd : DifferentiableAt ℂ (jAut γ) τ := by unfold jAut; fun_prop
    exact hd.cpow (differentiableAt_const _) hslit


private lemma mob_mul (A B : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    mob (A * B) τ = mob A (mob B τ) ∧ jAut (A * B) τ = jAut A (mob B τ) * jAut B τ := by
  have hB := jAut_ne_zero B hτ
  have hAB : jAut A (mob B τ) ≠ 0 := jAut_ne_zero A (mob_mem B hτ)
  have hjAB : jAut (A * B) τ ≠ 0 := jAut_ne_zero (A * B) hτ
  simp only [mob, jAut] at hB hAB hjAB ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hjAB ⊢
  push_cast at hjAB ⊢
  constructor
  · rw [div_eq_div_iff hjAB hAB]
    field_simp
    ring
  · field_simp
    ring

/-- A representative in `Γ` of an element of `Γ̂ = Γ ∪ -Γ`. -/
private lemma hat_rep {Γ : Subgroup SL(2, ℤ)} {g : SL(2, ℤ)} (hg : g ∈ hatGamma Γ) :
    ∃ g₀ ∈ Γ, (∀ z, mob g₀ z = mob g z) ∧ ∀ z, ‖jAut g₀ z‖ = ‖jAut g z‖ := by
  rcases hg with hg | hg
  · exact ⟨g, hg, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨-g, hg, fun z => ?_, fun z => ?_⟩
    · unfold mob jAut
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
      rw [show (-(g 0 0 : ℂ) * z + -(g 0 1 : ℂ)) = -((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) by ring,
        show (-(g 1 0 : ℂ) * z + -(g 1 1 : ℂ)) = -((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring, neg_div_neg_eq]
    · unfold jAut
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
      rw [show (-(g 1 0 : ℂ) * z + -(g 1 1 : ℂ)) = -((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring, norm_neg]

private lemma slash_mul_rel {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : HasWeightMultiplier k Γ lam F) {g g₀ : SL(2, ℤ)} (hg₀ : g₀ ∈ Γ)
    (hmob : ∀ z, mob g₀ z = mob g z) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR k F (g * γ) τ =
      (lam g₀ * (jAut (g * γ) τ ^ (-(k : ℂ)) * jAut g₀ (mob γ τ) ^ (k : ℂ) * jAut γ τ ^ (k : ℂ))) *
        slashR k F γ τ := by
  have hτ' := mob_mem γ hτ
  have h1 := (hF g₀ hg₀).2 (mob γ τ) hτ'
  unfold slashR at h1 ⊢
  have hj0 := jAut_ne_zero g₀ hτ'
  have hjγ := jAut_ne_zero γ hτ
  have hc : ∀ z : ℂ, z ≠ 0 → z ^ (-(k : ℂ)) * z ^ (k : ℂ) = 1 := fun z hz => by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]
  have hF0 : F (mob g₀ (mob γ τ)) = lam g₀ * F (mob γ τ) * jAut g₀ (mob γ τ) ^ (k : ℂ) := by
    rw [← h1]; linear_combination (-F (mob g₀ (mob γ τ))) * hc _ hj0
  rw [(mob_mul g γ hτ).1, ← hmob, hF0]
  linear_combination (-(lam g₀ * F (mob γ τ) * jAut g₀ (mob γ τ) ^ (k : ℂ) *
    jAut (g * γ) τ ^ (-(k : ℂ)))) * hc _ hjγ

private lemma norm_cpow_negk (z : ℂ) (k : ℝ) : ‖z ^ (-(k : ℂ))‖ = ‖z‖ ^ (-k) := by
  rw [show (-(k : ℂ)) = ((-k : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

private lemma norm_slash_factor {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {g g₀ : SL(2, ℤ)} (hg₀ : g₀ ∈ Γ) (hl : ∀ γ ∈ Γ, ‖lam γ‖ = 1)
    (hnorm : ∀ z, ‖jAut g₀ z‖ = ‖jAut g z‖) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    ‖lam g₀ * (jAut (g * γ) τ ^ (-(k : ℂ)) * jAut g₀ (mob γ τ) ^ (k : ℂ) * jAut γ τ ^ (k : ℂ))‖
      = 1 := by
  have ha := norm_pos_iff.2 (jAut_ne_zero g (mob_mem γ hτ))
  have hb := norm_pos_iff.2 (jAut_ne_zero γ hτ)
  rw [norm_mul, hl g₀ hg₀, one_mul, norm_mul, norm_mul, norm_cpow_negk, norm_cpow_real,
    norm_cpow_real, (mob_mul g γ hτ).2, hnorm, norm_mul, Real.mul_rpow ha.le hb.le,
    Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  field_simp

private lemma hat_mul_inv {Γ : Subgroup SL(2, ℤ)} {g g' : SL(2, ℤ)} (hg : g ∈ hatGamma Γ)
    (hg' : g' ∈ hatGamma Γ) : g' * g⁻¹ ∈ hatGamma Γ := by
  rcases hg with hg | hg <;> rcases hg' with hg' | hg'
  · exact Or.inl (Γ.mul_mem hg' (Γ.inv_mem hg))
  · exact Or.inr (by rw [← neg_mul]; exact Γ.mul_mem hg' (Γ.inv_mem hg))
  · exact Or.inr (by rw [← mul_neg, ← inv_neg]; exact Γ.mul_mem hg' (Γ.inv_mem hg))
  · exact Or.inl (by
      rw [show g' * g⁻¹ = (-g') * (-g)⁻¹ by rw [inv_neg, neg_mul_neg]]
      exact Γ.mul_mem hg' (Γ.inv_mem hg))

private lemma one_mem_hat (Γ : Subgroup SL(2, ℤ)) : (1 : SL(2, ℤ)) ∈ hatGamma Γ := Or.inl Γ.one_mem

private lemma integrand_hat {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {g₁ g₂ : ℂ → ℂ} (h₁ : HasWeightMultiplier k Γ lam g₁) (h₂ : HasWeightMultiplier k Γ lam g₂)
    {g : SL(2, ℤ)} (hg : g ∈ hatGamma Γ) (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    peterssonIntegrand k g₁ g₂ (g * γ) τ = peterssonIntegrand k g₁ g₂ γ τ := by
  obtain ⟨g₀, hg₀, hmob, hnorm⟩ := hat_rep hg
  have hl : ∀ γ ∈ Γ, ‖lam γ‖ = 1 := fun γ hγ => (h₁ γ hγ).1
  unfold peterssonIntegrand
  rw [slash_mul_rel h₁ hg₀ hmob γ hτ, slash_mul_rel h₂ hg₀ hmob γ hτ]
  set c := lam g₀ * (jAut (g * γ) τ ^ (-(k : ℂ)) * jAut g₀ (mob γ τ) ^ (k : ℂ) * jAut γ τ ^ (k : ℂ))
  have hc : c * conj c = 1 := by
    rw [RCLike.mul_conj, norm_slash_factor hg₀ hl hnorm γ hτ]; simp
  rw [map_mul]
  linear_combination (slashR k g₁ γ τ * conj (slashR k g₂ γ τ) * ((τ.im ^ k / τ.im ^ 2 : ℝ) : ℂ)) * hc

private lemma fdSet_sub_uhp : fdSet ⊆ uhp := fun _ h => h.1

private lemma petersson_indep {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ}
    {g₁ g₂ : ℂ → ℂ} (h₁ : HasWeightMultiplier k Γ lam g₁) (h₂ : HasWeightMultiplier k Γ lam g₂)
    {m : ℕ} (γs γs' : Fin m → SL(2, ℤ)) (hγs : IsCosetReps Γ γs) (hγs' : IsCosetReps Γ γs') :
    petersson k γs g₁ g₂ = petersson k γs' g₁ g₂ := by
  have hex : ∀ j, ∃ i, ∃ g ∈ hatGamma Γ, γs' j = g * γs i := fun j => (hγs (γs' j)).exists
  choose σ g hg hσ using hex
  have hinj : Function.Injective σ := by
    intro j j' hjj
    have h1 : γs' j' = (g j' * (g j)⁻¹) * γs' j := by
      rw [hσ j, hσ j', hjj]; group
    exact ((hγs' (γs' j')).unique ⟨1, one_mem_hat Γ, by rw [one_mul]⟩
      ⟨_, hat_mul_inv (hg j) (hg j'), h1⟩).symm
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hinj
  have hs : MeasurableSet fdSet := by
    show MeasurableSet ({τ : ℂ | 0 < τ.im} ∩ ({τ : ℂ | (abs ∘ Complex.re) τ ≤ 1 / 2} ∩ {τ : ℂ | 1 ≤ ‖τ‖}))
    exact (measurableSet_lt measurable_const Complex.measurable_im).inter
      ((measurableSet_le (measurable_abs.comp Complex.measurable_re) measurable_const).inter
        (measurableSet_le measurable_const measurable_norm))
  have key : ∑ j : Fin m, ∫ τ in fdSet, peterssonIntegrand k g₁ g₂ (γs' j) τ =
      ∑ j : Fin m, (fun i => ∫ τ in fdSet, peterssonIntegrand k g₁ g₂ (γs i) τ)
        (Equiv.ofBijective σ hbij j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    refine setIntegral_congr_fun hs fun τ hτ => ?_
    simp only [Equiv.ofBijective_apply]
    rw [hσ j, integrand_hat h₁ h₂ (hg j) _ (fdSet_sub_uhp hτ)]
  unfold petersson
  rw [key]
  exact congrArg _ (Equiv.sum_comp (Equiv.ofBijective σ hbij)
    (fun i => ∫ τ in fdSet, peterssonIntegrand k g₁ g₂ (γs i) τ)).symm

private lemma countable_SL2Z : Countable SL(2, ℤ) := by
  haveI : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by unfold Matrix; infer_instance
  unfold Matrix.SpecialLinearGroup; infer_instance

private lemma fdSet_measurable : MeasurableSet fdSet := by
  show MeasurableSet ({τ : ℂ | 0 < τ.im} ∩ ({τ : ℂ | (abs ∘ Complex.re) τ ≤ 1 / 2} ∩ {τ : ℂ | 1 ≤ ‖τ‖}))
  exact (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le (measurable_abs.comp Complex.measurable_re) measurable_const).inter
      (measurableSet_le measurable_const measurable_norm))

private lemma mob_one (τ : ℂ) : mob 1 τ = τ := by simp [mob, jAut]

private lemma fd_cover {τ : ℂ} (hτ : τ ∈ uhp) : ∃ A : SL(2, ℤ), ∃ z ∈ fdSet, τ = mob A z := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (⟨τ, hτ⟩ : UpperHalfPlane)
  have hz : ((g • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = mob g τ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [mob, jAut]
  refine ⟨g⁻¹, mob g τ, ⟨mob_mem g hτ, ?_, ?_⟩, ?_⟩
  · rw [← hz]; exact hg.2
  · have h1 := hg.1
    rw [Complex.normSq_eq_norm_sq, hz] at h1
    nlinarith [norm_nonneg (mob g τ)]
  · rw [← (mob_mul g⁻¹ g hτ).1, inv_mul_cancel, mob_one]

private lemma petersson_pos {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {S : ℂ → ℂ}
    (hS : HasWeightMultiplier k Γ lam S) (hSc : ContinuousOn S uhp) (hne : ∃ τ ∈ uhp, S τ ≠ 0)
    {m : ℕ} (γs : Fin m → SL(2, ℤ)) (hγs : IsCosetReps Γ γs)
    (hint : ∀ j, IntegrableOn (peterssonIntegrand k S S (γs j)) fdSet) :
    (petersson k γs S S).im = 0 ∧ 0 < (petersson k γs S S).re := by
  have hs := fdSet_measurable
  set r : Fin m → ℂ → ℝ := fun j τ ↦
    Complex.normSq (slashR k S (γs j) τ) * (τ.im ^ k / τ.im ^ 2) with hrdef
  have hr : ∀ j τ, peterssonIntegrand k S S (γs j) τ = ((r j τ : ℝ) : ℂ) := by
    intro j τ; unfold peterssonIntegrand; rw [Complex.mul_conj]; simp [hrdef]
  have hI : ∀ j, ∫ τ in fdSet, peterssonIntegrand k S S (γs j) τ =
      ((∫ τ in fdSet, r j τ : ℝ) : ℂ) := by
    intro j; simp_rw [hr]; exact integral_ofReal
  have hrint : ∀ j, IntegrableOn (r j) fdSet := by
    intro j; have := (hint j).re; simpa [hr] using this
  have hr0 : ∀ j, ∀ τ ∈ fdSet, 0 ≤ r j τ := fun j τ hτ =>
    mul_nonneg (Complex.normSq_nonneg _)
      (div_nonneg (Real.rpow_nonneg (le_of_lt hτ.1) _) (sq_nonneg _))
  have hIn : ∀ j, 0 ≤ ∫ τ in fdSet, r j τ := fun j => setIntegral_nonneg hs (hr0 j)
  -- a set of positive measure where `S ∘ A` does not vanish
  have hU : IsOpen (uhp ∩ S ⁻¹' {0}ᶜ) :=
    hSc.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im)
      isOpen_compl_singleton
  obtain ⟨τ₀, hτ₀, hS0⟩ := hne
  have hUpos : 0 < volume (uhp ∩ S ⁻¹' {0}ᶜ) := hU.measure_pos volume ⟨τ₀, hτ₀, hS0⟩
  set V : SL(2, ℤ) → Set ℂ := fun A ↦ {z | z ∈ fdSet ∧ mob A z ∈ uhp ∩ S ⁻¹' {0}ᶜ} with hV
  have hcov : uhp ∩ S ⁻¹' {0}ᶜ ⊆ ⋃ A, mob A '' V A := by
    intro τ hτ
    obtain ⟨A, z, hz, rfl⟩ := fd_cover hτ.1
    exact Set.mem_iUnion.2 ⟨A, z, ⟨hz, hτ⟩, rfl⟩
  have hexA : ∃ A, volume (V A) ≠ 0 := by
    by_contra hall
    push_neg at hall
    haveI := countable_SL2Z
    have : volume (⋃ A, mob A '' V A) = 0 := by
      refine measure_iUnion_null fun A => ?_
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (hall A)
      intro z hz
      exact ((hasDerivAt_mob A hz.1.1).differentiableAt.restrictScalars ℝ).differentiableWithinAt
    exact hUpos.ne' (measure_mono_null hcov this)
  obtain ⟨A, hA⟩ := hexA
  obtain ⟨j, g, hg, hAg⟩ := (hγs A).exists
  obtain ⟨g₀, hg₀, hmob, -⟩ := hat_rep hg
  have hVpos : ∀ z ∈ V A, 0 < r j z := by
    intro z ⟨hz, hzU⟩
    have hzu : z ∈ uhp := hz.1
    have hrel := slash_mul_rel hS hg₀ hmob (γs j) hzu
    rw [← hAg] at hrel
    have hA0 : slashR k S A z ≠ 0 := by
      unfold slashR
      exact mul_ne_zero ((Complex.cpow_ne_zero_iff).2 (Or.inl (jAut_ne_zero A hzu))) hzU.2
    have hj0 : slashR k S (γs j) z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrel; exact hA0 hrel
    have him : 0 < z.im := hzu
    exact mul_pos (Complex.normSq_pos.2 hj0) (div_pos (Real.rpow_pos_of_pos him _) (by positivity))
  have hjpos : 0 < ∫ τ in fdSet, r j τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall (hr0 j))) (hrint j)]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hA) (measure_mono fun z hz => ⟨?_, hz.1⟩)
    exact (hVpos z hz).ne'
  have hP : petersson k γs S S = (((1 / m : ℝ) * ∑ i, ∫ τ in fdSet, r i τ : ℝ) : ℂ) := by
    unfold petersson
    simp_rw [hI]
    push_cast; rfl
  rw [hP, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_pos (by have := j.pos; positivity) ?_⟩
  exact Finset.sum_pos' (fun i _ => hIn i) ⟨j, Finset.mem_univ _, hjpos⟩

/-! ### Row 9.4.1 (properties): the Petersson product (`p8:def:bfpair`) -/

/-- **Definition 9.4.1, claims** (`p8:def:bfpair`). For functions `g₁, g₂` of weight `k` on `Γ`
with the same multiplier, `⟨g₁, g₂⟩_k` does not depend on the system of representatives (when the
integrals converge absolutely); and `⟨S, S⟩_k > 0` for `S` continuous, not identically zero,
with absolutely convergent integrals. -/
theorem petersson_props {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) (k : ℝ)
    (lam : SL(2, ℤ) → ℂ) :
    (∀ {g₁ g₂ : ℂ → ℂ}, HasWeightMultiplier k Γ lam g₁ → HasWeightMultiplier k Γ lam g₂ →
      ∀ {m : ℕ} (γs γs' : Fin m → SL(2, ℤ)), IsCosetReps Γ γs → IsCosetReps Γ γs' →
      (∀ j, IntegrableOn (peterssonIntegrand k g₁ g₂ (γs j)) fdSet) →
      (∀ j, IntegrableOn (peterssonIntegrand k g₁ g₂ (γs' j)) fdSet) →
      petersson k γs g₁ g₂ = petersson k γs' g₁ g₂) ∧
    (∀ {S : ℂ → ℂ}, HasWeightMultiplier k Γ lam S → ContinuousOn S uhp →
      (∃ τ ∈ uhp, S τ ≠ 0) →
      ∀ {m : ℕ} (γs : Fin m → SL(2, ℤ)), IsCosetReps Γ γs →
      (∀ j, IntegrableOn (peterssonIntegrand k S S (γs j)) fdSet) →
      (petersson k γs S S).im = 0 ∧ 0 < (petersson k γs S S).re) := by
  refine ⟨?_, ?_⟩
  · intro g₁ g₂ h₁ h₂ m γs γs' hγs hγs' _ _
    exact petersson_indep h₁ h₂ γs γs' hγs hγs'
  · intro S hS hSc hne m γs hγs hint
    exact petersson_pos hS hSc hne γs hγs hint


/-- Partial derivative in the first variable of a `C¹` function. -/
private lemma hasDerivAt_fst_of_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x => F (x, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have hd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hg : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hd.comp_hasDerivAt p.1 hg

private lemma hasDerivAt_snd_of_contDiffOn {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun y => F (p.1, y)) (fderiv ℝ F p (0, 1)) p.2 := by
  have hd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hg : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hd.comp_hasDerivAt p.2 hg

private lemma continuousOn_fderiv_apply {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (w : ℝ × ℝ) : ContinuousOn (fun p => fderiv ℝ F p w) U :=
  ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)

/-- The region under a graph is closed. -/
private lemma isClosed_underGraph {a b T₀ : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ T₀} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 - φ p.1) (Icc a b ×ˢ univ) :=
    continuous_snd.continuousOn.sub (hφ.comp continuous_fst.continuousOn (fun p hp => hp.1))
  have h2 := h1.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
    (isClosed_Ici (a := (0:ℝ)))
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ T₀} := isClosed_le continuous_snd continuous_const
  convert h2.inter h3 using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ici,
    sub_nonneg]
  tauto

/-- Fubini on the region under a graph. -/
private lemma setIntegral_underGraph {a b T₀ : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hT : ∀ u ∈ Icc a b, φ u ≤ T₀) {f : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ T₀}) :
    ∫ p in {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ T₀}, f p =
      ∫ u in a..b, ∫ v in φ u..T₀, f (u, v) := by
  set R := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ T₀}
  have hR : MeasurableSet R := (isClosed_underGraph hφ).measurableSet
  rw [← integral_indicator hR, Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hf.integrable_indicator hR),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext u
  by_cases hu : u ∈ Icc a b
  · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (hT u hu),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    ext v
    by_cases hv : v ∈ Icc (φ u) T₀
    · rw [indicator_of_mem hv, indicator_of_mem (show (u, v) ∈ R from ⟨hu, hv.1, hv.2⟩)]
    · rw [indicator_of_notMem hv, indicator_of_notMem]
      exact fun h => hv ⟨h.2.1, h.2.2⟩
  · rw [indicator_of_notMem hu]
    have : ∀ v, R.indicator f (u, v) = 0 := fun v =>
      indicator_of_notMem (fun (h : (u, v) ∈ R) => hu h.1) _
    simp only [this, integral_zero]


open Complex in
/-- Part (1) for the `B` term. -/
private lemma green_B {a b δ μ₀ T₀ : ℝ} (hab : a < b) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo (a - δ) (b + δ)))
    (hμ : ∀ u ∈ Icc a b, μ₀ < φ u) (hT : ∀ u ∈ Icc a b, φ u < T₀)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hRU : Icc (a - δ) (b + δ) ×ˢ Icc μ₀ T₀ ⊆ U)
    {B : ℝ × ℝ → ℂ} (hB : ContDiffOn ℝ 1 B U) :
    ∫ u in a..b, ∫ v in φ u..T₀, fderiv ℝ B (u, v) (1, 0) =
      (∫ v in φ b..T₀, B (b, v)) - (∫ v in φ a..T₀, B (a, v)) +
        ∫ u in a..b, B (u, φ u) * ((deriv φ u : ℝ) : ℂ) := by
  have hIccIoo : Icc a b ⊆ Ioo (a - δ) (b + δ) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hφc : ContinuousOn φ (Ioo (a - δ) (b + δ)) := hφ.continuousOn
  have hBc : ContinuousOn B U := hB.continuousOn
  -- the auxiliary function `C (u, t) = ∫_t^{T₀} B (u, w) dw`
  set C : ℝ × ℝ → ℂ := fun q => ∫ w in q.2..T₀, B (q.1, w) with hCdef
  set N : Set (ℝ × ℝ) := Ioo (a - δ) (b + δ) ×ˢ Ioo μ₀ T₀ with hNdef
  have hN : IsOpen N := isOpen_Ioo.prod isOpen_Ioo
  have hsub : ∀ q ∈ N,
      C q = ∫ s in (0:ℝ)..1, ((T₀ - q.2 : ℝ) : ℂ) * B (q.1, q.2 + (T₀ - q.2) * s) := by
    intro q _
    rw [intervalIntegral.integral_const_mul, ← Complex.real_smul,
      intervalIntegral.smul_integral_comp_add_mul (f := fun w => B (q.1, w))]
    simp [hCdef]
  have hCcd : ContDiffOn ℝ 1 C N := by
    have hmaps : MapsTo (fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.1.2 + (T₀ - x.1.2) * x.2))
        (N ×ˢ uIcc 0 1) U := by
      rintro ⟨⟨u, t⟩, s⟩ ⟨⟨hu, ht⟩, hs⟩
      rw [uIcc_of_le zero_le_one] at hs
      apply hRU
      refine ⟨Ioo_subset_Icc_self hu, ?_, ?_⟩ <;> simp only <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    have h1 : ContDiffOn ℝ 1 (fun x : (ℝ × ℝ) × ℝ => B (x.1.1, x.1.2 + (T₀ - x.1.2) * x.2))
        (N ×ˢ uIcc 0 1) :=
      hB.comp (by fun_prop) hmaps
    have h2 : ContDiff ℝ 1 (fun x : (ℝ × ℝ) × ℝ => ((T₀ - x.1.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_snd.comp contDiff_fst))
    have := ContDiffOn.parametric_intervalIntegral (μ := volume) hN (a := 0) (b := 1)
      (f := fun q s => ((T₀ - q.2 : ℝ) : ℂ) * B (q.1, q.2 + (T₀ - q.2) * s))
      (h2.contDiffOn.mul h1)
    exact this.congr hsub
  -- `G u = C (u, φ u)` on the open set `O ⊇ [a, b]`
  set O : Set ℝ := Ioo (a - δ) (b + δ) ∩ φ ⁻¹' Ioo μ₀ T₀ with hOdef
  have hO : IsOpen O := hφc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  have hIccO : Icc a b ⊆ O := fun u hu => ⟨hIccIoo hu, hμ u hu, hT u hu⟩
  have hGcd : ContDiffOn ℝ 1 (fun u => C (u, φ u)) O :=
    hCcd.comp (contDiffOn_id.prodMk (hφ.mono inter_subset_left)) (fun u hu => ⟨hu.1, hu.2⟩)
  -- partial derivatives of `C`
  have hCt : ∀ q ∈ N, fderiv ℝ C q (0, 1) = -B q := by
    intro q hq
    have h1 := hasDerivAt_snd_of_contDiffOn hN hCcd hq
    set V : Set ℝ := {w | (q.1, w) ∈ U} with hVdef
    have hV : IsOpen V := hU.preimage (Continuous.prodMk_right q.1)
    have hBV : ContinuousOn (fun w => B (q.1, w)) V :=
      hBc.comp (Continuous.prodMk_right q.1).continuousOn (fun w hw => hw)
    have hIV : uIcc q.2 T₀ ⊆ V := by
      intro w hw
      rw [uIcc_of_le hq.2.2.le] at hw
      exact hRU ⟨Ioo_subset_Icc_self hq.1, by linarith [hq.2.1, hw.1], hw.2⟩
    have h2 := intervalIntegral.integral_hasDerivAt_left (b := T₀)
      ((hBV.mono hIV).intervalIntegrable) (hBV.stronglyMeasurableAtFilter hV _ (hIV left_mem_uIcc))
      (hBV.continuousAt (hV.mem_nhds (hIV left_mem_uIcc)))
    exact h1.unique h2
  have hCu : ∀ u ∈ Icc a b,
      fderiv ℝ C (u, φ u) (1, 0) = ∫ v in φ u..T₀, fderiv ℝ B (u, v) (1, 0) := by
    intro u hu
    have hq : (u, φ u) ∈ N := ⟨hIccIoo hu, hμ u hu, hT u hu⟩
    have h1 := hasDerivAt_fst_of_contDiffOn hN hCcd hq
    set K2 : Set (ℝ × ℝ) := Icc (a - δ / 2) (b + δ / 2) ×ˢ Icc μ₀ T₀
    have hK2 : K2 ⊆ U := fun p hp => hRU ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((continuousOn_fderiv_apply hU hB ((1 : ℝ), (0 : ℝ))).mono hK2)
    have huK : u ∈ Icc (a - δ / 2) (b + δ / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hs : Ioo (a - δ / 2) (b + δ / 2) ∈ 𝓝 u :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsl : ∀ x ∈ Icc (a - δ / 2) (b + δ / 2),
        ContinuousOn (fun w => B (x, w)) (uIcc (φ u) T₀) := by
      intro x hx
      rw [uIcc_of_le (hT u hu).le]
      exact hBc.comp (Continuous.prodMk_right x).continuousOn
        (fun w hw => hK2 ⟨hx, by linarith [hw.1, hμ u hu], hw.2⟩)
    have hderc : ContinuousOn (fun w => fderiv ℝ B (u, w) (1, 0)) (uIcc (φ u) T₀) := by
      rw [uIcc_of_le (hT u hu).le]
      exact (continuousOn_fderiv_apply hU hB _).comp (Continuous.prodMk_right u).continuousOn
        (fun w hw => hK2 ⟨huK, by linarith [hw.1, hμ u hu], hw.2⟩)
    have h2 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x w => B (x, w)) (F' := fun x w => fderiv ℝ B (x, w) (1, 0)) (x₀ := u)
      (bound := fun _ => M) hs
      (Filter.eventually_of_mem hs fun x hx =>
        by rw [uIoc_of_le (hT u hu).le]
           exact ((hsl x (Ioo_subset_Icc_self hx)).intervalIntegrable).1.aestronglyMeasurable)
      ((hsl u huK).intervalIntegrable)
      (by rw [uIoc_of_le (hT u hu).le]; exact hderc.intervalIntegrable.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w hw x hx => by
        rw [uIoc_of_le (hT u hu).le] at hw
        exact hM (x, w) ⟨Ioo_subset_Icc_self hx, by linarith [hw.1, hμ u hu], hw.2⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun w hw x hx => by
        rw [uIoc_of_le (hT u hu).le] at hw
        exact hasDerivAt_fst_of_contDiffOn (p := (x, w)) hU hB
          (hK2 ⟨Ioo_subset_Icc_self hx, by linarith [hw.1, hμ u hu], hw.2⟩))
    exact h1.unique h2.2
  -- derivative of `G`
  have hGd : ∀ u ∈ Icc a b, deriv (fun u => C (u, φ u)) u =
      (∫ v in φ u..T₀, fderiv ℝ B (u, v) (1, 0)) - B (u, φ u) * ((deriv φ u : ℝ) : ℂ) := by
    intro u hu
    have hq : (u, φ u) ∈ N := ⟨hIccIoo hu, hμ u hu, hT u hu⟩
    have hC : HasFDerivAt C (fderiv ℝ C (u, φ u)) (u, φ u) :=
      ((hCcd.contDiffAt (hN.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    have hφd : HasDerivAt φ (deriv φ u) u :=
      ((hφ.contDiffAt (isOpen_Ioo.mem_nhds (hIccIoo hu))).differentiableAt one_ne_zero).hasDerivAt
    have hγ : HasDerivAt (fun u => (u, φ u)) ((1 : ℝ), deriv φ u) u := (hasDerivAt_id u).prodMk hφd
    rw [show (fun u => C (u, φ u)) = C ∘ (fun u => (u, φ u)) from rfl,
      (hC.comp_hasDerivAt u hγ).deriv]
    have hsplit : ((1 : ℝ), deriv φ u) = ((1 : ℝ), (0 : ℝ)) + deriv φ u • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hCu u hu, hCt _ hq, Complex.real_smul]
    ring
  have hGint : IntervalIntegrable (deriv fun u => C (u, φ u)) volume a b :=
    ((hGcd.continuousOn_deriv_of_isOpen hO le_rfl).mono
      (by rw [uIcc_of_le hab.le]; exact hIccO)).intervalIntegrable
  have hFTC : ∫ u in a..b, deriv (fun u => C (u, φ u)) u = C (b, φ b) - C (a, φ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => C (u, φ u))
      (fun u hu => ?_) hGint
    rw [uIcc_of_le hab.le] at hu
    exact ((hGcd.contDiffAt (hO.mem_nhds (hIccO hu))).differentiableAt one_ne_zero).hasDerivAt
  have hBφint : IntervalIntegrable (fun u => B (u, φ u) * ((deriv φ u : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    refine ContinuousOn.mul ?_ ?_
    · exact hBc.comp (continuousOn_id.prodMk (hφc.mono hIccIoo))
        (fun u hu => hRU ⟨Ioo_subset_Icc_self (hIccIoo hu), (hμ u hu).le, (hT u hu).le⟩)
    · exact continuous_ofReal.comp_continuousOn
        ((hφ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hIccIoo)
  calc ∫ u in a..b, ∫ v in φ u..T₀, fderiv ℝ B (u, v) (1, 0)
      = ∫ u in a..b, (deriv (fun u => C (u, φ u)) u + B (u, φ u) * ((deriv φ u : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [uIcc_of_le hab.le] at hu
        simp only [hGd u hu, sub_add_cancel]
    _ = _ := by
        rw [intervalIntegral.integral_add hGint hBφint, hFTC]

/-! ### Row 9.4.2: Green's formula under a graph (`p8:lem:greenFT`) -/

/-- **Lemma 9.4.2** (`p8:lem:greenFT`). Let `a < b`, `δ > 0`, `φ` be `C¹` on `(a - δ, b + δ)`,
`μ₀ < min_{[a,b]} φ`, `T₀ > max_{[a,b]} φ`, `A, B` complex `C¹` functions on an open set `U`
containing `[a-δ, b+δ] × [μ₀, T₀]`, and `R = {(u, v) : a ≤ u ≤ b, φ(u) ≤ v ≤ T₀}`. Then
`∬_R (∂_u B - ∂_v A) = ∫_a^b [A(u, φ u) + B(u, φ u) φ'(u)] du + ∫_{φ b}^{T₀} B(b, v) dv
  - ∫_a^b A(u, T₀) du - ∫_{φ a}^{T₀} B(a, v) dv`;
in particular, for `P` complex `C¹` (`A = P`, `B = iP`),
`2i ∬_R ∂_τ̄ P = ∮_{∂R} P dτ` with `∂_τ̄ = ½(∂_u + i∂_v)`. -/
theorem green_under_graph {a b δ μ₀ T₀ : ℝ} (hab : a < b) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioo (a - δ) (b + δ)))
    (hμ : ∀ u ∈ Icc a b, μ₀ < φ u) (hT : ∀ u ∈ Icc a b, φ u < T₀)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hRU : Icc (a - δ) (b + δ) ×ˢ Icc μ₀ T₀ ⊆ U) :
    let R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ T₀}
    (∀ {A B : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 A U → ContDiffOn ℝ 1 B U →
      ∫ p in R, (fderiv ℝ B p (1, 0) - fderiv ℝ A p (0, 1)) =
        (∫ u in a..b, (A (u, φ u) + B (u, φ u) * ((deriv φ u : ℝ) : ℂ))) +
          (∫ v in φ b..T₀, B (b, v)) - (∫ u in a..b, A (u, T₀)) -
          ∫ v in φ a..T₀, B (a, v)) ∧
    (∀ {P : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 P U →
      2 * I * ∫ p in R, (fderiv ℝ P p (1, 0) + I * fderiv ℝ P p (0, 1)) / 2 =
        (∫ u in a..b, (P (u, φ u) + I * P (u, φ u) * ((deriv φ u : ℝ) : ℂ))) +
          (∫ v in φ b..T₀, I * P (b, v)) - (∫ u in a..b, P (u, T₀)) -
          ∫ v in φ a..T₀, I * P (a, v)) := by
  intro R
  have hIccIoo : Icc a b ⊆ Ioo (a - δ) (b + δ) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hφIcc : ContinuousOn φ (Icc a b) := hφ.continuousOn.mono hIccIoo
  have hRK : R ⊆ Icc (a - δ) (b + δ) ×ˢ Icc μ₀ T₀ := fun p hp =>
    ⟨Ioo_subset_Icc_self (hIccIoo hp.1), by linarith [hμ p.1 hp.1, hp.2.1], hp.2.2⟩
  have hRc : IsCompact R :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_underGraph hφIcc) hRK
  have hint : ∀ {F : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 F U → ∀ w : ℝ × ℝ,
      IntegrableOn (fun p => fderiv ℝ F p w) R := fun hF w =>
    ((continuousOn_fderiv_apply hU hF w).mono (hRK.trans hRU)).integrableOn_compact hRc
  have hFub : ∀ {f : ℝ × ℝ → ℂ}, IntegrableOn f R →
      ∫ p in R, f p = ∫ u in a..b, ∫ v in φ u..T₀, f (u, v) := fun hf =>
    setIntegral_underGraph hab.le hφIcc (fun u hu => (hT u hu).le) hf
  have hpart1 : ∀ {A B : ℝ × ℝ → ℂ}, ContDiffOn ℝ 1 A U → ContDiffOn ℝ 1 B U →
      ∫ p in R, (fderiv ℝ B p (1, 0) - fderiv ℝ A p (0, 1)) =
        (∫ u in a..b, (A (u, φ u) + B (u, φ u) * ((deriv φ u : ℝ) : ℂ))) +
          (∫ v in φ b..T₀, B (b, v)) - (∫ u in a..b, A (u, T₀)) -
          ∫ v in φ a..T₀, B (a, v) := by
    intro A B hA hB
    have hAc : ContinuousOn A U := hA.continuousOn
    have hAφ : IntervalIntegrable (fun u => A (u, φ u)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact hAc.comp (continuousOn_id.prodMk hφIcc)
        (fun u hu => hRU ⟨Ioo_subset_Icc_self (hIccIoo hu), (hμ u hu).le, (hT u hu).le⟩)
    have hAT : IntervalIntegrable (fun u => A (u, T₀)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact hAc.comp (Continuous.prodMk_left T₀).continuousOn
        (fun u hu => hRU ⟨Ioo_subset_Icc_self (hIccIoo hu),
          by linarith [hμ u hu, hT u hu], le_rfl⟩)
    have hBφ : IntervalIntegrable (fun u => B (u, φ u) * ((deriv φ u : ℝ) : ℂ)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      refine ContinuousOn.mul ?_ ?_
      · exact hB.continuousOn.comp (continuousOn_id.prodMk hφIcc)
          (fun u hu => hRU ⟨Ioo_subset_Icc_self (hIccIoo hu), (hμ u hu).le, (hT u hu).le⟩)
      · exact continuous_ofReal.comp_continuousOn
          ((hφ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hIccIoo)
    -- the `A` term: FTC in `v`
    have hAv : ∫ p in R, fderiv ℝ A p (0, 1) =
        (∫ u in a..b, A (u, T₀)) - ∫ u in a..b, A (u, φ u) := by
      rw [hFub (hint hA _), ← intervalIntegral.integral_sub hAT hAφ]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hab.le] at hu
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => A (u, v))
        (fun v hv => ?_) ?_
      · rw [uIcc_of_le (hT u hu).le] at hv
        exact hasDerivAt_snd_of_contDiffOn (p := (u, v)) hU hA
          (hRU ⟨Ioo_subset_Icc_self (hIccIoo hu), by linarith [hv.1, hμ u hu], hv.2⟩)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (hT u hu).le]
        exact (continuousOn_fderiv_apply hU hA _).comp (Continuous.prodMk_right u).continuousOn
          (fun v hv => hRU ⟨Ioo_subset_Icc_self (hIccIoo hu), by linarith [hv.1, hμ u hu], hv.2⟩)
    have hBu : ∫ p in R, fderiv ℝ B p (1, 0) =
        (∫ v in φ b..T₀, B (b, v)) - (∫ v in φ a..T₀, B (a, v)) +
          ∫ u in a..b, B (u, φ u) * ((deriv φ u : ℝ) : ℂ) := by
      rw [hFub (hint hB _)]
      exact green_B hab hδ hφ hμ hT hU hRU hB
    rw [integral_sub (hint hB _) (hint hA _), hAv, hBu, intervalIntegral.integral_add hAφ hBφ]
    ring
  refine ⟨hpart1, fun {P} hP => ?_⟩
  have hIP : ContDiffOn ℝ 1 (fun p => I * P p) U := contDiffOn_const.mul hP
  have h := hpart1 hP hIP
  have hfd : ∀ p ∈ U, fderiv ℝ (fun p => I * P p) p = I • fderiv ℝ P p := by
    intro p hp
    exact fderiv_const_mul ((hP.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero) I
  have hL : 2 * I * ∫ p in R, (fderiv ℝ P p (1, 0) + I * fderiv ℝ P p (0, 1)) / 2 =
      ∫ p in R, (fderiv ℝ (fun p => I * P p) p (1, 0) - fderiv ℝ P p (0, 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hRc.isClosed.measurableSet) (fun p hp => ?_)
    simp only [hfd p (hRK.trans hRU hp), smul_apply, smul_eq_mul]
    ring_nf
    rw [I_sq]
    ring
  rw [hL, h]

/-! ### Proof of row 9.4.3 (`p8:lem:cosetorbits`) -/

section CosetOrbits

private lemma mem_of_hat {G : Subgroup SL(2, ℤ)} (hneg : -1 ∈ G) {g : SL(2, ℤ)}
    (h : g ∈ hatGamma G) : g ∈ G := by
  rcases h with h | h
  · exact h
  · have := G.mul_mem hneg h
    simpa using this

private lemma width_dvd {G : Subgroup SL(2, ℤ)} (hneg : -1 ∈ G) {A : SL(2, ℤ)} {w : ℕ}
    (hw : IsCuspWidth G A w) (n : ℤ) :
    A * ModularGroup.T ^ n * A⁻¹ ∈ G ↔ (w : ℤ) ∣ n := by
  have hx : ∀ m : ℤ, A * ModularGroup.T ^ m * A⁻¹ = (A * ModularGroup.T * A⁻¹) ^ m :=
    fun m ↦ (conj_zpow).symm
  have hw1 : 1 ≤ w := hw.1.1
  have hwG : (A * ModularGroup.T * A⁻¹) ^ (w : ℤ) ∈ G := by
    rw [← hx]; exact mem_of_hat hneg hw.1.2
  constructor
  · intro hn
    rw [hx] at hn
    have hmod : (A * ModularGroup.T * A⁻¹) ^ (n % (w : ℤ)) ∈ G := by
      rw [Int.emod_def, zpow_sub, zpow_mul]
      exact G.mul_mem hn (G.inv_mem (G.zpow_mem hwG _))
    by_contra hnd
    have hpos : 0 < n % (w : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ (by omega))
      (fun h ↦ hnd (Int.dvd_of_emod_eq_zero h.symm))
    have hlt : n % (w : ℤ) < w := Int.emod_lt_of_pos _ (by omega)
    have hmem : (n % (w : ℤ)).toNat ∈ {k : ℕ | 1 ≤ k ∧
        A * ModularGroup.T ^ (k : ℤ) * A⁻¹ ∈ hatGamma G} := by
      refine ⟨by omega, Or.inl ?_⟩
      rw [Int.toNat_of_nonneg hpos.le, hx]; exact hmod
    have := hw.2 hmem
    omega
  · rintro ⟨k, rfl⟩
    rw [hx, zpow_mul]
    exact G.zpow_mem hwG k

end CosetOrbits

/-! ### Row 9.4.3: cosets, cusps and widths (`p8:lem:cosetorbits`) -/

/-- **Lemma 9.4.3** (`p8:lem:cosetorbits`). Let `Γ̂` have finite index `m` and contain `-1`, let
`As` represent the cusps and `h i` be the width of `(As i)∞`. Then the cosets
`Γ̂ · As i · T^r` (`0 ≤ r < h i`) are pairwise distinct and exhaust `Γ̂ \ SL₂(ℤ)`; in particular
`m = ∑_i h i`. (Here `Γ̂` is a subgroup `G` with `-1 ∈ G`, so `hatGamma G = G`.) -/
theorem coset_T_orbits {G : Subgroup SL(2, ℤ)} (hG : G.FiniteIndex) (hneg : -1 ∈ G) {s : ℕ}
    {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps G As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth G (As i) (h i)) :
    (∀ A : SL(2, ℤ), ∃! p : (i : Fin s) × Fin (h i),
      ∃ g ∈ G, A = g * As p.1 * ModularGroup.T ^ (p.2 : ℤ)) ∧
    G.index = ∑ i, h i := by
  have hhat : ∀ g, g ∈ hatGamma G → g ∈ G := fun g hg ↦ mem_of_hat hneg hg
  have hpos : ∀ i, 0 < h i := fun i ↦ (hh i).1.1
  have part1 : ∀ A : SL(2, ℤ), ∃! p : (i : Fin s) × Fin (h i),
      ∃ g ∈ G, A = g * As p.1 * ModularGroup.T ^ (p.2 : ℤ) := by
    intro A
    obtain ⟨i, ⟨g, hg, n, hA⟩, huniq⟩ := hAs A
    have hhi := hpos i
    have hr0 : 0 ≤ n % (h i : ℤ) := Int.emod_nonneg _ (by omega)
    have hrl : n % (h i : ℤ) < h i := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨i, ⟨(n % (h i : ℤ)).toNat, by omega⟩⟩,
      ⟨g * (As i * ModularGroup.T ^ ((h i : ℤ) * (n / h i)) * (As i)⁻¹),
        G.mul_mem (hhat g hg) ((width_dvd hneg (hh i) _).2 ⟨_, rfl⟩), ?_⟩, ?_⟩
    · simp only
      rw [Int.toNat_of_nonneg hr0, hA]
      conv_lhs => rw [← Int.emod_add_mul_ediv n (h i : ℤ)]
      rw [zpow_add]
      group
    · rintro ⟨j, r'⟩ ⟨g', hg', hA'⟩
      have hji : j = i := huniq j ⟨g', Or.inl hg', r', hA'⟩
      subst hji
      have hmem : As j * ModularGroup.T ^ (n - (r' : ℤ)) * (As j)⁻¹ ∈ G := by
        have e : As j * ModularGroup.T ^ (n - (r' : ℤ)) * (As j)⁻¹ = g⁻¹ * g' := by
          have h2 : g * As j * ModularGroup.T ^ n = g' * As j * ModularGroup.T ^ (r' : ℤ) :=
            hA.symm.trans hA'
          rw [zpow_sub]
          calc As j * (ModularGroup.T ^ n * (ModularGroup.T ^ (r' : ℤ))⁻¹) * (As j)⁻¹
              = g⁻¹ * (g * As j * ModularGroup.T ^ n) * (ModularGroup.T ^ (r' : ℤ))⁻¹ *
                  (As j)⁻¹ := by group
            _ = g⁻¹ * g' := by rw [h2]; group
        rw [e]; exact G.mul_mem (G.inv_mem (hhat g hg)) hg'
      obtain ⟨k, hk⟩ := (width_dvd hneg (hh j) _).1 hmem
      have hr'lt : (r' : ℤ) < h j := by exact_mod_cast r'.2
      have hmod : n % (h j : ℤ) = r' := by
        rw [show n = (r' : ℤ) + (h j : ℤ) * k by linarith, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) hr'lt]
      congr
      ext
      simp only
      rw [hmod]; simp
  refine ⟨part1, ?_⟩
  -- index = number of right cosets = ∑ widths
  let e : ((i : Fin s) × Fin (h i)) → Quotient (QuotientGroup.rightRel G) :=
    fun p ↦ Quotient.mk _ (As p.1 * ModularGroup.T ^ (p.2 : ℤ))
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨i, r⟩ ⟨j, r'⟩ hij
      have hrel : (QuotientGroup.rightRel G) (As i * ModularGroup.T ^ (r : ℤ))
          (As j * ModularGroup.T ^ (r' : ℤ)) := Quotient.exact hij
      rw [QuotientGroup.rightRel_apply] at hrel
      set g := As j * ModularGroup.T ^ (r' : ℤ) * (As i * ModularGroup.T ^ (r : ℤ))⁻¹
      have h1 := (part1 (As j * ModularGroup.T ^ (r' : ℤ))).unique
        (y₁ := ⟨j, r'⟩) (y₂ := ⟨i, r⟩) ⟨1, G.one_mem, by simp⟩ ⟨g, hrel, by simp only [g]; group⟩
      exact h1.symm
    · intro c
      induction c using Quotient.inductionOn with
      | h A =>
        obtain ⟨⟨i, r⟩, ⟨g, hg, hA⟩, -⟩ := part1 A
        refine ⟨⟨i, r⟩, Quotient.sound (show (QuotientGroup.rightRel G) _ _ from ?_)⟩
        rw [QuotientGroup.rightRel_apply, hA]
        simpa [mul_assoc] using hg
  rw [Subgroup.index_eq_card, ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel G),
    ← Nat.card_congr (Equiv.ofBijective e he), Nat.card_sigma]
  simp

/-! ### Staged proof of row 9.4.4, Step 2 (first half): `P̂ = ∑_j (g‖_k γ_j)(f‖_{2-k} γ_j)` has
weight `2` under `SL₂(ℤ)` -/

private lemma bf_cpow_two (z : ℂ) : z ^ ((2 : ℝ) : ℂ) = z ^ 2 := by
  rw [show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- `a^{-k} a^{-(2-k)} = a^{-2}` and `a^k a^{2-k} = a²` for `a ≠ 0`. -/
private lemma bf_cpow_pair {a : ℂ} (ha : a ≠ 0) (k : ℝ) :
    a ^ (-(k : ℂ)) * a ^ (-((2 - k : ℝ) : ℂ)) = (a ^ 2)⁻¹ ∧
    a ^ (k : ℂ) * a ^ ((2 - k : ℝ) : ℂ) = a ^ 2 := by
  constructor
  · rw [← Complex.cpow_add _ _ ha, show -(k : ℂ) + -((2 - k : ℝ) : ℂ) = -((2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, bf_cpow_two]
  · rw [← Complex.cpow_add _ _ ha, show (k : ℂ) + ((2 - k : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring,
      bf_cpow_two]

private lemma bf_jAut_hat {Γ : Subgroup SL(2, ℤ)} {g : SL(2, ℤ)} (hg : g ∈ hatGamma Γ) :
    ∃ g₀ ∈ Γ, (∀ z, mob g₀ z = mob g z) ∧ ∀ z, jAut g₀ z ^ 2 = jAut g z ^ 2 := by
  rcases hg with hg | hg
  · exact ⟨g, hg, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨-g, hg, fun z => ?_, fun z => ?_⟩
    · unfold mob jAut
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
      rw [show (-(g 0 0 : ℂ) * z + -(g 0 1 : ℂ)) = -((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) by ring,
        show (-(g 1 0 : ℂ) * z + -(g 1 1 : ℂ)) = -((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring, neg_div_neg_eq]
    · unfold jAut
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
      ring

/-- For `γ' ∈ Γ̂`: `(g‖γ'A)(f‖γ'A) = (g‖A)(f‖A)` when the multipliers are dual. -/
private lemma bf_prod_hat {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {γ' : SL(2, ℤ)} (hγ' : γ' ∈ hatGamma Γ)
    (A : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR k g (γ' * A) τ * slashR (2 - k) f (γ' * A) τ = slashR k g A τ * slashR (2 - k) f A τ := by
  obtain ⟨g₀, hg₀, hmob, hsq⟩ := bf_jAut_hat hγ'
  rw [slash_mul_rel hg hg₀ hmob A hτ, slash_mul_rel hf hg₀ hmob A hτ]
  have hz := mob_mem A hτ
  have h1 := jAut_ne_zero g₀ hz
  have h2 := jAut_ne_zero A hτ
  have h3 := jAut_ne_zero (γ' * A) hτ
  have h4 := jAut_ne_zero γ' hz
  obtain ⟨p1, -⟩ := bf_cpow_pair h3 k
  obtain ⟨-, p2⟩ := bf_cpow_pair h1 k
  obtain ⟨-, p3⟩ := bf_cpow_pair h2 k
  have hj : jAut (γ' * A) τ = jAut γ' (mob A τ) * jAut A τ := (mob_mul γ' A hτ).2
  have hd := hdual g₀ hg₀
  have key : (lamg g₀ * (jAut (γ' * A) τ ^ (-(k : ℂ)) * jAut g₀ (mob A τ) ^ (k : ℂ) *
        jAut A τ ^ (k : ℂ))) *
      (lamf g₀ * (jAut (γ' * A) τ ^ (-((2 - k : ℝ) : ℂ)) * jAut g₀ (mob A τ) ^ ((2 - k : ℝ) : ℂ) *
        jAut A τ ^ ((2 - k : ℝ) : ℂ))) = 1 := by
    calc _ = (lamg g₀ * lamf g₀) * (jAut (γ' * A) τ ^ (-(k : ℂ)) *
            jAut (γ' * A) τ ^ (-((2 - k : ℝ) : ℂ))) *
          (jAut g₀ (mob A τ) ^ (k : ℂ) * jAut g₀ (mob A τ) ^ ((2 - k : ℝ) : ℂ)) *
          (jAut A τ ^ (k : ℂ) * jAut A τ ^ ((2 - k : ℝ) : ℂ)) := by ring
      _ = 1 := by
          rw [hd, p1, p2, p3, hsq, hj]
          field_simp
  push_cast at key ⊢
  linear_combination (slashR k g A τ * slashR (2 - k) f A τ) * key

/-- `P̂(τ) = ∑_j (g‖_k γ_j)(τ) (f‖_{2-k} γ_j)(τ)` (Step 2 of row 9.4.4). -/
private noncomputable def bfPhat (k : ℝ) (g f : ℂ → ℂ) {m : ℕ} (γs : Fin m → SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ∑ j : Fin m, slashR k g (γs j) τ * slashR (2 - k) f (γs j) τ

/-- The product of the two slashes at `A δ` versus at `A` evaluated at `δ τ`. -/
private lemma bf_prod_mul (k : ℝ) (g f : ℂ → ℂ) (A δ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR k g A (mob δ τ) * slashR (2 - k) f A (mob δ τ) =
      jAut δ τ ^ 2 * (slashR k g (A * δ) τ * slashR (2 - k) f (A * δ) τ) := by
  have hz := mob_mem δ hτ
  have h1 := jAut_ne_zero A hz
  have h2 := jAut_ne_zero δ hτ
  have h3 := jAut_ne_zero (A * δ) hτ
  obtain ⟨p1, -⟩ := bf_cpow_pair h1 k
  obtain ⟨p3, -⟩ := bf_cpow_pair h3 k
  have hj : jAut (A * δ) τ = jAut A (mob δ τ) * jAut δ τ := (mob_mul A δ hτ).2
  unfold slashR
  rw [(mob_mul A δ hτ).1]
  push_cast at p1 p3 ⊢
  calc jAut A (mob δ τ) ^ (-(k : ℂ)) * g (mob A (mob δ τ)) *
        (jAut A (mob δ τ) ^ (-(2 - (k : ℂ))) * f (mob A (mob δ τ)))
      = (jAut A (mob δ τ) ^ (-(k : ℂ)) * jAut A (mob δ τ) ^ (-(2 - (k : ℂ)))) *
          (g (mob A (mob δ τ)) * f (mob A (mob δ τ))) := by ring
    _ = jAut δ τ ^ 2 * ((jAut (A * δ) τ ^ (-(k : ℂ)) * jAut (A * δ) τ ^ (-(2 - (k : ℂ)))) *
          (g (mob A (mob δ τ)) * f (mob A (mob δ τ)))) := by
        rw [p1, p3, hj]; field_simp
    _ = _ := by ring

/-- **Step 2** of row 9.4.4 (first half): `P̂(δτ) = j(δ, τ)² P̂(τ)` for every `δ ∈ SL₂(ℤ)`; in
particular `P̂(τ + 1) = P̂(τ)` and `P̂(-1/τ) = τ² P̂(τ)`. -/
private lemma bf_Phat_transform {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {m : ℕ} {γs : Fin m → SL(2, ℤ)}
    (hγs : IsCosetReps Γ γs) (δ : SL(2, ℤ)) {τ : ℂ} (hτ : τ ∈ uhp) :
    bfPhat k g f γs (mob δ τ) = jAut δ τ ^ 2 * bfPhat k g f γs τ := by
  have hex : ∀ j, ∃ i, ∃ g' ∈ hatGamma Γ, γs j * δ = g' * γs i := fun j => (hγs (γs j * δ)).exists
  choose σ g' hg' hσ using hex
  have hinj : Function.Injective σ := by
    intro j j' hjj
    have h1 : γs j' = (g' j' * (g' j)⁻¹) * γs j := by
      have e1 := hσ j; have e2 := hσ j'
      rw [hjj] at e1
      have : γs j' * δ = (g' j' * (g' j)⁻¹) * γs j * δ := by
        rw [mul_assoc _ (γs j) δ, e1, e2, mul_assoc (g' j'), ← mul_assoc (g' j)⁻¹ (g' j),
          inv_mul_cancel, one_mul]
      exact mul_right_cancel this
    exact ((hγs (γs j')).unique ⟨1, one_mem_hat Γ, by rw [one_mul]⟩
      ⟨_, hat_mul_inv (hg' j) (hg' j'), h1⟩).symm
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hinj
  unfold bfPhat
  have hterm : ∀ j : Fin m, slashR k g (γs j) (mob δ τ) * slashR (2 - k) f (γs j) (mob δ τ) =
      jAut δ τ ^ 2 * (slashR k g (γs j * δ) τ * slashR (2 - k) f (γs j * δ) τ) :=
    fun j => bf_prod_mul k g f (γs j) δ hτ
  set F : Fin m → ℂ := fun i => slashR k g (γs i) τ * slashR (2 - k) f (γs i) τ with hF
  have hperm : ∑ j : Fin m, slashR k g (γs j * δ) τ * slashR (2 - k) f (γs j * δ) τ = ∑ i : Fin m, F i := by
    have h1 : ∀ j : Fin m, slashR k g (γs j * δ) τ * slashR (2 - k) f (γs j * δ) τ =
        F (Equiv.ofBijective σ hbij j) := fun j => by
      simp only [hF, Equiv.ofBijective_apply]
      rw [hσ j]
      exact bf_prod_hat hdual hg hf (hg' j) _ hτ
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]
    exact Equiv.sum_comp (Equiv.ofBijective σ hbij) F
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, hperm]

/-! ### Staged proof of row 9.4.4, Step 2 (second half): the arc of `∂𝓕_T` contributes `0` -/

/-- The arc parametrisation `τ(u) = u + i√(1 - u²)` of `|τ| = 1`. -/
private noncomputable def bfArc (u : ℝ) : ℂ := (u : ℂ) + (Real.sqrt (1 - u ^ 2) : ℂ) * I

private lemma bf_arc_mem {u : ℝ} (hu : |u| < 1) : bfArc u ∈ uhp := by
  show 0 < (bfArc u).im
  simp only [bfArc, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add]
  rw [add_zero]
  apply Real.sqrt_pos.2
  have : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  linarith

/-- `-1/τ(u) = τ(-u)` on the unit circle. -/
private lemma bf_arc_S {u : ℝ} (hu : |u| < 1) : mob ModularGroup.S (bfArc u) = bfArc (-u) := by
  have h1 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hs : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hne : bfArc u ≠ 0 := fun h => by
    have h0 : (0 : ℝ) < (bfArc u).im := bf_arc_mem hu
    rw [h] at h0; simp at h0
  unfold mob jAut
  simp only [ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, zero_add, one_mul,
    add_zero]
  simp only [bfArc] at hne ⊢
  field_simp
  push_cast
  have hs' : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by
    rw [← ofReal_pow, hs]; push_cast; ring
  linear_combination hs' - (Real.sqrt (1 - u ^ 2) : ℂ) ^ 2 * I_sq

private lemma bf_jAut_S (τ : ℂ) : jAut ModularGroup.S τ = τ := by
  simp [jAut, ModularGroup.coe_S]

private lemma bf_deriv_phi {u : ℝ} (hu : |u| < 1) :
    deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u = -u / Real.sqrt (1 - u ^ 2) := by
  have h1 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hpos : 0 < 1 - u ^ 2 := by linarith
  have h := ((hasDerivAt_pow 2 u).const_sub 1).sqrt hpos.ne'
  rw [h.deriv]
  have hs : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  ring

/-- **Step 2** of row 9.4.4 (the arc): if `P(-1/τ) = τ² P(τ)` on `ℍ`, the integral of `P dτ` over
the arc `|τ| = 1`, `|Re τ| ≤ 1/2`, vanishes. -/
private lemma bf_arc_zero {P : ℂ → ℂ} (hP : ∀ τ ∈ uhp, P (mob ModularGroup.S τ) = τ ^ 2 * P τ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), P (bfArc u) *
      (1 + I * ((deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u : ℝ) : ℂ)) = 0 := by
  set F : ℝ → ℂ := fun u ↦ P (bfArc u) *
    (1 + I * ((deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u : ℝ) : ℂ)) with hF
  have hodd : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), F (-u) = -F u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu1 : |u| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hmu : |-u| < 1 := by rwa [abs_neg]
    have h1 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have hpos : 0 < 1 - u ^ 2 := by linarith
    have hs : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hss : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
    simp only [hF]
    rw [← bf_arc_S hu1, hP _ (bf_arc_mem hu1), bf_deriv_phi hu1, bf_deriv_phi hmu,
      show (-u) ^ 2 = u ^ 2 by ring]
    simp only [bfArc]
    have hs' : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by
      rw [← ofReal_pow, hss]; push_cast; ring
    have hsC : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    push_cast
    field_simp
    set Pv := P ((u : ℂ) + (Real.sqrt (1 - u ^ 2) : ℂ) * I)
    set sC : ℂ := (Real.sqrt (1 - u ^ 2) : ℂ)
    linear_combination (I * (u : ℂ) - sC) * Pv * hs' +
      ((u : ℂ) * sC ^ 2 * I + 2 * (u : ℂ) ^ 2 * sC + sC ^ 3) * Pv * I_sq
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2) F
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hneg
  have hcongr : ∫ u in (-1 / 2 : ℝ)..(1 / 2), F (-u) = ∫ u in (-1 / 2 : ℝ)..(1 / 2), -F u :=
    intervalIntegral.integral_congr hodd
  rw [hcongr, intervalIntegral.integral_neg] at hneg
  linear_combination -hneg / 2

/-! ### Staged proof of row 9.4.4, Step 2 (vertical sides): `P̂(τ+1) = P̂(τ)` cancels them -/

/-- `mob T τ = τ + 1` for the translation `T`. -/
private lemma bf_mob_T (τ : ℂ) : mob ModularGroup.T τ = τ + 1 := by
  simp [mob, jAut, ModularGroup.coe_T]

private lemma bf_jAut_T (τ : ℂ) : jAut ModularGroup.T τ = 1 := by
  simp [jAut, ModularGroup.coe_T]

/-- **Step 2** of row 9.4.4 (vertical sides): if `P(τ + 1) = P(τ)` on `ℍ`, the two vertical sides
`Re τ = ± 1/2` of `∂𝓕_T` cancel. -/
private lemma bf_vert_cancel {P : ℂ → ℂ} (hP : ∀ τ ∈ uhp, P (τ + 1) = P τ) {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) :
    (∫ v in c..T, I * P (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) -
      ∫ v in c..T, I * P (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) = 0 := by
  rw [sub_eq_zero]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hv0 : 0 < v := by
    rcases le_total c T with h | h
    · rw [Set.uIcc_of_le h] at hv; linarith [hv.1]
    · rw [Set.uIcc_of_ge h] at hv; linarith [hv.1]
  have hmem : ((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I ∈ uhp := by
    show 0 < (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I).im
    simpa using hv0
  have := hP _ hmem
  rw [← this, show ((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I + 1 = ((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I by
    push_cast; ring]

/-- The `δ = T` and `δ = S` instances of `bf_Phat_transform`. -/
private lemma bf_Phat_TS {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {m : ℕ} {γs : Fin m → SL(2, ℤ)}
    (hγs : IsCosetReps Γ γs) :
    (∀ τ ∈ uhp, bfPhat k g f γs (τ + 1) = bfPhat k g f γs τ) ∧
    (∀ τ ∈ uhp, bfPhat k g f γs (mob ModularGroup.S τ) = τ ^ 2 * bfPhat k g f γs τ) := by
  constructor
  · intro τ hτ
    have h := bf_Phat_transform hdual hg hf hγs ModularGroup.T hτ
    rwa [bf_mob_T, bf_jAut_T, one_pow, one_mul] at h
  · intro τ hτ
    have h := bf_Phat_transform hdual hg hf hγs ModularGroup.S hτ
    rwa [bf_jAut_S] at h

/-! ### Staged proof of row 9.4.4, Step 1: the integrand is `-2i ∂_τ̄ (g f)` -/

/-- **Step 1** of row 9.4.4 (pointwise): `G \overline{ξ_{2-k} F} v^k dμ = -2i G ∂F/∂τ̄`. -/
private lemma bf_integrand_dbar (k : ℝ) (G F : ℂ → ℂ) {τ : ℂ} (hτ : τ ∈ uhp) :
    G τ * conj (xiOperator (2 - k) F τ) * ((τ.im ^ k / τ.im ^ 2 : ℝ) : ℂ) =
      -2 * I * (G τ * LerchSums.wirtingerUBar F τ) := by
  have hv : 0 < τ.im := hτ
  have hpow : τ.im ^ (2 - k) * (τ.im ^ k / τ.im ^ 2) = 1 := by
    rw [Real.rpow_sub hv, Real.rpow_two]
    have h1 : τ.im ^ k ≠ 0 := (Real.rpow_pos_of_pos hv k).ne'
    have h2 : τ.im ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv 2).ne'
    rw [Real.rpow_two] at h2
    field_simp
  have hpowC : ((τ.im ^ (2 - k) : ℝ) : ℂ) * ((τ.im ^ k / τ.im ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, hpow, ofReal_one]
  unfold xiOperator
  simp only [map_mul, conj_conj, Complex.conj_ofReal, map_ofNat, Complex.conj_I]
  linear_combination (-2 * I * (G τ * LerchSums.wirtingerUBar F τ)) * hpowC

/-- **Step 1** of row 9.4.4 (Leibniz): for `G` holomorphic at `τ` and `F` real-differentiable,
`∂(G F)/∂τ̄ = G ∂F/∂τ̄`. -/
private lemma bf_dbar_mul {G F : ℂ → ℂ} {τ : ℂ} (hG : DifferentiableAt ℂ G τ)
    (hF : DifferentiableAt ℝ F τ) :
    LerchSums.wirtingerUBar (fun z ↦ G z * F z) τ = G τ * LerchSums.wirtingerUBar F τ := by
  have hGR : DifferentiableAt ℝ G τ := hG.restrictScalars ℝ
  unfold LerchSums.wirtingerUBar
  have hm : HasFDerivAt (fun z ↦ G z * F z) (G τ • fderiv ℝ F τ + F τ • fderiv ℝ G τ) τ :=
    hGR.hasFDerivAt.mul hF.hasFDerivAt
  rw [hm.fderiv]
  have hd : ∀ w : ℂ, fderiv ℝ G τ w = deriv G τ * w := by
    intro w
    rw [hG.fderiv_restrictScalars ℝ]
    simp [mul_comm]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hd]
  linear_combination (F τ * deriv G τ) / 2 * I_sq

/-! ### Staged proof of row 9.4.4, Step 2: Green on `𝓕_T` -/

/-- The truncated fundamental domain `𝓕_T` in coordinates: `|u| ≤ 1/2`, `√(1-u²) ≤ v ≤ T`. -/
private def bfFT (T : ℝ) : Set ℂ :=
  {τ | τ.re ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ Real.sqrt (1 - τ.re ^ 2) ≤ τ.im ∧ τ.im ≤ T}

private lemma bf_phi_contDiff :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (Ioo (-1 / 2 - 1 / 4) (1 / 2 + 1 / 4)) := by
  refine ContDiffOn.sqrt (contDiffOn_const.sub (contDiffOn_id.pow 2)) fun u hu => ?_
  have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  linarith

private lemma bf_phi_ge {u : ℝ} (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    1 / 2 < Real.sqrt (1 - u ^ 2) ∧ Real.sqrt (1 - u ^ 2) ≤ 1 := by
  have h1 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
  constructor
  · rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [Real.sqrt_le_one]; nlinarith [sq_nonneg u]

/-- **Step 2** of row 9.4.4 (Green on `𝓕_T`, before the symmetry arguments). -/
private lemma bf_green_FT {P : ℂ → ℂ} (hP : ContDiffOn ℝ 1 P uhp) {T : ℝ} (hT : 1 < T) :
    2 * I * ∫ τ in bfFT T, LerchSums.wirtingerUBar P τ =
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), P (bfArc u) *
          (1 + I * ((deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u : ℝ) : ℂ))) +
        ((∫ v in Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)..T, I * P (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) -
          ∫ v in Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)..T, I * P (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) -
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), P ((u : ℂ) + (T : ℂ) * I) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hLp : ∀ p : ℝ × ℝ, L p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p => equivRealProdCLM_symm_apply p
  set P' : ℝ × ℝ → ℂ := fun p ↦ P (L p) with hP'
  set U : Set (ℝ × ℝ) := {p | 0 < p.2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hmaps : MapsTo L U uhp := fun p hp => by
    show 0 < (L p).im; rw [hLp]; have h : 0 < p.2 := hp; simpa using h
  have hP'c : ContDiffOn ℝ 1 P' U := hP.comp L.contDiff.contDiffOn hmaps
  have hRU : Icc (-1 / 2 - 1 / 4 : ℝ) (1 / 2 + 1 / 4) ×ˢ Icc (1 / 2 : ℝ) T ⊆ U :=
    fun p hp => by show 0 < p.2; linarith [hp.2.1]
  have G := (green_under_graph (a := -1 / 2) (b := 1 / 2) (δ := 1 / 4) (μ₀ := 1 / 2) (T₀ := T)
    (by norm_num) (by norm_num) bf_phi_contDiff (fun u hu => (bf_phi_ge hu).1)
    (fun u hu => by linarith [(bf_phi_ge hu).2]) hUo hRU).2 hP'c

  set R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ Real.sqrt (1 - p.1 ^ 2) ≤ p.2 ∧ p.2 ≤ T}
    with hR
  set g : ℝ × ℝ → ℂ := fun p ↦ (fderiv ℝ P' p (1, 0) + I * fderiv ℝ P' p (0, 1)) / 2 with hg
  have hpre : measurableEquivRealProd ⁻¹' R = bfFT T := by
    ext τ; rfl
  have hmeasR : MeasurableSet (bfFT T) := by
    rw [← hpre]
    exact measurableEquivRealProd.measurable
      (isClosed_underGraph (bf_phi_contDiff.continuousOn.mono
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))).measurableSet
  have htr := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding g R
  rw [hpre] at htr
  have hpt : ∀ τ ∈ bfFT T, g (measurableEquivRealProd τ) = LerchSums.wirtingerUBar P τ := by
    intro τ hτ
    have hτ0 : τ ∈ uhp := by
      show 0 < τ.im
      linarith [hτ.2.1, (bf_phi_ge hτ.1).1]
    have hLe : L (measurableEquivRealProd τ) = τ := by
      rw [hLp]; exact Complex.re_add_im τ
    have hdP : DifferentiableAt ℝ P τ :=
      (hP.differentiableOn one_ne_zero).differentiableAt ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hτ0)
    have hfd : fderiv ℝ P' (measurableEquivRealProd τ) =
        (fderiv ℝ P τ).comp L := by
      rw [show P' = P ∘ L from rfl, fderiv_comp _ (by rw [hLe]; exact hdP) L.differentiableAt,
        L.fderiv, hLe]
    simp only [hg, hfd, ContinuousLinearMap.comp_apply, hLp, LerchSums.wirtingerUBar]
    norm_num
  rw [← setIntegral_congr_fun hmeasR hpt, htr, G]
  have hb : ∀ u : ℝ, P' (u, Real.sqrt (1 - u ^ 2)) = P (bfArc u) := fun u => by
    simp only [hP', hLp, bfArc]
  have hs : Real.sqrt (1 - (-1 / 2 : ℝ) ^ 2) = Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by norm_num
  simp only [hP', hLp, hs]
  simp only [bfArc]
  have e1 : ∀ u : ℝ, P ((u : ℂ) + (Real.sqrt (1 - u ^ 2) : ℂ) * I) +
      I * P ((u : ℂ) + (Real.sqrt (1 - u ^ 2) : ℂ) * I) *
        ((deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u : ℝ) : ℂ) =
      P ((u : ℂ) + (Real.sqrt (1 - u ^ 2) : ℂ) * I) *
        (1 + I * ((deriv (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) u : ℝ) : ℂ)) := fun u => by ring
  simp only [e1]
  ring

/-- **Step 2** of row 9.4.4 (assembled): for `P` of weight `2` under `T` and `S`,
`∫_{𝓕_T} ∂P/∂τ̄ = (i/2) ∫_{-1/2}^{1/2} P(u + iT) du`. -/
private lemma bf_green_FT_sym {P : ℂ → ℂ} (hP : ContDiffOn ℝ 1 P uhp)
    (hPT : ∀ τ ∈ uhp, P (τ + 1) = P τ) (hPS : ∀ τ ∈ uhp, P (mob ModularGroup.S τ) = τ ^ 2 * P τ)
    {T : ℝ} (hT : 1 < T) :
    ∫ τ in bfFT T, LerchSums.wirtingerUBar P τ =
      I / 2 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), P ((u : ℂ) + (T : ℂ) * I) := by
  have G := bf_green_FT hP hT
  rw [bf_arc_zero hPS, bf_vert_cancel hPT (Real.sqrt_pos.2 (by norm_num)) (by linarith)] at G
  linear_combination (-(I / 2)) * G + (∫ τ in bfFT T, LerchSums.wirtingerUBar P τ) * I_sq

/-! ### Staged proof of row 9.4.4, Steps 1–2 assembled: the truncated pairing -/

private lemma bf_uhp_open : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im

/-- `g ‖_k γ` is holomorphic on `ℍ` when `g` is. -/
private lemma bf_slash_holo {k : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g uhp) (γ : SL(2, ℤ)) :
    DifferentiableOn ℂ (slashR k g γ) uhp := by
  intro τ hτ
  refine (DifferentiableAt.mul (differentiableAt_jAut_cpow γ _ hτ) ?_).differentiableWithinAt
  exact (hg.differentiableAt (bf_uhp_open.mem_nhds (mob_mem γ hτ))).comp τ
    (hasDerivAt_mob γ hτ).differentiableAt

/-- `f ‖_κ γ` is smooth on `ℍ` when `f` is. -/
private lemma bf_slash_smooth {κ : ℝ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f uhp) (γ : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (slashR κ f γ) uhp := by
  have hj : DifferentiableOn ℂ (fun z ↦ jAut γ z ^ (-(κ : ℂ))) uhp := fun τ hτ =>
    (differentiableAt_jAut_cpow γ _ hτ).differentiableWithinAt
  have hm : DifferentiableOn ℂ (mob γ) uhp := fun τ hτ =>
    (hasDerivAt_mob γ hτ).differentiableAt.differentiableWithinAt
  have hj' : ContDiffOn ℝ ∞ (fun z ↦ jAut γ z ^ (-(κ : ℂ))) uhp :=
    (hj.contDiffOn bf_uhp_open).restrict_scalars ℝ
  have hm' : ContDiffOn ℝ ∞ (mob γ) uhp := (hm.contDiffOn bf_uhp_open).restrict_scalars ℝ
  exact hj'.mul (hf.comp hm' fun τ hτ => mob_mem γ hτ)

/-- `∂/∂τ̄` of a finite sum. -/
private lemma bf_dbar_sum {m : ℕ} {H : Fin m → ℂ → ℂ} {τ : ℂ}
    (hH : ∀ j, DifferentiableAt ℝ (H j) τ) :
    LerchSums.wirtingerUBar (fun z ↦ ∑ j, H j z) τ = ∑ j, LerchSums.wirtingerUBar (H j) τ := by
  have hs : HasFDerivAt (fun z ↦ ∑ j, H j z) (∑ j, fderiv ℝ (H j) τ) τ := by
    have := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hH j).hasFDerivAt)
    convert this using 1
    funext z; simp
  unfold LerchSums.wirtingerUBar
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

/-- **Steps 1–2** of row 9.4.4 (truncated): with `ξ_{2-k}(f ‖_{2-k} γ) = (ξ_{2-k} f) ‖_k γ`
(row 9.3.2), `∫_{𝓕_T} ∑_j (g‖γ_j) \overline{(ξ f)‖γ_j} v^k dμ = ∫_{-1/2}^{1/2} P̂(u + iT) du`. -/
private lemma bf_truncated {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hgh : DifferentiableOn ℂ g uhp)
    (hfs : ContDiffOn ℝ ∞ f uhp) (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {m : ℕ} {γs : Fin m → SL(2, ℤ)}
    (hγs : IsCosetReps Γ γs)
    (hxi : ∀ γ : SL(2, ℤ), ∀ τ ∈ uhp,
      slashR k (xiOperator (2 - k) f) γ τ = xiOperator (2 - k) (slashR (2 - k) f γ) τ)
    {T : ℝ} (hT : 1 < T) :
    ∫ τ in bfFT T, ∑ j, peterssonIntegrand k g (xiOperator (2 - k) f) (γs j) τ =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), bfPhat k g f γs ((u : ℂ) + (T : ℂ) * I) := by
  have hPs : ContDiffOn ℝ ∞ (bfPhat k g f γs) uhp := by
    unfold bfPhat
    exact ContDiffOn.sum fun j _ =>
      ((bf_slash_holo hgh (γs j)).contDiffOn bf_uhp_open |>.restrict_scalars ℝ).mul
        (bf_slash_smooth hfs (γs j))
  obtain ⟨hPT, hPS⟩ := bf_Phat_TS hdual hg hf hγs
  have hmeas : MeasurableSet (bfFT T) := by
    have : bfFT T = measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | p.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ Real.sqrt (1 - p.1 ^ 2) ≤ p.2 ∧ p.2 ≤ T} := by
      ext τ; rfl
    rw [this]
    exact measurableEquivRealProd.measurable
      (isClosed_underGraph (bf_phi_contDiff.continuousOn.mono
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))).measurableSet
  have hpt : ∀ τ ∈ bfFT T, ∑ j, peterssonIntegrand k g (xiOperator (2 - k) f) (γs j) τ =
      -2 * I * LerchSums.wirtingerUBar (bfPhat k g f γs) τ := by
    intro τ hτ
    have hτ0 : τ ∈ uhp := by
      show 0 < τ.im
      linarith [hτ.2.1, (bf_phi_ge hτ.1).1]
    have hnhds := bf_uhp_open.mem_nhds hτ0
    have hdF : ∀ j, DifferentiableAt ℝ (slashR (2 - k) f (γs j)) τ := fun j =>
      ((bf_slash_smooth hfs (γs j)).differentiableOn (by simp)).differentiableAt hnhds
    have hdG : ∀ j, DifferentiableAt ℂ (slashR k g (γs j)) τ := fun j =>
      (bf_slash_holo hgh (γs j)).differentiableAt hnhds
    unfold bfPhat
    rw [bf_dbar_sum (H := fun j z ↦ slashR k g (γs j) z * slashR (2 - k) f (γs j) z)
      fun j => ((hdG j).restrictScalars ℝ).mul (hdF j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold peterssonIntegrand
    rw [hxi _ _ hτ0, bf_integrand_dbar k _ _ hτ0, bf_dbar_mul (hdG j) (hdF j)]
  rw [setIntegral_congr_fun hmeas hpt, integral_const_mul,
    bf_green_FT_sym (hPs.of_le (by simp)) hPT hPS hT]
  have hI : -2 * I * (I / 2) = 1 := by
    rw [show -2 * I * (I / 2) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [← mul_assoc, hI, one_mul]

/-! ### Staged proof of row 9.4.4, Step 3: exhaustion of `𝓕` by `𝓕_T` -/

/-- `bfFT T = 𝓕 ∩ {v ≤ T}`. -/
private lemma bf_FT_eq (T : ℝ) : bfFT T = fdSet ∩ {τ | τ.im ≤ T} := by
  ext τ
  simp only [bfFT, fdSet, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hre, hv, hT⟩
    have hφ := bf_phi_ge hre
    have him : 0 < τ.im := by linarith [hφ.1]
    refine ⟨⟨him, abs_le.2 ⟨by linarith [hre.1], hre.2⟩, ?_⟩, hT⟩
    have h1 : 1 - τ.re ^ 2 ≤ τ.im ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - τ.re ^ 2 by nlinarith [hre.1, hre.2])
      nlinarith [Real.sqrt_nonneg (1 - τ.re ^ 2)]
    have h2 : (1 : ℝ) ≤ ‖τ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg τ]
  · rintro ⟨⟨him, hre, hn⟩, hT⟩
    refine ⟨⟨by linarith [(abs_le.1 hre).1], (abs_le.1 hre).2⟩, ?_, hT⟩
    have h2 : (1 : ℝ) ≤ ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    rw [Real.sqrt_le_left him.le]
    nlinarith

private lemma bf_FT_mono : Monotone bfFT := fun _ _ h _ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.trans h⟩

private lemma bf_FT_iUnion : ⋃ T : ℝ, bfFT T = fdSet := by
  ext τ
  simp only [mem_iUnion, bf_FT_eq, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨τ.im, h, le_rfl⟩⟩

/-- **Step 3** of row 9.4.4 (exhaustion): integrals over `𝓕` are limits of those over `𝓕_T`. -/
private lemma bf_FT_tendsto {F : ℂ → ℂ} (hF : IntegrableOn F fdSet) :
    Tendsto (fun T : ℝ ↦ ∫ τ in bfFT T, F τ) atTop (𝓝 (∫ τ in fdSet, F τ)) := by
  have hm : ∀ T, MeasurableSet (bfFT T) := fun T => by
    rw [bf_FT_eq]
    exact (fdSet_measurable).inter (measurableSet_le Complex.measurable_im measurable_const)
  have := tendsto_setIntegral_of_monotone (μ := volume) hm bf_FT_mono (by rwa [bf_FT_iUnion])
  rwa [bf_FT_iUnion] at this

/-! ### Staged proof of row 9.4.4, Step 4: the top edge in terms of coefficients -/

/-- **Step 4** of row 9.4.4 (top edge, one exponent):
`∫_0^h G(u + iT) e(ν(u + iT)) du = h · c_G(-ν)` with `c_G` read at height `T`. -/
private lemma bf_top_coeff (G : ℂ → ℂ) {h : ℝ} (hh : 0 < h) (ν T : ℝ) :
    ∫ u in (0 : ℝ)..h, G ((u : ℂ) + (T : ℂ) * I) * ee ((ν : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
      (h : ℂ) * qperCoeff G h (-ν) T := by
  have hpt : ∀ u : ℝ, G ((u : ℂ) + (T : ℂ) * I) * ee ((ν : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
      (Real.exp (-2 * π * ν * T) : ℂ) *
        (G ((u : ℂ) + (T : ℂ) * I) * ee (-(((-ν : ℝ) : ℂ) * (u : ℂ)))) := fun u => by
    unfold ee
    rw [ofReal_exp, mul_left_comm (cexp _) (G _), ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (2 * (π : ℂ) * (ν : ℂ) * (T : ℂ)) * I_sq
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  unfold qperCoeff
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have he : (Real.exp (-2 * π * ν * T) : ℂ) = (Real.exp (2 * π * -ν * T) : ℂ) := by
    congr 2; ring
  rw [he]
  push_cast
  field_simp

/-- **Step 4** of row 9.4.4 (the `h` translates of the top edge make up one period). -/
private lemma bf_period_sum {Q : ℝ → ℂ} (hQc : Continuous Q) {h : ℕ}
    (hQ : Function.Periodic Q h) :
    ∑ r : Fin h, ∫ u in (-1 / 2 : ℝ)..(1 / 2), Q (u + r) = ∫ u in (0 : ℝ)..h, Q u := by
  have h1 : ∀ r : ℕ, ∫ u in (-1 / 2 : ℝ)..(1 / 2), Q (u + r) =
      ∫ u in ((r : ℝ) - 1 / 2)..((r + 1 : ℕ) : ℝ) - 1 / 2, Q u := fun r => by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> push_cast <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun r => ∫ u in (-1 / 2 : ℝ)..(1 / 2), Q (u + r)) h]
  simp_rw [h1]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun r : ℕ => (r : ℝ) - 1 / 2)
    (fun r _ => hQc.intervalIntegrable _ _)]
  have := hQ.intervalIntegral_add_eq (-1 / 2) 0
  simp only [Nat.cast_zero, zero_sub, zero_add] at this ⊢
  rw [show (-1 / 2 : ℝ) + h = (h : ℝ) - 1 / 2 by ring] at this
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, this]

/-! ### Staged proof of row 9.4.4, Step 4: `P̂` along the coset orbits -/

private lemma bf_mob_Tpow (n : ℤ) (τ : ℂ) :
    mob (ModularGroup.T ^ n) τ = τ + n ∧ jAut (ModularGroup.T ^ n) τ = 1 := by
  constructor <;> simp [mob, jAut, ModularGroup.coe_T_zpow]

/-- `(F ‖_κ (A Tⁿ))(τ) = (F ‖_κ A)(τ + n)`. -/
private lemma bf_slash_Tpow (κ : ℝ) (F : ℂ → ℂ) (A : SL(2, ℤ)) (n : ℤ) {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR κ F (A * ModularGroup.T ^ n) τ = slashR κ F A (τ + n) := by
  obtain ⟨h1, h2⟩ := mob_mul A (ModularGroup.T ^ n) hτ
  obtain ⟨h3, h4⟩ := bf_mob_Tpow n τ
  unfold slashR
  rw [h1, h2, h3, h4, mul_one]

/-- `Γ̂ = Γ ∪ -Γ` as a subgroup. -/
private def bfHat (Γ : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) where
  carrier := hatGamma Γ
  one_mem' := Or.inl Γ.one_mem
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (Γ.mul_mem ha hb)
    · exact Or.inr (by rw [← mul_neg]; exact Γ.mul_mem ha hb)
    · exact Or.inr (by rw [← neg_mul]; exact Γ.mul_mem ha hb)
    · exact Or.inl (by rw [← neg_mul_neg]; exact Γ.mul_mem ha hb)
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (Γ.inv_mem ha)
    · exact Or.inr (by rw [← inv_neg]; exact Γ.inv_mem ha)

private lemma bf_hat_hat (Γ : Subgroup SL(2, ℤ)) : hatGamma (bfHat Γ) = hatGamma Γ := by
  ext g
  constructor
  · rintro (h | h)
    · exact h
    · rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa using h)
  · intro h; exact Or.inl h

private lemma bf_hat_neg_one (Γ : Subgroup SL(2, ℤ)) : (-1 : SL(2, ℤ)) ∈ bfHat Γ :=
  Or.inr (by rw [neg_neg]; exact Γ.one_mem)

private lemma bf_hat_finiteIndex {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) :
    (bfHat Γ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := Γ) (fun _ h => Or.inl h)

/-- **Step 4** of row 9.4.4 (coset orbits): `m = ∑ h_i` and
`P̂(τ) = ∑_i ∑_{r < h_i} (g‖A_i)(τ + r) (f‖A_i)(τ + r)`. -/
private lemma bf_Phat_orbits {k : ℝ} {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lamg lamf : SL(2, ℤ) → ℂ} (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ}
    (hg : HasWeightMultiplier k Γ lamg g) (hf : HasWeightMultiplier (2 - k) Γ lamf f)
    {s : ℕ} {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps Γ As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth Γ (As i) (h i)) {m : ℕ} {γs : Fin m → SL(2, ℤ)}
    (hγs : IsCosetReps Γ γs) :
    m = ∑ i, h i ∧ ∀ τ ∈ uhp, bfPhat k g f γs τ =
      ∑ i, ∑ r : Fin (h i), slashR k g (As i) (τ + (r : ℕ)) * slashR (2 - k) f (As i) (τ + (r : ℕ)) := by
  have hAs' : IsCuspReps (bfHat Γ) As := by
    unfold IsCuspReps; rw [bf_hat_hat]; exact hAs
  have hh' : ∀ i, IsCuspWidth (bfHat Γ) (As i) (h i) := by
    intro i; unfold IsCuspWidth; rw [bf_hat_hat]; exact hh i
  obtain ⟨horb, -⟩ := coset_T_orbits (bf_hat_finiteIndex hΓ) (bf_hat_neg_one Γ) hAs' hh'
  have hex := fun j => (horb (γs j)).exists
  choose σ g' hg' hσ using hex
  have hinj : Function.Injective σ := by
    intro j j' hjj
    have h1 : γs j' = (g' j' * (g' j)⁻¹) * γs j := by
      rw [hσ j, hσ j', hjj]
      simp only [mul_assoc, inv_mul_cancel_left]
    exact ((hγs (γs j')).unique ⟨1, one_mem_hat Γ, by rw [one_mul]⟩
      ⟨_, hat_mul_inv (hg' j) (hg' j'), h1⟩).symm
  have hsurj : Function.Surjective σ := by
    intro p
    obtain ⟨j, ⟨g0, hg0, hA⟩, -⟩ := hγs (As p.1 * ModularGroup.T ^ (p.2 : ℤ))
    refine ⟨j, (horb (γs j)).unique ⟨g' j, hg' j, hσ j⟩ ⟨g0⁻¹, ?_, ?_⟩⟩
    · have := hat_mul_inv hg0 (one_mem_hat Γ)
      rwa [one_mul] at this
    · rw [mul_assoc, hA, inv_mul_cancel_left]
  set e := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  refine ⟨?_, fun τ hτ => ?_⟩
  · have := Fintype.card_congr e
    simpa only [Fintype.card_fin, Fintype.card_sigma] using this
  · unfold bfPhat
    have hterm : ∀ j : Fin m, slashR k g (γs j) τ * slashR (2 - k) f (γs j) τ =
        (fun p : (i : Fin s) × Fin (h i) ↦
          slashR k g (As p.1) (τ + (p.2 : ℕ)) * slashR (2 - k) f (As p.1) (τ + (p.2 : ℕ))) (e j) := by
      intro j
      simp only [e]
      rw [hσ j, mul_assoc, bf_prod_hat hdual hg hf (hg' j) _ hτ, bf_slash_Tpow _ _ _ _ hτ,
        bf_slash_Tpow _ _ _ _ hτ]
      push_cast; rfl
    rw [Finset.sum_congr rfl fun j _ => hterm j, Equiv.sum_comp e
      (fun p : (i : Fin s) × Fin (h i) ↦
        slashR k g (As p.1) (τ + (p.2 : ℕ)) * slashR (2 - k) f (As p.1) (τ + (p.2 : ℕ))),
      Fintype.sum_sigma]

/-! ### Staged proof of row 9.4.4, Step 4: the top edge as a sum over cusps -/

/-- `(g‖A)(f‖A)` is `h`-periodic for the width `h` of `A∞`. -/
private lemma bf_Q_periodic {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {A : SL(2, ℤ)} {h : ℕ} (hh : IsCuspWidth Γ A h)
    {τ : ℂ} (hτ : τ ∈ uhp) :
    slashR k g A (τ + h) * slashR (2 - k) f A (τ + h) = slashR k g A τ * slashR (2 - k) f A τ := by
  have hmem : A * ModularGroup.T ^ (h : ℤ) * A⁻¹ ∈ hatGamma Γ := hh.1.2
  have := bf_prod_hat hdual hg hf hmem A hτ
  rw [show A * ModularGroup.T ^ (h : ℤ) * A⁻¹ * A = A * ModularGroup.T ^ (h : ℤ) by group,
    bf_slash_Tpow _ _ _ _ hτ, bf_slash_Tpow _ _ _ _ hτ] at this
  push_cast at this
  exact this

/-- **Step 4** of row 9.4.4 (assembled top edge): for `T > 0`,
`∫_{-1/2}^{1/2} P̂(u + iT) du = ∑_i ∫_0^{h_i} (g‖A_i)(f‖A_i)(u + iT) du`. -/
private lemma bf_top_orbits {k : ℝ} {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lamg lamf : SL(2, ℤ) → ℂ} (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ}
    (hgh : DifferentiableOn ℂ g uhp) (hfs : ContDiffOn ℝ ∞ f uhp)
    (hg : HasWeightMultiplier k Γ lamg g) (hf : HasWeightMultiplier (2 - k) Γ lamf f)
    {s : ℕ} {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps Γ As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth Γ (As i) (h i)) {m : ℕ} {γs : Fin m → SL(2, ℤ)}
    (hγs : IsCosetReps Γ γs) {T : ℝ} (hT : 0 < T) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), bfPhat k g f γs ((u : ℂ) + (T : ℂ) * I) =
      ∑ i, ∫ u in (0 : ℝ)..(h i), slashR k g (As i) ((u : ℂ) + (T : ℂ) * I) *
        slashR (2 - k) f (As i) ((u : ℂ) + (T : ℂ) * I) := by
  obtain ⟨-, hP⟩ := bf_Phat_orbits hΓ hdual hg hf hAs hh hγs
  have hline : ∀ u : ℝ, (u : ℂ) + (T : ℂ) * I ∈ uhp := fun u => by
    show 0 < ((u : ℂ) + (T : ℂ) * I).im; simpa using hT
  set Q : Fin s → ℝ → ℂ := fun i u ↦ slashR k g (As i) ((u : ℂ) + (T : ℂ) * I) *
    slashR (2 - k) f (As i) ((u : ℂ) + (T : ℂ) * I) with hQ
  have hQc : ∀ i, Continuous (Q i) := fun i => by
    have hc : ContinuousOn (fun z ↦ slashR k g (As i) z * slashR (2 - k) f (As i) z) uhp :=
      (bf_slash_holo hgh (As i)).continuousOn.mul (bf_slash_smooth hfs (As i)).continuousOn
    exact hc.comp_continuous (by fun_prop) hline
  have hshift : ∀ (i : Fin s) (r : ℕ) (u : ℝ),
      slashR k g (As i) ((u : ℂ) + (T : ℂ) * I + (r : ℕ)) *
        slashR (2 - k) f (As i) ((u : ℂ) + (T : ℂ) * I + (r : ℕ)) = Q i (u + r) := by
    intro i r u
    simp only [hQ]; push_cast; ring_nf
  have hper : ∀ i, Function.Periodic (Q i) (h i) := fun i u => by
    have := bf_Q_periodic hdual hg hf (hh i) (hline u)
    simp only [hQ]
    rw [← this]; push_cast; ring_nf
  calc ∫ u in (-1 / 2 : ℝ)..(1 / 2), bfPhat k g f γs ((u : ℂ) + (T : ℂ) * I)
      = ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∑ i, ∑ r : Fin (h i), Q i (u + (r : ℕ)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hP _ (hline u)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => hshift i r u
    _ = ∑ i, ∑ r : Fin (h i), ∫ u in (-1 / 2 : ℝ)..(1 / 2), Q i (u + (r : ℕ)) := by
        rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_finsetSum fun r _ => ?_]
          exact ((hQc i).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
        · exact (continuous_finsetSum _ fun r _ =>
            (hQc i).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    _ = _ := Finset.sum_congr rfl fun i _ => bf_period_sum (hQc i) (hper i)

/-! ### Staged proof of row 9.4.4, Step 5: the top edge as `T → ∞` -/

/-- **Step 5** of row 9.4.4 (the top edge as `T → ∞`): if `G` is continuous on `ℍ` and bounded
high up, `F = P + O(e^{-εv})` with `P` a finite exponential sum, and the coefficients of `G` at the
`-ν` (`ν` an exponent of `P`) do not depend on the height, then
`∫_0^h G F (u + iT) du → h ∑_ν c_G(-ν) P_ν`. -/
private lemma bf_top_limit {G F : ℂ → ℂ} (hGc : ContinuousOn G uhp) (hFc : ContinuousOn F uhp) {h : ℝ} (hh : 0 < h)
    {M : ℝ} (hM : ∀ τ : ℂ, 1 ≤ τ.im → ‖G τ‖ ≤ M) (P : FinExpSum) {C ε y₀ : ℝ} (hε : 0 < ε)
    (hR : ∀ τ : ℂ, y₀ ≤ τ.im → ‖F τ - P.eval τ‖ ≤ C * Real.exp (-ε * τ.im))
    (hconst : ∀ ν ∈ P.exps, P.coeff ν ≠ 0 → ∀ T : ℝ, 1 ≤ T →
      qperCoeff G h (-ν) T = qperCoeff G h (-ν) 1) :
    Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..h, G ((u : ℂ) + (T : ℂ) * I) * F ((u : ℂ) + (T : ℂ) * I))
      atTop (𝓝 ((h : ℂ) * ∑ ν ∈ P.exps, qperCoeff G h (-ν) 1 * P.coeff ν)) := by
  have hline : ∀ T : ℝ, 0 < T → ∀ u : ℝ, (u : ℂ) + (T : ℂ) * I ∈ uhp := fun T hT u => by
    show 0 < ((u : ℂ) + (T : ℂ) * I).im; simpa using hT
  have hGl : ∀ T : ℝ, 0 < T → Continuous fun u : ℝ ↦ G ((u : ℂ) + (T : ℂ) * I) := fun T hT =>
    hGc.comp_continuous (by fun_prop) (hline T hT)
  -- main term
  have hmain : ∀ T : ℝ, 1 ≤ T →
      ∫ u in (0 : ℝ)..h, G ((u : ℂ) + (T : ℂ) * I) * P.eval ((u : ℂ) + (T : ℂ) * I) =
        (h : ℂ) * ∑ ν ∈ P.exps, qperCoeff G h (-ν) 1 * P.coeff ν := by
    intro T hT
    have hT0 : 0 < T := by linarith
    unfold FinExpSum.eval
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun ν _ => by
      exact ((hGl T hT0).mul (continuous_const.mul (by unfold ee; fun_prop))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun ν hν => ?_
    by_cases hc : P.coeff ν = 0
    · simp [hc]
    have : ∀ u : ℝ, G ((u : ℂ) + (T : ℂ) * I) * (P.coeff ν * ee ((ν : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
        P.coeff ν * (G ((u : ℂ) + (T : ℂ) * I) * ee ((ν : ℂ) * ((u : ℂ) + (T : ℂ) * I))) :=
      fun u => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, bf_top_coeff G hh ν T, hconst ν hν hc T hT]
    ring
  -- error term
  have herr : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..h,
      G ((u : ℂ) + (T : ℂ) * I) * (F ((u : ℂ) + (T : ℂ) * I) - P.eval ((u : ℂ) + (T : ℂ) * I)))
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ T : ℝ in atTop, ‖∫ u in (0 : ℝ)..h,
        G ((u : ℂ) + (T : ℂ) * I) * (F ((u : ℂ) + (T : ℂ) * I) - P.eval ((u : ℂ) + (T : ℂ) * I))‖ ≤
          M * (C * Real.exp (-ε * T)) * |h - 0| := by
      filter_upwards [eventually_ge_atTop (max 1 y₀)] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      have h1 : 1 ≤ ((u : ℂ) + (T : ℂ) * I).im := by simp; exact le_of_max_le_left hT
      have h2 : y₀ ≤ ((u : ℂ) + (T : ℂ) * I).im := by simp; exact le_of_max_le_right hT
      have hR' := hR _ h2
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
        add_zero] at hR'
      rw [norm_mul]
      exact mul_le_mul (hM _ h1) hR' (norm_nonneg _) ((norm_nonneg _).trans (hM _ h1))
    have hlim : Tendsto (fun T : ℝ ↦ M * (C * Real.exp (-ε * T)) * |h - 0|) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ ↦ Real.exp (-ε * T)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hε))
        simpa [Function.comp_def] using this
      simpa using ((this.const_mul C).const_mul M).mul_const |h - 0|
    exact squeeze_zero_norm' hbound hlim
  refine (herr.add (tendsto_const_nhds (x := (h : ℂ) * ∑ ν ∈ P.exps, qperCoeff G h (-ν) 1 *
    P.coeff ν))).congr' ?_ |>.trans (by rw [zero_add])
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [← hmain T hT, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  · have hT0 : 0 < T := by linarith
    have hFl : Continuous fun u : ℝ ↦ F ((u : ℂ) + (T : ℂ) * I) :=
      hFc.comp_continuous (by fun_prop) (hline T hT0)
    have hPl : Continuous fun u : ℝ ↦ P.eval ((u : ℂ) + (T : ℂ) * I) := by
      unfold FinExpSum.eval ee; fun_prop
    exact ((hGl T hT0).mul (hFl.sub hPl)).intervalIntegrable _ _
  · have hT0 : 0 < T := by linarith
    have hPl : Continuous fun u : ℝ ↦ P.eval ((u : ℂ) + (T : ℂ) * I) := by
      unfold FinExpSum.eval ee; fun_prop
    exact ((hGl T hT0).mul hPl).intervalIntegrable _ _

/-! ### Staged proof of row 9.4.4, Step 6: quasi-periodicity at a cusp of width `h` -/

private lemma bf_ee_add (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; ring

private lemma bf_ee_int (n : ℤ) : ee (n : ℂ) = 1 := by
  unfold ee
  rw [show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma bf_ee_neg (a : ℂ) : ee (-a) * ee a = 1 := by
  rw [← bf_ee_add, neg_add_cancel]; unfold ee; simp

/-- `c^{-w} a^w b^w` takes finitely many values when `c² = (ab)²`. -/
private lemma bf_cpow_fin {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsq : c ^ 2 = (a * b) ^ 2) (w : ℝ) :
    ∃ n : ℤ, n ∈ Finset.Icc (-3 : ℤ) 3 ∧
      c ^ (-(w : ℂ)) * a ^ (w : ℂ) * b ^ (w : ℂ) = cexp (w * n * (π * I)) := by
  set L := -Complex.log c + Complex.log a + Complex.log b with hL
  have hexpL : cexp L = c⁻¹ * a * b := by
    rw [hL, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log ha,
      Complex.exp_log hb, Complex.exp_log hc]
  have h2 : cexp (2 * L) = 1 := by
    rw [show (2 : ℂ) * L = ((2 : ℕ) : ℂ) * L by norm_num, Complex.exp_nat_mul, hexpL]
    field_simp
    rw [hsq, mul_pow]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have hLn : L = n * (π * I) := by linear_combination hn / 2
  refine ⟨n, ?_, ?_⟩
  · have him : -c.arg + a.arg + b.arg = n * π := by
      have := congrArg Complex.im hLn
      simpa [hL, Complex.log_im] using this
    have h1 := Complex.neg_pi_lt_arg a; have h2 := Complex.arg_le_pi a
    have h3 := Complex.neg_pi_lt_arg b; have h4 := Complex.arg_le_pi b
    have h5 := Complex.neg_pi_lt_arg c; have h6 := Complex.arg_le_pi c
    have hpi := Real.pi_pos
    have hk1 : (n : ℝ) < 4 := by nlinarith
    have hk2 : (-4 : ℝ) < n := by nlinarith
    have : n < 4 := by exact_mod_cast hk1
    have : -4 < n := by exact_mod_cast hk2
    simp only [Finset.mem_Icc]
    omega
  · rw [Complex.cpow_def_of_ne_zero hc, Complex.cpow_def_of_ne_zero ha,
      Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (w : ℂ) * hLn

private lemma bf_uhp_preconnected : IsPreconnected uhp :=
  (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected

/-- The slash factor at `M A` relative to `A` does not depend on `τ`. -/
private lemma bf_factor_const {M g₀ A : SL(2, ℤ)} (hsq : ∀ z, jAut g₀ z ^ 2 = jAut M z ^ 2)
    (w : ℝ) {τ : ℂ} (hτ : τ ∈ uhp) :
    jAut (M * A) τ ^ (-(w : ℂ)) * jAut g₀ (mob A τ) ^ (w : ℂ) * jAut A τ ^ (w : ℂ) =
      jAut (M * A) I ^ (-(w : ℂ)) * jAut g₀ (mob A I) ^ (w : ℂ) * jAut A I ^ (w : ℂ) := by
  set c : ℂ → ℂ := fun τ ↦
    jAut (M * A) τ ^ (-(w : ℂ)) * jAut g₀ (mob A τ) ^ (w : ℂ) * jAut A τ ^ (w : ℂ) with hcdef
  have hcc : ContinuousOn c uhp := by
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    refine ((((differentiableAt_jAut_cpow (M * A) _ hτ).continuousAt).mul ?_).mul
      (differentiableAt_jAut_cpow A _ hτ).continuousAt)
    exact ((differentiableAt_jAut_cpow g₀ _ (mob_mem A hτ)).comp τ
      (hasDerivAt_mob A hτ).differentiableAt).continuousAt
  set T : Set ℂ := (fun n : ℤ ↦ cexp (w * n * (π * I))) '' ((Finset.Icc (-3 : ℤ) 3 : Finset ℤ) : Set ℤ)
  have hTf : T.Finite := (Finset.finite_toSet _).image _
  have hcT : MapsTo c uhp T := by
    intro τ hτ
    have hz := mob_mem A hτ
    have hsq' : jAut (M * A) τ ^ 2 = (jAut g₀ (mob A τ) * jAut A τ) ^ 2 := by
      rw [(mob_mul M A hτ).2, mul_pow, mul_pow, hsq]
    obtain ⟨n, hn, he⟩ := bf_cpow_fin (jAut_ne_zero g₀ hz) (jAut_ne_zero A hτ)
      (jAut_ne_zero _ hτ) hsq' w
    exact ⟨n, hn, he.symm⟩
  haveI : Finite T := hTf.to_subtype
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  exact bf_uhp_preconnected.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2 inferInstance)
    hcc hcT hτ hI

private lemma bf_ee_arg {c : ℂ} (hc : ‖c‖ = 1) : c = ee ((Complex.arg c / (2 * π) : ℝ) : ℂ) := by
  have hz := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at hz
  unfold ee
  rw [show 2 * π * I * ((Complex.arg c / (2 * π) : ℝ) : ℂ) = Complex.arg c * I by
    push_cast; field_simp, hz]

/-- **Step 6** of row 9.4.4: at a cusp `A∞` with `A Tʰ A⁻¹ ∈ Γ̂`, `f ‖_{2-k} A` and `g ‖_k A`
are `h`-quasi-periodic with opposite phases. -/
private lemma bf_qper {k : ℝ} {Γ : Subgroup SL(2, ℤ)} {lamg lamf : SL(2, ℤ) → ℂ}
    (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ} (hg : HasWeightMultiplier k Γ lamg g)
    (hf : HasWeightMultiplier (2 - k) Γ lamf f) {A : SL(2, ℤ)} {h : ℕ}
    (hA : A * ModularGroup.T ^ (h : ℤ) * A⁻¹ ∈ hatGamma Γ) :
    ∃ θ : ℝ, QuasiPeriodic (slashR (2 - k) f A) h θ ∧ QuasiPeriodic (slashR k g A) h (-θ) := by
  set M := A * ModularGroup.T ^ (h : ℤ) * A⁻¹ with hM
  have hMA : M * A = A * ModularGroup.T ^ (h : ℤ) := by rw [hM]; group
  obtain ⟨g₀, hg₀, hmob, hsq⟩ := bf_jAut_hat hA
  have hnorm : ∀ z, ‖jAut g₀ z‖ = ‖jAut M z‖ := fun z => by
    have := congrArg norm (hsq z)
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hI : (I : ℂ) ∈ uhp := show (0 : ℝ) < I.im by simp
  have hshift : ∀ (κ : ℝ) (F : ℂ → ℂ) (τ : ℂ), τ ∈ uhp →
      slashR κ F A (τ + ((h : ℝ) : ℂ)) = slashR κ F (M * A) τ := fun κ F τ hτ => by
    rw [hMA, bf_slash_Tpow _ _ _ _ hτ]; push_cast; rfl
  have hcf1 : ‖lamf g₀ * (jAut (M * A) I ^ (-((2 - k : ℝ) : ℂ)) *
      jAut g₀ (mob A I) ^ ((2 - k : ℝ) : ℂ) * jAut A I ^ ((2 - k : ℝ) : ℂ))‖ = 1 :=
    norm_slash_factor hg₀ (fun γ hγ => (hf γ hγ).1) hnorm A hI
  have hprod : (lamg g₀ * (jAut (M * A) I ^ (-(k : ℂ)) * jAut g₀ (mob A I) ^ (k : ℂ) *
      jAut A I ^ (k : ℂ))) * (lamf g₀ * (jAut (M * A) I ^ (-((2 - k : ℝ) : ℂ)) *
      jAut g₀ (mob A I) ^ ((2 - k : ℝ) : ℂ) * jAut A I ^ ((2 - k : ℝ) : ℂ))) = 1 := by
    have hz := mob_mem A hI
    have h1 := jAut_ne_zero g₀ hz
    have h2 := jAut_ne_zero A hI
    have h3 := jAut_ne_zero (M * A) hI
    have h4 := jAut_ne_zero M hz
    obtain ⟨p1, -⟩ := bf_cpow_pair h3 k
    obtain ⟨-, p2⟩ := bf_cpow_pair h1 k
    obtain ⟨-, p3⟩ := bf_cpow_pair h2 k
    have hj : jAut (M * A) I = jAut M (mob A I) * jAut A I := (mob_mul M A hI).2
    have hd := hdual g₀ hg₀
    calc _ = (lamg g₀ * lamf g₀) * (jAut (M * A) I ^ (-(k : ℂ)) *
            jAut (M * A) I ^ (-((2 - k : ℝ) : ℂ))) *
          (jAut g₀ (mob A I) ^ (k : ℂ) * jAut g₀ (mob A I) ^ ((2 - k : ℝ) : ℂ)) *
          (jAut A I ^ (k : ℂ) * jAut A I ^ ((2 - k : ℝ) : ℂ)) := by ring
      _ = 1 := by
          rw [hd, p1, p2, p3, hsq, hj]
          field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, lamf g₀ * (jAut (M * A) I ^ (-((2 - k : ℝ) : ℂ)) *
      jAut g₀ (mob A I) ^ ((2 - k : ℝ) : ℂ) * jAut A I ^ ((2 - k : ℝ) : ℂ)) = ee (θ : ℂ) :=
    ⟨_, bf_ee_arg hcf1⟩
  have hcg : lamg g₀ * (jAut (M * A) I ^ (-(k : ℂ)) * jAut g₀ (mob A I) ^ (k : ℂ) *
      jAut A I ^ (k : ℂ)) = ee (-(θ : ℂ)) := by
    have := bf_ee_neg (θ : ℂ)
    rw [← hθ] at this
    exact mul_right_cancel₀ (by rw [hθ]; unfold ee; exact Complex.exp_ne_zero _)
      (hprod.trans this.symm)
  refine ⟨θ, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [hshift _ _ _ hτ, slash_mul_rel hf hg₀ hmob A hτ, bf_factor_const hsq _ hτ, hθ]
  · rw [hshift _ _ _ hτ, slash_mul_rel hg hg₀ hmob A hτ, bf_factor_const hsq _ hτ, hcg,
      Complex.ofReal_neg]

/-- A holomorphic `h`-periodic `Φ` has `∫_0^h Φ(u + iT) du` independent of `T > 0`. -/
private lemma bf_rect {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ uhp) {h : ℝ}
    (hper : ∀ τ ∈ uhp, Φ (τ + h) = Φ τ) {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h2 : 0 < T₂) :
    ∫ u in (0 : ℝ)..h, Φ ((u : ℂ) + (T₁ : ℂ) * I) =
      ∫ u in (0 : ℝ)..h, Φ ((u : ℂ) + (T₂ : ℂ) * I) := by
  have hsub : Set.uIcc ((T₁ : ℂ) * I).re ((h : ℂ) + (T₂ : ℂ) * I).re ×ℂ
      Set.uIcc ((T₁ : ℂ) * I).im ((h : ℂ) + (T₂ : ℂ) * I).im ⊆ uhp := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have := hz.2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
      zero_add] at this
    show 0 < z.im
    exact lt_of_lt_of_le (lt_min h1 h2) (Set.mem_uIcc.1 this |>.elim
      (fun h => (min_le_left _ _).trans h.1) (fun h => (min_le_right _ _).trans h.1))
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ ((T₁ : ℂ) * I)
    ((h : ℂ) + (T₂ : ℂ) * I) (hΦ.mono hsub)
  have e1 : ((T₁ : ℂ) * I).re = 0 := by simp
  have e2 : ((T₁ : ℂ) * I).im = T₁ := by simp
  have e3 : ((h : ℂ) + (T₂ : ℂ) * I).re = h := by simp
  have e4 : ((h : ℂ) + (T₂ : ℂ) * I).im = T₂ := by simp
  rw [e1, e2, e3, e4] at this
  have hv : ∫ y in T₁..T₂, Φ ((h : ℂ) + (y : ℂ) * I) = ∫ y in T₁..T₂, Φ (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 < y := lt_of_lt_of_le (lt_min h1 h2) (Set.mem_uIcc.1 hy |>.elim
      (fun h => (min_le_left _ _).trans h.1) (fun h => (min_le_right _ _).trans h.1))
    have hmem : ((0 : ℝ) : ℂ) + (y : ℂ) * I ∈ uhp := by
      show (0 : ℝ) < (((0 : ℝ) : ℂ) + (y : ℂ) * I).im; simpa using hy0
    rw [← hper _ hmem]; congr 1; push_cast; ring
  rw [hv] at this
  linear_combination this

/-- **Step 6** of row 9.4.4 (height independence): if `G` is holomorphic with
`G(τ + h) = e(-θ) G(τ)` and `ν = (n + θ)/h`, then `c_G(-ν)` does not depend on the height. -/
private lemma bf_coeff_const {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G uhp) {h θ : ℝ} (hh : 0 < h)
    (hper : QuasiPeriodic G h (-θ)) {ν : ℝ} {n : ℤ} (hν : ν = ((n : ℝ) + θ) / h) {T : ℝ}
    (hT : 0 < T) : qperCoeff G h (-ν) T = qperCoeff G h (-ν) 1 := by
  have key := bf_rect (Φ := fun τ ↦ G τ * ee ((ν : ℂ) * τ)) (h := h) ?_ ?_ hT one_pos
  · have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [bf_top_coeff G hh ν T, bf_top_coeff G hh ν 1] at key
    exact mul_left_cancel₀ hh' key
  · intro τ hτ
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((hG.differentiableAt (bf_uhp_open.mem_nhds hτ))).mul ?_
    unfold ee; fun_prop
  · intro τ hτ
    rw [hper τ hτ, mul_add, bf_ee_add]
    have : ee ((ν : ℂ) * (h : ℂ)) = ee (θ : ℂ) := by
      rw [hν, show ((((n : ℝ) + θ) / h : ℝ) : ℂ) * (h : ℂ) = (n : ℂ) + (θ : ℂ) by
        have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        push_cast; field_simp, bf_ee_add, bf_ee_int, one_mul]
    rw [this, show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; ring]
    linear_combination (G τ * ee ((ν : ℂ) * τ)) * bf_ee_neg (θ : ℂ)

/-! ### Staged proof of row 9.4.4, Step 7: absolute convergence on `𝓕` -/

private lemma bf_fd_im {τ : ℂ} (hτ : τ ∈ fdSet) : 1 / 2 ≤ τ.im := by
  obtain ⟨h0, hre, hn⟩ := hτ
  have h2 : (1 : ℝ) ≤ ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  have : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.1 hre; nlinarith
  nlinarith

/-- A function continuous on `ℍ` with `|H| ≤ K v^s e^{-bv}` on `𝓕` (`s > -1`, `b > 0`) is
integrable on `𝓕`. -/
private lemma bf_integrable_fd {H : ℂ → ℂ} (hH : ContinuousOn H uhp) {K s b : ℝ} (hs : -1 < s)
    (hb : 0 < b) (hbd : ∀ τ ∈ fdSet, ‖H τ‖ ≤ K * (τ.im ^ s * Real.exp (-b * τ.im))) :
    IntegrableOn H fdSet := by
  set φ : ℝ → ℝ := fun y ↦ y ^ s * Real.exp (-b * y) with hφdef
  have hφ : IntegrableOn φ (Ioi 0) := by
    have h1 : φ = fun x : ℝ ↦ x ^ s * Real.exp (-b * x ^ (1 : ℝ)) := by
      funext y; simp [hφdef]
    rw [h1]
    exact integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hb
  set R : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi 0 with hR
  have hRint : IntegrableOn (fun p : ℝ × ℝ ↦ K * φ p.2) R := by
    rw [IntegrableOn, hR, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1 : Integrable (fun _ : ℝ ↦ K) (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) :=
      continuous_const.integrableOn_Icc
    exact h1.mul_prod hφ
  have hS : IntegrableOn (fun τ : ℂ ↦ K * φ τ.im) (measurableEquivRealProd ⁻¹' R) := by
    rw [← Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      measurableEquivRealProd.measurableEmbedding] at hRint
    exact hRint
  have hfdS : fdSet ⊆ measurableEquivRealProd ⁻¹' R := by
    intro τ hτ
    obtain ⟨h0, hre, -⟩ := hτ
    show (τ.re ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ∧ τ.im ∈ Ioi 0
    exact ⟨⟨by linarith [(abs_le.1 hre).1], (abs_le.1 hre).2⟩, h0⟩
  have hfd_uhp : fdSet ⊆ uhp := fun τ hτ => hτ.1
  refine Integrable.mono' (hS.mono_set hfdS) ((hH.mono hfd_uhp).aestronglyMeasurable
    fdSet_measurable) ?_
  exact ae_restrict_of_forall_mem fdSet_measurable fun τ hτ => hbd τ hτ

/-- `f` is quasi-periodic at `∞` with a phase in `[0, 1)`. -/
private lemma bf_qper_shift {G : ℂ → ℂ} {h θ : ℝ} (hG : QuasiPeriodic G h θ) :
    QuasiPeriodic G h (Int.fract θ) := by
  intro τ hτ
  rw [hG τ hτ, Int.fract, show (((θ - ⌊θ⌋ : ℝ)) : ℂ) = (θ : ℂ) + ((-⌊θ⌋ : ℤ) : ℂ) by push_cast; ring,
    bf_ee_add, bf_ee_int, mul_one]

private lemma bf_slash_one (w : ℝ) (F : ℂ → ℂ) : slashR w F 1 = F := by
  funext z; unfold slashR mob jAut; simp

/-- The cusp `∞` has a width: `Tʰ ∈ Γ̂` for some `h ≥ 1`. -/
private lemma bf_T_mem {Γ : Subgroup SL(2, ℤ)} {s : ℕ} {As : Fin s → SL(2, ℤ)}
    (hAs : IsCuspReps Γ As) {h : Fin s → ℕ} (hh : ∀ i, IsCuspWidth Γ (As i) (h i)) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ 1 * ModularGroup.T ^ (h₀ : ℤ) * 1⁻¹ ∈ hatGamma Γ := by
  obtain ⟨i, ⟨g, hg, n, h1⟩, -⟩ := hAs 1
  refine ⟨h i, (hh i).1.1, ?_⟩
  have hm : As i * ModularGroup.T ^ (h i : ℤ) * (As i)⁻¹ ∈ bfHat Γ := (hh i).1.2
  have hg' : g ∈ bfHat Γ := hg
  have : 1 * ModularGroup.T ^ (h i : ℤ) * 1⁻¹ =
      g * (As i * ModularGroup.T ^ (h i : ℤ) * (As i)⁻¹) * g⁻¹ := by
    calc 1 * ModularGroup.T ^ (h i : ℤ) * 1⁻¹
        = (g * As i * ModularGroup.T ^ n) * ModularGroup.T ^ (h i : ℤ) *
            (g * As i * ModularGroup.T ^ n)⁻¹ := by rw [← h1]
      _ = _ := by group
  rw [this]
  exact (bfHat Γ).mul_mem ((bfHat Γ).mul_mem hg' hm) ((bfHat Γ).inv_mem hg')

/-- **Step 7** of row 9.4.4: each integrand of the pairing is absolutely integrable on `𝓕`. -/
private lemma bf_abs_conv {k2 : ℤ} (hk : 3 ≤ k2) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lamg lamf : SL(2, ℤ) → ℂ} {g f : ℂ → ℂ}
    (hg : g ∈ holoForms ((k2 : ℝ) / 2) Γ lamg) (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lamf)
    {h₀ θ₀ : ℝ} (hh₀ : 0 < h₀) (hθ₀ : 0 ≤ θ₀) (hper : QuasiPeriodic f h₀ θ₀) (γ : SL(2, ℤ)) :
    IntegrableOn (peterssonIntegrand ((k2 : ℝ) / 2) g (xiOperator (2 - (k2 : ℝ) / 2) f) γ)
      fdSet := by
  have hk3 : (3 : ℝ) ≤ k2 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k2 : ℝ) / 2 := by linarith
  obtain ⟨C, hC⟩ := (growth_bound_holomorphic_form hΓ hk0 hg).1
  have e1 : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - (k2 : ℝ) / 2 := by push_cast; ring
  have hf' : f ∈ harmonicSpace (((4 - k2 : ℤ) : ℝ) / 2) Γ lamf := by rw [e1]; exact hf
  obtain ⟨hxd, -, -, hdec⟩ := harmonic_shadow_data (by omega : 4 - k2 ≤ 4) hΓ hf' hh₀ hθ₀ hper
  rw [e1, show 2 - (2 - (k2 : ℝ) / 2) = (k2 : ℝ) / 2 by ring] at hdec
  rw [e1] at hxd
  obtain ⟨C', β, hC'0, hβ, hC'⟩ := hdec γ
  have hcont : ContinuousOn
      (peterssonIntegrand ((k2 : ℝ) / 2) g (xiOperator (2 - (k2 : ℝ) / 2) f) γ) uhp := by
    unfold peterssonIntegrand
    refine (((bf_slash_holo hg.1 γ).continuousOn).mul
      (Complex.continuous_conj.comp_continuousOn (bf_slash_holo hxd γ).continuousOn)).mul ?_
    intro τ hτ
    have hτ' : τ.im ≠ 0 := (show 0 < τ.im from hτ).ne'
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((Complex.continuous_im.continuousAt.rpow_const (Or.inl hτ')).div
        (Complex.continuous_im.continuousAt.pow 2) (pow_ne_zero 2 hτ'))).continuousWithinAt
  refine bf_integrable_fd hcont (K := |C| * (1 + (1 / 2 : ℝ) ^ (-((k2 : ℝ) / 2))) * C')
    (s := (k2 : ℝ) / 2 - 2) (by linarith) hβ fun τ hτ => ?_
  have hv := bf_fd_im hτ
  have hv0 : 0 < τ.im := by linarith
  have hτu : τ ∈ uhp := hv0
  unfold peterssonIntegrand
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hG : ‖slashR ((k2 : ℝ) / 2) g γ τ‖ ≤ |C| * (1 + (1 / 2 : ℝ) ^ (-((k2 : ℝ) / 2))) := by
    refine (hC γ τ hτu).trans ?_
    have hp : τ.im ^ (-((k2 : ℝ) / 2)) ≤ (1 / 2 : ℝ) ^ (-((k2 : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hv (by linarith)
    have hq : 0 ≤ 1 + τ.im ^ (-((k2 : ℝ) / 2)) := by positivity
    calc C * (1 + τ.im ^ (-((k2 : ℝ) / 2))) ≤ |C| * (1 + τ.im ^ (-((k2 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hq
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have hS := hC' τ hv
  have hpow : τ.im ^ ((k2 : ℝ) / 2) / τ.im ^ 2 = τ.im ^ ((k2 : ℝ) / 2 - 2) := by
    rw [Real.rpow_sub hv0, Real.rpow_two]
  rw [hpow]
  have hw : 0 ≤ τ.im ^ ((k2 : ℝ) / 2 - 2) := by positivity
  calc ‖slashR ((k2 : ℝ) / 2) g γ τ‖ *
        ‖slashR ((k2 : ℝ) / 2) (xiOperator (2 - (k2 : ℝ) / 2) f) γ τ‖ *
        τ.im ^ ((k2 : ℝ) / 2 - 2)
      ≤ (|C| * (1 + (1 / 2 : ℝ) ^ (-((k2 : ℝ) / 2)))) * (C' * Real.exp (-β * τ.im)) *
          τ.im ^ ((k2 : ℝ) / 2 - 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hG hS (norm_nonneg _)
          ((norm_nonneg _).trans hG)) hw
    _ = _ := by ring

private theorem bf_main {k2 : ℤ} (hk : 3 ≤ k2) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lamg lamf : SL(2, ℤ) → ℂ} (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ}
    (hg : g ∈ holoForms ((k2 : ℝ) / 2) Γ lamg)
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lamf)
    {s : ℕ} {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps Γ As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth Γ (As i) (h i))
    {m : ℕ} {γs : Fin m → SL(2, ℤ)} (hγs : IsCosetReps Γ γs)
    {P : Fin s → FinExpSum} (hP : ∀ i, CuspCondAt (2 - (k2 : ℝ) / 2) f (As i) (P i)) :
    let k : ℝ := (k2 : ℝ) / 2
    (∀ j, IntegrableOn (peterssonIntegrand k g (xiOperator (2 - k) f) (γs j)) fdSet) ∧
    bruinierFunkePairing k γs g f =
      ((1 / m : ℝ) : ℂ) * ∑ i, (h i : ℂ) * ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * (P i).coeff ν := by
  intro k
  have hk3 : (3 : ℝ) ≤ k2 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by show (0 : ℝ) ≤ (k2 : ℝ) / 2; linarith
  have hg' := hg
  have hf' := hf
  obtain ⟨hgh, hgw, -⟩ := hg'
  obtain ⟨hfs, hfw, -, -⟩ := hf'
  -- absolute convergence
  obtain ⟨h₀, hh₀, hT0⟩ := bf_T_mem hAs hh
  obtain ⟨θ₀, hθ₀, -⟩ := bf_qper hdual hgw hfw hT0
  rw [bf_slash_one] at hθ₀
  have hint : ∀ j, IntegrableOn (peterssonIntegrand k g (xiOperator (2 - k) f) (γs j)) fdSet :=
    fun j => bf_abs_conv hk hΓ hg hf (by exact_mod_cast hh₀) (Int.fract_nonneg θ₀)
      (bf_qper_shift hθ₀) (γs j)
  refine ⟨hint, ?_⟩
  unfold bruinierFunkePairing petersson
  congr 1
  rw [← integral_finsetSum _ fun j _ => hint j]
  have hlim1 := bf_FT_tendsto (integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hint j)
  -- the top edge at each cusp
  have hlim2 : ∀ i, Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..(h i),
      slashR k g (As i) ((u : ℂ) + (T : ℂ) * I) * slashR (2 - k) f (As i) ((u : ℂ) + (T : ℂ) * I))
      atTop (𝓝 ((h i : ℂ) * ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * (P i).coeff ν)) := by
    intro i
    have hpos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh i).1.1
    obtain ⟨C, hC⟩ := (growth_bound_holomorphic_form hΓ hk0 hg).1
    have hM : ∀ τ : ℂ, 1 ≤ τ.im → ‖slashR k g (As i) τ‖ ≤ |C| * 2 := by
      intro τ hτ
      have hτu : τ ∈ uhp := show 0 < τ.im by linarith
      refine (hC (As i) τ hτu).trans ?_
      have hp : τ.im ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ (by linarith)
      have hq : 0 ≤ 1 + τ.im ^ (-k) := by positivity
      calc C * (1 + τ.im ^ (-k)) ≤ |C| * (1 + τ.im ^ (-k)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hq
        _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    obtain ⟨C', ε, y₀, hε, -, hR⟩ := hP i
    obtain ⟨θ, hFq, hGq⟩ := bf_qper hdual hgw hfw (hh i).1.2
    have hFc : ContinuousOn (slashR (2 - k) f (As i)) uhp :=
      (bf_slash_smooth hfs (As i)).continuousOn
    have hconst : ∀ ν ∈ (P i).exps, (P i).coeff ν ≠ 0 → ∀ T : ℝ, 1 ≤ T →
        qperCoeff (slashR k g (As i)) (h i) (-ν) T = qperCoeff (slashR k g (As i)) (h i) (-ν) 1 := by
      intro ν hν hc T hT
      obtain ⟨n, hn⟩ := (singularPart_unique_exponents.2 hpos hFc hFq).2 (P i) hε hR ν hν hc
      exact bf_coeff_const (bf_slash_holo hgh (As i)) hpos hGq hn (by linarith)
    have := bf_top_limit (bf_slash_holo hgh (As i)).continuousOn hFc hpos hM (P i) hε hR hconst
    simpa only [Complex.ofReal_natCast] using this
  have hlim2' := tendsto_finsetSum (Finset.univ : Finset (Fin s)) fun i _ => hlim2 i
  refine tendsto_nhds_unique hlim1 (hlim2'.congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hxi : ∀ γ : SL(2, ℤ), ∀ τ ∈ uhp,
      slashR k (xiOperator (2 - k) f) γ τ = xiOperator (2 - k) (slashR (2 - k) f γ) τ := by
    intro γ τ hτ
    have := xiOperator_slash.1 (2 - k) hfs γ τ hτ
    rw [sub_sub_cancel] at this
    exact this.symm
  rw [bf_truncated hdual hgh hfs hgw hfw hγs hxi hT,
    bf_top_orbits hΓ hdual hgh hfs hgw hfw hAs hh hγs (by linarith)]

/-! ### Row 9.4.4: the coefficient formula (`p8:prop:bfcoeff`) -/

/-- **Proposition 9.4.4** (`p8:prop:bfcoeff`). Let `k = k2/2 ≥ 3/2`, `Γ` of finite index,
`g ∈ M_k(Γ, λ_g)` and `f ∈ H_{2-k}(Γ, λ_f)` with `λ_g λ_f = 1` on `Γ`. Let `As` represent the
cusps with widths `h i`, `γs` represent `Γ̂ \ SL₂(ℤ)` (`m = [SL₂(ℤ) : Γ̂]`), and let `P i` be the
singular part of `f ‖_{2-k} As i` (condition (iii); its coefficients are those of the holomorphic
part `f⁺` at exponents `≤ 0`, row 9.2.12(c)). Then the integrals defining `{g, f}` converge
absolutely and
`{g, f} = (1/m) ∑_i h_i ∑_{ν ≤ 0} c_{g,i}(-ν) c⁺_{f,i}(ν)`,
where `c_{g,i}(μ) = qperCoeff (g ‖_k As i) (h i) μ 1` are the expansion coefficients of `g` at
`(As i)∞`. -/
theorem bruinierFunke_coeff {k2 : ℤ} (hk : 3 ≤ k2) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lamg lamf : SL(2, ℤ) → ℂ} (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1) {g f : ℂ → ℂ}
    (hg : g ∈ holoForms ((k2 : ℝ) / 2) Γ lamg)
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lamf)
    {s : ℕ} {As : Fin s → SL(2, ℤ)} (hAs : IsCuspReps Γ As) {h : Fin s → ℕ}
    (hh : ∀ i, IsCuspWidth Γ (As i) (h i))
    {m : ℕ} {γs : Fin m → SL(2, ℤ)} (hγs : IsCosetReps Γ γs)
    {P : Fin s → FinExpSum} (hP : ∀ i, CuspCondAt (2 - (k2 : ℝ) / 2) f (As i) (P i)) :
    let k : ℝ := (k2 : ℝ) / 2
    (∀ j, IntegrableOn (peterssonIntegrand k g (xiOperator (2 - k) f) (γs j)) fdSet) ∧
    bruinierFunkePairing k γs g f =
      ((1 / m : ℝ) : ℂ) * ∑ i, (h i : ℂ) * ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * (P i).coeff ν := by
  exact bf_main hk hΓ hdual hg hf hAs hh hγs hP

/-! ### Proof of row 9.4.6 (`p8:lem:bfkey`): existence of the data of row 9.4.4 -/

/-- `Γ̂ \ SL₂(ℤ)` has a finite system of representatives. -/
private lemma bf_exists_cosetReps {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) :
    ∃ (m : ℕ) (γs : Fin m → SL(2, ℤ)), IsCosetReps Γ γs := by
  haveI : (bfHat Γ).FiniteIndex := bf_hat_finiteIndex hΓ
  haveI : Finite (Quotient (QuotientGroup.rightRel (bfHat Γ))) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel (bfHat Γ)).symm
  let e := Finite.equivFin (Quotient (QuotientGroup.rightRel (bfHat Γ)))
  refine ⟨_, fun j => (e.symm j).out, fun A => ⟨e ⟦A⟧, ?_, ?_⟩⟩
  · have h1 : (QuotientGroup.rightRel (bfHat Γ)) (⟦A⟧ : Quotient _).out A := Quotient.mk_out A
    rw [QuotientGroup.rightRel_apply] at h1
    refine ⟨A * (⟦A⟧ : Quotient (QuotientGroup.rightRel (bfHat Γ))).out⁻¹, h1, ?_⟩
    simp
  · rintro j ⟨g, hg, hA⟩
    have : (⟦A⟧ : Quotient (QuotientGroup.rightRel (bfHat Γ))) = e.symm j := by
      rw [← Quotient.out_eq (e.symm j)]
      refine Quotient.sound ?_
      show (QuotientGroup.rightRel (bfHat Γ)) A _
      rw [QuotientGroup.rightRel_apply, hA]
      simpa using (bfHat Γ).inv_mem (show g ∈ bfHat Γ from hg)
    rw [this, Equiv.apply_symm_apply]

/-- Every cusp `A∞` has a width. -/
private lemma bf_exists_width {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) (A : SL(2, ℤ)) :
    ∃ w : ℕ, IsCuspWidth Γ A w := by
  haveI : (bfHat Γ).FiniteIndex := bf_hat_finiteIndex hΓ
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero) (A * ModularGroup.T * A⁻¹) (H := bfHat Γ)
  rw [conj_pow] at hmem
  have hex : ∃ n : ℕ, 1 ≤ n ∧ A * ModularGroup.T ^ (n : ℤ) * A⁻¹ ∈ hatGamma Γ :=
    ⟨n, hn, by rw [zpow_natCast]; exact hmem⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩

/-- The relation `A ∼ g B Tⁿ` (`g ∈ Γ̂`) whose classes are the cusps. -/
private def bfCuspSetoid (Γ : Subgroup SL(2, ℤ)) : Setoid SL(2, ℤ) where
  r A B := ∃ g ∈ hatGamma Γ, ∃ n : ℤ, A = g * B * ModularGroup.T ^ n
  iseqv := by
    refine ⟨fun A => ⟨1, one_mem_hat Γ, 0, by simp⟩, ?_, ?_⟩
    · rintro A B ⟨g, hg, n, h⟩
      refine ⟨g⁻¹, (bfHat Γ).inv_mem (show g ∈ bfHat Γ from hg), -n, ?_⟩
      rw [h]; group
    · rintro A B C ⟨g, hg, n, h⟩ ⟨g', hg', n', h'⟩
      refine ⟨g * g', (bfHat Γ).mul_mem (show g ∈ bfHat Γ from hg) hg', n' + n, ?_⟩
      rw [h, h']; group

/-- The cusps of `Γ` have a finite system of representatives. -/
private lemma bf_exists_cuspReps {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) :
    ∃ (s : ℕ) (As : Fin s → SL(2, ℤ)), IsCuspReps Γ As := by
  haveI : (bfHat Γ).FiniteIndex := bf_hat_finiteIndex hΓ
  haveI : Finite (Quotient (QuotientGroup.rightRel (bfHat Γ))) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel (bfHat Γ)).symm
  have hsurj : Function.Surjective (Quotient.map' (s₁ := QuotientGroup.rightRel (bfHat Γ))
      (s₂ := bfCuspSetoid Γ) id (fun A B h => by
        rw [QuotientGroup.rightRel_apply] at h
        exact ⟨(B * A⁻¹)⁻¹, (bfHat Γ).inv_mem h, 0, by simp only [id]; group⟩)) := by
    rintro ⟨A⟩
    exact ⟨⟦A⟧, rfl⟩
  haveI : Finite (Quotient (bfCuspSetoid Γ)) := Finite.of_surjective _ hsurj
  let e := Finite.equivFin (Quotient (bfCuspSetoid Γ))
  refine ⟨_, fun i => (e.symm i).out, fun A => ⟨e (Quotient.mk _ A), ?_, ?_⟩⟩
  · have h1 : (bfCuspSetoid Γ) (Quotient.mk (bfCuspSetoid Γ) A).out A := Quotient.mk_out A
    simp only [Equiv.symm_apply_apply]
    exact (bfCuspSetoid Γ).iseqv.symm h1
  · rintro i hi
    have : Quotient.mk (bfCuspSetoid Γ) A = e.symm i := by
      rw [← Quotient.out_eq (e.symm i)]
      exact Quotient.sound hi
    rw [this, Equiv.apply_symm_apply]

/-- A cusp form has the vanishing coefficients of a holomorphic form. -/
private lemma bf_cusp_holo {w : ℝ} {Γ : Subgroup SL(2, ℤ)} {lam : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hF : F ∈ cuspForms w Γ lam) : F ∈ holoForms w Γ lam := by
  refine ⟨hF.1, hF.2.1, fun A => ?_⟩
  obtain ⟨h, θ, hh, hper, hv⟩ := hF.2.2 A
  exact ⟨h, θ, hh, hper, fun n hn => hv n (by simpa using hn.le)⟩

/-- Row 9.4.6, core: under the hypotheses of row 9.4.6, if no singular part has a non-zero
coefficient at a negative exponent, the pairing `{ξ f, f}` vanishes. -/
private theorem bf_bfkey {k2 : ℤ} (hk : 3 ≤ k2)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lam)
    (hxi : ∃ τ ∈ uhp, xiOperator (2 - (k2 : ℝ) / 2) f τ ≠ 0) :
    ∃ (A : SL(2, ℤ)) (P : FinExpSum), CuspCondAt (2 - (k2 : ℝ) / 2) f A P ∧
      ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hk3 : (3 : ℝ) ≤ k2 := by exact_mod_cast hk
  have hf' := hf
  obtain ⟨hfs, hfw, -, hcusp⟩ := hf'
  have hSw : HasWeightMultiplier ((k2 : ℝ) / 2) Γ (fun γ ↦ conj (lam γ)) (xiOperator (2 - (k2 : ℝ) / 2) f) := by
    have := xiOperator_slash.2.2.1 (2 - ((k2 : ℝ) / 2)) Γ lam hfs hfw
    rwa [sub_sub_cancel] at this
  have hdual : ∀ γ ∈ Γ, conj (lam γ) * lam γ = 1 := fun γ hγ => by
    rw [Complex.conj_mul', (hfw γ hγ).1]; simp
  -- quasi-periodicity of `f` at `∞`
  obtain ⟨w, hw⟩ := bf_exists_width hΓ 1
  obtain ⟨θ₀, hθf, -⟩ := bf_qper hdual hSw hfw hw.1.2
  rw [bf_slash_one] at hθf
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw.1.1
  -- `ξ f` is a cusp form of weight `((k2 : ℝ) / 2)`
  have e1 : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - ((k2 : ℝ) / 2) := by push_cast; ring
  have hf4 : f ∈ harmonicSpace (((4 - k2 : ℤ) : ℝ) / 2) Γ lam := by rw [e1]; exact hf
  have hper4 : QuasiPeriodic (slashR (((4 - k2 : ℤ) : ℝ) / 2) f 1) w (Int.fract θ₀) := by
    rw [bf_slash_one]; exact bf_qper_shift hθf
  have hfour := HarmonicMaassForm.fourier (by omega : 4 - k2 ≤ 4) hΓ hf4 1 hw0
    (Int.fract_nonneg θ₀) (Int.fract_lt_one θ₀) hper4
  have hScusp := hfour.1.2.2.2
  simp only [e1, sub_sub_cancel] at hScusp
  have hSh : (xiOperator (2 - (k2 : ℝ) / 2) f) ∈ holoForms ((k2 : ℝ) / 2) Γ (fun γ ↦ conj (lam γ)) := bf_cusp_holo hScusp
  -- the data of row 9.4.4
  obtain ⟨m, γs, hγs⟩ := bf_exists_cosetReps hΓ
  obtain ⟨s, As, hAs⟩ := bf_exists_cuspReps hΓ
  choose h hh using fun i => bf_exists_width hΓ (As i)
  choose P hP using fun i => hcusp (As i)
  obtain ⟨hint, heq⟩ := bf_main hk hΓ hdual hSh hf hAs hh hγs hP
  -- exponential decay of `ξ f` at every cusp
  obtain ⟨-, -, -, hdec⟩ := harmonic_shadow_data (by omega : 4 - k2 ≤ 4) hΓ hf4 hw0
    (Int.fract_nonneg θ₀) (bf_qper_shift hθf)
  simp only [e1, sub_sub_cancel] at hdec
  -- every term of the coefficient formula vanishes
  have hzero : ∀ i, ∑ ν ∈ (P i).exps, qperCoeff (slashR ((k2 : ℝ) / 2) (xiOperator (2 - (k2 : ℝ) / 2) f) (As i)) (h i) (-ν) 1 * (P i).coeff ν
      = 0 := by
    intro i
    refine Finset.sum_eq_zero fun ν hν => ?_
    by_cases hc : (P i).coeff ν = 0
    · rw [hc, mul_zero]
    have hν0 : ν = 0 := le_antisymm ((P i).exps_nonpos ν hν)
      (not_lt.1 fun hlt => hc (hcon (As i) (P i) (hP i) ν hν hlt))
    subst hν0
    have hpos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh i).1.1
    obtain ⟨C', ε, y₀, hε, -, hR⟩ := hP i
    obtain ⟨θ, hFq, hGq⟩ := bf_qper hdual hSw hfw (hh i).1.2
    have hFc : ContinuousOn (slashR (2 - ((k2 : ℝ) / 2)) f (As i)) uhp :=
      (bf_slash_smooth hfs (As i)).continuousOn
    obtain ⟨n, hn⟩ := (singularPart_unique_exponents.2 hpos hFc hFq).2 (P i) hε hR 0 hν hc
    have hconst := fun T (hT : 0 < T) =>
      bf_coeff_const (bf_slash_holo hSh.1 (As i)) hpos hGq hn hT
    obtain ⟨C, β, -, hβ, hC⟩ := hdec (As i)
    have hb : ∀ T : ℝ, 1 ≤ T →
        ‖qperCoeff (slashR ((k2 : ℝ) / 2) (xiOperator (2 - (k2 : ℝ) / 2) f) (As i)) (h i) (-0) 1‖ ≤ C * Real.exp (-β * T) := by
      intro T hT
      rw [← hconst T (by linarith)]
      unfold qperCoeff
      have hee0 : ee 0 = 1 := by unfold ee; simp
      simp only [mul_one, neg_zero, mul_zero, zero_mul, Real.exp_zero, Complex.ofReal_one,
        Complex.ofReal_zero, hee0, one_mul]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (h i : ℝ))
        (C := C * Real.exp (-β * T))
        (f := fun u : ℝ ↦ slashR ((k2 : ℝ) / 2) (xiOperator (2 - (k2 : ℝ) / 2) f) (As i) ((u : ℂ) + (T : ℂ) * I)) fun u _ => by
          have him : ((u : ℂ) + (T : ℂ) * I).im = T := by simp
          have := hC ((u : ℂ) + (T : ℂ) * I) (by rw [him]; linarith)
          rw [him] at this
          exact this
      rw [sub_zero, abs_of_pos hpos] at hI
      calc 1 / (h i : ℝ) * ‖∫ u in (0 : ℝ)..(h i), slashR ((k2 : ℝ) / 2) (xiOperator (2 - (k2 : ℝ) / 2) f) (As i) ((u : ℂ) + (T : ℂ) * I)‖
          ≤ 1 / (h i : ℝ) * (C * Real.exp (-β * T) * (h i : ℝ)) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = C * Real.exp (-β * T) := by field_simp
    have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-β * T)) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ ↦ Real.exp (-β * T)) atTop (𝓝 0) := by
        have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hβ))
        simpa [Function.comp_def] using this
      simpa using this.const_mul C
    have h0 := ge_of_tendsto hlim (eventually_ge_atTop 1 |>.mono hb)
    rw [norm_le_zero_iff.1 h0, zero_mul]
  have hpair : bruinierFunkePairing ((k2 : ℝ) / 2) γs (xiOperator (2 - (k2 : ℝ) / 2) f) f = 0 := by
    rw [heq, Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero], mul_zero]
  have hpos := (petersson_props hΓ ((k2 : ℝ) / 2) (fun γ ↦ conj (lam γ))).2 hSw hSh.1.continuousOn hxi γs hγs
    hint
  unfold bruinierFunkePairing at hpair
  rw [hpair] at hpos
  simp at hpos

/-! ### Row 9.4.6: non-trivial shadow forces a non-trivial principal part (`p8:lem:bfkey`) -/

/-- **Lemma 9.4.6** (`p8:lem:bfkey`). Let `Γ` have finite index, `k = k2/2 ≥ 3/2`, and
`f ∈ H_{2-k}(Γ, λ)` with `ξ_{2-k} f ≠ 0`. Then `f` has a non-constant principal part at some cusp:
there are `A ∈ SL₂(ℤ)` and a singular part `P` of `f ‖_{2-k} A` (condition (iii)) with a non-zero
coefficient at some exponent `ν < 0`. -/
theorem nontrivial_principal_part_of_nontrivial_shadow {k2 : ℤ} (hk : 3 ≤ k2)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lam)
    (hxi : ∃ τ ∈ uhp, xiOperator (2 - (k2 : ℝ) / 2) f τ ≠ 0) :
    ∃ (A : SL(2, ℤ)) (P : FinExpSum), CuspCondAt (2 - (k2 : ℝ) / 2) f A P ∧
      ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0 := by
  exact bf_bfkey hk hΓ hf hxi

end MockTheta.HarmonicMaass
