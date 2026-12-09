import MockTheta.HarmonicMaass.Harmonic

/-!
# The operator `ξ` without unused hypotheses

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.3 The ξ-operator and shadows (Lemma 9.3.2 `p8:lem:xibasic`, Proposition 9.3.3
`p8:prop:xishadow`).

Versions of two theorems of `MockTheta.HarmonicMaass.Harmonic` without the hypotheses their proofs
do not use, and with a sharper weight bound.

## Main declarations
* `MockTheta.HarmonicMaass.xiOperator_const_mul` — `ξ_κ` is conjugate-linear, without hypotheses.
* `MockTheta.HarmonicMaass.xiOperator_slash_clean` — `xiOperator_slash` (row 9.3.2) without the unused
  `Odd k2 → γ ∈ CongruenceSubgroup.Gamma0 4` in conjunct 2 and the unused `ContDiffOn ℝ ∞ f uhp`
  and `τ ∈ uhp` in conjunct 4.
* `MockTheta.HarmonicMaass.xi_of_harmonic_summable` — `xi_of_harmonic` (row 9.3.3) without the unused
  `hN4 : Odd k2 → 4 ∣ N`, with `3 ≤ k2` weakened to the sharp bound `0 ≤ k2`, and concluding
  `Summable` for the non-holomorphic `tsum` `f⁻` at every `τ ∈ uhp`.

## Numbered statements
None; this file adds versions of rows 9.3.2 and 9.3.3 without unused hypotheses. The original
statements are unchanged.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate
open MockTheta.FifthOrderVector.Theta (ee)

open private xi_const_mul conj_slashFactor hf_norm_slashFactor
  hf_quasiPeriodic hk_slashR_diff hf_coeff_eq_P from MockTheta.HarmonicMaass.Harmonic

/-! ### Clean antilinearity and weight shift of `ξ` (row `9.3.2`) -/

/-- `ξ_κ` is conjugate-linear in scalar multiplication, with no regularity or domain
hypotheses needed. -/
theorem xiOperator_const_mul (κ : ℝ) (c : ℂ) (f : ℂ → ℂ) (τ : ℂ) :
    xiOperator κ (fun z ↦ c * f z) τ = conj c * xiOperator κ f τ :=
  xi_const_mul κ c f τ

/-- Clean 4-conjunct counterpart of `xiOperator_slash` (row `9.3.2`, `p8:lem:xibasic`) with all
unused hypotheses removed: conjunct 2 drops `Odd k2 → γ ∈ Γ₀(4)` and conjunct 4 drops
`ContDiffOn ℝ ∞ f uhp` and `τ ∈ uhp`. -/
theorem xiOperator_slash_clean :
    (∀ (κ : ℝ) {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f uhp → ∀ (γ : SL(2, ℤ)), ∀ τ ∈ uhp,
      xiOperator κ (slashR κ f γ) τ = slashR (2 - κ) (xiOperator κ f) γ τ) ∧
    (∀ (k2 : ℤ) {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f uhp → ∀ (γ : SL(2, ℤ)), ∀ τ ∈ uhp,
      xiOperator ((k2 : ℝ) / 2) (slash k2 f γ) τ =
        slash (4 - k2) (xiOperator ((k2 : ℝ) / 2) f) γ τ) ∧
    (∀ (κ : ℝ) (Γ : Subgroup SL(2, ℤ)) (lam : SL(2, ℤ) → ℂ) {f : ℂ → ℂ},
      ContDiffOn ℝ ∞ f uhp → HasWeightMultiplier κ Γ lam f →
      HasWeightMultiplier (2 - κ) Γ (fun γ ↦ conj (lam γ)) (xiOperator κ f)) ∧
    (∀ (κ : ℝ) (c : ℂ) (f : ℂ → ℂ) (τ : ℂ),
      xiOperator κ (fun z ↦ c * f z) τ = conj c * xiOperator κ f τ) := by
  refine ⟨xiOperator_slash.1, ?_, xiOperator_slash.2.2.1, xiOperator_const_mul⟩
  intro k2 f hf γ τ hτ
  have hsl : slash k2 f γ = fun z ↦ slashFactor k2 γ * slashR ((k2 : ℝ) / 2) f γ z := by
    funext z; simp only [slash, slashR]; push_cast; ring
  have hsl' : slash (4 - k2) (xiOperator ((k2 : ℝ) / 2) f) γ τ =
      slashFactor (4 - k2) γ * slashR (2 - (k2 : ℝ) / 2) (xiOperator ((k2 : ℝ) / 2) f) γ τ := by
    simp only [slash, slashR]; push_cast; ring_nf
  rw [hsl, xiOperator_const_mul, xiOperator_slash.1 _ hf γ τ hτ, hsl', conj_slashFactor]

/-! ### Summable shadow theorem (row `9.3.3`) -/

/-- Strengthened counterpart of `xi_of_harmonic` (row `9.3.3`, `p8:prop:xishadow`):
drops the unused `hN4 : Odd k2 → 4 ∣ N` hypothesis, weakens `3 ≤ k2` to the sharp `0 ≤ k2`,
and explicitly proves `Summable` for the non-holomorphic `tsum` `f⁻` at every `τ ∈ uhp`. -/
theorem xi_of_harmonic_summable {k2 : ℤ} (hk : 0 ≤ k2) {N : ℕ} (hN : 0 < N)
    {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {χ : ℤ → ℂ} (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) {f : ℂ → ℂ}
    (hf : f ∈ HarmonicMaassForm (4 - k2) Γ χ) :
    let k : ℝ := (k2 : ℝ) / 2
    let v : SL(2, ℤ) → ℂ := fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ
    ∃ cm : ℕ → ℂ,
      (∀ τ ∈ uhp, Summable (fun n : ℕ ↦ cm n *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))) ∧
      DifferentiableOn ℂ (fun τ ↦ f τ - ∑' n : ℕ, cm n *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) uhp ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -((4 * π) ^ (k - 1) : ℝ) * conj (cm n) *
          ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) * ee (((n : ℂ) + 1) * τ))
        (xiOperator (2 - k) f τ)) ∧
      xiOperator (2 - k) f ∈ cuspForms k Γ (fun γ ↦ conj (v γ)) ∧
      ((∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0) ↔ WeaklyHolomorphicForm (2 - k) Γ v f) := by
  intro k v
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have : NeZero N := ⟨hN.ne'⟩
  have hΓfin : Γ.FiniteIndex := by rcases hΓ with rfl | rfl <;> infer_instance
  have hΓ0 : ∀ γ ∈ Γ, (N : ℤ) ∣ γ 1 0 := by
    rcases hΓ with rfl | rfl
    · intro γ hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    · intro γ hγ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((CongruenceSubgroup.Gamma1_mem N γ).1 hγ).2.2
  have hTmem : ModularGroup.T ∈ Γ := by
    rcases hΓ with rfl | rfl
    · rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]
    · rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.T]
  set κ : ℝ := ((4 - k2 : ℤ) : ℝ) / 2 with hκdef
  have hκ : κ = 2 - k := by simp only [κ, k]; push_cast; ring
  obtain ⟨hfs, hfsl, hΔ, hcusp⟩ := hf
  have hslash : ∀ γ τ, slash (4 - k2) f γ τ = slashFactor (4 - k2) γ * slashR κ f γ τ := by
    intro γ τ; unfold slash slashR; congr 3; simp only [κ]; push_cast; ring
  have hsf : ∀ γ, slashFactor (4 - k2) γ ≠ 0 := fun γ h => by
    have := hf_norm_slashFactor (4 - k2) γ; rw [h, norm_zero] at this; exact zero_ne_one this
  have hw : HasWeightMultiplier κ Γ v f := by
    intro γ hγ
    have hcop : IsCoprime (γ 1 1) (N : ℤ) := by
      obtain ⟨t, ht⟩ := hΓ0 γ hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.2; rw [Matrix.det_fin_two] at this; exact this
      exact ⟨γ 0 0, -(γ 0 1 * t), by rw [ht] at hdet; linear_combination hdet⟩
    refine ⟨?_, fun τ hτ => ?_⟩
    · show ‖χ (γ 1 1) / slashFactor (4 - k2) γ‖ = 1
      rw [norm_div, hf_norm_slashFactor, div_one]; exact hχ _ hcop
    · have := hfsl γ hγ τ hτ
      rw [hslash] at this
      show slashR κ f γ τ = χ (γ 1 1) / slashFactor (4 - k2) γ * f τ
      field_simp [hsf γ]
      linear_combination this
  have hharm : f ∈ harmonicSpace κ Γ v := ⟨hfs, hw, hΔ, hcusp⟩
  have hF1 : ∀ z, slashR κ f 1 z = f z := fun z => by
    unfold slashR mob jAut; simp
  have hsfT : slashFactor (4 - k2) ModularGroup.T = 1 := by
    unfold slashFactor
    split_ifs
    · rfl
    · simp [ModularGroup.T, FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hsf1 : slashFactor (4 - k2) 1 = 1 := by
    unfold slashFactor
    split_ifs
    · rfl
    · simp [FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hχ1 : ∀ τ ∈ uhp, χ 1 * f τ = f τ := fun τ hτ => by
    have := hfsl 1 Γ.one_mem τ hτ
    rw [hslash, hsf1, one_mul, hF1] at this
    simpa using this.symm
  have hfT : ∀ τ ∈ uhp, f (τ + 1) = f τ := fun τ hτ => by
    have := (hw ModularGroup.T hTmem).2 τ hτ
    have hl : slashR κ f ModularGroup.T τ = f (τ + 1) := by
      unfold slashR mob jAut; simp [ModularGroup.T]
    rw [hl] at this
    rw [this]
    show χ (ModularGroup.T 1 1) / slashFactor (4 - k2) ModularGroup.T * f τ = f τ
    rw [hsfT, div_one]
    simpa [ModularGroup.T] using hχ1 τ hτ
  have hper : QuasiPeriodic (slashR κ f 1) 1 0 := fun τ hτ => by
    rw [hF1, hF1]; push_cast
    rw [hfT τ hτ]; simp [ee]
  obtain ⟨⟨-, -, -, hcuspf⟩, b, hbexp, ⟨hFmsum, -, -, -⟩, hHd, -, -⟩ :=
    HarmonicMaassForm.fourier (k2 := 4 - k2) (by omega) hΓfin hharm 1 one_pos le_rfl one_pos hper
  have hF1' : slashR κ f 1 = f := funext hF1
  simp only [← hκdef, hF1'] at hFmsum hHd hbexp hcuspf
  rw [hκ] at hFmsum hHd hbexp hcuspf hw
  rw [show (2 : ℝ) - (2 - k) = k by ring] at hcuspf
  have r1 : (2 : ℝ) - k - 1 = 1 - k := by ring
  have r2 : (1 : ℝ) - (2 - k) = k - 1 := by ring
  simp only [r1, r2, sub_zero, div_one] at hFmsum hHd hbexp
  set cm : ℕ → ℂ := fun n ↦ -(conj (b n)) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) with hcm
  have hterm : ∀ τ : ℂ, ∀ n : ℕ,
      cm n * (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ) =
      -(conj (b n)) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) *
        (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) *
        ee (-(((n : ℝ) + 1 : ℝ) : ℂ) * τ) := fun τ n => by
    simp only [hcm]; push_cast; ring
  refine ⟨cm, ?_, ?_, ?_, hcuspf, ?_⟩
  · intro τ hτ
    have hs := (hFmsum τ hτ).of_norm
    refine hs.congr fun n => (hterm τ n).symm
  · refine hHd.congr fun τ _ => ?_
    exact congrArg (f τ - ·) (tsum_congr (hterm τ))
  · intro τ hτ
    convert hbexp τ hτ using 1
    funext n
    simp only [hcm]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < 4 * π := by positivity
    have hpow : (4 * π) ^ (k - 1) * (4 * π * ((n : ℝ) + 1)) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1) = 1 := by
      rw [Real.mul_rpow h4.le hn.le]
      have a1 : (4 * π) ^ (k - 1) * (4 * π) ^ (1 - k) = 1 := by
        rw [← Real.rpow_add h4]; simp
      have a2 : ((n : ℝ) + 1) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1) = 1 := by
        rw [← Real.rpow_add hn]; simp
      calc (4 * π) ^ (k - 1) * ((4 * π) ^ (1 - k) * ((n : ℝ) + 1) ^ (1 - k)) * ((n : ℝ) + 1) ^ (k - 1)
          = ((4 * π) ^ (k - 1) * (4 * π) ^ (1 - k)) *
            (((n : ℝ) + 1) ^ (1 - k) * ((n : ℝ) + 1) ^ (k - 1)) := by ring
        _ = 1 := by rw [a1, a2, one_mul]
    have hpowC : (((4 * π) ^ (k - 1) : ℝ) : ℂ) * (((4 * π * ((n : ℝ) + 1)) ^ (1 - k) : ℝ) : ℂ) *
        ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hpow
    rw [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
    push_cast at hpowC ⊢
    linear_combination (b n * ee (((n : ℂ) + 1) * τ)) * hpowC
  · have hw' : HasWeightMultiplier (2 - k) Γ v f := hw
    have hcusp' : ∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt (2 - k) f A P := by
      rw [← hκ]; exact hcusp
    constructor
    · intro h0
      have hfd : DifferentiableOn ℂ f uhp := by
        refine LerchSums.differentiableOn_of_wirtingerUBar_eq_zero huhp
          (hfs.differentiableOn (by simp)) fun τ hτ => ?_
        have h1 := h0 τ hτ
        unfold xiOperator at h1
        have hv : (0 : ℝ) < τ.im := hτ
        have hne : (2 * I * ((τ.im ^ (2 - k) : ℝ) : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
            (by exact_mod_cast (Real.rpow_pos_of_pos hv _).ne')
        have := (mul_eq_zero.1 h1).resolve_left hne
        simpa using this
      refine ⟨hΓfin, hfd, hw', fun A => ?_⟩
      obtain ⟨h, θ, hh, hqp⟩ := hf_quasiPeriodic hΓfin hw' A
      obtain ⟨P, C, ε, y₀, hε, -, hPb⟩ := hcusp' A
      have hFd := hk_slashR_diff (w := 2 - k) hfd A
      have hlat := (singularPart_unique_exponents.2 hh hFd.continuousOn hqp).2 P hε
        (fun τ hτ => hPb τ hτ)
      refine ⟨h, θ, hh, hqp, ?_⟩
      have hinj : Function.Injective (fun n : ℤ ↦ ((n : ℝ) + θ) / h) := fun a c hac => by
        have : (a : ℝ) = c := by
          have := hac; simp only at this
          field_simp at this; linarith
        exact_mod_cast this
      refine ((P.exps.finite_toSet).preimage hinj.injOn).subset fun n hn => ?_
      obtain ⟨hneg, hne⟩ := hn
      have heq := hf_coeff_eq_P hFd hh hqp P hlat hε (fun τ hτ => hPb τ hτ) n hneg.le
      rw [heq] at hne
      show ((n : ℝ) + θ) / h ∈ P.exps
      by_contra hmem
      exact hne (by simp [FinExpSum.c, hmem])
    · rintro ⟨-, hfd, -, -⟩ τ hτ
      unfold xiOperator
      rw [LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hfd.differentiableAt
        (huhp.mem_nhds hτ))]
      simp

end MockTheta.HarmonicMaass
