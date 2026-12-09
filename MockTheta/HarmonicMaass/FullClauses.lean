import Mathlib
import MockTheta.HarmonicMaass.Defs
import MockTheta.HarmonicMaass.Harmonic
import MockTheta.HarmonicMaass.XiOperatorSharp
import MockTheta.HarmonicMaass.Pairing
import MockTheta.HarmonicMaass.Core
import MockTheta.HarmonicMaass.DilatedCompletionsR3
import MockTheta.HarmonicMaass.R3Full
import MockTheta.Counterparts.OmittedConjunctsRadialLimits
import MockTheta.SeventeenFunctions.MockModular

/-!
# Harmonic Maass forms statements with all clauses of the TeX

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms, §9.3 The ξ-operator and shadows, §9.4 The Bruinier–Funke
pairing, §9.5 The core theorem, §9.7 Ramanujan's condition (R3).

Stronger counterparts, closer to the TeX, of seven `HarmonicMaass` statements recorded as weaker or partial
in `docs/KNOWN_DIFFERENCES.md`. The original statements are unchanged.

## Main declarations
* `R3_abstract_clean` — row 9.7.1 without the unused hypothesis `hM : DifferentiableOn ℂ M (Metric.ball 0 1)`
  of `R3_all_seventeen`, bundling `R3ConclusionFull M γ cM 1` and `R3ConclusionFull.not_bounded`.
* `exists_quasiPeriod_of_finiteIndex`, `fourier_nonhol_exp_decay`, `HarmonicMaassForm.fourier_unconditional`
  — row 9.2.12: the cusp width `h ≥ 1` and quasi-period `θ ∈ [0, 1)` (unique when `f ≠ 0`) from
  `Γ.FiniteIndex`; `F⁻ = O(e^{-ε v})` uniformly in `u` for every `ε < 2π m₀`; the Fourier expansion
  without `(h, θ)` as hypotheses.
* `nonholomorphic_part_radially_bounded_unconditional` — row 9.5.3 with `(h, θ)` at `∞` derived
  from `Γ.FiniteIndex`.
* `weaklyHolomorphicForm_mem_harmonicSpace`, `weaklyHolomorphicForm_mem_HarmonicMaassForm`,
  `ker_xi_harmonicSpace_eq`, `xi_of_harmonic_complete` — row 9.3.3: `M^!_{2-k} ⊆ H_{2-k}` and
  `ker ξ_{2-k} = M^!_{2-k}`, bundled with `HarmonicMaass.xi_of_harmonic_summable`.
* `cuspWeight_pos`, `bruinierFunke_coeff_exists` — row 9.4.4: `0 < (h i : ℝ) / (m : ℝ)`, and coset
  and cusp representatives, widths, singular parts and holomorphic parts constructed, with
  `(P i).coeff ν = c⁺_{f, i}(ν) = qperCoeff (F⁺_i) (h i) ν 1` via row 9.2.12(c).
* `IsMockModularGeneral`, `IsMockModular.toGeneral`, `harmonicSpace_isMockModularGeneral`,
  `shadow_ne_zero_iff_not_weaklyHolomorphic`, `IsMockModularGeneral.not_weaklyHolomorphic_of_shadow_ne_zero`
  — row 9.3.4: mock modular forms with any quasi-period exponents `m_n = (n + 1 - θ)/h` at `∞`, and
  the remark of TeX line 24839 (`shadow ≠ 0 ↔ ¬ WeaklyHolomorphicForm`).
* `periodStar_dilate`, `unaryTheta_phi_no_shift`, `dilated_completion_mem_harmonic_full` — row
  9.2.14: `f⁻` is the absolutely convergent period integral `SeventeenFunctions.periodStar g_L` of the
  weight-`3/2` cusp form `g_L(τ) = √L g_M(L τ)`, an explicit finite linear combination of unary
  theta functions without translation.

## Numbered statements
None; this file adds stronger counterparts of rows 9.2.12, 9.2.14, 9.3.3, 9.3.4, 9.4.4, 9.5.3 and
9.7.1, which are declared elsewhere.
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions (SeventeenFn TwentyFn)

open private g2_main from MockTheta.HarmonicMaass.Core
open private bf_exists_cosetReps bf_exists_cuspReps bf_exists_width bf_qper bf_qper_shift
  bf_slash_one bf_slash_smooth mob_mul mob_mem jAut_ne_zero from MockTheta.HarmonicMaass.Pairing
open private hf_norm_slashFactor hf_quasiPeriodic hk_slashR_diff hf_coeff_eq_P
  from MockTheta.HarmonicMaass.Harmonic
open private harm_mem from MockTheta.HarmonicMaass.R3Full
open private DC.dc_completion_eq from MockTheta.HarmonicMaass.DilatedCompletionsR3

/-! ### 1. Row 9.7.1: Clean abstract (R3) dropping unused `hM` -/

/-- Clean counterpart of `R3_all_seventeen` (row `9.7.1`, `p8:thm:gor2`): drops the unused
holomorphy hypothesis `hM` on `M` and bundles `R3ConclusionFull M γ cM 1` together with the
non-radial-boundedness conclusion for all four constant variants. -/
theorem R3_abstract_clean {M : ℂ → ℂ} (γ : ℝ) (cM : ℂ)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hP1 : F ∈ harmonicSpace (1 / 2) Γ v)
    (hP2 : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0)
    (hP3 : ∀ r : ℚ,
      RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (M (ee τ) - cM)) r) :
    R3ConclusionFull M γ cM 1 ∧
    ∀ {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ},
      WeaklyHolomorphicForm lam Γ' vg g → ∀ c : ℝ,
        (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
          (fun τ ↦ ee ((γ : ℂ) * τ) * (M (ee τ) - cM) - g τ) r) ∧
        (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
          (fun τ ↦ M (ee τ) - ee ((c : ℂ) * τ) * g τ) r) ∧
        (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
          (fun τ ↦ ee ((γ : ℂ) * τ) * M (ee τ) - g τ) r) ∧
        (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
          (fun τ ↦ (M (ee τ) - cM) - ee ((c : ℂ) * τ) * g τ) r) := by
  have hfull : R3ConclusionFull M γ cM 1 := by
    intro lam Γ' vg g hg c a b hab
    have h := g2_main γ cM hΓ hP1 hP2 hP3 hg c hab
    simpa only [Nat.cast_one, one_mul, pow_one] using h
  refine ⟨hfull, fun hg c ↦ ?_⟩
  simpa only [Nat.cast_one, one_mul, pow_one] using hfull.not_bounded hg c

/-! ### 2. Row 9.2.12: Quasi-period existence/uniqueness, `F⁻ = O(e^{-ε v})`, unconditional Fourier -/

private lemma ee_eq_ee_of_Ico {θ₁ θ₂ : ℝ} (h10 : 0 ≤ θ₁) (h11 : θ₁ < 1)
    (h20 : 0 ≤ θ₂) (h21 : θ₂ < 1) (he : ee (θ₁ : ℂ) = ee (θ₂ : ℂ)) : θ₁ = θ₂ := by
  have h1 : cexp (2 * π * I * ((θ₁ - θ₂ : ℝ) : ℂ)) = 1 := by
    unfold ee at he
    have hne : cexp (2 * π * I * (θ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [show 2 * π * I * ((θ₁ - θ₂ : ℝ) : ℂ) =
        2 * π * I * (θ₁ : ℂ) - 2 * π * I * (θ₂ : ℂ) by push_cast; ring,
      Complex.exp_sub, he, div_self hne]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hdiffC : ((θ₁ - θ₂ : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    rw [hk]; ring
  have hdiff : θ₁ - θ₂ = (k : ℝ) := by exact_mod_cast hdiffC
  have hk0 : k = 0 := by
    have hgt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hlt : (k : ℝ) < 1 := by linarith
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast hgt
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast hlt
    omega
  subst hk0
  simp at hdiff
  linarith

private lemma slashR_ne_zero_of_ne_zero {w : ℝ} {f : ℂ → ℂ} (A : SL(2, ℤ))
    (hf : ∃ τ ∈ uhp, f τ ≠ 0) : ∃ τ ∈ uhp, slashR w f A τ ≠ 0 := by
  obtain ⟨τ₀, hτ₀, hne⟩ := hf
  have hmob_mem : mob A⁻¹ τ₀ ∈ uhp := mob_mem A⁻¹ hτ₀
  refine ⟨mob A⁻¹ τ₀, hmob_mem, ?_⟩
  unfold slashR
  have hmob_cancel : mob A (mob A⁻¹ τ₀) = τ₀ := by
    rw [← (mob_mul A A⁻¹ hτ₀).1, mul_inv_cancel]
    simp [mob, jAut]
  rw [hmob_cancel]
  exact mul_ne_zero (by
    rw [Complex.cpow_def_of_ne_zero (jAut_ne_zero A hmob_mem)]
    exact Complex.exp_ne_zero _) hne

/-- Existence of the cusp width `h` (`IsCuspWidth Γ A h`, hence `h ≥ 1`) and quasi-period
parameter `θ ∈ [0, 1)` at any cusp `A∞` for a weight-`w` form on a finite-index subgroup `Γ`
with unitary multiplier, together with uniqueness of `θ ∈ [0, 1)` when `f ≠ 0`. -/
theorem exists_quasiPeriod_of_finiteIndex {w : ℝ} {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ} (hf : HasWeightMultiplier w Γ lam f) (A : SL(2, ℤ)) :
    ∃ (h : ℕ) (θ : ℝ), IsCuspWidth Γ A h ∧ 0 < (h : ℝ) ∧ 0 ≤ θ ∧ θ < 1 ∧
      QuasiPeriodic (slashR w f A) h θ ∧
      ((∃ τ ∈ uhp, f τ ≠ 0) → ∀ θ' : ℝ, 0 ≤ θ' → θ' < 1 →
        QuasiPeriodic (slashR w f A) h θ' → θ' = θ) := by
  obtain ⟨h, hh⟩ := bf_exists_width hΓ A
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1.1
  have hdual : ∀ γ ∈ Γ, conj (lam γ) * lam γ = 1 := fun γ hγ ↦ by
    rw [Complex.conj_mul', (hf γ hγ).1]; simp
  have hzero : HasWeightMultiplier (2 - w) Γ (fun γ ↦ conj (lam γ)) (fun _ ↦ 0) := by
    intro γ hγ
    refine ⟨by rw [Complex.norm_conj]; exact (hf γ hγ).1, fun τ _ ↦ ?_⟩
    simp [slashR]
  have hf' : HasWeightMultiplier (2 - (2 - w)) Γ lam f := by
    rwa [sub_sub_cancel]
  obtain ⟨θ₀, hqp0, -⟩ := bf_qper hdual hzero hf' hh.1.2
  rw [sub_sub_cancel] at hqp0
  refine ⟨h, Int.fract θ₀, hh, hhpos, Int.fract_nonneg θ₀, Int.fract_lt_one θ₀,
    bf_qper_shift hqp0, ?_⟩
  intro hne θ' hθ'0 hθ'1 hqp'
  obtain ⟨τ, hτ, hFne⟩ := slashR_ne_zero_of_ne_zero (w := w) A hne
  have h1 := hqp' τ hτ
  have h2 := bf_qper_shift hqp0 τ hτ
  have hee : ee (θ' : ℂ) = ee ((Int.fract θ₀ : ℝ) : ℂ) :=
    mul_right_cancel₀ hFne (h1.symm.trans h2)
  exact ee_eq_ee_of_Ico hθ'0 hθ'1 (Int.fract_nonneg θ₀) (Int.fract_lt_one θ₀) hee

/-- Immediate corollary of row `9.2.12(b)` (`p8:prop:fourier`, TeX line 24698):
a bound `‖Fm τ‖ ≤ C v^{max(0, -κ)} e^{-2π m₀ v}` for `v ≥ 1` implies `Fm = O(e^{-ε v})`
uniformly in `u` for every `ε < 2π m₀`. -/
theorem fourier_nonhol_exp_decay {Fm : ℂ → ℂ} {κ m₀ : ℝ}
    (hbd : ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
      ‖Fm τ‖ ≤ C * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * m₀ * τ.im))
    {ε : ℝ} (hε : ε < 2 * π * m₀) :
    ∃ C' : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖Fm τ‖ ≤ C' * Real.exp (-ε * τ.im) := by
  obtain ⟨C, hC⟩ := hbd
  set δ : ℝ := 2 * π * m₀ - ε
  have hδ : 0 < δ := by linarith
  set N : ℕ := Nat.ceil (max 0 (-κ))
  have hpN : max 0 (-κ) ≤ (N : ℝ) := Nat.le_ceil _
  set K : ℝ := (N.factorial : ℝ) / δ ^ N
  have hK : 0 ≤ K := by positivity
  refine ⟨max C 0 * K, fun τ hτ ↦ ?_⟩
  have hv0 : 0 < τ.im := by linarith
  have hpow_le : τ.im ^ (max 0 (-κ)) ≤ τ.im ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hτ hpN
  have hfact : (δ * τ.im) ^ N / (N.factorial : ℝ) ≤ Real.exp (δ * τ.im) :=
    Real.pow_div_factorial_le_exp (δ * τ.im) (by positivity) N
  have hpoly : τ.im ^ N * Real.exp (-(δ * τ.im)) ≤ K := by
    have h1 : τ.im ^ N ≤ K * Real.exp (δ * τ.im) := by
      rw [mul_pow] at hfact
      have hNf : (0 : ℝ) < (N.factorial : ℝ) := by positivity
      have hδN : (0 : ℝ) < δ ^ N := by positivity
      rw [div_le_iff₀ hNf] at hfact
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ hδN]
      linarith
    calc τ.im ^ N * Real.exp (-(δ * τ.im))
        ≤ (K * Real.exp (δ * τ.im)) * Real.exp (-(δ * τ.im)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_split : Real.exp (-2 * π * m₀ * τ.im) =
      Real.exp (-(δ * τ.im)) * Real.exp (-ε * τ.im) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
  calc ‖Fm τ‖
      ≤ C * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * m₀ * τ.im) := hC τ hτ
    _ ≤ max C 0 * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * m₀ * τ.im) := by
        gcongr; exact le_max_left C 0
    _ ≤ max C 0 * τ.im ^ N * Real.exp (-2 * π * m₀ * τ.im) := by
        gcongr
    _ = max C 0 * (τ.im ^ N * Real.exp (-(δ * τ.im))) * Real.exp (-ε * τ.im) := by
        rw [hexp_split]; ring
    _ ≤ max C 0 * K * Real.exp (-ε * τ.im) := by
        gcongr

/-- **Unconditional Proposition 9.2.12** (`p8:prop:fourier`): derives the cusp width `h` and
quasi-period `θ ∈ [0, 1)` (unique if `f ≠ 0`) directly from `Γ.FiniteIndex`, and includes the
uniform exponential decay corollary `F⁻ = O(e^{-ε v})` for every `ε < 2π m₀`. -/
theorem HarmonicMaassForm.fourier_unconditional {k2 : ℤ} (hk : k2 ≤ 4) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lam : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace ((k2 : ℝ) / 2) Γ lam) (A : SL(2, ℤ)) :
    let κ : ℝ := (k2 : ℝ) / 2
    let F : ℂ → ℂ := slashR κ f A
    ∃ (h : ℕ) (θ : ℝ), IsCuspWidth Γ A h ∧ 0 < (h : ℝ) ∧ 0 ≤ θ ∧ θ < 1 ∧
      QuasiPeriodic F h θ ∧
      ((∃ τ ∈ uhp, f τ ≠ 0) → ∀ θ' : ℝ, 0 ≤ θ' → θ' < 1 → QuasiPeriodic F h θ' → θ' = θ) ∧
      let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / (h : ℝ)
      let ν : ℤ → ℝ := fun n ↦ ((n : ℝ) + θ) / (h : ℝ)
      -- (a)
      (DifferentiableOn ℂ (xiOperator κ f) uhp ∧
        HasWeightMultiplier (2 - κ) Γ (fun γ ↦ conj (lam γ)) (xiOperator κ f) ∧
        (∀ τ ∈ uhp, slashR (2 - κ) (xiOperator κ f) A τ = xiOperator κ F τ) ∧
        xiOperator κ f ∈ cuspForms (2 - κ) Γ (fun γ ↦ conj (lam γ))) ∧
      ∃ b : ℕ → ℂ,
        (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ b n * ee ((m n : ℂ) * τ)) (xiOperator κ F τ)) ∧
        let Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ,
          -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
            (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)
        -- (b) + exponential decay corollary for all `ε < 2π m₀`
        ((∀ τ ∈ uhp, Summable (fun n : ℕ ↦ ‖-(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
            (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)‖)) ∧
          TendstoLocallyUniformlyOn
            (fun (s : Finset ℕ) (τ : ℂ) ↦ ∑ n ∈ s, -(conj (b n)) * ((4 * π * m n) ^ (κ - 1) : ℝ) *
              (incGamma (1 - κ) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) Fm atTop uhp ∧
          QuasiPeriodic Fm h θ ∧
          (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
            ‖Fm τ‖ ≤ C * τ.im ^ (max 0 (-κ)) * Real.exp (-2 * π * ((1 - θ) / (h : ℝ)) * τ.im)) ∧
          (∀ ε : ℝ, ε < 2 * π * ((1 - θ) / (h : ℝ)) →
            ∃ C' : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖Fm τ‖ ≤ C' * Real.exp (-ε * τ.im))) ∧
        -- (c)
        (DifferentiableOn ℂ (fun τ ↦ F τ - Fm τ) uhp ∧
          QuasiPeriodic (fun τ ↦ F τ - Fm τ) h θ ∧
          ∀ P : FinExpSum, CuspCondAt κ f A P → ∀ n : ℤ, ν n ≤ 0 →
            qperCoeff (fun τ ↦ F τ - Fm τ) h (ν n) 1 = P.c (ν n)) := by
  intro κ F
  obtain ⟨h, θ, hh, hhpos, hθ0, hθ1, hper, huniq⟩ :=
    exists_quasiPeriod_of_finiteIndex hΓ hf.2.1 A
  obtain ⟨ha, b, hbexp, ⟨hsum, hloc, hFmper, hbd⟩, hc⟩ :=
    HarmonicMaassForm.fourier hk hΓ hf A hhpos hθ0 hθ1 hper
  exact ⟨h, θ, hh, hhpos, hθ0, hθ1, hper, huniq, ha, b, hbexp,
    ⟨hsum, hloc, hFmper, hbd, fun _ hε ↦ fourier_nonhol_exp_decay hbd hε⟩, hc⟩

/-! ### 3. Row 9.5.3: Unconditional radial boundedness of the non-holomorphic part -/

/-- **Unconditional Lemma 9.5.3** (`p8:lem:Fminusradial`): derives the cusp width `h` and
quasi-period `θ ∈ [0, 1)` at `∞` directly from `Γ.FiniteIndex`, then proves the integral formula
for `F⁻`, equality with the `incGamma` series of row `9.2.12(b)`, and radial boundedness at every
rational `r ∈ ℚ`. -/
theorem nonholomorphic_part_radially_bounded_unconditional {k2 : ℤ} (hk : k2 ≤ 1)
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
      (∀ r : ℚ, RadiallyBoundedAt Fm r) := by
  intro κ S Fm
  obtain ⟨h, θ, hh, hhpos, hθ0, hθ1, hper, huniq⟩ :=
    exists_quasiPeriod_of_finiteIndex hΓ hF.2.1 1
  rw [bf_slash_one] at hper
  have huniq' : (∃ τ ∈ uhp, F τ ≠ 0) → ∀ θ' : ℝ, 0 ≤ θ' → θ' < 1 →
      QuasiPeriodic F h θ' → θ' = θ := by
    intro hne θ' h0 h1 hp
    exact huniq hne θ' h0 h1 (by rwa [bf_slash_one])
  obtain ⟨hint, hb, hrad⟩ := nonholomorphic_part_radially_bounded hk hΓ hF hhpos hθ0 hθ1 hper
  exact ⟨h, θ, hh, hhpos, hθ0, hθ1, hper, huniq', hint, hb, hrad⟩

/-! ### 4. Row 9.3.3: Standalone inclusion `M^! ⊆ H`, unconditional `ker ξ = M^!`, bundled shadow -/

/-- **Standalone inclusion `M^!_w(Γ, v) ⊆ H_w(Γ, v)`** (`p8:rem:whinhk`, `p8:prop:xishadow`):
every weakly holomorphic form of real weight `w` on `Γ` with unitary multiplier `v` lies in
`harmonicSpace w Γ v`. -/
theorem weaklyHolomorphicForm_mem_harmonicSpace {w : ℝ} {Γ : Subgroup SL(2, ℤ)}
    {v : SL(2, ℤ) → ℂ} {f : ℂ → ℂ} (hf : WeaklyHolomorphicForm w Γ v f) :
    f ∈ harmonicSpace w Γ v := by
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  have hfd : DifferentiableOn ℂ f uhp := hf.2.1
  have hwm : HasWeightMultiplier w Γ v f := hf.2.2.1
  have hcdC : ContDiffOn ℂ ∞ f uhp := hfd.contDiffOn huhp
  have hcdR : ContDiffOn ℝ ∞ f uhp := hcdC.restrict_scalars ℝ
  have hxi0 : ∀ τ ∈ uhp, xiOperator w f τ = 0 := fun τ hτ ↦ by
    unfold xiOperator
    rw [LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hfd.differentiableAt (huhp.mem_nhds hτ))]
    simp
  have hΔ : ∀ τ ∈ uhp, hyperbolicLaplacian w f τ = 0 := by
    have hxi_hol : DifferentiableOn ℂ (xiOperator w f) uhp :=
      (differentiableOn_const 0).congr hxi0
    exact (hyperbolicLaplacian_factor w (hcdR.of_le (by simp))).2.2 hxi_hol
  have hcusp : ∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt w f A P := fun A ↦ by
    obtain ⟨-, -, P, -, -, -, hP⟩ := weaklyHolomorphic_cusp_expansion hf A
    exact ⟨P, hP⟩
  exact ⟨hcdR, hwm, hΔ, hcusp⟩

/-- **Standalone inclusion `M^!_{2-k}(Γ, v) ⊆ H_{2-k}(Γ, χ)`** (`p8:rem:whinhk`, `p8:prop:xishadow`)
for the slash of row `9.2.3`. -/
theorem weaklyHolomorphicForm_mem_HarmonicMaassForm {k2 : ℤ} {Γ : Subgroup SL(2, ℤ)}
    {χ : ℤ → ℂ} {f : ℂ → ℂ}
    (hf : WeaklyHolomorphicForm (2 - (k2 : ℝ) / 2) Γ
      (fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ) f) :
    f ∈ HarmonicMaassForm (4 - k2) Γ χ := by
  have hmem := weaklyHolomorphicForm_mem_harmonicSpace hf
  have hκ : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - (k2 : ℝ) / 2 := by push_cast; ring
  obtain ⟨hcd, hwm, hΔ, hcusp⟩ := hmem
  refine ⟨hcd, ?_, hκ ▸ hΔ, hκ ▸ hcusp⟩
  intro γ hγ τ hτ
  have hsf : slashFactor (4 - k2) γ ≠ 0 := fun h0 ↦ by
    have := hf_norm_slashFactor (4 - k2) γ
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h1 := (hwm γ hγ).2 τ hτ
  dsimp only at h1
  have hslash : slash (4 - k2) f γ τ =
      slashFactor (4 - k2) γ * slashR (2 - (k2 : ℝ) / 2) f γ τ := by
    unfold slash slashR; congr 3; push_cast; ring
  rw [hslash, h1, ← mul_assoc, mul_div_cancel₀ _ hsf]

/-- Unconditional kernel equality `ker(ξ_w : H_w(Γ, v) → ...) = M^!_w(Γ, v)` on any finite-index
subgroup `Γ` for any real weight `w` and unitary multiplier `v`. -/
theorem ker_xi_harmonicSpace_eq {w : ℝ} {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    (v : SL(2, ℤ) → ℂ) :
    {f | f ∈ harmonicSpace w Γ v ∧ ∀ τ ∈ uhp, xiOperator w f τ = 0} =
      {f | WeaklyHolomorphicForm w Γ v f} := by
  have huhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im
  ext f
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hfs, hwm, -, hcusp⟩, h0⟩
    have hfd : DifferentiableOn ℂ f uhp := by
      refine LerchSums.differentiableOn_of_wirtingerUBar_eq_zero huhp
        (hfs.differentiableOn (by simp)) fun τ hτ ↦ ?_
      have h1 := h0 τ hτ
      unfold xiOperator at h1
      have hv : (0 : ℝ) < τ.im := hτ
      have hne : (2 * I * ((τ.im ^ w : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
          (by exact_mod_cast (Real.rpow_pos_of_pos hv _).ne')
      have := (mul_eq_zero.1 h1).resolve_left hne
      simpa using this
    refine ⟨hΓ, hfd, hwm, fun A ↦ ?_⟩
    obtain ⟨h, θ, hh, hqp⟩ := hf_quasiPeriodic hΓ hwm A
    obtain ⟨P, C, ε, y₀, hε, -, hPb⟩ := hcusp A
    have hFd := hk_slashR_diff (w := w) hfd A
    have hlat := (singularPart_unique_exponents.2 hh hFd.continuousOn hqp).2 P hε
      (fun τ hτ ↦ hPb τ hτ)
    refine ⟨h, θ, hh, hqp, ?_⟩
    have hinj : Function.Injective (fun n : ℤ ↦ ((n : ℝ) + θ) / h) := fun a c hac ↦ by
      have : (a : ℝ) = c := by
        simp only at hac
        field_simp at hac; linarith
      exact_mod_cast this
    refine ((P.exps.finite_toSet).preimage hinj.injOn).subset fun n hn ↦ ?_
    obtain ⟨hneg, hne⟩ := hn
    have heq := hf_coeff_eq_P hFd hh hqp P hlat hε (fun τ hτ ↦ hPb τ hτ) n hneg.le
    rw [heq] at hne
    show ((n : ℝ) + θ) / h ∈ P.exps
    by_contra hmem
    exact hne (by simp [FinExpSum.c, hmem])
  · intro hf
    refine ⟨weaklyHolomorphicForm_mem_harmonicSpace hf, fun τ hτ ↦ ?_⟩
    unfold xiOperator
    rw [LerchSums.wirtingerUBar_eq_zero_of_differentiableAt
      (hf.2.1.differentiableAt (huhp.mem_nhds hτ))]
    simp

/-- **Complete Proposition 9.3.3** (`p8:prop:xishadow`): bundles `xi_of_harmonic_summable`
(explicit `Summable` for `f⁻`, no unused `hN4`, sharp `0 ≤ k2`) with the standalone inclusion
`M^!_{2-k} ⊆ H_{2-k}` and unconditional set equality `ker(ξ_{2-k}) = M^!_{2-k}`. -/
theorem xi_of_harmonic_complete {k2 : ℤ} (hk : 0 ≤ k2) {N : ℕ} (hN : 0 < N)
    {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {χ : ℤ → ℂ} (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) :
    let k : ℝ := (k2 : ℝ) / 2
    let v : SL(2, ℤ) → ℂ := fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ
    (∀ f, WeaklyHolomorphicForm (2 - k) Γ v f → f ∈ HarmonicMaassForm (4 - k2) Γ χ) ∧
    ({f | f ∈ HarmonicMaassForm (4 - k2) Γ χ ∧ ∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0} =
      {f | WeaklyHolomorphicForm (2 - k) Γ v f}) ∧
    (∀ f ∈ HarmonicMaassForm (4 - k2) Γ χ,
      ∃ cm : ℕ → ℂ,
        (∀ τ ∈ uhp, Summable (fun n : ℕ ↦ cm n *
          (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))) ∧
        DifferentiableOn ℂ (fun τ ↦ f τ - ∑' n : ℕ, cm n *
          (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) uhp ∧
        (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ -((4 * π) ^ (k - 1) : ℝ) * conj (cm n) *
            ((((n : ℝ) + 1) ^ (k - 1) : ℝ) : ℂ) * ee (((n : ℂ) + 1) * τ))
          (xiOperator (2 - k) f τ)) ∧
        xiOperator (2 - k) f ∈ cuspForms k Γ (fun γ ↦ conj (v γ)) ∧
        ((∀ τ ∈ uhp, xiOperator (2 - k) f τ = 0) ↔ WeaklyHolomorphicForm (2 - k) Γ v f)) := by
  intro k v
  refine ⟨fun f hf ↦ weaklyHolomorphicForm_mem_HarmonicMaassForm hf, ?_,
    fun f hf ↦ xi_of_harmonic_summable hk hN hΓ hχ hf⟩
  ext f
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hf, h0⟩
    exact (xi_of_harmonic_summable hk hN hΓ hχ hf).choose_spec.2.2.2.2.1 h0
  · intro hf
    have hmem := weaklyHolomorphicForm_mem_HarmonicMaassForm hf
    exact ⟨hmem, (xi_of_harmonic_summable hk hN hΓ hχ hmem).choose_spec.2.2.2.2.2 hf⟩

/-! ### 5. Row 9.4.4: Positivity of `h_α / m` and existential Bruinier–Funke formula -/

/-- Concluding positivity remark of Proposition `9.4.4` (`p8:prop:bfcoeff`, TeX line 24938):
every weight `h_α / m` in the Bruinier–Funke coefficient formula is strictly positive. -/
theorem cuspWeight_pos {Γ : Subgroup SL(2, ℤ)} {A : SL(2, ℤ)} {w : ℕ} (hw : IsCuspWidth Γ A w)
    {m : ℕ} {γs : Fin m → SL(2, ℤ)} (hγs : IsCosetReps Γ γs) :
    0 < (w : ℝ) / (m : ℝ) := by
  have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw.1.1
  obtain ⟨j, -, -⟩ := hγs 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast j.pos
  exact div_pos hwpos hmpos

/-- **Existential Proposition 9.4.4** (`p8:prop:bfcoeff`): constructs the coset representatives
`γs`, cusp representatives `As`, cusp widths `h`, singular parts `P`, and holomorphic parts `F⁺_i`
from `Γ.FiniteIndex`, proves strict positivity `0 < (h i : ℝ) / (m : ℝ)` of every weight,
equates `(P i).coeff ν` with `c⁺_{f, i}(ν) = qperCoeff (F⁺_i) (h i) ν 1` via row `9.2.12(c)`,
and states the Bruinier–Funke coefficient formula directly in terms of `c⁺_{f, i}(ν)`. -/
theorem bruinierFunke_coeff_exists {k2 : ℤ} (hk : 3 ≤ k2) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {lamg lamf : SL(2, ℤ) → ℂ} (hdual : ∀ γ ∈ Γ, lamg γ * lamf γ = 1)
    {g f : ℂ → ℂ} (hg : g ∈ holoForms ((k2 : ℝ) / 2) Γ lamg)
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ lamf) :
    let k : ℝ := (k2 : ℝ) / 2
    ∃ (m : ℕ) (γs : Fin m → SL(2, ℤ)) (s : ℕ) (As : Fin s → SL(2, ℤ))
      (h : Fin s → ℕ) (θ : Fin s → ℝ) (P : Fin s → FinExpSum) (Fp : Fin s → ℂ → ℂ),
      IsCosetReps Γ γs ∧ IsCuspReps Γ As ∧
      (∀ i, IsCuspWidth Γ (As i) (h i)) ∧
      (∀ i, 0 < (h i : ℝ) / (m : ℝ)) ∧
      (∀ i, 0 ≤ θ i ∧ θ i < 1 ∧ QuasiPeriodic (slashR (2 - k) f (As i)) (h i) (θ i)) ∧
      (∀ i, CuspCondAt (2 - k) f (As i) (P i)) ∧
      (∀ i, DifferentiableOn ℂ (Fp i) uhp ∧ QuasiPeriodic (Fp i) (h i) (θ i)) ∧
      (∀ i, ∀ ν ∈ (P i).exps, qperCoeff (Fp i) (h i) ν 1 = (P i).coeff ν) ∧
      (∀ i, ∀ n : ℤ, ((n : ℝ) + θ i) / (h i : ℝ) ≤ 0 →
        qperCoeff (Fp i) (h i) (((n : ℝ) + θ i) / (h i : ℝ)) 1 =
          (P i).c (((n : ℝ) + θ i) / (h i : ℝ))) ∧
      (∀ j, IntegrableOn (peterssonIntegrand k g (xiOperator (2 - k) f) (γs j)) fdSet) ∧
      bruinierFunkePairing k γs g f =
        ((1 / m : ℝ) : ℂ) * ∑ i, (h i : ℂ) * ∑ ν ∈ (P i).exps,
          qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * qperCoeff (Fp i) (h i) ν 1 ∧
      bruinierFunkePairing k γs g f =
        ∑ i, (((h i : ℝ) / (m : ℝ) : ℝ) : ℂ) * ∑ ν ∈ (P i).exps,
          qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * qperCoeff (Fp i) (h i) ν 1 := by
  classical
  intro k
  obtain ⟨m, γs, hγs⟩ := bf_exists_cosetReps hΓ
  obtain ⟨s, As, hAs⟩ := bf_exists_cuspReps hΓ
  have hκ : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - k := by simp only [k]; push_cast; ring
  have hf4 : f ∈ harmonicSpace (((4 - k2 : ℤ) : ℝ) / 2) Γ lamf := hκ.symm ▸ hf
  -- For each cusp `i`, build `(h i, θ i, P i, Fp i)` where `P i` has only nonzero coefficients.
  have hcusp_data : ∀ i : Fin s,
      ∃ (hi : ℕ) (θi : ℝ) (Pi : FinExpSum) (Fpi : ℂ → ℂ),
        IsCuspWidth Γ (As i) hi ∧ 0 ≤ θi ∧ θi < 1 ∧
        QuasiPeriodic (slashR (2 - k) f (As i)) hi θi ∧
        CuspCondAt (2 - k) f (As i) Pi ∧
        DifferentiableOn ℂ Fpi uhp ∧ QuasiPeriodic Fpi hi θi ∧
        (∀ ν ∈ Pi.exps, qperCoeff Fpi hi ν 1 = Pi.coeff ν) ∧
        (∀ n : ℤ, ((n : ℝ) + θi) / (hi : ℝ) ≤ 0 →
          qperCoeff Fpi hi (((n : ℝ) + θi) / (hi : ℝ)) 1 =
            Pi.c (((n : ℝ) + θi) / (hi : ℝ))) := by
    intro i
    obtain ⟨hi, θi, hhi, hhipos, hθ0, hθ1, hper, -, -, b, -, -, hFd, hFper, hcoeff⟩ :=
      HarmonicMaassForm.fourier_unconditional (k2 := 4 - k2) (by omega) hΓ hf4 (As i)
    simp only [hκ] at hper hFd hFper hcoeff
    set Fpi : ℂ → ℂ := fun τ ↦ slashR (2 - k) f (As i) τ -
      ∑' n : ℕ, -(conj (b n)) * ((4 * π * (((n : ℝ) + 1 - θi) / (hi : ℝ))) ^ ((2 - k) - 1) : ℝ) *
        (incGamma (1 - (2 - k)) (4 * π * (((n : ℝ) + 1 - θi) / (hi : ℝ)) * τ.im) : ℂ) *
        ee (-((((n : ℝ) + 1 - θi) / (hi : ℝ) : ℝ) : ℂ) * τ)
    obtain ⟨P0, hP0⟩ := hf.2.2.2 (As i)
    -- Prune zero-coefficient exponents from `P0` so every `ν ∈ Pi.exps` lies in `h⁻¹(ℤ + θ)`.
    let Pi : FinExpSum :=
      { exps := P0.exps.filter (fun ν ↦ P0.coeff ν ≠ 0)
        coeff := P0.coeff
        exps_nonpos := fun ν hν ↦ P0.exps_nonpos ν (Finset.mem_of_mem_filter ν hν) }
    have hPeval : ∀ τ, Pi.eval τ = P0.eval τ := fun τ ↦ by
      unfold FinExpSum.eval
      dsimp only [Pi]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ν hν hnot ↦ ?_
      have h0 : P0.coeff ν = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨hν, hne⟩)
      rw [h0, zero_mul]
    have hPi : CuspCondAt (2 - k) f (As i) Pi := by
      obtain ⟨C, ε, y₀, hε, hy₀, hbd⟩ := hP0
      refine ⟨C, ε, y₀, hε, hy₀, fun τ hτ ↦ ?_⟩
      rw [hPeval τ]; exact hbd τ hτ
    have hPi_coeff : ∀ n : ℤ, ((n : ℝ) + θi) / (hi : ℝ) ≤ 0 →
        qperCoeff Fpi hi (((n : ℝ) + θi) / (hi : ℝ)) 1 =
          Pi.c (((n : ℝ) + θi) / (hi : ℝ)) := by
      intro n hn
      exact hcoeff Pi hPi n hn
    have hFc : ContinuousOn (slashR (2 - k) f (As i)) uhp :=
      (bf_slash_smooth hf.1 (As i)).continuousOn
    have hPi' := hPi
    obtain ⟨C, ε, y₀, hε, -, hR⟩ := hPi'
    have hlat := (singularPart_unique_exponents.2 hhipos hFc hper).2 Pi hε hR
    refine ⟨hi, θi, Pi, Fpi, hhi, hθ0, hθ1, hper, hPi, hFd, hFper, ?_, hPi_coeff⟩
    intro ν hν
    have hne : Pi.coeff ν ≠ 0 := (Finset.mem_filter.1 hν).2
    obtain ⟨n, hn⟩ := hlat ν hν hne
    have hνle : ν ≤ 0 := Pi.exps_nonpos ν hν
    rw [hn] at hνle ⊢
    rw [hPi_coeff n hνle]
    simp [FinExpSum.c, ← hn, hν]
  choose h θ P Fp hh hθ0 hθ1 hper hP hFd hFper hcoeff_exps hcoeff_all using hcusp_data
  obtain ⟨hint, hbf⟩ := bruinierFunke_coeff hk hΓ hdual hg hf hAs hh hγs hP
  have hsum_eq : ∀ i, ∑ ν ∈ (P i).exps,
      qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * (P i).coeff ν =
      ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * qperCoeff (Fp i) (h i) ν 1 := fun i ↦
    Finset.sum_congr rfl fun ν hν ↦ by rw [hcoeff_exps i ν hν]
  have hbf' : bruinierFunkePairing k γs g f =
      ((1 / m : ℝ) : ℂ) * ∑ i, (h i : ℂ) * ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * qperCoeff (Fp i) (h i) ν 1 := by
    rw [hbf]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_eq i]
  have hbf'' : bruinierFunkePairing k γs g f =
      ∑ i, (((h i : ℝ) / (m : ℝ) : ℝ) : ℂ) * ∑ ν ∈ (P i).exps,
        qperCoeff (slashR k g (As i)) (h i) (-ν) 1 * qperCoeff (Fp i) (h i) ν 1 := by
    rw [hbf', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  exact ⟨m, γs, s, As, h, θ, P, Fp, hγs, hAs, hh, fun i ↦ cuspWeight_pos (hh i) hγs,
    fun i ↦ ⟨hθ0 i, hθ1 i, hper i⟩, hP, fun i ↦ ⟨hFd i, hFper i⟩, hcoeff_exps, hcoeff_all,
    hint, hbf', hbf''⟩

/-! ### 6. Row 9.3.4: General `IsMockModularGeneral` and non-triviality remark -/

/-- General mock modular form definition (`p8:def:shadow`, row `9.3.4`) allowing arbitrary
quasi-period parameters `(h > 0, θ ∈ [0, 1))` at `∞` (exponents `m_n = (n + 1 - θ) / h` rather
than hardcoded `-(n + 1)`) on any subgroup `Γ` with unitary multiplier `v`. -/
def IsMockModularGeneral (k2 : ℤ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
    (g S : ℂ → ℂ) : Prop :=
  let k : ℝ := (k2 : ℝ) / 2
  ∃ f ∈ harmonicSpace (2 - k) Γ v,
    (∀ τ ∈ uhp, shadow k f τ = S τ) ∧
    DifferentiableOn ℂ g uhp ∧
    ∃ (h θ : ℝ) (cm : ℕ → ℂ), 0 < h ∧ 0 ≤ θ ∧ θ < 1 ∧
      QuasiPeriodic f h θ ∧
      QuasiPeriodic g h θ ∧
      ∀ τ ∈ uhp,
        let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / h
        HasSum (fun n : ℕ ↦ cm n *
          (incGamma (k - 1) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)) (f τ - g τ)

/-- `IsMockModular` (row `9.3.4`, on `Γ₀(N)` or `Γ₁(N)`) is the `h = 1, θ = 0` special case of
`IsMockModularGeneral`. -/
theorem IsMockModular.toGeneral {k2 : ℤ} {N : ℕ}
    {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {χ : ℤ → ℂ} (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) {g S : ℂ → ℂ}
    (h : IsMockModular k2 Γ χ g S) :
    IsMockModularGeneral k2 Γ (fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ) g S := by
  obtain ⟨f, hf, hsh, hgd, cm, hsum⟩ := h
  set k : ℝ := (k2 : ℝ) / 2
  set v : SL(2, ℤ) → ℂ := fun γ ↦ χ (γ 1 1) / slashFactor (4 - k2) γ
  have hΓ0 : ∀ γ ∈ Γ, (N : ℤ) ∣ γ 1 0 := by
    rcases hΓ with rfl | rfl
    · intro γ hγ; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    · intro γ hγ; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        ((CongruenceSubgroup.Gamma1_mem N γ).1 hγ).2.2
  have hTmem : ModularGroup.T ∈ Γ := by
    rcases hΓ with rfl | rfl
    · rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]
    · rw [CongruenceSubgroup.Gamma1_mem]; simp [ModularGroup.T]
  have hκ : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - k := by simp only [k]; push_cast; ring
  obtain ⟨hfs, hfsl, hΔ, hcusp⟩ := hf
  have hslash : ∀ γ τ, slash (4 - k2) f γ τ = slashFactor (4 - k2) γ * slashR (2 - k) f γ τ := by
    intro γ τ; unfold slash slashR; congr 3; simp only [k]; push_cast; ring
  have hsf : ∀ γ, slashFactor (4 - k2) γ ≠ 0 := fun γ h0 ↦ by
    have := hf_norm_slashFactor (4 - k2) γ; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hw : HasWeightMultiplier (2 - k) Γ v f := by
    intro γ hγ
    have hcop : IsCoprime (γ 1 1) (N : ℤ) := by
      obtain ⟨t, ht⟩ := hΓ0 γ hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.2; rw [Matrix.det_fin_two] at this; exact this
      exact ⟨γ 0 0, -(γ 0 1 * t), by rw [ht] at hdet; linear_combination hdet⟩
    refine ⟨?_, fun τ hτ ↦ ?_⟩
    · show ‖χ (γ 1 1) / slashFactor (4 - k2) γ‖ = 1
      rw [norm_div, hf_norm_slashFactor, div_one]; exact hχ _ hcop
    · have := hfsl γ hγ τ hτ
      rw [hslash] at this
      show slashR (2 - k) f γ τ = χ (γ 1 1) / slashFactor (4 - k2) γ * f τ
      field_simp [hsf γ]; linear_combination this
  have hharm : f ∈ harmonicSpace (2 - k) Γ v := ⟨hfs, hw, hκ ▸ hΔ, hκ ▸ hcusp⟩
  have hsfT : slashFactor (4 - k2) ModularGroup.T = 1 := by
    unfold slashFactor; split_ifs
    · rfl
    · simp [ModularGroup.T, FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hsf1 : slashFactor (4 - k2) 1 = 1 := by
    unfold slashFactor; split_ifs
    · rfl
    · simp [FifthOrderVector.Theta.extJacobiSym, FifthOrderVector.Theta.epsD]
  have hfT : ∀ τ ∈ uhp, f (τ + 1) = f τ := fun τ hτ ↦ by
    have h1 := hfsl 1 Γ.one_mem τ hτ
    rw [hslash, hsf1, one_mul, bf_slash_one] at h1
    have hT := hfsl ModularGroup.T hTmem τ hτ
    have hl : slashR (2 - k) f ModularGroup.T τ = f (τ + 1) := by
      unfold slashR mob jAut; simp [ModularGroup.T]
    rw [hslash, hsfT, one_mul, hl] at hT
    simpa [ModularGroup.T] using hT.trans h1.symm
  have hper_f : QuasiPeriodic f 1 0 := fun τ hτ ↦ by
    push_cast; rw [hfT τ hτ]; simp [ee]
  have hper_g : QuasiPeriodic g 1 0 := fun τ hτ ↦ by
    have hτ' : 0 < τ.im := hτ
    have hτ1 : τ + 1 ∈ uhp := by show 0 < (τ + 1).im; simpa using hτ'
    have h1 := hsum τ hτ
    have h2 := hsum (τ + 1) hτ1
    have hterm : ∀ n : ℕ,
        cm n * (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * (τ + 1).im) : ℂ) *
          ee (-((n : ℂ) + 1) * (τ + 1)) =
        cm n * (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) *
          ee (-((n : ℂ) + 1) * τ) := fun n ↦ by
      have him : (τ + 1).im = τ.im := by simp
      rw [him]
      congr 1
      unfold ee
      have : 2 * π * I * (-((n : ℂ) + 1) * (τ + 1)) =
          2 * π * I * (-((n : ℂ) + 1) * τ) + (-((n : ℤ) + 1) : ℤ) * (2 * π * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2' : HasSum (fun n : ℕ ↦ cm n * (incGamma (k - 1) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) *
        ee (-((n : ℂ) + 1) * τ)) (f (τ + 1) - g (τ + 1)) := by
      convert h2 using 1; funext n; exact (hterm n).symm
    have heq := h2'.unique h1
    rw [hfT τ hτ] at heq
    have hg1 : g (τ + 1) = g τ := by linear_combination -heq
    push_cast; rw [hg1]; simp [ee]
  refine ⟨f, hharm, hsh, hgd, 1, 0, cm, one_pos, le_rfl, one_pos, hper_f, hper_g, fun τ hτ ↦ ?_⟩
  convert hsum τ hτ using 1
  funext n
  simp only [sub_zero, div_one]
  push_cast; ring

/-- Every harmonic Maass form `f ∈ H_{2-k}(Γ, v)` (`k ≥ 0`, `Γ.FiniteIndex`) produces a mock
modular form `g = f⁺` with shadow `ξ_{2-k} f` in the sense of `IsMockModularGeneral`. -/
theorem harmonicSpace_isMockModularGeneral {k2 : ℤ} (hk : 0 ≤ k2) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ v) :
    ∃ g : ℂ → ℂ, IsMockModularGeneral k2 Γ v g (shadow ((k2 : ℝ) / 2) f) := by
  set k : ℝ := (k2 : ℝ) / 2
  have hκ : ((4 - k2 : ℤ) : ℝ) / 2 = 2 - k := by simp only [k]; push_cast; ring
  have hf4 : f ∈ harmonicSpace (((4 - k2 : ℤ) : ℝ) / 2) Γ v := hκ.symm ▸ hf
  obtain ⟨h, θ, -, hhpos, hθ0, hθ1, hper, -, -, b, -, ⟨hsum, -, -, -, -⟩, hgd, hgp, -⟩ :=
    HarmonicMaassForm.fourier_unconditional (k2 := 4 - k2) (by omega) hΓ hf4 1
  simp only [hκ, bf_slash_one] at hper hsum hgd hgp
  set m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - θ) / (h : ℝ)
  set cm : ℕ → ℂ := fun n ↦ -(conj (b n)) * ((4 * π * m n) ^ ((2 - k) - 1) : ℝ)
  set Fm : ℂ → ℂ := fun τ ↦ ∑' n : ℕ, cm n *
    (incGamma (1 - (2 - k)) (4 * π * m n * τ.im) : ℂ) * ee (-(m n : ℂ) * τ)
  refine ⟨fun τ ↦ f τ - Fm τ, f, hf, fun _ _ ↦ rfl, hgd, (h : ℝ), θ, cm, hhpos, hθ0, hθ1,
    hper, hgp, fun τ hτ ↦ ?_⟩
  have h1 : f τ - (f τ - Fm τ) = Fm τ := by ring
  rw [h1]
  have hs := (hsum τ hτ).of_norm.hasSum
  convert hs using 1
  funext n
  have hr : (1 : ℝ) - (2 - k) = k - 1 := by ring
  rw [hr]

/-- **Non-triviality remark of Definition 9.3.4** (`p8:def:shadow`, TeX line 24839):
for `f ∈ H_{2-k}(Γ, v)` on a finite-index subgroup `Γ`, the shadow `ξ_{2-k} f` is non-zero
if and only if `f` is not weakly holomorphic. -/
theorem shadow_ne_zero_iff_not_weaklyHolomorphic {k : ℝ} {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {f : ℂ → ℂ}
    (hf : f ∈ harmonicSpace (2 - k) Γ v) :
    (∃ τ ∈ uhp, shadow k f τ ≠ 0) ↔ ¬ WeaklyHolomorphicForm (2 - k) Γ v f := by
  have hker := congrArg (f ∈ ·) (ker_xi_harmonicSpace_eq (w := 2 - k) hΓ v)
  simp only [mem_ofPred_eq, eq_iff_iff] at hker
  unfold shadow
  constructor
  · rintro ⟨τ, hτ, hne⟩ hwh
    exact hne ((hker.2 hwh).2 τ hτ)
  · intro hnwh
    by_contra hall
    push Not at hall
    exact hnwh (hker.1 ⟨hf, hall⟩)

/-- If `g` is a mock modular form with non-zero shadow `S` (in the sense of
`IsMockModularGeneral`), then its harmonic completion `f` is not weakly holomorphic. -/
theorem IsMockModularGeneral.not_weaklyHolomorphic_of_shadow_ne_zero {k2 : ℤ}
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {g S : ℂ → ℂ}
    (h : IsMockModularGeneral k2 Γ v g S) (hS : ∃ τ ∈ uhp, S τ ≠ 0) :
    ∃ f ∈ harmonicSpace (2 - (k2 : ℝ) / 2) Γ v,
      (∀ τ ∈ uhp, shadow ((k2 : ℝ) / 2) f τ = S τ) ∧
      ¬ WeaklyHolomorphicForm (2 - (k2 : ℝ) / 2) Γ v f := by
  obtain ⟨f, hf, hsh, -⟩ := h
  refine ⟨f, hf, hsh, ?_⟩
  rw [← shadow_ne_zero_iff_not_weaklyHolomorphic hΓ hf]
  obtain ⟨τ, hτ, hne⟩ := hS
  exact ⟨τ, hτ, by rwa [hsh τ hτ]⟩

/-! ### 7. Row 9.2.14: Period integral of a weight-`3/2` unary theta function -/

private lemma sqrtBranch_ofReal_pos {x : ℝ} (hx : 0 < x) :
    LerchSums.sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [LerchSums.sqrtBranch_eq_exp (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- Change of variables `w ↦ L * w` in the period integral `SeventeenFunctions.periodStar`:
for every `g : ℂ → ℂ`, `L ≥ 1`, and `τ ∈ uhp`,
`(√L · g(L ·))*(τ) = g*(L τ)`, and integrability of the period integrand transfers. -/
theorem periodStar_dilate (g : ℂ → ℂ) {L : ℕ} (hL : 0 < L) {τ : ℂ} (hτ : τ ∈ uhp) :
    let gL : ℂ → ℂ := fun z ↦ (Real.sqrt L : ℂ) * g ((L : ℂ) * z)
    SeventeenFunctions.periodStar gL τ = SeventeenFunctions.periodStar g ((L : ℂ) * τ) ∧
    (IntegrableOn (fun s : ℝ ↦
      SeventeenFunctions.holoConj g (-conj ((L : ℂ) * τ) + (s : ℂ) * I) /
        LerchSums.sqrtBranch (-I * (-conj ((L : ℂ) * τ) + (s : ℂ) * I + (L : ℂ) * τ))) (Ioi 0) →
     IntegrableOn (fun s : ℝ ↦
      SeventeenFunctions.holoConj gL (-conj τ + (s : ℂ) * I) /
        LerchSums.sqrtBranch (-I * (-conj τ + (s : ℂ) * I + τ))) (Ioi 0)) := by
  intro gL
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hτ' : 0 < τ.im := hτ
  have hsqL : (Real.sqrt (L : ℝ) : ℂ) * (Real.sqrt (L : ℝ) : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hLr.le
  -- Pointwise integrand identity on `t ∈ Ioi 0`
  have hpt : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
      SeventeenFunctions.holoConj gL (-conj τ + (t : ℂ) * I) /
        LerchSums.sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) =
      (L : ℂ) * (SeventeenFunctions.holoConj g (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I) /
        LerchSums.sqrtBranch (-I * (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I + (L : ℂ) * τ))) := by
    intro t ht
    have ht' : 0 < t := ht
    have hhc : SeventeenFunctions.holoConj gL (-conj τ + (t : ℂ) * I) =
        (Real.sqrt (L : ℝ) : ℂ) *
          SeventeenFunctions.holoConj g (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I) := by
      unfold SeventeenFunctions.holoConj gL
      rw [map_mul, Complex.conj_ofReal]
      congr 2
      simp only [map_add, map_neg, Complex.conj_conj, map_mul, Complex.conj_natCast,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have harg1 : -I * (-conj τ + (t : ℂ) * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    have harg2 : -I * (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I + (L : ℂ) * τ) =
        (((L : ℝ) * (2 * τ.im + t) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    have hpos1 : 0 < 2 * τ.im + t := by linarith
    have hpos2 : 0 < (L : ℝ) * (2 * τ.im + t) := mul_pos hLr hpos1
    rw [hhc, harg1, harg2, sqrtBranch_ofReal_pos hpos1, sqrtBranch_ofReal_pos hpos2,
      Real.sqrt_mul hLr.le, Complex.ofReal_mul]
    have hsq1_ne : (Real.sqrt (2 * τ.im + t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos1).ne'
    have hsqL_ne : (Real.sqrt (L : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hLr).ne'
    field_simp [hsq1_ne, hsqL_ne]
    rw [Complex.ofReal_mul]
    push_cast
    linear_combination SeventeenFunctions.holoConj g (-conj ((L : ℂ) * τ) + ((L : ℂ) * (t : ℂ)) * I) *
      (Real.sqrt (2 * τ.im + t) : ℂ) * hsqL
  set F : ℝ → ℂ := fun s ↦
    SeventeenFunctions.holoConj g (-conj ((L : ℂ) * τ) + (s : ℂ) * I) /
      LerchSums.sqrtBranch (-I * (-conj ((L : ℂ) * τ) + (s : ℂ) * I + (L : ℂ) * τ))
  have hcomp : ∫ t in Ioi (0 : ℝ), F ((L : ℝ) * t) =
      (((L : ℝ)⁻¹ : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), F s := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi F 0 hLr
    simp only [mul_zero, Complex.real_smul] at h
    exact h
  constructor
  · unfold SeventeenFunctions.periodStar LerchSums.verticalRayIntegral
    congr 2
    have hcongr : ∫ t in Ioi (0 : ℝ),
        SeventeenFunctions.holoConj gL (-conj τ + (t : ℂ) * I) /
          LerchSums.sqrtBranch (-I * (-conj τ + (t : ℂ) * I + τ)) =
        ∫ t in Ioi (0 : ℝ), (L : ℂ) * F ((L : ℝ) * t) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt
    rw [hcongr, MeasureTheory.integral_const_mul, hcomp, ← mul_assoc]
    have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hLne, one_mul]
  · intro hint
    have h1 : IntegrableOn (fun t : ℝ ↦ F ((L : ℝ) * t)) (Ioi 0) := by
      have hsc := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff F 0 hLr
      rw [mul_zero] at hsc
      exact hsc.2 hint
    have h2 : IntegrableOn (fun t : ℝ ↦ (L : ℂ) * F ((L : ℝ) * t)) (Ioi 0) :=
      h1.const_mul (L : ℂ)
    exact h2.congr_fun (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioi

private lemma unaryThetaTerm_mod4 {z : ℂ} (k : ℤ) (r : Fin 4) :
    ee (-(1 / 48)) * LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + (r : ℤ)) (3 * z + 3 / 2) =
      (if r.1 < 2 then (4 : ℂ) else (-4 : ℂ)) *
        LerchSums.unaryThetaTerm ((6 * (r : ℝ) + 1) / 24) 0 k (48 * z) := by
  unfold LerchSums.unaryThetaTerm ee
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  set ν : ℂ := ((((4 * k + (r : ℤ) : ℤ) : ℝ) + 1 / 6 : ℝ) : ℂ) with hν
  set μ : ℂ := (((k : ℝ) + (6 * (r : ℝ) + 1) / 24 : ℝ) : ℂ) with hμ
  have hνμ : ν = 4 * μ := by
    simp only [hν, hμ]; push_cast; ring
  have hphase : cexp (2 * π * I * -(1 / 48 : ℂ)) * cexp (π * I * ν ^ 2 * (3 * z + 3 / 2)) =
      (if r.1 < 2 then (1 : ℂ) else (-1 : ℂ)) * cexp (π * I * μ ^ 2 * (48 * z)) := by
    rw [← Complex.exp_add]
    fin_cases r
    · have hν0 : ν = 4 * (k : ℂ) + 1 / 6 := by simp only [hν]; push_cast; ring
      have hμ0 : μ = (k : ℂ) + 1 / 24 := by simp only [hμ]; push_cast; ring
      have harg : 2 * π * I * -(1 / 48 : ℂ) + π * I * ν ^ 2 * (3 * z + 3 / 2) =
          π * I * μ ^ 2 * (48 * z) + ((12 * k ^ 2 + k : ℤ) : ℂ) * (2 * π * I) := by
        rw [hν0, hμ0]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
      simp
    · have hν1 : ν = 4 * (k : ℂ) + 7 / 6 := by simp only [hν]; push_cast; ring
      have hμ1 : μ = (k : ℂ) + 7 / 24 := by simp only [hμ]; push_cast; ring
      have harg : 2 * π * I * -(1 / 48 : ℂ) + π * I * ν ^ 2 * (3 * z + 3 / 2) =
          π * I * μ ^ 2 * (48 * z) + ((12 * k ^ 2 + 7 * k + 1 : ℤ) : ℂ) * (2 * π * I) := by
        rw [hν1, hμ1]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
      simp
    · have hν2 : ν = 4 * (k : ℂ) + 13 / 6 := by simp only [hν]; push_cast; ring
      have hμ2 : μ = (k : ℂ) + 13 / 24 := by simp only [hμ]; push_cast; ring
      have harg : 2 * π * I * -(1 / 48 : ℂ) + π * I * ν ^ 2 * (3 * z + 3 / 2) =
          π * I * μ ^ 2 * (48 * z) + ((12 * k ^ 2 + 13 * k + 3 : ℤ) : ℂ) * (2 * π * I) + π * I := by
        rw [hν2, hμ2]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      simp
    · have hν3 : ν = 4 * (k : ℂ) + 19 / 6 := by simp only [hν]; push_cast; ring
      have hμ3 : μ = (k : ℂ) + 19 / 24 := by simp only [hμ]; push_cast; ring
      have harg : 2 * π * I * -(1 / 48 : ℂ) + π * I * ν ^ 2 * (3 * z + 3 / 2) =
          π * I * μ ^ 2 * (48 * z) + ((12 * k ^ 2 + 19 * k + 7 : ℤ) : ℂ) * (2 * π * I) + π * I := by
        rw [hν3, hμ3]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      simp
  calc cexp (2 * π * I * -(1 / 48 : ℂ)) * (ν * cexp (π * I * ν ^ 2 * (3 * z + 3 / 2)))
      = ν * (cexp (2 * π * I * -(1 / 48 : ℂ)) * cexp (π * I * ν ^ 2 * (3 * z + 3 / 2))) := by ring
    _ = (4 * μ) * ((if r.1 < 2 then (1 : ℂ) else (-1 : ℂ)) * cexp (π * I * μ ^ 2 * (48 * z))) := by
        rw [hphase, hνμ]
    _ = (if r.1 < 2 then (4 : ℂ) else (-4 : ℂ)) * (μ * cexp (π * I * μ ^ 2 * (48 * z))) := by
        split_ifs <;> ring

private lemma tsum_int_mod4 (f : ℤ → ℂ) (hf : Summable (fun n ↦ ‖f n‖)) :
    ∑' n : ℤ, f n = ∑ r : Fin 4, ∑' k : ℤ, f (4 * k + (r : ℤ)) := by
  let g : Fin 4 → ℤ → ℂ := fun r n ↦ if n % 4 = (r : ℤ) then f n else 0
  have hfg : ∀ n : ℤ, f n = ∑ r : Fin 4, g r n := fun n ↦ by
    rw [Fin.sum_univ_four]
    dsimp only [g]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [h]
  have hsg : ∀ r : Fin 4, Summable (g r) := fun r ↦ by
    refine Summable.of_norm_bounded hf fun n ↦ ?_
    dsimp only [g]
    split_ifs <;> simp
  have hgr : ∀ r : Fin 4, ∑' n : ℤ, g r n = ∑' k : ℤ, f (4 * k + (r : ℤ)) := fun r ↦ by
    have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + (r : ℤ)) := fun a b h ↦ by
      dsimp at h; omega
    have hsupp : Function.support (g r) ⊆ Set.range (fun k : ℤ ↦ 4 * k + (r : ℤ)) := by
      intro n hn
      have hmod : n % 4 = (r : ℤ) := by
        by_contra hne
        exact hn (by dsimp [g]; simp [hne])
      exact ⟨n / 4, by dsimp; omega⟩
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    have hmod : (4 * k + (r : ℤ)) % 4 = (r : ℤ) := by omega
    simp [hmod]
  calc ∑' n : ℤ, f n
      = ∑' n : ℤ, ∑ r : Fin 4, g r n := tsum_congr hfg
    _ = ∑ r : Fin 4, ∑' n : ℤ, g r n := Summable.tsum_finsetSum (fun r _ ↦ hsg r)
    _ = ∑ r : Fin 4, ∑' k : ℤ, f (4 * k + (r : ℤ)) := Finset.sum_congr rfl fun r _ ↦ hgr r

/-- Translation-free unary theta identity for `g_φ` and `g_ψ` (TeX line 17684):
`ζ_{48}^{-1} g_{1/6, 0}(3z + 3/2) = 4 (g_{1/24, 0}(48z) + g_{7/24, 0}(48z) - g_{13/24, 0}(48z) - g_{19/24, 0}(48z))`. -/
theorem unaryTheta_phi_no_shift {z : ℂ} (hz : z ∈ uhp) :
    ee (-(1 / 48)) * LerchSums.unaryTheta (1 / 6) 0 (3 * z + 3 / 2) =
      4 * (LerchSums.unaryTheta (1 / 24) 0 (48 * z) + LerchSums.unaryTheta (7 / 24) 0 (48 * z) -
        LerchSums.unaryTheta (13 / 24) 0 (48 * z) - LerchSums.unaryTheta (19 / 24) 0 (48 * z)) := by
  have hz' : 0 < z.im := hz
  have h3z : 0 < (3 * z + 3 / 2).im := by simp [Complex.mul_im]; linarith
  have hsumf : Summable (fun n : ℤ ↦
      ‖ee (-(1 / 48)) * LerchSums.unaryThetaTerm (1 / 6) 0 n (3 * z + 3 / 2)‖) := by
    simpa only [norm_mul] using (LerchSums.unaryTheta_summable (1 / 6) 0 h3z).mul_left _
  have hstep1 : ee (-(1 / 48)) * LerchSums.unaryTheta (1 / 6) 0 (3 * z + 3 / 2) =
      ∑' n : ℤ, ee (-(1 / 48)) * LerchSums.unaryThetaTerm (1 / 6) 0 n (3 * z + 3 / 2) := by
    unfold LerchSums.unaryTheta; rw [← tsum_mul_left]
  rw [hstep1, tsum_int_mod4 _ hsumf]
  have hstep2 : ∑ r : Fin 4, ∑' k : ℤ,
        ee (-(1 / 48)) * LerchSums.unaryThetaTerm (1 / 6) 0 (4 * k + (r : ℤ)) (3 * z + 3 / 2) =
      ∑ r : Fin 4, (if r.1 < 2 then (4 : ℂ) else (-4 : ℂ)) *
        LerchSums.unaryTheta ((6 * (r : ℝ) + 1) / 24) 0 (48 * z) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    unfold LerchSums.unaryTheta
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ unaryThetaTerm_mod4 k r
  rw [hstep2, Fin.sum_univ_four]
  have h0 : (6 * (((0 : Fin 4) : ℕ) : ℝ) + 1) / 24 = 1 / 24 := by norm_num
  have h1 : (6 * (((1 : Fin 4) : ℕ) : ℝ) + 1) / 24 = 7 / 24 := by norm_num
  have h2 : (6 * (((2 : Fin 4) : ℕ) : ℝ) + 1) / 24 = 13 / 24 := by norm_num
  have h3 : (6 * (((3 : Fin 4) : ℕ) : ℝ) + 1) / 24 = 19 / 24 := by norm_num
  rw [h0, h1, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
    show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
    show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide, ↓reduceIte]
  ring

private lemma shadowFn_dil_isUnaryThetaComb (M : SeventeenFn) {L : ℕ} (hL : 0 < L) :
    ∃ (r : ℕ) (c : Fin r → ℂ) (a b : Fin r → ℝ) (m : Fin r → ℕ),
      (∀ j, a j ∈ Ioo (0 : ℝ) 1 ∧ 0 < m j) ∧
      ∀ τ ∈ uhp, (Real.sqrt L : ℂ) * SeventeenFunctions.shadowFn (TwentyFn.ofSeventeen M) ((L : ℂ) * τ) =
        ∑ j, c j * LerchSums.unaryTheta (a j) (b j) ((m j : ℂ) * τ) := by
  have h1 : ∀ (c0 : ℂ) (a0 b0 : ℝ) (m0 : ℕ), a0 ∈ Ioo (0 : ℝ) 1 → 0 < m0 →
      ∃ (r : ℕ) (c : Fin r → ℂ) (a b : Fin r → ℝ) (m : Fin r → ℕ),
        (∀ j, a j ∈ Ioo (0 : ℝ) 1 ∧ 0 < m j) ∧
        ∀ τ ∈ uhp, c0 * LerchSums.unaryTheta a0 b0 (((m0 * L : ℕ) : ℂ) * τ) =
          ∑ j, c j * LerchSums.unaryTheta (a j) (b j) ((m j : ℂ) * τ) := by
    intro c0 a0 b0 m0 ha0 hm0
    exact ⟨1, ![c0], ![a0], ![b0], ![m0 * L],
      fun j ↦ by fin_cases j; exact ⟨ha0, Nat.mul_pos hm0 hL⟩,
      fun τ _ ↦ by simp⟩
  have h2 : ∀ (c1 c2 : ℂ) (a1 a2 b0 : ℝ) (m0 : ℕ),
      a1 ∈ Ioo (0 : ℝ) 1 → a2 ∈ Ioo (0 : ℝ) 1 → 0 < m0 →
      ∃ (r : ℕ) (c : Fin r → ℂ) (a b : Fin r → ℝ) (m : Fin r → ℕ),
        (∀ j, a j ∈ Ioo (0 : ℝ) 1 ∧ 0 < m j) ∧
        ∀ τ ∈ uhp, c1 * LerchSums.unaryTheta a1 b0 (((m0 * L : ℕ) : ℂ) * τ) +
            c2 * LerchSums.unaryTheta a2 b0 (((m0 * L : ℕ) : ℂ) * τ) =
          ∑ j, c j * LerchSums.unaryTheta (a j) (b j) ((m j : ℂ) * τ) := by
    intro c1 c2 a1 a2 b0 m0 ha1 ha2 hm0
    exact ⟨2, ![c1, c2], ![a1, a2], ![b0, b0], ![m0 * L, m0 * L],
      fun j ↦ by fin_cases j <;> exact ⟨by assumption, Nat.mul_pos hm0 hL⟩,
      fun τ _ ↦ by rw [Fin.sum_univ_two]; simp⟩
  have h4 : ∀ (c1 c2 c3 c4 : ℂ) (a1 a2 a3 a4 b0 : ℝ) (m0 : ℕ),
      a1 ∈ Ioo (0 : ℝ) 1 → a2 ∈ Ioo (0 : ℝ) 1 → a3 ∈ Ioo (0 : ℝ) 1 → a4 ∈ Ioo (0 : ℝ) 1 →
      0 < m0 →
      ∃ (r : ℕ) (c : Fin r → ℂ) (a b : Fin r → ℝ) (m : Fin r → ℕ),
        (∀ j, a j ∈ Ioo (0 : ℝ) 1 ∧ 0 < m j) ∧
        ∀ τ ∈ uhp, c1 * LerchSums.unaryTheta a1 b0 (((m0 * L : ℕ) : ℂ) * τ) +
            c2 * LerchSums.unaryTheta a2 b0 (((m0 * L : ℕ) : ℂ) * τ) +
            c3 * LerchSums.unaryTheta a3 b0 (((m0 * L : ℕ) : ℂ) * τ) +
            c4 * LerchSums.unaryTheta a4 b0 (((m0 * L : ℕ) : ℂ) * τ) =
          ∑ j, c j * LerchSums.unaryTheta (a j) (b j) ((m j : ℂ) * τ) := by
    intro c1 c2 c3 c4 a1 a2 a3 a4 b0 m0 ha1 ha2 ha3 ha4 hm0
    exact ⟨4, ![c1, c2, c3, c4], ![a1, a2, a3, a4], ![b0, b0, b0, b0],
      ![m0 * L, m0 * L, m0 * L, m0 * L],
      fun j ↦ by fin_cases j <;> exact ⟨by assumption, Nat.mul_pos hm0 hL⟩,
      fun τ _ ↦ by rw [Fin.sum_univ_four]; simp⟩
  have hLτ : ∀ τ : ℂ, τ ∈ uhp → (L : ℂ) * τ ∈ uhp := fun τ hτ ↦ by
    show 0 < ((L : ℂ) * τ).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hL) hτ
  cases M
  · -- .f
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h1 ((Real.sqrt L : ℂ) * (2 * Real.sqrt 6))
      (1 / 6) 0 3 (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (3 : ℂ) * ((L : ℂ) * τ) = (((3 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .phi
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (4 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ)) (4 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ))
      (-(4 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ))) (-(4 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ)))
      (1 / 24) (7 / 24) (13 / 24) (19 / 24) 0 48
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]
    simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    have hns := unaryTheta_phi_no_shift (hLτ τ hτ)
    have h48 : (48 : ℂ) * ((L : ℂ) * τ) = (((48 * L : ℕ) : ℂ) * τ) := by push_cast; ring
    rw [h48] at hns
    linear_combination (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ) * hns
  · -- .psi
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-2 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ)) (-2 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ))
      (2 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ)) (2 * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ))
      (1 / 24) (7 / 24) (13 / 24) (19 / 24) 0 48
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]
    simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    have hns := unaryTheta_phi_no_shift (hLτ τ hτ)
    have h48 : (48 : ℂ) * ((L : ℂ) * τ) = (((48 * L : ℕ) : ℂ) * τ) := by push_cast; ring
    rw [h48] at hns
    linear_combination -(1 / 2 : ℂ) * (Real.sqrt L : ℂ) * (Real.sqrt 6 : ℂ) * hns
  · -- .chi
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h1 ((Real.sqrt L : ℂ) * ((1 / 2 : ℂ) * Real.sqrt 6))
      (1 / 6) 0 3 (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (3 : ℂ) * ((L : ℂ) * τ) = (((3 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .f0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      ((Real.sqrt L : ℂ) * (2 * Real.sqrt 15) * (SeventhOrder.zeta 12)⁻¹)
      ((Real.sqrt L : ℂ) * (2 * Real.sqrt 15) * SeventhOrder.zeta 12)
      (1 / 30) (11 / 30) (5 / 2) 30 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (30 : ℂ) * ((L : ℂ) * τ) = (((30 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .f1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      ((Real.sqrt L : ℂ) * (2 * Real.sqrt 15) * (SeventhOrder.zeta 12)⁻¹)
      ((Real.sqrt L : ℂ) * (2 * Real.sqrt 15) * SeventhOrder.zeta 12)
      (13 / 30) (23 / 30) (5 / 2) 30 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (30 : ℂ) * ((L : ℂ) * τ) = (((30 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .F0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * Real.sqrt 30)) (-((Real.sqrt L : ℂ) * Real.sqrt 30))
      ((Real.sqrt L : ℂ) * Real.sqrt 30) ((Real.sqrt L : ℂ) * Real.sqrt 30)
      (19 / 60) (29 / 60) (49 / 60) (59 / 60) 0 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .F1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * Real.sqrt 30)) (-((Real.sqrt L : ℂ) * Real.sqrt 30))
      ((Real.sqrt L : ℂ) * Real.sqrt 30) ((Real.sqrt L : ℂ) * Real.sqrt 30)
      (13 / 60) (23 / 60) (43 / 60) (53 / 60) 0 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .phi0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24 ^ (5 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24 ^ (-5 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * (SeventhOrder.zeta 24)⁻¹)
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24)
      (19 / 60) (29 / 60) (49 / 60) (59 / 60) (5 / 2) 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .phi1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * (SeventhOrder.zeta 24)⁻¹)
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24)
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24 ^ (5 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 30) * SeventhOrder.zeta 24 ^ (-5 : ℤ))
      (13 / 60) (23 / 60) (43 / 60) (53 / 60) (5 / 2) 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .psi0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      (-((Real.sqrt L : ℂ) * Real.sqrt 15) * (SeventhOrder.zeta 12)⁻¹)
      (-((Real.sqrt L : ℂ) * Real.sqrt 15) * SeventhOrder.zeta 12)
      (1 / 30) (11 / 30) (5 / 2) 30 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (30 : ℂ) * ((L : ℂ) * τ) = (((30 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .psi1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      (-((Real.sqrt L : ℂ) * Real.sqrt 15) * (SeventhOrder.zeta 12)⁻¹)
      (-((Real.sqrt L : ℂ) * Real.sqrt 15) * SeventhOrder.zeta 12)
      (13 / 30) (23 / 30) (5 / 2) 30 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (30 : ℂ) * ((L : ℂ) * τ) = (((30 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .chi0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * (3 * Real.sqrt 30))) (-((Real.sqrt L : ℂ) * (3 * Real.sqrt 30)))
      ((Real.sqrt L : ℂ) * (3 * Real.sqrt 30)) ((Real.sqrt L : ℂ) * (3 * Real.sqrt 30))
      (19 / 60) (29 / 60) (49 / 60) (59 / 60) 0 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .chi1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h4
      (-((Real.sqrt L : ℂ) * (3 * Real.sqrt 30))) (-((Real.sqrt L : ℂ) * (3 * Real.sqrt 30)))
      ((Real.sqrt L : ℂ) * (3 * Real.sqrt 30)) ((Real.sqrt L : ℂ) * (3 * Real.sqrt 30))
      (13 / 60) (23 / 60) (43 / 60) (53 / 60) 0 60
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (60 : ℂ) * ((L : ℂ) * τ) = (((60 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .sevF0
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * SeventhOrder.zeta 84 ^ (13 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * (SeventhOrder.zeta 84)⁻¹)
      (13 / 42) (41 / 42) (-(1 / 2)) 21 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (21 : ℂ) * ((L : ℂ) * τ) = (((21 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .sevF1
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * SeventhOrder.zeta 28 ^ (-5 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * SeventhOrder.zeta 28 ^ (9 : ℤ))
      (23 / 42) (37 / 42) (-(3 / 2)) 21 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (21 : ℂ) * ((L : ℂ) * τ) = (((21 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring
  · -- .sevF2
    obtain ⟨r, c, a, b, m, hcond, heq⟩ := h2
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * SeventhOrder.zeta 84 ^ (-29 : ℤ))
      (-((Real.sqrt L : ℂ) * Real.sqrt 42) * SeventhOrder.zeta 84 ^ (41 : ℤ))
      (11 / 42) (25 / 42) (-(5 / 2)) 21 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨r, c, a, b, m, hcond, fun τ hτ ↦ ?_⟩
    rw [← heq τ hτ]; simp only [TwentyFn.ofSeventeen, SeventeenFunctions.shadowFn]
    rw [show (21 : ℂ) * ((L : ℂ) * τ) = (((21 * L : ℕ) : ℂ) * τ) by push_cast; ring]; ring

/-- **Full Proposition 9.2.14** (`p8:prop:master`): adds the intermediate clause omitted from
`dilated_completion_mem_harmonic`: `f⁻` is the absolutely convergent period integral
`SeventeenFunctions.periodStar g_L` of the weight-`3/2` cusp form `g_L(τ) = √L · g_M(L τ) = ξ_{1/2} f(τ)`,
which is an explicit finite linear combination of pure (translation-free) unary theta functions. -/
theorem dilated_completion_mem_harmonic_full (M : SeventeenFn) {L : ℕ} (hL : 0 < L)
    (hKL : M.levelK ∣ L) :
    let f : ℂ → ℂ := fun τ ↦ liftUHP (ThirdSeventhVectors.seventeenCompletion M) ((L : ℂ) * τ)
    let hML : ℂ → ℂ := fun τ ↦ ee (((L : ℂ) * (M.gammaExp : ℂ)) * τ) *
      (M.series (ee ((L : ℂ) * τ)) - M.constShift)
    let gL : ℂ → ℂ := fun τ ↦ (Real.sqrt L : ℂ) * SeventeenFunctions.shadowFn (TwentyFn.ofSeventeen M) ((L : ℂ) * τ)
    -- Original clauses of `dilated_completion_mem_harmonic`
    f ∈ HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    (∃ (δs : Finset ℕ) (cm : ℕ → ℂ), (∀ d ∈ δs, 0 < d) ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ cm n *
          (incGamma (1 / 2) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))
        (f τ - hML τ)) ∧
      ∀ n : ℕ, cm n ≠ 0 → ∃ d ∈ δs, ∃ m : ℤ, ((n : ℤ) + 1) = (d : ℤ) * m ^ 2) ∧
    -- Intermediate clause: `f⁻` is the period integral of the weight-`3/2` unary theta shadow `gL`
    gL ∈ cuspForms (3 / 2) (CongruenceSubgroup.Gamma1 (L ^ 2))
      (fun γ ↦ conj (FifthOrderVector.Theta.nuTheta γ)) ∧
    (∃ (r : ℕ) (c : Fin r → ℂ) (a b : Fin r → ℝ) (m : Fin r → ℕ),
      (∀ j, a j ∈ Ioo (0 : ℝ) 1 ∧ 0 < m j) ∧
      ∀ τ ∈ uhp, gL τ = ∑ j, c j * LerchSums.unaryTheta (a j) (b j) ((m j : ℂ) * τ)) ∧
    (∀ τ ∈ uhp, xiOperator (1 / 2) f τ = gL τ) ∧
    (∃ τ ∈ uhp, gL τ ≠ 0) ∧
    (∀ τ ∈ uhp, IntegrableOn (fun s : ℝ ↦
      SeventeenFunctions.holoConj gL (-conj τ + (s : ℂ) * I) /
        LerchSums.sqrtBranch (-I * (-conj τ + (s : ℂ) * I + τ))) (Ioi 0)) ∧
    (∀ τ ∈ uhp, f τ - hML τ = SeventeenFunctions.periodStar gL τ) := by
  intro f hML gL
  obtain ⟨hfH, hsupp⟩ := dilated_completion_mem_harmonic M hL hKL
  set M20 := TwentyFn.ofSeventeen M
  have hK : M20.levelK = M.levelK := by cases M <;> rfl
  have hγ : M20.gammaExp = M.gammaExp := by cases M <;> rfl
  have hc : M20.constShift = M.constShift := by cases M <;> rfl
  have h4K : 4 ∣ M.levelK := by cases M <;> decide
  have hKL' : M20.levelK ∣ L := hK ▸ hKL
  have hf_eq : f = fun z ↦ SeventeenFunctions.completionC M20 ((L : ℂ) * z) := by
    funext z
    simp only [f, liftUHP, SeventeenFunctions.completionC]
    split_ifs with hz
    · exact DC.dc_completion_eq M ⟨(L : ℂ) * z, hz⟩
    · rfl
  obtain ⟨-, -, hxiL, ⟨τ0, hτ0ne⟩, -⟩ := SeventeenFunctions.completion_dilate_mem_H M20 hL hKL'
  have hxi_eq : ∀ τ ∈ uhp, xiOperator (1 / 2) f τ = gL τ := fun τ hτ ↦ by
    have h1 := hxiL ⟨τ, hτ⟩
    rw [ThirdOrder.xiHalf, Real.sqrt_eq_rpow] at h1
    change xiOperator (1 / 2) (fun z ↦ SeventeenFunctions.completionC M20 ((L : ℂ) * z)) τ = gL τ at h1
    rwa [← hf_eq] at h1
  have : NeZero (L ^ 2) := ⟨(pow_pos hL 2).ne'⟩
  have hΓfin : (CongruenceSubgroup.Gamma1 (L ^ 2)).FiniteIndex := inferInstance
  have hfh : f ∈ harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma1 (L ^ 2))
      FifthOrderVector.Theta.nuTheta := harm_mem (h4K.trans hKL) hfH
  have hgL_cusp : gL ∈ cuspForms (3 / 2) (CongruenceSubgroup.Gamma1 (L ^ 2))
      (fun γ ↦ conj (FifthOrderVector.Theta.nuTheta γ)) := by
    have hfh' : f ∈ harmonicSpace (((1 : ℤ) : ℝ) / 2) (CongruenceSubgroup.Gamma1 (L ^ 2))
        FifthOrderVector.Theta.nuTheta := by simpa using hfh
    obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, hScusp⟩, -⟩ :=
      HarmonicMaassForm.fourier_unconditional (k2 := 1) (by omega) hΓfin hfh' 1
    have hsub : (2 : ℝ) - ((1 : ℤ) : ℝ) / 2 = 3 / 2 := by norm_num
    rw [hsub] at hScusp
    have hxi_congr : ∀ z ∈ uhp, xiOperator (((1 : ℤ) : ℝ) / 2) f z = gL z := fun z hz ↦ by
      simpa using hxi_eq z hz
    obtain ⟨hSd, hSw, hSc⟩ := hScusp
    have hsl_eq : ∀ (A : SL(2, ℤ)) {z : ℂ}, z ∈ uhp →
        slashR (3 / 2) gL A z = slashR (3 / 2) (xiOperator (((1 : ℤ) : ℝ) / 2) f) A z := by
      intro A z hz
      unfold slashR
      rw [hxi_congr _ (mob_mem A hz)]
    refine ⟨hSd.congr (fun z hz ↦ (hxi_congr z hz).symm), ?_, fun A ↦ ?_⟩
    · intro γ hγ
      refine ⟨(hSw γ hγ).1, fun τ hτ ↦ ?_⟩
      rw [hsl_eq γ hτ, (hSw γ hγ).2 τ hτ, hxi_congr τ hτ]
    · obtain ⟨h, θ, hh, hqp, hvan⟩ := hSc A
      refine ⟨h, θ, hh, fun τ hτ ↦ ?_, fun n hn ↦ ?_⟩
      · have hτ' : 0 < τ.im := hτ
        have hτh : τ + h ∈ uhp := by show 0 < (τ + h).im; simpa using hτ'
        rw [hsl_eq A hτh, hsl_eq A hτ, hqp τ hτ]
      · have heq_q : qperCoeff (slashR (3 / 2) gL A) h (((n : ℝ) + θ) / h) 1 =
            qperCoeff (slashR (3 / 2) (xiOperator (((1 : ℤ) : ℝ) / 2) f) A) h
              (((n : ℝ) + θ) / h) 1 := by
          unfold qperCoeff
          congr 1
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hu : (u : ℂ) + (1 : ℝ) * I ∈ uhp := by show 0 < ((u : ℂ) + (1 : ℝ) * I).im; simp
          rw [hsl_eq A hu]
        rw [heq_q]
        exact hvan n hn
  have hLτ_mem : ∀ τ : ℂ, τ ∈ uhp → 0 < ((L : ℂ) * τ).im := fun τ hτ ↦ by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hL) hτ
  have hnorm_ee : ∀ τ : ℂ, τ ∈ uhp → ‖ee ((L : ℂ) * τ)‖ < 1 := fun τ hτ ↦ by
    unfold ee
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * π * I * ((L : ℂ) * τ)).re = -(2 * π * ((L : ℂ) * τ).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have := mul_pos (mul_pos two_pos Real.pi_pos) (hLτ_mem τ hτ)
    linarith
  have hmmod := (SeventeenFunctions.all_seventeen_mockModular M20).1.2.2.1
  have hsh_per := (SeventeenFunctions.shadow_explicit M20).2.2.2.1
  have hgL_ne : ∃ τ ∈ uhp, gL τ ≠ 0 := by
    refine ⟨(τ0 : ℂ), τ0.im_pos, ?_⟩
    rw [← hxi_eq _ τ0.im_pos, hf_eq]
    rw [ThirdOrder.xiHalf, Real.sqrt_eq_rpow] at hτ0ne
    exact hτ0ne
  refine ⟨hfH, hsupp, hgL_cusp, shadowFn_dil_isUnaryThetaComb M hL, hxi_eq, hgL_ne,
    fun τ hτ ↦ (periodStar_dilate (SeventeenFunctions.shadowFn M20) hL hτ).2 (hmmod ⟨(L : ℂ) * τ, hLτ_mem τ hτ⟩),
    fun τ hτ ↦ ?_⟩
  rw [(periodStar_dilate (SeventeenFunctions.shadowFn M20) hL hτ).1]
  have h1 := hsh_per ⟨(L : ℂ) * τ, hLτ_mem τ hτ⟩
  rw [← h1, hf_eq]
  simp only [SeventeenFunctions.nonholPart, TwentyFn.holoPart, hML, hγ, hc]
  congr 3
  all_goals first
    | exact (TwentyFn.series_ofSeventeen M (hnorm_ee τ hτ)).symm
    | ring

end MockTheta.HarmonicMaass
