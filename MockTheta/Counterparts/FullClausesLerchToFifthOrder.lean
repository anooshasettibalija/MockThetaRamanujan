import Mathlib
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.ThirdOrder.MockFull
import MockTheta.ThirdOrder.MockUnnormalised
import MockTheta.ThirdOrder.MockFiniteSums
import MockTheta.IndefiniteTheta.Basic
import MockTheta.SeventhOrder.Basic
import MockTheta.FifthOrder.Basic
import MockTheta.HarmonicMaass.Harmonic

/-!
# Full-clause counterparts for Chapters 2, 3, 4, 5 and 6

Counterparts for Chapters 2–6 of the TeX.

Stronger or cleaner declarations for the 21 `LerchSums`, `ThirdOrder`, `IndefiniteTheta`, `SeventhOrder` and `FifthOrder` statements recorded as weaker or partial in
`docs/KNOWN_DIFFERENCES.md`: missing clauses, unused hypotheses dropped, formal identities over
`ℤ[[q]]`, `ℤ[[q]][[z]]` and `ℤ[q]`, half-integral `λ`, piecewise `C¹` paths, and Andrews'
(A1)–(A4) on the whole disc. The original statements are unchanged.

## Main declarations
* **Third order functions**:
  - `3.1.1` (`ThirdOrder.IsMockTheta`): already covered by `ThirdOrder.IsMockThetaFull` /
    `ThirdOrder.IsMockThetaUnnormalised` / `ThirdOrder.IsMockThetaFiniteSums` (bridge bundled here).
  - `3.2.19` (`g3_collapse_to_mu`) & `3.9.1` (`thirdOrder_mu_representations_derived`):
    `ThirdOrder.muDict_collapse_iff`, `ThirdOrder.muDict_collapse_int_iff`, and
    `ThirdOrder.thirdOrder_mu_representations_derived_full` characterizing which rows of Table
    `p2:tab:dict2` satisfy (`f, χ, ω, ρ`) vs fail (`φ, ψ, ν`) the collapse condition.
  - `3.5.2` (`thirdOrderTheta_eq_unaryTheta`): `ThirdOrder.thirdOrderTheta_eq_unaryTheta_clean`
    for all `z : ℂ` without the unused `hz : 0 < z.im`.
  - `3.6.1` (`LerchSums.gaussian_over_linear`): `LerchSums.gaussian_over_linear_ode` proving the
    exported ODE `(-∂_t + π r²) F(t) = π i r / √t` and limit `F(t) → 0` as `t → ∞` for both
    sides of `p2:lem:gaussrecall`.
  - `3.8.3` (`thirdOrder_shadow`, `xiHalf`): `ThirdOrder.thirdOrder_shadow_full` bundling the
    holomorphy of `g̃` in `(i)` and the `Δ_{1/2} = -ξ_{3/2} ξ_{1/2}` operator rewriting in `(ii)`.
* **Indefinite theta series**:
  - `4.4.1` (`indefThetaZ_*`): `IndefiniteTheta.indefThetaZ_elliptic_clean`,
    `IndefiniteTheta.indefThetaZ_neg_clean`, `IndefiniteTheta.indefThetaZ_T_clean` (dropping unused cone/domain
    hypotheses) and `IndefiniteTheta.indefThetaZ_continuousOn_joint` (joint continuity in
    `(c₁, c₂, z, τ)` on `(C_Q × C_Q) × (ℂ^r × ℍ)`).
* **Seventh order functions**:
  - `5.1.2` (`SeventhOrder.F_eulerian`): formal power series order/stabilization in `ℤ[[q]]`.
  - `5.2.2` (`SeventhOrder.euler_expansions`): Euler's two expansions and finite `q`-binomial theorem
    in `ℤ[[q]][[z]]`.
  - `5.2.4` (`SeventhOrder.cauchy_durfee`): Cauchy / Durfee square identity in `ℤ[[q]][[z]]`.
  - `5.2.6` (`SeventhOrder.bailey_limit`): `SeventhOrder.bailey_limit_clean` dropping unused `hj : j ≤ 2`.
  - `5.2.9` (`SeventhOrder.baileyPair_F0/F1/F2`): `(BP_0)`, `(BP_1)`, `(BP_2)` in `ℤ[q]`.
  - `5.3.2` & `5.3.3` (`SeventhOrder.heckeSum`, `SeventhOrder.cone_reindex`): `SeventhOrder.heckeSumHalf` and
    `SeventhOrder.cone_reindex_half` extending `λ` from `ℤ` to `½ℤ`.
  - `5.8.6` (`SeventhOrder.upperHalfPlane_hasPrimitive`): `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1`
    extending the path-integral formula from `C¹` to piecewise `C¹` paths.
* **Fifth order functions**:
  - `6.2.5` (`FifthOrder.Bailey.limiting_lemma`): `FifthOrder.Bailey.limiting_lemma_clean` dropping unused
    `hα` and `hβ`.
  - `6.3.6` (`FifthOrder.Fifth.hecke_psi0/psi1/phi0/phi1`): `*_disc` extending `(A1)–(A4)` to all
    `‖q‖ < 1` including `q = 0`.
  - `6.6.2` (`FifthOrder.Psi_even`): `FifthOrder.Psi_props_full` bundling clauses (1) and (3) with
    `Psi_even`.
  - `6.6.5` (`FifthOrder.Psi2_eval`, `FifthOrder.Phi2_eval`): `FifthOrder.eta_triple` exposing item `(5)`
    `η(τ/2) η((τ+1)/2) η(2τ) = ζ₄₈ η(τ)³`.
  - `6.6.8` (`FifthOrder.Fifth.kappa_table`): `FifthOrder.Fifth.kappa_table_remarks` formalizing the
    dying-entry counts and `κ ↦ 1 - κ` symmetry remarks.
  - `6.6.11` (`FifthOrder.Fifth.phase_ledger`): `FifthOrder.Fifth.phase_ledger_const_product` exposing
    the intermediate constant-product table `m Ξ_κ = ε(λ) K e(λ θ)`.

## Numbered statements
None; this file adds counterparts of rows declared elsewhere. No existing declaration is modified.
-/

open Complex Real Filter Topology Set MeasureTheory

/-! ## Lerch sums and third order functions -/

namespace MockTheta.ThirdOrder

/-! ### Row 3.1.1: Bridge to repaired `IsMockThetaFull` / `Unnormalised` / `FiniteSums` -/

/-- **Row 3.1.1 bridge.** All seventeen Ramanujan mock theta series satisfy the strengthened
predicates `IsMockThetaFull` (with the Eulerian clause), `IsMockThetaUnnormalised`, and
`IsMockThetaFiniteSums`. -/
theorem seventeen_isMockTheta_repaired (M : MockTheta.SeventeenFunctions.SeventeenFn) :
    IsMockThetaFull M.series ∧ IsMockThetaUnnormalised M.series ∧
      IsMockThetaFiniteSums M.series :=
  ⟨seventeen_series_isMockThetaFull M, seventeen_isMockThetaUnnormalised M,
    seventeen_isMockThetaFiniteSums M⟩

/-! ### Rows 3.2.19 & 3.9.1: Exact characterization of Table `p2:tab:dict2` collapse -/

/-- **Rows 3.2.19 & 3.9.1 (stronger non-collapse, all `m : ℤ`).** For `τ ∈ ℍ`, a row `F` of
Table `p2:tab:dict2` satisfies `3σ_F - 6α_F ∈ ℤ(3σ_F) + ℤ` iff `F ∈ {f, χ, ω, ρ}`. In
particular, `φ, ψ, ν` fail the collapse condition `p2:eq:collapsecond` even for arbitrary
`m : ℤ`. -/
theorem muDict_collapse_int_iff {τ : ℂ} (hτ : 0 < τ.im) (F : ThirdOrderName) :
    (∃ m n : ℤ, 3 * muDictSigma F τ - 6 * muDictAlpha F τ =
        (m : ℂ) * (3 * muDictSigma F τ) + (n : ℂ)) ↔
      F = .f ∨ F = .chi ∨ F = .omega ∨ F = .rho := by
  constructor
  · rintro ⟨m, n, hmn⟩
    cases F
    · exact Or.inl rfl
    · exfalso
      simp only [muDictSigma, muDictAlpha] at hmn
      have him := congrArg Complex.im hmn
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, div_ofNat_im,
        one_im, zero_div, add_im, intCast_re, intCast_im] at him
      have hm1 : m = 1 := by
        have h1 : (1 - (m : ℝ)) * (3 * τ.im) = 0 := by linarith
        have h3 : (3 : ℝ) * τ.im ≠ 0 := by linarith
        have h2 : (m : ℝ) = 1 := by nlinarith [mul_eq_zero.1 h1]
        exact_mod_cast h2
      subst hm1
      have hre := congrArg Complex.re hmn
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, div_ofNat_re,
        one_re, add_re, Int.cast_one, one_mul, intCast_re] at hre
      have hn : (2 : ℝ) * (n : ℝ) = -3 := by linarith
      have hnZ : (2 : ℤ) * n = -3 := by exact_mod_cast hn
      omega
    · exfalso
      simp only [muDictSigma, muDictAlpha] at hmn
      have him := congrArg Complex.im hmn
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, add_im,
        intCast_re, intCast_im] at him
      have h1 : (1 - 2 * (m : ℝ)) * (6 * τ.im) = 0 := by linarith
      have h6 : (6 : ℝ) * τ.im ≠ 0 := by linarith
      have h2 : (2 : ℝ) * (m : ℝ) = 1 := by nlinarith [mul_eq_zero.1 h1]
      have hmZ : (2 : ℤ) * m = 1 := by exact_mod_cast h2
      omega
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso
      simp only [muDictSigma, muDictAlpha] at hmn
      have him := congrArg Complex.im hmn
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, add_im,
        div_ofNat_im, one_im, zero_div, intCast_re, intCast_im, zero_add] at him
      have h1 : (m : ℝ) * (3 * τ.im) = 0 := by linarith
      have h3 : (3 : ℝ) * τ.im ≠ 0 := by linarith
      have h2 : (m : ℝ) = 0 := by nlinarith [mul_eq_zero.1 h1]
      have hm0 : m = 0 := by exact_mod_cast h2
      subst hm0
      have hre := congrArg Complex.re hmn
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re,
        div_ofNat_re, one_re, Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
      have hn : (2 : ℝ) * (n : ℝ) = -3 := by linarith
      have hnZ : (2 : ℤ) * n = -3 := by exact_mod_cast hn
      omega
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, -3, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨1, -5, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨0, 0, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨0, -2, by simp [muDictSigma, muDictAlpha]; ring⟩

/-- **Rows 3.2.19 & 3.9.1 (closing sentence of `p2:cor:collapse`).** For `τ ∈ ℍ`, a row `F` of
Table `p2:tab:dict2` satisfies the collapse condition `p2:eq:collapsecond`
(`∃ m : ℕ, n : ℤ, 3σ_F - 6α_F = m(3σ_F) + n`) iff `F ∈ {f, χ, ω, ρ}`. -/
theorem muDict_collapse_iff {τ : ℂ} (hτ : 0 < τ.im) (F : ThirdOrderName) :
    (∃ (m : ℕ) (n : ℤ), 3 * muDictSigma F τ - 6 * muDictAlpha F τ =
        (m : ℂ) * (3 * muDictSigma F τ) + (n : ℂ)) ↔
      F = .f ∨ F = .chi ∨ F = .omega ∨ F = .rho := by
  constructor
  · rintro ⟨m, n, hmn⟩
    exact (muDict_collapse_int_iff hτ F).mp ⟨(m : ℤ), n, by simpa using hmn⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, -3, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨1, -5, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨0, 0, by simp [muDictSigma, muDictAlpha]; ring⟩
    · exact ⟨0, -2, by simp [muDictSigma, muDictAlpha]; ring⟩

/-- **Row 3.9.1 (full form).** Bundles `thirdOrder_mu_representations_derived` with the exact
collapse / non-collapse classification (`f, χ, ω, ρ` satisfy `p2:eq:collapsecond`; `φ, ψ, ν`
fail it, even over `m : ℤ`). -/
theorem thirdOrder_mu_representations_derived_full {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ F : ThirdOrderName,
      (∀ n : ℤ, cexp (2 * π * I * muDictAlpha F τ) ^ 3 ≠
        (cexp (2 * π * I * muDictSigma F τ) ^ 3) ^ n) ∧
      BaileyChain.qPochhammerInf (cexp (2 * π * I * muDictSigma F τ))
          (cexp (2 * π * I * muDictSigma F τ)) *
          g3 (cexp (2 * π * I * muDictAlpha F τ)) (cexp (2 * π * I * muDictSigma F τ)) =
        muDictTheta F τ +
          cexp (-3 * π * I * muDictAlpha F τ) *
            LerchSums.jacobiTheta (muDictSigma F τ) (3 * muDictSigma F τ) * muDictB F τ) ∧
    (muDictTheta .f τ = LerchSums.eta (3 * τ) ^ 4 / (2 * LerchSums.eta (6 * τ) ^ 2) ∧
      muDictTheta .chi τ = LerchSums.eta (3 * τ) ^ 4 / (2 * LerchSums.eta (6 * τ) ^ 2) ∧
      muDictTheta .phi τ =
        LerchSums.eta (3 * τ) ^ 2 * LerchSums.eta (6 * τ) / ((1 + I) * LerchSums.eta (12 * τ)) ∧
      muDictTheta .psi τ =
        cexp (2 * π * I * τ * (-9 / 8)) *
          (LerchSums.eta (12 * τ) ^ 2 * LerchSums.eta (6 * τ) / LerchSums.eta (3 * τ)) ∧
      muDictTheta .omega τ =
        cexp (2 * π * I * τ * (-3 / 4)) * (LerchSums.eta (6 * τ) ^ 4 / LerchSums.eta (3 * τ) ^ 2) ∧
      muDictTheta .rho τ =
        cexp (2 * π * I * τ * (-3 / 4)) * (LerchSums.eta (6 * τ) ^ 4 / LerchSums.eta (3 * τ) ^ 2) ∧
      muDictTheta .nu τ =
        cexp (2 * π * I * τ * (-3 / 8)) *
          (LerchSums.eta (3 * τ) ^ 3 * LerchSums.eta (12 * τ) / LerchSums.eta (6 * τ) ^ 2)) ∧
    (muDictB .f τ = 2 * LerchSums.lerchMu (1 / 2) τ (3 * τ) + cexp (π * I * τ / 4) ∧
      muDictB .chi τ =
        LerchSums.lerchMu (1 / 2) τ (3 * τ) + cexp (π * I / 3) * cexp (π * I * τ / 4) ∧
      muDictB .omega τ = 2 * cexp (2 * π * I * τ) * LerchSums.lerchMu (3 * τ) (2 * τ) (6 * τ) ∧
      muDictB .rho τ = cexp (2 * π * I * τ) * LerchSums.lerchMu (3 * τ) (2 * τ) (6 * τ)) ∧
    (∀ F : ThirdOrderName,
      (∃ (m : ℕ) (n : ℤ), 3 * muDictSigma F τ - 6 * muDictAlpha F τ =
          (m : ℂ) * (3 * muDictSigma F τ) + (n : ℂ)) ↔
        F = .f ∨ F = .chi ∨ F = .omega ∨ F = .rho) ∧
    (∀ F ∈ ([.phi, .psi, .nu] : List ThirdOrderName),
      ¬ ∃ m n : ℤ, 3 * muDictSigma F τ - 6 * muDictAlpha F τ =
        (m : ℂ) * (3 * muDictSigma F τ) + (n : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := thirdOrder_mu_representations_derived hτ
  refine ⟨h1, h2, h3, muDict_collapse_iff hτ, fun F hF ↦ ?_⟩
  rw [muDict_collapse_int_iff hτ]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl <;> decide

/-! ### Row 3.5.2: Clean `thirdOrderTheta_eq_unaryTheta` without unused `hz` -/

private lemma cexp_pi_int' (n : ℤ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = n * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Row 3.5.2 (clean).** `G₀ = e^{-πi/3} Θ_{1/3,1/2}`, `G₁ = -Θ_{1/6,0}`, `G₂ = Θ_{1/3,0}`
for all `z : ℂ`, dropping the unused `hz : 0 < z.im` from `thirdOrderTheta_eq_unaryTheta`. -/
theorem thirdOrderTheta_eq_unaryTheta_clean (z : ℂ) :
    thirdOrderTheta z 0 = cexp (-π * I / 3) * Theta (1 / 3) (1 / 2) z ∧
    thirdOrderTheta z 1 = -Theta (1 / 6) 0 z ∧
    thirdOrderTheta z 2 = Theta (1 / 3) 0 z := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [thirdOrderTheta, Theta, LerchSums.unaryTheta, LerchSums.unaryThetaTerm,
      Matrix.cons_val_zero]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← cexp_pi_int']
    push_cast
    rw [mul_comm (cexp _) _, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  · simp only [thirdOrderTheta, Theta, LerchSums.unaryTheta, LerchSums.unaryThetaTerm,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    refine tsum_congr fun n ↦ ?_
    push_cast
    congr 2
    ring
  · simp only [thirdOrderTheta, Theta, LerchSums.unaryTheta, LerchSums.unaryThetaTerm]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine tsum_congr fun n ↦ ?_
    push_cast
    congr 2
    ring

/-! ### Row 3.8.3: Holomorphy of `g̃` and `Δ_{1/2} = -ξ_{3/2} ξ_{1/2}` rewriting -/

/-- Each component of `g̃ = (G₁, G₀, -G₂)ᵀ` is holomorphic on `ℍ`. -/
theorem thirdOrderThetaTilde_differentiableOn (j : Fin 3) :
    DifferentiableOn ℂ (fun τ ↦ thirdOrderThetaTilde τ j) {τ : ℂ | 0 < τ.im} := by
  fin_cases j
  · exact thirdOrderTheta_differentiableOn 1
  · exact thirdOrderTheta_differentiableOn 0
  · exact (thirdOrderTheta_differentiableOn 2).neg

/-- On `ℍ`, `HarmonicMaass.xiOperator (1 / 2)` agrees with `ThirdOrder.xiHalf`. -/
theorem xiOperator_half_eq_xiHalf (h : ℂ → ℂ) (τ : ℂ) :
    HarmonicMaass.xiOperator (1 / 2) h τ = xiHalf h τ := by
  unfold HarmonicMaass.xiOperator xiHalf
  rw [← Real.sqrt_eq_rpow]

/-- `ξ_{3/2}` annihilates every function holomorphic on `ℍ`. -/
theorem xiOperator_threeHalves_eq_zero_of_holo {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {τ : ℂ | 0 < τ.im}) {τ : ℂ} (hτ : 0 < τ.im) :
    HarmonicMaass.xiOperator (3 / 2) h τ = 0 := by
  have huhp : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hbar : LerchSums.wirtingerUBar h τ = 0 :=
    LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hh.differentiableAt (huhp.mem_nhds hτ))
  simp [HarmonicMaass.xiOperator, hbar]

/-- **Row 3.8.3 (full form).** Bundles `thirdOrder_shadow` with:
* explicit holomorphy of the shadow `-2√6 g̃` on `ℍ` in `(i)`;
* the operator rewriting `Δ_{1/2} 𝐇 = -ξ_{3/2}(ξ_{1/2} 𝐇) = 0` in `(ii)`. -/
theorem thirdOrder_shadow_full :
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      xiHalf (fun w ↦ thirdOrderCompletion w j) τ =
          -2 * (Real.sqrt 6 : ℂ) * starRingEnd ℂ (thirdOrderThetaTilde (-starRingEnd ℂ τ) j) ∧
        -2 * (Real.sqrt 6 : ℂ) * starRingEnd ℂ (thirdOrderThetaTilde (-starRingEnd ℂ τ) j) =
          -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j) ∧
    (∀ j : Fin 3,
      DifferentiableOn ℂ (fun τ ↦ -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j)
        {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      LerchSums.wirtingerU (fun w ↦ (Real.sqrt w.im : ℂ) *
        LerchSums.wirtingerUBar (fun w' ↦ thirdOrderCompletion w' j) w) τ = 0 ∧
      HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun w ↦ thirdOrderCompletion w j) τ = 0 ∧
      -HarmonicMaass.xiOperator (3 / 2) (xiHalf (fun w ↦ thirdOrderCompletion w j)) τ = 0 ∧
      HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun w ↦ thirdOrderCompletion w j) τ =
        -HarmonicMaass.xiOperator (3 / 2) (HarmonicMaass.xiOperator (1 / 2) (fun w ↦ thirdOrderCompletion w j)) τ) ∧
    (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ∀ j : Fin 3,
      ‖thirdOrderCompletion τ j - ![cexp (-π * I * τ / 12), 0, 0] j‖ ≤ C) ∧
    (∀ j : Fin 3, ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
      ‖-2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j‖ ≤ C * Real.exp (-π * τ.im / 12)) ∧
    (∀ (j : Fin 3) (ξ : ℚ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ Ioc (0 : ℝ) (1 / 3),
      ‖-2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde ((ξ : ℂ) + v * I) j‖ ≤
        C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thirdOrder_shadow
  have hholo : ∀ j : Fin 3,
      DifferentiableOn ℂ (fun τ ↦ -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde τ j)
        {τ : ℂ | 0 < τ.im} :=
    fun j ↦ (thirdOrderThetaTilde_differentiableOn j).const_mul _
  refine ⟨h1, hholo, fun τ hτ j ↦ ?_, h3, h4, h5⟩
  have hxi_eq : ∀ w ∈ {z : ℂ | 0 < z.im},
      xiHalf (fun z ↦ thirdOrderCompletion z j) w =
        -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde w j :=
    fun w hw ↦ (h1 w hw j).1.trans (h1 w hw j).2
  have hxiOp_eq : ∀ w ∈ {z : ℂ | 0 < z.im},
      HarmonicMaass.xiOperator (1 / 2) (fun z ↦ thirdOrderCompletion z j) w =
        -2 * (Real.sqrt 6 : ℂ) * thirdOrderThetaTilde w j :=
    fun w hw ↦ (xiOperator_half_eq_xiHalf _ w).trans (hxi_eq w hw)
  have hxi_holo : DifferentiableOn ℂ (xiHalf (fun z ↦ thirdOrderCompletion z j))
      {z : ℂ | 0 < z.im} :=
    (hholo j).congr hxi_eq
  have hxiOp_holo : DifferentiableOn ℂ
      (HarmonicMaass.xiOperator (1 / 2) (fun z ↦ thirdOrderCompletion z j)) {z : ℂ | 0 < z.im} :=
    (hholo j).congr hxiOp_eq
  have hsmooth : ContDiffOn ℝ 2 (fun w ↦ thirdOrderCompletion w j) HarmonicMaass.uhp :=
    (thirdOrder_completion.1 j).of_le (by simp)
  have hlap0 : HarmonicMaass.hyperbolicLaplacian (1 / 2) (fun w ↦ thirdOrderCompletion w j) τ = 0 :=
    ((HarmonicMaass.hyperbolicLaplacian_factor (1 / 2) hsmooth).2.mpr hxiOp_holo) τ hτ
  have hxi3_half : -HarmonicMaass.xiOperator (3 / 2) (xiHalf (fun w ↦ thirdOrderCompletion w j)) τ = 0 := by
    rw [xiOperator_threeHalves_eq_zero_of_holo hxi_holo hτ, neg_zero]
  have hxi3_op : -HarmonicMaass.xiOperator (3 / 2)
      (HarmonicMaass.xiOperator (1 / 2) (fun w ↦ thirdOrderCompletion w j)) τ = 0 := by
    rw [xiOperator_threeHalves_eq_zero_of_holo hxiOp_holo hτ, neg_zero]
  exact ⟨h2 τ hτ j, hlap0, hxi3_half, by rw [hlap0, hxi3_op]⟩

end MockTheta.ThirdOrder

namespace MockTheta.LerchSums

/-! ### Row 3.6.1: ODE and limit at `∞` for `gaussian_over_linear` (`p2:lem:gaussrecall`) -/

private lemma setIntegral_Ioi_shift_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : ∫ u in Ioi x, f u = ∫ v in Ioi 0, f (x + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ x]
  congr 1; funext v
  simp only [indicator, mem_Ioi]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private noncomputable def gRayExt (r x : ℝ) : ℝ := Real.exp (-π * r ^ 2 * x) / Real.sqrt x

private lemma exp_neg_int_Ioi (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Ioi a) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) a

private lemma integrableOn_gRayExt {r : ℝ} (hr : r ≠ 0) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (gRayExt r) (Ioi c) := by
  have hb : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
  refine Integrable.mono' ((exp_neg_int_Ioi c hb).div_const (Real.sqrt c))
    ((by unfold gRayExt; fun_prop : Measurable (gRayExt r)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_))
  have hx' : c < x := hx
  have hq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [Real.norm_eq_abs, gRayExt, abs_of_nonneg (by positivity)]
  exact div_le_div₀ (Real.exp_pos _).le (le_of_eq (by ring_nf)) hq (Real.sqrt_le_sqrt hx'.le)

private lemma hasDerivAt_mRayExt {r : ℝ} (hr : r ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + s))
      (π * r ^ 2 * (∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + s₀)) -
        1 / Real.sqrt s₀) s₀ := by
  set c := s₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcs : c < s₀ := by linarith
  have hint := integrableOn_gRayExt hr hc0
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt (gRayExt r) x := fun x hx ↦ by
    unfold gRayExt
    exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-π * r ^ 2 * x)).continuousAt).div
      Real.continuous_sqrt.continuousAt (Real.sqrt_pos.2 hx).ne'
  have hPhi : HasDerivAt (fun s ↦ ∫ x in Ioi s, gRayExt r x) (-gRayExt r s₀) s₀ := by
    have heq : (fun s ↦ ∫ x in Ioi s, gRayExt r x) =ᶠ[𝓝 s₀]
        fun s ↦ (∫ x in Ioi c, gRayExt r x) - ∫ x in c..s, gRayExt r x := by
      filter_upwards [lt_mem_nhds hcs] with s hs
      rw [intervalIntegral.integral_of_le hs.le, ← Ioc_union_Ioi_eq_Ioi hs.le,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs.le))]
      ring
    have hii : IntervalIntegrable (gRayExt r) volume c s₀ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcs.le).2 (hint.mono_set Ioc_subset_Ioi_self)
    have hmeas : StronglyMeasurableAtFilter (gRayExt r) (𝓝 s₀) :=
      ContinuousOn.stronglyMeasurableAtFilter (isOpen_Ioi (a := (0 : ℝ)))
        (fun x hx ↦ (hcont x hx).continuousWithinAt) s₀ (by simpa using hs₀)
    exact ((intervalIntegral.integral_hasDerivAt_right hii hmeas (hcont s₀ hs₀)).const_sub
      (∫ x in Ioi c, gRayExt r x)).congr_of_eventuallyEq heq
  have hm : ∀ s, 0 < s → ∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + s) =
      Real.exp (π * r ^ 2 * s) * ∫ x in Ioi s, gRayExt r x := by
    intro s hs
    rw [setIntegral_Ioi_shift_ext (gRayExt r) s, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [gRayExt]
    rw [show s + t = t + s by ring, mul_div_assoc', ← Real.exp_add]; congr 2; ring
  have heq : (fun s ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + s)) =ᶠ[𝓝 s₀]
      fun s ↦ Real.exp (π * r ^ 2 * s) * ∫ x in Ioi s, gRayExt r x := by
    filter_upwards [lt_mem_nhds hs₀] with s hs using hm s hs
  have hd := ((hasDerivAt_id s₀).const_mul (π * r ^ 2)).exp.mul hPhi
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hm s₀ hs₀]
  simp only [id, mul_one, gRayExt]
  rw [show Real.exp (π * r ^ 2 * s₀) * -(Real.exp (-π * r ^ 2 * s₀) / Real.sqrt s₀) =
      -(Real.exp (π * r ^ 2 * s₀) * Real.exp (-π * r ^ 2 * s₀)) / Real.sqrt s₀ by ring,
    ← Real.exp_add, show π * r ^ 2 * s₀ + -π * r ^ 2 * s₀ = 0 by ring, Real.exp_zero]
  ring

/-- **Row 3.6.1 (`p2:lem:gaussrecall`, ODE and limit at `∞`).** For `r ∈ ℝ \ {0}`, let
`F(t) = ∫_ℝ e^{-πtw²} / (w - ir) dw` and `G(t) = π i r ∫_0^∞ e^{-πr²u} / √(u + t) du`.
Then:
1. `F(t) = G(t)` for all `t > 0`;
2. Both `F` and `G` solve the ODE `(-∂_t + π r²) H(t) = π i r / √t` for all `t > 0`;
3. `F(t) → 0` and `G(t) → 0` as `t → ∞`. -/
theorem gaussian_over_linear_ode {r : ℝ} (hr : r ≠ 0) :
    let F : ℝ → ℂ := fun t ↦ ∫ w : ℝ, cexp (-(π * t : ℂ) * (w : ℂ) ^ 2) / ((w : ℂ) - I * r)
    let G : ℝ → ℂ := fun t ↦
      π * I * r * ∫ u in Ioi (0 : ℝ), ((Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t) : ℝ) : ℂ)
    (∀ t : ℝ, 0 < t → F t = G t) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt F (π * r ^ 2 * F t - π * I * r / Real.sqrt t) t ∧
      -deriv F t + π * r ^ 2 * F t = π * I * r / Real.sqrt t) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt G (π * r ^ 2 * G t - π * I * r / Real.sqrt t) t ∧
      -deriv G t + π * r ^ 2 * G t = π * I * r / Real.sqrt t) ∧
    Tendsto F atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 0) := by
  intro F G
  have hFG : ∀ t : ℝ, 0 < t → F t = G t := by
    intro t ht
    have hτ : 0 < ((t : ℂ) * I).im := by simpa using ht
    have h := gaussian_over_linear (r := -r) (neg_ne_zero.mpr hr) hτ
    have hL : ∫ w : ℝ, cexp (π * I * ((t : ℂ) * I) * (w : ℂ) ^ 2) / ((w : ℂ) + I * (-r : ℝ)) =
        F t := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      have hexp : π * I * ((t : ℂ) * I) * (w : ℂ) ^ 2 = -(π * t : ℂ) * (w : ℂ) ^ 2 := by
        linear_combination (π * (t : ℂ) * (w : ℂ) ^ 2) * I_sq
      have hden : (w : ℂ) + I * ((-r : ℝ) : ℂ) = (w : ℂ) - I * r := by push_cast; ring
      rw [hexp, hden]
    have hR : -π * ((-r : ℝ) : ℂ) * verticalRayIntegral
        (fun z ↦ cexp (π * I * ((-r : ℝ) : ℂ) ^ 2 * z) /
          sqrtBranch (-I * (z + (t : ℂ) * I))) 0 = G t := by
      simp only [G, verticalRayIntegral]
      have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := by
        intro x hx
        rw [sqrtBranch_eq_exp (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
          show ((Real.log x : ℝ) : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
        congr 1; ring
      have hint : ∫ u in Ioi (0 : ℝ), cexp (π * I * ((-r : ℝ) : ℂ) ^ 2 * (0 + u * I)) /
            sqrtBranch (-I * ((0 + u * I) + (t : ℂ) * I)) =
          ∫ u in Ioi (0 : ℝ), ((Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu' : (0 : ℝ) < u := hu
        have h1 : -I * ((0 + (u : ℂ) * I) + (t : ℂ) * I) = ((u + t : ℝ) : ℂ) := by
          push_cast; linear_combination (-(u : ℂ) - t) * I_sq
        have h2 : cexp (π * I * ((-r : ℝ) : ℂ) ^ 2 * (0 + (u : ℂ) * I)) =
            ((Real.exp (-π * r ^ 2 * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast
          linear_combination (π * (r : ℂ) ^ 2 * u) * I_sq
        rw [h1, h2, hsqrt_pos (u + t) (by linarith)]
        push_cast; ring
      rw [hint]; push_cast; ring
    rw [← hL, h, hR]
  have hGd : ∀ t : ℝ, 0 < t → HasDerivAt G (π * r ^ 2 * G t - π * I * r / Real.sqrt t) t := by
    intro t ht
    have hGeq : G = fun s ↦ π * I * r *
        ((∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + s) : ℝ) : ℂ) := by
      funext s; simp only [G, integral_complex_ofReal]
    rw [hGeq]
    refine (((hasDerivAt_mRayExt hr ht).ofReal_comp).const_mul (π * I * r)).congr_deriv ?_
    push_cast; ring
  have hFd : ∀ t : ℝ, 0 < t → HasDerivAt F (π * r ^ 2 * F t - π * I * r / Real.sqrt t) t := by
    intro t ht
    have heq : F =ᶠ[𝓝 t] G := by
      filter_upwards [lt_mem_nhds ht] with s hs using hFG s hs
    rw [hFG t ht]
    exact (hGd t ht).congr_of_eventuallyEq heq
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hb : 0 < π * r ^ 2 := by have := sq_pos_of_ne_zero hr; positivity
    have hbd : ∀ t : ℝ, 0 < t → ‖G t‖ ≤ (1 / |r|) * (Real.sqrt t)⁻¹ := by
      intro t ht
      have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
      set m := ∫ u in Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t)
      have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
      have hmle : m ≤ (1 / Real.sqrt t) * (1 / (π * r ^ 2)) := by
        have hexp := integral_exp_mul_Ioi (a := -(π * r ^ 2)) (by linarith) 0
        simp only [mul_zero, Real.exp_zero] at hexp
        have hpt : ∀ u ∈ Ioi (0 : ℝ), Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t) ≤
            (1 / Real.sqrt t) * Real.exp (-(π * r ^ 2) * u) := by
          intro u hu
          have hu' : (0 : ℝ) < u := hu
          calc Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t)
              ≤ Real.exp (-π * r ^ 2 * u) / Real.sqrt t :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le hq (Real.sqrt_le_sqrt (by linarith))
            _ = _ := by ring_nf
        calc m ≤ ∫ u in Ioi (0 : ℝ), (1 / Real.sqrt t) * Real.exp (-(π * r ^ 2) * u) := by
              refine setIntegral_mono_on ?_ ((exp_neg_int_Ioi 0 hb).const_mul _)
                measurableSet_Ioi hpt
              refine Integrable.mono' ((exp_neg_int_Ioi 0 hb).const_mul (1 / Real.sqrt t))
                ((by fun_prop : Measurable fun u : ℝ ↦
                  Real.exp (-π * r ^ 2 * u) / Real.sqrt (u + t)).aestronglyMeasurable)
                ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_))
              have hu' : (0 : ℝ) < u := hu
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact hpt u hu
          _ = _ := by rw [integral_const_mul, hexp]; ring
      have hGm : G t = π * I * r * (m : ℂ) := by simp only [G, m, integral_complex_ofReal]
      rw [hGm, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, abs_of_nonneg hm0, mul_one]
      have hr' : 0 < |r| := abs_pos.2 hr
      calc π * |r| * m ≤ π * |r| * ((1 / Real.sqrt t) * (1 / (π * r ^ 2))) := by gcongr
        _ = (1 / |r|) * (Real.sqrt t)⁻¹ := by
          have : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
          rw [this]; field_simp
    have hlim0 : Tendsto (fun t : ℝ ↦ (1 / |r|) * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto Real.sqrt atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
          (le_max_left b 0).trans (by
            rw [← Real.sqrt_sq (le_max_right b 0)]
            exact Real.sqrt_le_sqrt hx)⟩
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (1 / |r|)
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hbd t ht
  have hFlim : Tendsto F atTop (𝓝 0) :=
    hGlim.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hFG t ht).symm)
  refine ⟨hFG, fun t ht ↦ ⟨hFd t ht, ?_⟩, fun t ht ↦ ⟨hGd t ht, ?_⟩, hFlim, hGlim⟩
  · rw [(hFd t ht).deriv]; ring
  · rw [(hGd t ht).deriv]; ring

end MockTheta.LerchSums

/-! ## Indefinite theta series: Row 4.4.1 (`indefThetaZ_*` clean versions + joint continuity) -/

namespace MockTheta.IndefiniteTheta

open Matrix

section IndefiniteThetaClean

variable {r : ℕ}

private lemma bc_add_right (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A x (y + z) = bilinFormC A x y + bilinFormC A x z := by
  simp [bilinFormC, mulVec_add, dotProduct_add]

private lemma bc_sub_left (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A (x - y) z = bilinFormC A x z - bilinFormC A y z := by
  simp [bilinFormC, sub_dotProduct]

private lemma bc_sub_right (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A x (y - z) = bilinFormC A x y - bilinFormC A x z := by
  simp [bilinFormC, mulVec_sub, dotProduct_sub]

private lemma bc_smul_right (A : Matrix (Fin r) (Fin r) ℤ) (t : ℂ) (x z : Fin r → ℂ) :
    bilinFormC A x (t • z) = t * bilinFormC A x z := by
  simp [bilinFormC, mulVec_smul, dotProduct_smul]

private lemma bc_neg_left (A : Matrix (Fin r) (Fin r) ℤ) (x z : Fin r → ℂ) :
    bilinFormC A (-x) z = -bilinFormC A x z := by
  simp [bilinFormC]

private lemma bc_neg_right (A : Matrix (Fin r) (Fin r) ℤ) (x z : Fin r → ℂ) :
    bilinFormC A x (-z) = -bilinFormC A x z := by
  simp [bilinFormC, mulVec_neg]

private lemma bc_comm (F : IndefForm r) (x y : Fin r → ℂ) :
    bilinFormC F.A x y = bilinFormC F.A y x := by
  have hs : (F.A.map (Int.cast : ℤ → ℂ))ᵀ = F.A.map (Int.cast : ℤ → ℂ) := by
    rw [← transpose_map, F.isSymm.eq]
  simp only [bilinFormC]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

private lemma qc_eq (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℂ) :
    quadFormC A x = bilinFormC A x x / 2 := by
  simp only [quadFormC]; ring

private lemma bc_ofReal (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    bilinFormC A (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) = (bilinForm A x y : ℂ) := by
  simp only [bilinFormC, bilinForm, dotProduct, mulVec, Matrix.map_apply]
  push_cast; rfl

private lemma qc_ofReal (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℝ) :
    quadFormC A (fun i ↦ (x i : ℂ)) = (quadForm A x : ℂ) := by
  rw [quadFormC, bc_ofReal, quadForm]
  simp only [bilinForm]; push_cast; ring

private lemma charA_add_real' (z : Fin r → ℂ) (τ : ℂ) (μ : Fin r → ℝ) :
    charA (fun i ↦ z i + (μ i : ℂ)) τ = charA z τ := by
  funext i; simp [charA]

private lemma indefWeight_neg' (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ ν : Fin r → ℝ) (τ : ℂ) :
    indefWeight A c₁ c₂ (-ν) τ = -indefWeight A c₁ c₂ ν τ := by
  have h : ∀ c, indefWeightSingle A c (-ν) τ = -indefWeightSingle A c ν τ := by
    intro c
    have hb : bilinForm A c (-ν) = -bilinForm A c ν := by simp [bilinForm, mulVec_neg]
    simp only [indefWeightSingle, hb]
    split_ifs
    · rw [← MockTheta.LerchSums.errE_neg]; congr 1; push_cast; ring
    · rw [Real.sign_neg]; push_cast; ring
  rw [indefWeight, indefWeight, h, h]; ring

private lemma indefWeight_im' (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ ν : Fin r → ℝ) {τ τ' : ℂ}
    (h : τ.im = τ'.im) : indefWeight A c₁ c₂ ν τ = indefWeight A c₁ c₂ ν τ' := by
  simp only [indefWeight, indefWeightSingle, h]

private lemma cexp_two_pi_I_int' (k : ℤ) : cexp (2 * π * I * (k : ℂ)) = 1 := by
  rw [show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma indefThetaZ_add_dual' (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ)
    {μ : Fin r → ℝ} (hμ : μ ∈ dualLattice F.A) :
    indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (μ i : ℂ)) τ = indefThetaZ F.A c₁ c₂ z τ := by
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := hμ
  have hB : bilinForm F.A (fun i ↦ (n i : ℝ)) μ = ((∑ i, n i * m i : ℤ) : ℝ) := by
    simp only [bilinForm, hm, dotProduct]; push_cast; rfl
  have hE : bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + (μ i : ℂ)) =
      bilinFormC F.A (fun i ↦ (n i : ℂ)) z + ((∑ i, n i * m i : ℤ) : ℂ) := by
    have e : (fun i ↦ z i + (μ i : ℂ)) = z + fun i ↦ (μ i : ℂ) := rfl
    rw [e, bc_add_right, show (fun i ↦ (n i : ℂ)) = fun i ↦ ((n i : ℝ) : ℂ) by simp,
      bc_ofReal, hB]
    push_cast; rfl
  simp only [indefThetaZTerm]
  rw [charA_add_real', hE, mul_add, ← add_assoc, Complex.exp_add, cexp_two_pi_I_int', mul_one]

/-- **Row 4.4.1(2) (clean).** Elliptic transformation of `ϑ^{c₁,c₂}_A` dropping the unused cone
and domain hypotheses `hc₀, hc₁, hc₂, hz` (only `0 < τ.im` is used). -/
theorem indefThetaZ_elliptic_clean (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) {z : Fin r → ℂ} {τ : ℂ}
    (hτ : 0 < τ.im) (lam : Fin r → ℤ) {μ : Fin r → ℝ} (hμ : μ ∈ dualLattice F.A) :
    indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (lam i : ℂ) * τ + (μ i : ℂ)) τ =
      cexp (-2 * π * I * (F.Q (fun i ↦ (lam i : ℝ)) : ℂ) * τ -
          2 * π * I * bilinFormC F.A z (fun i ↦ (lam i : ℂ))) *
        indefThetaZ F.A c₁ c₂ z τ := by
  have e1 : (fun i ↦ z i + (lam i : ℂ) * τ + (μ i : ℂ)) =
      fun i ↦ (fun i ↦ z i + (lam i : ℂ) * τ) i + (μ i : ℂ) := rfl
  rw [e1, indefThetaZ_add_dual' F c₁ c₂ _ τ hμ]
  set z' : Fin r → ℂ := fun i ↦ z i + (lam i : ℂ) * τ
  rw [indefThetaZ, ← (Equiv.subRight lam).tsum_eq, indefThetaZ, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  set X : Fin r → ℂ := fun i ↦ (m i : ℂ)
  set L : Fin r → ℂ := fun i ↦ (lam i : ℂ)
  have hcA : charA z' τ = charA z τ + fun i ↦ (lam i : ℝ) := by
    funext i; simp only [charA, z', Pi.add_apply, add_im, mul_im, intCast_re, intCast_im, zero_mul,
      add_zero]
    field_simp [hτ.ne']
  have hν : (fun i ↦ (((Equiv.subRight lam) m) i : ℝ)) + charA z' τ =
      (fun i ↦ (m i : ℝ)) + charA z τ := by
    rw [hcA]; funext i; simp
  have hXL : (fun i ↦ ((((Equiv.subRight lam) m) i : ℤ) : ℂ)) = X - L := by
    funext i; simp [X, L]
  have hz' : z' = z + τ • L := by funext i; simp [z', L]; ring
  have hQ : quadFormC F.A (X - L) = quadFormC F.A X - bilinFormC F.A X L + quadFormC F.A L := by
    rw [qc_eq, qc_eq, qc_eq, bc_sub_left, bc_sub_right, bc_sub_right, bc_comm F L X]; ring
  have hB : bilinFormC F.A (X - L) (z + τ • L) = bilinFormC F.A X z + τ * bilinFormC F.A X L -
      bilinFormC F.A L z - τ * (2 * quadFormC F.A L) := by
    rw [bc_sub_left, bc_add_right, bc_add_right, bc_smul_right, bc_smul_right, qc_eq]; ring
  have hQL : ((F.Q fun i ↦ (lam i : ℝ)) : ℂ) = quadFormC F.A L := by
    rw [show L = fun i ↦ ((lam i : ℝ) : ℂ) by simp [L], qc_ofReal]; rfl
  have hexp : 2 * π * I * (quadFormC F.A X - bilinFormC F.A X L + quadFormC F.A L) * τ +
      2 * π * I * (bilinFormC F.A X z + τ * bilinFormC F.A X L - bilinFormC F.A L z -
        τ * (2 * quadFormC F.A L)) =
      (-2 * π * I * quadFormC F.A L * τ - 2 * π * I * bilinFormC F.A L z) +
        (2 * π * I * quadFormC F.A X * τ + 2 * π * I * bilinFormC F.A X z) := by ring
  simp only [indefThetaZTerm]
  rw [hν, hXL, hz', hQ, hB, hQL, bc_comm F z L, hexp, Complex.exp_add]
  ring

/-- **Row 4.4.1(3) (clean).** Oddness `ϑ(-z; τ) = -ϑ(z; τ)` dropping all unused cone and domain
hypotheses. -/
theorem indefThetaZ_neg_clean (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) :
    indefThetaZ F.A c₁ c₂ (-z) τ = -indefThetaZ F.A c₁ c₂ z τ := by
  rw [indefThetaZ, ← (Equiv.neg _).tsum_eq, indefThetaZ, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hcA : charA (-z) τ = -charA z τ := by funext i; simp [charA, neg_div]
  have hν : (fun i ↦ (((Equiv.neg _) n) i : ℝ)) + charA (-z) τ =
      -((fun i ↦ (n i : ℝ)) + charA z τ) := by
    rw [hcA]; funext i; simp; ring
  have hX : (fun i ↦ ((((Equiv.neg (Fin r → ℤ)) n) i : ℤ) : ℂ)) = -fun i ↦ (n i : ℂ) := by
    funext i; simp
  simp only [indefThetaZTerm]
  rw [hν, hX, indefWeight_neg', qc_eq, qc_eq, bc_neg_left, bc_neg_right, bc_neg_left,
    bc_neg_right, neg_neg, neg_neg]
  ring

private lemma quadForm_sub_half_diag' (F : IndefForm r) (n : Fin r → ℤ) :
    ∃ k : ℤ, quadForm F.A (fun i ↦ (n i : ℝ)) - (1 / 2) * ∑ i, (n i : ℝ) * F.A i i = k := by
  set U : Matrix (Fin r) (Fin r) ℤ := fun i j ↦ if i ≤ j then F.A i j else 0
  have hA : ∀ i j, F.A i j = U i j + U j i - if i = j then F.A i i else 0 := by
    intro i j
    simp only [U]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, not_le.2 h, h.ne]
    · simp
    · simp [h.le, not_le.2 h, h.ne', F.isSymm.apply j i]
  have hsum : ∑ i, ∑ j, n i * F.A i j * n j =
      2 * ∑ i, ∑ j, n i * U i j * n j - ∑ i, F.A i i * n i ^ 2 := by
    have h1 : ∑ i, ∑ j, n i * F.A i j * n j = ∑ i, ∑ j, n i * U i j * n j +
        ∑ i, ∑ j, n i * U j i * n j - ∑ i, ∑ j, n i * (if i = j then F.A i i else 0) * n j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA i j]; ring
    have h2 : ∑ i, ∑ j, n i * U j i * n j = ∑ i, ∑ j, n i * U i j * n j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : ∑ i, ∑ j, n i * (if i = j then F.A i i else 0) * n j =
        ∑ i, F.A i i * n i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [h1, h2, h3]; ring
  have heven : ∀ i, ∃ t : ℤ, n i * (n i + 1) = 2 * t := by
    intro i; obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n i); exact ⟨t, by rw [ht]; ring⟩
  choose t ht using heven
  refine ⟨∑ i, ∑ j, n i * U i j * n j - ∑ i, F.A i i * t i, ?_⟩
  have hQ : quadForm F.A (fun i ↦ (n i : ℝ)) =
      (1 / 2) * ((∑ i, ∑ j, n i * F.A i j * n j : ℤ) : ℝ) := by
    simp only [quadForm, dotProduct, mulVec, Matrix.map_apply]
    push_cast; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQ, hsum]
  have ht' : ∀ i, ((n i : ℝ) * (n i + 1)) = 2 * t i := fun i ↦ by exact_mod_cast ht i
  push_cast
  have e : ∑ i, (F.A i i : ℝ) * (n i : ℝ) ^ 2 =
      2 * ∑ i, (F.A i i : ℝ) * t i - ∑ i, (n i : ℝ) * F.A i i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (F.A i i : ℝ) * ht' i
  rw [e]; ring

private lemma indefThetaZ_T1' (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) :
    indefThetaZ F.A c₁ c₂ z (τ + 1) =
      indefThetaZ F.A c₁ c₂
        (fun i ↦ z i + ((((F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F.A) i / 2 : ℝ) : ℂ)) τ := by
  set M := F.A.map (Int.cast : ℤ → ℝ)
  set v := M⁻¹ *ᵥ diagVec F.A
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  have hMv : M *ᵥ v = diagVec F.A := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine tsum_congr fun n ↦ ?_
  have hcA : charA z (τ + 1) = charA z τ := by funext i; simp [charA]
  set nR : Fin r → ℝ := fun i ↦ (n i : ℝ)
  have hn : (fun i ↦ (n i : ℂ)) = fun i ↦ (nR i : ℂ) := by simp [nR]
  have hBv : bilinForm F.A nR v = ∑ i, (n i : ℝ) * F.A i i := by
    simp only [bilinForm]; rw [hMv]; simp [dotProduct, diagVec, nR]
  obtain ⟨k, hk⟩ := quadForm_sub_half_diag' F n
  have hB : bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) =
      bilinFormC F.A (fun i ↦ (n i : ℂ)) z +
        (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) := by
    have e : (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) = z + fun i ↦ (((1 / 2 : ℝ) • v) i : ℂ) := by
      funext i; simp; ring
    have hB2 : bilinForm F.A nR ((1 / 2 : ℝ) • v) = (1 / 2) * bilinForm F.A nR v := by
      simp [bilinForm, mulVec_smul, dotProduct_smul]
    rw [e, bc_add_right, hn, bc_ofReal, hB2, hBv]
  have hQ : quadFormC F.A (fun i ↦ (n i : ℂ)) =
      (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + (k : ℂ) := by
    have hk' : quadForm F.A nR = (1 / 2) * ∑ i, (n i : ℝ) * F.A i i + k := by
      have := hk; simp only [nR] at this ⊢; linarith
    rw [hn, qc_ofReal, hk']; push_cast; ring
  have hexp : cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * (τ + 1) +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z) =
      cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * τ +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ))) := by
    rw [hB, hQ]
    have : 2 * π * I * ((((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + k) * (τ + 1) +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z =
        (2 * π * I * ((((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + k) * τ +
        2 * π * I * (bilinFormC F.A (fun i ↦ (n i : ℂ)) z +
          (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ))) + 2 * π * I * (k : ℂ) := by ring
    rw [this, Complex.exp_add, cexp_two_pi_I_int', mul_one]
  simp only [indefThetaZTerm]
  rw [charA_add_real', hcA, indefWeight_im' F.A c₁ c₂ _ (show (τ + 1).im = τ.im by simp), hexp]

/-- **Row 4.4.1(6) (clean).** `T`-transformation of `ϑ^{c₁,c₂}_A` dropping all unused cone and
domain hypotheses. -/
theorem indefThetaZ_T_clean (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) :
    let v : Fin r → ℝ := (F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F.A
    indefThetaZ F.A c₁ c₂ z (τ + 1) =
        indefThetaZ F.A c₁ c₂ (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) τ ∧
      indefThetaZ F.A c₁ c₂ z (τ + 2) = indefThetaZ F.A c₁ c₂ z τ ∧
      ((∀ i, Even (F.A i i)) →
        indefThetaZ F.A c₁ c₂ z (τ + 1) = indefThetaZ F.A c₁ c₂ z τ) := by
  intro v
  set M := F.A.map (Int.cast : ℤ → ℝ)
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  have hMv : M *ᵥ v = diagVec F.A := by
    simp only [v]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := indefThetaZ_T1' F c₁ c₂ z τ
  refine ⟨h1, ?_, fun heven ↦ ?_⟩
  · have hv : v ∈ dualLattice F.A := ⟨fun i ↦ F.A i i, by rw [hMv]; rfl⟩
    rw [show τ + 2 = (τ + 1) + 1 by ring, indefThetaZ_T1' F c₁ c₂ z (τ + 1), indefThetaZ_T1']
    have e : (fun i ↦ (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) i + ((v i / 2 : ℝ) : ℂ)) =
        fun i ↦ z i + (v i : ℂ) := by funext i; push_cast; ring
    rw [e, indefThetaZ_add_dual' F c₁ c₂ z τ hv]
  · have hv2 : (fun i ↦ v i / 2) ∈ dualLattice F.A := by
      choose k hk using heven
      refine ⟨k, ?_⟩
      have : (fun i ↦ v i / 2) = (1 / 2 : ℝ) • v := by funext i; simp; ring
      rw [this, mulVec_smul, hMv]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, diagVec, hk i]; push_cast; ring
    rw [h1]
    exact indefThetaZ_add_dual' F c₁ c₂ z τ hv2

end IndefiniteThetaClean

section IndefiniteThetaJointContinuity

variable {r : ℕ}

open MockTheta.LerchSums (betaFn)

private lemma continuous_Q' (F : IndefForm r) : Continuous fun x ↦ F.Q x := by
  change Continuous fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x)
  exact continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))

private lemma continuous_B_joint' (F : IndefForm r) :
    Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ F.B p.1 p.2 := by
  change Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦
    p.1 ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ p.2
  exact continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)

private lemma continuous_B_right'' (F : IndefForm r) (c : Fin r → ℝ) :
    Continuous fun x ↦ F.B x c :=
  (continuous_B_joint' F).comp (continuous_id.prodMk continuous_const)

private lemma isOpen_coneCQ' (F : IndefForm r) (c₀ : Fin r → ℝ) : IsOpen (coneCQ F.A c₀) :=
  (isOpen_lt (continuous_Q' F) continuous_const).inter
    (isOpen_lt (continuous_B_right'' F c₀) continuous_const)

private lemma continuousOn_charA' :
    ContinuousOn (fun p : (Fin r → ℂ) × ℂ ↦ charA p.1 p.2) (univ ×ˢ {τ : ℂ | 0 < τ.im}) := by
  refine continuousOn_pi.2 fun i ↦ ?_
  have h1 : ContinuousOn (fun p : (Fin r → ℂ) × ℂ ↦ (p.1 i).im) (univ ×ˢ {τ : ℂ | 0 < τ.im}) :=
    (Complex.continuous_im.comp ((continuous_apply i).comp continuous_fst)).continuousOn
  have h2 : ContinuousOn (fun p : (Fin r → ℂ) × ℂ ↦ p.2.im) (univ ×ˢ {τ : ℂ | 0 < τ.im}) :=
    (Complex.continuous_im.comp continuous_snd).continuousOn
  exact h1.div h2 fun p hp ↦ (hp.2 : 0 < p.2.im).ne'

private lemma continuous_sum' {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum' {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_quadForm (A : Matrix (Fin r) (Fin r) ℤ) :
    Continuous (quadForm A) := by
  have hsum : Continuous
      (fun c : Fin r → ℝ ↦ ∑ i : Fin r, c i * ∑ j : Fin r, (A i j : ℝ) * c j) := by
    refine continuous_sum' Finset.univ fun i _ ↦ ?_
    have hinner : Continuous (fun c : Fin r → ℝ ↦ ∑ j : Fin r, (A i j : ℝ) * c j) :=
      continuous_sum' Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact (continuous_apply i).mul hinner
  have hEq : quadForm A =
      fun c ↦ (1 / 2 : ℝ) * ∑ i : Fin r, c i * ∑ j : Fin r, (A i j : ℝ) * c j := by
    funext c
    simp [quadForm, dotProduct, mulVec, Matrix.map_apply]
  rw [hEq]
  exact continuous_const.mul hsum

private lemma continuousOn_weightArg_gen {α : Type*} [TopologicalSpace α]
    (F : IndefForm r) (n : Fin r → ℤ)
    (c : α → Fin r → ℝ) (z : α → Fin r → ℂ) (τ : α → ℂ)
    (hc : Continuous c) (hz : Continuous z) (hτ : Continuous τ)
    (S : Set α) (hSQ : ∀ x ∈ S, quadForm F.A (c x) < 0) (hSτ : ∀ x ∈ S, 0 < (τ x).im) :
    ContinuousOn
      (fun x ↦ ((bilinForm F.A (c x) ((fun i ↦ (n i : ℝ)) + charA (z x) (τ x)) /
        Real.sqrt (-quadForm F.A (c x)) * Real.sqrt (τ x).im : ℝ) : ℂ)) S := by
  have hB : ContinuousOn (fun x ↦ bilinForm F.A (c x) ((fun i ↦ (n i : ℝ)) + charA (z x) (τ x))) S := by
    have hsum : ContinuousOn
        (fun x ↦ ∑ i : Fin r, c x i * ∑ j : Fin r, (F.A i j : ℝ) * ((n j : ℝ) + (z x j).im / (τ x).im)) S := by
      refine continuousOn_sum' Finset.univ fun i _ ↦ ?_
      have h1 : ContinuousOn (fun x ↦ c x i) S := ((continuous_apply i).comp hc).continuousOn
      have hinner : ContinuousOn
          (fun x ↦ ∑ j : Fin r, (F.A i j : ℝ) * ((n j : ℝ) + (z x j).im / (τ x).im)) S := by
        refine continuousOn_sum' Finset.univ fun j _ ↦ ?_
        have h2 : ContinuousOn (fun x ↦ (z x j).im) S :=
          (Complex.continuous_im.comp ((continuous_apply j).comp hz)).continuousOn
        have h3 : ContinuousOn (fun x ↦ (τ x).im) S := (Complex.continuous_im.comp hτ).continuousOn
        exact continuousOn_const.mul (continuousOn_const.add (h2.div h3 fun x hx ↦ (hSτ x hx).ne'))
      exact h1.mul hinner
    refine hsum.congr fun x _ ↦ ?_
    simp [bilinForm, dotProduct, mulVec, Matrix.map_apply, Pi.add_apply, charA]
  have hQ : ContinuousOn (fun x ↦ quadForm F.A (c x)) S :=
    ((continuous_quadForm F.A).comp hc).continuousOn
  have hden : ContinuousOn (fun x ↦ Real.sqrt (-quadForm F.A (c x))) S :=
    Real.continuous_sqrt.comp_continuousOn' hQ.neg
  have hsq : ContinuousOn (fun x ↦ Real.sqrt (τ x).im) S :=
    (Real.continuous_sqrt.comp (Complex.continuous_im.comp hτ)).continuousOn
  have hdiv : ContinuousOn
      (fun x ↦ bilinForm F.A (c x) ((fun i ↦ (n i : ℝ)) + charA (z x) (τ x)) /
        Real.sqrt (-quadForm F.A (c x))) S :=
    hB.div hden fun x hx ↦ (Real.sqrt_pos.2 (by linarith [hSQ x hx])).ne'
  exact Complex.continuous_ofReal.comp_continuousOn' (hdiv.mul hsq)

private lemma continuousOn_weightSingle_joint (F : IndefForm r) (n : Fin r → ℤ) :
    ContinuousOn
      (fun p : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
        indefWeightSingle F.A p.1 ((fun i ↦ (n i : ℝ)) + charA p.2.1 p.2.2) p.2.2)
      ({c | F.Q c < 0} ×ˢ (univ ×ˢ {τ : ℂ | 0 < τ.im})) := by
  have harg := continuousOn_weightArg_gen F n
    (fun p : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦ p.1)
    (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    ({c | F.Q c < 0} ×ˢ (univ ×ˢ {τ : ℂ | 0 < τ.im}))
    (fun _ hp ↦ hp.1) (fun _ hp ↦ hp.2.2)
  refine (MockTheta.LerchSums.errE_differentiable.continuous.comp_continuousOn' harg).congr
    fun p hp ↦ ?_
  have hc : quadForm F.A p.1 < 0 := hp.1
  simp only [indefWeightSingle, hc, ↓reduceIte]

private lemma continuousOn_indefThetaZTerm_joint (F : IndefForm r) (n : Fin r → ℤ) :
    ContinuousOn
      (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
        indefThetaZTerm F.A p.1.1 p.1.2 p.2.1 p.2.2 n)
      (({c | F.Q c < 0} ×ˢ {c | F.Q c < 0}) ×ˢ (univ ×ˢ {τ : ℂ | 0 < τ.im})) := by
  let S : Set (((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ)) :=
    ({c | F.Q c < 0} ×ˢ {c | F.Q c < 0}) ×ˢ (univ ×ˢ {τ : ℂ | 0 < τ.im})
  have hw1 : ContinuousOn
      ((fun q : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
        indefWeightSingle F.A q.1 ((fun i ↦ (n i : ℝ)) + charA q.2.1 q.2.2) q.2.2) ∘
        (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦ (p.1.1, p.2))) S :=
    (continuousOn_weightSingle_joint F n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  have hw2 : ContinuousOn
      ((fun q : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
        indefWeightSingle F.A q.1 ((fun i ↦ (n i : ℝ)) + charA q.2.1 q.2.2) q.2.2) ∘
        (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦ (p.1.2, p.2))) S :=
    (continuousOn_weightSingle_joint F n).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨hp.1.2, hp.2⟩
  have hB : Continuous fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      bilinFormC F.A (fun i ↦ (n i : ℂ)) p.2.1 := by
    change Continuous fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      (fun i ↦ (n i : ℂ)) ⬝ᵥ (F.A.map (Int.cast : ℤ → ℂ)) *ᵥ p.2.1
    exact continuous_const.dotProduct
      (continuous_const.matrix_mulVec (continuous_fst.comp continuous_snd))
  have hexp : Continuous fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * p.2.2 +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) p.2.1) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (continuous_snd.comp continuous_snd)).add
        (continuous_const.mul hB))
  have hmul : ContinuousOn
      (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
        (indefWeightSingle F.A p.1.1 ((fun i ↦ (n i : ℝ)) + charA p.2.1 p.2.2) p.2.2 -
          indefWeightSingle F.A p.1.2 ((fun i ↦ (n i : ℝ)) + charA p.2.1 p.2.2) p.2.2) *
          cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * p.2.2 +
            2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) p.2.1)) S :=
    (hw1.sub hw2).mul hexp.continuousOn
  exact hmul.congr fun p _ ↦ by simp only [indefThetaZTerm, indefWeight]

private lemma norm_indefThetaZTerm' (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) (n : Fin r → ℤ) :
    ‖indefThetaZTerm F.A c₁ c₂ z τ n‖ =
      ‖indefWeight F.A c₁ c₂ ((fun i ↦ (n i : ℝ)) + charA z τ) τ‖ *
        (Real.exp (2 * π * τ.im * F.Q (charA z τ)) *
          Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + charA z τ) * τ.im)) := by
  have bilin_sum : ∀ (x y : Fin r → ℝ), bilinForm F.A x y = ∑ i, ∑ j, x i * (F.A i j : ℝ) * y j := by
    intro x y; simp only [bilinForm, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have bilinC_sum : ∀ (x y : Fin r → ℂ),
      bilinFormC F.A x y = ∑ i, ∑ j, x i * (F.A i j : ℂ) * y j := by
    intro x y; simp only [bilinFormC, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [indefThetaZTerm, norm_mul, Complex.norm_exp, ← Real.exp_add]
  congr 2
  set nR : Fin r → ℝ := fun i ↦ (n i : ℝ)
  set a := charA z τ with ha
  have hQ : quadFormC F.A (fun i ↦ (n i : ℂ)) = (F.Q nR : ℂ) := by
    rw [show (fun i ↦ (n i : ℂ)) = fun i ↦ (nR i : ℂ) from rfl, qc_ofReal]; rfl
  have hBim : (bilinFormC F.A (fun i ↦ (n i : ℂ)) z).im = τ.im * F.B nR a := by
    rw [bilinC_sum, Complex.im_sum]
    simp only [Complex.im_sum, IndefForm.B, bilin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_im, mul_re, intCast_re, intCast_im, zero_mul, add_zero, mul_zero, sub_zero, nR,
      ha, charA]
    field_simp
  have hQa : F.Q (nR + a) = F.Q nR + F.Q a + F.B nR a := by
    have hcomm : F.B a nR = F.B nR a := by
      have hs : (F.A.map (Int.cast : ℤ → ℝ))ᵀ = F.A.map (Int.cast : ℤ → ℝ) := by
        rw [← transpose_map, F.isSymm.eq]
      simp only [IndefForm.B, bilinForm]
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
    have h1 : F.B (nR + a) (nR + a) = 2 * F.Q (nR + a) := by
      simp only [IndefForm.B, IndefForm.Q, quadForm, bilinForm]; ring
    have h2 : F.B (nR + a) (nR + a) = 2 * F.Q nR + 2 * F.Q a + 2 * F.B nR a := by
      have : F.B (nR + a) (nR + a) = F.B nR nR + F.B nR a + F.B a nR + F.B a a := by
        simp [IndefForm.B, bilinForm, add_dotProduct, mulVec_add, dotProduct_add]; ring
      rw [this, hcomm]
      simp only [IndefForm.B, IndefForm.Q, quadForm, bilinForm]; ring
    linarith
  rw [hQ, add_re, mul_re, mul_re, mul_re, hQa]
  simp only [re_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_im, im_ofNat, mul_zero, zero_mul,
    sub_zero, mul_one, zero_add, add_zero]
  rw [show (2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z).re =
      -(2 * π * (bilinFormC F.A (fun i ↦ (n i : ℂ)) z).im) by
    simp only [mul_re, re_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_im, im_ofNat]; ring, hBim]
  simp only [mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero]
  ring

private lemma weightSingle_cone' (F : IndefForm r) {c : Fin r → ℝ} (hQ : F.Q c < 0)
    (ν : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    indefWeightSingle F.A c ν τ =
      ((Real.sign (F.B c ν) -
        Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im) : ℝ) : ℂ) := by
  have hQ' : quadForm F.A c < 0 := hQ
  simp only [indefWeightSingle, hQ', ↓reduceIte]
  rw [MockTheta.LerchSums.errE_eq_sgn_beta]
  set x : ℝ := (F.B c ν / Real.sqrt (-F.Q c)) * Real.sqrt τ.im
  have hsign : Real.sign x = Real.sign (F.B c ν) := by
    have hq : 0 < Real.sqrt (-F.Q c) := Real.sqrt_pos.2 (by linarith)
    have hy : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
    rcases lt_trichotomy (F.B c ν) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hq) hy
    · simp [x, h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos]; positivity
  have hsq : x ^ 2 = -(F.B c ν ^ 2 / F.Q c) * τ.im := by
    simp only [x]
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
    field_simp
  change ((Real.sign x * (1 - betaFn (x ^ 2)) : ℝ) : ℂ) = _
  rw [hsign, hsq]; push_cast; ring

private lemma uniform_coercive' {N : Set (Fin r → ℝ)} (hN : IsCompact N)
    (f : (Fin r → ℝ) → (Fin r → ℝ) → ℝ)
    (hf : ContinuousOn (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ f p.1 p.2) (N ×ˢ univ))
    (hhom : ∀ c ∈ N, ∀ (t : ℝ) v, f c (t • v) = t ^ 2 * f c v)
    (hpos : ∀ c ∈ N, ∀ v, v ≠ 0 → 0 < f c v) :
    ∃ κ > 0, ∀ c ∈ N, ∀ v, κ * ‖v‖ ^ 2 ≤ f c v := by
  have hf0 : ∀ c ∈ N, f c 0 = 0 := fun c hc ↦ by have := hhom c hc 0 0; simpa using this
  set S := N ×ˢ Metric.sphere (0 : Fin r → ℝ) 1
  have hS : IsCompact S := hN.prod (isCompact_sphere 0 1)
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun c hc w ↦ ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, hf0 c hc]; simp
    · exfalso
      have : (c, ‖w‖⁻¹ • w) ∈ S := ⟨hc, by simp [norm_smul, hw0]⟩
      rw [he] at this; exact this
  obtain ⟨⟨c₀, w₀⟩, ⟨hc₀, hw₀⟩, hmin⟩ := hS.exists_isMinOn hne
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  have hw₀0 : w₀ ≠ 0 := by intro h; simp [h] at hw₀
  refine ⟨f c₀ w₀, hpos c₀ hc₀ w₀ hw₀0, fun c hc w ↦ ?_⟩
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, hf0 c hc]; simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hmem : (c, ‖w‖⁻¹ • w) ∈ S := ⟨hc, by simp [norm_smul, hw0]⟩
    have h1 := hmin hmem
    simp only [mem_ofPred_eq] at h1
    rw [hhom c hc] at h1
    have e : f c w = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * f c w) := by field_simp
    rw [e]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)]

set_option maxHeartbeats 800000 in
private lemma continuousAt_indefThetaZ_joint_left (F : IndefForm r) {c₀ cs : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hcs : cs ∈ coneCQ F.A c₀) (z₀ : Fin r → ℂ) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.im) :
    ContinuousAt (fun p : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A p.1 cs p.2.1 p.2.2) (cs, (z₀, τ₀)) := by
  have hQs : F.Q cs < 0 := hcs.1
  have hQc_cont : ∀ N : Set (Fin r → ℝ), N ⊆ coneCQ F.A c₀ → ContinuousOn
      (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ quadFormQc F.A p.1 p.2) (N ×ˢ univ) := by
    intro N hN
    change ContinuousOn (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦
      F.Q p.2 - F.B p.1 p.2 ^ 2 / (2 * F.Q p.1)) (N ×ˢ univ)
    refine ((continuous_Q' F).comp continuous_snd).continuousOn.sub
      (((continuous_B_joint' F).pow 2).continuousOn.div (continuous_const.mul ((continuous_Q' F).comp
        continuous_fst)).continuousOn fun p hp ↦ ?_)
    have : F.Q p.1 < 0 := (hN hp.1).1
    nlinarith
  have hQc_smul : ∀ c t ν, quadFormQc F.A c (t • ν) = t ^ 2 * quadFormQc F.A c ν := by
    intro c t ν
    change F.Q (t • ν) - F.B c (t • ν) ^ 2 / (2 * F.Q c) =
      t ^ 2 * (F.Q ν - F.B c ν ^ 2 / (2 * F.Q c))
    have hB : F.B c (t • ν) = t * F.B c ν := by simp [IndefForm.B, bilinForm, mulVec_smul, dotProduct_smul]
    have hQ : F.Q (t • ν) = t ^ 2 * F.Q ν := by
      simp only [IndefForm.Q, quadForm, mulVec_smul, smul_dotProduct, dotProduct_smul]; ring
    rw [hB, hQ]; ring
  obtain ⟨κs, hκs, hcoS⟩ := uniform_coercive' isCompact_singleton (fun c ν ↦ quadFormQc F.A c ν)
    (hQc_cont {cs} (Set.singleton_subset_iff.2 hcs)) (fun c _ t ν ↦ hQc_smul c t ν)
    (fun c hc ν hν ↦ Qc_posdef F hc₀ ((Set.mem_singleton_iff.1 hc) ▸ hcs) hν)
  have abs_B_le' : ∃ K ≥ 0, ∀ u ν : Fin r → ℝ, |F.B u ν| ≤ K * ‖u‖ * ‖ν‖ := by
    refine ⟨∑ i, ∑ j, |(F.A i j : ℝ)|, by positivity, fun u ν ↦ ?_⟩
    change |bilinForm F.A u ν| ≤ _
    have hsum : bilinForm F.A u ν = ∑ i, ∑ j, u i * (F.A i j : ℝ) * ν j := by
      simp only [bilinForm, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have h1 : |u i| ≤ ‖u‖ := by have := norm_le_pi_norm u i; rwa [Real.norm_eq_abs] at this
    have h2 : |ν j| ≤ ‖ν‖ := by have := norm_le_pi_norm ν j; rwa [Real.norm_eq_abs] at this
    calc |u i| * |(F.A i j : ℝ)| * |ν j| ≤ ‖u‖ * |(F.A i j : ℝ)| * ‖ν‖ := by gcongr
      _ = |(F.A i j : ℝ)| * ‖u‖ * ‖ν‖ := by ring
  obtain ⟨KB, hKB, hBle⟩ := abs_B_le'
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 (isOpen_coneCQ' F c₀) cs hcs
  set η := min (ρ₁ / 2) (Real.sqrt (κs * -F.Q cs) / (KB + 1))
  have hη : 0 < η := lt_min (by positivity)
    (div_pos (Real.sqrt_pos.2 (mul_pos hκs (by linarith))) (by positivity))
  set N := Metric.closedBall cs η
  have hNsub : N ⊆ coneCQ F.A c₀ := fun c hc ↦ hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hc)
    ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))
  have hNc : IsCompact N := isCompact_closedBall cs η
  have hKη : (KB * η) ^ 2 ≤ κs * -F.Q cs := by
    have h1 : KB * η ≤ Real.sqrt (κs * -F.Q cs) := by
      have : η ≤ Real.sqrt (κs * -F.Q cs) / (KB + 1) := min_le_right _ _
      calc KB * η ≤ (KB + 1) * η := by nlinarith
        _ ≤ (KB + 1) * (Real.sqrt (κs * -F.Q cs) / (KB + 1)) := by gcongr
        _ = _ := by field_simp
    calc (KB * η) ^ 2 ≤ Real.sqrt (κs * -F.Q cs) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (by nlinarith)
  obtain ⟨κN, hκN, hcoN⟩ := uniform_coercive' hNc (fun c ν ↦ quadFormQc F.A c ν)
    (hQc_cont N hNsub) (fun c _ t ν ↦ hQc_smul c t ν)
    (fun c hc ν hν ↦ Qc_posdef F hc₀ (hNsub hc) hν)
  -- Compact neighborhood K of (z₀, τ₀)
  set y₀ := τ₀.im / 2
  have hy₀ : 0 < y₀ := by positivity
  set K : Set ((Fin r → ℂ) × ℂ) := Metric.closedBall z₀ 1 ×ˢ Metric.closedBall τ₀ y₀
  have hKc : IsCompact K := (isCompact_closedBall z₀ 1).prod (isCompact_closedBall τ₀ y₀)
  have hKim : ∀ p ∈ K, y₀ ≤ p.2.im ∧ p.2.im ≤ 3 * y₀ := by
    rintro ⟨z, τ⟩ ⟨_, hτ⟩
    have hd : |τ.im - τ₀.im| ≤ y₀ := by
      have h1 := Complex.abs_im_le_norm (τ - τ₀)
      rw [Complex.sub_im] at h1
      exact h1.trans (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hτ)
    have h2 := abs_le.1 hd
    exact ⟨by simp only [y₀] at *; linarith, by simp only [y₀] at *; linarith⟩
  have hKsub : K ⊆ univ ×ˢ {τ : ℂ | 0 < τ.im} := fun p hp ↦ ⟨trivial, lt_of_lt_of_le hy₀ (hKim p hp).1⟩
  have hchar_cont : ContinuousOn (fun p : (Fin r → ℂ) × ℂ ↦ ‖charA p.1 p.2‖) K :=
    continuous_norm.comp_continuousOn (continuousOn_charA'.mono hKsub)
  have hQchar_cont : ContinuousOn (fun p : (Fin r → ℂ) × ℂ ↦ 2 * π * p.2.im * F.Q (charA p.1 p.2)) K :=
    ((continuous_const.mul (Complex.continuous_im.comp continuous_snd)).continuousOn).mul
      ((continuous_Q' F).comp_continuousOn (continuousOn_charA'.mono hKsub))
  have hKne : K.Nonempty := ⟨(z₀, τ₀), Metric.mem_closedBall_self zero_le_one,
    Metric.mem_closedBall_self hy₀.le⟩
  obtain ⟨pR, _, hpR⟩ := hKc.exists_isMaxOn hKne hchar_cont
  obtain ⟨pQ, _, hpQ⟩ := hKc.exists_isMaxOn hKne hQchar_cont
  set R := ‖charA pR.1 pR.2‖
  set MQ := 2 * π * pQ.2.im * F.Q (charA pQ.1 pQ.2)
  set κ := min (κs / 2) (min κN κs)
  have hκ : 0 < κ := lt_min (by positivity) (lt_min hκN hκs)
  have hκ1 : κ ≤ κs / 2 := min_le_left _ _
  have hκ2 : κ ≤ κN := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ κs := (min_le_right _ _).trans (min_le_right _ _)
  set m := 2 * π * κ * y₀
  have hm : 0 < m := by positivity
  set u : (Fin r → ℤ) → ℝ := fun n ↦ Real.exp MQ *
    (4 * (Real.exp (2 * π * κ * y₀) * (Real.exp (m * R) * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖))))
  have hu : Summable u :=
    ((((summable_exp_neg_norm hm).mul_left _).mul_left _).mul_left _).mul_left _
  have hbd : ∀ n, ∀ p ∈ N ×ˢ K, ‖indefThetaZTerm F.A p.1 cs p.2.1 p.2.2 n‖ ≤ u n := by
    rintro n ⟨c, ⟨z, τ⟩⟩ ⟨hc, hzt⟩
    have hcC := hNsub hc
    have hQc : F.Q c < 0 := hcC.1
    have hy : y₀ ≤ τ.im := (hKim _ hzt).1
    have hτ : 0 < τ.im := lt_of_lt_of_le hy₀ hy
    set a := charA z τ
    set ν := (fun i ↦ (n i : ℝ)) + a
    rw [norm_indefThetaZTerm' F c cs z hτ n]
    rw [indefWeight, weightSingle_cone' F hQc ν hτ, weightSingle_cone' F hQs ν hτ,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    set s₁ := Real.sign (F.B c ν)
    set s₂ := Real.sign (F.B cs ν)
    set E₁ := s₁ * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)
    set E₂ := s₂ * betaFn (-(F.B cs ν ^ 2 / F.Q cs) * τ.im)
    set Ex := Real.exp (-2 * π * F.Q ν * τ.im)
    have hEx : 0 < Ex := Real.exp_pos _
    set G := Real.exp (-2 * π * κ * τ.im * ‖ν‖ ^ 2)
    have b1 : |E₁| * Ex ≤ G := by
      have hI := (indefWeight_bound F hc₀ hcC hcC).1 c (Set.mem_insert _ _) ν τ hτ
      refine hI.trans (Real.exp_le_exp.2 ?_)
      have h1 := hcoN c hc ν
      have h2 : κ * ‖ν‖ ^ 2 ≤ κN * ‖ν‖ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg Real.pi_pos.le hτ.le)
      nlinarith
    have b2 : |E₂| * Ex ≤ G := by
      have hI := (indefWeight_bound F hc₀ hcs hcs).1 cs (Set.mem_insert _ _) ν τ hτ
      refine hI.trans (Real.exp_le_exp.2 ?_)
      have h1 := hcoS cs rfl ν
      have h2 : κ * ‖ν‖ ^ 2 ≤ κs * ‖ν‖ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg Real.pi_pos.le hτ.le)
      nlinarith
    have b3 : |s₁ - s₂| * Ex ≤ 2 * G := by
      by_cases hs : s₁ = s₂
      · rw [hs, sub_self, abs_zero, zero_mul]; positivity
      have hx : F.B c ν * F.B cs ν ≤ 0 := by
        by_contra h
        push Not at h
        rcases lt_trichotomy (F.B c ν) 0 with h1 | h1 | h1
        · have h2 : F.B cs ν < 0 := by nlinarith
          exact hs (by simp only [s₁, s₂]; rw [Real.sign_of_neg h1, Real.sign_of_neg h2])
        · rw [h1, zero_mul] at h; exact lt_irrefl _ h
        · have h2 : 0 < F.B cs ν := by nlinarith
          exact hs (by simp only [s₁, s₂]; rw [Real.sign_of_pos h1, Real.sign_of_pos h2])
      have hxs : |F.B cs ν| ≤ KB * η * ‖ν‖ := by
        have h1 : |F.B cs ν| ≤ |F.B cs ν - F.B c ν| := by
          refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 ?_
          rw [sq_abs, sq_abs]; nlinarith
        have h2 : F.B cs ν - F.B c ν = F.B (cs - c) ν := by
          simp [IndefForm.B, bilinForm, sub_dotProduct]
        have h3 : ‖cs - c‖ ≤ η := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.1 hc
        calc |F.B cs ν| ≤ |F.B (cs - c) ν| := h2 ▸ h1
          _ ≤ KB * ‖cs - c‖ * ‖ν‖ := hBle _ _
          _ ≤ KB * η * ‖ν‖ := by gcongr
      have hQν : κs / 2 * ‖ν‖ ^ 2 ≤ F.Q ν := by
        have h1 := hcoS cs rfl ν
        have e : F.Q ν = quadFormQc F.A cs ν + F.B cs ν ^ 2 / (2 * F.Q cs) := by
          change F.Q ν = (F.Q ν - F.B cs ν ^ 2 / (2 * F.Q cs)) + F.B cs ν ^ 2 / (2 * F.Q cs); ring
        have h2 : F.B cs ν ^ 2 ≤ (KB * η) ^ 2 * ‖ν‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs (F.B cs ν)]; gcongr
        have h3 : F.B cs ν ^ 2 / (2 * F.Q cs) ≥ -(κs / 2 * ‖ν‖ ^ 2) := by
          rw [ge_iff_le, le_div_iff_of_neg (by linarith)]
          nlinarith [sq_nonneg ‖ν‖, mul_le_mul_of_nonneg_right hKη (sq_nonneg ‖ν‖)]
        nlinarith
      have habs : |s₁ - s₂| ≤ 2 := by
        have h1 : |s₁| ≤ 1 := by rcases Real.sign_apply_eq (F.B c ν) with h | h | h <;> simp [s₁, h]
        have h2 : |s₂| ≤ 1 := by rcases Real.sign_apply_eq (F.B cs ν) with h | h | h <;> simp [s₂, h]
        calc |s₁ - s₂| ≤ |s₁| + |s₂| := abs_sub _ _
          _ ≤ 2 := by linarith
      have he : Ex ≤ G := by
        apply Real.exp_le_exp.2
        have h2 : κ * ‖ν‖ ^ 2 ≤ κs / 2 * ‖ν‖ ^ 2 := by gcongr
        have := mul_le_mul_of_nonneg_left (h2.trans hQν) (mul_nonneg Real.pi_pos.le hτ.le)
        nlinarith
      exact mul_le_mul habs he hEx.le (by norm_num)
    have habs : |s₁ - E₁ - (s₂ - E₂)| ≤ |s₁ - s₂| + |E₁| + |E₂| := by
      have h1 := abs_add_le (s₁ - s₂ - E₁) E₂
      have h2 := abs_sub (s₁ - s₂) E₁
      have e : s₁ - E₁ - (s₂ - E₂) = s₁ - s₂ - E₁ + E₂ := by ring
      rw [e]; linarith
    have h4 : |s₁ - E₁ - (s₂ - E₂)| * Ex ≤ 4 * G := by
      have := mul_le_mul_of_nonneg_right habs hEx.le
      rw [add_mul, add_mul] at this; linarith
    have hG : G ≤ Real.exp (2 * π * κ * y₀) * (Real.exp (m * R) *
        Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : ‖ν‖ - 1 ≤ ‖ν‖ ^ 2 := by nlinarith [sq_nonneg (‖ν‖ - 1)]
      have h2 : 2 * π * κ * y₀ * ‖ν‖ ^ 2 ≤ 2 * π * κ * τ.im * ‖ν‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * π * κ)
        nlinarith [sq_nonneg ‖ν‖]
      have h3 : ‖fun i ↦ (n i : ℝ)‖ ≤ ‖ν‖ + ‖a‖ := by
        calc ‖fun i ↦ (n i : ℝ)‖ = ‖ν - a‖ := by simp [ν]
          _ ≤ ‖ν‖ + ‖a‖ := norm_sub_le _ _
      have haR : ‖a‖ ≤ R := isMaxOn_iff.mp hpR (z, τ) hzt
      have h4' : m * (‖ν‖ - 1) ≤ m * ‖ν‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hm.le
      have h5' : m * ‖fun i ↦ (n i : ℝ)‖ ≤ m * ‖ν‖ + m * R := by nlinarith
      nlinarith
    have hMQ : Real.exp (2 * π * τ.im * F.Q a) ≤ Real.exp MQ :=
      Real.exp_le_exp.2 (isMaxOn_iff.mp hpQ (z, τ) hzt)
    calc |s₁ - E₁ - (s₂ - E₂)| * (Real.exp (2 * π * τ.im * F.Q a) * Ex)
        = Real.exp (2 * π * τ.im * F.Q a) * (|s₁ - E₁ - (s₂ - E₂)| * Ex) := by ring
      _ ≤ Real.exp MQ * (4 * G) :=
          mul_le_mul hMQ h4 (by positivity) (Real.exp_pos _).le
      _ ≤ u n := by simp only [u]; gcongr
  have hcont : ContinuousOn
      (fun p : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
        ∑' n, indefThetaZTerm F.A p.1 cs p.2.1 p.2.2 n) (N ×ˢ K) := by
    refine continuousOn_tsum (fun n ↦ ?_) hu (fun n p hp ↦ hbd n p hp)
    have hcomp : ContinuousOn
        ((fun q : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
          indefThetaZTerm F.A q.1.1 q.1.2 q.2.1 q.2.2 n) ∘
          (fun p : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦ ((p.1, cs), p.2))) (N ×ˢ K) :=
      (continuousOn_indefThetaZTerm_joint F n).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨⟨(hNsub hp.1).1, hQs⟩, hKsub hp.2⟩
    exact hcomp.congr fun _ _ ↦ rfl
  refine hcont.continuousAt ?_
  exact prod_mem_nhds (Metric.closedBall_mem_nhds cs hη)
    (prod_mem_nhds (Metric.closedBall_mem_nhds z₀ zero_lt_one)
      (Metric.closedBall_mem_nhds τ₀ hy₀))

/-- **Row 4.4.1(4) (joint continuity).** The map `(c₁, c₂, z, τ) ↦ ϑ^{c₁,c₂}_A(z; τ)` is jointly
continuous on `(C_Q × C_Q) × (ℂ^r × ℍ)`. -/
theorem indefThetaZ_continuousOn_joint (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0) :
    ContinuousOn
      (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
        indefThetaZ F.A p.1.1 p.1.2 p.2.1 p.2.2)
      ((coneCQ F.A c₀ ×ˢ coneCQ F.A c₀) ×ˢ (univ ×ˢ {τ : ℂ | 0 < τ.im})) := by
  have hD : ∀ c ∈ coneCQ F.A c₀, ∀ z : Fin r → ℂ, ∀ τ : ℂ, 0 < τ.im → (z, τ) ∈ domainD F.A c := by
    intro c hc z τ hτ
    have hQ : quadForm F.A c < 0 := hc.1
    exact ⟨hτ, by simp [admissibleR, hQ]⟩
  have hbar : ∀ c ∈ coneCQ F.A c₀, c ∈ coneCQbar F.A c₀ := fun c hc ↦ Or.inl hc
  have hsplit : ∀ c₁ ∈ coneCQ F.A c₀, ∀ c₂ ∈ coneCQ F.A c₀, ∀ d₁ ∈ coneCQ F.A c₀,
      ∀ d₂ ∈ coneCQ F.A c₀, ∀ z : Fin r → ℂ, ∀ τ : ℂ, 0 < τ.im →
        indefThetaZ F.A c₁ c₂ z τ =
          indefThetaZ F.A c₁ d₁ z τ + indefThetaZ F.A d₁ d₂ z τ - indefThetaZ F.A c₂ d₂ z τ := by
    intro c₁ h₁ c₂ h₂ d₁ hd₁ d₂ hd₂ z τ hτ
    have k1 := (indefThetaZ_cocycle F hc₀ (hbar c₁ h₁) (hbar d₁ hd₁) (hbar c₂ h₂)).2 (z, τ)
      ⟨⟨hD c₁ h₁ z τ hτ, hD d₁ hd₁ z τ hτ⟩, hD c₂ h₂ z τ hτ⟩
    have k2 := (indefThetaZ_cocycle F hc₀ (hbar d₁ hd₁) (hbar d₂ hd₂) (hbar c₂ h₂)).2 (z, τ)
      ⟨⟨hD d₁ hd₁ z τ hτ, hD d₂ hd₂ z τ hτ⟩, hD c₂ h₂ z τ hτ⟩
    have k3 := (indefThetaZ_cocycle F hc₀ (hbar c₁ h₁) (hbar c₂ h₂) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₁ h₁ z τ hτ, hD c₂ h₂ z τ hτ⟩
    have k4 := (indefThetaZ_cocycle F hc₀ (hbar c₂ h₂) (hbar d₂ hd₂) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₂ h₂ z τ hτ, hD d₂ hd₂ z τ hτ⟩
    have k5 := (indefThetaZ_cocycle F hc₀ (hbar c₂ h₂) (hbar d₁ hd₁) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₂ h₂ z τ hτ, hD d₁ hd₁ z τ hτ⟩
    simp only at k1 k2 k3 k4 k5
    linear_combination k3 - k1 - k2 + k4 + k5
  rintro ⟨⟨d₁, d₂⟩, ⟨z₀, τ₀⟩⟩ hp₀
  have hd₁ : d₁ ∈ coneCQ F.A c₀ := hp₀.1.1
  have hd₂ : d₂ ∈ coneCQ F.A c₀ := hp₀.1.2
  have hτ₀ : 0 < τ₀.im := hp₀.2.2
  have hmid : ContinuousAt (fun q : (Fin r → ℂ) × ℂ ↦ indefThetaZ F.A d₁ d₂ q.1 q.2) (z₀, τ₀) := by
    set y₀ := τ₀.im / 2
    have hy₀ : 0 < y₀ := by positivity
    set K : Set ((Fin r → ℂ) × ℂ) := Metric.closedBall z₀ 1 ×ˢ Metric.closedBall τ₀ y₀
    have hKc : IsCompact K := (isCompact_closedBall z₀ 1).prod (isCompact_closedBall τ₀ y₀)
    have hKD : K ⊆ domainD F.A d₁ ∩ domainD F.A d₂ := by
      rintro ⟨z, τ⟩ ⟨_, hτ⟩
      have hτ' : 0 < τ.im := by
        have h1 := Complex.abs_im_le_norm (τ - τ₀)
        rw [Complex.sub_im] at h1
        have h2 := (abs_le.1 (h1.trans (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hτ))).1
        simp only [y₀] at h2; linarith
      exact ⟨hD d₁ hd₁ z τ hτ', hD d₂ hd₂ z τ hτ'⟩
    have hunif := (indefThetaZ_tendstoUniformlyOn F hc₀ (hbar d₁ hd₁) (hbar d₂ hd₂)).2 hKc hKD
    have hcontK : ContinuousOn (fun q : (Fin r → ℂ) × ℂ ↦ indefThetaZ F.A d₁ d₂ q.1 q.2) K := by
      refine hunif.continuousOn ((Eventually.of_forall fun s ↦ ?_).frequently)
      induction s using Finset.cons_induction with
      | empty => simpa using continuousOn_const
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        refine ContinuousOn.add ?_ ih
        have hcomp : ContinuousOn
            ((fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
              indefThetaZTerm F.A p.1.1 p.1.2 p.2.1 p.2.2 a) ∘
              (fun q : (Fin r → ℂ) × ℂ ↦ ((d₁, d₂), q))) K :=
          (continuousOn_indefThetaZTerm_joint F a).comp
            (continuous_const.prodMk continuous_id).continuousOn
            fun q hq ↦ ⟨⟨hd₁.1, hd₂.1⟩, ⟨trivial, (hKD hq).1.1⟩⟩
        exact hcomp.congr fun _ _ ↦ rfl
    exact hcontK.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds z₀ zero_lt_one)
      (Metric.closedBall_mem_nhds τ₀ hy₀))
  let g1 : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) → (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) :=
    fun p ↦ (p.1.1, p.2)
  let g2 : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) → (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) :=
    fun p ↦ (p.1.2, p.2)
  have hg1 : ContinuousAt g1 ((d₁, d₂), (z₀, τ₀)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hg2 : ContinuousAt g2 ((d₁, d₂), (z₀, τ₀)) :=
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
  have h1 : ContinuousAt (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A p.1.1 d₁ p.2.1 p.2.2) ((d₁, d₂), (z₀, τ₀)) :=
    ContinuousAt.comp (g := fun q : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A q.1 d₁ q.2.1 q.2.2) (f := g1)
      (continuousAt_indefThetaZ_joint_left F hc₀ hd₁ z₀ hτ₀) hg1
  have h2 : ContinuousAt (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A p.1.2 d₂ p.2.1 p.2.2) ((d₁, d₂), (z₀, τ₀)) :=
    ContinuousAt.comp (g := fun q : (Fin r → ℝ) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A q.1 d₂ q.2.1 q.2.2) (f := g2)
      (continuousAt_indefThetaZ_joint_left F hc₀ hd₂ z₀ hτ₀) hg2
  have h3 : ContinuousAt (fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℂ) × ℂ) ↦
      indefThetaZ F.A d₁ d₂ p.2.1 p.2.2) ((d₁, d₂), (z₀, τ₀)) :=
    ContinuousAt.comp (g := fun q : (Fin r → ℂ) × ℂ ↦ indefThetaZ F.A d₁ d₂ q.1 q.2)
      (f := Prod.snd) hmid continuous_snd.continuousAt
  refine ((h1.add h3).sub h2).continuousWithinAt.congr
    (fun p hp ↦ hsplit p.1.1 hp.1.1 p.1.2 hp.1.2 d₁ hd₁ d₂ hd₂ p.2.1 p.2.2 hp.2.2) ?_
  exact hsplit d₁ hd₁ d₂ hd₂ d₁ hd₁ d₂ hd₂ z₀ τ₀ hτ₀

end IndefiniteThetaJointContinuity

end MockTheta.IndefiniteTheta

/-! ## Seventh order functions: Rows 5.1.2, 5.2.2, 5.2.4, 5.2.6, 5.2.9, 5.3.2, 5.3.3, 5.8.6 -/

namespace MockTheta.SeventhOrder

open MockTheta.BaileyChain (qPochhammer qPochhammerInf gaussBinom gaussBinomPoly)

/-! ### Helper: Polynomial identity theorem from `‖q‖ < 1` (or `0 < ‖q‖ < 1`) -/

private lemma poly_eq_of_aeval_eq_on_disc {P Q : Polynomial ℤ}
    (h : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → Polynomial.aeval q P = Polynomial.aeval q Q) :
    P = Q := by
  have hsub : P - Q = 0 := by
    by_contra hne
    have hmap : (P - Q).map (Int.castRingHom ℂ) ≠ 0 := by
      intro hm
      apply hne
      ext n
      have := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) hm
      simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_zero] at this
      exact_mod_cast this
    have hinf : Set.Infinite {q : ℂ | Polynomial.IsRoot ((P - Q).map (Int.castRingHom ℂ)) q} := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ ↦ ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)))
        ?_ (Set.infinite_range_of_injective ?_)
      · rintro _ ⟨n, rfl⟩
        have hn : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        have hlt : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hn]; norm_cast; omega
        have hnorm : ‖((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)‖ = 1 / ((n + 2 : ℕ) : ℝ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        have heq := h _ (hnorm.symm ▸ hpos) (hnorm.symm ▸ hlt)
        change Polynomial.eval _ ((P - Q).map (Int.castRingHom ℂ)) = 0
        dsimp only
        rw [Polynomial.eval_map]
        change Polynomial.eval₂ (algebraMap ℤ ℂ) _ (P - Q) = 0
        rw [← Polynomial.aeval_def, map_sub, sub_eq_zero]
        exact heq
      · intro a b hab
        have h1 : (1 / ((a + 2 : ℕ) : ℝ) : ℝ) = 1 / ((b + 2 : ℕ) : ℝ) :=
          Complex.ofReal_injective hab
        have ha : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hb : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := by
          field_simp at h1; linarith
        have h3 : a + 2 = b + 2 := by exact_mod_cast h2
        omega
    exact hinf (((P - Q).map (Int.castRingHom ℂ)).roots.toFinset.finite_toSet.subset fun q hq ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap]
      exact hq)
  exact sub_eq_zero.mp hsub

/-! ### Row 5.2.9: `(BP_0)`, `(BP_1)`, `(BP_2)` as polynomial identities in `ℤ[q]` -/

/-- The `q`-Pochhammer polynomial `(q; q)_n ∈ ℤ[q]`. -/
noncomputable def qPochPoly (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range n, (1 - Polynomial.X ^ (k + 1))

/-- The polynomial `T_n(q) = ∑_{m=0}^n q^{m(n-m)} ∈ ℤ[q]`. -/
noncomputable def TpolyInt (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.X ^ (m * (n - m))

/-- The reduced polynomial `T'_n(q) = ∑_{m=1}^{n-1} q^{m(n-m)} ∈ ℤ[q]`. -/
noncomputable def TpolyInt' (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.Ioo 0 n, Polynomial.X ^ (m * (n - m))

/-- `A^{(0)}_r ∈ ℤ[q]`. -/
noncomputable def alpha0Poly (r : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ r *
    (Polynomial.X ^ ((r + 1).choose 2) * TpolyInt r - Polynomial.X ^ (r.choose 2) * TpolyInt' r)

/-- `A^{(1)}_r ∈ ℤ[q]`. -/
noncomputable def alpha1Poly (r : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ r * Polynomial.X ^ ((r + 1).choose 2) *
    (1 - Polynomial.X ^ (2 * r + 2)) * TpolyInt r

/-- `A^{(2)}_r ∈ ℤ[q]`. -/
noncomputable def alpha2Poly : ℕ → Polynomial ℤ
  | 0 => TpolyInt 0
  | r + 1 =>
    (-1 : Polynomial ℤ) ^ (r + 1) * Polynomial.X ^ ((r + 2).choose 2) *
      (TpolyInt (r + 1) + Polynomial.X ^ (r + 1) * TpolyInt r)

private lemma aeval_qPochPoly (n : ℕ) (q : ℂ) :
    Polynomial.aeval q (qPochPoly n) = qPochhammer q q n := by
  simp only [qPochPoly, qPochhammer, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']

private lemma aeval_TpolyInt (n : ℕ) (q : ℂ) :
    Polynomial.aeval q (TpolyInt n) = Tpoly q n := by
  simp [TpolyInt, Tpoly, map_sum]

private lemma aeval_TpolyInt' (n : ℕ) (q : ℂ) :
    Polynomial.aeval q (TpolyInt' n) = Tpoly' q n := by
  simp [TpolyInt', Tpoly', map_sum]

private lemma aeval_alpha0Poly (r : ℕ) (q : ℂ) :
    Polynomial.aeval q (alpha0Poly r) = alpha0 q r := by
  simp [alpha0Poly, alpha0, aeval_TpolyInt, aeval_TpolyInt']

private lemma aeval_alpha1Poly (r : ℕ) (q : ℂ) :
    Polynomial.aeval q (alpha1Poly r) = alpha1 q r := by
  simp [alpha1Poly, alpha1, aeval_TpolyInt]

private lemma aeval_alpha2Poly (r : ℕ) (q : ℂ) :
    Polynomial.aeval q (alpha2Poly r) = alpha2 q r := by
  cases r with
  | zero => simp [alpha2Poly, alpha2, aeval_TpolyInt]
  | succ r => simp [alpha2Poly, alpha2, aeval_TpolyInt]

/-- **Row 5.2.9 (`p4:prop:BP`, polynomial identities in `ℤ[q]`).** For every `n : ℕ`,
`(BP_0)`, `(BP_1)`, and `(BP_2)` hold identically in `ℤ[q]`. -/
theorem baileyPairs_poly (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), alpha0Poly r * gaussBinomPoly (2 * n) (n - r) = qPochPoly n) ∧
    (∑ r ∈ Finset.range (n + 1), alpha1Poly r * gaussBinomPoly (2 * n + 2) (n - r) =
      qPochPoly n * (1 - Polynomial.X ^ (2 * n + 2))) ∧
    (∑ r ∈ Finset.range (n + 1), alpha2Poly r * gaussBinomPoly (2 * n + 1) (n - r) =
      qPochPoly n) := by
  refine ⟨poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ ?_,
    poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ ?_,
    poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ ?_⟩
  · simp only [map_sum, map_mul, aeval_alpha0Poly, aeval_qPochPoly]
    have hne := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n)
    simp_rw [← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly (2 * n) _ hne]
    exact (baileyPair_F0 hq).1 n
  · simp only [map_sum, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X,
      aeval_alpha1Poly, aeval_qPochPoly]
    have hne := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n + 2)
    simp_rw [← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly (2 * n + 2) _ hne]
    exact (baileyPair_F1 hq).1 n
  · simp only [map_sum, map_mul, aeval_alpha2Poly, aeval_qPochPoly]
    have hne := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (2 * n + 1)
    simp_rw [← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly (2 * n + 1) _ hne]
    exact (baileyPair_F2 hq).1 n

/-! ### Row 5.1.2: Formal power series Eulerian rewriting and stabilization in `ℤ[[q]]` -/

/-- The `q`-Pochhammer formal power series `(q^a; q)_n = ∏_{k < n} (1 - q^{a+k}) ∈ ℤ[[q]]`. -/
noncomputable def qPochPS (a n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range n, (1 - PowerSeries.X ^ (a + k))

lemma isUnit_qPochPS {a : ℕ} (ha : 0 < a) (n : ℕ) : IsUnit (qPochPS a n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  unfold qPochPS
  rw [map_prod]
  have h1 : ∀ k ∈ Finset.range n,
      PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + k)) = 1 := by
    intro k _
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [Finset.prod_eq_one h1]
  exact isUnit_one

/-- The multiplicative inverse `(q^a; q)_n⁻¹ ∈ ℤ[[q]]` for `a ≥ 1`. -/
noncomputable def invQPochPS (a : ℕ) (ha : 0 < a) (n : ℕ) : PowerSeries ℤ :=
  ↑((isUnit_qPochPS ha n).unit⁻¹)

@[simp]
lemma qPochPS_mul_invQPochPS {a : ℕ} (ha : 0 < a) (n : ℕ) :
    qPochPS a n * invQPochPS a ha n = 1 :=
  (isUnit_qPochPS ha n).mul_val_inv

@[simp]
lemma invQPochPS_mul_qPochPS {a : ℕ} (ha : 0 < a) (n : ℕ) :
    invQPochPS a ha n * qPochPS a n = 1 :=
  (isUnit_qPochPS ha n).val_inv_mul

lemma qPochPS_add (a m n : ℕ) : qPochPS a (m + n) = qPochPS a m * qPochPS (a + m) n := by
  unfold qPochPS
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_assoc]

/-- `n`-th term of `ℱ₀, ℱ₁, ℱ₂` as formal power series in `ℤ[[q]]`. -/
noncomputable def F0TermPS (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (n ^ 2) * invQPochPS (n + 1) (Nat.succ_pos n) n

noncomputable def F1TermPS (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ ((n + 1) ^ 2) * invQPochPS (n + 1) (Nat.succ_pos n) (n + 1)

noncomputable def F2TermPS (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (n ^ 2 + n) * invQPochPS (n + 1) (Nat.succ_pos n) (n + 1)

/-- Formal power series `ℱ₀, ℱ₁, ℱ₂ ∈ ℤ[[q]]` (the `N`-th coefficient receives contributions only
from `n` with `n² ≤ N`). -/
noncomputable def F0PS : PowerSeries ℤ :=
  PowerSeries.mk fun N ↦ ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (F0TermPS n)

noncomputable def F1PS : PowerSeries ℤ :=
  PowerSeries.mk fun N ↦ ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (F1TermPS n)

noncomputable def F2PS : PowerSeries ℤ :=
  PowerSeries.mk fun N ↦ ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (F2TermPS n)

/-- **Row 5.1.2 (formal-series remark).** In `ℤ[[q]]`, the termwise Eulerian quotient identities
hold, the `n`-th terms of `ℱ₀, ℱ₁, ℱ₂` have `q`-order `≥ n²`, and for every `N : ℕ` the
`q^N`-coefficient of the partial sum `∑_{n ≤ M}` stabilizes to `coeff N` once `N < (M + 1)²`. -/
theorem F_eulerian_PS :
    (∀ n : ℕ,
      invQPochPS (n + 1) (Nat.succ_pos n) n = qPochPS 1 n * invQPochPS 1 one_pos (2 * n)) ∧
    (∀ n : ℕ,
      invQPochPS (n + 1) (Nat.succ_pos n) (n + 1) =
        qPochPS 1 n * invQPochPS 1 one_pos (2 * n + 1)) ∧
    (∀ n N : ℕ, N < n ^ 2 →
      PowerSeries.coeff N (F0TermPS n) = 0 ∧
      PowerSeries.coeff N (F1TermPS n) = 0 ∧
      PowerSeries.coeff N (F2TermPS n) = 0) ∧
    (∀ N M : ℕ, N < (M + 1) ^ 2 →
      PowerSeries.coeff N F0PS = PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), F0TermPS n) ∧
      PowerSeries.coeff N F1PS = PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), F1TermPS n) ∧
      PowerSeries.coeff N F2PS = PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), F2TermPS n)) := by
  have hq0 : ∀ n : ℕ,
      invQPochPS (n + 1) (Nat.succ_pos n) n = qPochPS 1 n * invQPochPS 1 one_pos (2 * n) := by
    intro n
    have hsp : qPochPS 1 (2 * n) = qPochPS 1 n * qPochPS (n + 1) n := by
      rw [show 2 * n = n + n by omega, qPochPS_add, Nat.add_comm 1 n]
    calc invQPochPS (n + 1) (Nat.succ_pos n) n
        = invQPochPS (n + 1) (Nat.succ_pos n) n * (qPochPS 1 (2 * n) * invQPochPS 1 one_pos (2 * n)) := by
          rw [qPochPS_mul_invQPochPS, mul_one]
      _ = qPochPS 1 n * (invQPochPS (n + 1) (Nat.succ_pos n) n * qPochPS (n + 1) n) *
            invQPochPS 1 one_pos (2 * n) := by rw [hsp]; ring
      _ = qPochPS 1 n * invQPochPS 1 one_pos (2 * n) := by rw [invQPochPS_mul_qPochPS, mul_one]
  have hq1 : ∀ n : ℕ,
      invQPochPS (n + 1) (Nat.succ_pos n) (n + 1) =
        qPochPS 1 n * invQPochPS 1 one_pos (2 * n + 1) := by
    intro n
    have hsp : qPochPS 1 (2 * n + 1) = qPochPS 1 n * qPochPS (n + 1) (n + 1) := by
      rw [show 2 * n + 1 = n + (n + 1) by omega, qPochPS_add, Nat.add_comm 1 n]
    calc invQPochPS (n + 1) (Nat.succ_pos n) (n + 1)
        = invQPochPS (n + 1) (Nat.succ_pos n) (n + 1) *
            (qPochPS 1 (2 * n + 1) * invQPochPS 1 one_pos (2 * n + 1)) := by
          rw [qPochPS_mul_invQPochPS, mul_one]
      _ = qPochPS 1 n * (invQPochPS (n + 1) (Nat.succ_pos n) (n + 1) * qPochPS (n + 1) (n + 1)) *
            invQPochPS 1 one_pos (2 * n + 1) := by rw [hsp]; ring
      _ = qPochPS 1 n * invQPochPS 1 one_pos (2 * n + 1) := by rw [invQPochPS_mul_qPochPS, mul_one]
  have hord : ∀ n N : ℕ, N < n ^ 2 →
      PowerSeries.coeff N (F0TermPS n) = 0 ∧
      PowerSeries.coeff N (F1TermPS n) = 0 ∧
      PowerSeries.coeff N (F2TermPS n) = 0 := by
    intro n N hN
    refine ⟨?_, ?_, ?_⟩
    · simp only [F0TermPS, PowerSeries.coeff_X_pow_mul']
      exact if_neg (not_le.mpr hN)
    · simp only [F1TermPS, PowerSeries.coeff_X_pow_mul']
      have h1 : N < (n + 1) ^ 2 := lt_of_lt_of_le hN (Nat.pow_le_pow_left (Nat.le_succ n) 2)
      exact if_neg (not_le.mpr h1)
    · simp only [F2TermPS, PowerSeries.coeff_X_pow_mul']
      have h2 : N < n ^ 2 + n := lt_of_lt_of_le hN (by omega)
      exact if_neg (not_le.mpr h2)
  have hstab : ∀ (T : ℕ → PowerSeries ℤ),
      (∀ n N : ℕ, N < n ^ 2 → PowerSeries.coeff N (T n) = 0) →
      ∀ N M : ℕ, N < (M + 1) ^ 2 →
        ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (T n) =
          PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), T n) := by
    intro T hT N M hNM
    rw [map_sum]
    refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min N M + 1))
      (Finset.range_mono (by omega)) (fun n hn ↦ ?_) (fun _ _ ↦ rfl) |>.symm.trans
      (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range (min N M + 1))
        (Finset.range_mono (by omega)) (fun n hn ↦ ?_) (fun _ _ ↦ rfl))
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
      have hgt : min N M + 1 ≤ n := by omega
      have hsq : N < n ^ 2 := by
        rcases le_total N M with h | h
        · rw [min_eq_left h] at hgt; nlinarith
        · rw [min_eq_right h] at hgt; nlinarith
      exact hT n N hsq
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
      have hgt : min N M + 1 ≤ n := by omega
      have hsq : N < n ^ 2 := by
        rcases le_total N M with h | h
        · rw [min_eq_left h] at hgt; nlinarith
        · rw [min_eq_right h] at hgt; nlinarith
      exact hT n N hsq
  refine ⟨hq0, hq1, hord, fun N M hNM ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [F0PS] using hstab F0TermPS (fun n N h ↦ (hord n N h).1) N M hNM
  · simpa [F1PS] using hstab F1TermPS (fun n N h ↦ (hord n N h).2.1) N M hNM
  · simpa [F2PS] using hstab F2TermPS (fun n N h ↦ (hord n N h).2.2) N M hNM

/-! ### Rows 5.2.2 & 5.2.4: Formal power series identities in `ℤ[[q]][[z]]` -/

abbrev PSQ := PowerSeries ℤ
abbrev PSQZ := PowerSeries (PowerSeries ℤ)

private noncomputable def qPS : PSQ := PowerSeries.X

/-- Scaling `z ↦ a * z` on `ℤ[[q]][[z]]`. -/
noncomputable def scaleZ (a : PSQ) (f : PSQZ) : PSQZ :=
  PowerSeries.mk fun k ↦ a ^ k * PowerSeries.coeff k f

lemma coeff_scaleZ (a : PSQ) (f : PSQZ) (k : ℕ) :
    PowerSeries.coeff k (scaleZ a f) = a ^ k * PowerSeries.coeff k f :=
  PowerSeries.coeff_mk k _

lemma scaleZ_mul (a : PSQ) (f g : PSQZ) : scaleZ a (f * g) = scaleZ a f * scaleZ a g := by
  apply PowerSeries.ext; intro k
  rw [coeff_scaleZ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_scaleZ, coeff_scaleZ, ← hp', pow_add]; ring

lemma scaleZ_one (a : PSQ) : scaleZ a 1 = 1 := by
  apply PowerSeries.ext; intro k
  cases k <;> simp [coeff_scaleZ]

lemma scaleZ_comp (a b : PSQ) (f : PSQZ) : scaleZ a (scaleZ b f) = scaleZ (a * b) f := by
  apply PowerSeries.ext; intro k
  simp [coeff_scaleZ, mul_pow, mul_assoc]

/-- Finite `q`-Pochhammer `(z; q)_N ∈ ℤ[[q]][[z]]`. -/
noncomputable def qPochZFin (N : ℕ) : PSQZ :=
  ∏ i ∈ Finset.range N, (1 - PowerSeries.X * PowerSeries.C (qPS ^ i))

private lemma qPochZFin_step (N : ℕ) :
    qPochZFin (N + 1) = (1 - PowerSeries.X) * scaleZ qPS (qPochZFin N) := by
  unfold qPochZFin
  rw [Finset.prod_range_succ']
  simp only [pow_zero, map_one, mul_one]
  rw [mul_comm]
  congr 1
  have hprod : ∀ (s : Finset ℕ) (f : ℕ → PSQZ),
      scaleZ qPS (∏ i ∈ s, f i) = ∏ i ∈ s, scaleZ qPS (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [scaleZ_one]
    | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, scaleZ_mul, ih]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  apply PowerSeries.ext; intro k
  cases k with
  | zero => simp [coeff_scaleZ]
  | succ k =>
    cases k with
    | zero =>
      simp only [coeff_scaleZ, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        zero_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C, pow_succ']
      ring
    | succ k =>
      simp only [coeff_scaleZ, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        zero_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      ring

private lemma coeff_qPochZFin_stable (k m N : ℕ) (hN : m < N) :
    PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin N)) =
      PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin (m + 1))) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hEq : N = m
    · subst hEq; rfl
    · have hmN : m < N := by omega
      have hstep : qPochZFin (N + 1) =
          qPochZFin N - PowerSeries.X * PowerSeries.C (qPS ^ N) * qPochZFin N := by
        unfold qPochZFin
        rw [Finset.prod_range_succ]; ring
      rw [hstep, map_sub, map_sub]
      have hzero : PowerSeries.coeff m (PowerSeries.coeff k
          (PowerSeries.X * PowerSeries.C (qPS ^ N) * qPochZFin N)) = 0 := by
        cases k with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ k =>
          rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
          simp only [qPS, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hmN)]
      rw [hzero, sub_zero]
      exact ih hmN

/-- Infinite `q`-Pochhammer `(z; q)_∞ ∈ ℤ[[q]][[z]]`, defined as the `(q, z)`-adic limit of
`(z; q)_N`. -/
noncomputable def qPochZInf : PSQZ :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin (m + 1)))

lemma constantCoeff_qPochZInf : PowerSeries.constantCoeff qPochZInf = 1 := by
  ext m
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZInf, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  have h0 : PowerSeries.coeff 0 (qPochZFin (m + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, qPochZFin, map_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  rw [h0]

lemma isUnit_qPochZInf : IsUnit qPochZInf := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochZInf]
  exact isUnit_one

/-- Multiplicative inverse `1 / (z; q)_∞ ∈ ℤ[[q]][[z]]`. -/
noncomputable def invQPochZInf : PSQZ :=
  ↑(isUnit_qPochZInf.unit⁻¹)

lemma qPochZInf_func_eq : qPochZInf = (1 - PowerSeries.X) * scaleZ qPS qPochZInf := by
  apply PowerSeries.ext; intro k
  apply PowerSeries.ext; intro m
  have hL : PowerSeries.coeff m (PowerSeries.coeff k qPochZInf) =
      PowerSeries.coeff m (PowerSeries.coeff k (qPochZFin (m + 2))) := by
    rw [qPochZInf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact (coeff_qPochZFin_stable k m (m + 2) (by omega)).symm
  rw [hL, qPochZFin_step (m + 1)]
  cases k with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul]
    have h0 : PowerSeries.constantCoeff (scaleZ qPS (qPochZFin (m + 1))) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scaleZ, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, qPochZFin, map_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    have h0' : PowerSeries.constantCoeff (scaleZ qPS qPochZInf) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scaleZ, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qPochZInf]
    rw [h0, h0']
  | succ k =>
    have hsub : ∀ f : PSQZ,
        PowerSeries.coeff (k + 1) ((1 - PowerSeries.X) * f) =
          PowerSeries.coeff (k + 1) f - PowerSeries.coeff k f := fun f ↦ by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    rw [hsub, hsub, map_sub, map_sub, coeff_scaleZ, coeff_scaleZ, coeff_scaleZ, coeff_scaleZ]
    have hpow : ∀ (j r : ℕ),
        PowerSeries.coeff m (qPS ^ j * PowerSeries.coeff r (qPochZFin (m + 1))) =
          PowerSeries.coeff m (qPS ^ j * PowerSeries.coeff r qPochZInf) := by
      intro j r
      simp only [qPS, PowerSeries.coeff_X_pow_mul']
      split_ifs with hjm
      · rw [qPochZInf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact coeff_qPochZFin_stable r (m - j) (m + 1) (by omega)
      · rfl
    rw [hpow (k + 1) (k + 1), hpow k k]

/-- **Row 5.2.2 (`p4:lem:euler2`, formal power series in `ℤ[[q]][[z]]`).**
1. `[z^k](z; q)_∞ = (-1)^k q^{C(k,2)} / (q)_k` in `ℤ[[q]]`;
2. `[z^k](1 / (z; q)_∞) = 1 / (q)_k` in `ℤ[[q]]`;
3. `(z; q)_N = ∑_{k=0}^N (-1)^k q^{C(k,2)} [N; k]_q z^k` in `ℤ[[q]][[z]]`. -/
theorem euler_expansions_PS :
    (∀ k : ℕ, PowerSeries.coeff k qPochZInf =
      (-1 : PSQ) ^ k * qPS ^ (k.choose 2) * invQPochPS 1 one_pos k) ∧
    (∀ k : ℕ, PowerSeries.coeff k invQPochZInf = invQPochPS 1 one_pos k) ∧
    (∀ N : ℕ, qPochZFin N =
      ∑ k ∈ Finset.range (N + 1),
        PowerSeries.C ((-1 : PSQ) ^ k * qPS ^ (k.choose 2) *
          (gaussBinomPoly N k : PSQ)) * PowerSeries.X ^ k) := by
  have h1 : ∀ k : ℕ,
      qPochPS 1 k * PowerSeries.coeff k qPochZInf = (-1 : PSQ) ^ k * qPS ^ (k.choose 2) := by
    intro k
    induction k with
    | zero =>
      simp only [qPochPS, Finset.prod_range_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_qPochZInf, pow_zero]
      have h02 : Nat.choose 0 2 = 0 := by decide
      rw [h02, pow_zero]
    | succ k ih =>
      have hfe := congrArg (PowerSeries.coeff (k + 1)) qPochZInf_func_eq
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_scaleZ, coeff_scaleZ] at hfe
      have hstep : (1 - qPS ^ (k + 1)) * PowerSeries.coeff (k + 1) qPochZInf =
          -(qPS ^ k * PowerSeries.coeff k qPochZInf) := by
        linear_combination hfe
      have hqP : qPochPS 1 (k + 1) = qPochPS 1 k * (1 - qPS ^ (k + 1)) := by
        unfold qPochPS; rw [Finset.prod_range_succ, Nat.add_comm 1 k]; rfl
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hqP, mul_assoc, hstep, mul_neg, ← mul_assoc, mul_comm (qPochPS 1 k) (qPS ^ k),
        mul_assoc, ih, hch, pow_succ, pow_add]
      ring
  have h2 : ∀ k : ℕ, qPochPS 1 k * PowerSeries.coeff k invQPochZInf = 1 := by
    have hinv_fe : scaleZ qPS invQPochZInf = (1 - PowerSeries.X) * invQPochZInf := by
      have hmul : qPochZInf * invQPochZInf = 1 := isUnit_qPochZInf.mul_val_inv
      have hsc : scaleZ qPS qPochZInf * scaleZ qPS invQPochZInf = 1 := by
        rw [← scaleZ_mul, hmul, scaleZ_one]
      calc scaleZ qPS invQPochZInf
          = (qPochZInf * invQPochZInf) * scaleZ qPS invQPochZInf := by rw [hmul, one_mul]
        _ = ((1 - PowerSeries.X) * scaleZ qPS qPochZInf * invQPochZInf) *
              scaleZ qPS invQPochZInf := by rw [← qPochZInf_func_eq]
        _ = (1 - PowerSeries.X) * invQPochZInf *
              (scaleZ qPS qPochZInf * scaleZ qPS invQPochZInf) := by ring
        _ = (1 - PowerSeries.X) * invQPochZInf := by rw [hsc, mul_one]
    intro k
    induction k with
    | zero =>
      have hc : PowerSeries.constantCoeff invQPochZInf = 1 := by
        have h := congrArg PowerSeries.constantCoeff isUnit_qPochZInf.mul_val_inv
        rw [map_mul, constantCoeff_qPochZInf, one_mul, map_one] at h
        exact h
      simp [qPochPS, PowerSeries.coeff_zero_eq_constantCoeff, hc]
    | succ k ih =>
      have hfe := congrArg (PowerSeries.coeff (k + 1)) hinv_fe
      rw [coeff_scaleZ, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hfe
      have hstep : (1 - qPS ^ (k + 1)) * PowerSeries.coeff (k + 1) invQPochZInf =
          PowerSeries.coeff k invQPochZInf := by
        linear_combination -hfe
      have hqP : qPochPS 1 (k + 1) = qPochPS 1 k * (1 - qPS ^ (k + 1)) := by
        unfold qPochPS; rw [Finset.prod_range_succ, Nat.add_comm 1 k]; rfl
      rw [hqP, mul_assoc, hstep, ih]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun N ↦ ?_⟩
  · calc PowerSeries.coeff k qPochZInf
        = invQPochPS 1 one_pos k * (qPochPS 1 k * PowerSeries.coeff k qPochZInf) := by
          rw [← mul_assoc, invQPochPS_mul_qPochPS, one_mul]
      _ = (-1 : PSQ) ^ k * qPS ^ (k.choose 2) * invQPochPS 1 one_pos k := by rw [h1 k]; ring
  · calc PowerSeries.coeff k invQPochZInf
        = invQPochPS 1 one_pos k * (qPochPS 1 k * PowerSeries.coeff k invQPochZInf) := by
          rw [← mul_assoc, invQPochPS_mul_qPochPS, one_mul]
      _ = invQPochPS 1 one_pos k := by rw [h2 k, mul_one]
  · -- Finite q-binomial theorem by induction on N (matching coeff k via Pascal right)
    have hpascal : ∀ (n k : ℕ),
        gaussBinomPoly (n + 1) (k + 1) =
          Polynomial.X ^ (n - k) * gaussBinomPoly n k + gaussBinomPoly n (k + 1) := by
      intro n k
      refine poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ ?_
      have hqN1 := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (n + 1)
      have hqN := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq n
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X,
        ← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly (n + 1) _ hqN1,
        ← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly n _ hqN]
      exact MockTheta.BaileyChain.gaussBinom_succ_right n k hqN1
    have hgb_self : ∀ n : ℕ, gaussBinomPoly n n = 1 := fun n ↦
      poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ by
        rw [← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly n n
          (MockTheta.BaileyChain.qPochhammer_self_ne_zero hq n),
          MockTheta.BaileyChain.gaussBinom_self n (MockTheta.BaileyChain.qPochhammer_self_ne_zero hq n),
          map_one]
    have hgb_gt : ∀ n k : ℕ, n < k → gaussBinomPoly n k = 0 := fun n k hk ↦
      poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ by
        rw [← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly n k
          (MockTheta.BaileyChain.qPochhammer_self_ne_zero hq n),
          MockTheta.BaileyChain.gaussBinom_of_gt hk, map_zero]
    induction N with
    | zero => simp [qPochZFin, gaussBinomPoly]
    | succ N ih =>
      unfold qPochZFin
      rw [Finset.prod_range_succ]
      change qPochZFin N * (1 - PowerSeries.X * PowerSeries.C (qPS ^ N)) = _
      rw [ih]
      apply PowerSeries.ext; intro k
      have hsum_coeff : ∀ (M k' : ℕ) (f : ℕ → PSQ),
          PowerSeries.coeff k' (∑ j ∈ Finset.range (M + 1), PowerSeries.C (f j) * PowerSeries.X ^ j) =
            if k' ≤ M then f k' else 0 := by
        intro M k' f
        rw [map_sum]
        have hterm : ∀ j, PowerSeries.coeff k' (PowerSeries.C (f j) * PowerSeries.X ^ j) =
            if j = k' then f j else 0 := fun j ↦ by
          rw [mul_comm, PowerSeries.coeff_X_pow_mul']
          split_ifs with h1 h2 h2
          · subst h2; simp
          · have hlt : 0 < k' - j := by omega
            simp [PowerSeries.coeff_C, hlt.ne']
          · omega
          · rfl
        simp_rw [hterm]
        simp [Finset.mem_range]
      rw [mul_sub, mul_one, map_sub, hsum_coeff, hsum_coeff]
      cases k with
      | zero =>
        simp [PowerSeries.coeff_zero_eq_constantCoeff, gaussBinomPoly]
      | succ k =>
        have hmulX : PowerSeries.coeff (k + 1)
            ((∑ j ∈ Finset.range (N + 1),
                PowerSeries.C ((-1 : PSQ) ^ j * qPS ^ (j.choose 2) * (gaussBinomPoly N j : PSQ)) *
                  PowerSeries.X ^ j) *
              (PowerSeries.X * PowerSeries.C (qPS ^ N))) =
            qPS ^ N * (if k ≤ N then
              (-1 : PSQ) ^ k * qPS ^ (k.choose 2) * (gaussBinomPoly N k : PSQ) else 0) := by
          rw [show (∑ j ∈ Finset.range (N + 1),
                PowerSeries.C ((-1 : PSQ) ^ j * qPS ^ (j.choose 2) * (gaussBinomPoly N j : PSQ)) *
                  PowerSeries.X ^ j) * (PowerSeries.X * PowerSeries.C (qPS ^ N)) =
              PowerSeries.X * (PowerSeries.C (qPS ^ N) * ∑ j ∈ Finset.range (N + 1),
                PowerSeries.C ((-1 : PSQ) ^ j * qPS ^ (j.choose 2) * (gaussBinomPoly N j : PSQ)) *
                  PowerSeries.X ^ j) by ring]
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
          congr 1
          exact hsum_coeff N k _
        rw [hmulX]
        by_cases hkN : k + 1 ≤ N + 1
        · have hkN' : k ≤ N := by omega
          rw [if_pos hkN, if_pos hkN']
          by_cases hklt : k + 1 ≤ N
          · rw [if_pos hklt, hpascal N k]
            have hcast : ((Polynomial.X ^ (N - k) * gaussBinomPoly N k +
                gaussBinomPoly N (k + 1) : Polynomial ℤ) : PSQ) =
                qPS ^ (N - k) * (gaussBinomPoly N k : PSQ) + (gaussBinomPoly N (k + 1) : PSQ) := by
              simp [qPS]
            rw [hcast]
            have hch : (k + 1).choose 2 + (N - k) = k.choose 2 + N := by
              have : (k + 1).choose 2 = k.choose 2 + k := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
              omega
            have hpow : qPS ^ ((k + 1).choose 2) * qPS ^ (N - k) = qPS ^ (k.choose 2) * qPS ^ N := by
              rw [← pow_add, ← pow_add, hch]
            rw [pow_succ (-1 : PSQ)]
            linear_combination ((-1 : PSQ) ^ k * (gaussBinomPoly N k : PSQ)) * hpow
          · have hkeq : k = N := by omega
            subst hkeq
            rw [if_neg (by omega), hgb_self (k + 1), hgb_self k]
            have hch : (k + 1).choose 2 = k.choose 2 + k := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            rw [hch, pow_add, pow_succ (-1 : PSQ)]
            simp; ring
        · rw [if_neg hkN, if_neg (by omega), if_neg (by omega), mul_zero, sub_zero]

/-- Shifted finite `q`-Pochhammer `(zq; q)_m = scaleZ q (qPochZFin m) ∈ ℤ[[q]][[z]]`. -/
noncomputable def qPochZFinShift (a m : ℕ) : PSQZ :=
  scaleZ (qPS ^ a) (qPochZFin m)

lemma isUnit_qPochZFinShift (a m : ℕ) : IsUnit (qPochZFinShift a m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    qPochZFinShift, coeff_scaleZ, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    qPochZFin, map_prod]
  rw [Finset.prod_eq_one fun i _ ↦ by simp]
  exact isUnit_one

/-- `1 / (zq; q)_m ∈ ℤ[[q]][[z]]`. -/
noncomputable def invQPochZFinShift (a m : ℕ) : PSQZ :=
  ↑((isUnit_qPochZFinShift a m).unit⁻¹)

/-- Shifted infinite `q`-Pochhammer `(zq^a; q)_∞ = scaleZ (q^a) (z; q)_∞ ∈ ℤ[[q]][[z]]`. -/
noncomputable def qPochZInfShift (a : ℕ) : PSQZ :=
  scaleZ (qPS ^ a) qPochZInf

private lemma qPochZInf_split (m : ℕ) :
    qPochZInf = qPochZFin m * qPochZInfShift m := by
  induction m with
  | zero =>
    apply PowerSeries.ext; intro k
    simp [qPochZFin, qPochZInfShift, coeff_scaleZ]
  | succ m ih =>
    calc qPochZInf
        = (1 - PowerSeries.X) * scaleZ qPS qPochZInf := qPochZInf_func_eq
      _ = (1 - PowerSeries.X) * scaleZ qPS (qPochZFin m * qPochZInfShift m) := by rw [← ih]
      _ = (1 - PowerSeries.X) * scaleZ qPS (qPochZFin m) * scaleZ qPS (qPochZInfShift m) := by
          rw [scaleZ_mul, mul_assoc]
      _ = qPochZFin (m + 1) * qPochZInfShift (m + 1) := by
          rw [← qPochZFin_step m, qPochZInfShift, qPochZInfShift, scaleZ_comp, ← pow_succ']

private lemma qPochZInfShift_split (m : ℕ) :
    qPochZInfShift 1 = qPochZFinShift 1 m * qPochZInfShift (m + 1) := by
  have h := congrArg (scaleZ qPS) (qPochZInf_split m)
  rw [scaleZ_mul] at h
  simpa only [qPochZInfShift, qPochZFinShift, pow_one, scaleZ_comp, ← pow_succ'] using h

/-- `m`-th term of the Cauchy / Durfee square LHS in `ℤ[[q]][[z]]`:
`z^m q^{m²} / ((q)_m (zq; q)_m)`. -/
noncomputable def cauchyTermPS (m : ℕ) : PSQZ :=
  PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
    invQPochZFinShift 1 m

/-- Formal sum `∑_{m ≥ 0} z^m q^{m²} / ((q)_m (zq; q)_m) ∈ ℤ[[q]][[z]]` (the `m`-th term has
`z`-order `≥ m`, so `[z^N]` is a finite sum over `m ≤ N`). -/
noncomputable def cauchyLHSPS : PSQZ :=
  PowerSeries.mk fun N ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff N (cauchyTermPS m)

/-- **Row 5.2.4 (`p4:lem:cauchy`, formal power series in `ℤ[[q]][[z]]`).**
In `ℤ[[q]][[z]]`:
`(zq; q)_∞ · ∑_{m ≥ 0} z^m q^{m²} / ((q)_m (zq; q)_m) = 1`
(equivalently `cauchyLHSPS = (qPochZInfShift 1)⁻¹`). -/
theorem cauchy_durfee_PS :
    qPochZInfShift 1 * cauchyLHSPS = 1 := by
  have hterm_zero : ∀ m k : ℕ, k < m → PowerSeries.coeff k (cauchyTermPS m) = 0 := by
    intro m k hkm
    unfold cauchyTermPS
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hkm)]
  have hcoeff_prod : ∀ N : ℕ,
      PowerSeries.coeff N (qPochZInfShift 1 * cauchyLHSPS) =
        ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N (qPochZInfShift 1 * cauchyTermPS m) := by
    intro N
    rw [PowerSeries.coeff_mul]
    have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        PowerSeries.coeff p.1 (qPochZInfShift 1) * PowerSeries.coeff p.2 cauchyLHSPS =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ m ∈ Finset.range (N + 1),
            PowerSeries.coeff p.1 (qPochZInfShift 1) * PowerSeries.coeff p.2 (cauchyTermPS m) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [cauchyLHSPS, PowerSeries.coeff_mk, Finset.mul_sum]
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
      rw [hterm_zero m p.2 (by omega), mul_zero]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_mul]
  apply PowerSeries.ext; intro N
  rw [hcoeff_prod N]
  have hcancel : ∀ m : ℕ,
      qPochZInfShift 1 * cauchyTermPS m =
        PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
          qPochZInfShift (m + 1) := by
    intro m
    unfold cauchyTermPS
    rw [qPochZInfShift_split m]
    have hinv : qPochZFinShift 1 m * invQPochZFinShift 1 m = 1 :=
      (isUnit_qPochZFinShift 1 m).mul_val_inv
    calc qPochZFinShift 1 m * qPochZInfShift (m + 1) *
          (PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
            invQPochZFinShift 1 m)
        = PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
            qPochZInfShift (m + 1) * (qPochZFinShift 1 m * invQPochZFinShift 1 m) := by ring
      _ = _ := by rw [hinv, mul_one]
  simp_rw [hcancel]
  cases N with
  | zero =>
    have hinv0 : invQPochPS 1 one_pos 0 = 1 := by
      have h := qPochPS_mul_invQPochPS one_pos 0
      simpa [qPochPS] using h
    have hconst : PowerSeries.constantCoeff (scaleZ qPS qPochZInf) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scaleZ, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qPochZInf]
    simp [qPochZInfShift, PowerSeries.coeff_zero_eq_constantCoeff, hinv0, hconst]
  | succ N' =>
    set N := N' + 1
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero N')]
    suffices hmul : qPochPS 1 N *
        ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N
            (PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
              qPochZInfShift (m + 1)) = 0 by
      calc ∑ m ∈ Finset.range (N + 1), _
          = invQPochPS 1 one_pos N * (qPochPS 1 N * ∑ m ∈ Finset.range (N + 1), _) := by
            rw [← mul_assoc, invQPochPS_mul_qPochPS, one_mul]
        _ = 0 := by rw [hmul, mul_zero]
    have hgb_prod : ∀ k ≤ N,
        qPochPS 1 N = qPochPS 1 k * qPochPS 1 (N - k) * (gaussBinomPoly N k : PSQ) := by
      intro k hk
      have hpoly : qPochPoly N = qPochPoly k * qPochPoly (N - k) * gaussBinomPoly N k := by
        refine poly_eq_of_aeval_eq_on_disc fun q _ hq ↦ ?_
        have hqN := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq N
        have hqk := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq k
        have hqNk := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq (N - k)
        simp only [map_mul, aeval_qPochPoly,
          ← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly N k hqN,
          MockTheta.BaileyChain.gaussBinom_of_le hk]
        field_simp [hqk, hqNk]
      have hcast := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hpoly
      have hqP : ∀ n : ℕ, (qPochPoly n : PSQ) = qPochPS 1 n := by
        intro n
        change Polynomial.coeToPowerSeries.ringHom (qPochPoly n) = qPochPS 1 n
        simp only [qPochPoly, qPochPS, map_prod, map_sub, map_one, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Nat.add_comm 1 j]
      simpa only [map_mul, Polynomial.coeToPowerSeries.ringHom_apply, hqP] using hcast
    rw [Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range (N + 1),
        qPochPS 1 N * PowerSeries.coeff N
            (PowerSeries.X ^ m * PowerSeries.C (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m) *
              qPochZInfShift (m + 1)) =
          (((-1 : Polynomial ℤ) ^ (N - m) *
            Polynomial.X ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) *
            gaussBinomPoly N (N - m) : Polynomial ℤ) : PSQ) := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul', if_pos hmN, PowerSeries.coeff_C_mul,
        qPochZInfShift, coeff_scaleZ, euler_expansions_PS.1 (N - m)]
      have hgp := hgb_prod (N - m) (Nat.sub_le N m)
      rw [Nat.sub_sub_self hmN] at hgp
      rw [hgp]
      have hpow : qPS ^ (m ^ 2) * ((qPS ^ (m + 1)) ^ (N - m) * qPS ^ ((N - m).choose 2)) =
          qPS ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) := by
        rw [← pow_mul, mul_comm (m + 1) (N - m), ← pow_add, ← pow_add, Nat.add_assoc]
      have hsimp : qPochPS 1 (N - m) * qPochPS 1 m * (gaussBinomPoly N (N - m) : PSQ) *
          (qPS ^ (m ^ 2) * invQPochPS 1 one_pos m *
            ((qPS ^ (m + 1)) ^ (N - m) *
              ((-1 : PSQ) ^ (N - m) * qPS ^ ((N - m).choose 2) *
                invQPochPS 1 one_pos (N - m)))) =
          (-1 : PSQ) ^ (N - m) *
            (qPS ^ (m ^ 2) * ((qPS ^ (m + 1)) ^ (N - m) * qPS ^ ((N - m).choose 2))) *
            (gaussBinomPoly N (N - m) : PSQ) *
            (qPochPS 1 m * invQPochPS 1 one_pos m) *
            (qPochPS 1 (N - m) * invQPochPS 1 one_pos (N - m)) := by ring
      rw [hsimp, qPochPS_mul_invQPochPS, qPochPS_mul_invQPochPS, mul_one, mul_one, hpow]
      simp [qPS]
    rw [Finset.sum_congr rfl hterm]
    have hsum_cast : (∑ m ∈ Finset.range (N + 1),
        (((-1 : Polynomial ℤ) ^ (N - m) *
          Polynomial.X ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) *
          gaussBinomPoly N (N - m) : Polynomial ℤ) : PSQ)) =
        ((∑ m ∈ Finset.range (N + 1),
          (-1 : Polynomial ℤ) ^ (N - m) *
            Polynomial.X ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) *
            gaussBinomPoly N (N - m) : Polynomial ℤ) : PSQ) := by
      simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
        (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) _ _).symm
    rw [hsum_cast]
    suffices hpoly0 : ∑ m ∈ Finset.range (N + 1),
        (-1 : Polynomial ℤ) ^ (N - m) *
          Polynomial.X ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) *
          gaussBinomPoly N (N - m) = 0 by
      rw [hpoly0, Polynomial.coe_zero]
    refine poly_eq_of_aeval_eq_on_disc fun q hq0 hq1 ↦ ?_
    have hqne : q ≠ 0 := norm_pos_iff.mp hq0
    have hqN := MockTheta.BaileyChain.qPochhammer_self_ne_zero hq1 N
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, map_zero,
      ← MockTheta.BaileyChain.gaussBinom_eq_aeval_poly N _ hqN]
    have hreidx : ∑ m ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ (N - m) * q ^ (m ^ 2 + (N - m) * (m + 1) + (N - m).choose 2) *
            gaussBinom N (N - m) q =
        ∑ d ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ d * q ^ ((N - d) ^ 2 + d * ((N - d) + 1) + d.choose 2) *
            gaussBinom N d q := by
      rw [← Finset.sum_range_reflect (fun d ↦ (-1 : ℂ) ^ d *
        q ^ ((N - d) ^ 2 + d * ((N - d) + 1) + d.choose 2) * gaussBinom N d q) (N + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [Nat.add_sub_cancel_right]
      rw [Nat.sub_sub_self hmN]
    have hterm2 : ∀ d ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ d * q ^ ((N - d) ^ 2 + d * ((N - d) + 1) + d.choose 2) * gaussBinom N d q =
          q ^ (N ^ 2) *
            ((-1 : ℂ) ^ d * q ^ (d.choose 2) * gaussBinom N d q * (q ^ (1 - (N : ℤ))) ^ d) := by
      intro d hd
      have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hpow : q ^ ((N - d) ^ 2 + d * ((N - d) + 1) + d.choose 2) =
          q ^ (N ^ 2) * q ^ (d.choose 2) * (q ^ (1 - (N : ℤ))) ^ d := by
        rw [← zpow_natCast q, ← zpow_natCast q (N ^ 2), ← zpow_natCast q (d.choose 2),
          ← zpow_natCast (q ^ (1 - (N : ℤ))) d, ← zpow_mul, ← zpow_add₀ hqne, ← zpow_add₀ hqne]
        refine congrArg (q ^ ·) ?_
        have hsub : ((N - d : ℕ) : ℤ) = (N : ℤ) - (d : ℤ) := Nat.cast_sub hdN
        push_cast [hsub]; ring
      rw [hpow]; ring
    rw [hreidx, Finset.sum_congr rfl hterm2, ← Finset.mul_sum, ← (euler_expansions hq1).2.2 N]
    have hzero : qPochhammer (q ^ (1 - (N : ℤ))) q N = 0 := by
      rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
      refine ⟨N', by omega, ?_⟩
      rw [← zpow_natCast q N', ← zpow_add₀ hqne]
      have hexp : 1 - (N : ℤ) + (N' : ℤ) = 0 := by push_cast [N]; ring
      rw [hexp, zpow_zero]
    rw [hzero, mul_zero]

/-! ### Row 5.2.6: Clean `bailey_limit` dropping unused `hj : j ≤ 2` -/

/-- **Row 5.2.6 (clean).** Limiting Bailey lemma for ALL `j : ℕ` (dropping the unused `hj : j ≤ 2`
from `SeventhOrder.bailey_limit`). -/
theorem bailey_limit_clean {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ)
    {α β : ℕ → ℂ} (hbp : MockTheta.BaileyChain.BaileyPair (q ^ j) q α β)
    (hgrowth : ∃ C R : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n) :
    ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * β n =
      (1 / qPochhammerInf (q ^ j * q) q) *
        ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * α n := by
  obtain ⟨M1, hM1pos, hM1⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hq
  obtain ⟨M2, _, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq (x := q ^ j * q)
    (fun k hk ↦ by
      have h1 : ‖q ^ j * q * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_succ, ← pow_add] at h1
      have hlt : ‖q‖ ^ (j + 1 + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith)
  obtain ⟨C₀, R₀, hα₀⟩ := hgrowth
  let C : ℝ := |C₀|
  let R : ℝ := max |R₀| 1
  have hC0 : 0 ≤ C := abs_nonneg C₀
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hα : ∀ n : ℕ, ‖α n‖ ≤ C * R ^ n := fun n ↦
    calc ‖α n‖ ≤ C₀ * R₀ ^ n := hα₀ n
      _ ≤ |C₀ * R₀ ^ n| := le_abs_self _
      _ = C * |R₀| ^ n := by rw [abs_mul, abs_pow]
      _ ≤ C * R ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n) hC0
  have hsum_gauss : Summable (fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * R ^ r) := by
    have ht : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ r) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht) (1 / (2 * R)) (by positivity)
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective K))
    have hqK : ‖q‖ ^ (m + K) ≤ 1 / (2 * R) := by
      have h1 := hK (m + K) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) _)] at h1
      exact h1.le
    have hmul : ‖q‖ ^ (m + K) * R ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hqK hR0.le
      have h2 : 1 / (2 * R) * R = 1 / 2 := by field_simp [hR0.ne']
      linarith
    have hsq : ‖q‖ ^ ((m + K) ^ 2) * R ^ (m + K) = (‖q‖ ^ (m + K) * R) ^ (m + K) := by
      rw [mul_pow, ← pow_mul, sq]
    rw [hsq]; exact pow_le_pow_left₀ (by positivity) hmul (m + K)
  let f : ℕ → ℕ → ℂ := fun r m ↦
    (q ^ j) ^ (r + m) * q ^ ((r + m) ^ 2) * α r /
      (qPochhammer q q m * qPochhammer (q ^ j * q) q (2 * r + m))
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
    have hgeom : Summable (fun m : ℕ ↦ ‖q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (C * M1 * M2) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖q‖ ^ p.2)) :=
      (hsum_gauss.mul_of_nonneg hgeom (fun _ ↦ by positivity)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _)).mul_left (C * M1 * M2)
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
    simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hqj_le : (‖q‖ ^ j) ^ (p.1 + p.2) ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) j) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hsq_le : ‖q‖ ^ ((p.1 + p.2) ^ 2) ≤ ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 := by
      rw [← pow_add]
      have hle : p.1 ^ 2 + p.2 ≤ (p.1 + p.2) ^ 2 := by
        have hm : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow (by norm_num) p.2
        have hsq : (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * p.1 * p.2 + p.2 ^ 2 := by ring
        omega
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    have h1 : (‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2) ≤
        ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2 := by
      calc _ ≤ 1 * (‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2) :=
            mul_le_mul hqj_le hsq_le (pow_nonneg (norm_nonneg q) _) zero_le_one
        _ = _ := one_mul _
    have h3 : ‖(qPochhammer q q p.2)⁻¹‖ * ‖(qPochhammer (q ^ j * q) q (2 * p.1 + p.2))⁻¹‖ ≤
        M1 * M2 := mul_le_mul (hM1 p.2) (hM2 (2 * p.1 + p.2)) (norm_nonneg _) hM1pos.le
    calc (‖q‖ ^ j) ^ (p.1 + p.2) * ‖q‖ ^ ((p.1 + p.2) ^ 2) * ‖α p.1‖ *
          (‖(qPochhammer q q p.2)⁻¹‖ * ‖(qPochhammer (q ^ j * q) q (2 * p.1 + p.2))⁻¹‖)
        ≤ ((‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ p.2) * (C * R ^ p.1)) * (M1 * M2) :=
          mul_le_mul (mul_le_mul h1 (hα p.1) (norm_nonneg _) (by positivity)) h3
            (by positivity) (by positivity)
      _ = (C * M1 * M2) * ((‖q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖q‖ ^ p.2) := by ring
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
        dsimp only
        have h1 : r + (n - r) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hr)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨r, m⟩ ↦ by simp }
  have hsum_sig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f s.2.1 (s.1 - s.2.1)) :=
    (e.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
  have hLHS : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' n : ℕ, (q ^ j) ^ n * q ^ (n ^ 2) * β n := by
    rw [← e.tsum_eq]
    change ∑' s : Σ n : ℕ, Fin (n + 1), f s.2.1 (s.1 - s.2.1) = _
    rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦ f r (n - r)), hbp n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [f]
    have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrn
    have h2 : 2 * r + (n - r) = n + r := by omega
    rw [h1, h2]; ring
  have hRHS : ∑' p : ℕ × ℕ, f p.1 p.2 =
      (1 / qPochhammerInf (q ^ j * q) q) * ∑' r : ℕ, (q ^ j) ^ r * q ^ (r ^ 2) * α r := by
    rw [hsum_f.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hterm : ∀ m : ℕ,
        f r m = ((q ^ j) ^ r * q ^ (r ^ 2) * α r / qPochhammer (q ^ j * q) q (2 * r)) *
          ((q ^ (j + 2 * r)) ^ m * q ^ (m ^ 2) /
            (qPochhammer q q m * qPochhammer (q ^ (j + 2 * r) * q) q m)) := by
      intro m
      simp only [f]
      have hsp := MockTheta.BaileyChain.qPochhammer_add (q ^ j * q) q (2 * r) m
      have harg : q ^ j * q * q ^ (2 * r) = q ^ (j + 2 * r) * q := by
        rw [mul_right_comm, ← pow_add]
      rw [harg] at hsp
      have hpow : (q ^ j) ^ (r + m) * q ^ ((r + m) ^ 2) =
          ((q ^ j) ^ r * q ^ (r ^ 2)) * ((q ^ (j + 2 * r)) ^ m * q ^ (m ^ 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      rw [hsp, hpow]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, cauchy_durfee hq (j + 2 * r)]
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ j * q) hq (2 * r)
    have harg : q ^ j * q * q ^ (2 * r) = q ^ (j + 2 * r) * q := by
      rw [mul_right_comm, ← pow_add]
    rw [harg] at hsp
    rw [hsp, div_mul_div_comm, mul_one, one_div, inv_mul_eq_div]
  rw [← hLHS, hRHS]

/-! ### Rows 5.3.2 & 5.3.3: Cone sum `D_λ` and reindexing extended to `λ = k2 / 2 ∈ ½ℤ` -/

/-- **Row 5.3.2 (`p4:def:conesum`, extended to `λ = k2 / 2 ∈ ½ℤ`).**
Given `r = q^{1/2}` (so `q = r²`), defines
`D_{k2/2}(r²) = (∑_{a,b ≥ 0} - ∑_{a,b < 0}) (-1)^{a+b} r^{2 ℰ(a,b) + k2(a+b)}`.
For even `k2 = 2λ`, this agrees identically with `heckeSum (r ^ 2) lam`. -/
noncomputable def heckeSumHalf (r : ℂ) (k2 : ℤ) : ℂ :=
  (∑' p : ℕ × ℕ,
    (-1 : ℂ) ^ (p.1 + p.2) *
      r ^ (2 * heckeExp (p.1 : ℤ) (p.2 : ℤ) + k2 * ((p.1 : ℤ) + (p.2 : ℤ)))) -
  (∑' p : ℕ × ℕ,
    (-1 : ℂ) ^ (p.1 + p.2) *
      r ^ (2 * heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
        k2 * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ))))

theorem heckeSumHalf_two_mul (r : ℂ) (lam : ℤ) :
    heckeSumHalf r (2 * lam) = heckeSum (r ^ 2) lam := by
  unfold heckeSumHalf heckeSum
  refine congrArg₂ (· - ·) (tsum_congr fun p ↦ ?_) (tsum_congr fun p ↦ ?_)
  · rw [show 2 * heckeExp (p.1 : ℤ) (p.2 : ℤ) + 2 * lam * ((p.1 : ℤ) + (p.2 : ℤ)) =
        ((2 : ℕ) : ℤ) * (heckeExp (p.1 : ℤ) (p.2 : ℤ) + lam * ((p.1 : ℤ) + (p.2 : ℤ))) by
          push_cast; ring,
      zpow_mul, zpow_natCast]
  · rw [show 2 * heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
        2 * lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ)) =
        ((2 : ℕ) : ℤ) * (heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
          lam * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ))) by push_cast; ring,
      zpow_mul, zpow_natCast]

private lemma summable_sigma_fin_half {r : ℂ} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (C D : ℕ) {g : (Σ n : ℕ, Fin (n + 1)) → ℂ} {E : (Σ n : ℕ, Fin (n + 1)) → ℤ}
    (hnorm : ∀ s, ‖g s‖ = ‖r‖ ^ E s)
    (hE : ∀ s, (s.1 : ℤ) ^ 2 - (C : ℤ) * (s.1 : ℤ) - (D : ℤ) ≤ E s) :
    Summable g := by
  have ht : Filter.Tendsto (fun k : ℕ ↦ ‖r‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht) (1 / 4) (by norm_num)
  have hrM : ‖r‖ ^ M ≤ 1 / 4 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg r) M)] at h1
    exact h1.le
  let K : ℕ := C + D + M + 1
  have h2pow : ∀ n : ℕ, (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast at ih ⊢; rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  have houter : Summable (fun n : ℕ ↦ ∑' m : Fin (n + 1), ‖g ⟨n, m⟩‖) := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective K))
    rw [tsum_fintype]
    have hterm : ∀ m : Fin (n + K + 1), ‖g ⟨n + K, m⟩‖ ≤ (1 / 4 : ℝ) ^ (n + K) := by
      intro m
      rw [hnorm ⟨n + K, m⟩]
      have hle : ((M * (n + K) : ℕ) : ℤ) ≤ E ⟨n + K, m⟩ := by
        have h1 := hE ⟨n + K, m⟩; dsimp only at h1
        have hK : (C : ℤ) + (D : ℤ) + (M : ℤ) + 1 ≤ ((n + K : ℕ) : ℤ) := by
          simp only [K]; push_cast; omega
        have h2 : (M : ℤ) * ((n + K : ℕ) : ℤ) ≤
            ((n + K : ℕ) : ℤ) ^ 2 - (C : ℤ) * ((n + K : ℕ) : ℤ) - (D : ℤ) := by nlinarith
        rw [Nat.cast_mul]; exact h2.trans h1
      calc ‖r‖ ^ E ⟨n + K, m⟩ ≤ ‖r‖ ^ ((M * (n + K) : ℕ) : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hle
        _ = (‖r‖ ^ M) ^ (n + K) := by rw [zpow_natCast, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ (n + K) := pow_le_pow_left₀ (pow_nonneg (norm_nonneg r) M) hrM _
    calc ∑ m : Fin (n + K + 1), ‖g ⟨n + K, m⟩‖
        ≤ ∑ _m : Fin (n + K + 1), (1 / 4 : ℝ) ^ (n + K) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ((n + K + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + K) := by simp
      _ ≤ (2 : ℝ) ^ (n + K) * (1 / 4 : ℝ) ^ (n + K) :=
          mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add, Nat.cast_one] using h2pow (n + K))
            (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + K) := by rw [← mul_pow]; norm_num
  exact ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, houter⟩).of_norm

/-- **Row 5.3.3 (`p4:lem:cone`, extended to all half-integers `λ = k2 / 2 ∈ ½ℤ`).**
For `0 < ‖r‖ < 1` (with `q = r²`) and arbitrary `k2 : ℤ`, `D_{k2/2}(r²)` reindexes via
`T_n(r²)` and `T'_n(r²)`. -/
theorem cone_reindex_half {r : ℂ} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) (k2 : ℤ) :
    heckeSumHalf r k2 =
      (∑' n : ℕ,
        (-1 : ℂ) ^ n * r ^ (3 * (n : ℤ) ^ 2 + (n : ℤ) + k2 * (n : ℤ)) * Tpoly (r ^ 2) n) -
      (∑' n : ℕ,
        (-1 : ℂ) ^ (n + 2) *
          r ^ (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) - k2 * ((n + 2 : ℕ) : ℤ)) *
          Tpoly' (r ^ 2) (n + 2)) := by
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
  have h2E : ∀ a b : ℤ, 2 * heckeExp a b = 3 * (a + b) ^ 2 + (a + b) + 2 * (a * b) := by
    intro a b
    have h := cone_reindex.1 a b
    have hdvd : (2 : ℤ) ∣ 3 * (a + b) ^ 2 + (a + b) := by
      rcases Int.even_or_odd (a + b) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * (t + t) + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by rw [ht]; ring⟩
    rw [h, mul_add, Int.mul_ediv_cancel' hdvd]
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by
        dsimp only
        have h1 : m + (n - m) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  unfold heckeSumHalf
  refine congrArg₂ (· - ·) ?_ ?_
  · let f1 : ℕ × ℕ → ℂ := fun p ↦
      (-1 : ℂ) ^ (p.1 + p.2) *
        r ^ (2 * heckeExp (p.1 : ℤ) (p.2 : ℤ) + k2 * ((p.1 : ℤ) + (p.2 : ℤ)))
    have hsum1 : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f1 (e s)) := by
      refine summable_sigma_fin_half hr0 hr1 k2.natAbs 0
        (E := fun s ↦ 2 * heckeExp ((e s).1 : ℤ) ((e s).2 : ℤ) +
          k2 * (((e s).1 : ℤ) + ((e s).2 : ℤ)))
        (fun s ↦ by simp only [f1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow])
        (fun s ↦ ?_)
      rcases s with ⟨n, ⟨m, hm⟩⟩
      have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
      have hadd : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.add_sub_cancel' hmn
      simp only [e, Equiv.coe_fn_mk, Nat.cast_zero, sub_zero]
      rw [h2E, hadd]
      have hprod : (0 : ℤ) ≤ (m : ℤ) * ((n - m : ℕ) : ℤ) := by positivity
      have hk : -(k2.natAbs : ℤ) * (n : ℤ) ≤ k2 * (n : ℤ) := by
        have h1 : -(k2.natAbs : ℤ) ≤ k2 := by have := neg_abs_le k2; rwa [← Int.natCast_natAbs] at this
        nlinarith
      nlinarith
    rw [← e.tsum_eq f1, hsum1.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f1 (m, n - m)), Tpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have haddN : m + (n - m) = n := Nat.add_sub_cancel' hmn
    have haddZ : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast haddN
    simp only [f1]
    rw [haddN, h2E, haddZ]
    have hexp :
        3 * (n : ℤ) ^ 2 + (n : ℤ) + 2 * ((m : ℤ) * ((n - m : ℕ) : ℤ)) + k2 * (n : ℤ) =
          (3 * (n : ℤ) ^ 2 + (n : ℤ) + k2 * (n : ℤ)) + ((2 * (m * (n - m)) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_add₀ hr_ne, zpow_natCast, pow_mul]; ring
  · let f2 : ℕ × ℕ → ℂ := fun p ↦
      (-1 : ℂ) ^ (p.1 + p.2) *
        r ^ (2 * heckeExp (-((p.1 + 1 : ℕ) : ℤ)) (-((p.2 + 1 : ℕ) : ℤ)) +
          k2 * (-((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ)))
    have hsum2 : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f2 (e s)) := by
      refine summable_sigma_fin_half hr0 hr1 k2.natAbs (2 * k2.natAbs)
        (E := fun s ↦ 2 * heckeExp (-(((e s).1 + 1 : ℕ) : ℤ)) (-(((e s).2 + 1 : ℕ) : ℤ)) +
          k2 * (-(((e s).1 + 1 : ℕ) : ℤ) + -(((e s).2 + 1 : ℕ) : ℤ)))
        (fun s ↦ by simp only [f2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow])
        (fun s ↦ ?_)
      rcases s with ⟨n, ⟨m, hm⟩⟩
      have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
      have hadd : -((m + 1 : ℕ) : ℤ) + -((n - m + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by
        have := Nat.add_sub_cancel' hmn; omega
      simp only [e, Equiv.coe_fn_mk]
      rw [h2E, hadd]
      have hprod : (0 : ℤ) ≤ (-((m + 1 : ℕ) : ℤ)) * (-((n - m + 1 : ℕ) : ℤ)) := by
        rw [neg_mul_neg]; positivity
      have hk : -(k2.natAbs : ℤ) * ((n + 2 : ℕ) : ℤ) ≤ k2 * (-((n + 2 : ℕ) : ℤ)) := by
        have h1 : k2 ≤ (k2.natAbs : ℤ) := by have := le_abs_self k2; rwa [← Int.natCast_natAbs] at this
        nlinarith
      push_cast at hk ⊢; nlinarith
    rw [← e.tsum_eq f2, hsum2.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f2 (m, n - m)), Tpoly', Finset.mul_sum]
    have hIoo : Finset.Ioo 0 (n + 2) = (Finset.range (n + 1)).image (· + 1) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIoo, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have haddN : m + (n - m) = n := Nat.add_sub_cancel' hmn
    have haddZ : -((m + 1 : ℕ) : ℤ) + -((n - m + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by omega
    have hsubN : n + 2 - (m + 1) = n - m + 1 := by omega
    simp only [f2]
    rw [haddN, h2E, haddZ, hsubN]
    have hsign : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n + 2) := by rw [pow_add]; norm_num
    have hexp :
        3 * (-((n + 2 : ℕ) : ℤ)) ^ 2 + -((n + 2 : ℕ) : ℤ) +
          2 * (-((m + 1 : ℕ) : ℤ) * -((n - m + 1 : ℕ) : ℤ)) + k2 * -((n + 2 : ℕ) : ℤ) =
          (3 * ((n + 2 : ℕ) : ℤ) ^ 2 - ((n + 2 : ℕ) : ℤ) - k2 * ((n + 2 : ℕ) : ℤ)) +
            ((2 * ((m + 1) * (n - m + 1)) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_add₀ hr_ne, zpow_natCast, pow_mul, hsign]; ring

/-! ### Row 5.8.6: Holomorphic primitives on `ℍ` for piecewise `C¹` paths -/

/-- A piecewise `C¹` path in `ℍ` on `[0, 1]`: continuous on `[0, 1]`, valued in `ℍ`, with a
finite partition `0 = t 0 < t 1 < ... < t m = 1` on each subinterval `[t i, t (i + 1)]` of
which `γ` agrees with a `C¹` segment `seg i : [0, 1] → ℍ`. -/
structure PiecewiseC1PathUHP where
  m : ℕ
  hm : 0 < m
  seg : Fin m → ℝ → ℂ
  hcont : ∀ i : Fin m, ContinuousOn (seg i) (Icc 0 1)
  huhp : ∀ (i : Fin m) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → 0 < (seg i t).im
  hdiff : ∀ i : Fin m, DifferentiableOn ℝ (seg i) (Icc 0 1)
  hderiv_cont : ∀ i : Fin m, ContinuousOn (deriv (seg i)) (Icc 0 1)
  hjoin : ∀ (i : ℕ) (hi : i + 1 < m), seg ⟨i, by omega⟩ 1 = seg ⟨i + 1, hi⟩ 0

/-- **Row 5.8.6 (`p4:lem:Hprimitive`, piecewise `C¹` paths).** Every holomorphic function
`f : ℍ → ℂ` has a holomorphic primitive `F` on `ℍ` with `F' = f` such that:
1. For every `P : PiecewiseC1PathUHP` (concatenation of `m` segments `seg i` on `[0, 1]` with
   matching endpoints), `∑ i, ∫₀¹ f(seg_i(t)) seg_i'(t) dt = F(end) - F(start)`;
2. For any `γ : ℝ → ℂ` and monotone (`≤`) partition `t₀ ≤ t₁ ≤ ... ≤ t_m` such that on each
   piece `I_i = Icc (t i.castSucc) (t i.succ)`, `γ` is continuous, valued in `ℍ`, differentiable
   within `I_i`, and satisfies `ContinuousOn (deriv γ) I_i` with the **two-sided** `deriv`,
   `∑ i, ∫_{t_i}^{t_{i+1}} f(γ(s)) (deriv γ s) ds = F(γ(t_m)) - F(γ(t₀))`.
   Note: because conjunct 4 uses two-sided `deriv γ`, at any genuine corner where `γ` is not
   differentiable in `ℝ` one has `deriv γ = 0`, so `ContinuousOn (deriv γ) I_i` fails unless the
   derivative vanishes there (it is not equivalent to piecewise `C¹` with corners). For genuine
   corners using one-sided `derivWithin`, see
   `SeventhOrder.upperHalfPlane_hasPrimitive_piecewiseC1_corners` (`MockTheta/SeventhOrder/FormalBaileyLimitCorneredPaths.lean`). -/
theorem upperHalfPlane_hasPrimitive_piecewiseC1 {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → deriv F z = f z) ∧
      (∀ P : PiecewiseC1PathUHP,
        (∑ i : Fin P.m, ∫ t in (0 : ℝ)..1, f (P.seg i t) * deriv (P.seg i) t) =
          F (P.seg ⟨P.m - 1, by have := P.hm; omega⟩ 1) - F (P.seg ⟨0, P.hm⟩ 0)) ∧
      (∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (γ : ℝ → ℂ),
        (∀ i : Fin m, t i.castSucc ≤ t i.succ) →
        (∀ i : Fin m, ContinuousOn γ (Icc (t i.castSucc) (t i.succ))) →
        (∀ i : Fin m, ∀ s ∈ Icc (t i.castSucc) (t i.succ), 0 < (γ s).im) →
        (∀ i : Fin m, DifferentiableOn ℝ γ (Icc (t i.castSucc) (t i.succ))) →
        (∀ i : Fin m, ContinuousOn (deriv γ) (Icc (t i.castSucc) (t i.succ))) →
        (∑ i : Fin m, ∫ s in (t i.castSucc)..(t i.succ), f (γ s) * deriv γ s) =
          F (γ (t (Fin.last m))) - F (γ (t 0))) := by
  obtain ⟨F, hF, hderiv, hC1⟩ := upperHalfPlane_hasPrimitive hf
  have huhp_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hderF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z := fun z hz ↦ by
    rw [← hderiv z hz]
    exact (hF.differentiableAt (huhp_open.mem_nhds hz)).hasDerivAt
  refine ⟨F, hF, hderiv, ?_, ?_⟩
  · intro P
    have hseg : ∀ i : Fin P.m,
        (∫ t in (0 : ℝ)..1, f (P.seg i t) * deriv (P.seg i) t) =
          F (P.seg i 1) - F (P.seg i 0) :=
      fun i ↦ hC1 (P.seg i) (P.hcont i) (P.huhp i) (P.hdiff i) (P.hderiv_cont i)
    simp_rw [hseg]
    -- Telescope using `P.hjoin`
    have htele : ∀ (k : ℕ) (hk : k < P.m),
        (∑ i ∈ Finset.range (k + 1),
          if hi : i < P.m then F (P.seg ⟨i, hi⟩ 1) - F (P.seg ⟨i, hi⟩ 0) else 0) =
          F (P.seg ⟨k, hk⟩ 1) - F (P.seg ⟨0, P.hm⟩ 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp [hk]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega), dif_pos hk, P.hjoin k hk]
        ring
    have hsum_fin : (∑ i : Fin P.m, (F (P.seg i 1) - F (P.seg i 0))) =
        ∑ i ∈ Finset.range ((P.m - 1) + 1),
          if hi : i < P.m then F (P.seg ⟨i, hi⟩ 1) - F (P.seg ⟨i, hi⟩ 0) else 0 := by
      rw [Nat.sub_add_cancel P.hm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hsum_fin]
    exact htele (P.m - 1) (by have := P.hm; omega)
  · intro m t γ hle hcont huhp hdiff hderiv_cont
    have hseg : ∀ i : Fin m,
        (∫ s in (t i.castSucc)..(t i.succ), f (γ s) * deriv γ s) =
          F (γ (t i.succ)) - F (γ (t i.castSucc)) := by
      intro i
      have hcomp : ContinuousOn (fun s ↦ F (γ s)) (Icc (t i.castSucc) (t i.succ)) := fun s hs ↦
        (hderF _ (huhp i s hs)).continuousAt.comp_continuousWithinAt (hcont i s hs)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hle i) hcomp ?_ ?_
      · intro s hs
        have hγs : HasDerivAt γ (deriv γ s) s :=
          ((hdiff i).differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        exact (hderF _ (huhp i s (Ioo_subset_Icc_self hs))).comp s hγs
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (hle i)]
        exact (hf.continuousOn.comp (hcont i) fun s hs ↦ huhp i s hs).mul (hderiv_cont i)
    simp_rw [hseg]
    have hfin_tele : ∀ (n : ℕ) (g : Fin (n + 1) → ℂ),
        (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hcongr : (∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc)) =
            ∑ i : Fin n, ((fun j : Fin (n + 1) ↦ g j.castSucc) i.succ -
              (fun j : Fin (n + 1) ↦ g j.castSucc) i.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Fin.castSucc_succ]
        rw [hcongr, ih (fun j ↦ g j.castSucc)]
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
        rw [hlast, h0]; ring
    exact hfin_tele m (fun j ↦ F (γ (t j)))

end MockTheta.SeventhOrder

/-! ## Fifth order functions: Rows 6.2.5, 6.3.6, 6.6.2, 6.6.5, 6.6.8, 6.6.11 -/

namespace MockTheta.FifthOrder.Bailey

open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

private lemma summable_norm_pow_sq_mul' {Q : ℂ} (hQ : ‖Q‖ < 1) {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun r : ℕ ↦ ‖Q‖ ^ (r ^ 2) * R ^ r) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht : Filter.Tendsto (fun r : ℕ ↦ ‖Q‖ ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht) (1 / (2 * R)) (by positivity)
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective K))
  have hQK : ‖Q‖ ^ (m + K) ≤ 1 / (2 * R) := by
    have h1 := hK (m + K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg Q) _)] at h1
    exact h1.le
  have hmul : ‖Q‖ ^ (m + K) * R ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hQK hR0.le
    have h2 : 1 / (2 * R) * R = 1 / 2 := by field_simp [hR0.ne']
    linarith
  have hsq : ‖Q‖ ^ ((m + K) ^ 2) * R ^ (m + K) = (‖Q‖ ^ (m + K) * R) ^ (m + K) := by
    rw [mul_pow, ← pow_mul, sq]
  rw [hsq]; exact pow_le_pow_left₀ (by positivity) hmul (m + K)

/-! ### Row 6.2.5: Clean `limiting_lemma` dropping unused `hα` and `hβ` -/

/-- **Row 6.2.5 (clean).** Limiting Bailey lemma for `s ∈ {1, 2}`, `e : ℕ`, dropping the unused
holomorphy hypotheses `hα` and `hβ` from `FifthOrder.Bailey.limiting_lemma`. -/
theorem limiting_lemma_clean {s : ℕ} (hs : s = 1 ∨ s = 2) (e : ℕ)
    {α β : ℕ → ℂ → ℂ}
    (hbp : ∀ q : ℂ, ‖q‖ < 1 → IsPair s (q ^ e) q (fun n ↦ α n q) (fun n ↦ β n q))
    (hgrowth : ∀ ρ : ℝ, ρ < 1 → ∃ (K : ℝ) (k : ℕ),
      ∀ (n : ℕ) (q : ℂ), ‖q‖ ≤ ρ → ‖α n q‖ ≤ K * (1 + (n : ℝ)) ^ k)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * β n q‖) ∧
    Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * α n q‖) ∧
    ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q =
      (1 / qPochhammerInf (q ^ e * q ^ s) (q ^ s)) *
        ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * α n q := by
  have hs_pos : 0 < s := by rcases hs with rfl | rfl <;> omega
  set Q : ℂ := q ^ s
  have hQ : ‖Q‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hs_pos.ne'
  have hqpow_eq : ∀ n : ℕ, q ^ (s * n ^ 2) = Q ^ (n ^ 2) := fun n ↦ by
    dsimp only [Q]; rw [pow_mul]
  obtain ⟨K, k, hK⟩ := hgrowth ‖q‖ hq
  let C : ℝ := max K 0
  let R : ℝ := (2 : ℝ) ^ k
  have hC0 : 0 ≤ C := le_max_right K 0
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h1n_le_pow : ∀ n : ℕ, 1 + (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ']; linarith
  have hα_bdd : ∀ n : ℕ, ‖α n q‖ ≤ C * R ^ n := by
    intro n
    have h1 : ‖α n q‖ ≤ K * (1 + (n : ℝ)) ^ k := hK n q le_rfl
    have h2 : K * (1 + (n : ℝ)) ^ k ≤ C * (1 + (n : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)
    have h3 : (1 + (n : ℝ)) ^ k ≤ R ^ n := by
      have hp : (1 + (n : ℝ)) ^ k ≤ ((2 : ℝ) ^ n) ^ k :=
        pow_le_pow_left₀ (by positivity) (h1n_le_pow n) k
      have hpow : ((2 : ℝ) ^ n) ^ k = R ^ n := by
        dsimp only [R]; rw [← pow_mul, ← pow_mul, mul_comm]
      exact hp.trans_eq hpow
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hC0)
  have hsum_gauss : Summable (fun r : ℕ ↦ ‖Q‖ ^ (r ^ 2) * R ^ r) :=
    summable_norm_pow_sq_mul' hQ hR1
  have hsum_α : Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * α n q‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum_gauss.mul_left C)
    rw [hqpow_eq n, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hqe : (‖q‖ ^ e) ^ n ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) e) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 : (‖q‖ ^ e) ^ n * ‖Q‖ ^ (n ^ 2) ≤ ‖Q‖ ^ (n ^ 2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqe (pow_nonneg (norm_nonneg Q) _)
    calc (‖q‖ ^ e) ^ n * ‖Q‖ ^ (n ^ 2) * ‖α n q‖
        ≤ ‖Q‖ ^ (n ^ 2) * (C * R ^ n) :=
          mul_le_mul h1 (hα_bdd n) (norm_nonneg _) (pow_nonneg (norm_nonneg Q) _)
      _ = C * (‖Q‖ ^ (n ^ 2) * R ^ n) := by ring
  obtain ⟨M1, hM1pos, hM1⟩ := MockTheta.BaileyChain.qPochhammer_self_inv_norm_bdd hQ
  have haQ_ne : ∀ j : ℕ, (q ^ e * Q) * Q ^ j ≠ 1 := by
    intro j hj
    have h1 : ‖(q ^ e * Q) * Q ^ j‖ = 1 := by rw [hj, norm_one]
    rw [norm_mul, norm_mul, norm_pow q e, norm_pow Q j] at h1
    have hqe : ‖q‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hQj : ‖Q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
    have hle : ‖q‖ ^ e * ‖Q‖ * ‖Q‖ ^ j ≤ 1 * ‖Q‖ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hqe (norm_nonneg Q)) hQj
        (pow_nonneg (norm_nonneg Q) j) (by positivity)
    linarith
  obtain ⟨M2, _, hM2⟩ := MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hQ haQ_ne
  let f : ℕ → ℕ → ℂ := fun r m ↦
    (q ^ e) ^ (r + m) * Q ^ ((r + m) ^ 2) * α r q /
      (qPochhammer Q Q m * qPochhammer (q ^ e * Q) Q (2 * r + m))
  have hsum_f_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) := by
    have hgeom : Summable (fun m : ℕ ↦ ‖Q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg Q) hQ
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (C * M1 * M2) * ((‖Q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖Q‖ ^ p.2)) :=
      (hsum_gauss.mul_of_nonneg hgeom (fun _ ↦ by positivity)
        (fun _ ↦ pow_nonneg (norm_nonneg Q) _)).mul_left (C * M1 * M2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
    simp only [f, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hqe_le : (‖q‖ ^ e) ^ (p.1 + p.2) ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) e) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hsq_le : ‖Q‖ ^ ((p.1 + p.2) ^ 2) ≤ ‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2 := by
      rw [← pow_add]
      have hle : p.1 ^ 2 + p.2 ≤ (p.1 + p.2) ^ 2 := by
        have hm : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow (by norm_num) p.2
        have hsq : (p.1 + p.2) ^ 2 = p.1 ^ 2 + 2 * p.1 * p.2 + p.2 ^ 2 := by ring
        omega
      exact pow_le_pow_of_le_one (norm_nonneg Q) hQ.le hle
    have h1 : (‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2) ≤
        ‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2 := by
      calc _ ≤ 1 * (‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2) :=
            mul_le_mul hqe_le hsq_le (pow_nonneg (norm_nonneg Q) _) zero_le_one
        _ = _ := one_mul _
    have h3 : ‖(qPochhammer Q Q p.2)⁻¹‖ * ‖(qPochhammer (q ^ e * Q) Q (2 * p.1 + p.2))⁻¹‖ ≤
        M1 * M2 :=
      mul_le_mul (hM1 p.2) (hM2 (2 * p.1 + p.2)) (norm_nonneg _) hM1pos.le
    calc (‖q‖ ^ e) ^ (p.1 + p.2) * ‖Q‖ ^ ((p.1 + p.2) ^ 2) * ‖α p.1 q‖ *
          (‖(qPochhammer Q Q p.2)⁻¹‖ * ‖(qPochhammer (q ^ e * Q) Q (2 * p.1 + p.2))⁻¹‖)
        ≤ ((‖Q‖ ^ (p.1 ^ 2) * ‖Q‖ ^ p.2) * (C * R ^ p.1)) * (M1 * M2) :=
          mul_le_mul (mul_le_mul h1 (hα_bdd p.1) (norm_nonneg _) (by positivity)) h3
            (by positivity) (by positivity)
      _ = (C * M1 * M2) * ((‖Q‖ ^ (p.1 ^ 2) * R ^ p.1) * ‖Q‖ ^ p.2) := by ring
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hsum_f_norm.of_norm
  let eSig : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
        dsimp only
        have h1 : r + (n - r) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hr)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨r, m⟩ ↦ by simp }
  have hbp_term : ∀ n : ℕ,
      (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q = ∑ r ∈ Finset.range (n + 1), f r (n - r) := by
    intro n
    have hbpn : β n q = ∑ r ∈ Finset.range (n + 1),
        α r q / (qPochhammer Q Q (n - r) * qPochhammer (q ^ e * Q) Q (n + r)) := hbp q hq n
    rw [hqpow_eq n, hbpn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [f]
    have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrn
    have h2 : 2 * r + (n - r) = n + r := by omega
    rw [h1, h2]; ring
  have hsum_sig_norm : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ ‖f s.2.1 (s.1 - s.2.1)‖) :=
    (eSig.summable_iff (f := fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)).mpr hsum_f_norm
  have hsum_β : Summable (fun n : ℕ ↦ ‖(q ^ e) ^ n * q ^ (s * n ^ 2) * β n q‖) := by
    have hmaj : Summable (fun n : ℕ ↦ ∑ r : Fin (n + 1), ‖f r.1 (n - r.1)‖) :=
      (hsum_sig_norm.hasSum.sigma (fun _ ↦ hasSum_fintype _)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [hbp_term n, Fin.sum_univ_eq_sum_range (fun r ↦ ‖f r (n - r)‖)]
    exact norm_sum_le _ _
  have hsum_sig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ f s.2.1 (s.1 - s.2.1)) :=
    (eSig.summable_iff (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).mpr hsum_f
  have hLHS : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' n : ℕ, (q ^ e) ^ n * q ^ (s * n ^ 2) * β n q := by
    rw [← eSig.tsum_eq]
    change ∑' s : Σ n : ℕ, Fin (n + 1), f s.2.1 (s.1 - s.2.1) = _
    rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r ↦ f r (n - r)), ← hbp_term n]
  have hRHS : ∑' p : ℕ × ℕ, f p.1 p.2 =
      (1 / qPochhammerInf (q ^ e * Q) Q) *
        ∑' r : ℕ, (q ^ e) ^ r * q ^ (s * r ^ 2) * α r q := by
    rw [hsum_f.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hterm : ∀ m : ℕ,
        f r m = ((q ^ e) ^ r * Q ^ (r ^ 2) * α r q / qPochhammer (q ^ e * Q) Q (2 * r)) *
          ((q ^ e * Q ^ (2 * r)) ^ m * Q ^ (m ^ 2) /
            (qPochhammer Q Q m * qPochhammer ((q ^ e * Q ^ (2 * r)) * Q) Q m)) := by
      intro m
      simp only [f]
      have hsp := MockTheta.BaileyChain.qPochhammer_add (q ^ e * Q) Q (2 * r) m
      have harg : q ^ e * Q * Q ^ (2 * r) = q ^ e * Q ^ (2 * r) * Q := by ring
      rw [harg] at hsp
      have hpow : (q ^ e) ^ (r + m) * Q ^ ((r + m) ^ 2) =
          ((q ^ e) ^ r * Q ^ (r ^ 2)) * ((q ^ e * Q ^ (2 * r)) ^ m * Q ^ (m ^ 2)) := by
        rw [pow_add, mul_pow, ← pow_mul]
        have hQexp : Q ^ ((r + m) ^ 2) = Q ^ (r ^ 2) * Q ^ (2 * r * m) * Q ^ (m ^ 2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hQexp]; ring
      rw [hsp, hpow]; ring
    simp_rw [hterm]
    have hzq : ‖(q ^ e * Q ^ (2 * r)) * Q‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : ‖q‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have h2 : ‖Q‖ ^ (2 * r) ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
      have h3 : ‖q‖ ^ e * ‖Q‖ ^ (2 * r) * ‖Q‖ ≤ 1 * 1 * ‖Q‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg Q) _) zero_le_one) (norm_nonneg Q)
      linarith
    rw [tsum_mul_left, cauchy_durfee hQ hzq, hqpow_eq r]
    have hsp := MockTheta.BaileyChain.qPochhammerInf_split (q ^ e * Q) hQ (2 * r)
    have harg : q ^ e * Q * Q ^ (2 * r) = q ^ e * Q ^ (2 * r) * Q := by ring
    rw [harg] at hsp
    rw [hsp, div_mul_div_comm, mul_one, one_div, inv_mul_eq_div]
  exact ⟨hsum_β, hsum_α, by rw [← hLHS, hRHS]⟩

end MockTheta.FifthOrder.Bailey

namespace MockTheta.FifthOrder

open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

/-! ### Row 6.6.2: `Psi_props_full` bundling clauses (1), (3) with `Psi_even` -/

/-- **Row 6.6.2 (full form).** Bundles `Psi_even` with parity `Ψ(-ν) = Ψ(ν)`, anti-periodicity
`Ψ(ν + 1) = -Ψ(ν)`, and `Ψ(±1/6; τ) = η(τ)` from `SeventhOrder.innerTheta_props`. -/
theorem Psi_props_full :
    (∀ (ν : ℝ) (τ : ℂ), 0 < τ.im → Summable (fun m : ℤ ↦ ‖PsiTerm ν m τ‖)) ∧
    (∀ ν : ℝ,
      TendstoLocallyUniformlyOn (fun (s : Finset ℤ) (τ : ℂ) ↦ ∑ m ∈ s, PsiTerm ν m τ)
        (Psi ν) atTop {τ : ℂ | 0 < τ.im}) ∧
    (∀ {τ : ℂ}, 0 < τ.im →
      (∀ ν : ℝ, Psi (-ν) τ = Psi ν τ) ∧
      (∀ ν : ℝ, Psi (ν + 1) τ = -Psi ν τ) ∧
      (∀ k : ℤ, Psi ((k : ℝ) + 1 / 2) τ = 0) ∧
      Psi (1 / 6) τ = LerchSums.eta τ ∧
      Psi (-(1 / 6)) τ = LerchSums.eta τ) := by
  obtain ⟨habs, hunif, hhalf⟩ := Psi_even
  refine ⟨habs, hunif, fun {τ} hτ ↦ ?_⟩
  obtain ⟨-, hanti, hpar, hsixth, -, -⟩ := MockTheta.SeventhOrder.innerTheta_props hτ
  refine ⟨hpar, hanti, fun k ↦ hhalf k hτ, hsixth, ?_⟩
  show MockTheta.SeventhOrder.innerPsi (-(1 / 6)) τ = LerchSums.eta τ
  rw [hpar, hsixth]

/-! ### Row 6.6.5: Public item `(5)` `eta_triple` + bundled `Psi2_Phi2_eval_full` -/

private lemma eta_poch_pub (τ : ℂ) :
    LerchSums.eta τ = cexp (2 * π * I * τ / 24) * qPochhammerInf
      (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) := by
  unfold LerchSums.eta qPochhammerInf
  congr 1; refine tprod_congr fun n ↦ ?_; rw [pow_succ']

/-- **Row 6.6.5, item (5)** (`p5:lem:Psi2-Phi2-eval`). For all `τ ∈ ℍ`,
`η(τ/2) η((τ+1)/2) η(2τ) = ζ₄₈ η(τ)³`. -/
theorem eta_triple {τ : ℂ} (hτ : 0 < τ.im) :
    LerchSums.eta (τ / 2) * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) =
      MockTheta.SeventhOrder.zeta 48 * LerchSums.eta τ ^ 3 := by
  set p : ℂ := cexp (π * I * τ) with hpdef
  have hp : ‖p‖ < 1 := by
    rw [hpdef, Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : ((π : ℂ) * I * τ).re = -π * τ.im := by simp [Complex.mul_re]
    rw [hre]; nlinarith [Real.pi_pos]
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hnp : ‖-p‖ < 1 := by rw [norm_neg]; exact hp
  have e1 : cexp (2 * π * I * τ) = p ^ 2 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (2 * π * I * (2 * τ)) = p ^ 4 := by
    rw [hpdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (2 * π * I * (τ / 2)) = p := by rw [hpdef]; congr 1; ring
  have e4 : cexp (2 * π * I * ((τ + 1) / 2)) = -p := by
    rw [hpdef, show 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have hA : qPochhammerInf p p = qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp, show p * p = p ^ 2 by ring]
  have hB : qPochhammerInf (-p) (-p) =
      qPochhammerInf (-p) (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hnp, neg_sq, show -p * -p = p ^ 2 by ring]
  have hC : qPochhammerInf p (p ^ 2) * qPochhammerInf (-p) (p ^ 2) =
      qPochhammerInf (p ^ 2) (p ^ 4) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_mul_neg hp2, ← pow_mul]
  have hD : qPochhammerInf (p ^ 2) (p ^ 2) =
      qPochhammerInf (p ^ 2) (p ^ 4) * qPochhammerInf (p ^ 4) (p ^ 4) := by
    rw [MockThetaConjectures.Hickerson.qPochhammerInf_even_odd hp2, ← pow_mul, ← pow_add]
  rw [eta_poch_pub (τ / 2), eta_poch_pub ((τ + 1) / 2), eta_poch_pub (2 * τ), eta_poch_pub τ,
    e1, e2, e3, e4, hA, hB]
  have hx : cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) = MockTheta.SeventhOrder.zeta 48 * cexp (2 * π * I * τ / 24) ^ 3 := by
    rw [MockTheta.SeventhOrder.zeta, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination (qPochhammerInf (p ^ 2) (p ^ 2) ^ 3) * hx +
    (cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 2) *
      (congrArg (· * qPochhammerInf (p ^ 4) (p ^ 4)) hC) +
    (cexp (2 * π * I * (τ / 2) / 24) * cexp (2 * π * I * ((τ + 1) / 2) / 24) *
      cexp (2 * π * I * (2 * τ) / 24) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 2) * hD.symm

/-- **Row 6.6.5 (full form, items (1)–(5)).** Bundles `Psi2_eval`, `Phi2_eval`, and `eta_triple`. -/
theorem Psi2_Phi2_eval_full {τ : ℂ} (hτ : 0 < τ.im) :
    ((∀ ν : ℝ, Psi2 (-ν) τ = Psi2 ν τ) ∧
      (∀ ν : ℝ, Psi2 (ν + 1) τ = -Psi2 ν τ) ∧
      (∀ k : ℤ, Psi2 ((k : ℝ) + 1 / 2) τ = 0) ∧
      Psi2 0 τ = LerchSums.eta τ ^ 2 / LerchSums.eta (2 * τ) ∧
      Psi2 (1 / 4) τ = LerchSums.eta (τ / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ) ∧
    ((∀ ν : ℝ, Phi2 (-ν) τ = Phi2 ν τ) ∧
      (∀ ν : ℝ, Phi2 (ν + 1) τ = Phi2 ν τ) ∧
      Phi2 (1 / 4) τ =
        (MockTheta.SeventhOrder.zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) /
          LerchSums.eta τ) ∧
    LerchSums.eta (τ / 2) * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) =
      MockTheta.SeventhOrder.zeta 48 * LerchSums.eta τ ^ 3 :=
  ⟨Psi2_eval hτ, Phi2_eval hτ, eta_triple hτ⟩

namespace Fifth

open MockTheta.SeventhOrder (zeta)
open MockTheta.SeventeenFunctions.Fifth (psi0 psi1 phi0 phi1)

/-! ### Row 6.3.6: Andrews' `(A1)–(A4)` on the full unit disc `‖q‖ < 1` including `q = 0` -/

/-- **Row 6.3.6 (A1, full disc including `q = 0`).** -/
theorem hecke_psi0_disc {q : ℂ} (hq1 : ‖q‖ < 1) :
    1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
                (1 - q ^ (n + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpsi0 : psi0 0 = 0 := by
      unfold psi0
      rw [tsum_congr fun n ↦ ?_, tsum_zero]
      have hpos : 0 < (n + 1) * (n + 2) / 2 := by
        have : 2 ≤ (n + 1) * (n + 2) := by nlinarith
        omega
      rw [zero_pow hpos.ne', zero_mul]
    have hsum1 : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (0 : ℂ) ^ ((n + 1) ^ 2 + (n + 1))) = 0 := by
      rw [tsum_congr fun n ↦ ?_, tsum_zero]
      rw [zero_pow (by positivity), mul_zero]
    have hsum2 : (∑' n : ℕ,
        ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          (-1 : ℂ) ^ j *
            (0 : ℂ) ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
            (1 - (0 : ℂ) ^ (n + 1))) = 0 := by
      rw [tsum_congr fun n ↦ Finset.sum_eq_zero fun j hj ↦ ?_, tsum_zero]
      rw [Finset.mem_Ioo] at hj
      have hexp : 0 < ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) := by
        have h1 : 2 * ((n + 1) * (5 * (n + 1) - 1) / 2) = (n + 1) * (5 * (n + 1) - 1) := by
          have hd : 2 ∣ (n + 1) * (5 * (n + 1) - 1) := by
            rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (5 * (n + 1) - 1), by rw [hk]; ring⟩
            · exact ⟨(n + 1) * (5 * k + 2), by
                have : 5 * (n + 1) - 1 = 2 * (5 * k + 2) := by omega
                rw [this]; ring⟩
          exact Nat.mul_div_cancel' hd
        have h1Z : (2 : ℤ) * (((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) =
            ((n + 1 : ℤ) * (5 * (n + 1 : ℤ) - 1)) := by
          have := congrArg (Int.ofNat) h1
          have hsub : ((5 * (n + 1) - 1 : ℕ) : ℤ) = 5 * (n + 1 : ℤ) - 1 := by omega
          simpa [hsub] using this
        have h2Z : 2 * (j * (3 * j + 1) / 2) ≤ j * (3 * j + 1) := by omega
        have hj_lo : -(n : ℤ) ≤ j := by omega
        have hj_hi : j ≤ (n : ℤ) := by omega
        have hj2 : j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
        nlinarith
      rw [zero_zpow _ hexp.ne', mul_zero, zero_mul]
    have hpoch : qPochhammerInf (-(0 : ℂ)) 0 / qPochhammerInf 0 0 = 1 := by
      simp [qPochhammerInf]
    rw [hpsi0, hpoch, hsum1, hsum2]; ring
  · exact hecke_psi0 (norm_pos_iff.mpr hq0) hq1

/-- **Row 6.3.6 (A2, full disc including `q = 0`).** -/
theorem hecke_psi1_disc {q : ℂ} (hq1 : ‖q‖ < 1) :
    psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
              (1 - q ^ (2 * n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpsi1 : psi1 0 = 1 := by
      unfold psi1
      rw [tsum_eq_single 0]
      · simp [qPochhammer]
      · intro n hn
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hpos : 0 < n * (n + 1) / 2 := by
          have : 2 ≤ n * (n + 1) := by nlinarith
          omega
        rw [zero_pow hpos.ne', zero_mul]
    have hsum : (∑' n : ℕ,
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j *
            (0 : ℂ) ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
            (1 - (0 : ℂ) ^ (2 * n + 1))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hexp : 0 < (((n * (5 * n + 3) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) := by
          have h1 : 2 * (n * (5 * n + 3) / 2) = n * (5 * n + 3) := by
            have hd : 2 ∣ n * (5 * n + 3) := by
              rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
              · exact ⟨k * (5 * n + 3), by rw [hk]; ring⟩
              · exact ⟨n * (5 * k + 4), by
                  have : 5 * n + 3 = 2 * (5 * k + 4) := by omega
                  rw [this]; ring⟩
            exact Nat.mul_div_cancel' hd
          have h1Z : (2 : ℤ) * ((n * (5 * n + 3) / 2 : ℕ) : ℤ) = (n : ℤ) * (5 * (n : ℤ) + 3) := by
            exact_mod_cast h1
          have h2Z : 2 * (j * (3 * j + 1) / 2) ≤ j * (3 * j + 1) := by omega
          have hj2 : j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
          have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
          nlinarith
        rw [zero_zpow _ hexp.ne', mul_zero, zero_mul]
    have hpoch : qPochhammerInf (-(0 : ℂ)) 0 / qPochhammerInf 0 0 = 1 := by
      simp [qPochhammerInf]
    rw [hpsi1, hpoch, hsum, mul_one]
  · exact hecke_psi1 (norm_pos_iff.mpr hq0) hq1

/-- **Row 6.3.6 (A3, full disc including `q = 0`).** -/
theorem hecke_phi0_disc {q : ℂ} (hq1 : ‖q‖ < 1) :
    phi0 q =
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (6 * n + 3)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hphi0 : phi0 0 = 1 := by
      unfold phi0
      rw [tsum_eq_single 0]
      · simp [qPochhammer]
      · intro n hn
        rw [zero_pow (pow_ne_zero 2 hn), zero_mul]
    have hsum : (∑' n : ℕ,
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (-1 : ℂ) ^ j *
            (0 : ℂ) ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
            (1 - (0 : ℂ) ^ (6 * n + 3))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hexp : 0 < 5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j := by
          have hj2 : j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
          have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
          nlinarith
        rw [zero_zpow _ hexp.ne', mul_zero, zero_mul]
    have hpoch : qPochhammerInf (-(0 : ℂ)) ((0 : ℂ) ^ 2) /
        qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) = 1 := by
      simp [qPochhammerInf]
    rw [hphi0, hpoch, hsum, mul_one]
  · exact hecke_phi0 (norm_pos_iff.mpr hq0) hq1

/-- **Row 6.3.6 (A4, full disc including `q = 0`).** -/
theorem hecke_phi1_disc {q : ℂ} (hq1 : ‖q‖ < 1) :
    phi1 q =
      q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hphi1 : phi1 0 = 0 := by
      unfold phi1
      rw [tsum_congr fun n ↦ ?_, tsum_zero]
      rw [zero_pow (by positivity), zero_mul]
    simp [hphi1]
  · exact hecke_phi1 (norm_pos_iff.mpr hq0) hq1

/-! ### Row 6.6.8: Concluding prose remarks on `kappa_table` -/

/-- Surviving `κ`-values (those with `λ ≠ 1/2`) in `kappaList i j cIdx`. -/
noncomputable def survivingKappa (i : Fin 2) (j : Fin 6) (cIdx : Fin 2) : List ℝ :=
  ((kappaList i j cIdx).filter (fun e ↦ decide (e.2 ≠ (1 / 2 : ℝ)))).map Prod.fst

/-- **Row 6.6.8 (concluding prose remarks, TeX l. 14605–14615).**
1. In `A₁` (`i = 0`), every `(j, cIdx)` has a unique dying entry (`λ = 1/2`) and two surviving
   entries (`λ ∈ {1/6, 5/6}`).
2. In `A₂` (`i = 1`), `j ∈ {0, 1}` have a unique dying entry (`λ = 1/2`) and one surviving
   entry (`λ = 0`), while `j ∈ {2, 3, 4, 5}` have no dying entry (both entries have
   `λ ∈ {1/4, 3/4}`).
3. Across all 24 triples `(i, j, cIdx)`, there are `60 = 36 + 24` entries total, of which `16`
   die (`λ = 1/2`) and `44` survive.
4. `κ ↦ 1 - κ` symmetry for `A₁`:
   - for `f₀, f₁` (`j = 0, 1`), `κ ↦ 1 - κ` sends the surviving `c₁`-set onto the surviving
     `c₂`-set (as sets);
   - for `F₀(±q^{1/2})` (`j = 2, 4`), the reflected `c₁`-set and `c₂`-set are disjoint and
     their union is `{19/60, 29/60, 49/60, 59/60}`;
   - for `F₁(±q^{1/2})` (`j = 3, 5`), the reflected `c₁`-set and `c₂`-set are disjoint and
     their union is `{13/60, 23/60, 43/60, 53/60}`. -/
theorem kappa_table_remarks :
    (∀ (j : Fin 6) (cIdx : Fin 2),
      ((kappaList 0 j cIdx).filter (fun e ↦ decide (e.2 = (1 / 2 : ℝ)))).length = 1 ∧
      ∀ e ∈ kappaList 0 j cIdx, e.2 = 1 / 2 ∨ e.2 = 1 / 6 ∨ e.2 = 5 / 6) ∧
    (∀ (j : Fin 6) (cIdx : Fin 2),
      ((kappaList 1 j cIdx).filter (fun e ↦ decide (e.2 = (1 / 2 : ℝ)))).length =
        (if j = 0 ∨ j = 1 then 1 else 0) ∧
      ∀ e ∈ kappaList 1 j cIdx,
        (j = 0 ∨ j = 1 → e.2 = 1 / 2 ∨ e.2 = 0) ∧
        (¬(j = 0 ∨ j = 1) → e.2 = 1 / 4 ∨ e.2 = 3 / 4)) ∧
    ((∑ j : Fin 6, ∑ cIdx : Fin 2, (kappaList 0 j cIdx).length) = 36 ∧
      (∑ j : Fin 6, ∑ cIdx : Fin 2, (kappaList 1 j cIdx).length) = 24 ∧
      (∑ i : Fin 2, ∑ j : Fin 6, ∑ cIdx : Fin 2,
        ((kappaList i j cIdx).filter (fun e ↦ decide (e.2 = (1 / 2 : ℝ)))).length) = 16 ∧
      (∑ i : Fin 2, ∑ j : Fin 6, ∑ cIdx : Fin 2,
        ((kappaList i j cIdx).filter (fun e ↦ decide (e.2 ≠ (1 / 2 : ℝ)))).length) = 44) ∧
    (∀ j : Fin 6, (j = 0 ∨ j = 1) →
      ∀ κ : ℝ, κ ∈ survivingKappa 0 j 1 ↔ (1 - κ) ∈ survivingKappa 0 j 0) ∧
    (∀ j : Fin 6, (j = 2 ∨ j = 4) →
      (∀ κ : ℝ, ¬((1 - κ) ∈ survivingKappa 0 j 0 ∧ κ ∈ survivingKappa 0 j 1)) ∧
      ∀ κ : ℝ, ((1 - κ) ∈ survivingKappa 0 j 0 ∨ κ ∈ survivingKappa 0 j 1) ↔
        κ ∈ ([19 / 60, 29 / 60, 49 / 60, 59 / 60] : List ℝ)) ∧
    (∀ j : Fin 6, (j = 3 ∨ j = 5) →
      (∀ κ : ℝ, ¬((1 - κ) ∈ survivingKappa 0 j 0 ∧ κ ∈ survivingKappa 0 j 1)) ∧
      ∀ κ : ℝ, ((1 - κ) ∈ survivingKappa 0 j 0 ∨ κ ∈ survivingKappa 0 j 1) ↔
        κ ∈ ([13 / 60, 23 / 60, 43 / 60, 53 / 60] : List ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j cIdx
    fin_cases j <;> fin_cases cIdx <;> simp only [kappaList] <;>
      refine ⟨by norm_num, fun e he ↦ ?_⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at he;
       rcases he with rfl | rfl | rfl <;> norm_num)
  · intro j cIdx
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
    have hc : cIdx = 0 ∨ cIdx = 1 := by fin_cases cIdx <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp only [kappaList] <;>
      refine ⟨by norm_num, fun e he ↦ ?_⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at he;
       rcases he with rfl | rfl <;> constructor <;> intro h <;>
       first | (norm_num; done) | (exfalso; revert h; decide))
  · refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Fin.sum_univ_six, kappaList]
      norm_num
    · simp only [Fin.sum_univ_two, Fin.sum_univ_six, kappaList]
      norm_num
  · intro j hj κ
    rcases hj with rfl | rfl <;>
      simp only [survivingKappa, kappaList, List.filter] <;>
      norm_num <;> constructor <;> intro h <;> rcases h with h | h <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · intro j hj
    rcases hj with rfl | rfl <;>
      simp only [survivingKappa, kappaList, List.filter] <;>
      norm_num <;>
      constructor
    · intro κ h1; constructor <;> intro h2 <;> rcases h1 with h1 | h1 <;> linarith
    · intro κ; constructor
      · rintro ((h | h) | (h | h)) <;>
          first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
                  exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
      · rintro (h | h | h | h) <;>
          first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith)) |
                  exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))
    · intro κ h1; constructor <;> intro h2 <;> rcases h1 with h1 | h1 <;> linarith
    · intro κ; constructor
      · rintro ((h | h) | (h | h)) <;>
          first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
                  exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
      · rintro (h | h | h | h) <;>
          first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith)) |
                  exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))
  · intro j hj
    rcases hj with rfl | rfl <;>
      simp only [survivingKappa, kappaList, List.filter] <;>
      norm_num <;>
      constructor
    · intro κ h1; constructor <;> intro h2 <;> rcases h1 with h1 | h1 <;> linarith
    · intro κ; constructor
      · rintro ((h | h) | (h | h)) <;>
          first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
                  exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
      · rintro (h | h | h | h) <;>
          first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith)) |
                  exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))
    · intro κ h1; constructor <;> intro h2 <;> rcases h1 with h1 | h1 <;> linarith
    · intro κ; constructor
      · rintro ((h | h) | (h | h)) <;>
          first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
                  exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))
      · rintro (h | h | h | h) <;>
          first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith)) |
                  exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

/-! ### Row 6.6.11: Public intermediate constant-product table `m Ξ_κ = ε(λ) K e(λ θ)` -/

/-- The constant `K` in the intermediate table `m Ξ_κ = ε(λ) K e(λ θ)` of Lemma `p5:lem:phase-ledger`. -/
noncomputable def phaseLedgerK : Fin 2 → Fin 6 → ℂ
  | 0, 0 => 1 / 2
  | 0, 1 => 1 / 2
  | 0, 2 => 1 / 2
  | 0, 3 => 1 / 2
  | 0, 4 => 1 / 2 * zeta 8
  | 0, 5 => 1 / 2 * zeta 8
  | 1, 0 => zeta 12
  | 1, 1 => zeta 12
  | 1, 2 => 1 / 2 * zeta 60 ^ (-1 : ℤ)
  | 1, 3 => 1 / 2 * zeta 60 ^ (-7 : ℤ)
  | 1, 4 => 1 / 2 * (zeta 16 * zeta 48)
  | 1, 5 => 1 / 2 * (zeta 16 * zeta 48)

/-- The sign `ε(λ) ∈ {-1, 0, +1}` in `m Ξ_κ = ε(λ) K e(λ θ)` of Lemma `p5:lem:phase-ledger`
(for `λ ∈ [0, 1)` appearing in `kappaList i j cIdx`). -/
noncomputable def phaseLedgerEps (i : Fin 2) (j : Fin 6) (lam : ℝ) : ℂ :=
  if i = 0 then
    if lam = 1 / 6 then 1 else if lam = 5 / 6 then -1 else 0
  else if j = 0 ∨ j = 1 then
    if lam = 0 then 1 else 0
  else if j = 2 ∨ j = 3 then
    if lam = 1 / 4 ∨ lam = 3 / 4 then 1 else 0
  else
    if lam = 1 / 4 then 1 else if lam = 3 / 4 then -1 else 0

set_option maxHeartbeats 400000 in
/-- **Row 6.6.11 (intermediate constant-product table, `p5:lem:phase-ledger`).**
For every component `(i, j)`, `cIdx : Fin 2`, `τ ∈ ℍ`, entry `(κ, λ) ∈ kappaList i j cIdx`,
and strip representative `μ₀` with `B_i(c, μ₀)/(2 Q_i(c)) = κ` and `μ₀ - κ c = (λ + k) g`,
the product `m · Ξ_{μ₀}` is the `τ`-independent constant
`m · Ξ_{μ₀} = ε(λ) · K · e(λ θ)` where `θ = B_i(g, b^⊥)`. -/
theorem phase_ledger_const_product (i : Fin 2) (j : Fin 6) (cIdx : Fin 2)
    {τ : ℂ} (hτ : 0 < τ.im) (μ₀ : Fin 2 → ℝ) (κ lam : ℝ) (k : ℤ)
    (hmem : (κ, lam) ∈ kappaList i j cIdx)
    (hκ : B5 i (cVec i cIdx) μ₀ / (2 * Q5 i (cVec i cIdx)) = κ)
    (hμ : μ₀ - κ • cVec i cIdx = (lam + (k : ℝ)) • perpGen cIdx) :
    let c := cVec i cIdx
    let b := dataB i j
    let g := perpGen cIdx
    let θ := B5 i g (b - (B5 i c b / (2 * Q5 i c)) • c)
    multPref i j τ * innerXi i c μ₀ b τ =
      phaseLedgerEps i j lam * phaseLedgerK i j * cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) := by
  intro c b g θ
  obtain ⟨-, -, hinner⟩ := inner_theta i cIdx
  obtain ⟨-, hθ0, hθ1, hXi⟩ := hinner j
  have hμ' : μ₀ - (B5 i c μ₀ / (2 * Q5 i c)) • c = (lam + (k : ℝ)) • g := by rw [hκ]; exact hμ
  have hXi' := hXi μ₀ (lam + (k : ℝ)) hτ hμ'
  have heta : LerchSums.eta τ ≠ 0 := LerchSums.eta_ne_zero τ hτ
  have heta2 : LerchSums.eta (2 * τ) ≠ 0 := LerchSums.eta_ne_zero (2 * τ) (by simp; linarith)
  have hshift_anti : ∀ (f : ℝ → ℂ), (∀ x, f (x + 1) = -f x) → (∃ n : ℤ, θ = (n : ℝ) + 1 / 2) →
      cexp (2 * π * I * (((lam + (k : ℝ)) * θ : ℝ) : ℂ)) * f (lam + (k : ℝ)) =
        cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * f lam := by
    intro f hf ⟨n, hn⟩
    have hcexp : cexp (2 * π * I * (θ : ℂ)) = -1 := by
      rw [hn]
      have : 2 * π * I * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) + π * I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    have hper : Function.Periodic (fun l : ℝ ↦ cexp (2 * π * I * ((l * θ : ℝ) : ℂ)) * f l) 1 := by
      intro l
      dsimp only
      have hexp : 2 * π * I * (((l + 1) * θ : ℝ) : ℂ) =
          2 * π * I * ((l * θ : ℝ) : ℂ) + 2 * π * I * (θ : ℂ) := by push_cast; ring
      rw [hf l, hexp, Complex.exp_add, hcexp]; ring
    simpa [mul_one] using (hper.int_mul k) lam
  have hshift_per : ∀ (f : ℝ → ℂ), (∀ x, f (x + 1) = f x) → (∃ n : ℤ, θ = (n : ℝ)) →
      cexp (2 * π * I * (((lam + (k : ℝ)) * θ : ℝ) : ℂ)) * f (lam + (k : ℝ)) =
        cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * f lam := by
    intro f hf ⟨n, hn⟩
    have hcexp : cexp (2 * π * I * (θ : ℂ)) = 1 := by
      rw [hn]
      have : 2 * π * I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hper : Function.Periodic (fun l : ℝ ↦ cexp (2 * π * I * ((l * θ : ℝ) : ℂ)) * f l) 1 := by
      intro l
      dsimp only
      have hexp : 2 * π * I * (((l + 1) * θ : ℝ) : ℂ) =
          2 * π * I * ((l * θ : ℝ) : ℂ) + 2 * π * I * (θ : ℂ) := by push_cast; ring
      rw [hf l, hexp, Complex.exp_add, hcexp]; ring
    simpa [mul_one] using (hper.int_mul k) lam
  have hi : i = 0 ∨ i = 1 := match i with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  rcases hi with rfl | rfl
  · -- Family A₁ (`i = 0`)
    have hθodd : ∃ n : ℤ, θ = (n : ℝ) + 1 / 2 := hθ0 rfl
    have hX := hXi'.1 hθodd
    rw [if_pos rfl] at hX
    rw [hX, hshift_anti (fun x ↦ Psi x τ) (Psi_props_full.2.2 hτ).2.1 hθodd]
    have hlam : lam = 1 / 2 ∨ lam = 1 / 6 ∨ lam = 5 / 6 :=
      (kappa_table_remarks.1 j cIdx).2 (κ, lam) hmem
    have hPsi56 : Psi (5 / 6) τ = -LerchSums.eta τ := by
      have := (Psi_props_full.2.2 hτ).2.1 (-(1 / 6))
      rw [show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num, (Psi_props_full.2.2 hτ).2.2.2.2] at this
      exact this
    have hPsi12 : Psi (1 / 2) τ = 0 := by
      simpa using (Psi_props_full.2.2 hτ).2.2.1 0
    have hPsi16 : Psi (1 / 6) τ = LerchSums.eta τ := (Psi_props_full.2.2 hτ).2.2.2.1
    suffices hprod : multPref 0 j τ * Psi lam τ = phaseLedgerEps 0 j lam * phaseLedgerK 0 j by
      linear_combination cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * hprod
    rcases hlam with rfl | rfl | rfl <;> fin_cases j <;>
      simp only [multPref, phaseLedgerEps, phaseLedgerK, hPsi12, hPsi16, hPsi56] <;>
      norm_num <;> field_simp [heta]
  · -- Family A₂ (`i = 1`)
    have hlam_all := (kappa_table_remarks.2.1 j cIdx).2 (κ, lam) hmem
    by_cases hj01 : j = 0 ∨ j = 1
    · have hθodd : ∃ n : ℤ, θ = (n : ℝ) + 1 / 2 := by
        have hnotint : ¬ ∃ n : ℤ, θ = (n : ℝ) := by
          rw [hθ1 rfl]; rcases hj01 with rfl | rfl <;> decide
        obtain ⟨m, hm⟩ := (hinner j).1
        have hm_odd : m % 2 = 1 := by
          by_contra h
          have hev : m % 2 = 0 := by omega
          apply hnotint
          refine ⟨m / 2, ?_⟩
          have : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) := by exact_mod_cast (show m = 2 * (m / 2) by omega)
          linarith
        refine ⟨m / 2, ?_⟩
        have : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
        linarith
      have hX := hXi'.1 hθodd
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hX
      rw [hX, hshift_anti (fun x ↦ Psi2 x τ) (Psi2_eval hτ).2.1 hθodd]
      have hPsi0 := (Psi2_eval hτ).2.2.2.1
      have hPsi12 : Psi2 (1 / 2) τ = 0 := by simpa using (Psi2_eval hτ).2.2.1 0
      suffices hprod : multPref 1 j τ * Psi2 lam τ = phaseLedgerEps 1 j lam * phaseLedgerK 1 j by
        linear_combination cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * hprod
      rcases hlam_all.1 hj01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;>
        simp only [multPref, phaseLedgerEps, phaseLedgerK, hPsi0, hPsi12] <;>
        norm_num <;> field_simp [heta, heta2]
    · by_cases hj23 : j = 2 ∨ j = 3
      · have hθint : ∃ n : ℤ, θ = (n : ℝ) := (hθ1 rfl).mpr hj23
        have hX := hXi'.2 rfl hθint
        rw [hX, hshift_per (fun x ↦ Phi2 x τ) (Phi2_eval hτ).2.1 hθint]
        have hPhi14 := (Phi2_eval hτ).2.2
        have hPhi34 : Phi2 (3 / 4) τ = Phi2 (1 / 4) τ := by
          rw [← (Phi2_eval hτ).1, ← (Phi2_eval hτ).2.1]; norm_num
        have ht := eta_triple hτ
        have hz48 : zeta 48 ≠ 0 := Complex.exp_ne_zero _
        have hkey : (zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ *
            LerchSums.eta (τ / 2) = LerchSums.eta τ ^ 2 := by
          calc (zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ *
                LerchSums.eta (τ / 2)
              = (zeta 48)⁻¹ *
                  (LerchSums.eta (τ / 2) * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ)) /
                  LerchSums.eta τ := by ring
            _ = (zeta 48)⁻¹ * (zeta 48 * LerchSums.eta τ ^ 3) / LerchSums.eta τ := by rw [ht]
            _ = LerchSums.eta τ ^ 2 := by field_simp [heta, hz48]
        suffices hprod : multPref 1 j τ * Phi2 lam τ = phaseLedgerEps 1 j lam * phaseLedgerK 1 j by
          linear_combination cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * hprod
        have hcalc : ∀ x : ℂ, x * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) *
            ((zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ) =
            1 / 2 * x := by
          intro x
          rw [show x * LerchSums.eta (τ / 2) / (2 * LerchSums.eta τ ^ 2) *
              ((zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ) =
              x * ((zeta 48)⁻¹ * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ *
                LerchSums.eta (τ / 2)) / (2 * LerchSums.eta τ ^ 2) by ring, hkey]
          field_simp [heta]
        rcases hlam_all.2 hj01 with rfl | rfl <;> rcases hj23 with rfl | rfl <;>
          simp only [multPref, phaseLedgerEps, phaseLedgerK, hPhi34, hPhi14] <;>
          norm_num <;>
          simpa using hcalc _
      · have hj45 : j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
        have hθodd : ∃ n : ℤ, θ = (n : ℝ) + 1 / 2 := by
          have hnotint : ¬ ∃ n : ℤ, θ = (n : ℝ) := by
            rw [hθ1 rfl]; exact hj23
          obtain ⟨m, hm⟩ := (hinner j).1
          have hm_odd : m % 2 = 1 := by
            by_contra h
            have hev : m % 2 = 0 := by omega
            apply hnotint
            refine ⟨m / 2, ?_⟩
            have : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) := by
              exact_mod_cast (show m = 2 * (m / 2) by omega)
            linarith
          refine ⟨m / 2, ?_⟩
          have : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + 1 := by
            exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
          linarith
        have hX := hXi'.1 hθodd
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hX
        rw [hX, hshift_anti (fun x ↦ Psi2 x τ) (Psi2_eval hτ).2.1 hθodd]
        have hPsi14 := (Psi2_eval hτ).2.2.2.2
        have hPsi34 : Psi2 (3 / 4) τ = -Psi2 (1 / 4) τ := by
          have := (Psi2_eval hτ).2.1 (-(1 / 4))
          rw [(Psi2_eval hτ).1, show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at this
          exact this
        have ht := eta_triple hτ
        have hcalc1 : zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) *
            (LerchSums.eta (τ / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ) =
            1 / 2 * (zeta 16 * zeta 48) := by
          calc zeta 16 * LerchSums.eta ((τ + 1) / 2) / (2 * LerchSums.eta τ ^ 2) *
                (LerchSums.eta (τ / 2) * LerchSums.eta (2 * τ) / LerchSums.eta τ)
              = zeta 16 * (LerchSums.eta (τ / 2) * LerchSums.eta ((τ + 1) / 2) * LerchSums.eta (2 * τ)) /
                  (2 * LerchSums.eta τ ^ 3) := by ring
            _ = zeta 16 * (zeta 48 * LerchSums.eta τ ^ 3) / (2 * LerchSums.eta τ ^ 3) := by rw [ht]
            _ = 1 / 2 * (zeta 16 * zeta 48) := by field_simp [heta]
        suffices hprod : multPref 1 j τ * Psi2 lam τ = phaseLedgerEps 1 j lam * phaseLedgerK 1 j by
          linear_combination cexp (2 * π * I * ((lam * θ : ℝ) : ℂ)) * hprod
        rcases hlam_all.2 hj01 with rfl | rfl <;> rcases hj45 with rfl | rfl <;>
          simp only [multPref, phaseLedgerEps, phaseLedgerK, hPsi34, hPsi14] <;>
          norm_num <;>
          exact hcalc1

end Fifth

end MockTheta.FifthOrder
