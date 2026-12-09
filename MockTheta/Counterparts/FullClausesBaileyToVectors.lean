import Mathlib
import MockTheta.SeventeenFunctions.MockModular
import MockTheta.BaileyChain.Basic
import MockTheta.MockThetaConjectures.Basic
import MockTheta.FifthOrderVector.Basic
import MockTheta.ThirdSeventhVectors.Basic

/-!
# Full-clause counterparts for Chapters 8, 10, 11 and 12

Counterparts for Chapters 8, 10, 11 and 12 of the TeX.

Stronger statements for the `BaileyChain`, `MockThetaConjectures`, `FifthOrderVector` and `ThirdSeventhVectors` statements recorded as weaker or partial in
`docs/KNOWN_DIFFERENCES.md`: Laurent expansions with outer radius `∞`, a dimension bound, exact
subgroups and multipliers, unconditional principal parts, identities extended to the whole disc
`‖q‖ < 1`, unused hypotheses dropped, and the finite identities of `BaileyChain` lifted to formal
identities in `RatFunc K` (via an embedding `RatFunc K → ℂ` sending `X` to a transcendental
`q₀ ∈ (0, 1)`). All theorems are new declarations.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.laurent_expansion_annulus_unbounded` — row 10.3.1 with `r₂ = ∞`.
* `MockTheta.MockThetaConjectures.Hickerson.coef_functional_equation_finrank` — row 10.3.3(a), dimension bound.
* `MockTheta.FifthOrderVector.Theta.slash_half_variable_exact` — row 11.5.2, exact subgroup and `κ ∈ {±1}`.
* `MockTheta.ThirdSeventhVectors.Third.chi_rho_principal_unconditional`, `phi_psi_principal_unconditional`,
  `nu_principal_unconditional` — rows 12.6.2, 12.7.2, 12.8.3 without hypotheses.
* `MockTheta.ThirdSeventhVectors.allTwenty_gamma1_concrete` — row 12.9.4 for all twenty completions.
* `MockTheta.BaileyChain.Fifth.A1_A2_disk`, `A3_A4_disk`, `MockTheta.FifthOrder.Fifth.hecke_psi0_disk` (and
  `psi1`, `phi0`, `phi1`) — rows 8.11.1, 8.11.7, 8.11.9 on the whole disc, including `q = 0`.
* `MockTheta.BaileyChain.Seventh.U_closed_with_parity` — row 8.9.7 with the parity displays.
* `MockTheta.BaileyChain.Formal.qVandermonde_ratFunc`, `baileyLemma_ratFunc`, `baileyChain_ratFunc`,
  `baileyPair_F0_F1_F2_ratFunc`, `four_pairs_ratFunc` — rows 8.3.3, 8.5.4, 8.5.5, 8.9.2, 8.10.2 as
  formal identities in `RatFunc`.

## Numbered statements
None; this file adds counterparts of rows declared elsewhere. No existing declaration is modified.
-/

open Complex Real Filter Topology BigOperators
open scoped MatrixGroups UpperHalfPlane

/-! ## Mock theta conjectures: Rows 10.3.1, 10.2.4, 10.3.3, 10.8.3, 10.8.5 -/

namespace MockTheta.MockThetaConjectures.Hickerson

open MockTheta.BaileyChain (qPochhammerInf)

/-- **Row 10.3.1 (full unbounded case `r₂ = ∞`).**
For `0 ≤ r₁` and `G` holomorphic on `{z : ℂ | r₁ < ‖z‖}`:
- (a) radius independence of `laurentCoeff G r ρ`;
- (b) Cauchy's estimate `‖laurentCoeff G r ρ‖ ≤ ρ ^ (-r) * M`;
- (c) absolute convergence to `G z`, uniform convergence on every compact `K ⊆ {z | r₁ < ‖z‖}`,
  and vanishing of `G` when all Laurent coefficients vanish;
- (d) uniqueness of Laurent coefficients from uniform convergence of symmetric partial sums on
  `Metric.sphere 0 ρ`. -/
theorem laurent_expansion_annulus_unbounded {r₁ : ℝ} {G : ℂ → ℂ} (hr : 0 ≤ r₁)
    (hG : DifferentiableOn ℂ G {z : ℂ | r₁ < ‖z‖}) :
    (∀ (r : ℤ) {ρ₁ ρ₂ : ℝ}, r₁ < ρ₁ → r₁ < ρ₂ → laurentCoeff G r ρ₁ = laurentCoeff G r ρ₂) ∧
    (∀ {r : ℤ} {ρ M : ℝ}, r₁ < ρ → 0 ≤ M →
      (∀ z : ℂ, ‖z‖ = ρ → ‖G z‖ ≤ M) → ‖laurentCoeff G r ρ‖ ≤ ρ ^ (-r) * M) ∧
    (∀ {ρ : ℝ}, r₁ < ρ →
      (∀ z : ℂ, r₁ < ‖z‖ →
        Summable (fun r : ℤ ↦ ‖laurentCoeff G r ρ * z ^ r‖) ∧
        HasSum (fun r : ℤ ↦ laurentCoeff G r ρ * z ^ r) (G z)) ∧
      (∀ {K : Set ℂ}, IsCompact K → K ⊆ {z : ℂ | r₁ < ‖z‖} →
        TendstoUniformlyOn
          (fun (s : Finset ℤ) z ↦ ∑ r ∈ s, laurentCoeff G r ρ * z ^ r) G atTop K) ∧
      ((∀ r : ℤ, laurentCoeff G r ρ = 0) → ∀ z : ℂ, r₁ < ‖z‖ → G z = 0)) ∧
    (∀ {ρ : ℝ} {a : ℤ → ℂ}, r₁ < ρ →
      TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) ↦ ∑ r ∈ Finset.Icc (-(N : ℤ)) N, a r * z ^ r)
        G atTop (Metric.sphere (0 : ℂ) ρ) →
      ∀ m : ℤ, a m = laurentCoeff G m ρ) := by
  have hA : ∀ R : ℝ, DifferentiableOn ℂ G (annulus r₁ R) := fun R ↦ hG.mono fun z hz ↦ hz.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r ρ₁ ρ₂ h1 h2
    exact laurent_expansion_annulus.1 (r₂ := max ρ₁ ρ₂ + 1) hr (hA _) r h1
      (by linarith [le_max_left ρ₁ ρ₂]) h2 (by linarith [le_max_right ρ₁ ρ₂])
  · intro r ρ M hρ hM hb
    exact laurent_expansion_annulus.2.1 (lt_of_le_of_lt hr hρ) hM hb
  · intro ρ hρ
    refine ⟨fun z hz ↦ ?_, fun {K} hK hKsub ↦ ?_, fun h0 z hz ↦ ?_⟩
    · exact (laurent_expansion_annulus.2.2.1 (r₂ := max ρ ‖z‖ + 1) hr (hA _) hρ
        (by linarith [le_max_left ρ ‖z‖])).1 z ⟨hz, by linarith [le_max_right ρ ‖z‖]⟩
    · obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      set R : ℝ := max ρ R₀ + 1
      have hρR : ρ < R := by linarith [le_max_left ρ R₀]
      have hK_ann : K ⊆ annulus r₁ R := fun z hz ↦ by
        refine ⟨hKsub hz, ?_⟩
        have hzR₀ : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR₀ hz
        linarith [le_max_right ρ R₀]
      exact (laurent_expansion_annulus.2.2.1 (r₂ := R) hr (hA R) hρ hρR).2 hK hK_ann
    · have hs := ((laurent_expansion_annulus.2.2.1 (r₂ := max ρ ‖z‖ + 1) hr (hA _) hρ
        (by linarith [le_max_left ρ ‖z‖])).1 z ⟨hz, by linarith [le_max_right ρ ‖z‖]⟩).2
      simp only [h0, zero_mul] at hs
      exact hs.unique hasSum_zero
  · intro ρ a hρ hu m
    exact laurent_expansion_annulus.2.2.2.1 (lt_of_le_of_lt hr hρ) hu m

/-- Least common multiple of the moduli `m_i` in a `q`-Pochhammer product list `L`. -/
def pochListLcm (L : List (ℕ × ℕ × ℤ)) : ℕ :=
  L.foldr (fun t acc ↦ Nat.lcm t.2.1 acc) 1

lemma dvd_pochListLcm {L : List (ℕ × ℕ × ℤ)} {t : ℕ × ℕ × ℤ} (ht : t ∈ L) :
    t.2.1 ∣ pochListLcm L := by
  induction L with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [pochListLcm, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih ht') (Nat.dvd_lcm_right _ _)

/-- **Row 10.2.4 (full exponent function principle).**
Bundles `exponent_function_principle` with periodicity of `expFun L n` modulo any common multiple
`M` of the moduli in `L` (in particular `M = pochListLcm L`), and closure of `qPochProd` under
products, quotients, `(-q^a; q^m)_∞`, `J_{a,m}`, `J̄_{a,m}`, and `J_m`. -/
theorem exponent_function_principle_full {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ {L : List (ℕ × ℕ × ℤ)}, ValidPochList L →
      (∀ n : ℕ, expFun L n = expFun L (n % pochListLcm L)) ∧
      (∀ {M : ℕ}, (∀ t ∈ L, t.2.1 ∣ M) → ∀ n : ℕ, expFun L n = expFun L (n % M)) ∧
      qPochProd L q ≠ 0 ∧
      Filter.Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.Icc 1 N, (1 - q ^ n) ^ (expFun L n))
        Filter.atTop (nhds (qPochProd L q))) ∧
    (∀ {L₁ L₂ : List (ℕ × ℕ × ℤ)}, ValidPochList L₁ → ValidPochList L₂ →
      (∀ n : ℕ, 1 ≤ n → expFun L₁ n = expFun L₂ n) → qPochProd L₁ q = qPochProd L₂ q) ∧
    (∀ {a m : ℕ}, 1 ≤ a → a ≤ m →
      qPochhammerInf (-q ^ a) (q ^ m) =
        qPochhammerInf (q ^ (2 * a)) (q ^ (2 * m)) / qPochhammerInf (q ^ a) (q ^ m)) ∧
    (∀ {a m : ℕ}, 1 ≤ a → a < m →
      J a m q =
        qPochhammerInf (q ^ a) (q ^ m) * qPochhammerInf (q ^ (m - a)) (q ^ m) *
          qPochhammerInf (q ^ m) (q ^ m) ∧
      Jbar a m q =
        qPochhammerInf (-q ^ a) (q ^ m) * qPochhammerInf (-q ^ (m - a)) (q ^ m) *
          qPochhammerInf (q ^ m) (q ^ m) ∧
      Jprod m q = qPochhammerInf (q ^ m) (q ^ m)) ∧
    (∀ {L₁ L₂ : List (ℕ × ℕ × ℤ)}, ValidPochList L₁ → ValidPochList L₂ →
      ValidPochList (L₁ ++ L₂) ∧ qPochProd L₁ q * qPochProd L₂ q = qPochProd (L₁ ++ L₂) q) ∧
    (∀ {L : List (ℕ × ℕ × ℤ)}, ValidPochList L →
      let Lneg := L.map (fun t ↦ (t.1, t.2.1, -t.2.2))
      ValidPochList Lneg ∧ (qPochProd L q)⁻¹ = qPochProd Lneg q) := by
  have hexp := exponent_function_principle hq0 hq1
  refine ⟨fun {L} hL ↦ ⟨fun n ↦ expFun_mod_eq (fun t ht ↦ dvd_pochListLcm ht) n,
      fun hM n ↦ expFun_mod_eq hM n, hexp.1 hL⟩,
    hexp.2.1, hexp.2.2.1, hexp.2.2.2, ?_, ?_⟩
  · intro L₁ L₂ h1 h2
    refine ⟨fun t ht ↦ ?_, qPochProd_append L₁ L₂ q⟩
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact h1 t ht1
    · exact h2 t ht2
  · intro L hL
    dsimp only
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      exact hL u hu
    · induction L with
      | nil => simp [qPochProd]
      | cons hd tl ih =>
        simp only [qPochProd, List.map_cons, List.prod_cons, mul_inv, zpow_neg]
        congr 1
        exact ih (fun u hu ↦ hL u (List.mem_cons_of_mem hd hu))

/-- Extension of a function `F : ℂˣ → ℂ` to `ℂ → ℂ` by `0` at `0`. -/
noncomputable def extendUnitsZero (F : ℂˣ → ℂ) (z : ℂ) : ℂ :=
  if h : z ≠ 0 then F (Units.mk0 z h) else 0

lemma extendUnitsZero_add (F G : ℂˣ → ℂ) :
    extendUnitsZero (F + G) = fun z ↦ extendUnitsZero F z + extendUnitsZero G z := by
  funext z; unfold extendUnitsZero; split_ifs <;> simp

lemma extendUnitsZero_smul (c : ℂ) (F : ℂˣ → ℂ) :
    extendUnitsZero (c • F) = fun z ↦ c * extendUnitsZero F z := by
  funext z; unfold extendUnitsZero; split_ifs <;> simp

/-- The `ℂ`-vector space of holomorphic functions `F : ℂˣ → ℂ` satisfying
`F(qz) = C z^{-n} F(z)` for all `z ∈ ℂˣ` (`Row 10.3.3(a)`). -/
def thetaFuncEqSpace (q C : ℂ) (n : ℕ) : Submodule ℂ (ℂˣ → ℂ) where
  carrier := {F : ℂˣ → ℂ |
    DifferentiableOn ℂ (extendUnitsZero F) {(0 : ℂ)}ᶜ ∧
    ∀ z : ℂ, z ≠ 0 → extendUnitsZero F (q * z) = C * z ^ (-(n : ℤ)) * extendUnitsZero F z}
  zero_mem' := by
    refine ⟨?_, fun z _ ↦ by simp [extendUnitsZero]⟩
    have h0 : extendUnitsZero (0 : ℂˣ → ℂ) = fun _ ↦ (0 : ℂ) := by
      funext z; unfold extendUnitsZero; split_ifs <;> rfl
    rw [h0]; exact differentiableOn_const 0
  add_mem' := fun {F G} hF hG ↦ by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [extendUnitsZero_add]; exact hF.1.add hG.1
    · rw [extendUnitsZero_add]; dsimp only; rw [hF.2 z hz, hG.2 z hz]; ring
  smul_mem' := fun c {F} hF ↦ by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [extendUnitsZero_smul]; exact hF.1.const_mul c
    · rw [extendUnitsZero_smul]; dsimp only; rw [hF.2 z hz]; ring

private lemma laurentCoeff_add_of_diff {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {(0 : ℂ)}ᶜ) (hG : DifferentiableOn ℂ G {(0 : ℂ)}ᶜ) (r : ℤ) :
    laurentCoeff (fun z ↦ F z + G z) r 1 = laurentCoeff F r 1 + laurentCoeff G r 1 := by
  have hint : ∀ {H : ℂ → ℂ}, DifferentiableOn ℂ H {(0 : ℂ)}ᶜ →
      IntervalIntegrable (fun θ : ℝ ↦ H ((1 : ℝ) * cexp (θ * I)) * cexp (-I * r * θ))
        MeasureTheory.volume 0 (2 * Real.pi) := by
    intro H hH
    apply ContinuousOn.intervalIntegrable
    let g : ℝ → ℂ := fun θ ↦ ((1 : ℝ) : ℂ) * cexp (θ * I)
    have hcont_c : Continuous g := by unfold g; fun_prop
    have hmem : ∀ θ : ℝ, g θ ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := fun θ ↦ by
      simp [g, Complex.exp_ne_zero]
    have h1 : Continuous (fun θ : ℝ ↦ H (g θ)) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hH.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds (hmem θ))).comp
          hcont_c.continuousAt
    exact (h1.mul (by fun_prop)).continuousOn
  unfold laurentCoeff
  have hfun : (fun θ : ℝ ↦ (F (((1 : ℝ) : ℂ) * cexp (θ * I)) +
        G (((1 : ℝ) : ℂ) * cexp (θ * I))) * cexp (-I * r * θ)) =
      fun θ : ℝ ↦ F (((1 : ℝ) : ℂ) * cexp (θ * I)) * cexp (-I * r * θ) +
        G (((1 : ℝ) : ℂ) * cexp (θ * I)) * cexp (-I * r * θ) := by
    funext θ; ring
  rw [hfun, intervalIntegral.integral_add (hint hF) (hint hG), mul_add]

/-- **Row 10.3.3(a), concluding dimension bound.**
For `0 < ‖q‖ < 1`, `C ≠ 0`, and `n ≥ 1`, the space `thetaFuncEqSpace q C n` of holomorphic
solutions on `ℂˣ` to `F(qz) = C z^{-n} F(z)` is finite-dimensional of dimension `≤ n`. -/
theorem coef_functional_equation_finrank {q C : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hC : C ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.Finite ℂ (thetaFuncEqSpace q C n) ∧ Module.finrank ℂ (thetaFuncEqSpace q C n) ≤ n := by
  let Φ : thetaFuncEqSpace q C n →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun F r ↦ laurentCoeff (extendUnitsZero F.1) (r.1 : ℤ) 1
      map_add' := fun F G ↦ by
        funext r
        change laurentCoeff (extendUnitsZero (F.1 + G.1)) (r.1 : ℤ) 1 = _
        rw [extendUnitsZero_add]
        exact laurentCoeff_add_of_diff F.2.1 G.2.1 (r.1 : ℤ)
      map_smul' := fun c F ↦ by
        funext r
        change laurentCoeff (extendUnitsZero (c • F.1)) (r.1 : ℤ) 1 = _
        rw [extendUnitsZero_smul, laurentCoeff_const_mul]
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro F hF0
    ext u
    have hcoeff : ∀ r ∈ Finset.range n, laurentCoeff (extendUnitsZero F.1) (r : ℤ) 1 = 0 := by
      intro r hr
      exact congrFun hF0 ⟨r, Finset.mem_range.mp hr⟩
    have hexp := (coef_functional_equation hq0 hq1 hC hn F.2.1 F.2.2).2.1 (u : ℂ) u.ne_zero
    have hval : extendUnitsZero F.1 (u : ℂ) = F.1 u := by
      simp [extendUnitsZero, u.ne_zero]
    rw [hval] at hexp
    rw [hexp]
    exact Finset.sum_eq_zero fun r hr ↦ by rw [hcoeff r hr, zero_mul, zero_mul]
  have hfin : Module.Finite ℂ (thetaFuncEqSpace q C n) := Module.Finite.of_injective Φ hΦ_inj
  refine ⟨hfin, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simpa [Module.finrank_fin_fun] using hle

/-- **Row 10.8.3 (bundled Euler identities `(E1)`, `(E1')`, `(E2)`).**
Combines `BaileyChain.euler_two` (`(E1)`), `TenWatson.euler_E1'` (`(E1')`), and `BaileyChain.euler_one`
(`(E2)`) into a single theorem. -/
theorem euler_identities_full {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ z : ℂ, (∑' k : ℕ, q ^ (k * (k - 1) / 2) * z ^ k / MockTheta.BaileyChain.qPochhammer q q k) =
      MockTheta.BaileyChain.qPochhammerInf (-z) q) ∧
    (∀ z : ℂ, (∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k /
        MockTheta.BaileyChain.qPochhammer q q k) =
      MockTheta.BaileyChain.qPochhammerInf z q) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      (∑' k : ℕ, z ^ k / MockTheta.BaileyChain.qPochhammer q q k) =
        1 / MockTheta.BaileyChain.qPochhammerInf z q) := by
  refine ⟨fun z ↦ euler_E1 hq, fun z ↦ euler_E1' hq, fun z hz ↦ ?_⟩
  simpa using MockTheta.BaileyChain.euler_one hq hz

/-- **Row 10.8.5 (full bundled `ψ`-reduction).**
Combines `Psi_watson_zero`, `Psi_watson_one`, `Psi_watson_eq_sum_R`, and `psi_reduction`. -/
theorem psi_reduction_full {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Psi_watson 0 q = MockTheta.SeventeenFunctions.Fifth.psi1 q ∧
    Psi_watson 1 q = MockTheta.SeventeenFunctions.Fifth.psi0 q ∧
    (∀ δ ≤ 1, Psi_watson δ q = q ^ δ * ∑' n : ℕ, q ^ (n ^ 2 + 2 * δ * n) * R_watson q n) ∧
    (∀ δ ≤ 1, Psi_watson δ q = q ^ δ * (E_watson δ q + O_watson δ q)) ∧
    E_watson 0 q = psiTheta (q ^ 2) * rrG (q ^ 4) ∧
    O_watson 0 q = q * MockTheta.SeventeenFunctions.Fifth.F1 (q ^ 2) ∧
    E_watson 1 q = psiTheta (q ^ 2) * rrH (q ^ 4) ∧
    O_watson 1 q = q⁻¹ * (MockTheta.SeventeenFunctions.Fifth.F0 (q ^ 2) - 1) ∧
    MockTheta.SeventeenFunctions.Fifth.psi1 q = psiTheta (q ^ 2) * rrG (q ^ 4) + q * MockTheta.SeventeenFunctions.Fifth.F1 (q ^ 2) ∧
    MockTheta.SeventeenFunctions.Fifth.psi0 q = q * psiTheta (q ^ 2) * rrH (q ^ 4) + MockTheta.SeventeenFunctions.Fifth.F0 (q ^ 2) - 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := psi_reduction hq0 hq1
  exact ⟨Psi_watson_zero q, Psi_watson_one q, fun δ hδ ↦ Psi_watson_eq_sum_R hq0 hq1 hδ,
    h1, h2, h3, h4, h5, h6, h7⟩

end MockTheta.MockThetaConjectures.Hickerson

/-! ## Fifth order vector: Row 11.5.2 -/

namespace MockTheta.FifthOrderVector.Theta

private lemma finiteIndex_comap_hom' {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup H) [K.FiniteIndex] : (K.comap f).FiniteIndex := by
  have : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let q : G ⧸ K.comap f → H ⧸ K :=
    Quotient.lift (fun g ↦ (f g : H ⧸ K)) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ K.comap f := (QuotientGroup.leftRel_apply).mp hab
      rw [QuotientGroup.eq]
      simpa [Subgroup.mem_comap, map_mul, map_inv] using hab'
  have hq_inj : Function.Injective q := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        have h' : (f a : H ⧸ K) = (f b : H ⧸ K) := hxy
        rw [QuotientGroup.eq] at h'
        change (a : G ⧸ K.comap f) = (b : G ⧸ K.comap f)
        rw [QuotientGroup.eq]
        simpa [Subgroup.mem_comap, map_mul, map_inv] using h'
  have : Finite (G ⧸ K.comap f) := Finite.of_injective q hq_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Row 11.5.2 (exact subgroup equality and explicit `κ ∈ {±1}` multiplier).**
For `A` modular of weight `1/2` on finite-index `ΓA` with finite-image multiplier `ε`,
`B(τ) = A(τ / 2)` is modular on the EXACT subgroup
`ΓB = {γ ∈ SL(2, ℤ) | Even (γ 0 1) ∧ γ'' ∈ ΓA}` with multiplier `εB(γ) = ε(γ'')`,
and `B | T` is modular on `ΓBT = T⁻¹ ΓB T` with multiplier `εBT(γ) = κ(γ) * εB(T γ T⁻¹)`
where `κ(γ) ∈ {1, -1}` explicitly. -/
theorem slash_half_variable_exact (A : ℍ → ℂ) (ΓA : Subgroup SL(2, ℤ)) [ΓA.FiniteIndex]
    (ε : ΓA → ℂˣ) (hε_fin : (Set.range ε).Finite)
    (hA : ∀ (γ : ΓA) (τ : ℍ), slashHalf A γ.1 τ = (ε γ : ℂ) * A τ) :
    let B : ℍ → ℂ := fun τ ↦ A (halfUHP τ)
    ∃ (ΓB : Subgroup SL(2, ℤ)) (εB : ΓB → ℂˣ),
      ΓB.FiniteIndex ∧
      (Set.range εB).Finite ∧
      (∀ γ : SL(2, ℤ), γ ∈ ΓB ↔
        Even (γ 0 1) ∧
        ∃ γ'' : ΓA,
          γ''.1 0 0 = γ 0 0 ∧
          2 * γ''.1 0 1 = γ 0 1 ∧
          γ''.1 1 0 = 2 * γ 1 0 ∧
          γ''.1 1 1 = γ 1 1) ∧
      (∀ (γ : ΓB) (γ'' : ΓA),
        γ''.1 0 0 = γ.1 0 0 →
        2 * γ''.1 0 1 = γ.1 0 1 →
        γ''.1 1 0 = 2 * γ.1 1 0 →
        γ''.1 1 1 = γ.1 1 1 →
        εB γ = ε γ'') ∧
      (∀ (γ : ΓB) (τ : ℍ), slashHalf B γ.1 τ = (εB γ : ℂ) * B τ) ∧
      ∃ (ΓBT : Subgroup SL(2, ℤ)) (κ : ΓBT → ℂˣ)
        (hΓBT : ∀ γ : SL(2, ℤ), γ ∈ ΓBT ↔ ModularGroup.T * γ * ModularGroup.T⁻¹ ∈ ΓB),
        ΓBT.FiniteIndex ∧
        (∀ γ : ΓBT, κ γ = 1 ∨ κ γ = -1) ∧
        let εBT : ΓBT → ℂˣ := fun γ ↦
          κ γ * εB ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, (hΓBT γ.1).mp γ.2⟩
        (Set.range εBT).Finite ∧
        ∀ (γ : ΓBT) (τ : ℍ),
          slashHalf (slashHalf B ModularGroup.T) γ.1 τ =
            (εBT γ : ℂ) * slashHalf B ModularGroup.T τ := by
  intro B
  let Γ0u : Subgroup SL(2, ℤ) :=
    { carrier := {γ : SL(2, ℤ) | Even (γ 0 1)}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change Even ((g₁ * g₂) 0 1)
        have hmul : (g₁ * g₂) 0 1 = g₁ 0 0 * g₂ 0 1 + g₁ 0 1 * g₂ 1 1 := by
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hmul]
        exact (h₂.mul_left _).add (h₁.mul_right _)
      inv_mem' := fun {g} hg ↦ by
        change Even (g⁻¹ 0 1)
        have hinv : g⁻¹ 0 1 = -(g 0 1) := by
          have := Matrix.SpecialLinearGroup.SL2_inv_expl g
          rw [show g⁻¹ 0 1 = g⁻¹.1 0 1 from rfl, this]; rfl
        rw [hinv]; exact hg.neg }
  have hΓ0u_fi : Γ0u.FiniteIndex := by
    let red : SL(2, ℤ) →* SL(2, ZMod 2) :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
    have : red.ker.FiniteIndex := Subgroup.finiteIndex_ker red
    have hle : red.ker ≤ Γ0u := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have h01 : (g 0 1 : ZMod 2) = 0 := by
        have := congrArg (fun M : SL(2, ZMod 2) ↦ M 0 1) hg
        simpa [red] using this
      exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) 2).mp h01)
    exact Subgroup.finiteIndex_of_le hle
  let φ : Γ0u →* SL(2, ℤ) :=
    { toFun := fun g ↦
        ⟨!![g.1 0 0, g.1 0 1 / 2; 2 * g.1 1 0, g.1 1 1], by
          rw [Matrix.det_fin_two_of]
          have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
            have h := g.1.2; rw [Matrix.det_fin_two] at h; exact h
          have hb : 2 * (g.1 0 1 / 2) = g.1 0 1 :=
            Int.mul_ediv_cancel' (even_iff_two_dvd.mp g.2)
          linear_combination hdet + g.1 1 0 * (-hb)⟩
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hb₁ : 2 * (g₁.1 0 1 / 2) = g₁.1 0 1 :=
          Int.mul_ediv_cancel' (even_iff_two_dvd.mp g₁.2)
        have hb₂ : 2 * (g₂.1 0 1 / 2) = g₂.1 0 1 :=
          Int.mul_ediv_cancel' (even_iff_two_dvd.mp g₂.2)
        ext i j
        change !![(g₁.1 * g₂.1) 0 0, (g₁.1 * g₂.1) 0 1 / 2;
          2 * (g₁.1 * g₂.1) 1 0, (g₁.1 * g₂.1) 1 1] i j =
          (!![g₁.1 0 0, g₁.1 0 1 / 2; 2 * g₁.1 1 0, g₁.1 1 1] *
           !![g₂.1 0 0, g₂.1 0 1 / 2; 2 * g₂.1 1 0, g₂.1 1 1]) i j
        match i, j with
        | 0, 0 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -(g₂.1 1 0 * hb₁)
        | 0, 1 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsum : g₁.1 0 0 * g₂.1 0 1 + g₁.1 0 1 * g₂.1 1 1 =
              2 * (g₁.1 0 0 * (g₂.1 0 1 / 2) + g₁.1 0 1 / 2 * g₂.1 1 1) := by
            linear_combination -(g₁.1 0 0 * hb₂) - g₂.1 1 1 * hb₁
          rw [hsum, Int.mul_ediv_cancel_left _ (by norm_num)]
        | 1, 0 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        | 1, 1 =>
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -(g₁.1 1 0 * hb₂) }
  let K : Subgroup Γ0u := ΓA.comap φ
  let ΓB : Subgroup SL(2, ℤ) := K.map Γ0u.subtype
  have : K.FiniteIndex := finiteIndex_comap_hom' φ ΓA
  have hΓB_fi : ΓB.FiniteIndex := by
    have hle : ΓB ≤ Γ0u := Subgroup.map_subtype_le K
    have hrel : ΓB.relIndex Γ0u = K.index := by
      unfold Subgroup.relIndex
      have hsub : ΓB.subgroupOf Γ0u = K := by ext x; simp [ΓB, Subgroup.mem_subgroupOf]
      rw [hsub]
    have hmul : ΓB.relIndex Γ0u * Γ0u.index = ΓB.index := Subgroup.relIndex_mul_index hle
    refine ⟨?_⟩
    rw [← hmul, hrel]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hΓ0u_fi.index_ne_zero
  have hΓB_even : ∀ γ : ΓB, Even (γ.1 0 1) := fun γ ↦ by
    rcases γ.2 with ⟨g, _, h⟩; rw [← h]; exact g.2
  have hΓB_mem : ∀ γ : ΓB, φ ⟨γ.1, hΓB_even γ⟩ ∈ ΓA := fun γ ↦ by
    rcases γ.2 with ⟨g, hg, h⟩
    have hge : g = ⟨γ.1, hΓB_even γ⟩ := Subtype.ext h
    rw [← hge]; exact hg
  have hΓB_iff : ∀ γ : SL(2, ℤ), γ ∈ ΓB ↔
      Even (γ 0 1) ∧
      ∃ γ'' : ΓA,
        γ''.1 0 0 = γ 0 0 ∧
        2 * γ''.1 0 1 = γ 0 1 ∧
        γ''.1 1 0 = 2 * γ 1 0 ∧
        γ''.1 1 1 = γ 1 1 := by
    intro γ
    constructor
    · intro hγ
      refine ⟨hΓB_even ⟨γ, hγ⟩, ⟨φ ⟨γ, hΓB_even ⟨γ, hγ⟩⟩, hΓB_mem ⟨γ, hγ⟩⟩,
        rfl, Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hΓB_even ⟨γ, hγ⟩)), rfl, rfl⟩
    · rintro ⟨heven, γ'', h00, h01, h10, h11⟩
      refine ⟨⟨γ, heven⟩, ?_, rfl⟩
      have hφeq : φ ⟨γ, heven⟩ = γ''.1 := by
        ext i j
        fin_cases i <;> fin_cases j
        · exact h00.symm
        · change γ 0 1 / 2 = γ''.1 0 1
          rw [← h01, Int.mul_ediv_cancel_left _ (by norm_num)]
        · exact h10.symm
        · exact h11.symm
      change φ ⟨γ, heven⟩ ∈ ΓA
      rw [hφeq]
      exact γ''.2
  let εB : ΓB → ℂˣ := fun γ ↦ ε ⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩
  have hεB_fin : (Set.range εB).Finite := by
    refine hε_fin.subset ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩, rfl⟩
  have hεB_eq : ∀ (γ : ΓB) (γ'' : ΓA),
      γ''.1 0 0 = γ.1 0 0 →
      2 * γ''.1 0 1 = γ.1 0 1 →
      γ''.1 1 0 = 2 * γ.1 1 0 →
      γ''.1 1 1 = γ.1 1 1 →
      εB γ = ε γ'' := by
    intro γ γ'' h00 h01 h10 h11
    dsimp only [εB]
    congr 1
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · change γ.1 0 1 / 2 = γ''.1 0 1
      rw [← h01, Int.mul_ediv_cancel_left _ (by norm_num)]
    · exact h10.symm
    · exact h11.symm
  have hB_slash : ∀ (γ : ΓB) (τ : ℍ), slashHalf B γ.1 τ = (εB γ : ℂ) * B τ := fun γ τ ↦ by
    let γ'' : ΓA := ⟨φ ⟨γ.1, hΓB_even γ⟩, hΓB_mem γ⟩
    have h00 : γ''.1 0 0 = γ.1 0 0 := rfl
    have h01 : 2 * γ''.1 0 1 = γ.1 0 1 := Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hΓB_even γ))
    have h10 : γ''.1 1 0 = 2 * γ.1 1 0 := rfl
    have h11 : γ''.1 1 1 = γ.1 1 1 := rfl
    have hact : halfUHP (γ.1 • τ) = γ''.1 • halfUHP τ := by
      ext
      change ((γ.1 • τ : ℍ) : ℂ) / 2 = ((γ''.1 • halfUHP τ : ℍ) : ℂ)
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      change (((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) /
          ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ))) / 2 =
        ((γ''.1 0 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 0 1 : ℂ)) /
          ((γ''.1 1 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 1 1 : ℂ))
      have h00C : (γ''.1 0 0 : ℂ) = (γ.1 0 0 : ℂ) := by exact_mod_cast h00
      have h01C : 2 * (γ''.1 0 1 : ℂ) = (γ.1 0 1 : ℂ) := by exact_mod_cast h01
      have h10C : (γ''.1 1 0 : ℂ) = 2 * (γ.1 1 0 : ℂ) := by exact_mod_cast h10
      have h11C : (γ''.1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by exact_mod_cast h11
      have hden : (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) ≠ 0 := MockTheta.LerchSums.j_ne_zero γ.1 τ
      rw [h00C, ← h01C, h10C, h11C]
      field_simp [hden]
    have hden_eq : (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) =
        (γ''.1 1 0 : ℂ) * ((halfUHP τ : ℍ) : ℂ) + (γ''.1 1 1 : ℂ) := by
      change (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) =
        (γ''.1 1 0 : ℂ) * ((τ : ℂ) / 2) + (γ''.1 1 1 : ℂ)
      have h10C : (γ''.1 1 0 : ℂ) = 2 * (γ.1 1 0 : ℂ) := by exact_mod_cast h10
      have h11C : (γ''.1 1 1 : ℂ) = (γ.1 1 1 : ℂ) := by exact_mod_cast h11
      rw [h10C, h11C]; ring
    calc
      slashHalf B γ.1 τ
          = (MockTheta.LerchSums.sqrtBranch ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)))⁻¹ *
              A (halfUHP (γ.1 • τ)) := rfl
      _ = (MockTheta.LerchSums.sqrtBranch
            ((γ''.1 1 0 : ℂ) * ((halfUHP τ : ℍ) : ℂ) + (γ''.1 1 1 : ℂ)))⁻¹ *
            A (γ''.1 • halfUHP τ) := by rw [hact, hden_eq]
      _ = slashHalf A γ''.1 (halfUHP τ) := rfl
      _ = (ε γ'' : ℂ) * A (halfUHP τ) := hA γ'' (halfUHP τ)
      _ = (εB γ : ℂ) * B τ := rfl
  let ΓBT : Subgroup SL(2, ℤ) := ΓB.comap (MulAut.conj ModularGroup.T : SL(2, ℤ) →* SL(2, ℤ))
  have : ΓB.FiniteIndex := hΓB_fi
  have hΓBT_fi : ΓBT.FiniteIndex := finiteIndex_comap_hom' _ ΓB
  have hΓBT_iff : ∀ γ : SL(2, ℤ), γ ∈ ΓBT ↔ ModularGroup.T * γ * ModularGroup.T⁻¹ ∈ ΓB :=
    fun _ ↦ Iff.rfl
  let signUnit : ℂ → ℂˣ := fun z ↦ if z = 1 then 1 else -1
  have hsignUnit : ∀ z : ℂ, (z = 1 ∨ z = -1) → (signUnit z : ℂ) = z := by
    intro z hz
    rcases hz with rfl | rfl
    · simp [signUnit]
    · simp [signUnit]; norm_num
  let κ : ΓBT → ℂˣ := fun γ ↦
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, γ.2⟩
    signUnit (kappa ModularGroup.T γ.1) * signUnit (kappa γ'.1 ModularGroup.T)
  have hκ_pm : ∀ γ : ΓBT, κ γ = 1 ∨ κ γ = -1 := fun γ ↦ by
    dsimp only [κ]
    have h1 : signUnit (kappa ModularGroup.T γ.1) = 1 ∨
        signUnit (kappa ModularGroup.T γ.1) = -1 := by
      dsimp only [signUnit]; split_ifs <;> simp
    have h2 : signUnit (kappa (ModularGroup.T * γ.1 * ModularGroup.T⁻¹) ModularGroup.T) = 1 ∨
        signUnit (kappa (ModularGroup.T * γ.1 * ModularGroup.T⁻¹) ModularGroup.T) = -1 := by
      dsimp only [signUnit]; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  refine ⟨ΓB, εB, hΓB_fi, hεB_fin, hΓB_iff, hεB_eq, hB_slash,
    ΓBT, κ, hΓBT_iff, hΓBT_fi, hκ_pm, ?_, ?_⟩
  · refine (hεB_fin.union (hεB_fin.image fun x : ℂˣ ↦ -x)).subset ?_
    rintro _ ⟨γ, rfl⟩
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, (hΓBT_iff γ.1).mp γ.2⟩
    rcases hκ_pm γ with h | h
    · left; exact ⟨γ', by simp [h, γ']⟩
    · right; exact ⟨εB γ', ⟨γ', rfl⟩, by simp [h, γ']⟩
  · intro γ τ
    let γ' : ΓB := ⟨ModularGroup.T * γ.1 * ModularGroup.T⁻¹, γ.2⟩
    have hc1 := slash_cocycle ModularGroup.T γ.1
    have hc2 := slash_cocycle γ'.1 ModularGroup.T
    have hmul_eq : ModularGroup.T * γ.1 = γ'.1 * ModularGroup.T := by simp [γ', mul_assoc]
    have hk2_sq : kappa γ'.1 ModularGroup.T * kappa γ'.1 ModularGroup.T = 1 := by
      rcases hc2.1 with h | h <;> rw [h] <;> norm_num
    have hstep1 : slashHalf (slashHalf B ModularGroup.T) γ.1 τ =
        kappa ModularGroup.T γ.1 * slashHalf B (γ'.1 * ModularGroup.T) τ := by
      rw [← hmul_eq]; exact hc1.2 B τ
    have hstep2 : slashHalf B (γ'.1 * ModularGroup.T) τ =
        kappa γ'.1 ModularGroup.T * slashHalf (slashHalf B γ'.1) ModularGroup.T τ := by
      have h := hc2.2 B τ
      calc
        slashHalf B (γ'.1 * ModularGroup.T) τ
            = (kappa γ'.1 ModularGroup.T * kappa γ'.1 ModularGroup.T) *
                slashHalf B (γ'.1 * ModularGroup.T) τ := by rw [hk2_sq, one_mul]
        _ = kappa γ'.1 ModularGroup.T *
              (kappa γ'.1 ModularGroup.T * slashHalf B (γ'.1 * ModularGroup.T) τ) := by ring
        _ = kappa γ'.1 ModularGroup.T * slashHalf (slashHalf B γ'.1) ModularGroup.T τ := by rw [← h]
    have hstep3 : slashHalf (slashHalf B γ'.1) ModularGroup.T τ =
        (εB γ' : ℂ) * slashHalf B ModularGroup.T τ := by
      have hfun : slashHalf B γ'.1 = fun w ↦ (εB γ' : ℂ) * B w := funext (hB_slash γ')
      rw [hfun]; unfold slashHalf; ring
    rw [hstep1, hstep2, hstep3]
    have hu1 : (signUnit (kappa ModularGroup.T γ.1) : ℂ) = kappa ModularGroup.T γ.1 :=
      hsignUnit _ hc1.1
    have hu2 : (signUnit (kappa γ'.1 ModularGroup.T) : ℂ) = kappa γ'.1 ModularGroup.T :=
      hsignUnit _ hc2.1
    change _ = (((signUnit (kappa ModularGroup.T γ.1) *
      signUnit (kappa γ'.1 ModularGroup.T)) : ℂˣ) : ℂ) * (εB γ' : ℂ) *
        slashHalf B ModularGroup.T τ
    rw [Units.val_mul, hu1, hu2]; ring

end MockTheta.FifthOrderVector.Theta

/-! ## Third and seventh order vectors: Rows 12.6.2, 12.7.2, 12.8.3, 12.9.4 -/

namespace MockTheta.ThirdSeventhVectors.Third

open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP)

/-- **Row 12.6.2 (unconditional holomorphic parts + modularity for `χ` and `ρ`).**
Instantiates `chi_rho_principal` with the concrete completions `hHat_f` and `hHat_omega`
of Corollary 12.4.2, giving both unconditional holomorphic-part decompositions (for `χ` and `ρ`)
and the `Γ(1296)` modularity laws. -/
theorem chi_rho_principal_unconditional :
    let hChi : ℍ → ℂ := fun τ ↦ (1 / 4 : ℂ) * hHat_f τ + (3 / 4 : ℂ) * E_chi τ
    let hRho : ℍ → ℂ := fun τ ↦ (3 / 2 : ℂ) * E_rho τ - (1 / 2 : ℂ) * hHat_omega τ
    (∀ τ : ℍ, hChi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.ThirdLocal.thirdChi (ee (τ : ℂ)) -
        (1 / 4 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (τ : ℂ) 0) ∧
    (∀ τ : ℍ, hRho τ =
      ee ((2 / 3 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.ThirdLocal.thirdRho (ee (τ : ℂ)) +
        (1 / 4 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (2 * (τ : ℂ)) 1) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 1296, ∀ τ : ℍ,
      slashHalf hChi γ τ = nuTheta γ * hChi τ ∧
      slashHalf hRho γ τ = nuTheta γ * hRho τ := by
  have h1 := chi_rho_principal hHat_f
    (fun τ ↦ -MockTheta.ThirdOrder.thirdOrderEichler (τ : ℂ) 0)
    hHat_omega
    (fun τ ↦ -(1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (2 * (τ : ℂ)) 1)
    (fun τ ↦ by
      have h := (f_omega_principal.1 τ).1
      rw [MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at h
      linear_combination h)
    f_omega_principal.2.1
    (fun τ ↦ by
      have h := (f_omega_principal.1 τ).2
      rw [MockTheta.SeventeenFunctions.thirdOrder_omega_eq_thirdOmega] at h
      linear_combination h)
    f_omega_principal.2.2
  refine ⟨fun τ ↦ by linear_combination h1.1 τ, fun τ ↦ by linear_combination h1.2.1 τ, h1.2.2⟩

/-- **Row 12.7.2 (unconditional holomorphic parts + modularity for `φ` and `ψ`).**
Instantiates `phi_psi_principal` with the concrete completion `hHat_f` of Corollary 12.4.2,
giving both unconditional holomorphic-part decompositions and the `Γ(864)` modularity laws. -/
theorem phi_psi_principal_unconditional :
    let F : ℍ → ℂ := fun τ ↦ hHat_f (addHalfUHP τ)
    let hPhi : ℍ → ℂ := fun τ ↦ (1 / 2 : ℂ) * (ee (1 / 48) * F τ + E_b τ)
    let hPsi : ℍ → ℂ := fun τ ↦ (1 / 4 : ℂ) * (E_b τ - ee (1 / 48) * F τ)
    (∀ τ : ℍ, hPhi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.ThirdLocal.thirdPhi (ee (τ : ℂ)) -
        (1 / 2 : ℂ) * ee (1 / 48) *
          MockTheta.ThirdOrder.thirdOrderEichler ((addHalfUHP τ : ℍ) : ℂ) 0) ∧
    (∀ τ : ℍ, hPsi τ =
      ee (-(1 / 24 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.ThirdLocal.thirdPsi (ee (τ : ℂ)) +
        (1 / 4 : ℂ) * ee (1 / 48) *
          MockTheta.ThirdOrder.thirdOrderEichler ((addHalfUHP τ : ℍ) : ℂ) 0) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ,
      slashHalf hPhi γ τ = nuTheta γ * hPhi τ ∧
      slashHalf hPsi γ τ = nuTheta γ * hPsi τ := by
  have h2 := phi_psi_principal hHat_f
    (fun τ ↦ -MockTheta.ThirdOrder.thirdOrderEichler (τ : ℂ) 0)
    (fun τ ↦ by
      have h := (f_omega_principal.1 τ).1
      rw [MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at h
      linear_combination h)
    f_omega_principal.2.1
  refine ⟨fun τ ↦ by linear_combination h2.1 τ, fun τ ↦ by linear_combination h2.2.1 τ, h2.2.2⟩

/-- **Row 12.8.3 (unconditional holomorphic part + modularity for `ν`).**
Instantiates `nu_principal` with the concrete completion `hHat_omega` of Corollary 12.4.2,
giving the unconditional holomorphic-part decomposition and the `Γ(864)` modularity law. -/
theorem nu_principal_unconditional :
    let hNu : ℍ → ℂ := fun τ ↦ E_nu τ - hHat_omega (scaleUHP 2 (by norm_num) τ)
    (∀ τ : ℍ, hNu τ =
      ee ((1 / 3 : ℂ) * (τ : ℂ)) * MockTheta.SeventeenFunctions.ThirdLocal.thirdNu (ee (τ : ℂ)) +
        (1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (4 * (τ : ℂ)) 1) ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma 864, ∀ τ : ℍ,
      slashHalf hNu γ τ = nuTheta γ * hNu τ := by
  have h3 := nu_principal hHat_omega
    (fun τ ↦ -(1 / 2 : ℂ) * MockTheta.ThirdOrder.thirdOrderEichler (2 * (τ : ℂ)) 1)
    (fun τ ↦ by
      have h := (f_omega_principal.1 τ).2
      rw [MockTheta.SeventeenFunctions.thirdOrder_omega_eq_thirdOmega] at h
      linear_combination h)
    f_omega_principal.2.2
  refine ⟨fun τ ↦ ?_, h3.2⟩
  have harg : (2 : ℂ) * ((scaleUHP 2 (by norm_num) τ : ℍ) : ℂ) = 4 * (τ : ℂ) := by
    change (2 : ℂ) * (((2 : ℕ) : ℂ) * (τ : ℂ)) = 4 * (τ : ℂ); push_cast; ring
  have h := h3.1 τ
  rw [harg] at h
  linear_combination h

end MockTheta.ThirdSeventhVectors.Third

namespace MockTheta.ThirdSeventhVectors

open MockTheta.FifthOrderVector.Theta (slashHalf nuTheta scaleUHP)
open MockTheta.LerchSums (sqrtBranch)

/-- Every `M : SeventeenFunctions.TwentyFn` has positive level `K_M` in the seven-level list
`[216, 432, 1296, 864, 74088, 108000, 216000]`. -/
lemma twentyFn_levelK_mem (M : MockTheta.SeventeenFunctions.TwentyFn) :
    M.levelK ∈ ([216, 432, 1296, 864, 74088, 108000, 216000] : List ℕ) ∧ 0 < M.levelK := by
  cases M <;> decide

/-- **Row 12.9.4 (concrete statement for all 20 completions).**
For every one of the 20 mock theta functions `M : SeventeenFunctions.TwentyFn` (Ramanujan's 17 plus Watson's
`ω, ρ, ν`), its concrete dilated completion `g(τ) = ĥ_M(K_M τ)` transforms with `ν_θ` on
`Γ₁(K_M²)`. -/
theorem allTwenty_gamma1_concrete (M : MockTheta.SeventeenFunctions.TwentyFn) :
    let hKpos : 0 < M.levelK := (twentyFn_levelK_mem M).2
    let g : ℍ → ℂ := fun τ ↦ MockTheta.SeventeenFunctions.completion M (scaleUHP M.levelK hKpos τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (M.levelK ^ 2), ∀ τ : ℍ,
      g (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * g τ := by
  have hK := twentyFn_levelK_mem M
  have hlaw : ∀ γ ∈ CongruenceSubgroup.Gamma M.levelK, ∀ τ : ℍ,
      slashHalf (MockTheta.SeventeenFunctions.completion M) γ τ = nuTheta γ * MockTheta.SeventeenFunctions.completion M τ := by
    intro γ hγ τ
    have h := (MockTheta.SeventeenFunctions.completion_level M).2.2.1 γ hγ τ
    have hsb : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
      MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
    unfold slashHalf
    rw [h]
    field_simp [hsb]
  exact allSeventeen_gamma1 hK.1 hK.2 (MockTheta.SeventeenFunctions.completion M) hlaw

/-- **Row 12.9.4 (concrete statement for `seventeenCompletion`).**
For every `M : SeventeenFn`, its concrete dilated completion
`g(τ) = seventeenCompletion M (K_M τ)` transforms with `ν_θ` on `Γ₁(K_M²)`. -/
theorem allSeventeen_gamma1_concrete (M : MockTheta.SeventeenFunctions.SeventeenFn) :
    let hKpos : 0 < M.levelK := by cases M <;> decide
    let g : ℍ → ℂ := fun τ ↦ seventeenCompletion M (scaleUHP M.levelK hKpos τ)
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (M.levelK ^ 2), ∀ τ : ℍ,
      g (γ • τ) = nuTheta γ * sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * g τ := by
  have hKmem : M.levelK ∈ ([216, 432, 1296, 864, 74088, 108000, 216000] : List ℕ) := by
    cases M <;> decide
  have hKpos : 0 < M.levelK := by cases M <;> decide
  exact allSeventeen_gamma1 hKmem hKpos (seventeenCompletion M) (allSeventeen_principal M).2

end MockTheta.ThirdSeventhVectors

/-! ## Bailey chain (Analytic, Disk-Extension, Unused-Hypothesis, and Omitted-Clause Counterparts)
Rows `8.11.7`, `8.11.9`, `8.11.1`, `8.12.3`, `8.12.4`, `8.12.9`, `8.9.7`, `8.3.6`, `8.10.5`, `8.10.6`. -/

namespace MockTheta.BaileyChain

private lemma qPochhammerInf_zero_zero : qPochhammerInf (0 : ℂ) 0 = 1 := by
  unfold qPochhammerInf
  have h : (fun n : ℕ ↦ (1 : ℂ) - 0 * (0 : ℂ) ^ n) = fun _ ↦ (1 : ℂ) := by
    funext n; simp
  rw [h, tprod_one]

private lemma psi0_zero : MockTheta.SeventeenFunctions.Fifth.psi0 0 = 0 := by
  unfold MockTheta.SeventeenFunctions.Fifth.psi0
  have h : ∀ n : ℕ, (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-(0 : ℂ)) 0 n = 0 := by
    intro n
    have hpos : 0 < (n + 1) * (n + 2) / 2 := by
      have : 2 ≤ (n + 1) * (n + 2) := by nlinarith
      omega
    rw [zero_pow hpos.ne', zero_mul]
  simp_rw [h]
  exact tsum_zero

private lemma psi1_zero : MockTheta.SeventeenFunctions.Fifth.psi1 0 = 1 := by
  unfold MockTheta.SeventeenFunctions.Fifth.psi1
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpos : 0 < n * (n + 1) / 2 := by
      have : 2 ≤ n * (n + 1) := by nlinarith
      omega
    rw [zero_pow hpos.ne', zero_mul]

private lemma phi0_zero : MockTheta.SeventeenFunctions.Fifth.phi0 0 = 1 := by
  unfold MockTheta.SeventeenFunctions.Fifth.phi0
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have hpos : 0 < n ^ 2 := by positivity
    rw [zero_pow hpos.ne', zero_mul]

private lemma phi1_zero : MockTheta.SeventeenFunctions.Fifth.phi1 0 = 0 := by
  unfold MockTheta.SeventeenFunctions.Fifth.phi1
  have h : ∀ n : ℕ, (0 : ℂ) ^ ((n + 1) ^ 2) * qPochhammer (-(0 : ℂ)) ((0 : ℂ) ^ 2) n = 0 := by
    intro n
    rw [zero_pow (by positivity), zero_mul]
  simp_rw [h]
  exact tsum_zero

private lemma F0_zero : MockTheta.SeventeenFunctions.Fifth.F0 0 = 1 := by
  unfold MockTheta.SeventeenFunctions.Fifth.F0
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow (by positivity), zero_div]

private lemma F1_zero : MockTheta.SeventeenFunctions.Fifth.F1 0 = 1 := by
  unfold MockTheta.SeventeenFunctions.Fifth.F1
  rw [tsum_eq_single 0]
  · simp [qPochhammer]
  · intro n hn
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hpos : 0 < 2 * n ^ 2 + 2 * n := by nlinarith
    rw [zero_pow hpos.ne', zero_div]

namespace Fifth

/-- **Row 8.11.7 (extended to the full unit disk `‖q‖ < 1`, including `q = 0`).**
Andrews' `(A1)` and `(A2)` hold for all `‖q‖ < 1` (the tex chapter 8 standing hypothesis is
`0 < |q| < 1`, so `A1_A2` already matched the tex; this strengthens it to include `q = 0`). -/
theorem A1_A2_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    (1 + 2 * MockTheta.SeventeenFunctions.Fifth.psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - q ^ (n + 1)))) ∧
    (MockTheta.SeventeenFunctions.Fifth.psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - q ^ (2 * n + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨?_, ?_⟩
    · have hs1 : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (0 : ℂ) ^ ((n + 1) ^ 2 + (n + 1))) = 0 := by
        have h : ∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * (0 : ℂ) ^ ((n + 1) ^ 2 + (n + 1)) = 0 := fun n ↦ by
          rw [zero_pow (by positivity), mul_zero]
        simp_rw [h]; exact tsum_zero
      have hs2 : (∑' n : ℕ,
          ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            (-1 : ℂ) ^ j *
              (0 : ℂ) ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
              (1 - (0 : ℂ) ^ (n + 1))) = 0 := by
        have h : ∀ n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                (0 : ℂ) ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) *
                (1 - (0 : ℂ) ^ (n + 1)) = 0 := fun n ↦ by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj' := Finset.mem_Ioo.mp hj
          have hexp : ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) + hExp j) ≠ 0 := by
            unfold hExp
            have h1 : 2 * ((n + 1) * (5 * (n + 1) - 1) / 2) = (n + 1) * (5 * (n + 1) - 1) := by
              have hev : Even ((n + 1) * (5 * (n + 1) - 1)) := by
                rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
                · exact ⟨k * (5 * (n + 1) - 1), by rw [hk]; ring⟩
                · have hsub : 5 * (n + 1) - 1 = 2 * (5 * k + 2) := by omega
                  exact ⟨(n + 1) * (5 * k + 2), by rw [hsub]; ring⟩
              exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
            have h2 : 2 * (j * (3 * j + 1) / 2) = j * (3 * j + 1) := by
              have hev : Even (j * (3 * j + 1)) := by
                rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
                · exact ⟨k * (3 * (k + k) + 1), by ring⟩
                · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
              exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp hev)
            have h1Z : (2 : ℤ) * (((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) =
                5 * (n : ℤ) ^ 2 + 9 * (n : ℤ) + 4 := by
              have hcast : (2 : ℤ) * (((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) =
                  (((n + 1) * (5 * (n + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast h1
              rw [hcast]
              have hsub : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
              rw [hsub]; push_cast; ring
            have h3 : (-(n : ℤ)) ≤ j ∧ j ≤ (n : ℤ) := by omega
            have h4 : j * (3 * j + 1) ≤ (n : ℤ) * (3 * (n : ℤ) + 1) := by nlinarith
            intro heq
            nlinarith
          rw [zero_zpow _ hexp]; ring
        simp_rw [h]; exact tsum_zero
      rw [psi0_zero, neg_zero, qPochhammerInf_zero_zero, hs1, hs2]
      ring
    · rw [psi1_zero, neg_zero, qPochhammerInf_zero_zero, div_self one_ne_zero, one_mul]
      rw [tsum_eq_single 0]
      · simp [hExp]
      · intro n hn
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        have hexp : (((n * (5 * n + 3) / 2 : ℕ) : ℤ) + hExp j) ≠ 0 := by
          unfold hExp
          have h1 : 2 * (n * (5 * n + 3) / 2) = n * (5 * n + 3) := by
            have hev : Even (n * (5 * n + 3)) := by
              rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
              · exact ⟨k * (5 * n + 3), by rw [hk]; ring⟩
              · have hsub : 5 * n + 3 = 2 * (5 * k + 4) := by omega
                exact ⟨n * (5 * k + 4), by rw [hsub]; ring⟩
            exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
          have h2 : 2 * (j * (3 * j + 1) / 2) = j * (3 * j + 1) := by
            have hev : Even (j * (3 * j + 1)) := by
              rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨k * (3 * (k + k) + 1), by ring⟩
              · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
            exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp hev)
          have h1Z : (2 : ℤ) * ((n * (5 * n + 3) / 2 : ℕ) : ℤ) =
              5 * (n : ℤ) ^ 2 + 3 * (n : ℤ) := by
            have hcast : (2 : ℤ) * ((n * (5 * n + 3) / 2 : ℕ) : ℤ) =
                ((n * (5 * n + 3) : ℕ) : ℤ) := by exact_mod_cast h1
            rw [hcast]; push_cast; ring
          have h3 : (1 : ℤ) ≤ n := by omega
          have h4 : j * (3 * j + 1) ≤ (n : ℤ) * (3 * (n : ℤ) + 1) := by nlinarith
          intro heq
          nlinarith
        rw [zero_zpow _ hexp]; ring
  · exact A1_A2 (norm_pos_iff.mpr hq0) hq1

/-- **Row 8.11.9 (extended to the full unit disk `‖q‖ < 1`, including `q = 0`).**
Andrews' `(A3)` and `(A4)` hold for all `‖q‖ < 1` (including `q = 0`). -/
theorem A3_A4_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    (MockTheta.SeventeenFunctions.Fifth.phi0 q =
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (6 * n + 3))) ∧
    (MockTheta.SeventeenFunctions.Fifth.phi1 q =
      q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨?_, ?_⟩
    · rw [phi0_zero, neg_zero, zero_pow two_ne_zero, qPochhammerInf_zero_zero,
        div_self one_ne_zero, one_mul, tsum_eq_single 0]
      · simp
      · intro n hn
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        have h1 : (1 : ℤ) ≤ n := by omega
        have hexp : 5 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 3 * j ^ 2 - j ≠ 0 := by nlinarith
        rw [zero_zpow _ hexp]; ring
    · rw [phi1_zero, zero_mul, zero_mul]
  · exact A3_A4 (norm_pos_iff.mpr hq0) hq1

/-- **Row 8.12.3 (first identity on the full unit disk `‖q‖ < 1`, including `q = 0`).** -/
theorem bilateral_F0_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ q ^ ((2 * n ^ 2).toNat) / qPochhammerInt q (q ^ 2) n) ∧
      bilateralB0 q = MockTheta.SeventeenFunctions.Fifth.F0 q + MockTheta.SeventeenFunctions.Fifth.phi0 (-q) - 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero : ∀ n : ℤ, n ≠ 0 →
        (0 : ℂ) ^ ((2 * n ^ 2).toNat) / qPochhammerInt 0 ((0 : ℂ) ^ 2) n = 0 := by
      intro n hn
      have hpos : 0 < (2 * n ^ 2).toNat := by
        have h1 : 1 ≤ n ^ 2 := by rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
        omega
      rw [zero_pow hpos.ne', zero_div]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ hzero n (by simpa using hn), ?_⟩
    unfold bilateralB0
    rw [tsum_eq_single (0 : ℤ) hzero, F0_zero, neg_zero, phi0_zero]
    simp [qPochhammerInt]
  · exact bilateral_F0 (norm_pos_iff.mpr hq0) hq1

/-- **Row 8.12.9 (`phi1_closing` without unused `hq1`).**
The identity `-∑_{m ≥ 0} (-1)^m q^{m(m+2)} (q; q^2)_m = q^{-1} φ₁(-q)` requires only `q ≠ 0`. -/
theorem phi1_closing_clean {q : ℂ} (hq0 : q ≠ 0) :
    -(∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m + 2)) * qPochhammer q (q ^ 2) m) =
      q⁻¹ * MockTheta.SeventeenFunctions.Fifth.phi1 (-q) := by
  unfold MockTheta.SeventeenFunctions.Fifth.phi1
  rw [← tsum_neg, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hneg_sq : ∀ n : ℕ, (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      have h2 : k + k = 2 * k := by ring
      rw [h1, h2, pow_mul, pow_mul]; norm_num
    · have h1 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      rw [h1, pow_add, pow_add, pow_mul, pow_mul]; norm_num
  rw [neg_neg, neg_sq, neg_pow q ((m + 1) ^ 2), hneg_sq]
  have hpow : q ^ ((m + 1) ^ 2) = q * q ^ (m * (m + 2)) := by
    rw [← pow_succ']; congr 1; ring
  have hsgn : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
  rw [hpow, hsgn]
  field_simp [hq0]

/-- **Row 8.12.3 (second identity: convergence on the full unit disk `‖q‖ < 1`, including `q = 0`,
plus the disk-regular evaluation using `phi1_closing`).** -/
theorem bilateral_F1_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ q ^ ((2 * n ^ 2 + 2 * n).toNat) / qPochhammerInt q (q ^ 2) (n + 1)) ∧
      bilateralB1 q = MockTheta.SeventeenFunctions.Fifth.F1 q +
        ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m + 2)) * qPochhammer q (q ^ 2) m ∧
      (q ≠ 0 → bilateralB1 q = MockTheta.SeventeenFunctions.Fifth.F1 q - q⁻¹ * MockTheta.SeventeenFunctions.Fifth.phi1 (-q)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero : ∀ n : ℤ, n ∉ ({0, -1} : Finset ℤ) →
        (0 : ℂ) ^ ((2 * n ^ 2 + 2 * n).toNat) / qPochhammerInt 0 ((0 : ℂ) ^ 2) (n + 1) = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hpos : 0 < (2 * n ^ 2 + 2 * n).toNat := by
        have h1 : 1 ≤ n ^ 2 + n := by
          rcases le_or_gt 1 n with h | h
          · nlinarith
          · have : n ≤ -2 := by omega
            nlinarith
        omega
      rw [zero_pow hpos.ne', zero_div]
    refine ⟨summable_of_ne_finset_zero hzero, ?_, fun h ↦ absurd rfl h⟩
    unfold bilateralB1
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1), F1_zero]
    have hsum2 : (∑' m : ℕ, (-1 : ℂ) ^ m * (0 : ℂ) ^ (m * (m + 2)) *
        qPochhammer 0 ((0 : ℂ) ^ 2) m) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm
        have hpos : 0 < m * (m + 2) := by positivity
        rw [zero_pow hpos.ne']; ring
    rw [hsum2]
    norm_num [qPochhammerInt, qPochhammer]
  · have h1 := bilateral_F1 (norm_pos_iff.mpr hq0) hq1
    refine ⟨h1.1, ?_, fun _ ↦ h1.2⟩
    have hc := phi1_closing_clean hq0
    linear_combination h1.2 + hc

/-- **Row 8.12.4 (extended to the full unit disk `‖q‖ < 1`).**
Matches the tex standing hypothesis `0 < |q| < 1` via `chi_iff_bilateral`, and extends the
`χ₀` equivalence (and the disk-regular `χ₁` equivalence) to all `‖q‖ < 1` including `q = 0`. -/
theorem chi_iff_bilateral_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    (MockTheta.SeventeenFunctions.Fifth.chi0 q =
        2 * MockTheta.SeventeenFunctions.Fifth.F0 q - MockTheta.SeventeenFunctions.Fifth.phi0 (-q) ↔
      MockTheta.SeventeenFunctions.Fifth.chi0 q + bilateralB0 q = 3 * MockTheta.SeventeenFunctions.Fifth.F0 q - 1) ∧
    (MockTheta.SeventeenFunctions.Fifth.chi1 q =
        2 * MockTheta.SeventeenFunctions.Fifth.F1 q -
          ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m + 2)) * qPochhammer q (q ^ 2) m ↔
      MockTheta.SeventeenFunctions.Fifth.chi1 q + bilateralB1 q = 3 * MockTheta.SeventeenFunctions.Fifth.F1 q) ∧
    (q ≠ 0 →
      (MockTheta.SeventeenFunctions.Fifth.chi1 q =
          2 * MockTheta.SeventeenFunctions.Fifth.F1 q + q⁻¹ * MockTheta.SeventeenFunctions.Fifth.phi1 (-q) ↔
        MockTheta.SeventeenFunctions.Fifth.chi1 q + bilateralB1 q = 3 * MockTheta.SeventeenFunctions.Fifth.F1 q)) := by
  have h0 := (bilateral_F0_disk hq1).2
  have h1 := (bilateral_F1_disk hq1).2.1
  refine ⟨⟨fun h ↦ by linear_combination h + h0, fun h ↦ by linear_combination h - h0⟩,
    ⟨fun h ↦ by linear_combination h + h1, fun h ↦ by linear_combination h - h1⟩,
    fun hq0 ↦ (chi_iff_bilateral (norm_pos_iff.mpr hq0) hq1).2⟩

end Fifth

namespace Seventh

/-- **Row 8.9.7 (with omitted parity displays for `U_{2n}` and `U_{2n+1}`).**
In addition to the recurrence and `U_n = (-1)^{n-1} q^{C(n, 2)} T_{n-1}`, proves Andrews' two
parity displays:
- `U_{2n} = -2 q^{3n² - 2n} ∑_{j=0}^{n-1} q^{-(j² + j)}` for `n ≥ 1`;
- `U_{2n+1} = q^{3n² + n} ∑_{|j| ≤ n} q^{-j²}` for all `n : ℕ`. -/
theorem U_closed_with_parity {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∀ n ≥ 2, Upoly q n - q ^ (3 * n - 5) * Upoly q (n - 2) =
      -((-1 : ℂ) ^ n) * 2 * q ^ (n.choose 2)) ∧
    (∀ n ≥ 1, Upoly q n =
      (-1 : ℂ) ^ (n - 1) * q ^ (n.choose 2) * MockTheta.SeventhOrder.Tpoly q (n - 1)) ∧
    (∀ n ≥ 1, Upoly q (2 * n) =
      -2 * q ^ (3 * n ^ 2 - 2 * n) *
        ∑ j ∈ Finset.range n, q ^ (-((j ^ 2 + j : ℕ) : ℤ))) ∧
    (∀ n : ℕ, Upoly q (2 * n + 1) =
      q ^ (3 * n ^ 2 + n) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), q ^ (-(j ^ 2))) := by
  obtain ⟨hrec, hcl⟩ := U_closed hq0 hq1
  refine ⟨hrec, hcl, ?_, ?_⟩
  · intro n hn
    rw [hcl (2 * n) (by omega)]
    have hsgn : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
      have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
      exact Odd.neg_one_pow hodd
    have hch : (2 * n).choose 2 = 2 * n ^ 2 - n := by
      rw [Nat.choose_two_right]
      have : 2 * n * (2 * n - 1) = 2 * (2 * n ^ 2 - n) := by
        zify [show 1 ≤ 2 * n by omega, show n ≤ 2 * n ^ 2 by nlinarith]; ring
      rw [this, Nat.mul_div_cancel_left _ two_pos]
    rw [hsgn, hch, MockTheta.SeventhOrder.Tpoly, show 2 * n - 1 + 1 = 2 * n by omega]
    have hsplit : ∑ m ∈ Finset.range (2 * n), q ^ (m * (2 * n - 1 - m)) =
        (∑ m ∈ Finset.range n, q ^ (m * (2 * n - 1 - m))) +
        ∑ m ∈ Finset.range n, q ^ ((n + m) * (2 * n - 1 - (n + m))) := by
      rw [show 2 * n = n + n by ring, Finset.sum_range_add]
    have hrev : ∑ m ∈ Finset.range n, q ^ (m * (2 * n - 1 - m)) =
        ∑ j ∈ Finset.range n, q ^ ((n + j) * (2 * n - 1 - (n + j))) := by
      refine Finset.sum_nbij' (fun m ↦ n - 1 - m) (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro m hm; simp only [Finset.mem_range] at hm; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        congr 1
        have h1 : n + (n - 1 - m) = 2 * n - 1 - m := by omega
        have h2 : 2 * n - 1 - (2 * n - 1 - m) = m := by omega
        rw [h1, h2, mul_comm]
    rw [hsplit, hrev, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hexp_eq : (2 * n ^ 2 - n : ℤ) + ((n + j) * (2 * n - 1 - (n + j)) : ℕ) =
        ((3 * n ^ 2 - 2 * n : ℕ) : ℤ) + -((j ^ 2 + j : ℕ) : ℤ) := by
      have hsub1 : 2 * n - 1 - (n + j) = n - 1 - j := by omega
      rw [hsub1]
      zify [show 1 ≤ n by omega, show j ≤ n - 1 by omega, show 2 * n ≤ 3 * n ^ 2 by nlinarith]
      ring
    have hpow : q ^ (2 * n ^ 2 - n) * q ^ ((n + j) * (2 * n - 1 - (n + j))) =
        q ^ (3 * n ^ 2 - 2 * n) * q ^ (-((j ^ 2 + j : ℕ) : ℤ)) := by
      rw [← zpow_natCast q (2 * n ^ 2 - n), ← zpow_natCast q ((n + j) * (2 * n - 1 - (n + j))),
        ← zpow_natCast q (3 * n ^ 2 - 2 * n), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have hcast : ((2 * n ^ 2 - n : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - (n : ℤ) := by
        zify [show n ≤ 2 * n ^ 2 by nlinarith]
      rw [hcast]; exact hexp_eq
    calc -1 * q ^ (2 * n ^ 2 - n) * (2 * q ^ ((n + j) * (2 * n - 1 - (n + j))))
        = -2 * (q ^ (2 * n ^ 2 - n) * q ^ ((n + j) * (2 * n - 1 - (n + j)))) := by ring
      _ = -2 * (q ^ (3 * n ^ 2 - 2 * n) * q ^ (-((j ^ 2 + j : ℕ) : ℤ))) := by rw [hpow]
      _ = -2 * q ^ (3 * n ^ 2 - 2 * n) * q ^ (-((j ^ 2 + j : ℕ) : ℤ)) := by ring
  · intro n
    rw [hcl (2 * n + 1) (by omega)]
    have hsgn : (-1 : ℂ) ^ (2 * n + 1 - 1) = 1 := by
      rw [Nat.add_sub_cancel]; exact Even.neg_one_pow ⟨n, by ring⟩
    have hch : (2 * n + 1).choose 2 = 2 * n ^ 2 + n := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have : (2 * n + 1) * (2 * n) = 2 * (2 * n ^ 2 + n) := by ring
      rw [this, Nat.mul_div_cancel_left _ two_pos]
    rw [hsgn, one_mul, hch, MockTheta.SeventhOrder.Tpoly, Nat.add_sub_cancel, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun m ↦ (m : ℤ) - n) (fun j ↦ (j + n).toNat) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_range] at hm; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      rw [← zpow_natCast q (2 * n ^ 2 + n), ← zpow_natCast q (m * (2 * n - m)),
        ← zpow_natCast q (3 * n ^ 2 + n), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      zify [show m ≤ 2 * n by omega]
      ring

end Seventh

/-- Helper: two entire functions on `ℂ` agreeing on `{q | 0 < ‖q‖ < ε}` (`0 < ε`) agree on `ℂ`. -/
lemma eq_of_entire_eq_on_small_annulus {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {ε : ℝ} (hε0 : 0 < ε)
    (h : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ε → f q = g q) : ∀ q : ℂ, f q = g q := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  let q₀ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hev : f =ᶠ[𝓝 q₀] g := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds q₀ (show (0 : ℝ) < ε / 4 by linarith)) ?_
    intro q hq
    have hdist : ‖q - q₀‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hq0_norm : ‖q₀‖ = ε / 2 := by
      dsimp only [q₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hpos : 0 < ‖q‖ := by
      have htri := norm_sub_norm_le q₀ q
      rw [norm_sub_rev] at htri
      linarith
    have hlt : ‖q‖ < ε := by
      have htri : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by
        have := norm_add_le (q - q₀) q₀
        simpa [sub_add_cancel] using this
      linarith
    exact h q hpos hlt
  intro q
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_univ
    (Set.mem_univ q₀) hev (Set.mem_univ q)

private lemma differentiable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z : ℂ ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun z : ℂ ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun]; exact h1.add h2

private lemma differentiable_qPochhammer {f : ℂ → ℂ} (k : ℕ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z : ℂ ↦ qPochhammer (f z) z k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfun : (fun z : ℂ ↦ qPochhammer (f z) z (k + 1)) =
        fun z ↦ qPochhammer (f z) z k * (1 - f z * z ^ k) := by
      funext z; exact qPochhammer_succ_right (f z) z k
    rw [hfun]
    exact ih.mul ((differentiable_const 1).sub (hf.mul (differentiable_id.pow k)))

/-- **Row 8.3.6 (`eulerTransformation_coeff` without unused `hq0` AND without `‖q‖ < 1`).**
Holds for all `q : ℂ` with `(q; q)_n ≠ 0` and `(c; q)_n ≠ 0` (including `q = 0` and `‖q‖ ≥ 1`). -/
theorem eulerTransformation_coeff_clean {a b c q : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (n : ℕ)
    (hqn : qPochhammer q q n ≠ 0) (hc : qPochhammer c q n ≠ 0) :
    qPochhammer a q n * qPochhammer b q n / (qPochhammer q q n * qPochhammer c q n) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (a * b / c) q (n - m) / qPochhammer q q (n - m)) *
          (qPochhammer (c / a) q m * qPochhammer (c / b) q m /
            (qPochhammer q q m * qPochhammer c q m) * (a * b / c) ^ m) := by
  have hc_zero : qPochhammer c 0 n ≠ 0 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [qPochhammer_succ_left, mul_zero, qPochhammer_zero_left, mul_one]
      intro h1
      have hc1 : c = 1 := by linear_combination -h1
      rw [hc1, qPochhammer_succ_left, sub_self, zero_mul] at hc
      exact hc rfl
  let L₂ : ℂ → ℂ := fun z ↦ qPochhammer z z n * qPochhammer a z n * qPochhammer b z n
  let R₂ : ℂ → ℂ := fun z ↦
    ∑ m ∈ Finset.range (n + 1),
      qPochhammer (a * b / c) z (n - m) * qPochhammer (z * z ^ (n - m)) z m *
        (qPochhammer (c / a) z m * qPochhammer (c / b) z m *
          qPochhammer (z * z ^ m) z (n - m) * qPochhammer (c * z ^ m) z (n - m) *
          (a * b / c) ^ m)
  have hL₂_diff : Differentiable ℂ L₂ :=
    ((differentiable_qPochhammer n differentiable_id).mul
      (differentiable_qPochhammer n (differentiable_const a))).mul
      (differentiable_qPochhammer n (differentiable_const b))
  have hR₂_diff : Differentiable ℂ R₂ :=
    differentiable_finset_sum (Finset.range (n + 1)) _ fun m _ ↦
      ((differentiable_qPochhammer (n - m) (differentiable_const _)).mul
        (differentiable_qPochhammer m (differentiable_id.mul (differentiable_id.pow _)))).mul
        ((((((differentiable_qPochhammer m (differentiable_const _)).mul
          (differentiable_qPochhammer m (differentiable_const _))).mul
          (differentiable_qPochhammer (n - m) (differentiable_id.mul (differentiable_id.pow _)))).mul
          (differentiable_qPochhammer (n - m) ((differentiable_const c).mul (differentiable_id.pow _)))).mul
          (differentiable_const _)))
  have hR₂_eq : ∀ z : ℂ, qPochhammer z z n ≠ 0 → qPochhammer c z n ≠ 0 →
      R₂ z = (qPochhammer z z n) ^ 2 * qPochhammer c z n *
        ∑ m ∈ Finset.range (n + 1),
          (qPochhammer (a * b / c) z (n - m) / qPochhammer z z (n - m)) *
            (qPochhammer (c / a) z m * qPochhammer (c / b) z m /
              (qPochhammer z z m * qPochhammer c z m) * (a * b / c) ^ m) := by
    intro z hzn hcn
    dsimp only [R₂]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h1 : qPochhammer z z n = qPochhammer z z (n - m) * qPochhammer (z * z ^ (n - m)) z m := by
      have hsp := qPochhammer_split z z (Nat.sub_le n m)
      rwa [Nat.sub_sub_self hmn] at hsp
    have h2 : qPochhammer z z n = qPochhammer z z m * qPochhammer (z * z ^ m) z (n - m) :=
      qPochhammer_split z z hmn
    have h3 : qPochhammer c z n = qPochhammer c z m * qPochhammer (c * z ^ m) z (n - m) :=
      qPochhammer_split c z hmn
    have hzm : qPochhammer z z m ≠ 0 := fun h0 ↦ hzn (by rw [h2, h0, zero_mul])
    have hznm : qPochhammer z z (n - m) ≠ 0 := fun h0 ↦ hzn (by rw [h1, h0, zero_mul])
    have hcm : qPochhammer c z m ≠ 0 := fun h0 ↦ hcn (by rw [h3, h0, zero_mul])
    have hsq : (qPochhammer z z n) ^ 2 =
        (qPochhammer z z (n - m) * qPochhammer (z * z ^ (n - m)) z m) *
          (qPochhammer z z m * qPochhammer (z * z ^ m) z (n - m)) := by
      rw [sq]; exact congrArg₂ (· * ·) h1 h2
    rw [hsq, h3]
    field_simp [hzm, hznm, hcm]
  have hcont_c : Continuous (fun z : ℂ ↦ qPochhammer c z n) := by unfold qPochhammer; fun_prop
  have hne_nhds : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), qPochhammer c z n ≠ 0 :=
    hcont_c.continuousAt.eventually_ne hc_zero
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hne_nhds
  set ε : ℝ := min δ 1
  have hε0 : 0 < ε := lt_min hδpos one_pos
  have hε1 : ε ≤ 1 := min_le_right δ 1
  have hall : ∀ z : ℂ, L₂ z = R₂ z := by
    refine eq_of_entire_eq_on_small_annulus hL₂_diff hR₂_diff hε0 fun z hz0 hzε ↦ ?_
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzε hε1
    have hzn : qPochhammer z z n ≠ 0 := qPochhammer_self_ne_zero hz1 n
    have hcn : qPochhammer c z n ≠ 0 := hδ (by
      rw [dist_zero_right]; exact lt_of_lt_of_le hzε (min_le_left δ 1))
    rw [hR₂_eq z hzn hcn, ← eulerTransformation_coeff hz0 hz1 ha hb hc0 n hcn]
    dsimp only [L₂]
    field_simp [hzn, hcn]
  have hq_eq := hall q
  rw [hR₂_eq q hqn hc] at hq_eq
  have hden : (qPochhammer q q n) ^ 2 * qPochhammer c q n ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hqn) hc
  apply mul_left_cancel₀ hden
  rw [← hq_eq]
  dsimp only [L₂]
  field_simp [hqn, hc]

namespace Andrews86

/-- **Row 8.10.5 (`Andrews86.lemma_two` without unused `hq0` AND without `‖q‖ < 1`).**
Holds for all `q : ℂ` with `(q; q)_n ≠ 0` and `(aq/b; q)_n ≠ 0` (including `q = 0` and `‖q‖ ≥ 1`). -/
theorem lemma_two_clean {a b q : ℂ} (hb0 : b ≠ 0) (n : ℕ)
    (hqn : qPochhammer q q n ≠ 0) (hden : qPochhammer (a * q / b) q n ≠ 0) :
    1 + ∑ j ∈ Finset.Icc 1 n,
        (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
          a ^ j * q ^ (j ^ 2) * b ^ (-(j : ℤ))) /
          (qPochhammer q q j * qPochhammer (a * q / b) q j) =
      (qPochhammer (a * q) q n / qPochhammer (a * q / b) q n) *
        ∑ j ∈ Finset.range (n + 1),
          (qPochhammer b q j / qPochhammer q q j) * (a * q ^ (n + 1) / b) ^ j := by
  let L : ℂ → ℂ := fun z ↦
    qPochhammer z z n * qPochhammer (a * z / b) z n +
    ∑ j ∈ Finset.Icc 1 n,
      qPochhammer (a * z) z (j - 1) * (1 - a * z ^ (2 * j)) * qPochhammer b z j *
        a ^ j * z ^ (j ^ 2) * b ^ (-(j : ℤ)) *
        qPochhammer (z * z ^ j) z (n - j) * qPochhammer ((a * z / b) * z ^ j) z (n - j)
  let R : ℂ → ℂ := fun z ↦
    qPochhammer (a * z) z n *
      ∑ j ∈ Finset.range (n + 1),
        qPochhammer b z j * qPochhammer (z * z ^ j) z (n - j) * (a * z ^ (n + 1) / b) ^ j
  have hL_diff : Differentiable ℂ L := by
    have h1 : Differentiable ℂ (fun z : ℂ ↦ qPochhammer z z n * qPochhammer (a * z / b) z n) :=
      (differentiable_qPochhammer n differentiable_id).mul
        (differentiable_qPochhammer n (((differentiable_const a).mul differentiable_id).div_const b))
    have h2 : Differentiable ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.Icc 1 n,
        qPochhammer (a * z) z (j - 1) * (1 - a * z ^ (2 * j)) * qPochhammer b z j *
          a ^ j * z ^ (j ^ 2) * b ^ (-(j : ℤ)) *
          qPochhammer (z * z ^ j) z (n - j) * qPochhammer ((a * z / b) * z ^ j) z (n - j)) :=
      differentiable_finset_sum (Finset.Icc 1 n) _ fun j _ ↦
        (((((((differentiable_qPochhammer (j - 1) ((differentiable_const a).mul differentiable_id)).mul
          ((differentiable_const 1).sub ((differentiable_const a).mul (differentiable_id.pow _)))).mul
          (differentiable_qPochhammer j (differentiable_const b))).mul
          (differentiable_const _)).mul
          (differentiable_id.pow _)).mul
          (differentiable_const _)).mul
          (differentiable_qPochhammer (n - j) (differentiable_id.mul (differentiable_id.pow _)))).mul
          (differentiable_qPochhammer (n - j)
            ((((differentiable_const a).mul differentiable_id).div_const b).mul
              (differentiable_id.pow _)))
    exact h1.add h2
  have hR_diff : Differentiable ℂ R :=
    (differentiable_qPochhammer n ((differentiable_const a).mul differentiable_id)).mul
      (differentiable_finset_sum (Finset.range (n + 1)) _ fun j _ ↦
        ((differentiable_qPochhammer j (differentiable_const b)).mul
          (differentiable_qPochhammer (n - j) (differentiable_id.mul (differentiable_id.pow _)))).mul
          ((((differentiable_const a).mul (differentiable_id.pow _)).div_const b).pow j))
  have hL_eq : ∀ z : ℂ, qPochhammer z z n ≠ 0 → qPochhammer (a * z / b) z n ≠ 0 →
      L z = qPochhammer z z n * qPochhammer (a * z / b) z n *
        (1 + ∑ j ∈ Finset.Icc 1 n,
          (qPochhammer (a * z) z (j - 1) * (1 - a * z ^ (2 * j)) * qPochhammer b z j *
            a ^ j * z ^ (j ^ 2) * b ^ (-(j : ℤ))) /
            (qPochhammer z z j * qPochhammer (a * z / b) z j)) := by
    intro z hzn hdn
    show qPochhammer z z n * qPochhammer (a * z / b) z n + _ = _
    rw [mul_add, mul_one, Finset.mul_sum]
    refine congrArg (qPochhammer z z n * qPochhammer (a * z / b) z n + ·) ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have h1 : qPochhammer z z n = qPochhammer z z j * qPochhammer (z * z ^ j) z (n - j) :=
      qPochhammer_split z z hjn
    have h2 : qPochhammer (a * z / b) z n =
        qPochhammer (a * z / b) z j * qPochhammer ((a * z / b) * z ^ j) z (n - j) :=
      qPochhammer_split (a * z / b) z hjn
    have hzj : qPochhammer z z j ≠ 0 := fun h0 ↦ hzn (by rw [h1, h0, zero_mul])
    have hdj : qPochhammer (a * z / b) z j ≠ 0 := fun h0 ↦ hdn (by rw [h2, h0, zero_mul])
    rw [h1, h2]
    field_simp [hzj, hdj]
  have hR_eq : ∀ z : ℂ, qPochhammer z z n ≠ 0 → qPochhammer (a * z / b) z n ≠ 0 →
      R z = qPochhammer z z n * qPochhammer (a * z / b) z n *
        ((qPochhammer (a * z) z n / qPochhammer (a * z / b) z n) *
          ∑ j ∈ Finset.range (n + 1),
            (qPochhammer b z j / qPochhammer z z j) * (a * z ^ (n + 1) / b) ^ j) := by
    intro z hzn hdn
    show qPochhammer (a * z) z n * _ = _
    have hpull : qPochhammer z z n * qPochhammer (a * z / b) z n *
        (qPochhammer (a * z) z n / qPochhammer (a * z / b) z n *
          ∑ j ∈ Finset.range (n + 1),
            qPochhammer b z j / qPochhammer z z j * (a * z ^ (n + 1) / b) ^ j) =
        qPochhammer (a * z) z n *
          ∑ j ∈ Finset.range (n + 1),
            qPochhammer z z n * (qPochhammer b z j / qPochhammer z z j) *
              (a * z ^ (n + 1) / b) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hdn]
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : qPochhammer z z n = qPochhammer z z j * qPochhammer (z * z ^ j) z (n - j) :=
      qPochhammer_split z z hjn
    have hzj : qPochhammer z z j ≠ 0 := fun h0 ↦ hzn (by rw [h1, h0, zero_mul])
    rw [h1]
    field_simp [hzj]
  have hzero : qPochhammer (a * (0 : ℂ) / b) 0 n ≠ 0 := by
    simp [qPochhammer_zero_left]
  have hcont : Continuous (fun z : ℂ ↦ qPochhammer (a * z / b) z n) :=
    (differentiable_qPochhammer n (((differentiable_const a).mul differentiable_id).div_const b)).continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_ne hzero)
  set ε : ℝ := min δ 1
  have hall : ∀ z : ℂ, L z = R z := by
    refine eq_of_entire_eq_on_small_annulus hL_diff hR_diff (lt_min hδpos one_pos) fun z hz0 hzε ↦ ?_
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzε (min_le_right δ 1)
    have hzn : qPochhammer z z n ≠ 0 := qPochhammer_self_ne_zero hz1 n
    have hdn : qPochhammer (a * z / b) z n ≠ 0 := hδ (by
      rw [dist_zero_right]; exact lt_of_lt_of_le hzε (min_le_left δ 1))
    rw [hL_eq z hzn hdn, hR_eq z hzn hdn,
      lemma_two (norm_pos_iff.mp hz0) hz1 hb0 n hdn]
  have hq_eq := hall q
  rw [hL_eq q hqn hden, hR_eq q hqn hden] at hq_eq
  exact mul_left_cancel₀ (mul_ne_zero hqn hden) hq_eq

/-- **Row 8.10.6 (`Andrews86.thm_three` without unused hypothesis `hb`).**
Drops `hb : ∀ k, b * q ^ (k + 1) ≠ 1` from `Andrews86.thm_three`. -/
theorem thm_three_clean {a b q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (hb0 : b ≠ 0) (hab : ∀ k : ℕ, (a * q / b) * q ^ k ≠ 1) :
    andrewsA a b q 0 = 1 ∧
      ∀ n ≥ 1,
        andrewsA a b q n =
          ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer b q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
              (qPochhammer (b * q) q n * qPochhammer q q n) +
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ (n - 1) *
            qPochhammer (a * q / b) q (n - 1) * (1 - a * q ^ (2 * n)) /
              qPochhammer (b * q) q n) *
            (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer b q j *
                a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b ^ (-(j : ℤ))) /
                  (qPochhammer q q j * qPochhammer (a * q / b) q j)) := by
  refine ⟨rfl, fun n hn ↦ ?_⟩
  by_cases hbq : qPochhammer (b * q) q n = 0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [andrewsA, hbq]
  · -- Perturb `b` continuously avoiding the countable set `{q^{-(k+1)}} ∪ {a q^{k+1}} ∪ {0}`
    let bad : Set ℂ :=
      {0} ∪ Set.range (fun k : ℕ ↦ (q ^ (k + 1))⁻¹) ∪ Set.range (fun k : ℕ ↦ a * q ^ (k + 1))
    have hbad_cnt : bad.Countable :=
      ((Set.countable_singleton 0).union (Set.countable_range _)).union (Set.countable_range _)
    have hex : ∀ m : ℕ, ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)) ∧
        b + (r : ℂ) ∉ bad := by
      intro m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hunc : ¬ (Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1))).Countable := by
        intro hcnt
        have hle : Cardinal.mk (Set.Ioo (0 : ℝ) (1 / ((m : ℝ) + 1))) ≤ Cardinal.aleph0 :=
          Cardinal.mk_le_aleph0_iff.mpr hcnt
        rw [Cardinal.mk_Ioo_real hpos] at hle
        exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
      have hinj : Function.Injective (fun r : ℝ ↦ b + (r : ℂ)) := fun r₁ r₂ h ↦
        Complex.ofReal_injective (add_left_cancel h)
      have hpre : ((fun r : ℝ ↦ b + (r : ℂ)) ⁻¹' bad).Countable := hbad_cnt.preimage hinj
      by_contra h
      push Not at h
      exact hunc (hpre.mono fun x hx ↦ h x hx)
    choose r hr_mem hr_good using hex
    let seq : ℕ → ℂ := fun m ↦ b + (r m : ℂ)
    have hseq_lim : Tendsto seq atTop (𝓝 b) := by
      have hr0 : Tendsto r atTop (𝓝 (0 : ℝ)) := by
        refine squeeze_zero (fun m ↦ (hr_mem m).1.le) (fun m ↦ (hr_mem m).2.le) ?_
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hr0)
    have hseq_eq : ∀ m : ℕ,
        andrewsA a (seq m) q n =
          ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer (seq m) q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
              (qPochhammer (seq m * q) q n * qPochhammer q q n) +
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (seq m) ^ (n - 1) *
            qPochhammer (a * q / seq m) q (n - 1) * (1 - a * q ^ (2 * n)) /
              qPochhammer (seq m * q) q n) *
            (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
              (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer (seq m) q j *
                a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * (seq m) ^ (-(j : ℤ))) /
                  (qPochhammer q q j * qPochhammer (a * q / seq m) q j)) := by
      intro m
      have hnot := hr_good m
      have hsm0 : seq m ≠ 0 := fun h ↦ hnot (Or.inl (Or.inl h))
      have hsm_b : ∀ k : ℕ, seq m * q ^ (k + 1) ≠ 1 := fun k hk ↦
        hnot (Or.inl (Or.inr ⟨k, (eq_inv_of_mul_eq_one_left hk).symm⟩))
      have hsm_ab : ∀ k : ℕ, (a * q / seq m) * q ^ k ≠ 1 := fun k hk ↦ by
        apply hnot; right; refine ⟨k, ?_⟩
        have hdiv : a * q * q ^ k / seq m = 1 := by linear_combination hk
        have h1 : a * q * q ^ k = seq m := (div_eq_one_iff_eq hsm0).mp hdiv
        dsimp only
        rw [pow_succ', ← mul_assoc]
        exact h1
      exact (thm_three hq0 hq1 ha0 ha hsm0 hsm_b hsm_ab).2 n hn
    have hsum_cont : ∀ (s : Finset ℕ) (f : ℕ → ℂ → ℂ),
        (∀ i ∈ s, ContinuousAt (f i) b) → ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) b := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp [continuousAt_const]
      | @insert k s hk ih =>
        intro hs
        have h1 := hs k (Finset.mem_insert_self k s)
        have h2 := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        exact (h1.add h2).congr (Eventually.of_forall fun x ↦ (Finset.sum_insert hk).symm)
    have hpoch_cont : ∀ k : ℕ, Continuous (fun x : ℂ ↦ qPochhammer x q k) := fun k ↦ by
      unfold qPochhammer; fun_prop
    have hL_cont : ContinuousAt (fun x : ℂ ↦ andrewsA a x q n) b := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      unfold andrewsA
      have h1 : ContinuousAt (fun x : ℂ ↦
          (-1 : ℂ) ^ (m + 1) * qPochhammer (a * q) q m * (1 - a * q ^ (2 * (m + 1))) *
            q ^ ((m + 1).choose 2) / qPochhammer (x * q) q (m + 1)) b :=
        continuousAt_const.div ((hpoch_cont (m + 1)).comp (continuous_id.mul continuous_const)).continuousAt hbq
      have h2 : ContinuousAt (fun x : ℂ ↦ ∑ j ∈ Finset.range (m + 2),
          qPochhammer x q j * q ^ ((j : ℤ) * (1 - (m + 1 : ℤ))) * a ^ (-(j : ℤ)) /
            qPochhammer q q j) b :=
        hsum_cont _ _ fun j _ ↦
          ((((hpoch_cont j).continuousAt.mul continuousAt_const).mul continuousAt_const).div_const _)
      exact h1.mul h2
    have hR_cont : ContinuousAt (fun x : ℂ ↦
        ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer x q n *
          a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
            (qPochhammer (x * q) q n * qPochhammer q q n) +
        ((-1 : ℂ) ^ n * q ^ (n.choose 2) * x ^ (n - 1) *
          qPochhammer (a * q / x) q (n - 1) * (1 - a * q ^ (2 * n)) /
            qPochhammer (x * q) q n) *
          (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
            (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer x q j *
              a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * x ^ (-(j : ℤ))) /
                (qPochhammer q q j * qPochhammer (a * q / x) q j))) b := by
      have hqn : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
      have hdiv_b : ContinuousAt (fun x : ℂ ↦ a * q / x) b :=
        continuousAt_const.div continuousAt_id hb0
      have hden_bq : ContinuousAt (fun x : ℂ ↦ qPochhammer (x * q) q n) b :=
        ((hpoch_cont n).comp (continuous_id.mul continuous_const)).continuousAt
      have ht1 : ContinuousAt (fun x : ℂ ↦
          ((-1 : ℂ) ^ n * qPochhammer (a * q) q (n - 1) * qPochhammer x q n *
            a ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a * q ^ (2 * n))) /
              (qPochhammer (x * q) q n * qPochhammer q q n)) b := by
        refine ((((continuousAt_const.mul (hpoch_cont n).continuousAt).mul continuousAt_const).mul
          continuousAt_const).mul continuousAt_const).div (hden_bq.mul continuousAt_const)
          (mul_ne_zero hbq hqn)
      have ht2a : ContinuousAt (fun x : ℂ ↦
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * x ^ (n - 1) *
            qPochhammer (a * q / x) q (n - 1) * (1 - a * q ^ (2 * n)) /
              qPochhammer (x * q) q n)) b := by
        have hcomp : ContinuousAt (fun x : ℂ ↦ qPochhammer (a * q / x) q (n - 1)) b :=
          (hpoch_cont (n - 1)).continuousAt.comp hdiv_b
        exact (((continuousAt_const.mul (continuousAt_id.pow (n - 1))).mul hcomp).mul
          continuousAt_const).div hden_bq hbq
      have ht2b : ContinuousAt (fun x : ℂ ↦
          1 + ∑ j ∈ Finset.Icc 1 (n - 1),
            (qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer x q j *
              a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * x ^ (-(j : ℤ))) /
                (qPochhammer q q j * qPochhammer (a * q / x) q j)) b := by
        refine continuousAt_const.add (hsum_cont _ _ fun j _ ↦ ?_)
        have hqj : qPochhammer q q j ≠ 0 := qPochhammer_self_ne_zero hq1 j
        have habj : qPochhammer (a * q / b) q j ≠ 0 := qPochhammer_ne_zero fun i _ ↦ hab i
        have hcomp : ContinuousAt (fun x : ℂ ↦ qPochhammer (a * q / x) q j) b :=
          (hpoch_cont j).continuousAt.comp hdiv_b
        have hnum : ContinuousAt (fun x : ℂ ↦
            qPochhammer (a * q) q (j - 1) * (1 - a * q ^ (2 * j)) * qPochhammer x q j *
              a ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * x ^ (-(j : ℤ))) b :=
          (((continuousAt_const.mul (hpoch_cont j).continuousAt).mul continuousAt_const).mul
            continuousAt_const).mul (continuousAt_zpow₀ b (-(j : ℤ)) (Or.inl hb0))
        exact hnum.div (continuousAt_const.mul hcomp) (mul_ne_zero hqj habj)
      exact ht1.add (ht2a.mul ht2b)
    exact tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
      ((hR_cont.tendsto.comp hseq_lim).congr fun m ↦ (hseq_eq m).symm)

end Andrews86

end MockTheta.BaileyChain

namespace MockTheta.FifthOrder.Fifth

open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (psi0 psi1 phi0 phi1)

/-- **Row 8.11.1 (A1) on the full unit disk `‖q‖ < 1`, including `q = 0`.** -/
theorem hecke_psi0_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    1 + 2 * psi0 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        (1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1)) -
          2 * ∑' n : ℕ,
            ∑ j ∈ Finset.Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (-1 : ℂ) ^ j *
                q ^ ((((n + 1) * (5 * (n + 1) - 1) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
                (1 - q ^ (n + 1))) := by
  simpa only [MockTheta.BaileyChain.Fifth.hExp, sub_eq_add_neg] using
    (MockTheta.BaileyChain.Fifth.A1_A2_disk hq1).1

/-- **Row 8.11.1 (A2) on the full unit disk `‖q‖ < 1`, including `q = 0`.** -/
theorem hecke_psi1_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    psi1 q =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (((n * (5 * n + 3) / 2 : ℕ) : ℤ) - j * (3 * j + 1) / 2) *
              (1 - q ^ (2 * n + 1)) := by
  simpa only [MockTheta.BaileyChain.Fifth.hExp, sub_eq_add_neg] using
    (MockTheta.BaileyChain.Fifth.A1_A2_disk hq1).2

/-- **Row 8.11.1 (A3) on the full unit disk `‖q‖ < 1`, including `q = 0`.** -/
theorem hecke_phi0_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    phi0 q =
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (6 * n + 3)) :=
  (MockTheta.BaileyChain.Fifth.A3_A4_disk hq1).1

/-- **Row 8.11.1 (A4) on the full unit disk `‖q‖ < 1`, including `q = 0`.** -/
theorem hecke_phi1_disk {q : ℂ} (hq1 : ‖q‖ < 1) :
    phi1 q =
      q * (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' n : ℕ,
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j *
              q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) *
              (1 - q ^ (2 * n + 1)) :=
  (MockTheta.BaileyChain.Fifth.A3_A4_disk hq1).2

end MockTheta.FifthOrder.Fifth

/-! ## Bailey chain (Formal Rational-Function & Polynomial Engine + Finite Identities)
Rows `8.3.3`, `8.3.6`, `8.3.7`, `8.4.1`, `8.5.2`–`8.5.7`, `8.9.2`, `8.9.3`, `8.9.6`–`8.9.9`,
`8.10.2`, `8.10.4`–`8.10.8`, `8.11.5`, `8.11.6`, `8.12.2`.

We embed `RatFunc K` (for any countable field `K` with `ι : K →+* ℂ`, including `ℚ`, `ℚ(a)`,
`ℚ(a, b)`, `ℚ(a, b, c)`, etc.) injectively into `ℂ` by sending the indeterminate `RatFunc.X` to a
real number `q₀ ∈ (0, 1)` transcendental over `ι(K)`. Every terminating/finite `BaileyChain` identity
already proved on `0 < ‖q‖ < 1` then lifts automatically to a formal identity in `RatFunc K`
(and `RatFunc ℚ` / `Polynomial ℤ` for single-variable identities). -/

namespace MockTheta.BaileyChain.Formal

/-- For any countable field `K` with a ring homomorphism `ι : K →+* ℂ`, there exists `q₀ ∈ (0, 1)`
transcendental over `ι(K)`, yielding an injective field homomorphism `emb : RatFunc K →+* ℂ`
sending `RatFunc.X ↦ (q₀ : ℂ)` and `RatFunc.C x ↦ ι x`. -/
theorem exists_ratFunc_emb_Ioo {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ) :
    ∃ (q₀ : ℝ) (emb : RatFunc K →+* ℂ),
      0 < q₀ ∧ q₀ < 1 ∧
      Function.Injective emb ∧
      emb RatFunc.X = (q₀ : ℂ) ∧
      (∀ x : K, emb (RatFunc.C x) = ι x) ∧
      (∀ (x : K) (k : ℕ), 1 ≤ k → ι x * (q₀ : ℂ) ^ k ≠ 1) ∧
      (∀ (x : K) (k : ℤ), k ≠ 0 → ι x * (q₀ : ℂ) ^ k ≠ 1) := by
  let rootsOf : {p : Polynomial K // p ≠ 0} → Set ℂ :=
    fun p ↦ {z : ℂ | Polynomial.eval₂ ι z p.1 = 0}
  have hfin : ∀ p : {p : Polynomial K // p ≠ 0}, (rootsOf p).Finite := by
    intro p
    have hmap_ne : p.1.map ι ≠ 0 := Polynomial.map_ne_zero p.2
    refine (p.1.map ι).roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hz
  have hbad_cnt : (⋃ p : {p : Polynomial K // p ≠ 0}, rootsOf p).Countable :=
    Set.countable_iUnion fun p ↦ (hfin p).countable
  have hunc : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    intro hcnt
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [Cardinal.mk_Ioo_real one_pos] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hpre : (((↑) : ℝ → ℂ) ⁻¹' ⋃ p : {p : Polynomial K // p ≠ 0}, rootsOf p).Countable :=
    hbad_cnt.preimage Complex.ofReal_injective
  have hex : ∃ q₀ : ℝ, q₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (q₀ : ℂ) ∉ ⋃ p : {p : Polynomial K // p ≠ 0}, rootsOf p := by
    by_contra h
    push Not at h
    exact hunc (hpre.mono fun x hx ↦ h x hx)
  obtain ⟨q₀, hq₀_mem, hq₀_not⟩ := hex
  have hinj_poly : Function.Injective (Polynomial.eval₂RingHom ι (q₀ : ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply hq₀_not
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hp⟩
  let emb : RatFunc K →+* ℂ := IsFractionRing.lift hinj_poly
  have hemb_alg : ∀ p : Polynomial K,
      emb (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.eval₂ ι (q₀ : ℂ) p :=
    fun p ↦ IsFractionRing.lift_algebraMap hinj_poly p
  have hemb_X : emb RatFunc.X = (q₀ : ℂ) := by
    rw [← RatFunc.algebraMap_X, hemb_alg, Polynomial.eval₂_X]
  have hemb_C : ∀ x : K, emb (RatFunc.C x) = ι x := fun x ↦ by
    rw [← RatFunc.algebraMap_C, hemb_alg, Polynomial.eval₂_C]
  have hq0_ne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀_mem.1.ne'
  have hpow : ∀ (x : K) (k : ℕ), 1 ≤ k → ι x * (q₀ : ℂ) ^ k ≠ 1 := by
    intro x k hk h
    let p : Polynomial K := Polynomial.C x * Polynomial.X ^ k - 1
    have hp0 : Polynomial.eval₂RingHom ι (q₀ : ℂ) p = 0 := by
      simp only [p, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, h, sub_self]
    have hp_eq : p = 0 := hinj_poly (by simpa using hp0)
    have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff 0) hp_eq
    have hk0 : k ≠ 0 := by omega
    simp [p, Polynomial.coeff_X_pow, hk0.symm] at hcoeff
  have hzpow : ∀ (x : K) (k : ℤ), k ≠ 0 → ι x * (q₀ : ℂ) ^ k ≠ 1 := by
    intro x k hk h
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · set m : ℕ := (-k).toNat
      have hm1 : 1 ≤ m := by omega
      have hkm : k = -(m : ℤ) := by omega
      rw [hkm, zpow_neg, zpow_natCast] at h
      have h1 : ι x = (q₀ : ℂ) ^ m := by
        have hqm : (q₀ : ℂ) ^ m ≠ 0 := pow_ne_zero m hq0_ne
        have := congrArg (· * (q₀ : ℂ) ^ m) h
        simpa [mul_assoc, inv_mul_cancel₀ hqm] using this
      let p : Polynomial K := Polynomial.X ^ m - Polynomial.C x
      have hp0 : Polynomial.eval₂RingHom ι (q₀ : ℂ) p = 0 := by
        simp only [p, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, h1, sub_self]
      have hp_eq : p = 0 := hinj_poly (by simpa using hp0)
      have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff m) hp_eq
      have hm0 : m ≠ 0 := by omega
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C, hm0] at hcoeff
    · set m : ℕ := k.toNat
      have hm1 : 1 ≤ m := by omega
      have hkm : k = (m : ℤ) := by omega
      rw [hkm, zpow_natCast] at h
      exact hpow x m hm1 h
  exact ⟨q₀, emb, hq₀_mem.1, hq₀_mem.2, emb.injective, hemb_X, hemb_C, hpow, hzpow⟩

/-- Helper: `q`-Pochhammer over any commutative ring `R`. -/
def qPochF {R : Type*} [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (1 - a * q ^ j)

/-- Helper: list `q`-Pochhammer over any commutative ring `R`. -/
def qPochListF {R : Type*} [CommRing R] (as : List R) (q : R) (n : ℕ) : R :=
  (as.map (fun a ↦ qPochF a q n)).prod

/-- Helper: integer-indexed `q`-Pochhammer over any field `F`. -/
def qPochIntF {F : Type*} [Field F] (a q : F) : ℤ → F
  | Int.ofNat n => qPochF a q n
  | Int.negSucc m => 1 / qPochF (a * q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1)

/-- Helper: Gaussian binomial coefficient over any field `F`. -/
def gaussBinomF {F : Type*} [Field F] (n k : ℕ) (q : F) : F :=
  if k ≤ n then qPochF q q n / (qPochF q q k * qPochF q q (n - k)) else 0

/-- Helper: very-well-poised weight over any commutative ring `R`. -/
def vwpWeightF {R : Type*} [CommRing R] (a q : R) : ℕ → R
  | 0 => 1
  | k + 1 => (1 - a * q ^ (2 * (k + 1))) * qPochF (a * q) q k

/-- Helper: Bailey pair predicate over any field `F`. -/
def BaileyPairBaseF {F : Type*} [Field F] (a Q : F) (α β : ℕ → F) : Prop :=
  ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
    α r / (qPochF Q Q (n - r) * qPochF (a * Q) Q (n + r))

/-- Helper: Bailey inversion coefficient `c_{n, j}` over any commutative ring `R`. -/
def baileyInvCoeffF {R : Type*} [CommRing R] (a q : R) (n j : ℕ) : R :=
  if n = 0 ∧ j = 0 then 1
  else (1 - a * q ^ (2 * n)) * qPochF (a * q) q (n + j - 1)

/-- Helper: transformed `α'` in Bailey's lemma over any field `F`. -/
def baileyAlpha'F {F : Type*} [Field F] (a q ρ σ : F) (α : ℕ → F) (n : ℕ) : F :=
  (qPochListF [ρ, σ] q n / qPochListF [a * q / ρ, a * q / σ] q n) *
    (a * q / (ρ * σ)) ^ n * α n

/-- Helper: transformed `β'` in Bailey's lemma over any field `F`. -/
def baileyBeta'F {F : Type*} [Field F] (a q ρ σ : F) (β : ℕ → F) (n : ℕ) : F :=
  ∑ j ∈ Finset.range (n + 1),
    (qPochListF [ρ, σ] q j * qPochF (a * q / (ρ * σ)) q (n - j) /
      (qPochF q q (n - j) * qPochListF [a * q / ρ, a * q / σ] q n)) *
      (a * q / (ρ * σ)) ^ j * β j

/-- Helper: `k`-fold Bailey chain over any field `F`. -/
def baileyChainSeqF {F : Type*} [Field F] (a q : F) (params : ℕ → F × F)
    (α β : ℕ → F) : ℕ → (ℕ → F) × (ℕ → F)
  | 0 => (α, β)
  | k + 1 =>
    let p := baileyChainSeqF a q params α β k
    (baileyAlpha'F a q (params k).1 (params k).2 p.1,
     baileyBeta'F a q (params k).1 (params k).2 p.2)

/-- Helper: unit Bailey pair `α`-sequence over any field `F`. -/
def unitAlphaF {F : Type*} [Field F] (a q : F) : ℕ → F
  | 0 => 1
  | n + 1 =>
    (-1 : F) ^ (n + 1) * q ^ ((n + 1).choose 2) *
      ((1 - a * q ^ (2 * (n + 1))) * qPochF (a * q) q n / qPochF q q (n + 1))

/-- Helper: unit Bailey pair `β`-sequence `δ_{n, 0}` over any commutative ring `R`. -/
def unitBetaF {R : Type*} [CommRing R] : ℕ → R
  | 0 => 1
  | _ + 1 => 0

@[simp] lemma map_qPochF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F) (n : ℕ) :
    φ (qPochF a q n) = qPochhammer (φ a) (φ q) n := by
  simp [qPochF, qPochhammer, map_prod, map_sub, map_mul, map_pow]

@[simp] lemma map_qPochListF {F : Type*} [Field F] (φ : F →+* ℂ) (as : List F) (q : F) (n : ℕ) :
    φ (qPochListF as q n) = qPochhammerList (as.map φ) (φ q) n := by
  induction as with
  | nil => simp [qPochListF, qPochhammerList]
  | cons a rest ih =>
    simp [qPochListF, qPochhammerList, map_mul] at ih ⊢
    left; exact ih

@[simp] lemma map_qPochIntF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F) (n : ℤ) :
    φ (qPochIntF a q n) = qPochhammerInt (φ a) (φ q) n := by
  cases n with
  | ofNat n => simp [qPochIntF, qPochhammerInt]
  | negSucc m => simp [qPochIntF, qPochhammerInt, map_mul, map_zpow₀]

@[simp] lemma map_gaussBinomF {F : Type*} [Field F] (φ : F →+* ℂ) (n k : ℕ) (q : F) :
    φ (gaussBinomF n k q) = gaussBinom n k (φ q) := by
  unfold gaussBinomF gaussBinom
  split_ifs <;> simp [map_div₀, map_mul]

@[simp] lemma map_vwpWeightF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F) (k : ℕ) :
    φ (vwpWeightF a q k) = veryWellPoisedWeight (φ a) (φ q) k := by
  cases k <;> simp [vwpWeightF, veryWellPoisedWeight, map_mul, map_sub, map_pow]

@[simp] lemma map_baileyInvCoeffF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F) (n j : ℕ) :
    φ (baileyInvCoeffF a q n j) = baileyInvCoeff (φ a) (φ q) n j := by
  unfold baileyInvCoeffF baileyInvCoeff
  split_ifs <;> simp [map_mul, map_sub, map_pow]

@[simp] lemma map_baileyAlpha'F {F : Type*} [Field F] (φ : F →+* ℂ) (a q ρ σ : F)
    (α : ℕ → F) (n : ℕ) :
    φ (baileyAlpha'F a q ρ σ α n) = baileyAlpha' (φ a) (φ q) (φ ρ) (φ σ) (φ ∘ α) n := by
  simp [baileyAlpha'F, baileyAlpha', map_mul, map_div₀, map_pow]

@[simp] lemma map_baileyBeta'F {F : Type*} [Field F] (φ : F →+* ℂ) (a q ρ σ : F)
    (β : ℕ → F) (n : ℕ) :
    φ (baileyBeta'F a q ρ σ β n) = baileyBeta' (φ a) (φ q) (φ ρ) (φ σ) (φ ∘ β) n := by
  simp [baileyBeta'F, baileyBeta', map_sum, map_mul, map_div₀, map_pow]

@[simp] lemma map_unitAlphaF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F) (n : ℕ) :
    φ (unitAlphaF a q n) = unitAlpha (φ a) (φ q) n := by
  cases n <;> simp [unitAlphaF, unitAlpha, map_mul, map_div₀, map_sub, map_pow]

@[simp] lemma map_unitBetaF {F : Type*} [Field F] (φ : F →+* ℂ) (n : ℕ) :
    φ (unitBetaF n) = unitBeta n := by
  cases n <;> simp [unitBetaF, unitBeta]

lemma map_BaileyPairBaseF_iff {F : Type*} [Field F] (φ : F →+* ℂ) (a Q : F) (α β : ℕ → F) :
    BaileyPairBaseF a Q α β ↔ BaileyPairBase (φ a) (φ Q) (φ ∘ α) (φ ∘ β) := by
  constructor
  · intro h n
    have hn := congrArg φ (h n)
    simpa [Function.comp_def, map_sum, map_div₀, map_mul] using hn
  · intro h n
    apply φ.injective
    simpa [Function.comp_def, map_sum, map_div₀, map_mul] using h n

lemma map_baileyChainSeqF {F : Type*} [Field F] (φ : F →+* ℂ) (a q : F)
    (params : ℕ → F × F) (α β : ℕ → F) (k : ℕ) :
    (fun n ↦ φ ((baileyChainSeqF a q params α β k).1 n)) =
      (baileyChainSeq (φ a) (φ q) (fun i ↦ (φ (params i).1, φ (params i).2)) (φ ∘ α) (φ ∘ β) k).1 ∧
    (fun n ↦ φ ((baileyChainSeqF a q params α β k).2 n)) =
      (baileyChainSeq (φ a) (φ q) (fun i ↦ (φ (params i).1, φ (params i).2)) (φ ∘ α) (φ ∘ β) k).2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor <;> funext n <;> simp [baileyChainSeqF, baileyChainSeq, ← ih.1, ← ih.2] <;> rfl

private lemma qPoch_ne_zero_of_transc {K : Type*} [Field K] {ι : K →+* ℂ} {q₀ : ℝ}
    (hpow : ∀ (x : K) (k : ℕ), 1 ≤ k → ι x * (q₀ : ℂ) ^ k ≠ 1)
    {c : K} (hc : c ≠ 1) (n : ℕ) : qPochhammer (ι c) (q₀ : ℂ) n ≠ 0 := by
  refine qPochhammer_ne_zero fun j _ ↦ ?_
  cases j with
  | zero =>
    rw [pow_zero, mul_one]
    intro h
    exact hc (ι.injective (by simpa using h))
  | succ j => exact hpow c (j + 1) (by omega)

private lemma qPoch_mul_pow_ne_zero_of_transc {K : Type*} [Field K] {ι : K →+* ℂ} {q₀ : ℝ}
    (hpow : ∀ (x : K) (k : ℕ), 1 ≤ k → ι x * (q₀ : ℂ) ^ k ≠ 1)
    (x : K) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    qPochhammer (ι x * (q₀ : ℂ) ^ m) (q₀ : ℂ) n ≠ 0 := by
  refine qPochhammer_ne_zero fun j _ ↦ ?_
  rw [mul_assoc, ← pow_add]
  exact hpow x (m + j) (by omega)

/-- **Row 8.3.3 (formal `RatFunc` identity).**
Terminating `q`-Vandermonde summation in `RatFunc K` with indeterminate `q = RatFunc.X`. -/
theorem qVandermonde_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a c : K} (ha : a ≠ 0) (n : ℕ) (hc : n = 0 ∨ c ≠ 1) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let c' : RatFunc K := RatFunc.C c
    ∑ k ∈ Finset.range (n + 1),
        (qPochF a' q k * qPochF (q ^ (-(n : ℤ))) q k / (qPochF q q k * qPochF c' q k)) * q ^ k =
      (qPochF (c' / a') q n / qPochF c' q n) * a' ^ n := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := map_ne_zero_iff ι ι.injective |>.mpr ha
  have hcP : qPochhammer (ι c) (q₀ : ℂ) n ≠ 0 := by
    rcases hc with rfl | hc1
    · simp
    · exact qPoch_ne_zero_of_transc hpow hc1 n
  have hqv := qVandermonde (a := ι a) (c := ι c) (q := (q₀ : ℂ)) hqne hqnorm1 n haC hcP
  have htsum : basicHypergeom [ι a, (q₀ : ℂ) ^ (-(n : ℤ))] [ι c] (q₀ : ℂ) (q₀ : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        (qPochhammer (ι a) (q₀ : ℂ) k * qPochhammer ((q₀ : ℂ) ^ (-(n : ℤ))) (q₀ : ℂ) k /
          (qPochhammer (q₀ : ℂ) (q₀ : ℂ) k * qPochhammer (ι c) (q₀ : ℂ) k)) * (q₀ : ℂ) ^ k := by
    simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      List.length_cons, List.length_nil]
    have hexp : (1 + (0 + 1 : ℕ) : ℤ) - ((0 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
    simp only [hexp, zpow_zero, mul_one]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [qPochhammer_neg_of_gt hqne hlt]; simp
  rw [htsum] at hqv
  apply hinj
  simpa only [map_sum, map_mul, map_div₀, map_pow, map_zpow₀, map_qPochF, hX, hC] using hqv

/-- **Row 8.3.6 (formal `RatFunc` coefficient identity).**
Euler transformation coefficient identity in `RatFunc K` with indeterminate `q = RatFunc.X`. -/
theorem eulerTransformation_coeff_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (n : ℕ) (hc : n = 0 ∨ c ≠ 1) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    let c' : RatFunc K := RatFunc.C c
    qPochF a' q n * qPochF b' q n / (qPochF q q n * qPochF c' q n) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochF (a' * b' / c') q (n - m) / qPochF q q (n - m)) *
          (qPochF (c' / a') q m * qPochF (c' / b') q m /
            (qPochF q q m * qPochF c' q m) * (a' * b' / c') ^ m) := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqnorm0 : 0 < ‖(q₀ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀0
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hbC : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  have hcC : ι c ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hc0
  have hcP : qPochhammer (ι c) (q₀ : ℂ) n ≠ 0 := by
    rcases hc with rfl | hc1
    · simp
    · exact qPoch_ne_zero_of_transc hpow hc1 n
  have he := eulerTransformation_coeff hqnorm0 hqnorm1 haC hbC hcC n hcP
  apply hinj
  simpa only [map_sum, map_mul, map_div₀, map_pow, map_qPochF, hX, hC] using he

/-- **Row 8.3.7 (formal `RatFunc` identity).**
Terminating balanced `q`-Pfaff–Saalschütz summation in `RatFunc K` with `q = RatFunc.X`. -/
theorem qPfaffSaalschutz_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0) (n : ℕ)
    (hc : n = 0 ∨ c ≠ 1) (hd : n = 0 ∨ a * b ≠ c) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    let c' : RatFunc K := RatFunc.C c
    let d' : RatFunc K := a' * b' * q ^ ((1 : ℤ) - n) / c'
    ∑ m ∈ Finset.range (n + 1),
        (qPochF a' q m * qPochF b' q m * qPochF (q ^ (-(n : ℤ))) q m /
          (qPochF q q m * qPochF c' q m * qPochF d' q m)) * q ^ m =
      qPochListF [c' / a', c' / b'] q n / qPochListF [c', c' / (a' * b')] q n := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, hzpow⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hbC : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  have hcC : ι c ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hc0
  let d₀ : ℂ := ι a * ι b * (q₀ : ℂ) ^ ((1 : ℤ) - n) / ι c
  have hbal : ι a * ι b * (q₀ : ℂ) ^ ((1 : ℤ) - n) = ι c * d₀ := by
    dsimp only [d₀]; field_simp [hcC]
  have hcP : qPochhammer (ι c) (q₀ : ℂ) n ≠ 0 := by
    rcases hc with rfl | hc1
    · simp
    · exact qPoch_ne_zero_of_transc hpow hc1 n
  have hdP : qPochhammer d₀ (q₀ : ℂ) n ≠ 0 := by
    rcases hd with rfl | habc
    · simp
    · refine qPochhammer_ne_zero fun j hj ↦ ?_
      have hrew : d₀ * (q₀ : ℂ) ^ j = ι (a * b / c) * (q₀ : ℂ) ^ ((1 : ℤ) - n + j) := by
        dsimp only [d₀]
        rw [map_div₀, map_mul, ← zpow_natCast (q₀ : ℂ) j, zpow_add₀ hqne]
        ring
      rw [hrew]
      by_cases hexp : (1 : ℤ) - n + j = 0
      · rw [hexp, zpow_zero, mul_one]
        intro h1
        have hEq : a * b / c = 1 := ι.injective (by simpa using h1)
        exact habc ((div_eq_one_iff_eq hc0).mp hEq)
      · exact hzpow (a * b / c) _ hexp
  have hps := qPfaffSaalschutz hqne hqnorm1 n haC hbC hbal hcP hdP
  have htsum : basicHypergeom [ι a, ι b, (q₀ : ℂ) ^ (-(n : ℤ))] [ι c, d₀] (q₀ : ℂ) (q₀ : ℂ) =
      ∑ m ∈ Finset.range (n + 1),
        (qPochhammer (ι a) (q₀ : ℂ) m * qPochhammer (ι b) (q₀ : ℂ) m *
          qPochhammer ((q₀ : ℂ) ^ (-(n : ℤ))) (q₀ : ℂ) m /
          (qPochhammer (q₀ : ℂ) (q₀ : ℂ) m * qPochhammer (ι c) (q₀ : ℂ) m *
            qPochhammer d₀ (q₀ : ℂ) m)) * (q₀ : ℂ) ^ m := by
    simp only [basicHypergeom, qPochhammerList_cons, qPochhammerList_nil, mul_one,
      List.length_cons, List.length_nil]
    have hexp : (1 + (0 + 1 + 1 : ℕ) : ℤ) - ((0 + 1 + 1 : ℕ) + 1 : ℕ) = 0 := by norm_num
    simp only [hexp, zpow_zero, mul_one]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
    · intro m hm
      have hlt : n < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      rw [qPochhammer_neg_of_gt hqne hlt]; simp
  rw [htsum] at hps
  apply hinj
  simpa only [map_sum, map_mul, map_div₀, map_pow, map_zpow₀, map_qPochF, map_qPochListF,
    List.map_cons, List.map_nil, hX, hC, d₀] using hps

/-- **Row 8.4.1 (formal `RatFunc` identity).**
Jackson's terminating very-well-poised `₆φ₅` summation in `RatFunc K` (regular at `a = 1`). -/
theorem jackson6phi5_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    let c' : RatFunc K := RatFunc.C c
    let params : List (RatFunc K) := [b', c', q ^ (-(n : ℤ))]
    ∑ k ∈ Finset.range (n + 1),
        (vwpWeightF a' q k * qPochListF params q k /
          (qPochF q q k * qPochListF (params.map (fun x ↦ a' * q / x)) q k)) *
          (a' * q ^ (n + 1) / (b' * c')) ^ k =
      qPochListF [a' * q, a' * q / (b' * c')] q n /
        qPochListF [a' * q / b', a' * q / c'] q n := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hbC : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  have hcC : ι c ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hc
  have hab : qPochhammer (ι a * (q₀ : ℂ) / ι b) (q₀ : ℂ) n ≠ 0 := by
    rw [show ι a * (q₀ : ℂ) / ι b = ι (a / b) * (q₀ : ℂ) ^ 1 by rw [map_div₀, pow_one]; ring]
    exact qPoch_mul_pow_ne_zero_of_transc hpow (a / b) (by omega) n
  have hac : qPochhammer (ι a * (q₀ : ℂ) / ι c) (q₀ : ℂ) n ≠ 0 := by
    rw [show ι a * (q₀ : ℂ) / ι c = ι (a / c) * (q₀ : ℂ) ^ 1 by rw [map_div₀, pow_one]; ring]
    exact qPoch_mul_pow_ne_zero_of_transc hpow (a / c) (by omega) n
  have han : qPochhammer (ι a * (q₀ : ℂ) ^ (n + 1)) (q₀ : ℂ) n ≠ 0 :=
    qPoch_mul_pow_ne_zero_of_transc hpow a (by omega) n
  have hj := jackson6phi5 hqne hqnorm1 n hbC hcC hab hac han
  have htsum : veryWellPoised (ι a) [ι b, ι c, (q₀ : ℂ) ^ (-(n : ℤ))] (q₀ : ℂ)
        (ι a * (q₀ : ℂ) ^ (n + 1) / (ι b * ι c)) =
      ∑ k ∈ Finset.range (n + 1),
        (veryWellPoisedWeight (ι a) (q₀ : ℂ) k *
          qPochhammerList [ι b, ι c, (q₀ : ℂ) ^ (-(n : ℤ))] (q₀ : ℂ) k /
          (qPochhammer (q₀ : ℂ) (q₀ : ℂ) k *
            qPochhammerList ([ι b, ι c, (q₀ : ℂ) ^ (-(n : ℤ))].map
              (fun x ↦ ι a * (q₀ : ℂ) / x)) (q₀ : ℂ) k)) *
          (ι a * (q₀ : ℂ) ^ (n + 1) / (ι b * ι c)) ^ k := by
    unfold veryWellPoised
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp only [qPochhammerList_cons, qPochhammerList_nil, qPochhammer_neg_of_gt hqne hlt,
      mul_zero, zero_div, zero_mul]
  rw [htsum] at hj
  apply hinj
  simpa only [map_sum, map_mul, map_div₀, map_pow, map_zpow₀, map_qPochF, map_qPochListF,
    map_vwpWeightF, List.map_cons, List.map_nil, hX, hC] using hj

/-- **Row 8.5.2 (formal `RatFunc` Bailey inversion).**
Finite triangular Bailey inversion in `RatFunc K` with `q = RatFunc.X` and `a ≠ 0`. -/
theorem BaileyPair_alpha_of_beta_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a : K} (ha : a ≠ 0) (α β : ℕ → RatFunc K) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    BaileyPairBaseF a' q α β ↔
      ∀ n : ℕ, α n =
        ∑ j ∈ Finset.range (n + 1),
          baileyInvCoeffF a' q n j *
            (((-1 : RatFunc K) ^ (n - j) * q ^ ((n - j).choose 2)) / qPochF q q (n - j)) * β j := by
  intro q a'
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hinv := BaileyPair_alpha_of_beta hqne hqnorm1 haC (fun k ↦ hpow a (k + 1) (by omega))
    (emb ∘ α) (emb ∘ β)
  have hbp_eq : BaileyPairBaseF a' q α β ↔ BaileyPair (ι a) (q₀ : ℂ) (emb ∘ α) (emb ∘ β) := by
    simpa only [q, a', hX, hC] using map_BaileyPairBaseF_iff emb a' q α β
  rw [hbp_eq, hinv]
  constructor
  · intro h n
    apply hinj
    simpa only [q, a', Function.comp_def, map_sum, map_mul, map_div₀, map_pow, map_neg, map_one,
      map_qPochF, map_baileyInvCoeffF, hX, hC] using h n
  · intro h n
    have hn := congrArg emb (h n)
    simpa only [q, a', Function.comp_def, map_sum, map_mul, map_div₀, map_pow, map_neg, map_one,
      map_qPochF, map_baileyInvCoeffF, hX, hC] using hn

/-- **Row 8.5.3 (formal `RatFunc` Gaussian-binomial Bailey-pair forms).**
Equivalences for `a = 1`, `a = Q`, and `a = Q^m` in `RatFunc K` with `Q = RatFunc.X`. -/
theorem BaileyPair_finite_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    (α β : ℕ → RatFunc K) :
    let Q : RatFunc K := RatFunc.X
    (BaileyPairBaseF 1 Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinomF (2 * n) (n - r) Q =
          qPochF Q Q (2 * n) * β n) ∧
    (BaileyPairBaseF Q Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinomF (2 * n + 1) (n - r) Q =
          (qPochF Q Q (2 * n + 1) / (1 - Q)) * β n) ∧
    (∀ m : ℕ, BaileyPairBaseF (Q ^ m) Q α β ↔
      ∀ n : ℕ,
        ∑ r ∈ Finset.range (n + 1), α r * gaussBinomF (2 * n + m) (n - r) Q =
          (qPochF Q Q (2 * n + m) / qPochF Q Q m) * β n) := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hfin := BaileyPair_finite hqnorm1 (emb ∘ α) (emb ∘ β)
  refine ⟨?_, ?_, fun m ↦ ?_⟩
  · rw [map_BaileyPairBaseF_iff emb, map_one, hX, hfin.1]
    constructor
    · intro h n; apply hinj
      simpa only [Function.comp_def, map_sum, map_mul, map_gaussBinomF, map_qPochF, hX] using h n
    · intro h n
      simpa only [Function.comp_def, map_sum, map_mul, map_gaussBinomF, map_qPochF, hX] using
        congrArg emb (h n)
  · rw [map_BaileyPairBaseF_iff emb, hX, hfin.2.1]
    constructor
    · intro h n; apply hinj
      simpa only [Function.comp_def, map_sum, map_mul, map_div₀, map_sub, map_one,
        map_gaussBinomF, map_qPochF, hX] using h n
    · intro h n
      simpa only [Function.comp_def, map_sum, map_mul, map_div₀, map_sub, map_one,
        map_gaussBinomF, map_qPochF, hX] using congrArg emb (h n)
  · rw [map_BaileyPairBaseF_iff emb, map_pow, hX, hfin.2.2 m]
    constructor
    · intro h n; apply hinj
      simpa only [Function.comp_def, map_sum, map_mul, map_div₀,
        map_gaussBinomF, map_qPochF, hX] using h n
    · intro h n
      simpa only [Function.comp_def, map_sum, map_mul, map_div₀,
        map_gaussBinomF, map_qPochF, hX] using congrArg emb (h n)

/-- **Row 8.5.4 (formal `RatFunc` Bailey's lemma).** -/
theorem baileyLemma_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a ρ σ : K} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    {α β : ℕ → RatFunc K}
    (hbp : BaileyPairBaseF (RatFunc.C a) RatFunc.X α β) :
    BaileyPairBaseF (RatFunc.C a) RatFunc.X
      (baileyAlpha'F (RatFunc.C a) RatFunc.X (RatFunc.C ρ) (RatFunc.C σ) α)
      (baileyBeta'F (RatFunc.C a) RatFunc.X (RatFunc.C ρ) (RatFunc.C σ) β) := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hρC : ι ρ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hρ
  have hσC : ι σ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hσ
  have hdenρ : ∀ n : ℕ, qPochhammer (ι a * (q₀ : ℂ) / ι ρ) (q₀ : ℂ) n ≠ 0 := fun n ↦ by
    rw [show ι a * (q₀ : ℂ) / ι ρ = ι (a / ρ) * (q₀ : ℂ) ^ 1 by rw [map_div₀, pow_one]; ring]
    exact qPoch_mul_pow_ne_zero_of_transc hpow (a / ρ) (by omega) n
  have hdenσ : ∀ n : ℕ, qPochhammer (ι a * (q₀ : ℂ) / ι σ) (q₀ : ℂ) n ≠ 0 := fun n ↦ by
    rw [show ι a * (q₀ : ℂ) / ι σ = ι (a / σ) * (q₀ : ℂ) ^ 1 by rw [map_div₀, pow_one]; ring]
    exact qPoch_mul_pow_ne_zero_of_transc hpow (a / σ) (by omega) n
  have hbpC : BaileyPair (ι a) (q₀ : ℂ) (emb ∘ α) (emb ∘ β) := by
    simpa only [hX, hC] using (map_BaileyPairBaseF_iff emb _ _ _ _).mp hbp
  have hbl := baileyLemma hqne hqnorm1 haC (fun k ↦ hpow a (k + 1) (by omega))
    hρC hσC hdenρ hdenσ hbpC
  rw [map_BaileyPairBaseF_iff emb, hX, hC]
  have h1 : (emb ∘ baileyAlpha'F (RatFunc.C a) RatFunc.X (RatFunc.C ρ) (RatFunc.C σ) α) =
      baileyAlpha' (ι a) (q₀ : ℂ) (ι ρ) (ι σ) (emb ∘ α) := by
    funext n; simp [Function.comp_def, hX, hC]
  have h2 : (emb ∘ baileyBeta'F (RatFunc.C a) RatFunc.X (RatFunc.C ρ) (RatFunc.C σ) β) =
      baileyBeta' (ι a) (q₀ : ℂ) (ι ρ) (ι σ) (emb ∘ β) := by
    funext n; simp [Function.comp_def, hX, hC]
  rw [h1, h2]
  exact hbl

/-- **Row 8.5.5 (formal `RatFunc` Bailey chain).** -/
theorem baileyChain_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a : K} (ha : a ≠ 0) (params : ℕ → K × K)
    (hρ : ∀ i, (params i).1 ≠ 0) (hσ : ∀ i, (params i).2 ≠ 0)
    {α β : ℕ → RatFunc K}
    (hbp : BaileyPairBaseF (RatFunc.C a) RatFunc.X α β) (k : ℕ) :
    let params' : ℕ → RatFunc K × RatFunc K := fun i ↦ (RatFunc.C (params i).1, RatFunc.C (params i).2)
    BaileyPairBaseF (RatFunc.C a) RatFunc.X
      (baileyChainSeqF (RatFunc.C a) RatFunc.X params' α β k).1
      (baileyChainSeqF (RatFunc.C a) RatFunc.X params' α β k).2 := by
  induction k with
  | zero => exact hbp
  | succ k ih => exact baileyLemma_ratFunc ι ha (hρ k) (hσ k) ih

/-- **Row 8.5.6 (formal `RatFunc` limiting Bailey lemma).** -/
theorem baileyLemma_limit_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a : K} (ha : a ≠ 0) {α β : ℕ → RatFunc K}
    (hbp : BaileyPairBaseF (RatFunc.C a) RatFunc.X α β) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    BaileyPairBaseF a' q
      (fun n ↦ a' ^ n * q ^ (n ^ 2) * α n)
      (fun n ↦ ∑ j ∈ Finset.range (n + 1), (a' ^ j * q ^ (j ^ 2) / qPochF q q (n - j)) * β j) := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hbpC : BaileyPair (ι a) (q₀ : ℂ) (emb ∘ α) (emb ∘ β) := by
    simpa only [hX, hC] using (map_BaileyPairBaseF_iff emb _ _ _ _).mp hbp
  have hlim := baileyLemma_limit hqne hqnorm1 haC (fun k ↦ hpow a (k + 1) (by omega)) hbpC
  rw [map_BaileyPairBaseF_iff emb, hX, hC]
  have h1 : (emb ∘ fun n ↦ (RatFunc.C a : RatFunc K) ^ n * RatFunc.X ^ (n ^ 2) * α n) =
      fun n ↦ (ι a) ^ n * (q₀ : ℂ) ^ (n ^ 2) * (emb ∘ α) n := by
    funext n; simp [hX, hC]
  have h2 : (emb ∘ fun n ↦ ∑ j ∈ Finset.range (n + 1),
      ((RatFunc.C a : RatFunc K) ^ j * RatFunc.X ^ (j ^ 2) / qPochF RatFunc.X RatFunc.X (n - j)) * β j) =
      fun n ↦ ∑ j ∈ Finset.range (n + 1),
        ((ι a) ^ j * (q₀ : ℂ) ^ (j ^ 2) / qPochhammer (q₀ : ℂ) (q₀ : ℂ) (n - j)) * (emb ∘ β) j := by
    funext n; simp [map_sum, map_mul, map_div₀, map_pow, hX, hC]
  rw [h1, h2]
  exact hlim

/-- **Row 8.5.7 (formal `RatFunc` unit Bailey pair).** -/
theorem unitBaileyPair_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a : K} (ha : a ≠ 0) :
    BaileyPairBaseF (RatFunc.C a) RatFunc.X (unitAlphaF (RatFunc.C a) RatFunc.X) unitBetaF := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hu := unitBaileyPair hqne hqnorm1 haC (fun k ↦ hpow a (k + 1) (by omega))
  rw [map_BaileyPairBaseF_iff emb, hX, hC]
  have h1 : (emb ∘ unitAlphaF (RatFunc.C a) RatFunc.X) = unitAlpha (ι a) (q₀ : ℂ) := by
    funext n; simp [hX, hC]
  have h2 : (emb ∘ (unitBetaF : ℕ → RatFunc K)) = unitBeta := by
    funext n; simp
  rw [h1, h2]
  exact hu

/-- **Row 8.12.2 (formal `RatFunc ℚ` negative-index reflection).**
`(X; X^2)_{-n} = (-1)^n X^{n^2} / (X; X^2)_n` in `RatFunc ℚ`. -/
theorem qPochhammer_neg_index_ratFunc (n : ℕ) :
    let q : RatFunc ℚ := RatFunc.X
    qPochIntF q (q ^ 2) (-(n : ℤ)) = (-1 : RatFunc ℚ) ^ n * q ^ (n ^ 2) / qPochF q (q ^ 2) n ∧
    1 / qPochIntF q (q ^ 2) (-(n : ℤ)) =
      (-1 : RatFunc ℚ) ^ n * q ^ (-((n ^ 2 : ℕ) : ℤ)) * qPochF q (q ^ 2) n := by
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hr := qPochhammer_neg_index hqne hqnorm1 n
  refine ⟨hinj ?_, hinj ?_⟩
  · simpa only [map_div₀, map_mul, map_pow, map_neg, map_one, map_qPochF, map_qPochIntF, hX] using hr.1
  · simpa only [map_div₀, map_mul, map_pow, map_zpow₀, map_neg, map_one,
      map_qPochF, map_qPochIntF, hX] using hr.2

end MockTheta.BaileyChain.Formal

namespace MockTheta.BaileyChain.Formal

/-! ### Formal `RatFunc` Seventh-Order and Fifth-Order Bailey Pair Identities
Rows `8.9.2`, `8.9.3`, `8.9.6`, `8.9.7`, `8.9.8`, `8.9.9`, `8.10.2`, `8.10.4`–`8.10.8`,
`8.11.5`, `8.11.6`. -/

/-- Formal polynomial `T_n(q) = ∑_{m=0}^n q^{m(n-m)}` over any commutative ring. -/
def TpolyF {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ m ∈ Finset.range (n + 1), q ^ (m * (n - m))

/-- Formal polynomial `T'_n(q) = ∑_{m=1}^{n-1} q^{m(n-m)}` over any commutative ring. -/
def Tpoly'F {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ m ∈ Finset.Ioo 0 n, q ^ (m * (n - m))

/-- Formal `A^{(0)}_r` over any commutative ring. -/
def alpha0F {R : Type*} [CommRing R] (q : R) (r : ℕ) : R :=
  (-1 : R) ^ r * (q ^ ((r + 1).choose 2) * TpolyF q r - q ^ (r.choose 2) * Tpoly'F q r)

/-- Formal `A^{(1)}_r` over any commutative ring. -/
def alpha1F {R : Type*} [CommRing R] (q : R) (r : ℕ) : R :=
  (-1 : R) ^ r * q ^ ((r + 1).choose 2) * (1 - q ^ (2 * r + 2)) * TpolyF q r

/-- Formal `A^{(2)}_r` over any commutative ring. -/
def alpha2F {R : Type*} [CommRing R] (q : R) : ℕ → R
  | 0 => TpolyF q 0
  | r + 1 =>
    (-1 : R) ^ (r + 1) * q ^ ((r + 2).choose 2) * (TpolyF q (r + 1) + q ^ (r + 1) * TpolyF q r)

/-- Formal `S_0(n)`, `S_1(n)`, `S_2(n)` over any field `F`. -/
def S0F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  ∑ r ∈ Finset.range (n + 1), alpha0F q r * gaussBinomF (2 * n) (n - r) q

def S1F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  ∑ r ∈ Finset.range (n + 1), alpha1F q r * gaussBinomF (2 * n + 2) (n - r) q

def S2F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  ∑ r ∈ Finset.range (n + 1), alpha2F q r * gaussBinomF (2 * n + 1) (n - r) q

/-- Formal Andrews sums `U_n` and `V_n` over any field `F`. -/
def tTermF {F : Type*} [Field F] (q : F) (n j : ℕ) : F :=
  if 1 ≤ j ∧ j ≤ n then
    gaussBinomF (n + j - 1) (n - j) q * qPochF q q (j - 1) *
      (-1 : F) ^ (n - j) * q ^ ((n - j).choose 2)
  else 0

def UpolyF {F : Type*} [Field F] (q : F) : ℕ → F
  | 0 => 0
  | n + 1 => ∑ j ∈ Finset.Icc 1 (n + 1), tTermF q (n + 1) j

def sTermF {F : Type*} [Field F] (q : F) (n j : ℕ) : F :=
  (1 - q ^ (2 * n)) * gaussBinomF (n + j) (n - j) q *
    (qPochF q q j / (1 - q ^ (n + j))) *
    (-1 : F) ^ (n - j) * q ^ ((n - j).choose 2)

def VpolyF {F : Type*} [Field F] (q : F) : ℕ → F
  | 0 => 1
  | n + 1 => ∑ j ∈ Finset.range (n + 2), sTermF q (n + 1) j

def andrewsA0F {F : Type*} [Field F] (q : F) (n : ℕ) : F := VpolyF q n
def andrewsA1F {F : Type*} [Field F] (q : F) (n : ℕ) : F := (1 - q ^ (2 * n)) * UpolyF q n
def andrewsA2F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  (UpolyF q (n + 1) - q ^ (2 * n) * UpolyF q n) / (1 - q)
def andrewsB0F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  qPochF q q n / qPochF q q (2 * n)
def andrewsB1F {F : Type*} [Field F] (q : F) : ℕ → F
  | 0 => 0
  | n + 1 => qPochF q q n / qPochF q q (2 * n + 1)
def andrewsB2F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  qPochF q q n / qPochF q q (2 * n + 1)

/-- Formal fifth-order `c_n`, `e_n`, `α`-sequences, and Andrews' two-parameter family over `F`. -/
def cPolyF {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : F) ^ j * q ^ (((n : ℤ) ^ 2 - j ^ 2).toNat)

def ePolyF {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), q ^ ((2 * (n : ℤ) ^ 2 + n - 2 * j ^ 2 - j).toNat)

def alpha_f0F {F : Type*} [Field F] (q : F) : ℕ → F
  | 0 => cPolyF q 0
  | n + 1 =>
    q ^ ((n + 2).choose 2) * cPolyF q (n + 1) -
      q ^ (((n + 1) ^ 2 + 3 * (n + 1) - 2) / 2) * cPolyF q n

def alpha_f1F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  q ^ ((n + 1).choose 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) * cPolyF q n

def alpha_F0F {F : Type*} [Field F] (q : F) : ℕ → F
  | 0 => ePolyF q 0
  | n + 1 =>
    (-1 : F) ^ (n + 1) *
      (q ^ ((n + 1) ^ 2 + (n + 1)) * ePolyF q (n + 1) -
        q ^ ((n + 1) ^ 2 + n) * ePolyF q n)

def alpha_F1F {F : Type*} [Field F] (q : F) (n : ℕ) : F :=
  (-1 : F) ^ n * q ^ (n ^ 2 + n) * ((1 + q ^ (2 * n + 1)) / (1 + q)) * ePolyF q n

def andrewsBF {F : Type*} [Field F] (a b q : F) (n : ℕ) : F :=
  (-1 : F) ^ n * qPochF b q n * q ^ (-(n.choose 2 : ℤ)) * a ^ (-(n : ℤ)) /
    (qPochF q q n * qPochF (b * q) q n)

def andrewsAF {F : Type*} [Field F] (a b q : F) : ℕ → F
  | 0 => 1
  | n + 1 =>
    ((-1 : F) ^ (n + 1) * qPochF (a * q) q n * (1 - a * q ^ (2 * (n + 1))) *
      q ^ ((n + 1).choose 2) / qPochF (b * q) q (n + 1)) *
      ∑ j ∈ Finset.range (n + 2),
        qPochF b q j * q ^ ((j : ℤ) * (1 - (n + 1 : ℤ))) * a ^ (-(j : ℤ)) / qPochF q q j

def andrewsA'F {F : Type*} [Field F] (a b q : F) (n : ℕ) : F :=
  a ^ n * q ^ (n ^ 2) * andrewsAF a b q n

def andrewsB'F {F : Type*} [Field F] (b q : F) (n : ℕ) : F :=
  1 / qPochF (b * q) q n

@[simp] lemma map_TpolyF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (TpolyF q n) = MockTheta.SeventhOrder.Tpoly (φ q) n := by
  simp [TpolyF, MockTheta.SeventhOrder.Tpoly, map_sum, map_pow]

@[simp] lemma map_Tpoly'F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (Tpoly'F q n) = MockTheta.SeventhOrder.Tpoly' (φ q) n := by
  simp [Tpoly'F, MockTheta.SeventhOrder.Tpoly', map_sum, map_pow]

@[simp] lemma map_alpha0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (r : ℕ) :
    φ (alpha0F q r) = MockTheta.SeventhOrder.alpha0 (φ q) r := by
  simp [alpha0F, MockTheta.SeventhOrder.alpha0]

@[simp] lemma map_alpha1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (r : ℕ) :
    φ (alpha1F q r) = MockTheta.SeventhOrder.alpha1 (φ q) r := by
  simp [alpha1F, MockTheta.SeventhOrder.alpha1]

@[simp] lemma map_alpha2F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (r : ℕ) :
    φ (alpha2F q r) = MockTheta.SeventhOrder.alpha2 (φ q) r := by
  cases r <;> simp [alpha2F, MockTheta.SeventhOrder.alpha2]

@[simp] lemma map_S0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (S0F q n) = Seventh.S0 (φ q) n := by
  simp [S0F, Seventh.S0, map_sum]

@[simp] lemma map_S1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (S1F q n) = Seventh.S1 (φ q) n := by
  simp [S1F, Seventh.S1, map_sum]

@[simp] lemma map_S2F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (S2F q n) = Seventh.S2 (φ q) n := by
  simp [S2F, Seventh.S2, map_sum]

@[simp] lemma map_tTermF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n j : ℕ) :
    φ (tTermF q n j) = Seventh.tTerm (φ q) n j := by
  unfold tTermF Seventh.tTerm; split_ifs <;> simp

@[simp] lemma map_UpolyF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (UpolyF q n) = Seventh.Upoly (φ q) n := by
  cases n <;> simp [UpolyF, Seventh.Upoly, map_sum]

@[simp] lemma map_sTermF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n j : ℕ) :
    φ (sTermF q n j) = Seventh.sTerm (φ q) n j := by
  simp [sTermF, Seventh.sTerm]

@[simp] lemma map_VpolyF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (VpolyF q n) = Seventh.Vpoly (φ q) n := by
  cases n <;> simp [VpolyF, Seventh.Vpoly, map_sum]

@[simp] lemma map_andrewsA0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsA0F q n) = Seventh.andrewsA0 (φ q) n := by simp [andrewsA0F, Seventh.andrewsA0]

@[simp] lemma map_andrewsA1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsA1F q n) = Seventh.andrewsA1 (φ q) n := by simp [andrewsA1F, Seventh.andrewsA1]

@[simp] lemma map_andrewsA2F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsA2F q n) = Seventh.andrewsA2 (φ q) n := by simp [andrewsA2F, Seventh.andrewsA2]

@[simp] lemma map_andrewsB0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsB0F q n) = Seventh.andrewsB0 (φ q) n := by simp [andrewsB0F, Seventh.andrewsB0]

@[simp] lemma map_andrewsB1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsB1F q n) = Seventh.andrewsB1 (φ q) n := by
  cases n <;> simp [andrewsB1F, Seventh.andrewsB1]

@[simp] lemma map_andrewsB2F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (andrewsB2F q n) = Seventh.andrewsB2 (φ q) n := by simp [andrewsB2F, Seventh.andrewsB2]

@[simp] lemma map_cPolyF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (cPolyF q n) = Fifth.cPoly (φ q) n := by
  simp [cPolyF, Fifth.cPoly, map_sum, map_zpow₀]

@[simp] lemma map_ePolyF {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (ePolyF q n) = Fifth.ePoly (φ q) n := by
  simp [ePolyF, Fifth.ePoly, map_sum]

@[simp] lemma map_alpha_f0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (alpha_f0F q n) = Fifth.alpha_f0 (φ q) n := by
  cases n <;> simp [alpha_f0F, Fifth.alpha_f0]

@[simp] lemma map_alpha_f1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (alpha_f1F q n) = Fifth.alpha_f1 (φ q) n := by simp [alpha_f1F, Fifth.alpha_f1]

@[simp] lemma map_alpha_F0F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (alpha_F0F q n) = Fifth.alpha_F0 (φ q) n := by
  cases n <;> simp [alpha_F0F, Fifth.alpha_F0]

@[simp] lemma map_alpha_F1F {F : Type*} [Field F] (φ : F →+* ℂ) (q : F) (n : ℕ) :
    φ (alpha_F1F q n) = Fifth.alpha_F1 (φ q) n := by simp [alpha_F1F, Fifth.alpha_F1]

@[simp] lemma map_andrewsBF {F : Type*} [Field F] (φ : F →+* ℂ) (a b q : F) (n : ℕ) :
    φ (andrewsBF a b q n) = Andrews86.andrewsB (φ a) (φ b) (φ q) n := by
  simp [andrewsBF, Andrews86.andrewsB]

@[simp] lemma map_andrewsAF {F : Type*} [Field F] (φ : F →+* ℂ) (a b q : F) (n : ℕ) :
    φ (andrewsAF a b q n) = Andrews86.andrewsA (φ a) (φ b) (φ q) n := by
  cases n <;> simp [andrewsAF, Andrews86.andrewsA, map_sum, map_zpow₀]

@[simp] lemma map_andrewsA'F {F : Type*} [Field F] (φ : F →+* ℂ) (a b q : F) (n : ℕ) :
    φ (andrewsA'F a b q n) = Andrews86.andrewsA' (φ a) (φ b) (φ q) n := by
  simp [andrewsA'F, Andrews86.andrewsA']

@[simp] lemma map_andrewsB'F {F : Type*} [Field F] (φ : F →+* ℂ) (b q : F) (n : ℕ) :
    φ (andrewsB'F b q n) = Andrews86.andrewsB' (φ b) (φ q) n := by
  simp [andrewsB'F, Andrews86.andrewsB']

/-- **Row 8.9.2 (formal `RatFunc ℚ` seventh-order Bailey pairs `(BP_0)`, `(BP_1)`, `(BP_2)`).** -/
theorem baileyPair_F0_F1_F2_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    ((∀ n : ℕ, S0F q n = qPochF q q n) ∧
      BaileyPairBaseF 1 q (alpha0F q) (fun n ↦ qPochF q q n / qPochF q q (2 * n))) ∧
    ((∀ n : ℕ, S1F q n = qPochF q q n * (1 - q ^ (2 * n + 2))) ∧
      BaileyPairBaseF (q ^ 2) q (fun n ↦ alpha1F q n / ((1 - q) * (1 - q ^ 2)))
        (fun n ↦ qPochF q q n / qPochF q q (2 * n + 1))) ∧
    ((∀ n : ℕ, S2F q n = qPochF q q n) ∧
      BaileyPairBaseF q q (fun n ↦ alpha2F q n / (1 - q))
        (fun n ↦ qPochF q q n / qPochF q q (2 * n + 1))) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have h0 := MockTheta.SeventhOrder.baileyPair_F0 hqnorm1
  have h1 := MockTheta.SeventhOrder.baileyPair_F1 hqnorm1
  have h2 := MockTheta.SeventhOrder.baileyPair_F2 hqnorm1
  refine ⟨⟨fun n ↦ hinj (by simpa [q, hX, Seventh.S0] using h0.1 n), ?_⟩,
    ⟨fun n ↦ hinj (by simpa [q, hX, Seventh.S1] using h1.1 n), ?_⟩,
    ⟨fun n ↦ hinj (by simpa [q, hX, Seventh.S2] using h2.1 n), ?_⟩⟩
  · rw [map_BaileyPairBaseF_iff emb, map_one, show emb q = (q₀ : ℂ) from hX]
    convert h0.2 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, map_pow, show emb q = (q₀ : ℂ) from hX]
    convert h1.2 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, show emb q = (q₀ : ℂ) from hX]
    convert h2.2 using 1 <;> funext n <;> simp [q, hX]

/-- **Row 8.9.3 (formal `RatFunc ℚ` recurrence characterizations of `(BP_0)`, `(BP_2)`, `(BP_1)`).** -/
theorem BP0_iff_recurrence_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    ((∀ n, S0F q n = qPochF q q n) ↔
      S0F q 0 = 1 ∧ ∀ n, S0F q (n + 1) = (1 - q ^ (n + 1)) * S0F q n) ∧
    ((∀ n, S2F q n = qPochF q q n) ↔
      S2F q 0 = 1 ∧ ∀ n, S2F q (n + 1) = (1 - q ^ (n + 1)) * S2F q n) ∧
    ((∀ n, S1F q n = qPochF q q n * (1 - q ^ (2 * n + 2))) ↔
      S1F q 0 = 1 - q ^ 2 ∧
        ∀ n, S1F q (n + 1) =
          (1 - q ^ (n + 1)) * ((1 - q ^ (2 * n + 4)) / (1 - q ^ (2 * n + 2))) * S1F q n) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hbp := BP0_iff_recurrence hqnorm1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hC : ∀ n, Seventh.S0 (q₀ : ℂ) n = qPochhammer (q₀ : ℂ) (q₀ : ℂ) n := fun n ↦ by
        simpa [q, hX] using congrArg emb (h n)
      have hr := hbp.1.mp hC
      exact ⟨hinj (by simpa [q, hX] using hr.1), fun n ↦ hinj (by simpa [q, hX] using hr.2 n)⟩
    · rintro ⟨h0, hs⟩ n
      have hC := hbp.1.mpr ⟨by simpa [q, hX] using congrArg emb h0,
        fun m ↦ by simpa [q, hX] using congrArg emb (hs m)⟩ n
      exact hinj (by simpa [q, hX] using hC)
  · constructor
    · intro h
      have hC : ∀ n, Seventh.S2 (q₀ : ℂ) n = qPochhammer (q₀ : ℂ) (q₀ : ℂ) n := fun n ↦ by
        simpa [q, hX] using congrArg emb (h n)
      have hr := hbp.2.1.mp hC
      exact ⟨hinj (by simpa [q, hX] using hr.1), fun n ↦ hinj (by simpa [q, hX] using hr.2 n)⟩
    · rintro ⟨h0, hs⟩ n
      have hC := hbp.2.1.mpr ⟨by simpa [q, hX] using congrArg emb h0,
        fun m ↦ by simpa [q, hX] using congrArg emb (hs m)⟩ n
      exact hinj (by simpa [q, hX] using hC)
  · constructor
    · intro h
      have hC : ∀ n, Seventh.S1 (q₀ : ℂ) n =
          qPochhammer (q₀ : ℂ) (q₀ : ℂ) n * (1 - (q₀ : ℂ) ^ (2 * n + 2)) := fun n ↦ by
        simpa [q, hX] using congrArg emb (h n)
      have hr := hbp.2.2.mp hC
      exact ⟨hinj (by simpa [q, hX] using hr.1), fun n ↦ hinj (by simpa [q, hX] using hr.2 n)⟩
    · rintro ⟨h0, hs⟩ n
      have hC := hbp.2.2.mpr ⟨by simpa [q, hX] using congrArg emb h0,
        fun m ↦ by simpa [q, hX] using congrArg emb (hs m)⟩ n
      exact hinj (by simpa [q, hX] using hC)

/-- **Row 8.9.6 (formal `RatFunc ℚ` identity for `V_n` in terms of `U_{n-1}`).** -/
theorem V_of_U_ratFunc {n : ℕ} (hn : 1 ≤ n) :
    let q : RatFunc ℚ := RatFunc.X
    VpolyF q n =
      (-1 : RatFunc ℚ) ^ n * 2 * q ^ ((n + 1).choose 2) -
        (1 - q ^ n) * q ^ (2 * n - 2) * UpolyF q (n - 1) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  apply hinj
  simpa [q, hX, map_ofNat] using Seventh.V_of_U hqne hqnorm1 hn

/-- **Row 8.9.7 (formal `RatFunc ℚ` recurrence, closed form, and both parity displays for `U_n`).** -/
theorem U_closed_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    (∀ n ≥ 2, UpolyF q n - q ^ (3 * n - 5) * UpolyF q (n - 2) =
      -((-1 : RatFunc ℚ) ^ n) * 2 * q ^ (n.choose 2)) ∧
    (∀ n ≥ 1, UpolyF q n =
      (-1 : RatFunc ℚ) ^ (n - 1) * q ^ (n.choose 2) * TpolyF q (n - 1)) ∧
    (∀ n ≥ 1, UpolyF q (2 * n) =
      -2 * q ^ (3 * n ^ 2 - 2 * n) *
        ∑ j ∈ Finset.range n, q ^ (-((j ^ 2 + j : ℕ) : ℤ))) ∧
    (∀ n : ℕ, UpolyF q (2 * n + 1) =
      q ^ (3 * n ^ 2 + n) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), q ^ (-(j ^ 2))) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  obtain ⟨h1, h2, h3, h4⟩ := Seventh.U_closed_with_parity hqne hqnorm1
  refine ⟨fun n hn ↦ hinj (by simpa [q, hX, map_ofNat] using h1 n hn),
    fun n hn ↦ hinj (by simpa [q, hX] using h2 n hn),
    fun n hn ↦ hinj (by simpa [q, hX, map_sum, map_zpow₀, map_ofNat] using h3 n hn),
    fun n ↦ hinj (by simpa [q, hX, map_sum, map_zpow₀] using h4 n)⟩

/-- **Row 8.9.8 (formal `RatFunc ℚ` Andrews' Lemma 12).** -/
theorem three_pairs_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    BaileyPairBaseF 1 q (andrewsA0F q) (andrewsB0F q) ∧
    BaileyPairBaseF 1 q (andrewsA1F q) (andrewsB1F q) ∧
    BaileyPairBaseF q q (andrewsA2F q) (andrewsB2F q) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have h3 := Seventh.three_pairs hqne hqnorm1
  refine ⟨?_, ?_, ?_⟩
  · rw [map_BaileyPairBaseF_iff emb, map_one, show emb q = (q₀ : ℂ) from hX]
    convert h3.1 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, map_one, show emb q = (q₀ : ℂ) from hX]
    convert h3.2.1 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, show emb q = (q₀ : ℂ) from hX]
    convert h3.2.2 using 1 <;> funext n <;> simp [q, hX]

/-- **Row 8.9.9 (formal `RatFunc ℚ` identification of `𝒜(i)` with `SeventhOrder`'s `A^{(i)}`).** -/
theorem pairs_of_Andrews_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    (∀ n, andrewsA0F q n = alpha0F q n) ∧
    (∀ n ≥ 1, andrewsA1F q n = alpha1F q (n - 1)) ∧
    (∀ n, andrewsA2F q n = alpha2F q n / (1 - q)) ∧
    (∀ n, S0F q n = qPochF q q n) ∧
    (∀ n, S1F q n = qPochF q q n * (1 - q ^ (2 * n + 2))) ∧
    (∀ n, S2F q n = qPochF q q n) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Seventh.pairs_of_Andrews hqne hqnorm1
  exact ⟨fun n ↦ hinj (by simpa [q, hX] using h1 n),
    fun n hn ↦ hinj (by simpa [q, hX] using h2 n hn),
    fun n ↦ hinj (by simpa [q, hX] using h3 n),
    fun n ↦ hinj (by simpa [q, hX] using h4 n),
    fun n ↦ hinj (by simpa [q, hX] using h5 n),
    fun n ↦ hinj (by simpa [q, hX] using h6 n)⟩

/-- **Row 8.10.2 (formal `RatFunc ℚ` fifth-order Bailey pairs).** -/
theorem four_pairs_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_f0F q r * gaussBinomF (2 * n) (n - r) q =
        qPochF q q (2 * n) / qPochF (-q) q n) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_f1F q r * gaussBinomF (2 * n + 1) (n - r) q =
        qPochF q q (2 * n + 1) / ((1 - q) * qPochF (-q) q n)) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_F0F q r * gaussBinomF (2 * n) (n - r) (q ^ 2) =
        qPochF (q ^ 2) (q ^ 2) (2 * n) / qPochF q (q ^ 2) n) ∧
    (∀ n : ℕ,
      ∑ r ∈ Finset.range (n + 1), alpha_F1F q r * gaussBinomF (2 * n + 1) (n - r) (q ^ 2) =
        qPochF (q ^ 2) (q ^ 2) (2 * n + 1) / ((1 - q ^ 2) * qPochF (q ^ 3) (q ^ 2) n)) ∧
    BaileyPairBaseF 1 q (alpha_f0F q) (fun n ↦ 1 / qPochF (-q) q n) ∧
    BaileyPairBaseF q q (alpha_f1F q) (fun n ↦ 1 / qPochF (-q) q n) ∧
    BaileyPairBaseF 1 (q ^ 2) (alpha_F0F q) (fun n ↦ 1 / qPochF q (q ^ 2) n) ∧
    BaileyPairBaseF (q ^ 2) (q ^ 2) (alpha_F1F q) (fun n ↦ 1 / qPochF (q ^ 3) (q ^ 2) n) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Fifth.four_pairs hqne hqnorm1
  refine ⟨fun n ↦ hinj (by simpa [q, hX, map_sum] using h1 n),
    fun n ↦ hinj (by simpa [q, hX, map_sum] using h2 n),
    fun n ↦ hinj (by simpa [q, hX, map_sum] using h3 n),
    fun n ↦ hinj (by simpa [q, hX, map_sum] using h4 n), ?_, ?_, ?_, ?_⟩
  · rw [map_BaileyPairBaseF_iff emb, map_one, show emb q = (q₀ : ℂ) from hX]
    convert h5 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, show emb q = (q₀ : ℂ) from hX]
    convert h6 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, map_one, map_pow, show emb q = (q₀ : ℂ) from hX]
    convert h7 using 1 <;> funext n <;> simp [q, hX]
  · rw [map_BaileyPairBaseF_iff emb, map_pow, show emb q = (q₀ : ℂ) from hX]
    convert h8 using 1 <;> funext n <;> simp [q, hX]

/-- **Row 8.10.4 (formal `RatFunc` Andrews' Lemma 1).** -/
theorem pair_one_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b : K} (ha : a ≠ 0) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    BaileyPairBaseF a' q (andrewsAF a' b' q) (andrewsBF a' b' q) := by
  intro q a' b'
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hp := Andrews86.pair_one hqne hqnorm1 haC
    (fun k ↦ hpow a (k + 1) (by omega)) (fun k ↦ hpow b (k + 1) (by omega))
  rw [map_BaileyPairBaseF_iff emb, show emb q = (q₀ : ℂ) from hX, show emb a' = ι a from hC a]
  convert hp using 1 <;> funext n <;> simp [q, a', b', hX, hC]

/-- **Row 8.10.5 (formal `RatFunc` Andrews' Lemma 2).** -/
theorem lemma_two_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b : K} (hb : b ≠ 0) (n : ℕ) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    1 + ∑ j ∈ Finset.Icc 1 n,
        (qPochF (a' * q) q (j - 1) * (1 - a' * q ^ (2 * j)) * qPochF b' q j *
          a' ^ j * q ^ (j ^ 2) * b' ^ (-(j : ℤ))) /
          (qPochF q q j * qPochF (a' * q / b') q j) =
      (qPochF (a' * q) q n / qPochF (a' * q / b') q n) *
        ∑ j ∈ Finset.range (n + 1),
          (qPochF b' q j / qPochF q q j) * (a' * q ^ (n + 1) / b') ^ j := by
  intro q a' b'
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hbC : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  have hden : qPochhammer (ι a * (q₀ : ℂ) / ι b) (q₀ : ℂ) n ≠ 0 := by
    rw [show ι a * (q₀ : ℂ) / ι b = ι (a / b) * (q₀ : ℂ) ^ 1 by rw [map_div₀, pow_one]; ring]
    exact qPoch_mul_pow_ne_zero_of_transc hpow (a / b) (by omega) n
  have h2 := Andrews86.lemma_two hqne hqnorm1 hbC n hden
  apply hinj
  simpa only [q, a', b', map_add, map_one, map_sum, map_mul, map_div₀, map_sub, map_pow,
    map_zpow₀, map_qPochF, hX, hC] using h2

/-- **Row 8.10.6 (formal `RatFunc` Andrews' Theorem 3).** -/
theorem thm_three_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    andrewsAF a' b' q 0 = 1 ∧
      ∀ n ≥ 1,
        andrewsAF a' b' q n =
          ((-1 : RatFunc K) ^ n * qPochF (a' * q) q (n - 1) * qPochF b' q n *
            a' ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) * (1 - a' * q ^ (2 * n))) /
              (qPochF (b' * q) q n * qPochF q q n) +
          ((-1 : RatFunc K) ^ n * q ^ (n.choose 2) * b' ^ (n - 1) *
            qPochF (a' * q / b') q (n - 1) * (1 - a' * q ^ (2 * n)) /
              qPochF (b' * q) q n) *
            (1 + ∑ j ∈ Finset.Icc 1 (n - 1),
              (qPochF (a' * q) q (j - 1) * (1 - a' * q ^ (2 * j)) * qPochF b' q j *
                a' ^ (-(j : ℤ)) * q ^ (-((j ^ 2 : ℕ) : ℤ)) * b' ^ (-(j : ℤ))) /
                  (qPochF q q j * qPochF (a' * q / b') q j)) := by
  intro q a' b'
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have hbC : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  have hab : ∀ k : ℕ, (ι a * (q₀ : ℂ) / ι b) * (q₀ : ℂ) ^ k ≠ 1 := fun k ↦ by
    rw [show ι a * (q₀ : ℂ) / ι b * (q₀ : ℂ) ^ k = ι (a / b) * (q₀ : ℂ) ^ (k + 1) by
      rw [map_div₀, pow_succ']; ring]
    exact hpow (a / b) (k + 1) (by omega)
  have h3 := Andrews86.thm_three hqne hqnorm1 haC
    (fun k ↦ hpow a (k + 1) (by omega)) hbC (fun k ↦ hpow b (k + 1) (by omega)) hab
  refine ⟨rfl, fun n hn ↦ hinj ?_⟩
  simpa only [q, a', b', map_add, map_one, map_sum, map_mul, map_div₀, map_sub, map_neg, map_pow,
    map_zpow₀, map_qPochF, map_andrewsAF, hX, hC] using h3.2 n hn

/-- **Row 8.10.7 (formal `RatFunc` Andrews' Theorem 4, including `b = 0`).** -/
theorem thm_four_ratFunc {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ)
    {a b : K} (ha : a ≠ 0) :
    let q : RatFunc K := RatFunc.X
    let a' : RatFunc K := RatFunc.C a
    let b' : RatFunc K := RatFunc.C b
    BaileyPairBaseF a' q (andrewsA'F a' b' q) (andrewsB'F b' q) := by
  intro q a' b'
  obtain ⟨q₀, emb, hq₀0, hq₀1, _, hX, hC, hpow, _⟩ := exists_ratFunc_emb_Ioo ι
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have haC : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  have h4 := Andrews86.thm_four hqne hqnorm1 haC
    (fun k ↦ hpow a (k + 1) (by omega)) (fun k ↦ hpow b (k + 1) (by omega))
  rw [map_BaileyPairBaseF_iff emb, show emb q = (q₀ : ℂ) from hX, show emb a' = ι a from hC a]
  convert h4 using 1 <;> funext n <;> simp [q, a', b', hX, hC]

/-- **Row 8.10.8 (formal `RatFunc ℚ` specializations of `A'_n(a, b; Q)`).** -/
theorem four_pairs_of_Andrews_ratFunc (n : ℕ) :
    let q : RatFunc ℚ := RatFunc.X
    alpha_f0F q n = andrewsA'F 1 (-1) q n ∧
    alpha_f1F q n = andrewsA'F q (-1) q n ∧
    alpha_F0F q n = andrewsA'F 1 q⁻¹ (q ^ 2) n ∧
    alpha_F1F q n = andrewsA'F (q ^ 2) q (q ^ 2) n := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  obtain ⟨h1, h2, h3, h4⟩ := Fifth.four_pairs_of_Andrews hqne hqnorm1 n
  exact ⟨hinj (by simpa [q, hX] using h1),
    hinj (by simpa [q, hX] using h2),
    hinj (by simpa [q, hX] using h3),
    hinj (by simpa [q, hX] using h4)⟩

/-- **Row 8.11.5 (formal `RatFunc ℚ` polynomiality of `A'_n(1, 0; X)` and `A'_n(X, 0; X)`).**
Replaces evaluation-away-from-zeros by exact formal equality in `RatFunc ℚ` with an integer
polynomial `P : Polynomial ℤ` of lowest degree `C(n + 1, 2)`. -/
theorem A1_reduced_ratFunc (n : ℕ) :
    let q : RatFunc ℚ := RatFunc.X
    (∃ P : Polynomial ℤ,
      andrewsA'F 1 0 q n = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0) ∧
    (∃ P : Polynomial ℤ,
      andrewsA'F q 0 q n = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) ∧
      (∀ k < (n + 1).choose 2, P.coeff k = 0) ∧
      P.coeff ((n + 1).choose 2) ≠ 0) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqnorm0 : 0 < ‖(q₀ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀0
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hqn : qPochhammer (q₀ : ℂ) (q₀ : ℂ) n ≠ 0 := qPochhammer_self_ne_zero hqnorm1 n
  have hred := Fifth.A1_reduced hqnorm0 hqnorm1
  have hemb_intPoly : ∀ P : Polynomial ℤ,
      emb (algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ))) =
        Polynomial.aeval (q₀ : ℂ) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial k a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, RatFunc.algebraMap_X, hX, Polynomial.aeval_X, eq_intCast,
        map_intCast]
  obtain ⟨P₁, hP₁_ev, hP₁_lo, hP₁_nz⟩ := hred.1 n
  obtain ⟨P₂, hP₂_ev, hP₂_lo, hP₂_nz⟩ := hred.2.1 n
  refine ⟨⟨P₁, hinj ?_, hP₁_lo, hP₁_nz⟩, ⟨P₂, hinj ?_, hP₂_lo, hP₂_nz⟩⟩
  · rw [hemb_intPoly, ← hP₁_ev (q₀ : ℂ) hqn]; simp [q, hX]
  · rw [hemb_intPoly, ← hP₂_ev (q₀ : ℂ) hqn]; simp [q, hX]

/-- **Row 8.11.6 (formal `RatFunc ℚ` Hecke evaluations of `A_n(1, 0, X)` and `A_n(X, 0, X)`).** -/
theorem hecke_A_b0_ratFunc :
    let q : RatFunc ℚ := RatFunc.X
    (∀ n ≥ 1,
      andrewsAF 1 0 q n =
        (-1 : RatFunc ℚ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (1 + q ^ n) -
          q ^ (n ^ 2 - n) * (1 - q ^ (2 * n)) *
            ∑ j ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (-1 : RatFunc ℚ) ^ j * q ^ Fifth.hExp j) ∧
    (∀ n : ℕ,
      andrewsAF q 0 q n =
        q ^ (n ^ 2) * ((1 - q ^ (2 * n + 1)) / (1 - q)) *
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : RatFunc ℚ) ^ j * q ^ Fifth.hExp j) := by
  intro q
  obtain ⟨q₀, emb, hq₀0, hq₀1, hinj, hX, _, _, _⟩ := exists_ratFunc_emb_Ioo (Rat.castHom ℂ)
  have hqne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀0.ne'
  have hqnorm1 : ‖(q₀ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq₀0.le]; exact hq₀1
  have hb0 := Fifth.hecke_A_b0 hqne hqnorm1
  refine ⟨fun n hn ↦ hinj ?_, fun n ↦ hinj ?_⟩
  · simpa only [q, map_sub, map_add, map_mul, map_sum, map_neg, map_one, map_zero, map_pow,
      map_zpow₀, map_andrewsAF, hX] using hb0.1 n hn
  · simpa only [q, map_sub, map_mul, map_div₀, map_sum, map_neg, map_one, map_zero, map_pow,
      map_zpow₀, map_andrewsAF, hX] using hb0.2 n

end MockTheta.BaileyChain.Formal
