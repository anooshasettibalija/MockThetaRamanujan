import MockTheta.ThirdOrder.MockUnnormalised
import MockTheta.ThirdOrder.EtaNotMock
import MockTheta.SeventeenFunctions.R2DilatedTwenty
import MockTheta.BaileyChain.Hypergeom
import MockTheta.HarmonicMaass.R3FiniteSums

/-!
# Finite-sum versions of Ramanujan's conditions (R2) and (R3)

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.1 Ramanujan's definition and the seven functions (Definition `p2:def:mock`);
compared with Definition `p6:def:R123` of Chapter 7 (l. 16147–16187).

Finite-sum versions of Ramanujan's conditions `(R2)` and `(R3)` and the mock theta predicate
`IsMockThetaFiniteSums`. In `MockTheta.ThirdOrder.MockDef`,
`MockTheta.ThirdOrder.MockFull` and `MockTheta.ThirdOrder.MockUnnormalised`, `(R2)` uses a single
weakly holomorphic cutter of a single half-integer weight, so the predicate is not closed under adding
a weakly holomorphic modular form of a different weight (specifically `M(q) + 1/(q; q)_∞`, proved in
`MockTheta.HarmonicMaass.EtaPlusMock` and `MockTheta.HarmonicMaass.EtaPlusMockUnnormalised`).
`MockTheta.HarmonicMaass.R3FiniteSums` establishes `(R3)` against finite sums `∑ e(cᵢ τ) gᵢ(τ)` of
weakly holomorphic forms of arbitrary real weights on finite-index subgroups with arbitrary unitary
multipliers; this file states `(R2)` and a headline predicate with the same kind of finite sums (in
`(R2)` the exponents are rational).

## Main declarations
* `MockTheta.ThirdOrder.R2FiniteSums`, `MockTheta.ThirdOrder.R3FiniteSums`, `MockTheta.ThirdOrder.IsMockThetaFiniteSums` —
  unnormalised finite-sum predicates for a function `F : ℂ → ℂ` on the open unit disc.
* `MockTheta.ThirdOrder.R2FiniteSumsUHP`, `MockTheta.ThirdOrder.RamanujanConditionsFiniteSums` — upper half-plane /
  normalised counterparts.
* `MockTheta.ThirdOrder.R2_finite_sums_for_seventeen`, `MockTheta.ThirdOrder.R2_finite_sums_dilated`,
  `MockTheta.ThirdOrder.seventeen_dilated_ramanujanConditionsFiniteSums`,
  `MockTheta.ThirdOrder.seventeen_isMockThetaFiniteSums` — all seventeen of Ramanujan's functions satisfy the
  finite-sum conditions (unnormalised and dilated).
* `MockTheta.ThirdOrder.not_isMockThetaFiniteSums_inv_qPochhammerInf` — the pure modular form `1/(q; q)_∞`
  still fails `IsMockThetaFiniteSums` (via `(R3)` with `n = 1`).
* `MockTheta.ThirdOrder.R2FiniteSums.add_whf`, `MockTheta.ThirdOrder.R2FiniteSums.add`,
  `MockTheta.ThirdOrder.R3FiniteSums.add_whf`, `MockTheta.ThirdOrder.R2FiniteSums_add_inv_qPochhammerInf`,
  `MockTheta.ThirdOrder.R3FiniteSums_add_inv_qPochhammerInf` — finite-sum `(R2)` and `(R3)` are closed under
  adding `e(βτ) h(τ)` for a weakly holomorphic form `h` of any real weight (`β ∈ ℚ` for `(R2)`).
* `MockTheta.ThirdOrder.seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums` — the full predicate holds
  for `M(q) + 1/(q; q)_∞` for each of the seventeen `M`.

## Numbered statements
None; this file adds an extension that is not a row of `docs/STATEMENTS.md`.

This is an extension, not the TeX reading: its `(R2)` is weaker and its `(R3)` stronger than in
Definition 7.2.5 (l. 16147–16187), whose class of cutters excludes non-congruence subgroups (l. 16167).
Closure of the full predicate `IsMockThetaFiniteSums` under addition in general is not proved.
-/

open Complex Filter Topology Set
open scoped UpperHalfPlane MatrixGroups
open MockTheta.FifthOrderVector.Theta (ee thetaZero)
open MockTheta.SeventeenFunctions
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

namespace MockTheta.ThirdOrder

open private weaklyHolomorphicCutter_to_part8 from MockTheta.SeventeenFunctions.R2Cutter

/-! ### Finite-sum definitions -/

/-- Finite-sum `(R2)` for `F : ℂ → ℂ`: at every rational `r ∈ [0, 1)` there is a finite family of
weakly holomorphic modular forms `gᵢ` of arbitrary real weights `lam i` on finite-index subgroups
`Γ' i` with unitary multipliers `vg i`, together with rational exponents `αᵢ`, such that
`F(e(τ_t)) - ∑ e(αᵢ τ_t) gᵢ(τ_t)` has a finite radial limit as `t → 0⁺`. Note that
`HarmonicMaass.WeaklyHolomorphicForm` includes `(Γ' i).FiniteIndex`. -/
def R2FiniteSums (F : ℂ → ℂ) : Prop :=
  ∀ r : ℚ, 0 ≤ r → r < 1 →
    ∃ (n : ℕ) (lam : Fin n → ℝ) (Γ' : Fin n → Subgroup SL(2, ℤ))
      (vg : Fin n → SL(2, ℤ) → ℂ) (g : Fin n → ℂ → ℂ) (α : Fin n → ℚ) (L : ℂ),
      (∀ i, HarmonicMaass.WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        F (ee (radialTau r ht : ℂ)) -
          ∑ i, ee ((α i : ℂ) * (radialTau r ht : ℂ)) * g i (radialTau r ht : ℂ)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Finite-sum `(R3)` for `F : ℂ → ℂ`: no finite family of weakly holomorphic forms `gᵢ` of
arbitrary real weights on finite-index subgroups with unitary multipliers and real exponents `cᵢ`
makes `F(e(τ)) - ∑ e(cᵢ τ) gᵢ(τ)` radially bounded at every rational `r ∈ [0, 1)`. Matches
`HarmonicMaass.R3_finite_sums_not_bounded`. -/
def R3FiniteSums (F : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ) (Γ' : Fin n → Subgroup SL(2, ℤ))
    (vg : Fin n → SL(2, ℤ) → ℂ) (g : Fin n → ℂ → ℂ) (c : Fin n → ℝ),
    (∀ i, HarmonicMaass.WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) →
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 →
      HarmonicMaass.RadiallyBoundedAt (fun τ ↦ F (ee τ) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r

/-- Headline mock theta predicate with finite-sum `(R2)` and `(R3)` for `F(q)` itself: Eulerian on
the open unit disc, holomorphic on `‖q‖ < 1`, infinitely many roots of unity as exponential
singularities `(R1)`, finite-sum `(R2)`, and finite-sum `(R3)`. -/
def IsMockThetaFiniteSums (F : ℂ → ℂ) : Prop :=
  IsEulerian F ∧
  DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1} ∧
  Set.Infinite {r : ℚ | 0 ≤ r ∧ r < 1 ∧ IsExponentialSingularity F (ee (r : ℂ))} ∧
  R2FiniteSums F ∧
  R3FiniteSums F

/-- Finite-sum `(R2)` for a function `H : ℍ → ℂ` on the upper half-plane (used for dilated
normalisations `normalisedH M γ δ cM`). -/
def R2FiniteSumsUHP (H : ℍ → ℂ) : Prop :=
  ∀ r : ℚ, 0 ≤ r → r < 1 →
    ∃ (n : ℕ) (lam : Fin n → ℝ) (Γ' : Fin n → Subgroup SL(2, ℤ))
      (vg : Fin n → SL(2, ℤ) → ℂ) (g : Fin n → ℂ → ℂ) (α : Fin n → ℚ) (L : ℂ),
      (∀ i, HarmonicMaass.WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        H (radialTau r ht) -
          ∑ i, ee ((α i : ℂ) * (radialTau r ht : ℂ)) * g i (radialTau r ht : ℂ)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Ramanujan's three conditions `(R1)`–`(R3)` in a normalisation `(γ, δ, cM)` with finite-sum
cutters of arbitrary real weights in both `(R2)` and `(R3)`. -/
structure RamanujanConditionsFiniteSums (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (cM : ℂ) : Prop where
  R1 : Set.Infinite {r : ℚ | 0 ≤ r ∧ r < 1 ∧
    IsExponentialSingularityUHP (normalisedH M γ δ cM) r}
  R2 : R2FiniteSumsUHP (normalisedH M γ δ cM)
  R3 : ∀ (n : ℕ) (lam : Fin n → ℝ) (Γ' : Fin n → Subgroup SL(2, ℤ))
    (vg : Fin n → SL(2, ℤ) → ℂ) (g : Fin n → ℂ → ℂ) (c : Fin n → ℝ),
    (∀ i, HarmonicMaass.WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) →
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 →
      HarmonicMaass.RadiallyBoundedAt
        (fun τ ↦ ee ((γ : ℂ) * τ) * (M (ee ((δ : ℂ) * τ)) - cM) -
          ∑ i, ee ((c i : ℂ) * τ) * g i τ) r

/-! ### Private helpers -/

private lemma mfs_norm_ee_uhp (τ : ℍ) : ‖ee (τ : ℂ)‖ < 1 := by
  unfold ee
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have h : 0 < (τ : ℂ).im := τ.im_pos
  have e : (2 * Real.pi * I * (τ : ℂ)).re = -(2 * Real.pi * (τ : ℂ).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  have : 0 < 2 * Real.pi * (τ : ℂ).im := by positivity
  linarith

private lemma mfs_eta_eq (z : ℂ) :
    LerchSums.eta z = ee (z / 24) * qPochhammerInf (ee z) (ee z) := by
  unfold LerchSums.eta qPochhammerInf ee
  have h1 : 2 * (Real.pi : ℂ) * I * z / 24 = 2 * Real.pi * I * (z / 24) := by ring
  have h2 : ∏' n : ℕ, (1 - cexp (2 * Real.pi * I * z) ^ (n + 1)) =
      ∏' n : ℕ, (1 - cexp (2 * Real.pi * I * z) * cexp (2 * Real.pi * I * z) ^ n) :=
    tprod_congr fun n ↦ by rw [pow_succ']
  rw [h1, h2]

private lemma mfs_inv_qPoch_eq_eta (z : ℂ) :
    ee (((1 / 24 : ℝ) : ℂ) * z) * (LerchSums.eta z)⁻¹ = (qPochhammerInf (ee z) (ee z))⁻¹ := by
  rw [mfs_eta_eq, mul_inv]
  have hne : ee (z / 24) ≠ 0 := Complex.exp_ne_zero _
  have e : ee (((1 / 24 : ℝ) : ℂ) * z) = ee (z / 24) := by
    congr 1; push_cast; ring
  rw [e, mul_inv_cancel_left₀ hne]

private lemma mfs_eta_inv_whf :
    ∃ (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ),
      HarmonicMaass.WeaklyHolomorphicForm (((-1 : ℤ) : ℝ) / 2) Γ' vg
        (fun z : ℂ ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0) :=
  weaklyHolomorphicCutter_to_part8 eta_inv_cutter

private lemma mfs_whf_neg {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ} {g : ℂ → ℂ}
    (hg : HarmonicMaass.WeaklyHolomorphicForm lam Γ' vg g) :
    HarmonicMaass.WeaklyHolomorphicForm lam Γ' vg (fun z ↦ -g z) := by
  obtain ⟨hfin, hdiff, hwt, hcusp⟩ := hg
  have hslash : ∀ (A : SL(2, ℤ)) (τ : ℂ),
      HarmonicMaass.slashR lam (fun z ↦ -g z) A τ = -HarmonicMaass.slashR lam g A τ := fun A τ ↦ by
    unfold HarmonicMaass.slashR; ring
  refine ⟨hfin, hdiff.neg, fun γ hγ ↦ ⟨(hwt γ hγ).1, fun τ hτ ↦ ?_⟩, fun A ↦ ?_⟩
  · rw [hslash, (hwt γ hγ).2 τ hτ]; ring
  · obtain ⟨h, θ, hh, hqp, hset⟩ := hcusp A
    refine ⟨h, θ, hh, fun τ hτ ↦ ?_, ?_⟩
    · rw [hslash, hslash, hqp τ hτ]; ring
    · refine hset.subset fun n ⟨hneg, hne⟩ ↦ ⟨hneg, fun h0 ↦ hne ?_⟩
      unfold HarmonicMaass.qperCoeff at h0 ⊢
      have hint : (∫ u in (0 : ℝ)..h, HarmonicMaass.slashR lam (fun z ↦ -g z) A
            ((u : ℂ) + (1 : ℝ) * I) * ee (-((((((n : ℝ) + θ) / h : ℝ) : ℂ)) * (u : ℂ)))) =
          -(∫ u in (0 : ℝ)..h, HarmonicMaass.slashR lam g A
            ((u : ℂ) + (1 : ℝ) * I) * ee (-((((((n : ℝ) + θ) / h : ℝ) : ℂ)) * (u : ℂ)))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [hslash]; ring
      rw [hint, mul_neg, h0, neg_zero]

private lemma mfs_ee_natMul (L : ℕ) (τ : ℂ) : ee ((L : ℂ) * τ) = ee τ ^ L := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1; ring

private lemma mfs_expSing_of_part8 {F : ℂ → ℂ} {r : ℚ}
    (h : HarmonicMaass.HasExpSingAt (fun τ ↦ F (ee τ)) r) :
    IsExponentialSingularity F (ee (r : ℂ)) := by
  obtain ⟨η, t₀, hη, ht₀, hbd⟩ := h
  have hπ : 0 < Real.pi := Real.pi_pos
  refine ⟨2 * Real.pi * η, 2 * Real.pi * t₀, by positivity, by positivity, fun t ht htt ↦ ?_⟩
  have hu0 : 0 < t / (2 * Real.pi) := div_pos ht (by positivity)
  have hut₀ : t / (2 * Real.pi) < t₀ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h1 := hbd (t / (2 * Real.pi)) hu0 hut₀
  have hexp : 2 * Real.pi * η / t = η / (t / (2 * Real.pi)) := by
    field_simp [ht.ne', Real.pi_ne_zero]
  have hee : ee (((r : ℝ) : ℂ) + ((t / (2 * Real.pi) : ℝ) : ℂ) * I) =
      ee (r : ℂ) * cexp (-(t : ℂ)) := by
    unfold ee
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπC]
    ring_nf
    simp [I_sq]
    ring
  rw [hexp, ← hee]
  exact h1

private lemma mfs_inv_qPoch_isEulerian : IsEulerian (fun q ↦ (qPochhammerInf q q)⁻¹) := by
  let fac : EulerianFactor := ⟨1, ⟨1, one_pos, pow_one 1⟩, 1, 1, one_pos, 0⟩
  let T : EulerianTerm :=
    { α_num := 0
      β_num := 2
      γ_num := 0
      he_nat := fun n ↦ ⟨n, by push_cast; ring⟩
      he_grow := Or.inr (by norm_num)
      num := []
      den := [fac]
      hden_inv := by
        intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        simp [fac] }
  have hexp : ∀ n : ℕ, T.expNat n = n := fun n ↦ by
    have hspec := Classical.choose_spec (T.he_nat n)
    change (((0 : ℕ) : ℚ) / 2 * (n : ℚ) ^ 2 + ((2 : ℤ) : ℚ) / 2 * (n : ℚ) +
      ((0 : ℤ) : ℚ) / 2 = (T.expNat n : ℚ)) at hspec
    have hq : (n : ℚ) = (T.expNat n : ℚ) := by linarith
    exact_mod_cast hq.symm
  refine ⟨[T], fun q hq ↦ ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold EulerianTerm.eval
  simp only [hexp, T, fac, List.map_nil, List.prod_nil, mul_one, List.map_cons, List.prod_cons,
    one_mul, pow_one, add_zero]
  have h := BaileyChain.euler_one hq hq
  rw [one_div] at h
  exact h.symm

private lemma mfs_inv_qPoch_diff :
    DifferentiableOn ℂ (fun q ↦ (qPochhammerInf q q)⁻¹) {q : ℂ | ‖q‖ < 1} := by
  have hball : {q : ℂ | ‖q‖ < 1} = Metric.ball (0 : ℂ) 1 := by ext q; simp
  rw [hball]
  have h : DifferentiableOn ℂ (fun q ↦ qPochhammerInf q q) (Metric.ball (0 : ℂ) 1) := by
    refine ModularForm.differentiableOn_tprod_one_sub_pow.congr fun q _ ↦ ?_
    exact tprod_congr fun n ↦ by rw [pow_succ']
  exact h.inv fun q hq ↦ BaileyChain.qPochhammerInf_self_ne_zero (by simpa using hq)

/-! ### Finite-sum `(R2)` and `IsMockThetaFiniteSums` for Ramanujan's seventeen functions -/

/-- Finite-sum `(R2)` for each of Ramanujan's seventeen functions `M(q)`, obtained by embedding
the weight-`1/2` cutter from `SeventeenFunctions.R2_explicit` as a length-1 finite sum in
`HarmonicMaass.WeaklyHolomorphicForm`. -/
theorem R2_finite_sums_for_seventeen (M : SeventeenFn) : R2FiniteSums M.series := by
  intro r _ _
  obtain ⟨Lζ, -, -, N, hN, p, -, -, hcut, -, -, h3⟩ := R2_explicit (TwentyFn.ofSeventeen M) r
  obtain ⟨Γ', vg, hwhf⟩ := weaklyHolomorphicCutter_to_part8 hcut
  have hγ : (TwentyFn.ofSeventeen M).gammaExp = M.gammaExp := by cases M <;> rfl
  refine ⟨1, fun _ ↦ ((1 : ℤ) : ℝ) / 2, fun _ ↦ Γ', fun _ ↦ vg,
    fun _ z ↦ if hz : 0 < z.im then (thetaZero (⟨z, hz⟩ : ℍ) * p.eval (R2.jN N hN ⟨z, hz⟩)) else 0,
    fun _ ↦ -M.gammaExp, ee (-(M.gammaExp : ℂ) * (r : ℂ)) * (-Lζ) +
      (TwentyFn.ofSeventeen M).constShift, fun _ ↦ hwhf, ?_⟩
  rw [← hγ]
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [dite_eq_left ht, dite_eq_left ht, Fin.sum_univ_one]
  have him : 0 < ((radialTau r ht : ℍ) : ℂ).im := (radialTau r ht).im_pos
  rw [dite_eq_left him, TwentyFn.series_ofSeventeen M (mfs_norm_ee_uhp _), hγ]
  push_cast
  rfl

/-- Finite-sum `(R2)` for the dilated normalised form `h_{M,L}(τ) = q^{Lγ}(M(q^L) - c_M)` for
every `L > 0` (using `SeventeenFunctions.all_seventeen_R2`; no divisibility hypothesis `M.levelK ∣ L` is
required for `(R2)` alone). -/
theorem R2_finite_sums_dilated (M : SeventeenFn) {L : ℕ} (hL : 0 < L) :
    R2FiniteSumsUHP (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) := by
  intro r hr0 hr1
  obtain ⟨θζL, LL, hcut, hlim⟩ := (all_seventeen_R2 M r hr0 hr1).2 L hL
  obtain ⟨Γ', vg, hwhf⟩ := weaklyHolomorphicCutter_to_part8 hcut
  refine ⟨1, fun _ ↦ ((1 : ℤ) : ℝ) / 2, fun _ ↦ Γ', fun _ ↦ vg,
    fun _ z ↦ if hz : 0 < z.im then θζL ⟨z, hz⟩ else 0, fun _ ↦ 0, LL, fun _ ↦ hwhf, ?_⟩
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [dite_eq_left ht, dite_eq_left ht, Fin.sum_univ_one]
  have him : 0 < ((radialTau r ht : ℍ) : ℂ).im := (radialTau r ht).im_pos
  rw [dite_eq_left him]
  have h0 : ee (((0 : ℚ) : ℂ) * (radialTau r ht : ℂ)) = 1 := by simp [ee]
  rw [h0, one_mul]

/-- Full finite-sum Ramanujan conditions `(R1)`–`(R3)` for the dilated normalised form
`h_{M,L}(τ) = q^{Lγ}(M(q^L) - c_M)` whenever `0 < L` and `M.levelK ∣ L`. -/
theorem seventeen_dilated_ramanujanConditionsFiniteSums (M : SeventeenFn) {L : ℕ}
    (hL : 0 < L) (hKL : M.levelK ∣ L) :
    RamanujanConditionsFiniteSums M.series ((L : ℚ) * M.gammaExp) L M.constShift := by
  obtain ⟨-, -, -, -, hdil⟩ := seventeen_series_are_RamanujanMock M
  refine ⟨(hdil hL hKL).1.R1, R2_finite_sums_dilated M hL, fun n lam Γ' vg g c hg hall ↦ ?_⟩
  obtain ⟨r, ⟨h1, h2⟩, hs⟩ :=
    (HarmonicMaass.R3_finite_sums_dilated M hL hKL n lam Γ' vg g hg c 0 1 one_pos).1
  have hr0 : 0 ≤ r := by exact_mod_cast h1.le
  have hr1 : r < 1 := by exact_mod_cast h2
  obtain ⟨C, t₀, ht₀, hbd⟩ := hall r hr0 hr1
  obtain ⟨η, t₁, hη, ht₁, hsing⟩ := hs
  let t : ℝ := min (min t₀ t₁ / 2) (η / (max C 0 + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hη (by positivity))
  have htt₀ : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left t₀ t₁])
  have htt₁ : t < t₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right t₀ t₁])
  have ht_η : t ≤ η / (max C 0 + 1) := min_le_right _ _
  have hgt : max C 0 + 1 ≤ η / t := by
    rw [le_div_iff₀ ht_pos]
    have hmul := mul_le_mul_of_nonneg_right ht_η (show (0 : ℝ) ≤ max C 0 + 1 by positivity)
    rw [div_mul_cancel₀ _ (show max C 0 + 1 ≠ 0 by positivity)] at hmul
    linarith
  have hexp_gt : max C 0 + 1 < Real.exp (η / t) := by
    linarith [Real.add_one_le_exp (η / t)]
  have h1' := hsing t ht_pos htt₁
  have h2' := hbd t ht_pos htt₀
  have heq : ee ((((L : ℝ) * (M.gammaExp : ℝ) : ℝ) : ℂ) * ((r : ℂ) + (t : ℂ) * I)) *
      (M.series (ee ((r : ℂ) + (t : ℂ) * I) ^ L) - M.constShift) =
      ee ((((L : ℚ) * M.gammaExp : ℚ) : ℂ) * ((r : ℂ) + (t : ℂ) * I)) *
      (M.series (ee ((L : ℂ) * ((r : ℂ) + (t : ℂ) * I))) - M.constShift) := by
    rw [mfs_ee_natMul]; push_cast; rfl
  simp only [Complex.ofReal_ratCast] at h1' h2'
  rw [heq] at h1'
  linarith [le_max_left C 0]

/-- Each of Ramanujan's seventeen functions satisfies `IsMockThetaFiniteSums`. -/
theorem seventeen_isMockThetaFiniteSums (M : SeventeenFn) :
    IsMockThetaFiniteSums M.series := by
  obtain ⟨hE, hD, hR1, -, -⟩ := seventeen_isMockThetaUnnormalised M
  exact ⟨hE, hD, hR1, R2_finite_sums_for_seventeen M,
    fun _ lam Γ' vg g c hg ↦ HarmonicMaass.R3_finite_sums_not_bounded M lam Γ' vg g hg c⟩

/-! ### Exclusion of pure modular forms -/

/-- `1/(q; q)_∞ = q^{1/24} η⁻¹` is not `IsMockThetaFiniteSums`: `(R3)` fails with `n = 1`
using `η⁻¹` of weight `-1/2` and exponent `1/24`. -/
theorem not_isMockThetaFiniteSums_inv_qPochhammerInf :
    ¬ IsMockThetaFiniteSums (fun q ↦ (qPochhammerInf q q)⁻¹) := by
  rintro ⟨-, -, -, -, hR3⟩
  obtain ⟨Γ', vg, hwhf⟩ := mfs_eta_inv_whf
  refine hR3 1 (fun _ ↦ ((-1 : ℤ) : ℝ) / 2) (fun _ ↦ Γ') (fun _ ↦ vg)
    (fun _ z ↦ if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0)
    (fun _ ↦ 1 / 24) (fun _ ↦ hwhf) (fun r _ _ ↦ ⟨0, 1, one_pos, fun t ht _ ↦ ?_⟩)
  dsimp only
  rw [Fin.sum_univ_one]
  have him : 0 < (((r : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
  rw [dite_eq_left him, mfs_inv_qPoch_eq_eta, sub_self, norm_zero]

/-! ### Closure theorems for finite sums -/

/-- Adding a function `H(q)` whose lift to `ℍ` equals `e(β τ) h(τ)` for a weakly holomorphic
modular form `h` of arbitrary real weight `lam₀` and rational exponent `β` preserves
`R2FiniteSums` (by appending `(lam₀, Γ₀, v₀, h, β)` to the finite cutter family). -/
theorem R2FiniteSums.add_whf {F H : ℂ → ℂ} (hF : R2FiniteSums F)
    {lam₀ : ℝ} {Γ₀ : Subgroup SL(2, ℤ)} {v₀ : SL(2, ℤ) → ℂ} {h : ℂ → ℂ} (β : ℚ)
    (hh : HarmonicMaass.WeaklyHolomorphicForm lam₀ Γ₀ v₀ h)
    (hH : ∀ τ : ℂ, 0 < τ.im → H (ee τ) = ee ((β : ℂ) * τ) * h τ) :
    R2FiniteSums (fun q ↦ F q + H q) := by
  intro r hr0 hr1
  obtain ⟨n, lam, Γ', vg, g, α, L, hwhf, hlim⟩ := hF r hr0 hr1
  refine ⟨n + 1, Fin.snoc lam lam₀, Fin.snoc Γ' Γ₀, Fin.snoc vg v₀, Fin.snoc g h,
    Fin.snoc α β, L, fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using hh
    · simpa only [Fin.snoc_castSucc] using hwhf j
  · refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hH (radialTau r ht : ℂ) (radialTau r ht).im_pos]
    ring

/-- `R2FiniteSums` is closed under addition: the sum of two functions satisfying `R2FiniteSums`
satisfies `R2FiniteSums` (by concatenating their cutter families). -/
theorem R2FiniteSums.add {F₁ F₂ : ℂ → ℂ} (h₁ : R2FiniteSums F₁) (h₂ : R2FiniteSums F₂) :
    R2FiniteSums (fun q ↦ F₁ q + F₂ q) := by
  intro r hr0 hr1
  obtain ⟨n₁, lam₁, Γ₁, v₁, g₁, α₁, L₁, hw₁, hlim₁⟩ := h₁ r hr0 hr1
  obtain ⟨n₂, lam₂, Γ₂, v₂, g₂, α₂, L₂, hw₂, hlim₂⟩ := h₂ r hr0 hr1
  refine ⟨n₁ + n₂, Fin.append lam₁ lam₂, Fin.append Γ₁ Γ₂, Fin.append v₁ v₂, Fin.append g₁ g₂,
    Fin.append α₁ α₂, L₁ + L₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [Fin.append_left] using hw₁ j
    · simpa only [Fin.append_right] using hw₂ j
  · refine (hlim₁.add hlim₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

/-- Adding a function `H(q)` whose lift to `ℍ` equals `e(β τ) h(τ)` for a weakly holomorphic
modular form `h` of arbitrary real weight `lam₀` and real exponent `β` preserves `R3FiniteSums`
(moving `-e(β τ) h(τ)` into the finite cutter family). -/
theorem R3FiniteSums.add_whf {F H : ℂ → ℂ} (hF : R3FiniteSums F)
    {lam₀ : ℝ} {Γ₀ : Subgroup SL(2, ℤ)} {v₀ : SL(2, ℤ) → ℂ} {h : ℂ → ℂ} (β : ℝ)
    (hh : HarmonicMaass.WeaklyHolomorphicForm lam₀ Γ₀ v₀ h)
    (hH : ∀ τ : ℂ, 0 < τ.im → H (ee τ) = ee ((β : ℂ) * τ) * h τ) :
    R3FiniteSums (fun q ↦ F q + H q) := by
  intro n lam Γ' vg g c hwhf hall
  refine hF (n + 1) (Fin.snoc lam lam₀) (Fin.snoc Γ' Γ₀) (Fin.snoc vg v₀)
    (Fin.snoc g (fun z ↦ -h z)) (Fin.snoc c β) (fun i ↦ ?_) (fun r hr0 hr1 ↦ ?_)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using mfs_whf_neg hh
    · simpa only [Fin.snoc_castSucc] using hwhf j
  · obtain ⟨C, t₀, ht₀, hbd⟩ := hall r hr0 hr1
    refine ⟨C, t₀, ht₀, fun t ht htt ↦ ?_⟩
    have him : 0 < (((r : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
    have h1 := hbd t ht htt
    convert h1 using 2
    dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hH _ him]
    ring

/-- **F-03 resolution (`(R2)` closure).** For each of the seventeen functions `M`,
`M(q) + 1/(q; q)_∞` satisfies `R2FiniteSums` (even though it fails single-weight `(R2)` in every
normalisation with `δ > 0` by `HarmonicMaass.not_ramanujanConditions_add_inv_qPochhammerInf` and
`HarmonicMaass.not_isMockThetaUnnormalised_add_inv_qPochhammerInf`). -/
theorem R2FiniteSums_add_inv_qPochhammerInf (M : SeventeenFn) :
    R2FiniteSums (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) := by
  obtain ⟨Γ', vg, hwhf⟩ := mfs_eta_inv_whf
  refine (R2_finite_sums_for_seventeen M).add_whf (1 / 24 : ℚ) hwhf fun τ hτ ↦ ?_
  rw [dite_eq_left hτ]
  have e : (((1 / 24 : ℚ) : ℂ) * τ) = (((1 / 24 : ℝ) : ℂ) * τ) := by push_cast; ring
  rw [e]
  exact (mfs_inv_qPoch_eq_eta τ).symm

/-- **F-03 resolution (`(R3)` closure).** For each of the seventeen functions `M`,
`M(q) + 1/(q; q)_∞` satisfies `R3FiniteSums`. -/
theorem R3FiniteSums_add_inv_qPochhammerInf (M : SeventeenFn) :
    R3FiniteSums (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) := by
  obtain ⟨Γ', vg, hwhf⟩ := mfs_eta_inv_whf
  have hR3 : R3FiniteSums M.series :=
    fun _ lam Γ' vg g c hg ↦ HarmonicMaass.R3_finite_sums_not_bounded M lam Γ' vg g hg c
  refine hR3.add_whf (1 / 24 : ℝ) hwhf fun τ hτ ↦ ?_
  rw [dite_eq_left hτ]
  exact (mfs_inv_qPoch_eq_eta τ).symm

/-- **F-03 full closure.** For each of Ramanujan's seventeen functions `M`, the sum
`M(q) + 1/(q; q)_∞` satisfies the complete finite-sum mock theta predicate
`IsMockThetaFiniteSums` (Eulerian via `BaileyChain.euler_one`, holomorphic, `(R1)` via
`HarmonicMaass.R3_finite_sums_for_seventeen`, and finite-sum `(R2)` and `(R3)`). -/
theorem seventeen_add_inv_qPochhammerInf_isMockThetaFiniteSums (M : SeventeenFn) :
    IsMockThetaFiniteSums (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) := by
  obtain ⟨⟨LM, hLM⟩, hDM, -, -, -⟩ := seventeen_isMockThetaUnnormalised M
  obtain ⟨Lη, hLη⟩ := mfs_inv_qPoch_isEulerian
  refine ⟨⟨LM ++ Lη, fun q hq ↦ by
      rw [List.map_append, List.sum_append, ← hLM q hq, ← hLη q hq]⟩,
    hDM.add mfs_inv_qPoch_diff, ?_,
    R2FiniteSums_add_inv_qPochhammerInf M,
    R3FiniteSums_add_inv_qPochhammerInf M⟩
  -- (R1): exponential singularities in every open subinterval of `[0, 1)`
  obtain ⟨Γ', vg, hwhf⟩ := mfs_eta_inv_whf
  have hneg := mfs_whf_neg hwhf
  have hinterval : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ 0 ≤ r ∧ r < 1 ∧
        IsExponentialSingularity (fun q ↦ M.series q + (qPochhammerInf q q)⁻¹) (ee (r : ℂ)) := by
    intro a b ha hab hb
    obtain ⟨r, hr, hs⟩ := (HarmonicMaass.R3_finite_sums_for_seventeen M 1
      (fun _ ↦ ((-1 : ℤ) : ℝ) / 2) (fun _ ↦ Γ') (fun _ ↦ vg)
      (fun _ z ↦ -(if hz : 0 < z.im then (LerchSums.eta ((⟨z, hz⟩ : ℍ) : ℂ))⁻¹ else 0))
      (fun _ ↦ hneg) (fun _ ↦ 1 / 24) a b hab).2.1
    refine ⟨r, hr, by exact_mod_cast ha.trans hr.1.le, by exact_mod_cast hr.2.trans_le hb, ?_⟩
    refine mfs_expSing_of_part8 ?_
    obtain ⟨η, t₀, hη, ht₀, hbd⟩ := hs
    refine ⟨η, t₀, hη, ht₀, fun t ht htt ↦ ?_⟩
    have h1 := hbd t ht htt
    dsimp only at h1 ⊢
    have him : 0 < (((r : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht
    rw [pow_one, Fin.sum_univ_one, dite_eq_left him, mul_neg, sub_neg_eq_add,
      mfs_inv_qPoch_eq_eta] at h1
    exact h1
  intro hfin
  let s : Finset ℚ := hfin.toFinset
  let m : ℝ := if hne : s.Nonempty then ((s.max' hne : ℚ) : ℝ) else 0
  have hm0 : 0 ≤ m := by
    dsimp only [m]; split_ifs with hne
    · exact_mod_cast (hfin.mem_toFinset.mp (Finset.max'_mem s hne)).1
    · exact le_rfl
  have hm1 : m < 1 := by
    dsimp only [m]; split_ifs with hne
    · exact_mod_cast (hfin.mem_toFinset.mp (Finset.max'_mem s hne)).2.1
    · exact zero_lt_one
  obtain ⟨r, hr, hr0, hr1, hsing⟩ := hinterval m 1 hm0 hm1 le_rfl
  have hr_in : r ∈ s := hfin.mem_toFinset.mpr ⟨hr0, hr1, hsing⟩
  have hne : s.Nonempty := ⟨r, hr_in⟩
  have hleR : (r : ℝ) ≤ m := by
    dsimp only [m]; rw [dite_eq_left hne]; exact_mod_cast Finset.le_max' s r hr_in
  linarith [hr.1]

end MockTheta.ThirdOrder
