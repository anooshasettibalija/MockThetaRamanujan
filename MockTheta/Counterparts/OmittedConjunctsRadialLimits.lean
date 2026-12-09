import MockTheta.SeventeenFunctions.R2Explicit
import MockTheta.ThirdOrder.MockFull

/-!
# Omitted conjuncts: radial boundedness, (R1)–(R3) summaries, unary theta exponents

Counterparts for Chapters 7 and 9 of the TeX.

Conjuncts of the TeX that the row statements do not expose and that are corollaries of existing
theorems: rows 7.10.9, 9.7.1, 9.7.2, 7.7.11, 7.7.29, 7.7.33.

## Main declarations
* `MockTheta.HarmonicMaass.HasExpSingAt.not_radiallyBoundedAt` — an exponential singularity is not radially bounded.
* `MockTheta.HarmonicMaass.R3ConclusionFull.not_bounded` — rows 9.7.1, 9.7.2, summary sentence.
* `MockTheta.SeventeenFunctions.seventeen_series_are_RamanujanMock` — row 7.10.9 for the defining series `SeventeenFn.series`.
* `MockTheta.SeventeenFunctions.unaryTheta_exponents` — row 7.7.11, the exponents are positive and pairwise distinct.
* `MockTheta.SeventeenFunctions.radial_mod_one`, `normalisedH_norm_add_int` — row 7.7.29, last sentence.
* `MockTheta.SeventeenFunctions.R1_normalisation_iff` — row 7.7.33(b), the equivalence of (R1) in the normalisations `(γ, 1)` and `(Lγ, L)`.

## Numbered statements
None; this file adds corollaries of rows declared elsewhere. No existing declaration is changed.
-/

open Complex Real Filter Topology Set
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee scaleUHP)

namespace MockTheta.HarmonicMaass

/-- An exponential singularity is not radially bounded. -/
theorem HasExpSingAt.not_radiallyBoundedAt {D : ℂ → ℂ} {r : ℝ} (h : HasExpSingAt D r) :
    ¬RadiallyBoundedAt D r := by
  rintro ⟨C, t₀, ht₀, hC⟩
  obtain ⟨η, t₁, hη, ht₁, h⟩ := h
  have hpos : 0 < min (min t₀ t₁) (η / (|C| + 1)) :=
    lt_min (lt_min ht₀ ht₁) (by positivity)
  set t := min (min t₀ t₁) (η / (|C| + 1)) / 2
  have ht : 0 < t := by positivity
  have hlt : t < min (min t₀ t₁) (η / (|C| + 1)) := half_lt_self hpos
  have h1 := h t ht (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h2 := hC t ht (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h3 : t < η / (|C| + 1) := hlt.trans_le (min_le_right _ _)
  have h4 : |C| + 1 < η / t := by
    rw [lt_div_iff₀ (by positivity)] at h3
    rw [lt_div_iff₀ ht]; linarith
  have h5 := Real.add_one_le_exp (η / t)
  linarith [le_abs_self C]

/-- **Rows 9.7.1, 9.7.2, summary sentence.** No weakly holomorphic form `g` (any real weight, any
subgroup of finite index, any unitary multiplier) keeps `h`, `q^{Lγ} M(q^L)` or, for any `c`,
`M(q^L) - q^c g` radially bounded at all rationals. -/
theorem R3ConclusionFull.not_bounded {M : ℂ → ℂ} {γ : ℝ} {cM : ℂ} {L : ℕ}
    (h : R3ConclusionFull M γ cM L) {lam : ℝ} {Γ' : Subgroup SL(2, ℤ)} {vg : SL(2, ℤ) → ℂ}
    {g : ℂ → ℂ} (hg : WeaklyHolomorphicForm lam Γ' vg g) (c : ℝ) :
    (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
      (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) * (M (ee τ ^ L) - cM) - g τ) r) ∧
    (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
      (fun τ ↦ M (ee τ ^ L) - ee ((c : ℂ) * τ) * g τ) r) ∧
    (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
      (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) * M (ee τ ^ L) - g τ) r) ∧
    (¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt
      (fun τ ↦ (M (ee τ ^ L) - cM) - ee ((c : ℂ) * τ) * g τ) r) := by
  have key : ∀ D : ℂ → ℂ, (∃ r : ℚ, (r : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ HasExpSingAt D r) →
      ¬∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt D r := by
    rintro D ⟨r, ⟨h0, h1⟩, hs⟩ hb
    exact hs.not_radiallyBoundedAt (hb r (by exact_mod_cast h0.le) (by exact_mod_cast h1))
  obtain ⟨h1, h2, h3, h4⟩ := h lam Γ' vg g hg c 0 1 one_pos
  exact ⟨key _ h1, key _ h2, key _ h3, key _ h4⟩

end MockTheta.HarmonicMaass

namespace MockTheta.SeventeenFunctions

private lemma me_norm {δ : ℕ} (hδ : 0 < δ) (τ : ℍ) : ‖ee ((δ : ℂ) * (τ : ℂ))‖ < 1 := by
  unfold ee
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have h : 0 < (τ : ℂ).im := τ.im_pos
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have e : (2 * π * I * ((δ : ℂ) * (τ : ℂ))).re = -(2 * π * (δ * (τ : ℂ).im)) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [e]
  have : 0 < 2 * π * (δ * (τ : ℂ).im) := by positivity
  linarith

/-- **Row 7.10.9 for the defining series.** `seventeen_are_RamanujanMock` with `SeventeenFn.series`
(trinomial form of `χ`) in place of the product form, together with `Lγ ∈ ℤ` and
`ĥ_M(Lτ) ∈ H_{1/2}(Γ₁(L²))` in the dilated normalisations. -/
theorem seventeen_series_are_RamanujanMock (M : SeventeenFn) :
    IsEulerian M.series ∧
    DifferentiableOn ℂ M.series {q : ℂ | ‖q‖ < 1} ∧
    RamanujanConditions M.series M.gammaExp 1 M.constShift ∧
    RamanujanConditions M.series M.gammaExp 1 0 ∧
    (∀ {L : ℕ}, 0 < L → M.levelK ∣ L →
      RamanujanConditions M.series ((L : ℚ) * M.gammaExp) L M.constShift ∧
      RamanujanConditions M.series ((L : ℚ) * M.gammaExp) L 0 ∧
      (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
      (fun z ↦ HarmonicMaass.liftUHP (ThirdSeventhVectors.seventeenCompletion M) ((L : ℂ) * z)) ∈
        HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1)) := by
  obtain ⟨-, hD, h1, h2, h3⟩ := seventeen_are_RamanujanMock M
  have hnh : ∀ (γ : ℚ) {δ : ℕ} (c : ℂ), 0 < δ →
      normalisedH (TwentyFn.ofSeventeen M).series γ δ c = normalisedH M.series γ δ c := by
    intro γ δ c hδ
    funext τ
    rw [normalisedH, normalisedH, TwentyFn.series_ofSeventeen M (me_norm hδ τ)]
  have key : ∀ {γ : ℚ} {δ : ℕ} {c : ℂ}, 0 < δ →
      RamanujanConditions (TwentyFn.ofSeventeen M).series γ δ c →
      RamanujanConditions M.series γ δ c := by
    intro γ δ c hδ h
    obtain ⟨a, b, d⟩ := h
    rw [hnh γ c hδ] at a b d
    exact ⟨a, b, d⟩
  refine ⟨(ThirdOrder.seventeen_series_isMockThetaFull M).1,
    hD.congr fun q hq ↦ (TwentyFn.series_ofSeventeen M hq).symm, key one_pos h1, key one_pos h2,
    fun {L} hL hK ↦ ⟨key hL (h3 hL hK).1, key hL (h3 hL hK).2, ?_,
      (HarmonicMaass.dilated_completion_mem_harmonic M hL hK).1⟩⟩
  obtain ⟨z, hz⟩ := (completion_dilate_mem_H (TwentyFn.ofSeventeen M) hL
    (by cases M <;> exact hK)).1
  exact ⟨z, by rw [← hz]; cases M <;> rfl⟩

/-- **Row 7.7.11, the exponents.** Under the hypotheses of the row the exponents `(m/2) ν²`,
`ν ∈ ⋃ (a_i + ℤ)`, are positive and pairwise different, and `ν e(νb) ≠ 0`. -/
theorem unaryTheta_exponents {s : ℕ} {m : ℝ} (hm : 0 < m) (a b : Fin s → ℝ)
    (ha2 : ∀ i : Fin s, ∀ k : ℤ, 2 * a i ≠ (k : ℝ))
    (ha_pm : ∀ i j : Fin s, i ≠ j →
      (∀ k : ℤ, a i + a j ≠ (k : ℝ)) ∧ (∀ k : ℤ, a i - a j ≠ (k : ℝ))) :
    (∀ (i : Fin s) (n : ℤ), 0 < m / 2 * (a i + n) ^ 2 ∧
      ((a i + n : ℝ) : ℂ) * ee (((a i + n : ℝ) : ℂ) * (b i : ℂ)) ≠ 0) ∧
    (∀ (i j : Fin s) (n k : ℤ),
      m / 2 * (a i + n) ^ 2 = m / 2 * (a j + k) ^ 2 → i = j ∧ n = k) := by
  have hne : ∀ (i : Fin s) (n : ℤ), a i + n ≠ 0 := fun i n h ↦
    ha2 i (-2 * n) (by push_cast; linarith)
  refine ⟨fun i n ↦ ⟨by have := hne i n; positivity, mul_ne_zero
    (by exact_mod_cast hne i n) (Complex.exp_ne_zero _)⟩, fun i j n k h ↦ ?_⟩
  have h2 : (a i + n) ^ 2 = (a j + k) ^ 2 := mul_left_cancel₀ (by positivity) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, by exact_mod_cast (add_left_cancel h)⟩
    · exact absurd (show a i - a j = ((k - n : ℤ) : ℝ) by push_cast; linarith)
        ((ha_pm i j hij).2 _)
  · by_cases hij : i = j
    · subst hij
      exact absurd (show 2 * a i = ((-n - k : ℤ) : ℝ) by push_cast; linarith) (ha2 i _)
    · exact absurd (show a i + a j = ((-n - k : ℤ) : ℝ) by push_cast; linarith)
        ((ha_pm i j hij).1 _)

private lemma me_radial_add (r : ℚ) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    ((radialTau (r + n) ht : ℍ) : ℂ) = (radialTau r ht : ℂ) + (n : ℂ) := by
  change (((r + n : ℚ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) =
    ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) + (n : ℂ)
  push_cast; ring

/-- **Row 7.7.29, last sentence.** If `|F(τ + n)| = |F(τ)|` for all integers `n` (as when
`F(τ + 1) = uF(τ)`, `|u| = 1`), radial boundedness and exponential singularity of `F` at `r`
depend only on `r` modulo `1`. -/
theorem radial_mod_one (F : ℍ → ℂ)
    (hF : ∀ (τ τ' : ℍ) (n : ℤ), (τ' : ℂ) = (τ : ℂ) + (n : ℂ) → ‖F τ'‖ = ‖F τ‖) (r : ℚ) (n : ℤ) :
    ((∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ‖F (radialTau (r + n) ht)‖ ≤ B) ↔
      (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ‖F (radialTau r ht)‖ ≤ B)) ∧
    (IsExponentialSingularityUHP F (r + n) ↔ IsExponentialSingularityUHP F r) := by
  have e : ∀ (t : ℝ) (ht : 0 < t), ‖F (radialTau (r + n) ht)‖ = ‖F (radialTau r ht)‖ :=
    fun t ht ↦ hF _ _ n (me_radial_add r n ht)
  unfold IsExponentialSingularityUHP
  simp only [e, and_self_iff, iff_self]

/-- `|h_M|` is `1`-periodic in every normalisation. -/
theorem normalisedH_norm_add_int (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) (τ τ' : ℍ) (n : ℤ)
    (h : (τ' : ℂ) = (τ : ℂ) + (n : ℂ)) : ‖normalisedH M γ δ c τ'‖ = ‖normalisedH M γ δ c τ‖ := by
  have e1 : ee ((δ : ℂ) * (τ' : ℂ)) = ee ((δ : ℂ) * (τ : ℂ)) := by
    unfold ee
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨δ * n, by rw [h]; push_cast; ring⟩
  have e2 : ‖ee ((γ : ℂ) * (τ' : ℂ))‖ = ‖ee ((γ : ℂ) * (τ : ℂ))‖ := by
    unfold ee
    rw [Complex.norm_exp, Complex.norm_exp, h]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [normalisedH, normalisedH, e1, norm_mul, norm_mul, e2]

/-- **Row 7.7.33(b), the equivalence of (R1).** (R1) holds in the normalisation `(γ, 1)` if and only
if it holds in the normalisation `(Lγ, L)`. -/
theorem R1_normalisation_iff (M : TwentyFn) {L : ℕ} (hL : 0 < L) (hKL : M.levelK ∣ L) :
    Set.Infinite {r : ℚ | 0 ≤ r ∧ r < 1 ∧ IsExponentialSingularityUHP
      (normalisedH M.series M.gammaExp 1 M.constShift) r} ↔
    Set.Infinite {r : ℚ | 0 ≤ r ∧ r < 1 ∧ IsExponentialSingularityUHP
      (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r} := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hpt := (normalisation_transfer M hL hKL).2.2.1
  have hmod : ∀ (r : ℚ) (n : ℤ),
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) (r + n) ↔
        IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r :=
    fun r n ↦ (radial_mod_one _ (normalisedH_norm_add_int _ _ _ _) r n).2
  constructor
  · intro h
    refine Set.Infinite.mono ?_ (h.image (f := fun r : ℚ ↦ r / L)
      fun a _ b _ hab ↦ (div_left_inj₀ hLq.ne').mp hab)
    rintro _ ⟨r, ⟨h0, h1, hr⟩, rfl⟩
    refine ⟨div_nonneg h0 hLq.le, ?_, ?_⟩
    · have : (1 : ℚ) ≤ L := by exact_mod_cast hL
      rw [div_lt_one hLq]; linarith
    · rw [hpt]
      simpa [mul_div_cancel₀ _ hLq.ne'] using hr
  · intro h hfin
    refine h ?_
    have hsub : {r : ℚ | 0 ≤ r ∧ r < 1 ∧ IsExponentialSingularityUHP
        (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r} ⊆
        ⋃ n ∈ Finset.range L, (fun s : ℚ ↦ (s + n) / L) '' {r : ℚ | 0 ≤ r ∧ r < 1 ∧
          IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r} := by
      rintro r ⟨h0, h1, hr⟩
      rw [hpt] at hr
      have hx0 : 0 ≤ (L : ℚ) * r := mul_nonneg hLq.le h0
      have hx1 : (L : ℚ) * r < L := by nlinarith
      have hf0 : 0 ≤ ⌊(L : ℚ) * r⌋ := Int.floor_nonneg.mpr hx0
      have hf1 : ⌊(L : ℚ) * r⌋ < (L : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hx1)
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨⌊(L : ℚ) * r⌋.toNat, by omega, Int.fract ((L : ℚ) * r),
        ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩, ?_⟩
      · rw [← hmod _ ⌊(L : ℚ) * r⌋, Int.fract_add_floor]
        exact hr
      · have hc : ((⌊(L : ℚ) * r⌋.toNat : ℕ) : ℚ) = ((⌊(L : ℚ) * r⌋ : ℤ) : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hf0
        change (Int.fract ((L : ℚ) * r) + ((⌊(L : ℚ) * r⌋.toNat : ℕ) : ℚ)) / L = r
        rw [hc, Int.fract_add_floor, mul_div_cancel_left₀ _ hLq.ne']
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ hfin.image _).subset hsub

end MockTheta.SeventeenFunctions
