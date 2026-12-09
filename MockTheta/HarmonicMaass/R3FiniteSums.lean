import MockTheta.HarmonicMaass.R3Full
import MockTheta.Counterparts.OmittedConjunctsRadialLimits

/-!
# (R3) against finite sums of weakly holomorphic forms

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.5 The core theorem (Theorem 9.5.6, `p8:thm:gor1`), §9.7 Ramanujan's condition (R3)
(Theorem 9.7.1, l. 25241–25256).

(R3) against FINITE SUMS `∑ q^{cᵢ} gᵢ` of weakly holomorphic forms of possibly different real
weights, on arbitrary subgroups of finite index, with arbitrary unitary multipliers. The TeX (and
Griffin–Ono–Rolen) state (R3) for one form `g` of one weight; this is an extension, not a statement
of the TeX.

## Main declarations
* `R3_core_finite_sums` — the core theorem (row 9.5.6) against finite sums.
* `R3FiniteSumsConclusion` — the four conclusions of row 9.7.1 with `g` replaced by `∑ e(cᵢτ) gᵢ`.
* `R3_abstract_finite_sums` — row 9.7.1 against finite sums, under (P1)–(P3).
* `R3_finite_sums_for_seventeen`, `R3_finite_sums_for_watson` — for the seventeen functions and `ω, ν, ρ`.
* `R3_finite_sums_dilated` — for the seventeen functions in every dilated normalisation `(Lγ, L)`.
* `R3_finite_sums_not_bounded` — (R3) for `M(q)` itself against finite sums.

## Numbered statements
None; this file extends rows 9.5.6 and 9.7.1. No existing declaration is changed.

Comparison with the TeX. Definition 7.2.5 (R3), l. 16179–16184: one `g`, weight in `½ℤ`, class
(W1)–(W2). Theorem 9.7.1, l. 25241–25256: one `g` of any real weight, finite index, unitary
multiplier; `h_M - g` and `M - q^c g`, also with `c_M = 0` and `M - c_M`. `R3FiniteSumsConclusion`
has the same four differences with `g` replaced by `∑ q^{cᵢ} gᵢ` (so in the normalised readings,
too, powers of `q` are allowed: STRONGER). It is not a conjunct of any row statement of
`docs/STATEMENTS.md`. The dilated forms for `ω, ν, ρ` are in
`HarmonicMaass/R3FiniteSumsWatson.lean`.

Proof. Steps A–D of `p8:thm:gor1`, with three changes.
1. At a cusp the coefficient of a fixed exponent `e(νw)` is a sum `∑ bᵢ y^{lᵢ} e^{kᵢ/y}`. It is
   either identically zero after collecting equal pairs `(lᵢ, kᵢ)`, or at least `a y^{-m}`
   (`fs_asymp`: entire functions of `1/y`, weights collected modulo `1`). So only the cutters of
   weight `κ` with `cᵢ = 0` can match the principal part of `F`, and the sums over the other pairs
   cancel among themselves (`fs_cusp`).
2. The relation `P_{γB} = ∑ Q_{i,γB}`, known when `γB∞ ∈ (a, b)`, is extended to all `γ` by
   iterating a parabolic element and running a linear recurrence backwards (`fs_iter`, `fs_back`).
3. Independence of the characters `vᵢ/v` (Dedekind) isolates the cutters with the multiplier of
   `F`; `F` minus their sum is a harmonic Maass form with the same shadow and no principal parts,
   a contradiction.
-/

open Complex Real Filter Topology Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)

namespace MockTheta.HarmonicMaass

open private cc_asymp cc_line cc_norm_ee cc_ee_split cc_eval cc_c_eq_zero cc_to_sing sw_hyp swPrin
  sw_prin_c sw_prin_neg sw_find swScale rc_transport rcX rcX_ne rc_scale_cusp rcSub rc_sub_c rc_cusp_sub
  rc_unique rc_ne_zero rc_rb_neg rc_rat rc_wirt_sub rc_sing_not_bdd exists_conjT_mem mob_iter_tendsto
  ratio_iter_tendsto sw_mul10 sw_mul00 rc_uhp_open g2_rb_ee g2_rb_sub g2_sing_add g2_sing_mul g2_ee_mul
  g2_ee_zero g2_ee_line rc_prin_scale from MockTheta.HarmonicMaass.Core

/-! ### Independence of `x^K e^{kx}` and of `y^l e^{k/y}` -/

private lemma fs_ratio {a b : ℝ} (hb : 0 ≤ b) (hab : b = 0 → a < 0) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-b * x)) atTop (𝓝 0) := by
  rcases hb.eq_or_lt with h | h
  · subst h
    have := tendsto_rpow_neg_atTop (y := -a) (by linarith [hab rfl])
    simpa using this
  · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b h

private lemma fs_indep {ι : Type*} (s : Finset ι) (K : ι → ℕ) (k : ι → ℝ) (b : ι → ℂ)
    (h : ∀ x : ℝ, 0 < x → ∑ i ∈ s, b i * ((x ^ (K i) * Real.exp (k i * x) : ℝ) : ℂ) = 0)
    (N : ℕ) (κ : ℝ) : ∑ i ∈ s with (K i = N ∧ k i = κ), b i = 0 := by
  classical
  set f : ι → ℝ × ℕ := fun i ↦ (k i, K i)
  set W : ℝ × ℕ → ℂ := fun p ↦ ∑ i ∈ s with f i = p, b i
  have hgoal : ∑ i ∈ s with (K i = N ∧ k i = κ), b i = W (κ, N) := by
    refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
    simp only [f, Prod.mk.injEq]; tauto
  rw [hgoal]
  by_contra hW
  set U := (s.image f).filter fun p ↦ W p ≠ 0
  have hU : U.Nonempty := by
    refine ⟨(κ, N), Finset.mem_filter.2 ⟨?_, hW⟩⟩
    by_contra hni
    refine hW (Finset.sum_eq_zero fun i hi ↦ absurd ?_ hni)
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image.2 ⟨i, hi1, hi2⟩
  obtain ⟨p₀, hp₀, hmax⟩ := U.exists_max_image (fun p ↦ toLex p) hU
  have hW₀ : W p₀ ≠ 0 := (Finset.mem_filter.1 hp₀).2
  set G : ℝ × ℕ → ℝ → ℝ := fun p x ↦ x ^ ((p.2 : ℝ) - p₀.2) * Real.exp (-(p₀.1 - p.1) * x)
  have hsum : ∀ x : ℝ, 0 < x → ∑ p ∈ U, W p * ((G p x : ℝ) : ℂ) = 0 := by
    intro x hx
    have e1 : ∑ i ∈ s, b i * ((x ^ (K i) * Real.exp (k i * x) : ℝ) : ℂ) =
        ∑ p ∈ s.image f, W p * ((x ^ p.2 * Real.exp (p.1 * x) : ℝ) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
        (fun i hi ↦ Finset.mem_image_of_mem f hi)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← (Finset.mem_filter.1 hi).2]
    have e2 : ∑ p ∈ s.image f, W p * ((x ^ p.2 * Real.exp (p.1 * x) : ℝ) : ℂ) =
        ∑ p ∈ U, W p * ((x ^ p.2 * Real.exp (p.1 * x) : ℝ) : ℂ) := by
      exact (Finset.sum_filter_of_ne (p := fun p ↦ W p ≠ 0)
        fun p _ hp h0 ↦ hp (by rw [h0, zero_mul])).symm
    have e3 : ∀ p : ℝ × ℕ, G p x =
        (x ^ p.2 * Real.exp (p.1 * x)) * (x ^ p₀.2 * Real.exp (p₀.1 * x))⁻¹ := by
      intro p
      simp only [G]
      rw [Real.rpow_sub hx, Real.rpow_natCast, Real.rpow_natCast, mul_inv, ← Real.exp_neg,
        show -(p₀.1 - p.1) * x = p.1 * x + -(p₀.1 * x) by ring, Real.exp_add]
      ring
    calc ∑ p ∈ U, W p * ((G p x : ℝ) : ℂ)
        = (∑ p ∈ U, W p * ((x ^ p.2 * Real.exp (p.1 * x) : ℝ) : ℂ)) *
          (((x ^ p₀.2 * Real.exp (p₀.1 * x))⁻¹ : ℝ) : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [e3 p, ofReal_mul]; ring
      _ = 0 := by rw [← e2, ← e1, h x hx, zero_mul]
  have hlim : Tendsto (fun x : ℝ ↦ ∑ p ∈ U, W p * ((G p x : ℝ) : ℂ)) atTop
      (𝓝 (∑ p ∈ U, W p * (((if p = p₀ then 1 else 0 : ℝ)) : ℂ))) := by
    refine tendsto_finsetSum _ fun p hp ↦ Tendsto.const_mul _ ?_
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    by_cases hpp : p = p₀
    · subst hpp
      rw [ite_eq_left rfl]
      simp [G]
    · rw [ite_eq_right hpp]
      have hle := hmax p hp
      rw [Prod.Lex.toLex_le_toLex] at hle
      refine fs_ratio ?_ fun h0 ↦ ?_
      · rcases hle with h | h
        · linarith
        · linarith [h.1]
      · rcases hle with h | h
        · linarith
        · have : p.2 ≠ p₀.2 := fun h2 ↦ hpp (Prod.ext h.1 h2)
          have : (p.2 : ℝ) < p₀.2 := by exact_mod_cast lt_of_le_of_ne h.2 this
          linarith
  have hz : Tendsto (fun x : ℝ ↦ ∑ p ∈ U, W p * ((G p x : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hsum x hx).symm
  have := tendsto_nhds_unique hlim hz
  rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by simp [hp]) (fun h ↦ absurd hp₀ h)] at this
  simp at this
  exact hW₀ this

/-- A finite sum `∑ bᵢ y^{lᵢ} e^{kᵢ/y}` that is not identically zero after collecting equal pairs
`(lᵢ, kᵢ)` is at least `a y^{-m}` for all large `y`. -/
private lemma fs_asymp {ι : Type*} (s : Finset ι) (l k : ι → ℝ) (b : ι → ℂ) {L κ : ℝ}
    (hne : ∑ i ∈ s with (l i = L ∧ k i = κ), b i ≠ 0) :
    ∃ a m : ℝ, 0 < a ∧ ∀ᶠ y : ℝ in atTop,
      a * y ^ (-m) ≤ ‖∑ i ∈ s, b i * ((y ^ (l i) * Real.exp (k i / y) : ℝ) : ℂ)‖ := by
  classical
  obtain ⟨i₀, hi₀s, hi₀⟩ : ∃ i₀ ∈ s, l i₀ = L := by
    by_contra hno
    push Not at hno
    exact hne (Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.1 hi).2.1
      (hno i (Finset.mem_filter.1 hi).1))
  set N : ℤ := ∑ i ∈ s, |⌊l i⌋|
  have hN : ∀ i ∈ s, ⌊l i⌋ ≤ N := fun i hi ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |⌊l i⌋|) (fun _ _ ↦ abs_nonneg _) hi)
  set K : ι → ℕ := fun i ↦ (N - ⌊l i⌋).toNat
  have hK : ∀ i ∈ s, (K i : ℝ) = N - ⌊l i⌋ := fun i hi ↦ by
    have h1 : ((K i : ℕ) : ℤ) = N - ⌊l i⌋ := Int.toNat_of_nonneg (by linarith [hN i hi])
    have h2 : (((K i : ℕ) : ℤ) : ℝ) = ((N - ⌊l i⌋ : ℤ) : ℝ) := by rw [h1]
    push_cast at h2
    exact h2
  set H : ℝ → ℂ → ℂ := fun θ z ↦ ∑ i ∈ s with Int.fract (l i) = θ, b i * (z ^ (K i) * cexp (k i * z))
  set T := s.image fun i ↦ Int.fract (l i)
  have hHd : ∀ θ, AnalyticOnNhd ℂ (H θ) univ := fun θ ↦ by
    have : Differentiable ℂ (H θ) := by
      simp only [H]
      fun_prop
    exact (analyticOnNhd_univ_iff_differentiable).2 this
  -- the total sum
  have htot : ∀ y : ℝ, 0 < y → ∑ i ∈ s, b i * ((y ^ (l i) * Real.exp (k i / y) : ℝ) : ℂ) =
      ∑ θ ∈ T, ((y ^ (θ + N) : ℝ) : ℂ) * H θ ((y⁻¹ : ℝ) : ℂ) := by
    intro y hy
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ Int.fract (l i)) (t := T)
        (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    simp only [H]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨his, hiθ⟩ := Finset.mem_filter.1 hi
    have e1 : y ^ (l i) = y ^ (θ + N) * (y⁻¹) ^ (K i) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← Real.rpow_add hy, hK i his]
      congr 1
      have := Int.floor_add_fract (l i)
      rw [hiθ] at this
      linarith
    rw [e1, div_eq_mul_inv]
    push_cast
    ring
  -- the classes that do not vanish
  set T' := T.filter fun θ ↦ ¬ ∀ᶠ z in 𝓝 (0 : ℂ), H θ z = 0
  have hzero : ∀ θ, (∀ᶠ z in 𝓝 (0 : ℂ), H θ z = 0) → ∀ z, H θ z = 0 := fun θ h z ↦
    congrFun ((hHd θ).eq_of_eventuallyEq (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) h) z
  have hT' : T'.Nonempty := by
    refine ⟨Int.fract L, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i₀, hi₀s, by rw [hi₀]⟩, fun h0 ↦ ?_⟩⟩
    have hz := hzero _ h0
    have := fs_indep (s.filter fun i ↦ Int.fract (l i) = Int.fract L) K k b (fun x _ ↦ by
      have := hz (x : ℂ)
      simp only [H] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring) (K i₀) κ
    rw [Finset.filter_filter] at this
    refine hne ((Finset.sum_congr (Finset.filter_congr fun i hi ↦ ?_) fun _ _ ↦ rfl).trans this)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1], ?_, h2⟩
      simp only [K]; rw [h1, hi₀]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      have hKi := hK i hi
      rw [h2, hK i₀ hi₀s, hi₀] at hKi
      have e1 := Int.floor_add_fract (l i)
      have e2 := Int.floor_add_fract L
      linarith
  have hord : ∀ θ ∈ T', ∃ (m : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), H θ z = z ^ m * g z := by
    intro θ hθ
    obtain ⟨m, g, h1, h2, h3⟩ := (((hHd θ) 0 (mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff).2
      (Finset.mem_filter.1 hθ).2
    exact ⟨m, g, h1, h2, by simpa using h3⟩
  choose! m g hg1 hg2 hg3 using hord
  set E : ℝ → ℝ := fun θ ↦ θ + N - m θ
  obtain ⟨θ₀, hθ₀, hmax⟩ := T'.exists_max_image E hT'
  have hfr : ∀ θ ∈ T', 0 ≤ θ ∧ θ < 1 := fun θ hθ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hθ).1
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hinj : ∀ θ ∈ T', θ ≠ θ₀ → E θ < E θ₀ := by
    intro θ hθ hne'
    refine lt_of_le_of_ne (hmax θ hθ) fun he ↦ hne' ?_
    have h1 := hfr θ hθ
    have h2 := hfr θ₀ hθ₀
    simp only [E] at he
    have h3 : θ - θ₀ = ((m θ : ℤ) - (m θ₀ : ℤ) : ℤ) := by push_cast; linarith
    have h4 : |θ - θ₀| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [h3] at h4
    have h5 : ((m θ : ℤ) - (m θ₀ : ℤ)) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h5] at h3
    push_cast at h3
    linarith
  have hinv : Tendsto (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rw [ofReal_zero] at this
    exact this
  have hlim : Tendsto (fun y : ℝ ↦ ∑ θ ∈ T', ((y ^ (E θ - E θ₀) : ℝ) : ℂ) * g θ ((y⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 (∑ θ ∈ T', (((if θ = θ₀ then 1 else 0 : ℝ)) : ℂ) * g θ 0)) := by
    refine tendsto_finsetSum _ fun θ hθ ↦ Tendsto.mul ?_ ((hg1 θ hθ).continuousAt.tendsto.comp hinv)
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    by_cases h : θ = θ₀
    · subst h; simp
    · rw [ite_eq_right h]
      have := tendsto_rpow_neg_atTop (y := E θ₀ - E θ) (by linarith [hinj θ hθ h])
      simpa using this
  rw [Finset.sum_eq_single θ₀ (fun θ _ h ↦ by simp [h]) (fun h ↦ absurd hθ₀ h)] at hlim
  simp only [ite_true, ofReal_one, one_mul] at hlim
  have hpos : 0 < ‖g θ₀ 0‖ := norm_pos_iff.2 (hg2 θ₀ hθ₀)
  have hev := hlim.norm.eventually_const_le (show ‖g θ₀ 0‖ / 2 < ‖g θ₀ 0‖ by linarith)
  have hall : ∀ᶠ y : ℝ in atTop, ∀ θ ∈ T', H θ ((y⁻¹ : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) ^ (m θ) * g θ ((y⁻¹ : ℝ) : ℂ) :=
    (Finset.eventually_all T').2 fun θ hθ ↦ hinv.eventually (hg3 θ hθ)
  refine ⟨‖g θ₀ 0‖ / 2, -E θ₀, by linarith, ?_⟩
  filter_upwards [hev, hall, eventually_gt_atTop 0] with y h1 h2 hy
  rw [htot y hy]
  have e1 : ∑ θ ∈ T, ((y ^ (θ + N) : ℝ) : ℂ) * H θ ((y⁻¹ : ℝ) : ℂ) =
      ∑ θ ∈ T', ((y ^ (θ + N) : ℝ) : ℂ) * H θ ((y⁻¹ : ℝ) : ℂ) := by
    exact (Finset.sum_filter_of_ne (p := fun θ ↦ ¬ ∀ᶠ z in 𝓝 (0 : ℂ), H θ z = 0)
      fun θ _ hp h0 ↦ hp (by rw [hzero θ h0, mul_zero])).symm
  have e2 : ∑ θ ∈ T', ((y ^ (θ + N) : ℝ) : ℂ) * H θ ((y⁻¹ : ℝ) : ℂ) =
      ((y ^ (E θ₀) : ℝ) : ℂ) * ∑ θ ∈ T', ((y ^ (E θ - E θ₀) : ℝ) : ℂ) * g θ ((y⁻¹ : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    rw [h2 θ hθ, ← mul_assoc, ← mul_assoc, ← ofReal_pow, ← ofReal_mul, ← ofReal_mul]
    congr 2
    rw [← Real.rpow_natCast, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← Real.rpow_add hy,
      ← Real.rpow_add hy]
    congr 1
    simp only [E]; ring
  rw [e1, e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_neg, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### Comparison at one cusp for finitely many weights and powers of `q` -/

private lemma fs_cusp {ι : Type*} (s : Finset ι) {σ : SL(2, ℤ)} (hσ : σ 1 0 ≠ 0) (l c : ι → ℝ)
    (e : ι → ℂ) (Φ : ι → ℂ → ℂ) (P : ι → FinExpSum) (hP : ∀ i ∈ s, CuspCondAt (l i) (Φ i) σ (P i))
    {β : ℂ → ℂ} (hβ : RadiallyBoundedAt β ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)))
    (hns : ¬ HasExpSingAt (fun τ ↦ ∑ i ∈ s, e i * (ee ((c i : ℂ) * τ) * Φ i τ) + β τ)
      ((σ 0 0 : ℝ) / (σ 1 0 : ℝ))) {ν : ℝ} (hν : ν < 0) (L κ : ℝ) :
    ∑ i ∈ s with (l i = L ∧ c i = κ), e i * (P i).c ν = 0 := by
  classical
  by_contra hne
  apply hns
  set r : ℝ := (σ 0 0 : ℝ) / (σ 1 0 : ℝ) with hr
  set d : ℝ := ((σ 1 0 : ℤ) : ℝ) with hd
  have hdR : d ≠ 0 := by rw [hd]; exact_mod_cast hσ
  have hd2 : 0 < d ^ 2 := by positivity
  have hId : I * (d : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hdR)
  have hP' : ∀ i ∈ s, ∃ (C ε y₀ : ℝ) (ρ : ℝ → ℂ), 0 < ε ∧ 1 ≤ y₀ ∧
      (∀ y : ℝ, y₀ ≤ y → ‖ρ y‖ ≤ C * Real.exp (-ε * y)) ∧
      ∀ y : ℝ, y₀ ≤ y →
        Φ i (mob σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I)) =
          jAut σ (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) ^ ((l i : ℝ) : ℂ) *
            ((swPrin (P i)).eval (-((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I) + (P i).c 0 + ρ y) :=
    fun i hi ↦ sw_hyp (hP i hi)
  choose! C ε y₀ ρ hε hy₀ hρ hΦ using hP'
  set w : ℝ → ℂ := fun y ↦ -((σ 1 1 : ℂ) / (σ 1 0 : ℂ)) + (y : ℂ) * I with hw
  set tt : ℝ → ℝ := fun y ↦ 1 / (d ^ 2 * y) with htt
  set k : ι → ℝ := fun i ↦ -2 * π * c i / d ^ 2 with hk
  set A : ι → ℂ := fun i ↦ e i * ee ((c i : ℂ) * (r : ℂ)) * (I * (d : ℂ)) ^ ((l i : ℝ) : ℂ) with hA
  set Y : ι → ℝ → ℂ := fun i y ↦ ((y ^ (l i) * Real.exp (k i / y) : ℝ) : ℂ) with hY
  set S : Finset ℝ := s.biUnion fun i ↦ (swPrin (P i)).exps with hS
  set ex : ℝ → ℝ → ℂ := fun ν y ↦ ee ((ν : ℂ) * w y) with hex
  have hexn : ∀ ν y, ‖ex ν y‖ = Real.exp (-2 * π * ν * y) := fun ν y => by
    simp only [hex]; rw [cc_norm_ee]; congr 2; simp [hw]
  set B : ℝ → ℝ → ℂ := fun ν y ↦ ∑ i ∈ s, A i * (swPrin (P i)).c ν * Y i y with hB
  set R : ℝ → ℂ := fun y ↦ ∑ i ∈ s, A i * Y i y * ((P i).c 0 + ρ i y) +
    β ((r : ℂ) + (tt y : ℂ) * I) with hR
  set D : ℂ → ℂ := fun τ ↦ ∑ i ∈ s, e i * (ee ((c i : ℂ) * τ) * Φ i τ) + β τ with hDdef
  have hJ : ∀ i, ∀ y : ℝ, 0 < y → (I * ((d : ℂ) * (y : ℂ))) ^ ((l i : ℝ) : ℂ) =
      (I * (d : ℂ)) ^ ((l i : ℝ) : ℂ) * ((y ^ (l i) : ℝ) : ℂ) := by
    intro i y hy
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [show I * ((d : ℂ) * (y : ℂ)) = (y : ℂ) * (I * (d : ℂ)) by ring,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hyc hId), Complex.log_ofReal_mul hy hId, add_mul,
      Complex.exp_add, Complex.ofReal_cpow hy.le, Complex.cpow_def_of_ne_zero hId,
      Complex.cpow_def_of_ne_zero hyc, Complex.ofReal_log hy.le, mul_comm]
  have hD : ∀ᶠ y : ℝ in atTop, D ((r : ℂ) + (tt y : ℂ) * I) = ∑ ν ∈ S, ex ν y * B ν y + R y := by
    have hall : ∀ᶠ y : ℝ in atTop, ∀ i ∈ s, y₀ i ≤ y :=
      (Finset.eventually_all s).2 fun i _ ↦ eventually_ge_atTop (y₀ i)
    filter_upwards [hall, eventually_gt_atTop 0] with y hyi hy0
    have hmob : mob σ (w y) = (r : ℂ) + (tt y : ℂ) * I := (cc_line σ hσ y).2 hy0
    have hjl : jAut σ (w y) = I * ((d : ℂ) * (y : ℂ)) := (cc_line σ hσ y).1
    have hterm : ∀ i ∈ s, e i * (ee ((c i : ℂ) * ((r : ℂ) + (tt y : ℂ) * I)) *
        Φ i ((r : ℂ) + (tt y : ℂ) * I)) =
        A i * Y i y * ∑ ν ∈ S, (swPrin (P i)).c ν * ex ν y + A i * Y i y * ((P i).c 0 + ρ i y) := by
      intro i hi
      have h1 := hΦ i hi y (hyi i hi)
      rw [hmob, hjl, hJ i y hy0, cc_eval (swPrin (P i)) (S := S)
        (Finset.subset_biUnion_of_mem (fun i ↦ (swPrin (P i)).exps) hi)] at h1
      rw [h1, cc_ee_split]
      have hE : -2 * π * c i * tt y = k i / y := by
        simp only [htt, hk]; field_simp
      rw [hE]
      simp only [hA, hY, hex]
      push_cast
      ring
    simp only [hDdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum : ∑ ν ∈ S, ex ν y * B ν y =
        ∑ i ∈ s, A i * Y i y * ∑ ν ∈ S, (swPrin (P i)).c ν * ex ν y := by
      simp only [hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hsum]
    simp only [hR]
    ring
  -- bounds
  set kk : ℝ := ∑ i ∈ s, |l i| with hkk
  have hkk0 : 0 ≤ kk := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hYb : ∀ i ∈ s, ∀ y : ℝ, 1 ≤ y → ‖Y i y‖ ≤ Real.exp |k i| * y ^ kk := by
    intro i hi y hy
    have hy0 : 0 < y := by linarith
    simp only [hY]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.rpow_le_rpow_of_exponent_le hy ?_)
      (by positivity) (by positivity)
    · exact (le_abs_self _).trans (by
        rw [abs_div, abs_of_pos hy0]; exact div_le_self (abs_nonneg _) hy)
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i ↦ |l i|) (fun _ _ ↦ abs_nonneg _) hi)
  obtain ⟨Cβ, tβ, htβ, hβb⟩ := hβ
  set K1 : ℝ := ∑ ν ∈ S, ∑ i ∈ s, ‖A i * (swPrin (P i)).c ν‖ * Real.exp |k i| with hK1
  set K2 : ℝ := ∑ i ∈ s, ‖A i‖ * Real.exp |k i| * (‖(P i).c 0‖ + |C i|) with hK2
  have hK1n : 0 ≤ K1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hK2n : 0 ≤ K2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC : ∀ᶠ y : ℝ in atTop, (∀ ν ∈ S, ‖B ν y‖ ≤ (K1 + K2 + |Cβ|) * y ^ kk) ∧
      ‖R y‖ ≤ (K1 + K2 + |Cβ|) * y ^ kk := by
    have hall : ∀ᶠ y : ℝ in atTop, ∀ i ∈ s, y₀ i ≤ y :=
      (Finset.eventually_all s).2 fun i _ ↦ eventually_ge_atTop (y₀ i)
    filter_upwards [hall, eventually_ge_atTop (1 : ℝ),
      eventually_gt_atTop (1 / (d ^ 2 * tβ))] with y hyi hy1 hyβ
    have hy0 : 0 < y := by linarith
    have hyk : 0 ≤ y ^ kk := by positivity
    have hyk1 : 1 ≤ y ^ kk := Real.one_le_rpow hy1 hkk0
    refine ⟨fun ν hν ↦ ?_, ?_⟩
    · have h1 : ‖B ν y‖ ≤ (∑ i ∈ s, ‖A i * (swPrin (P i)).c ν‖ * Real.exp |k i|) * y ^ kk := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have h := mul_le_mul_of_nonneg_left (hYb i hi y hy1)
          (norm_nonneg (A i * (swPrin (P i)).c ν))
        rw [norm_mul _ (Y i y)]
        linarith
      have h2 : (∑ i ∈ s, ‖A i * (swPrin (P i)).c ν‖ * Real.exp |k i|) ≤ K1 :=
        Finset.single_le_sum
          (f := fun ν ↦ ∑ i ∈ s, ‖A i * (swPrin (P i)).c ν‖ * Real.exp |k i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hν
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hyk)
      have := abs_nonneg Cβ
      linarith
    · have htβ' : tt y < tβ := by
        simp only [htt]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hyβ
        nlinarith
      have hβy : ‖β ((r : ℂ) + (tt y : ℂ) * I)‖ ≤ |Cβ| :=
        (hβb (tt y) (by simp only [htt]; positivity) htβ').trans (le_abs_self _)
      have h1 : ‖∑ i ∈ s, A i * Y i y * ((P i).c 0 + ρ i y)‖ ≤ K2 * y ^ kk := by
        rw [hK2, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hρi : ‖ρ i y‖ ≤ |C i| := (hρ i hi y (hyi i hi)).trans (by
          have : Real.exp (-ε i * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hε i hi])
          calc C i * Real.exp (-ε i * y) ≤ |C i| * Real.exp (-ε i * y) := by
                gcongr; exact le_abs_self _
            _ ≤ |C i| * 1 := by gcongr
            _ = |C i| := mul_one _)
        have h2 : ‖(P i).c 0 + ρ i y‖ ≤ ‖(P i).c 0‖ + |C i| :=
          (norm_add_le _ _).trans (by linarith)
        rw [norm_mul, norm_mul]
        calc ‖A i‖ * ‖Y i y‖ * ‖(P i).c 0 + ρ i y‖
            ≤ ‖A i‖ * (Real.exp |k i| * y ^ kk) * (‖(P i).c 0‖ + |C i|) := by
              gcongr
              exact hYb i hi y hy1
          _ = _ := by ring
      calc ‖R y‖ ≤ K2 * y ^ kk + |Cβ| := (norm_add_le _ _).trans (add_le_add h1 hβy)
        _ ≤ K2 * y ^ kk + |Cβ| * y ^ kk := by
            have := le_mul_of_one_le_right (abs_nonneg Cβ) hyk1
            linarith
        _ ≤ (K1 + K2 + |Cβ|) * y ^ kk := by
            have := mul_nonneg hK1n hyk
            linarith
  -- the surviving exponents
  have hgrp : ∀ ν' L' κ', ∑ i ∈ s with (l i = L' ∧ k i = κ'), A i * (swPrin (P i)).c ν' ≠ 0 ↔
      ∑ i ∈ s with (l i = L' ∧ c i = -κ' * d ^ 2 / (2 * π)), e i * (swPrin (P i)).c ν' ≠ 0 := by
    intro ν' L' κ'
    have hπ := Real.pi_pos
    have hfil : s.filter (fun i ↦ l i = L' ∧ k i = κ') =
        s.filter (fun i ↦ l i = L' ∧ c i = -κ' * d ^ 2 / (2 * π)) := by
      refine Finset.filter_congr fun i _ ↦ and_congr_right fun _ ↦ ?_
      simp only [hk]
      rw [div_eq_iff hd2.ne', eq_div_iff (by positivity)]
      constructor <;> intro h <;> linarith
    rw [hfil]
    have : ∑ i ∈ s with (l i = L' ∧ c i = -κ' * d ^ 2 / (2 * π)), A i * (swPrin (P i)).c ν' =
        (ee (((-κ' * d ^ 2 / (2 * π) : ℝ) : ℂ) * (r : ℂ)) * (I * (d : ℂ)) ^ ((L' : ℝ) : ℂ)) *
          ∑ i ∈ s with (l i = L' ∧ c i = -κ' * d ^ 2 / (2 * π)), e i * (swPrin (P i)).c ν' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      simp only [hA]
      rw [h1, h2]; ring
    rw [this]
    have hne' : ee (((-κ' * d ^ 2 / (2 * π) : ℝ) : ℂ) * (r : ℂ)) * (I * (d : ℂ)) ^ ((L' : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.2 (Or.inl hId))
    rw [mul_ne_zero_iff]
    exact and_iff_right hne'
  set T := S.filter fun ν ↦ ∃ L' κ', ∑ i ∈ s with (l i = L' ∧ k i = κ'), A i * (swPrin (P i)).c ν ≠ 0
  have hmemS : ∀ ν' L' κ', ∑ i ∈ s with (l i = L' ∧ k i = κ'), A i * (swPrin (P i)).c ν' ≠ 0 →
      ν' ∈ S := by
    intro ν' L' κ' h
    by_contra hni
    refine h (Finset.sum_eq_zero fun i hi ↦ ?_)
    rw [cc_c_eq_zero (swPrin (P i)) fun h' ↦ hni (Finset.mem_biUnion.2
      ⟨i, (Finset.mem_filter.1 hi).1, h'⟩), mul_zero]
  have hT : T.Nonempty := by
    have h0 : ∑ i ∈ s with (l i = L ∧ k i = -2 * π * κ / d ^ 2), A i * (swPrin (P i)).c ν ≠ 0 := by
      rw [hgrp]
      have hπ := Real.pi_pos
      have e1 : -(-2 * π * κ / d ^ 2) * d ^ 2 / (2 * π) = κ := by field_simp
      rw [e1]
      simpa only [sw_prin_c _ hν] using hne
    exact ⟨ν, Finset.mem_filter.2 ⟨hmemS _ _ _ h0, _, _, h0⟩⟩
  set μ := T.min' hT with hμdef
  have hμT : μ ∈ T := T.min'_mem hT
  obtain ⟨hμS, L', κ', hμne⟩ := Finset.mem_filter.1 hμT
  have hμ : μ < 0 := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hμS
    exact sw_prin_neg _ _ hi
  have ha : ∀ᶠ y : ℝ in atTop, ∀ ν ∈ S, ν < μ → B ν y = 0 := by
    refine Eventually.of_forall fun y ν' hν' hlt ↦ ?_
    have hnT : ν' ∉ T := fun h ↦ absurd (T.min'_le ν' h) (not_le.2 hlt)
    have hz : ∀ L' κ', ∑ i ∈ s with (l i = L' ∧ k i = κ'), A i * (swPrin (P i)).c ν' = 0 := by
      intro L' κ'
      by_contra h
      exact hnT (Finset.mem_filter.2 ⟨hν', L', κ', h⟩)
    simp only [hB]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ (l i, k i)) (t := s.image fun i ↦ (l i, k i))
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have : ∑ i ∈ s with (l i, k i) = p, A i * (swPrin (P i)).c ν' * Y i y =
        (∑ i ∈ s with (l i = p.1 ∧ k i = p.2), A i * (swPrin (P i)).c ν') *
          ((y ^ p.1 * Real.exp (p.2 / y) : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ by rw [Prod.ext_iff]) fun i hi ↦ ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      simp only [hY]; rw [h1, h2]
    rw [this, hz, zero_mul]
  obtain ⟨c₁, m, hc₁, hb⟩ := fs_asymp s l k (fun i ↦ A i * (swPrin (P i)).c μ) hμne
  have hev := cc_asymp S hμS hμ ex B R (fun y ↦ D ((r : ℂ) + (tt y : ℂ) * I)) hexn hD ha hc₁
    (m := m) hb hC
  exact cc_to_sing hμ hd2 (f := fun t ↦ D ((r : ℂ) + (t : ℂ) * I)) hev

/-! ### Linear recurrences, iteration of a parabolic element, sums of forms -/

private lemma fs_back {ι : Type*} (s : Finset ι) (z a : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (h : ∀ᶠ k : ℕ in atTop, ∑ i ∈ s, a i * z i ^ k = 0) : ∑ i ∈ s, a i = 0 := by
  classical
  set u : ℕ → ℂ := fun k ↦ ∑ i ∈ s, a i * z i ^ k
  set p : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi ↦ by simpa using hz i hi
  have hroot : ∀ i ∈ s, p.eval (z i) = 0 := fun i hi ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hrec : ∀ k, ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * u (k + m) = 0 := by
    intro k
    have : ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * u (k + m) =
        ∑ i ∈ s, a i * z i ^ k * p.eval (z i) := by
      simp only [u, Finset.mul_sum, Polynomial.eval_eq_sum_range]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
    rw [this]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hroot i hi, mul_zero]
  have hdown : ∀ n, (∀ k, n ≤ k → u k = 0) → u 0 = 0 := by
    intro n
    induction n with
    | zero => exact fun h ↦ h 0 le_rfl
    | succ n ih =>
      intro hn
      refine ih fun k hk ↦ ?_
      rcases hk.eq_or_lt with rfl | hlt
      · have h1 := hrec n
        rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun m _ ↦ by
          rw [hn (n + (m + 1)) (by omega), mul_zero]), zero_add, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left hp0
      · exact hn k hlt
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  simpa [u] using hdown n hn

private lemma fs_iter (σ B : SL(2, ℤ)) (hσ : (σ 1 0 : ℝ) ≠ 0) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (hI : (σ 0 0 : ℝ) / (σ 1 0 : ℝ) ∈ Ioo a b)
    (hB : (B 0 0 : ℝ) / (B 1 0 : ℝ) ≠ (σ 0 0 : ℝ) / (σ 1 0 : ℝ)) :
    ∀ᶠ k : ℕ in atTop, (((σ * ModularGroup.T ^ n * σ⁻¹) ^ (k : ℤ) * B) 1 0 : ℝ) ≠ 0 ∧
      ((((σ * ModularGroup.T ^ n * σ⁻¹) ^ (k : ℤ) * B) 0 0 : ℝ) /
        (((σ * ModularGroup.T ^ n * σ⁻¹) ^ (k : ℤ) * B) 1 0 : ℝ)) ∈ Ioo a b := by
  set π' := σ * ModularGroup.T ^ n * σ⁻¹
  have hIo : Ioo a b ∈ 𝓝 ((σ 0 0 : ℝ) / (σ 1 0 : ℝ)) := Ioo_mem_nhds hI.1 hI.2
  have hdet : (B 0 0 : ℝ) * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.2; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have hcast : Tendsto (fun k : ℕ ↦ (k : ℤ)) atTop (atTop ⊔ atBot) :=
    (tendsto_natCast_atTop_atTop).mono_right le_sup_left
  by_cases hB0 : (B 1 0 : ℝ) = 0
  · have hB1 : (B 0 0 : ℝ) ≠ 0 := by intro h; rw [h, hB0] at hdet; simp at hdet
    obtain ⟨hne, hlim⟩ := ratio_iter_tendsto σ hσ hn
    filter_upwards [hcast.eventually hne, hcast.eventually (hlim hIo)] with k hk1 hk2
    refine ⟨?_, ?_⟩
    · rw [sw_mul10]; push_cast; rw [hB0, mul_zero, add_zero]; exact mul_ne_zero hk1 hB1
    · rw [sw_mul10, sw_mul00]; push_cast; rw [hB0, mul_zero, add_zero, mul_zero, add_zero,
        mul_div_mul_right _ _ hB1]
      exact hk2
  · obtain ⟨hne, hlim⟩ := mob_iter_tendsto σ hσ hn hB
    filter_upwards [hcast.eventually hne, hcast.eventually (hlim hIo)] with k hk1 hk2
    have h10 : (((π' ^ (k : ℤ) * B) 1 0 : ℤ) : ℝ) = (B 1 0 : ℝ) * (((π' ^ (k : ℤ)) 1 0 : ℝ) *
        ((B 0 0 : ℝ) / (B 1 0 : ℝ)) + ((π' ^ (k : ℤ)) 1 1 : ℝ)) := by
      rw [sw_mul10]; push_cast; field_simp
    refine ⟨by rw [h10]; exact mul_ne_zero hB0 hk1, ?_⟩
    have h00 : (((π' ^ (k : ℤ) * B) 0 0 : ℤ) : ℝ) = (B 1 0 : ℝ) * (((π' ^ (k : ℤ)) 0 0 : ℝ) *
        ((B 0 0 : ℝ) / (B 1 0 : ℝ)) + ((π' ^ (k : ℤ)) 0 1 : ℝ)) := by
      rw [sw_mul00]; push_cast; field_simp
    rw [h00, h10, mul_div_mul_left _ _ hB0]
    exact hk2

private lemma fs_ite_congr {p : Prop} {d₁ d₂ : Decidable p} {x y : ℂ} :
    @ite ℂ p d₁ x y = @ite ℂ p d₂ x y := by
  by_cases h : p <;> simp [h]

private lemma fs_cusp_sum {ι : Type*} {w : ℝ} {F : ℂ → ℂ} {A : SL(2, ℤ)} {P : FinExpSum}
    (hP : CuspCondAt w F A P) (g : ι → ℂ → ℂ) (Q : ι → FinExpSum) (T : Finset ι)
    (hQ : ∀ i ∈ T, CuspCondAt w (g i) A (Q i)) :
    ∃ P' : FinExpSum, CuspCondAt w (fun z ↦ F z - ∑ i ∈ T, g i z) A P' ∧
      ∀ ν, P'.c ν = P.c ν - ∑ i ∈ T, (Q i).c ν := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨P, by simpa using hP, by simp⟩
  | insert i T hi ih =>
    obtain ⟨P', h1, h2⟩ := ih fun j hj ↦ hQ j (Finset.mem_insert_of_mem hj)
    refine ⟨rcSub P' (Q i), ?_, fun ν ↦ ?_⟩
    · have := rc_cusp_sub h1 (hQ i (Finset.mem_insert_self i T))
      convert this using 2 with z
      rw [Finset.sum_insert hi]; ring
    · rw [rc_sub_c, h2, Finset.sum_insert hi]; ring

/-! ### The core: no finite sum of cutters -/

private lemma fs_main {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {Γ' : ι → Subgroup SL(2, ℤ)} {vg : ι → SL(2, ℤ) → ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ i, WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) (c : ι → ℝ)
    {a b : ℝ} (hab : a < b)
    (hno : ∀ r : ℚ, (r : ℝ) ∈ Ioo a b →
      ¬ HasExpSingAt (fun τ ↦ h τ - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r) : False := by
  classical
  have e1 : 2 - ((4 - k2 : ℤ) : ℝ) / 2 = (k2 : ℝ) / 2 := by push_cast; ring
  have key : ∀ {Γ₁ : Subgroup SL(2, ℤ)} {v₁ : SL(2, ℤ) → ℂ} {H : ℂ → ℂ}, Γ₁.FiniteIndex →
      H ∈ harmonicSpace ((k2 : ℝ) / 2) Γ₁ v₁ → (∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) H τ ≠ 0) →
      ∃ (A : SL(2, ℤ)) (P : FinExpSum), CuspCondAt ((k2 : ℝ) / 2) H A P ∧
        ∃ ν ∈ P.exps, ν < 0 ∧ P.coeff ν ≠ 0 := by
    intro Γ₁ v₁ H h1 h2 h3
    rw [← e1] at h2 h3 ⊢
    exact nontrivial_principal_part_of_nontrivial_shadow (by omega) h1 h2 h3
  generalize (k2 : ℝ) / 2 = κ at hF hxi key
  have hFs := hF.1
  have hFw := hF.2.1
  have hFΔ := hF.2.2.1
  set Γs := Γ ⊓ ⨅ i, Γ' i with hΓsdef
  have hΓi : (⨅ i, Γ' i).FiniteIndex := Subgroup.finiteIndex_iInf fun i ↦ (hg i).1
  have hΓs : Γs.FiniteIndex := inferInstance
  have hΓsi : ∀ γ ∈ Γs, ∀ i, γ ∈ Γ' i := fun γ hγ i ↦ (Subgroup.mem_iInf.1 hγ.2) i
  have hint : ∀ {A : SL(2, ℤ)}, (((A 1 0 : ℤ) : ℝ) ≠ 0) → A 1 0 ≠ 0 := fun hA h =>
    hA (by rw [h]; simp)
  -- the non-zero cutters of weight `κ` without a power of `q`
  set J : Finset ι := Finset.univ.filter fun i ↦ lam i = κ ∧ c i = 0 ∧ ∃ τ ∈ uhp, g i τ ≠ 0 with hJ
  have hJl : ∀ i ∈ J, lam i = κ := fun i hi ↦ (Finset.mem_filter.1 hi).2.1
  have hJ0 : ∀ i ∈ J, ∃ τ ∈ uhp, g i τ ≠ 0 := fun i hi ↦ (Finset.mem_filter.1 hi).2.2.2
  have hJw : ∀ i ∈ J, HasWeightMultiplier κ (Γ' i) (vg i) (g i) := fun i hi ↦ by
    have := (hg i).2.2.1; rwa [hJl i hi] at this
  have hcusp : ∀ (A : SL(2, ℤ)) (i : ι), ∃ Q : FinExpSum, CuspCondAt (lam i) (g i) A Q := fun A i ↦ by
    obtain ⟨-, -, Q, -, -, -, hQ⟩ := weaklyHolomorphic_cusp_expansion (hg i) A
    exact ⟨Q, hQ⟩
  -- equality of principal parts on `(a, b)`
  have hPQeq : ∀ A : SL(2, ℤ), A 1 0 ≠ 0 → (A 0 0 : ℝ) / (A 1 0 : ℝ) ∈ Ioo a b →
      ∀ (P : FinExpSum) (Q : ι → FinExpSum), CuspCondAt κ F A P →
        (∀ i ∈ J, CuspCondAt κ (g i) A (Q i)) → ∀ ν : ℝ, ν < 0 → P.c ν = ∑ i ∈ J, (Q i).c ν := by
    intro A hA hAI P Q hP hQ ν hν
    choose Q' hQ' using hcusp A
    have hb := rc_rb_neg (hFh ((A 0 0 : ℚ) / (A 1 0 : ℚ)))
    rw [rc_rat] at hb
    have hns := hno ((A 0 0 : ℚ) / (A 1 0 : ℚ)) (by rw [rc_rat]; exact hAI)
    rw [rc_rat] at hns
    have hcc := fs_cusp (Finset.univ : Finset (Option ι)) hA
      (fun o ↦ o.elim κ lam) (fun o ↦ o.elim 0 c) (fun o ↦ o.elim 1 fun _ ↦ -1)
      (fun o ↦ o.elim F g) (fun o ↦ o.elim P Q')
      (fun o _ ↦ by cases o with
        | none => exact hP
        | some i => exact hQ' i) hb (by
        convert hns using 2
        funext τ
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some, g2_ee_zero, one_mul]
        rw [show ∑ i, -1 * (ee ((c i : ℂ) * τ) * g i τ) = -∑ i, ee ((c i : ℂ) * τ) * g i τ by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        ring) hν κ 0
    rw [Finset.sum_filter, Fintype.sum_option] at hcc
    simp only [Option.elim_none, Option.elim_some, and_self, ite_true, one_mul] at hcc
    replace hcc : P.c ν + ∑ i with (lam i = κ ∧ c i = 0), -1 * (Q' i).c ν = 0 := by
      rw [Finset.sum_filter]; convert hcc using 3
      exact fs_ite_congr
    have hsub : J ⊆ Finset.univ.filter fun i ↦ lam i = κ ∧ c i = 0 := fun i hi ↦ by
      have := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, this.1, this.2.1⟩
    rw [← Finset.sum_subset hsub fun i hi hni ↦ ?_] at hcc
    · have : ∑ i ∈ J, -1 * (Q' i).c ν = -∑ i ∈ J, (Q i).c ν := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h1 := hQ' i
        rw [hJl i hi] at h1
        rw [rc_unique h1 (hQ i hi)]; ring
      rw [this] at hcc
      linear_combination hcc
    · have hz : ¬ ∃ τ ∈ uhp, g i τ ≠ 0 := fun hex ↦ hni (Finset.mem_filter.2
        ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2, hex⟩)
      have : (Q' i).c ν = 0 := by
        by_contra hne
        exact hz (rc_ne_zero (hQ' i) hne)
      rw [this, mul_zero]
  -- `F ≠ 0`
  obtain ⟨A₀, P₀, hP₀, ν₀, hν₀, hν₀neg, hc₀⟩ := key hΓ hF hxi
  obtain ⟨τ₀, hτ₀, hFτ₀⟩ := rc_ne_zero hP₀ (ν := ν₀) (by unfold FinExpSum.c; simpa [hν₀] using hc₀)
  have hvne : ∀ γ ∈ Γ, v γ ≠ 0 := fun γ hγ h => by
    have := (hFw γ hγ).1; rw [h, norm_zero] at this; exact zero_ne_one this
  -- the characters `ψᵢ = vᵢ / v`
  have hcoc : ∀ {Δ : Subgroup SL(2, ℤ)} {μ : SL(2, ℤ) → ℂ} {G : ℂ → ℂ},
      HasWeightMultiplier κ Δ μ G → (∃ τ ∈ uhp, G τ ≠ 0) → ∀ α ∈ Δ, ∀ β ∈ Δ,
        μ (α * β) = μ α * rcX κ α β * μ β := by
    rintro Δ μ G hG ⟨τ, hτ, hne⟩ α hα β hβ
    have := ((hG (α * β) (Δ.mul_mem hα hβ)).2 τ hτ).symm.trans (rc_transport hG hα β τ hτ)
    rw [(hG β hβ).2 τ hτ] at this
    exact mul_right_cancel₀ hne (by rw [this]; ring)
  have hψ : ∀ i ∈ J, ∃ ψ : Γs →* ℂ, ∀ γ : Γs, ψ γ * v γ = vg i γ := by
    intro i hi
    have hF1 := hcoc hFw ⟨τ₀, hτ₀, hFτ₀⟩
    have hG1 := hcoc (hJw i hi) (hJ0 i hi)
    refine ⟨{ toFun := fun γ ↦ vg i γ * (v γ)⁻¹, map_one' := ?_, map_mul' := ?_ }, ?_⟩
    · have h1 := hF1 1 Γ.one_mem 1 Γ.one_mem
      have h2 := hG1 1 (Γ' i).one_mem 1 (Γ' i).one_mem
      rw [mul_one] at h1 h2
      have hn1 := hvne 1 Γ.one_mem
      have hn2 : vg i 1 ≠ 0 := fun h => by
        have := (hJw i hi 1 (Γ' i).one_mem).1; rw [h, norm_zero] at this; exact zero_ne_one this
      have e1 : rcX κ 1 1 * v 1 = 1 := mul_left_cancel₀ hn1 (by rw [← mul_assoc, ← h1, mul_one])
      have e2 : rcX κ 1 1 * vg i 1 = 1 := mul_left_cancel₀ hn2 (by rw [← mul_assoc, ← h2, mul_one])
      have e3 : vg i 1 = v 1 := mul_left_cancel₀ (rcX_ne κ 1 1) (e2.trans e1.symm)
      change vg i 1 * (v 1)⁻¹ = 1
      rw [e3, mul_inv_cancel₀ hn1]
    · rintro ⟨α, hα⟩ ⟨β, hβ⟩
      change vg i (α * β) * (v (α * β))⁻¹ = vg i α * (v α)⁻¹ * (vg i β * (v β)⁻¹)
      rw [hF1 α hα.1 β hβ.1, hG1 α (hΓsi α hα i) β (hΓsi β hβ i)]
      have h1 := hvne α hα.1
      have h2 := hvne β hβ.1
      have h3 := rcX_ne κ α β
      field_simp
    · rintro ⟨γ, hγ⟩
      change vg i γ * (v γ)⁻¹ * v γ = vg i γ
      rw [inv_mul_cancel_right₀ (hvne γ hγ.1)]
  choose! ψ hψ using hψ
  -- the relation at `γ B ∞ ∈ (a, b)`
  have hrel : ∀ (B : SL(2, ℤ)) (P : FinExpSum) (Q : ι → FinExpSum), CuspCondAt κ F B P →
      (∀ i ∈ J, CuspCondAt κ (g i) B (Q i)) → ∀ ν : ℝ, ν < 0 → ∀ γ : Γs,
      (((γ : SL(2, ℤ)) * B) 1 0 : ℝ) ≠ 0 →
      ((((γ : SL(2, ℤ)) * B) 0 0 : ℝ) / (((γ : SL(2, ℤ)) * B) 1 0 : ℝ)) ∈ Ioo a b →
      P.c ν = ∑ i ∈ J, ψ i γ * (Q i).c ν := by
    intro B P Q hP hQ ν hν γ h10 hI
    have hγ := γ.2
    have h1 := hPQeq _ (hint h10) hI _ (fun i ↦ swScale (vg i γ * rcX κ γ B) (Q i))
      (rc_scale_cusp hP (rc_transport hFw hγ.1 B))
      (fun i hi ↦ rc_scale_cusp (hQ i hi) (rc_transport (hJw i hi) (hΓsi _ hγ i) B)) ν hν
    have hsc : ∀ (x : ℂ) (R : FinExpSum), (swScale x R).c ν = x * R.c ν := fun x R ↦ by
      rw [← sw_prin_c _ hν, rc_prin_scale _ _ hν]
    simp only [hsc] at h1
    have hne : v γ * rcX κ γ B ≠ 0 := mul_ne_zero (hvne _ hγ.1) (rcX_ne _ _ _)
    refine mul_left_cancel₀ hne (h1.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hψ i hi γ]; ring
  -- the relation for every `γ ∈ Γs`
  have hall : ∀ (B : SL(2, ℤ)) (P : FinExpSum) (Q : ι → FinExpSum), CuspCondAt κ F B P →
      (∀ i ∈ J, CuspCondAt κ (g i) B (Q i)) → ∀ ν : ℝ, ν < 0 → ∀ γ : Γs,
      P.c ν = ∑ i ∈ J, ψ i γ * (Q i).c ν := by
    intro B P Q hP hQ ν hν γ
    set y : ℝ := (((γ : SL(2, ℤ)) * B) 0 0 : ℝ) / (((γ : SL(2, ℤ)) * B) 1 0 : ℝ)
    obtain ⟨a', b', hab', ha', hb', hy⟩ : ∃ a' b' : ℝ, a' < b' ∧ a ≤ a' ∧ b' ≤ b ∧ y ∉ Ioo a' b' := by
      by_cases hy : y < (a + b) / 2
      · exact ⟨(a + b) / 2, b, by linarith, by linarith, le_rfl, fun h ↦ by linarith [h.1]⟩
      · exact ⟨a, (a + b) / 2, by linarith, le_rfl, by linarith, fun h ↦ hy h.2⟩
    obtain ⟨g₁, hg₁, hσ0, hσI⟩ := sw_find hΓs 1 hab'
    rw [mul_one] at hσ0 hσI
    obtain ⟨n, hn, hπ⟩ := exists_conjT_mem hΓs g₁
    have hn' : (n : ℤ) ≠ 0 := by omega
    set π' := g₁ * ModularGroup.T ^ (n : ℤ) * g₁⁻¹
    have hev := fs_iter g₁ ((γ : SL(2, ℤ)) * B) hσ0 hn' (a := a) (b := b)
      ⟨lt_of_le_of_lt ha' hσI.1, lt_of_lt_of_le hσI.2 hb'⟩ (fun h ↦ hy (by
        change y = _ at h
        rw [h]; exact hσI))
    have hb0 := fs_back (Finset.insertNone J) (fun o ↦ o.elim 1 fun i ↦ ψ i ⟨π', hπ⟩)
      (fun o ↦ o.elim (-P.c ν) fun i ↦ ψ i γ * (Q i).c ν) (by
        intro o ho
        cases o with
        | none => exact one_ne_zero
        | some i =>
          intro h0
          have h1 : ψ i (⟨π', hπ⟩ * (⟨π', hπ⟩ : Γs)⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
          change ψ i ⟨π', hπ⟩ = 0 at h0
          rw [map_mul, h0, zero_mul] at h1
          exact zero_ne_one h1) (by
        filter_upwards [hev] with k hk
        have h1 := hrel B P Q hP hQ ν hν (⟨π', hπ⟩ ^ k * γ) (by
          have : ((⟨π', hπ⟩ ^ k * γ : Γs) : SL(2, ℤ)) * B = π' ^ (k : ℤ) * ((γ : SL(2, ℤ)) * B) := by
            simp [mul_assoc]
          rw [this]; exact hk.1) (by
          have : ((⟨π', hπ⟩ ^ k * γ : Γs) : SL(2, ℤ)) * B = π' ^ (k : ℤ) * ((γ : SL(2, ℤ)) * B) := by
            simp [mul_assoc]
          rw [this]; exact hk.2)
        rw [Finset.sum_insertNone]
        simp only [Option.elim_none, Option.elim_some, one_pow, mul_one]
        rw [h1, neg_add_eq_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow]; ring)
    rw [Finset.sum_insertNone] at hb0
    simp only [Option.elim_none, Option.elim_some] at hb0
    exact neg_add_eq_zero.1 hb0
  -- independence of characters
  set J₁ := J.filter fun i ↦ ψ i = 1 with hJ₁
  have hfin : ∀ (B : SL(2, ℤ)) (P : FinExpSum) (Q : ι → FinExpSum), CuspCondAt κ F B P →
      (∀ i ∈ J, CuspCondAt κ (g i) B (Q i)) → ∀ ν : ℝ, ν < 0 → P.c ν = ∑ i ∈ J₁, (Q i).c ν := by
    intro B P Q hP hQ ν hν
    have hrel' := hall B P Q hP hQ ν hν
    set ψo : Option ι → (Γs →* ℂ) := fun o ↦ o.elim 1 ψ
    set ao : Option ι → ℂ := fun o ↦ o.elim (-P.c ν) fun i ↦ (Q i).c ν
    have hli := linearIndependent_iff'.1 (linearIndependent_monoidHom Γs ℂ)
      ((Finset.insertNone J).image ψo) (fun χ ↦ ∑ o ∈ Finset.insertNone J with ψo o = χ, ao o) (by
        funext γ
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have : ∀ χ ∈ (Finset.insertNone J).image ψo,
            (∑ o ∈ Finset.insertNone J with ψo o = χ, ao o) * χ γ =
              ∑ o ∈ Finset.insertNone J with ψo o = χ, ao o * ψo o γ := by
          intro χ _
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun o ho ↦ by rw [(Finset.mem_filter.1 ho).2]
        rw [Finset.sum_congr rfl this, Finset.sum_fiberwise_of_maps_to
          (fun o ho ↦ Finset.mem_image_of_mem ψo ho), Finset.sum_insertNone]
        simp only [ψo, ao, Option.elim_none, Option.elim_some, MonoidHom.one_apply, mul_one]
        rw [neg_add_eq_zero, hrel' γ]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) 1
      (Finset.mem_image.2 ⟨none, by simp, rfl⟩)
    rw [Finset.sum_filter, Finset.sum_insertNone] at hli
    simp only [ψo, ao, Option.elim_none, Option.elim_some, ite_true] at hli
    rw [hJ₁, Finset.sum_filter]
    refine neg_add_eq_zero.1 ?_
    convert hli using 3
    exact fs_ite_congr
  -- Step D
  set G : ℂ → ℂ := fun z ↦ ∑ i ∈ J₁, g i z with hG
  have hJ₁J : ∀ i ∈ J₁, i ∈ J := fun i hi ↦ (Finset.mem_filter.1 hi).1
  have hGd : DifferentiableOn ℂ G uhp := by
    intro τ hτ
    exact DifferentiableWithinAt.fun_sum fun i _ ↦ (hg i).2.1 τ hτ
  have hGda : ∀ τ ∈ uhp, DifferentiableAt ℂ G τ := fun τ hτ =>
    hGd.differentiableAt (rc_uhp_open.mem_nhds hτ)
  have hFd : ∀ τ ∈ uhp, DifferentiableAt ℝ F τ := fun τ hτ =>
    (hFs.differentiableOn (by simp)).differentiableAt (rc_uhp_open.mem_nhds hτ)
  have hxiH : ∀ τ ∈ uhp, xiOperator κ (fun z ↦ F z - G z) τ = xiOperator κ F τ := by
    intro τ hτ
    unfold xiOperator
    rw [rc_wirt_sub (hFd τ hτ) ((hGda τ hτ).restrictScalars ℝ),
      LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hGda τ hτ), sub_zero]
  have hHs : ContDiffOn ℝ ∞ (fun z ↦ F z - G z) uhp :=
    hFs.sub ((hGd.contDiffOn rc_uhp_open).restrict_scalars ℝ)
  have hQex : ∀ (A : SL(2, ℤ)), ∃ Q : ι → FinExpSum, ∀ i ∈ J, CuspCondAt κ (g i) A (Q i) := by
    intro A
    choose Q' hQ' using hcusp A
    refine ⟨Q', fun i hi ↦ ?_⟩
    have := hQ' i; rwa [hJl i hi] at this
  have hH : (fun z ↦ F z - G z) ∈ harmonicSpace κ Γs v := by
    refine ⟨hHs, fun γ hγ => ⟨(hFw γ hγ.1).1, fun τ hτ => ?_⟩, ?_, fun A => ?_⟩
    · have h1 := (hFw γ hγ.1).2 τ hτ
      have h2 : slashR κ G γ τ = v γ * G τ := by
        simp only [hG, slashR]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h3 := (hJw i (hJ₁J i hi) γ (hΓsi γ hγ i)).2 τ hτ
        have h4 := hψ i (hJ₁J i hi) ⟨γ, hγ⟩
        rw [(Finset.mem_filter.1 hi).2, MonoidHom.one_apply, one_mul] at h4
        rw [← h4] at h3
        exact h3
      unfold slashR at h1 h2 ⊢
      linear_combination h1 - h2
    · have hxF := (hyperbolicLaplacian_factor κ (hFs.of_le (by simp))).2.1 hFΔ
      exact (hyperbolicLaplacian_factor κ (hHs.of_le (by simp))).2.2
        (hxF.congr fun τ hτ => hxiH τ hτ)
    · obtain ⟨P, hP⟩ := hF.2.2.2 A
      obtain ⟨Q, hQ⟩ := hQex A
      obtain ⟨P', h1, -⟩ := fs_cusp_sum hP g Q J₁ fun i hi ↦ hQ i (hJ₁J i hi)
      exact ⟨P', h1⟩
  obtain ⟨τ₂, hτ₂, hxτ₂⟩ := hxi
  obtain ⟨B, PH, hPH, ν, hν, hνneg, hcν⟩ :=
    key hΓs hH ⟨τ₂, hτ₂, by rw [hxiH τ₂ hτ₂]; exact hxτ₂⟩
  obtain ⟨PB, hPB⟩ := hF.2.2.2 B
  obtain ⟨QB, hQB⟩ := hQex B
  obtain ⟨P', h1, h2⟩ := fs_cusp_sum hPB g QB J₁ fun i hi ↦ hQB i (hJ₁J i hi)
  have h3 : PH.c ν = 0 := by
    rw [congrFun (rc_unique hPH h1) ν, h2, hfin B PB QB hPB hQB ν hνneg, sub_self]
  apply hcν
  have : PH.c ν = PH.coeff ν := by unfold FinExpSum.c; simp [hν]
  rw [← this, h3]

/-- **(R3) against finite sums, abstract form** (extends row 9.5.6, `R3_core`). Same hypotheses on `F` and `h`.
Let `g₁, …, g_n` be weakly holomorphic forms of arbitrary, possibly different, real weights on arbitrary
subgroups of finite index with arbitrary unitary multipliers (zero allowed), and `c₁, …, c_n ∈ ℝ`. Then
`h - ∑ e(cᵢτ) gᵢ` has an exponential singularity at a rational of every non-empty open interval; in particular it is
not radially bounded at every rational of `[0, 1)`. -/
theorem R3_core_finite_sums {k2 : ℤ} (hk : k2 ≤ 1) {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex)
    {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ} (hF : F ∈ harmonicSpace ((k2 : ℝ) / 2) Γ v)
    (hxi : ∃ τ ∈ uhp, xiOperator ((k2 : ℝ) / 2) F τ ≠ 0) {h : ℂ → ℂ}
    (hFh : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - h τ) r)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {Γ' : ι → Subgroup SL(2, ℤ)} {vg : ι → SL(2, ℤ) → ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ i, WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) (c : ι → ℝ) :
    let D : ℂ → ℂ := fun τ ↦ h τ - ∑ i, ee ((c i : ℂ) * τ) * g i τ
    (∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt D r) ∧
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 → RadiallyBoundedAt D r := by
  intro D
  have hmain : ∀ {a b : ℝ}, a < b → ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt D r := by
    intro a b hab
    by_contra hno
    push Not at hno
    exact fs_main hk hΓ hF hxi hFh hg c hab hno
  refine ⟨hmain, fun hall ↦ ?_⟩
  obtain ⟨r, ⟨h1, h2⟩, hs⟩ := hmain (show (0 : ℝ) < 1 by norm_num)
  exact rc_sing_not_bdd hs (hall r (by exact_mod_cast h1.le) (by exact_mod_cast h2))

/-- The four conclusions of row 9.7.1 (`R3ConclusionFull`) with one form `g` replaced by a finite sum
`∑ e(cᵢτ) gᵢ` of weakly holomorphic forms of possibly different real weights, for `M`, `γ`, `c_M` and the dilation `L`. -/
def R3FiniteSumsConclusion (M : ℂ → ℂ) (γ : ℝ) (cM : ℂ) (L : ℕ) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ) (Γ' : Fin n → Subgroup SL(2, ℤ)) (vg : Fin n → SL(2, ℤ) → ℂ)
    (g : Fin n → ℂ → ℂ), (∀ i, WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) →
    ∀ (c : Fin n → ℝ) (a b : ℝ), a < b →
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) *
        (M (ee τ ^ L) - cM) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦
        M (ee τ ^ L) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦ ee (((L * γ : ℝ) : ℂ) * τ) *
        M (ee τ ^ L) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r) ∧
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦
        (M (ee τ ^ L) - cM) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r)

open private full_of rad_dil xi_dil_ne harm_mem four_dvd_levelK watson_eq ee_natMul
  from MockTheta.HarmonicMaass.R3Full

/-- **Row 9.7.1 against finite sums.** Hypotheses (P1)–(P3) as in `R3_all_seventeen`, for `M(q^L)`. -/
theorem R3_abstract_finite_sums {M : ℂ → ℂ} {γ : ℝ} {cM : ℂ} {L : ℕ}
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ.FiniteIndex) {v : SL(2, ℤ) → ℂ} {F : ℂ → ℂ}
    (hP1 : F ∈ harmonicSpace (1 / 2) Γ v) (hP2 : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0)
    (hP3 : ∀ r : ℚ, RadiallyBoundedAt
      (fun τ ↦ F τ - ee (((L * γ : ℝ) : ℂ) * τ) * (M (ee τ ^ L) - cM)) r) :
    R3FiniteSumsConclusion M γ cM L := by
  intro n lam Γ' vg g hg c a b hab
  have e2 : ((1 : ℤ) : ℝ) / 2 = 1 / 2 := by norm_num
  have hP1' : F ∈ harmonicSpace (((1 : ℤ) : ℝ) / 2) Γ v := by rw [e2]; exact hP1
  have hP2' : ∃ τ ∈ uhp, xiOperator (((1 : ℤ) : ℝ) / 2) F τ ≠ 0 := by rw [e2]; exact hP2
  have hFh2 : ∀ r : ℚ, RadiallyBoundedAt
      (fun τ ↦ F τ - ee (((L * γ : ℝ) : ℂ) * τ) * M (ee τ ^ L)) r := by
    intro r
    have := g2_rb_sub (hP3 r) (g2_rb_ee cM (L * γ) r)
    convert this using 2 with τ
    ring
  have hB : ∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧ HasExpSingAt (fun τ ↦
      M (ee τ ^ L) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r' := by
    obtain ⟨r, hr, hs⟩ := (R3_core_finite_sums le_rfl hΓ hP1' hP2' hFh2 hg
      (fun i ↦ L * γ + c i)).1 hab
    refine ⟨r, hr, ?_⟩
    have hm := g2_sing_mul (u := fun τ ↦ ee (((-(L * γ) : ℝ) : ℂ) * τ)) hs
      (Real.exp_pos (-(2 * π * |L * γ|))) one_pos fun t ht ht1 => by
        rw [g2_ee_line]
        refine Real.exp_le_exp.2 ?_
        have : |L * γ * t| ≤ |L * γ| := by
          rw [abs_mul (L * γ), abs_of_pos ht]
          exact mul_le_of_le_one_right (abs_nonneg _) ht1.le
        nlinarith [Real.pi_pos, neg_abs_le (L * γ * t)]
    have hsum : ∀ τ : ℂ, ee (((-(L * γ) : ℝ) : ℂ) * τ) *
        ∑ i, ee (((L * γ + c i : ℝ) : ℂ) * τ) * g i τ = ∑ i, ee ((c i : ℂ) * τ) * g i τ := by
      intro τ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, g2_ee_mul, show (-(L * γ) + (L * γ + c i) : ℝ) = c i by ring]
    have hone : ∀ τ : ℂ, ee (((-(L * γ) : ℝ) : ℂ) * τ) * ee (((L * γ : ℝ) : ℂ) * τ) = 1 := by
      intro τ
      rw [g2_ee_mul, show (-(L * γ) + L * γ : ℝ) = 0 by ring, g2_ee_zero]
    have hfun : (fun τ ↦ M (ee τ ^ L) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) =
        fun τ ↦ ee (((-(L * γ) : ℝ) : ℂ) * τ) * (ee (((L * γ : ℝ) : ℂ) * τ) * M (ee τ ^ L) -
          ∑ i, ee (((L * γ + c i : ℝ) : ℂ) * τ) * g i τ) := by
      funext τ
      rw [mul_sub, hsum τ, ← mul_assoc, hone τ, one_mul]
    rw [hfun]
    exact hm
  refine ⟨(R3_core_finite_sums le_rfl hΓ hP1' hP2' hP3 hg c).1 hab, hB,
    (R3_core_finite_sums le_rfl hΓ hP1' hP2' hFh2 hg c).1 hab, ?_⟩
  obtain ⟨r, hr, hs⟩ := hB
  refine ⟨r, hr, ?_⟩
  have hadd := g2_sing_add hs (β := fun _ ↦ -cM) ⟨‖cM‖, 1, one_pos, fun t _ _ => by simp⟩
  have hfun : (fun τ ↦ (M (ee τ ^ L) - cM) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) =
      fun τ ↦ M (ee τ ^ L) - ∑ i, ee ((c i : ℂ) * τ) * g i τ + -cM := by
    funext τ; ring
  rw [hfun]
  exact hadd

open MockTheta.SeventeenFunctions (SeventeenFn)

/-- **(R3) against finite sums of theta functions of different weights**, for the seventeen functions. -/
theorem R3_finite_sums_for_seventeen (M : SeventeenFn) :
    R3FiniteSumsConclusion M.series (M.gammaExp : ℝ) M.constShift 1 := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.1 M
  exact R3_abstract_finite_sums hΓ h1 h2 fun r ↦ by simpa using h3 r

/-- The same for Watson's `ω, ν, ρ` (`c_M = 0`). -/
theorem R3_finite_sums_for_watson (W : WatsonFn) :
    R3FiniteSumsConclusion W.series (W.gammaExp : ℝ) 0 1 := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.2 W
  exact R3_abstract_finite_sums hΓ h1 h2 fun r ↦ by simpa using h3 r

/-- The same for the seventeen functions in every dilated normalisation `(Lγ, L)`, `K_M ∣ L`. -/
theorem R3_finite_sums_dilated (M : SeventeenFn) {L : ℕ} (hL : 0 < L) (hKL : M.levelK ∣ L) :
    R3FiniteSumsConclusion M.series (M.gammaExp : ℝ) M.constShift L := by
  obtain ⟨⟨Γ, v, hΓ, h1⟩, h2, h3, -⟩ := R3_for_seventeen.1 M
  have : NeZero (L ^ 2) := ⟨(pow_pos hL 2).ne'⟩
  refine R3_abstract_finite_sums (Γ := CongruenceSubgroup.Gamma1 (L ^ 2)) inferInstance
    (harm_mem ((four_dvd_levelK M).trans hKL)
      (dilated_completion_mem_harmonic M hL hKL).1) (xi_dil_ne h1.1 hL h2) fun r ↦ ?_
  have h := rad_dil hL h3 r
  convert h using 2 with τ
  rw [ee_natMul]
  congr 3
  push_cast; ring

/-- **(R3) for `M(q)` itself against finite sums**: no finite family of weakly holomorphic forms `gᵢ` of real
weights `lam i` and exponents `cᵢ ∈ ℝ` makes `M(q) - ∑ q^{cᵢ} gᵢ` radially bounded at every root of unity. -/
theorem R3_finite_sums_not_bounded (M : SeventeenFn) {n : ℕ} (lam : Fin n → ℝ)
    (Γ' : Fin n → Subgroup SL(2, ℤ)) (vg : Fin n → SL(2, ℤ) → ℂ) (g : Fin n → ℂ → ℂ)
    (hg : ∀ i, WeaklyHolomorphicForm (lam i) (Γ' i) (vg i) (g i)) (c : Fin n → ℝ) :
    ¬ ∀ r : ℚ, 0 ≤ r → r < 1 →
      RadiallyBoundedAt (fun τ ↦ M.series (ee τ) - ∑ i, ee ((c i : ℂ) * τ) * g i τ) r := by
  intro hall
  obtain ⟨r, ⟨h1, h2⟩, hs⟩ :=
    (R3_finite_sums_for_seventeen M n lam Γ' vg g hg c 0 1 one_pos).2.1
  simp only [pow_one] at hs
  exact rc_sing_not_bdd hs (hall r (by exact_mod_cast h1.le) (by exact_mod_cast h2))

end MockTheta.HarmonicMaass
