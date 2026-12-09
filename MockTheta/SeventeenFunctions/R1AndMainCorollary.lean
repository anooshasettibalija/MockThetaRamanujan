import Mathlib
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Basic
import MockTheta.SeventeenFunctions.Defs
import MockTheta.SeventeenFunctions.MockModular
import MockTheta.SeventeenFunctions.R2Cutter
import MockTheta.HarmonicMaass.Defs
import MockTheta.FifthOrderVector.Basic

/-!
# Condition (R1) and the main corollary

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.8 Condition (R1): exponential singularities; §7.10 Condition (R3): the
Griffin–Ono–Rolen theorem; §7.11 Zwegers' vector-valued third order form.

Proves condition (R1) for all seventeen functions and Watson's `ω, ρ, ν` (`p6:thm:R1`), its sharp
form (`p6:prop:R1sharp`), Watson's Hecke-type double sum for `f` (`p6:lem:heckef`), that the
seventeen functions are holomorphic parts of harmonic Maass forms (`p6:prop:areparts`), the main
corollary that all seventeen satisfy Ramanujan's three conditions (`p6:cor:final`), and Zwegers'
vector-valued third order form (`p6:prop:zw45`).

## Main declarations
* `MockTheta.SeventeenFunctions.all_seventeen_R1` — (R1) for all twenty functions.
* `MockTheta.SeventeenFunctions.R1_sharp` — sharp (R1).
* `MockTheta.SeventeenFunctions.f_hecke` — Watson's Hecke-type double sum for `f`.
* `MockTheta.SeventeenFunctions.seventeen_areHolomorphicParts` — holomorphic parts of harmonic Maass forms on
  `Γ₁(L²)` with non-zero shadow.
* `MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock` — each of the seventeen is Eulerian, holomorphic
  on the unit disc, and satisfies (R1)–(R3) in its table normalisation and every dilated
  normalisation.
* `MockTheta.SeventeenFunctions.Third.F3_is_Zwegers2001` — Zwegers' vector-valued third order form.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.8.1`, `7.8.2`, `7.8.4`,
`7.10.2`, `7.10.9`, `7.11.1`.

Rows `7.10.1` (`p6:def:hwmf`), `7.10.3` (`p6:thm:bfpairing`), `7.10.7` (`p6:thm:gor1`) and
`7.10.8` (`p6:thm:gor2`) restate `HarmonicMaass` results (`MockTheta.HarmonicMaass.*`) and are not redeclared here.
Third order objects reuse `MockTheta.ThirdOrder.thirdOrder`, `thirdOrderVector`,
`thirdOrderCompletion`, `thirdOrderT`, and `thirdOrderS`.
-/

open Complex Real Filter Topology Matrix Set
open scoped MatrixGroups UpperHalfPlane ContDiff
open MockTheta.LerchSums (sqrtBranch casimirHalf)
open MockTheta.ThirdOrder
  (xiHalf thirdOrder thirdOrderVector thirdOrderCompletion thirdOrderT thirdOrderS)
open MockTheta.BaileyChain (qPochhammerInf)
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta scaleUHP)

namespace MockTheta.SeventeenFunctions

/-! ### Rows 7.8.1, 7.8.2, 7.8.4: Condition `(R1)` and Watson's Hecke-type series for `f` -/

/-! ### Proof of row 7.8.1 (`p6:thm:R1`) -/

section R1781

/-- Exponential singularity survives a radially bounded perturbation. -/
private lemma r1_expSing_of_bdd {u v : ℍ → ℂ} {r : ℚ}
    (hu : IsExponentialSingularityUHP u r)
    (hbd : ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ‖u (radialTau r ht) - v (radialTau r ht)‖ ≤ B) :
    IsExponentialSingularityUHP v r := by
  obtain ⟨c, t₁, hc, ht₁, hu⟩ := hu
  obtain ⟨B, t₀, ht₀, hB⟩ := hbd
  set B' := max B 0
  refine ⟨c / 2, min (min t₀ t₁) (c / (2 * (B' + 1))), by positivity,
    lt_min (lt_min ht₀ ht₁) (by positivity), fun t ht htt ↦ ?_⟩
  have htt0 : t < t₀ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_left _ _))
  have htt1 : t < t₁ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_right _ _))
  have htt2 : t < c / (2 * (B' + 1)) := lt_of_lt_of_le htt (min_le_right _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBB : B ≤ B' := le_max_left _ _
  have h1 := hu t ht htt1
  have h2 := hB t ht htt0
  set x := Real.exp (c / 2 / t)
  have hxsq : Real.exp (c / t) = x * x := by
    rw [← Real.exp_add]; congr 1; ring
  have hbig : B' + 1 ≤ c / 2 / t := by
    rw [le_div_iff₀ ht]
    rw [lt_div_iff₀ (by positivity)] at htt2
    nlinarith
  have hx : B' + 1 ≤ x := le_trans hbig (by
    have := Real.add_one_le_exp (c / 2 / t); linarith [Real.add_one_le_exp (c / 2 / t),
      show (0:ℝ) ≤ c / 2 / t by positivity])
  have htri : ‖u (radialTau r ht)‖ ≤ ‖u (radialTau r ht) - v (radialTau r ht)‖ +
      ‖v (radialTau r ht)‖ := by
    simpa using norm_add_le (u (radialTau r ht) - v (radialTau r ht)) (v (radialTau r ht))
  rw [hxsq] at h1
  nlinarith

private lemma r1_norm_ee_radial (γ : ℚ) (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ = Real.exp (-(γ : ℝ) * t) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  simp only [radialTau, UpperHalfPlane.coe_mk]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_div]
  field_simp

private lemma r1_ee_radial (r : ℚ) {t : ℝ} (ht : 0 < t) :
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

private lemma r1_normalisedH_eq (M : TwentyFn) (τ : ℍ) :
    normalisedH M.series M.gammaExp 1 M.constShift τ = M.holoPart (τ : ℂ) := by
  simp [normalisedH, TwentyFn.holoPart]

private lemma r1_maxPole_pos {E : Finset ℚ} {C : ℚ → ℂ} {ν : ℚ} (hν : ν ∈ E) (hneg : ν < 0)
    (hC : C ν ≠ 0) : 0 < maxPoleOrder E C := by
  classical
  unfold maxPoleOrder
  refine lt_of_lt_of_le (neg_pos.mpr hneg) (Finset.le_max' _ _ ?_)
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ν, ?_, rfl⟩)
  have hmem : ν ∈ E.filter (fun ν ↦ C ν ≠ 0) := Finset.mem_filter.mpr ⟨hν, hC⟩
  convert hmem

private theorem all_seventeen_R1' (M : TwentyFn) :
    Set.Infinite { r : ℚ | 0 < r ∧ r < 1 ∧
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r } ∧
    (∀ r : ℚ,
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r →
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 0) r ∧
      IsExponentialSingularity M.series (ee (r : ℂ))) ∧
    (∀ {L : ℕ}, 0 < L → M.levelK ∣ L →
      Set.Infinite { r : ℚ | 0 ≤ r ∧ r < 1 ∧
        IsExponentialSingularityUHP
          (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r }) := by
  obtain ⟨hAdm, -⟩ := normalisation_transfer M (L := M.levelK)
    (by cases M <;> simp [TwentyFn.levelK]) dvd_rfl
  obtain ⟨hLpos, hL4, hsm, hlaw, hharm, hsh, hpp, -, hbdd⟩ := hAdm
  have hinf := exists_nonconstant_principal_part hLpos hL4 (completionC M) hsm hlaw hharm hsh hpp
  -- (a)
  have hA : ∀ r : ℚ, 0 < r → r < 1 →
      (∀ (σ : SL(2, ℤ)), σ 0 0 = r.num → σ 1 0 = (r.den : ℤ) →
        ∀ (S : Finset ℚ) (p : ℚ → ℂ),
          HasFinitePrincipalPartAt (fun τ : ℍ ↦ completionC M (τ : ℂ)) σ S p →
          ∃ ν ∈ S, ν < 0 ∧ p ν ≠ 0) →
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r := by
    intro r hr0 hr1 hnc
    have hcop : Int.gcd r.num r.den = 1 := r.reduced
    -- Bezout
    obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : SL(2, ℤ), σ 0 0 = r.num ∧ σ 1 0 = (r.den : ℤ) := by
      have hb := Int.gcd_eq_gcd_ab r.num r.den
      rw [hcop] at hb
      refine ⟨⟨!![r.num, -(Int.gcdB r.num r.den); (r.den : ℤ), Int.gcdA r.num r.den], ?_⟩,
        rfl, rfl⟩
      rw [Matrix.det_fin_two_of]
      push_cast at hb ⊢
      linarith
    obtain ⟨S, p, hpS⟩ := hpp σ
    obtain ⟨ν, hνS, hνneg, hpν⟩ := hnc σ hσ0 hσ1 S p hpS
    have hμ := r1_maxPole_pos hνS hνneg hpν
    obtain ⟨hSle, ε, y₀, Cc, hε, hy₀, hCc, hrem⟩ := hpS
    have hden : (0 : ℕ) < r.den := r.den_pos
    have hRG := radial_growth_of_principal_part (fun τ : ℍ ↦ completionC M (τ : ℂ)) 1
      hden hcop σ hσ0 hσ1 S p hSle ⟨ε, y₀, Cc, hε, hy₀, hCc, fun t ht hy ↦ by
        have := hrem _ hy
        simpa [slashHalfInt, slashHalf, _root_.zpow_neg, zpow_one] using this⟩
    have hrq : ((r.num : ℚ) / (r.den : ℚ)) = r := Rat.num_div_den r
    obtain ⟨-, hposμ, -⟩ := hRG
    have hgrow := (hposμ hμ).2
    set μ := maxPoleOrder S p
    have hκ : 0 < 4 * π ^ 2 * (μ : ℝ) / (r.den : ℝ) ^ 2 := by
      have : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
      positivity
    obtain ⟨t₀, ht₀, hg⟩ := hgrow _ (half_lt_self hκ)
    have hE : IsExponentialSingularityUHP (fun τ : ℍ ↦ completionC M (τ : ℂ)) r := by
      refine ⟨_, t₀, half_pos hκ, ht₀, fun t ht htt ↦ ?_⟩
      have := hg t ht htt
      rw [hrq] at this
      exact this
    refine r1_expSing_of_bdd hE ?_
    obtain ⟨B, t₁, ht₁, hB⟩ := hbdd r
    refine ⟨B, t₁, ht₁, fun t ht htt ↦ ?_⟩
    rw [r1_normalisedH_eq]
    exact hB t ht htt
  have hAset : Set.Infinite { r : ℚ | 0 < r ∧ r < 1 ∧
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r } :=
by
    refine Set.Infinite.mono ?_ hinf
    rintro r ⟨h0, h1, hnc⟩
    exact ⟨h0, h1, hA r h0 h1 hnc⟩
  refine ⟨hAset, ?_, ?_⟩
  · -- (b)
    intro r hr
    have hB0 : IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 0) r := by
      refine r1_expSing_of_bdd hr ⟨‖M.constShift‖ * Real.exp |(M.gammaExp : ℝ)|, 1, one_pos,
        fun t ht htt ↦ ?_⟩
      have heq : normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht) -
          normalisedH M.series M.gammaExp 1 0 (radialTau r ht) =
          -(ee ((M.gammaExp : ℂ) * ((radialTau r ht : ℍ) : ℂ)) * M.constShift) := by
        simp only [normalisedH]; ring
      rw [heq, norm_neg, norm_mul, r1_norm_ee_radial, mul_comm]
      gcongr
      have : -(M.gammaExp : ℝ) ≤ |(M.gammaExp : ℝ)| := neg_le_abs _
      nlinarith [abs_nonneg (M.gammaExp : ℝ)]
    refine ⟨hB0, ?_⟩
    obtain ⟨c, t₁, hc, ht₁, hc1⟩ := hB0
    set g : ℝ := |(M.gammaExp : ℝ)|
    refine ⟨c / 2, min (min t₁ 1) (c / (2 * (g + 1))), half_pos hc,
      lt_min (lt_min ht₁ one_pos) (by positivity), fun t ht htt ↦ ?_⟩
    have htt1 : t < t₁ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_left _ _))
    have htt2 : t < 1 := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_right _ _))
    have htt3 : t < c / (2 * (g + 1)) := lt_of_lt_of_le htt (min_le_right _ _)
    have h1 := hc1 t ht htt1
    have hval : normalisedH M.series M.gammaExp 1 0 (radialTau r ht) =
        ee ((M.gammaExp : ℂ) * ((radialTau r ht : ℍ) : ℂ)) *
          M.series (ee (r : ℂ) * cexp (-(t : ℂ))) := by
      simp only [normalisedH, sub_zero]
      rw [r1_ee_radial]
    rw [hval, norm_mul, r1_norm_ee_radial] at h1
    have hg0 : 0 ≤ g := abs_nonneg _
    have hle : Real.exp (-(M.gammaExp : ℝ) * t) ≤ Real.exp g := by
      apply Real.exp_le_exp.mpr
      have : -(M.gammaExp : ℝ) ≤ g := neg_le_abs _
      nlinarith
    have hbig : g ≤ c / 2 / t := by
      rw [le_div_iff₀ ht]
      rw [lt_div_iff₀ (by positivity)] at htt3
      nlinarith
    have hexp : Real.exp (c / t) = Real.exp (c / 2 / t) * Real.exp (c / 2 / t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hge : Real.exp g ≤ Real.exp (c / 2 / t) := Real.exp_le_exp.mpr hbig
    have hpos : 0 < Real.exp (c / 2 / t) := Real.exp_pos _
    set y := ‖M.series (ee (r : ℂ) * cexp (-(t : ℂ)))‖
    have hy0 : 0 ≤ y := norm_nonneg _
    -- exp(c/t) ≤ e^{-γt} y ≤ e^g y
    have h2 : Real.exp (c / 2 / t) * Real.exp (c / 2 / t) ≤ Real.exp (c / 2 / t) * y := by
      rw [← hexp]
      calc Real.exp (c / t) ≤ Real.exp (-(M.gammaExp : ℝ) * t) * y := h1
        _ ≤ Real.exp g * y := by gcongr
        _ ≤ Real.exp (c / 2 / t) * y := by gcongr
    exact le_of_mul_le_mul_left h2 hpos
  · -- (c)
    intro L hL hKL
    have hLq : (0 : ℚ) < L := by exact_mod_cast hL
    have hiff := (normalisation_transfer M hL hKL).2.2.1
    have := hAset.to_subtype
    refine Set.infinite_of_injective_forall_mem (f := fun r : {r : ℚ // 0 < r ∧ r < 1 ∧
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r} ↦
        (r : ℚ) / L) ?_ ?_
    · intro a b hab
      apply Subtype.ext
      simp only at hab
      exact (div_left_inj₀ hLq.ne').mp hab
    · rintro ⟨r, hr0, hr1, hr⟩
      refine ⟨div_nonneg hr0.le hLq.le, ?_, ?_⟩
      · rw [div_lt_one hLq]
        have : (1 : ℚ) ≤ L := by exact_mod_cast hL
        linarith
      · rw [hiff]
        simpa [mul_div_cancel₀ _ hLq.ne'] using hr



end R1781

/-- **Theorem 7.8.1** (`p6:thm:R1`). Condition `(R1)` holds for all 20 functions `M : TwentyFn`:
(a) infinitely many rationals `r ∈ (0, 1)` are exponential singularities of `h_M` (normalisation
`(γ, 1)`);
(b) the same roots of unity are exponential singularities of `q^γ M(q)` and of `M` itself;
(c) `(R1)` also holds in every dilated normalisation `(L γ, L)` with `M.levelK ∣ L`. -/
theorem all_seventeen_R1 (M : TwentyFn) :
    Set.Infinite { r : ℚ | 0 < r ∧ r < 1 ∧
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r } ∧
    (∀ r : ℚ,
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r →
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 0) r ∧
      IsExponentialSingularity M.series (ee (r : ℂ))) ∧
    (∀ {L : ℕ}, 0 < L → M.levelK ∣ L →
      Set.Infinite { r : ℚ | 0 ≤ r ∧ r < 1 ∧
        IsExponentialSingularityUHP
          (normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift) r }) := by
  exact all_seventeen_R1' M

/-! ### Proof of row 7.8.2 (`p6:prop:R1sharp`) -/

section R1S782

section S2
open Filter Topology

private lemma s2_ratio {u v a : ℝ → ℝ} {B : ℝ}
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) atTop) (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), |u t - a t * v t| ≤ B) :
    Tendsto (fun t ↦ u t / v t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h0 : Tendsto (fun t ↦ (u t - a t * v t) / v t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun t ↦ B / v t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hv.const_div_atTop B
    have hinv' : Tendsto (fun t ↦ |B| / v t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hv.const_div_atTop |B|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv'
    filter_upwards [hb, hv.eventually_gt_atTop 0] with t h1 h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    exact (div_le_div_iff_of_pos_right h2).mpr (h1.trans (le_abs_self B))
  have := ha.add h0
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0] with t h2
  field_simp
  ring

private lemma s2_tlog {u v : ℝ → ℝ} {κ : ℝ}
    (hr : Tendsto (fun t ↦ u t / v t) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < v t)
    (hl : Tendsto (fun t ↦ t * Real.log (v t)) (𝓝[>] (0 : ℝ)) (𝓝 κ)) :
    Tendsto (fun t ↦ t * Real.log (u t)) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t / v t :=
    hr.eventually (lt_mem_nhds one_pos)
  have hlog : Tendsto (fun t ↦ Real.log (u t / v t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at this
    exact this
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := (ht.mul hlog).add hl
  rw [zero_mul, zero_add] at this
  refine this.congr' ?_
  filter_upwards [hpos, hv] with t h1 h2
  have hu : 0 < u t := by
    have := mul_pos h1 h2; rwa [div_mul_cancel₀ _ h2.ne'] at this
  rw [Real.log_div hu.ne' h2.ne']
  ring

private lemma s2_exp_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (c / t)) (𝓝[>] (0 : ℝ)) atTop := by
  have := Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  refine this.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [div_eq_mul_inv]

end S2

section S2b

private lemma s2_completionC_eq (M : TwentyFn) (τ : ℍ) :
    completionC M (τ : ℂ) = completion M τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  simp only [completionC, h, dite_true]

private lemma s2_normalisedH_eq (M : TwentyFn) (τ : ℍ) :
    normalisedH M.series M.gammaExp 1 M.constShift τ = M.holoPart (τ : ℂ) := by
  simp [normalisedH, TwentyFn.holoPart]

private lemma s2_norm_ee_radial (γ : ℚ) (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ‖ee ((γ : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ = Real.exp (-(γ : ℝ) * t) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  simp only [radialTau, UpperHalfPlane.coe_mk]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_div]
  field_simp

private lemma s2_ee_radial (r : ℚ) {t : ℝ} (ht : 0 < t) :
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

private lemma s2_pole_ne {E : Finset ℚ} {C : ℚ → ℂ} (hμ : 0 < maxPoleOrder E C) :
    C (-maxPoleOrder E C) ≠ 0 := by
  classical
  have hm := Finset.max'_mem
    (insert (0 : ℚ) ((E.filter (fun ν ↦ C ν ≠ 0)).image (fun ν ↦ -ν)))
    (Finset.insert_nonempty _ _)
  have heq : maxPoleOrder E C = (insert (0 : ℚ) ((E.filter (fun ν ↦ C ν ≠ 0)).image
      (fun ν ↦ -ν))).max' (Finset.insert_nonempty _ _) := by
    unfold maxPoleOrder; congr
  rw [← heq] at hm
  rcases Finset.mem_insert.mp hm with h0 | hm
  · exact absurd h0 hμ.ne'
  · obtain ⟨ν, hν, hνeq⟩ := Finset.mem_image.mp hm
    rw [← hνeq, neg_neg]
    exact (Finset.mem_filter.mp hν).2

end S2b

private theorem R1_sharp' (M : TwentyFn) {h : ℤ} {k : ℕ} (hk : 0 < k) (hcop : Int.gcd h k = 1)
    (σ : SL(2, ℤ)) (hσ0 : σ 0 0 = h) (hσ1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (C : ℚ → ℂ)
    (hpp : HasFinitePrincipalPartAt (completion M) σ E C) :
    let μ : ℚ := maxPoleOrder E C
    let κ : ℝ := 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2
    let hM : ℍ → ℂ := normalisedH M.series M.gammaExp 1 M.constShift
    (0 < μ →
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * Real.sqrt (2 * π / ((k : ℝ) * t)) * Real.exp (κ / t))
        else 0) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        t * Real.log ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖
        else 0) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun t : ℝ ↦
        t * Real.log ‖M.series (ee ((h : ℂ) / (k : ℂ)) * cexp (-(t : ℂ)))‖)
        (𝓝[>] 0) (𝓝 κ)) ∧
    (μ = 0 →
      (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-(1 / 2 : ℝ))) ∧
      ¬IsExponentialSingularityUHP hM ((h : ℚ) / (k : ℚ))) := by
  intro μ κ hM
  classical
  set r : ℚ := (h : ℚ) / (k : ℚ) with hr
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hAdm, -⟩ := normalisation_transfer M (L := M.levelK)
    (by cases M <;> simp [TwentyFn.levelK]) dvd_rfl
  obtain ⟨-, -, -, -, -, -, -, -, hbdd⟩ := hAdm
  obtain ⟨B, t₁, ht₁, hB⟩ := hbdd r
  have hHF : ∀ (t : ℝ) (ht : 0 < t), t < t₁ →
      |‖hM (radialTau r ht)‖ - ‖completion M (radialTau r ht)‖| ≤ B := by
    intro t ht htt
    have := hB t ht htt
    rw [s2_completionC_eq, ← s2_normalisedH_eq] at this
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans this
  obtain ⟨hSle, ε, y₀, Cc, hε, hy₀, hCc, hrem⟩ := hpp
  have hRG := radial_growth_of_principal_part (completion M) 1 hk hcop σ hσ0 hσ1 E C hSle
    ⟨ε, y₀, Cc, hε, hy₀, hCc, fun t ht hy ↦ by
        have := hrem _ hy
        simpa [slashHalfInt, slashHalf, _root_.zpow_neg, zpow_one] using this⟩
  obtain ⟨-, hposμ, hzero⟩ := hRG
  set Fn : ℝ → ℝ := fun t ↦ if ht : 0 < t then ‖completion M (radialTau r ht)‖ else 0
    with hFn
  set Hn : ℝ → ℝ := fun t ↦ if ht : 0 < t then ‖hM (radialTau r ht)‖ else 0 with hHn
  have hFHev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Hn t - 1 * Fn t| ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT ht₁] with t ⟨h0, h1⟩
    simp only [Hn, Fn, h0, dite_true, one_mul]
    exact hHF t h0 h1
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨hratio, hlow⟩ := hposμ hμ
    have hC : C (-μ) ≠ 0 := s2_pole_ne hμ
    have hμR : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
    have hκ : 0 < κ := by positivity
    obtain ⟨t₀, ht₀, hg⟩ := hlow (κ / 2) (half_lt_self hκ)
    have hFtop : Tendsto Fn (𝓝[>] (0 : ℝ)) atTop := by
      refine tendsto_atTop_mono' _ ?_ (s2_exp_atTop (half_pos hκ))
      filter_upwards [Ioo_mem_nhdsGT ht₀] with t ⟨h0, h1⟩
      simp only [Fn, h0, dite_true]
      exact hg t h0 h1
    have hHF1 : Tendsto (fun t ↦ Hn t / Fn t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      s2_ratio hFtop tendsto_const_nhds hFHev
    have hHtop : Tendsto Hn (𝓝[>] (0 : ℝ)) atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-B) hFtop)
      filter_upwards [hFHev] with t ht
      have := (abs_le.mp ht).1
      linarith
    set D : ℝ → ℝ := fun t ↦
      ‖C (-μ)‖ * Real.sqrt (2 * π / ((k : ℝ) * t)) * Real.exp (κ / t) with hD
    have hDpos : ∀ t : ℝ, 0 < t → 0 < D t := by
      intro t ht
      have : 0 < 2 * π / ((k : ℝ) * t) := by positivity
      have : 0 < ‖C (-μ)‖ := norm_pos_iff.mpr hC
      simp only [D]
      positivity
    have hFD : Tendsto (fun t ↦ Fn t / D t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine hratio.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
      simp only [Fn, D, κ, μ, h0, dite_true]
      rw [Real.sqrt_eq_rpow, show (((1 : ℤ) : ℝ) / 2) = 1 / 2 by norm_num, div_div]
    have hHD : Tendsto (fun t ↦ Hn t / D t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := hHF1.mul hFD
      rw [one_mul] at this
      refine this.congr' ?_
      filter_upwards [hFtop.eventually_gt_atTop 0] with t h
      field_simp
    have hlogD : Tendsto (fun t ↦ t * Real.log (D t)) (𝓝[>] (0 : ℝ)) (𝓝 κ) := by
      set a := Real.log ‖C (-μ)‖
      set b := Real.log (2 * π) - Real.log (k : ℝ)
      have hcont : Continuous (fun t : ℝ ↦ t * a + (t * b - t * Real.log t) / 2 + κ) := by
        have := Real.continuous_mul_log
        fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [zero_mul, Real.log_zero, mul_zero, sub_zero, zero_div, add_zero,
        zero_add] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
      have hCn : 0 < ‖C (-μ)‖ := norm_pos_iff.mpr hC
      have hx : 0 < 2 * π / ((k : ℝ) * t) := by positivity
      simp only [D]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hCn.ne'
        (Real.sqrt_pos.mpr hx).ne', Real.log_exp, Real.log_sqrt hx.le,
        Real.log_div (by positivity) (by positivity), Real.log_mul hkR.ne' h0.ne']
      field_simp
      ring
    have hlogH := s2_tlog hHD (eventually_mem_nhdsWithin.mono hDpos) hlogD
    have hMs : Tendsto (fun t : ℝ ↦
        t * Real.log ‖M.series (ee ((h : ℂ) / (k : ℂ)) * cexp (-(t : ℂ)))‖)
        (𝓝[>] 0) (𝓝 κ) := by
      have ha : Tendsto (fun t : ℝ ↦ Real.exp ((M.gammaExp : ℝ) * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have : Continuous (fun t : ℝ ↦ Real.exp ((M.gammaExp : ℝ) * t)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      refine s2_tlog (v := Hn) (s2_ratio (B := ‖M.constShift‖) hHtop ha ?_)
        (hHtop.eventually_gt_atTop 0) hlogH
      filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
      simp only [Hn, h0, dite_true, hM, normalisedH]
      rw [norm_mul, s2_norm_ee_radial, s2_ee_radial, ← mul_assoc, ← Real.exp_add,
        show (M.gammaExp : ℝ) * t + -(M.gammaExp : ℝ) * t = 0 by ring, Real.exp_zero, one_mul]
      have hee : ee ((r : ℚ) : ℂ) = ee ((h : ℂ) / (k : ℂ)) := by
        rw [hr]; push_cast; rfl
      rw [hee]
      set x := M.series (ee ((h : ℂ) / (k : ℂ)) * cexp (-(t : ℂ)))
      have := abs_norm_sub_norm_le x (x - M.constShift)
      simpa using this
    refine ⟨?_, ?_, hMs⟩
    · refine hHD.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
      simp only [Hn, D, h0, dite_true]
    · refine hlogH.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
      simp only [Hn, h0, dite_true]
  · obtain ⟨B', t₂, ht₂, hB'⟩ := hzero hμ
    have hbound : ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-(1 / 2 : ℝ)) := by
      refine ⟨B' + |B|, min (min t₁ t₂) 1, lt_min (lt_min ht₁ ht₂) one_pos,
        fun t ht htt ↦ ?_⟩
      have h1 : t < t₁ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_left _ _))
      have h2 : t < t₂ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_right _ _))
      have h3 : t < 1 := lt_of_lt_of_le htt (min_le_right _ _)
      have hF := hB' t ht h2
      have hH := (abs_le.mp (hHF t ht h1)).2
      have hge : 1 ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h3.le (by norm_num)
      have hlam : (((1 : ℤ) : ℝ) / 2) = 1 / 2 := by norm_num
      simp only [hlam] at hF
      have : |B| ≤ |B| * t ^ (-(1 / 2 : ℝ)) := le_mul_of_one_le_right (abs_nonneg _) hge
      have : B ≤ |B| := le_abs_self B
      change ‖hM (radialTau r ht)‖ ≤ _
      nlinarith
    refine ⟨hbound, ?_⟩
    rintro ⟨c, t₃, hc, ht₃, hexp⟩
    obtain ⟨B'', t₄, ht₄, hB''⟩ := hbound
    set A := |B''| + 1
    have hA : 0 < A := by positivity
    set t := min (min t₃ t₄) (min 1 (c ^ 2 / (2 * A))) / 2 with ht_def
    have hm : 0 < min (min t₃ t₄) (min 1 (c ^ 2 / (2 * A))) :=
      lt_min (lt_min ht₃ ht₄) (lt_min one_pos (by positivity))
    have ht : 0 < t := half_pos hm
    have htm : t < min (min t₃ t₄) (min 1 (c ^ 2 / (2 * A))) := half_lt_self hm
    have h3 : t < t₃ := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_left _ _))
    have h4 : t < t₄ := lt_of_lt_of_le htm (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1 : t < 1 := lt_of_lt_of_le htm (le_trans (min_le_right _ _) (min_le_left _ _))
    have h5 : t < c ^ 2 / (2 * A) :=
      lt_of_lt_of_le htm (le_trans (min_le_right _ _) (min_le_right _ _))
    have e1 := hexp t ht h3
    have e2 := hB'' t ht h4
    have hrp : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1.le (by norm_num)
    rw [Real.rpow_neg_one] at hrp
    have hrp0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / t by positivity)
    have hup : B'' * t ^ (-(1 / 2 : ℝ)) ≤ A * t⁻¹ := by
      calc B'' * t ^ (-(1 / 2 : ℝ)) ≤ |B''| * t ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact le_abs_self _
        _ ≤ A * t⁻¹ := by gcongr; linarith
    have key : (c / t) ^ 2 / 2 ≤ A * t⁻¹ := by
      have : 0 ≤ c / t := by positivity
      linarith
    rw [div_pow, lt_div_iff₀ (by positivity)] at *
    rw [div_div, div_le_iff₀ (by positivity)] at key
    have : A * t⁻¹ * (t ^ 2 * 2) = 2 * A * t := by field_simp
    rw [this] at key
    nlinarith

end R1S782

/-- **Proposition 7.8.2** (`p6:prop:R1sharp`). Sharp form of `(R1)`: at every rational `h / k`
(`k ≥ 1`, `gcd(h, k) = 1`) with `σ = !![h, b; k, d] ∈ SL(2, ℤ)` and principal part
`P_{h/k}(w) = ∑_{ν ∈ E} C(ν) e(ν w)` of `ĥ_M` at `σ`, putting
`μ = max({0} ∪ {-ν : C(ν) ≠ 0})` and `κ = 4 π² μ / k²`:
(a) if `μ > 0`, `|h_M(τ_t)| ~ |C(-μ)| √(2π / (k t)) exp(κ / t)` and `t log |h_M(τ_t)| → κ`;
(b) if `μ = 0`, `|h_M(τ_t)| = O(t^{-1/2})` and `h / k` is not an exponential singularity. -/
theorem R1_sharp (M : TwentyFn) {h : ℤ} {k : ℕ} (hk : 0 < k) (hcop : Int.gcd h k = 1)
    (σ : SL(2, ℤ)) (hσ0 : σ 0 0 = h) (hσ1 : σ 1 0 = (k : ℤ))
    (E : Finset ℚ) (C : ℚ → ℂ)
    (hpp : HasFinitePrincipalPartAt (completion M) σ E C) :
    let μ : ℚ := maxPoleOrder E C
    let κ : ℝ := 4 * π ^ 2 * (μ : ℝ) / (k : ℝ) ^ 2
    let hM : ℍ → ℂ := normalisedH M.series M.gammaExp 1 M.constShift
    (0 < μ →
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖ /
          (‖C (-μ)‖ * Real.sqrt (2 * π / ((k : ℝ) * t)) * Real.exp (κ / t))
        else 0) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        t * Real.log ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖
        else 0) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun t : ℝ ↦
        t * Real.log ‖M.series (ee ((h : ℂ) / (k : ℂ)) * cexp (-(t : ℂ)))‖)
        (𝓝[>] 0) (𝓝 κ)) ∧
    (μ = 0 →
      (∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖hM (radialTau ((h : ℚ) / (k : ℚ)) ht)‖ ≤ B * t ^ (-(1 / 2 : ℝ))) ∧
      ¬IsExponentialSingularityUHP hM ((h : ℚ) / (k : ℚ))) := by
  exact R1_sharp' M hk hcop σ hσ0 hσ1 E C hpp

/-- **Lemma 7.8.4** (`p6:lem:heckef`). Watson's Hecke-type series for `f(q)` (`‖q‖ < 1`):
`f(q) = 2 / (q; q)_∞ · ∑_{n ∈ ℤ} (-1)^n q^{n(3n+1)/2} / (1 + q^n)
      = 2 / (q; q)_∞ · (1/2 + 2 ∑_{m ≥ 1} (-1)^m q^{m(3m+1)/2} / (1 + q^m))`. -/
theorem f_hecke {q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n)‖) ∧
    thirdOrder .f q =
      2 / qPochhammerInf q q *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n) ∧
    thirdOrder .f q =
      2 / qPochhammerInf q q *
        ((1 / 2 : ℂ) +
          2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (3 * (m + 1) + 1) / 2) /
            (1 + q ^ (m + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero_int : ∀ n : ℤ, n ≠ 0 →
        (-1 : ℂ) ^ n * (0 : ℂ) ^ (n * (3 * n + 1) / 2) / (1 + (0 : ℂ) ^ n) = 0 := by
      intro n hn
      have hexp : n * (3 * n + 1) / 2 ≠ 0 := by
        have heven : ∃ u : ℤ, n * (3 * n + 1) = 2 * u := by
          rcases Int.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (3 * n + 1), by rw [ht]; ring⟩
          · exact ⟨n * (3 * t + 2), by rw [ht]; ring⟩
        obtain ⟨u, hu⟩ := heven
        have hpos : 0 < n * (3 * n + 1) := by
          rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
        rw [hu]; omega
      rw [_root_.zero_zpow _ hexp, mul_zero, zero_div]
    have hsum : Summable (fun n : ℤ ↦
        ‖(-1 : ℂ) ^ n * (0 : ℂ) ^ (n * (3 * n + 1) / 2) / (1 + (0 : ℂ) ^ n)‖) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      rw [hzero_int n hn, norm_zero]
    have htsum_int :
        (∑' n : ℤ, (-1 : ℂ) ^ n * (0 : ℂ) ^ (n * (3 * n + 1) / 2) / (1 + (0 : ℂ) ^ n)) =
          (1 / 2 : ℂ) := by
      rw [tsum_eq_single (0 : ℤ) (fun n hn ↦ hzero_int n hn)]
      norm_num
    have htsum_nat :
        (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (0 : ℂ) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) /
          (1 + (0 : ℂ) ^ (m + 1))) = 0 := by
      have hfn : (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * (0 : ℂ) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) /
          (1 + (0 : ℂ) ^ (m + 1))) = fun _ ↦ 0 := by
        funext m
        have hexp : (m + 1) * (3 * (m + 1) + 1) / 2 ≠ 0 := by
          have : 2 ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
          omega
        rw [zero_pow hexp, mul_zero, zero_div]
      rw [hfn, tsum_zero]
    have hf0 : thirdOrder .f 0 = 1 := by
      rw [thirdOrder, tsum_eq_single (0 : ℕ)]
      · simp [MockTheta.ThirdOrder.thirdOrderTerm, MockTheta.BaileyChain.qPochhammer]
      · intro n hn
        simp only [MockTheta.ThirdOrder.thirdOrderTerm]
        have hsq : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
        rw [zero_pow hsq, zero_div]
    have hp0 : qPochhammerInf (0 : ℂ) 0 = 1 := by
      simp [qPochhammerInf]
    refine ⟨hsum, ?_, ?_⟩
    · rw [hf0, hp0, htsum_int]; norm_num
    · rw [hf0, hp0, htsum_nat]; norm_num
  · have hq0' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    obtain ⟨hsum, hf⟩ := MockTheta.ThirdOrder.f_eq_appellLerch hq0' hq1
    refine ⟨hsum, hf, ?_⟩
    rw [hf]
    congr 1
    let a : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n)
    have ha : Summable a := hsum.of_norm
    have hpos_sum : Summable (fun m : ℕ ↦ a (m + 1 : ℤ)) :=
      ha.comp_injective (fun m₁ m₂ h ↦ by omega)
    have hneg_sum : Summable (fun m : ℕ ↦ a (-(m + 1 : ℤ))) :=
      ha.comp_injective (fun m₁ m₂ h ↦ by omega)
    have ha_symm : ∀ m : ℕ, a (-(m + 1 : ℤ)) = a (m + 1 : ℤ) := by
      intro m
      dsimp only [a]
      set k : ℕ := m + 1
      have hk_cast : (m : ℤ) + 1 = (k : ℤ) := by push_cast [k]; rfl
      rw [hk_cast]
      have hk_ne : q ^ k ≠ 0 := pow_ne_zero k hq0
      have hpow1 : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ (k : ℤ) := by
        rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have hexp : (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) / 2 =
          (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (k : ℤ) := by
        have heven : (2 : ℤ) ∣ (k : ℤ) * (3 * (k : ℤ) + 1) := by
          rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (3 * (k : ℤ) + 1), by rw [ht]; ring⟩
          · exact ⟨(k : ℤ) * (3 * t + 2), by rw [ht]; ring⟩
        obtain ⟨u, hu⟩ := heven
        have hnum : (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) = 2 * (u - (k : ℤ)) := by
          linear_combination hu
        rw [hnum, hu]
        omega
      rw [hpow1, hexp, zpow_sub₀ hq0, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      have hden : 1 + q ^ k ≠ 0 := by
        intro h
        have h1 : ‖q‖ ^ k = 1 := by
          rw [← norm_pow, show q ^ k = -1 by linear_combination h]; simp
        have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by positivity)
        linarith
      have hden' : 1 + (q ^ k)⁻¹ ≠ 0 := by
        intro h
        apply hden
        have := congrArg (· * q ^ k) h
        field_simp [hk_ne] at this
        linear_combination this
      field_simp [hk_ne, hden, hden']
      rw [add_comm (q ^ k) 1, div_self hden]
    have ha_nat : ∀ m : ℕ,
        a (m + 1 : ℤ) =
          (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (3 * (m + 1) + 1) / 2) / (1 + q ^ (m + 1)) := by
      intro m
      dsimp only [a]
      have hexp : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) + 1) / 2 =
          (((m + 1) * (3 * (m + 1) + 1) / 2 : ℕ) : ℤ) := by
        push_cast; norm_cast
      have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hm1, zpow_natCast, zpow_natCast, hexp, zpow_natCast]
    have hsplit : ∑' n : ℤ, a n = a 0 + ∑' m : ℕ, a (m + 1 : ℤ) + ∑' m : ℕ, a (-(m + 1 : ℤ)) := by
      have hnat_sum : Summable (fun n : ℕ ↦ a (n : ℤ)) :=
        ha.comp_injective (fun n₁ n₂ h ↦ by omega)
      have hrec_eq : (fun b : ℤ ↦ Int.rec (fun n : ℕ ↦ a (n : ℤ))
          (fun m : ℕ ↦ a (-(m + 1 : ℤ))) b) = a := by
        funext b
        cases b with
        | ofNat n => rfl
        | negSucc m => rfl
      have h1 : ∑' n : ℤ, a n = ∑' n : ℕ, a (n : ℤ) + ∑' m : ℕ, a (-(m + 1 : ℤ)) := by
        rw [← hrec_eq]
        exact (hnat_sum.hasSum.int_rec hneg_sum.hasSum).tsum_eq
      have h2 : ∑' n : ℕ, a (n : ℤ) = a 0 + ∑' m : ℕ, a (m + 1 : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hnat_sum.tsum_eq_zero_add
      rw [h1, h2]
    change ∑' n : ℤ, a n = _
    rw [hsplit]
    have ha0 : a 0 = 1 / 2 := by simp [a]; norm_num
    rw [ha0]
    simp_rw [ha_symm, ha_nat]
    ring

/-! ### Rows 7.10.1–7.10.3, 7.10.7–7.10.9: Harmonic weak Maass forms, pairing, and `(R3)` -/

/-! Row `7.10.1` (`p6:def:hwmf`) is a restatement of `HarmonicMaass` (`MockTheta.HarmonicMaass.HarmonicMaassForm`;
general finite-index case `MockTheta.HarmonicMaass.harmonicSpace`; weakly holomorphic forms
`MockTheta.HarmonicMaass.WeaklyHolomorphicForm`) and is not redeclared here. -/

/-! ### Proof of row 7.10.2 (`p6:prop:areparts`) -/

section AP7102

section AreParts
open MeasureTheory
open scoped ComplexConjugate
open MockTheta.LerchSums (verticalRayIntegral)

private lemma ap_sqrtB_ofReal {r : ℝ} (hr : 0 < r) : sqrtBranch (r : ℂ) = (Real.sqrt r : ℂ) :=
  MockTheta.LerchSums.sqrtBranch_eq_of_sq (by simp [Real.sqrt_pos.2 hr])
    (by rw [← ofReal_pow, Real.sq_sqrt hr.le])

/-- Dilation of the period integral. -/
private lemma periodStar_dilate (g : ℂ → ℂ) {L : ℝ} (hL : 0 < L) {τ : ℂ} (hτ : 0 < τ.im) :
    periodStar g ((L : ℂ) * τ) =
      periodStar (fun z ↦ (Real.sqrt L : ℂ) * g ((L : ℂ) * z)) τ := by
  unfold periodStar holoConj verticalRayIntegral
  congr 2
  set G : ℝ → ℂ := fun s ↦ conj (g (-conj (-conj ((L : ℂ) * τ) + s * I))) /
    sqrtBranch (-I * (-conj ((L : ℂ) * τ) + s * I + (L : ℂ) * τ)) with hG
  have hsL : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.2 hL
  have key : ∀ t ∈ Ioi (0 : ℝ),
      conj ((Real.sqrt L : ℂ) * g ((L : ℂ) * -conj (-conj τ + t * I))) /
        sqrtBranch (-I * (-conj τ + t * I + τ)) = (L : ℂ) * G (L * t) := by
    intro t ht
    have ht : 0 < t := ht
    have hpos : 0 < 2 * τ.im + t := by linarith
    have e1 : -I * (-conj τ + t * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have e2 : -I * (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I + (L : ℂ) * τ) =
        ((L * (2 * τ.im + t) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have e3 : -conj (-conj ((L : ℂ) * τ) + ((L * t : ℝ) : ℂ) * I) =
        (L : ℂ) * -conj (-conj τ + t * I) := by
      apply Complex.ext <;> simp; ring
    simp only [hG]
    rw [e1, e2, e3, ap_sqrtB_ofReal hpos, ap_sqrtB_ofReal (by positivity),
      Real.sqrt_mul hL.le, map_mul, conj_ofReal]
    have h1 : (Real.sqrt (2 * τ.im + t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
    have h2 : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast hsL.ne'
    have hsq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = L := by
      rw [← ofReal_mul, Real.mul_self_sqrt hL.le]
    push_cast
    field_simp
    rw [← hsq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 hL]
  simp only [mul_zero, Complex.real_smul]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

end AreParts

private theorem seventeen_areHolomorphicParts' (M : SeventeenFn) {L : ℕ} (hLpos : 0 < L)
    (hKL : M.levelK ∣ L) :
    let M20 : TwentyFn := TwentyFn.ofSeventeen M
    let F : ℂ → ℂ := fun z ↦ completionC M20 ((L : ℂ) * z)
    (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
    F ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    (∀ τ : ℍ, F (τ : ℂ) =
      normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift τ +
        periodStar (fun z ↦ (Real.sqrt L : ℂ) * shadowFn M20 ((L : ℂ) * z)) (τ : ℂ)) ∧
    (∃ τ : ℍ, xiHalf F (τ : ℂ) ≠ 0) := by
  intro M20 F
  have hK : (TwentyFn.ofSeventeen M).levelK = M.levelK := by cases M <;> rfl
  have hγ : (TwentyFn.ofSeventeen M).gammaExp = M.gammaExp := by cases M <;> rfl
  have hc : (TwentyFn.ofSeventeen M).constShift = M.constShift := by cases M <;> rfl
  have hKL' : M20.levelK ∣ L := by rw [show M20 = TwentyFn.ofSeventeen M from rfl, hK]; exact hKL
  obtain ⟨h1, h2, -, h4, -⟩ := completion_dilate_mem_H M20 hLpos hKL'
  refine ⟨?_, h2, fun τ ↦ ?_, h4⟩
  · obtain ⟨z, hz⟩ := h1
    exact ⟨z, by rw [← hγ]; exact hz⟩
  have hLτ : 0 < ((L : ℂ) * (τ : ℂ)).im := by
    have : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
    simpa [Complex.mul_im] using mul_pos this τ.im_pos
  have hF : F (τ : ℂ) = completion M20 (scaleUHP L hLpos τ) := by
    simp only [F, completionC, dite_eq_left hLτ]; rfl
  rw [hF, (all_seventeen_mockModular M20).2.1]
  have hdil := periodStar_dilate (shadowFn M20) (L := (L : ℝ)) (Nat.cast_pos.mpr hLpos)
    τ.im_pos
  push_cast at hdil
  have hsc : ((scaleUHP L hLpos τ : ℍ) : ℂ) = (L : ℂ) * (τ : ℂ) := rfl
  rw [hsc, hdil, add_left_inj]
  show (TwentyFn.ofSeventeen M).holoPart _ = _
  have hq : ‖ee ((L : ℂ) * (τ : ℂ))‖ < 1 := by
    unfold ee; rw [Complex.norm_exp]
    have : (2 * π * I * ((L : ℂ) * (τ : ℂ))).re = -(2 * π * ((L : ℂ) * (τ : ℂ)).im) := by
      simp [mul_re]
    rw [this]
    have h2 := Real.pi_pos
    calc Real.exp (-(2 * π * ((L : ℂ) * (τ : ℂ)).im)) < Real.exp 0 :=
          Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  unfold TwentyFn.holoPart normalisedH
  rw [TwentyFn.series_ofSeventeen M hq, hγ, hc]
  congr 2
  push_cast
  ring


end AP7102

/-- **Proposition 7.10.2** (`p6:prop:areparts`). For every `M : SeventeenFn` and every positive
multiple `L` of `M.levelK`, with integers `γ_L = L γ` and `δ_L = L`,
`q^{γ_L} (M(q^{δ_L}) - c_M)` is the holomorphic part of the harmonic weak Maass form
`F(τ) = ĥ_M(L τ) ∈ H_{1/2}(Γ₁(L²))`, whose non-holomorphic part is the period integral of a
non-zero unary theta shadow. -/
theorem seventeen_areHolomorphicParts (M : SeventeenFn) {L : ℕ} (hLpos : 0 < L)
    (hKL : M.levelK ∣ L) :
    let M20 : TwentyFn := TwentyFn.ofSeventeen M
    let F : ℂ → ℂ := fun z ↦ completionC M20 ((L : ℂ) * z)
    (∃ z : ℤ, (L : ℚ) * M.gammaExp = (z : ℚ)) ∧
    F ∈ MockTheta.HarmonicMaass.HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    (∀ τ : ℍ, F (τ : ℂ) =
      normalisedH M.series ((L : ℚ) * M.gammaExp) L M.constShift τ +
        periodStar (fun z ↦ (Real.sqrt L : ℂ) * shadowFn M20 ((L : ℂ) * z)) (τ : ℂ)) ∧
    (∃ τ : ℍ, xiHalf F (τ : ℂ) ≠ 0) := by
  exact seventeen_areHolomorphicParts' M hLpos hKL

/-! Row `7.10.3` (`p6:thm:bfpairing`) is a restatement of `HarmonicMaass` (`MockTheta.HarmonicMaass.bruinierFunke_coeff`
and `MockTheta.HarmonicMaass.nontrivial_principal_part_of_nontrivial_shadow`) and is not redeclared here. -/

/-! Row `7.10.7` (`p6:thm:gor1`) is a restatement of `HarmonicMaass` (`MockTheta.HarmonicMaass.R3_core`) and is
not redeclared here. -/

/-! Row `7.10.8` (`p6:thm:gor2`) is a restatement of `HarmonicMaass` (`MockTheta.HarmonicMaass.R3_all_seventeen`
and `MockTheta.HarmonicMaass.R3_for_seventeen`) and is not redeclared here. -/

/-! ### Proof of row 7.10.9 (`p6:cor:final`) -/

section Final7109

private lemma fin_ee_add (x y : ℂ) : ee (x + y) = ee x * ee y := by
  simp only [ee, mul_add, Complex.exp_add]

private lemma fin_norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-2 * π * z.im) := by
  simp only [ee, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma fin_radial_coe (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ((radialTau r ht : ℍ) : ℂ) = (r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I := rfl

private lemma fin_radial_im (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ((radialTau r ht : ℍ) : ℂ).im = t / (2 * π) := by
  rw [fin_radial_coe]; simp [-Complex.ofReal_div]

private lemma fin_norm_ee_radial (a : ℝ) (r : ℚ) {t : ℝ} (ht : 0 < t) :
    ‖ee ((a : ℂ) * ((radialTau r ht : ℍ) : ℂ))‖ = Real.exp (-a * t) := by
  rw [fin_norm_ee]
  congr 1
  rw [Complex.mul_im, fin_radial_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp

private lemma fin_exp_le (a : ℝ) {t T : ℝ} (ht : 0 < t) (hT : t < T) :
    Real.exp (-a * t) ≤ Real.exp (|a| * T) := by
  apply Real.exp_le_exp.mpr
  have h1 := neg_le_abs a
  have h2 := abs_nonneg a
  nlinarith

/-- `TwentyFn.ofSeventeen M` and `M` have the same normalisations for `δ ≥ 1`. -/
private lemma fin_nH_eq (M : SeventeenFn) {L : ℕ} (hL : 0 < L) (γ : ℚ) (c : ℂ) :
    normalisedH (TwentyFn.ofSeventeen M).series γ L c = normalisedH M.series γ L c := by
  funext τ
  unfold normalisedH
  have hq : ‖ee ((L : ℂ) * (τ : ℂ))‖ < 1 := by
    rw [fin_norm_ee, Real.exp_lt_one_iff]
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have : ((L : ℂ) * (τ : ℂ)).im = L * (τ : ℂ).im := by simp [Complex.mul_im]
    rw [this]
    have := mul_pos Real.pi_pos (mul_pos hLr (show 0 < (τ : ℂ).im from τ.im_pos))
    linarith
  rw [TwentyFn.series_ofSeventeen M hq]

/-- Exponential singularity survives a radially bounded perturbation. -/
private lemma fin_expSing_of_bdd {u v : ℍ → ℂ} {r : ℚ}
    (hu : IsExponentialSingularityUHP u r)
    (hbd : ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ‖u (radialTau r ht) - v (radialTau r ht)‖ ≤ B) :
    IsExponentialSingularityUHP v r := by
  obtain ⟨c, t₁, hc, ht₁, hu⟩ := hu
  obtain ⟨B, t₀, ht₀, hB⟩ := hbd
  set B' := max B 0
  refine ⟨c / 2, min (min t₀ t₁) (c / (2 * (B' + 1))), by positivity,
    lt_min (lt_min ht₀ ht₁) (by positivity), fun t ht htt ↦ ?_⟩
  have htt0 : t < t₀ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_left _ _))
  have htt1 : t < t₁ := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (min_le_right _ _))
  have htt2 : t < c / (2 * (B' + 1)) := lt_of_lt_of_le htt (min_le_right _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBB : B ≤ B' := le_max_left _ _
  have h1 := hu t ht htt1
  have h2 := hB t ht htt0
  set x := Real.exp (c / 2 / t)
  have hxsq : Real.exp (c / t) = x * x := by
    rw [← Real.exp_add]; congr 1; ring
  have hbig : B' + 1 ≤ c / 2 / t := by
    rw [le_div_iff₀ ht]
    rw [lt_div_iff₀ (by positivity)] at htt2
    nlinarith
  have hx : B' + 1 ≤ x := le_trans hbig (by
    have := Real.add_one_le_exp (c / 2 / t); linarith [Real.add_one_le_exp (c / 2 / t),
      show (0:ℝ) ≤ c / 2 / t by positivity])
  have htri : ‖u (radialTau r ht)‖ ≤ ‖u (radialTau r ht) - v (radialTau r ht)‖ +
      ‖v (radialTau r ht)‖ := by
    simpa using norm_add_le (u (radialTau r ht) - v (radialTau r ht)) (v (radialTau r ht))
  rw [hxsq] at h1
  nlinarith

private lemma fin_nH_sub (Mf : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) (τ : ℍ) :
    normalisedH Mf γ δ c τ - normalisedH Mf γ δ 0 τ = -(ee ((γ : ℂ) * (τ : ℂ)) * c) := by
  unfold normalisedH; ring

/-- Changing the additive constant is a radially bounded perturbation. -/
private lemma fin_shift_bdd (Mf : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) (r : ℚ) :
    ∃ B t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ‖normalisedH Mf γ δ c (radialTau r ht) - normalisedH Mf γ δ 0 (radialTau r ht)‖ ≤ B := by
  refine ⟨Real.exp (|(γ : ℝ)| * 1) * ‖c‖, 1, one_pos, fun t ht htt ↦ ?_⟩
  rw [fin_nH_sub, norm_neg, norm_mul]
  have h := fin_norm_ee_radial (γ : ℝ) r ht
  rw [Complex.ofReal_ratCast] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right (fin_exp_le _ ht htt) (norm_nonneg _)

/-- Changing the additive constant preserves radial limits (up to a shift of the limit). -/
private lemma fin_shift_tendsto (Mf : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) (r : ℚ) (θ : ℍ → ℂ)
    (lim : ℂ)
    (h : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH Mf γ δ c (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 lim)) :
    ∃ lim' : ℂ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalisedH Mf γ δ 0 (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 lim') := by
  let F : ℝ → ℂ := fun t ↦ c * ee ((γ : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))
  have hF : Continuous F := by
    simp only [F, ee]; fun_prop
  have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨lim + F 0, (h.add hF0).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [dite_eq_left ht', dite_eq_left ht']
  have hs := fin_nH_sub Mf γ δ c (radialTau r ht')
  simp only [F]
  rw [← fin_radial_coe r ht']
  linear_combination hs

/-- The `(R3)` condition in the normalisation `(L γ, L, c')`, from unnormalised `(R3)`. -/
private lemma fin_R3 (M : SeventeenFn) {L : ℕ} (hL : 0 < L) (c' : ℂ) (k2 : ℤ) (g : ℍ → ℂ)
    (hg : WeaklyHolomorphicCutter k2 g) :
    ¬∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖normalisedH M.series ((L : ℚ) * M.gammaExp) L c' (radialTau r ht) -
          g (radialTau r ht)‖ ≤ C := by
  intro hall
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLq : (1 : ℚ) ≤ L := by exact_mod_cast hL
  obtain ⟨-, hg2, -⟩ := cutterClass_closed hg hL 0
  refine (R3_unnormalised M (((-M.gammaExp : ℚ) : ℝ)) k2 _ hg2).2 ?_
  intro s hs0 hs1
  obtain ⟨C, t₀, ht₀, hC⟩ := hall (s / L) (by positivity) (by
    rw [div_lt_one (by positivity)]; linarith)
  refine ⟨Real.exp (|((-M.gammaExp : ℚ) : ℝ)| * (L * t₀)) * max C 0 + ‖c'‖, L * t₀,
    by positivity, fun t ht htt ↦ ?_⟩
  have ht' : 0 < t / L := div_pos ht hLr
  have htt' : t / L < t₀ := by rw [div_lt_iff₀ hLr]; linarith
  have key := hC (t / L) ht' htt'
  have hττ : ((radialTau (s / L) ht' : ℍ) : ℂ) = ((radialTau s ht : ℍ) : ℂ) / (L : ℂ) := by
    rw [fin_radial_coe, fin_radial_coe]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  have e : ∀ p, (⟨((radialTau s ht : ℍ) : ℂ) / (L : ℂ), p⟩ : ℍ) = radialTau (s / L) ht' :=
    fun p ↦ UpperHalfPlane.ext hττ.symm
  simp only [e]
  set τ : ℂ := ((radialTau s ht : ℍ) : ℂ) with hτ
  set τ' := radialTau (s / L) ht'
  set S := M.series
  set γ := M.gammaExp
  have hLτ : ((L : ℂ) * (τ' : ℂ)) = τ := by
    rw [hττ]; have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hprod : ee (-(γ : ℂ) * τ) * ee ((((L : ℚ) * γ : ℚ) : ℂ) * (τ' : ℂ)) = 1 := by
    rw [← fin_ee_add]
    have : -(γ : ℂ) * τ + (((L : ℚ) * γ : ℚ) : ℂ) * (τ' : ℂ) = 0 := by
      push_cast
      rw [mul_assoc, mul_comm (γ : ℂ), ← mul_assoc, hLτ]; ring
    rw [this]; simp [ee]
  have hid : S (ee τ) - ee (((((-γ : ℚ) : ℝ)) : ℂ) * τ) * g τ' =
      ee (-(γ : ℂ) * τ) * (normalisedH S ((L : ℚ) * γ) L c' τ' - g τ') + c' := by
    unfold normalisedH
    rw [hLτ]
    push_cast at hprod ⊢
    linear_combination (-(S (ee τ) - c')) * hprod
  rw [hid]
  have hn : ‖ee (-(γ : ℂ) * τ)‖ ≤ Real.exp (|((-γ : ℚ) : ℝ)| * (L * t₀)) := by
    have h := fin_norm_ee_radial (((-γ : ℚ) : ℝ)) s ht
    rw [Complex.ofReal_ratCast] at h
    push_cast at h
    rw [hτ, h]
    exact fin_exp_le _ ht (by linarith)
  calc ‖ee (-(γ : ℂ) * τ) * (normalisedH S ((L : ℚ) * γ) L c' τ' - g τ') + c'‖
      ≤ ‖ee (-(γ : ℂ) * τ)‖ * ‖normalisedH S ((L : ℚ) * γ) L c' τ' - g τ'‖ + ‖c'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ Real.exp (|((-γ : ℚ) : ℝ)| * (L * t₀)) * max C 0 + ‖c'‖ := by
        gcongr
        exact key.trans (le_max_left _ _)

private lemma fin_mem (M : SeventeenFn) :
    ∃ f ∈ allTwentySeries, ∀ q : ℂ, ‖q‖ < 1 → M.series q = f q := by
  cases M
  case chi =>
    exact ⟨ThirdLocal.thirdChiProd, by simp [allTwentySeries],
      fun q hq ↦ (chi_product_form hq).2⟩
  all_goals
    refine ⟨_, ?_, fun q _ ↦ rfl⟩
    simp [allTwentySeries, SeventeenFn.series]

/-- **Corollary 7.10.9** (`p6:cor:final`). -/
private theorem seventeen_are_RamanujanMock' (M : SeventeenFn) :
    let M20 : TwentyFn := TwentyFn.ofSeventeen M
    IsEulerian M20.series ∧
    DifferentiableOn ℂ M20.series {q : ℂ | ‖q‖ < 1} ∧
    RamanujanConditions M20.series M.gammaExp 1 M.constShift ∧
    RamanujanConditions M20.series M.gammaExp 1 0 ∧
    (∀ {L : ℕ}, 0 < L → M.levelK ∣ L →
      RamanujanConditions M20.series ((L : ℚ) * M.gammaExp) L M.constShift ∧
      RamanujanConditions M20.series ((L : ℚ) * M.gammaExp) L 0) := by
  intro M20
  have hγ : M20.gammaExp = M.gammaExp := by cases M <;> rfl
  have hc : M20.constShift = M.constShift := by cases M <;> rfl
  have hK : M20.levelK = M.levelK := by cases M <;> rfl
  obtain ⟨f, hf, hMf⟩ := fin_mem M
  -- Eulerian
  have hEul : IsEulerian M20.series := by
    obtain ⟨T, hT⟩ := all_twenty_eulerian f hf
    refine ⟨[T], fun q hq ↦ ?_⟩
    simp [M20, TwentyFn.series_ofSeventeen M hq, hMf q hq, hT q hq]
  -- holomorphy
  have hDiff : DifferentiableOn ℂ M20.series {q : ℂ | ‖q‖ < 1} :=
    (all_converge.2 f hf).congr fun q hq ↦ by
      rw [TwentyFn.series_ofSeventeen M hq, hMf q hq]
  -- R1
  obtain ⟨hR1a, hR1b, hR1c⟩ := all_seventeen_R1 M20
  rw [hγ, hc] at hR1a hR1b
  rw [hγ, hc, hK] at hR1c
  -- R3 (all normalisations)
  have hR3 : ∀ {L : ℕ} (hL : 0 < L) (c' : ℂ) (k2 : ℤ) (g : ℍ → ℂ),
      WeaklyHolomorphicCutter k2 g → ¬∀ r : ℚ, 0 ≤ r → r < 1 →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
          ‖normalisedH M20.series ((L : ℚ) * M.gammaExp) L c' (radialTau r ht) -
            g (radialTau r ht)‖ ≤ C := by
    intro L hL c' k2 g hg
    rw [fin_nH_eq M hL]
    exact fin_R3 M hL c' k2 g hg
  have hR3one : ∀ (c' : ℂ) (k2 : ℤ) (g : ℍ → ℂ),
      WeaklyHolomorphicCutter k2 g → ¬∀ r : ℚ, 0 ≤ r → r < 1 →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
          ‖normalisedH M20.series M.gammaExp 1 c' (radialTau r ht) -
            g (radialTau r ht)‖ ≤ C := by
    intro c' k2 g hg
    have h := hR3 one_pos c' k2 g hg
    rwa [Nat.cast_one, one_mul] at h
  have hnH1 : ∀ c' : ℂ, normalisedH M20.series M.gammaExp 1 c' =
      normalisedH M.series M.gammaExp 1 c' := fun c' ↦ by
    simpa using fin_nH_eq M one_pos M.gammaExp c'
  refine ⟨hEul, hDiff, ⟨?_, ?_, hR3one _⟩, ⟨?_, ?_, hR3one _⟩, fun {L} hL hKL ↦ ⟨⟨?_, ?_, hR3 hL _⟩,
    ⟨?_, ?_, hR3 hL _⟩⟩⟩
  · refine hR1a.mono ?_
    rintro r ⟨h0, h1, h2⟩
    exact ⟨h0.le, h1, h2⟩
  · intro r hr0 hr1
    obtain ⟨⟨θ, L1, -, hθ, h1, -⟩, -⟩ := all_seventeen_R2 M r hr0 hr1
    exact ⟨1, θ, L1, hθ, by rw [hnH1]; exact h1⟩
  · refine hR1a.mono ?_
    rintro r ⟨h0, h1, h2⟩
    exact ⟨h0.le, h1, (hR1b r h2).1⟩
  · intro r hr0 hr1
    obtain ⟨⟨θ, -, L2, hθ, -, h2⟩, -⟩ := all_seventeen_R2 M r hr0 hr1
    exact ⟨1, θ, L2, hθ, by rw [hnH1]; exact h2⟩
  · exact hR1c hL hKL
  · intro r hr0 hr1
    obtain ⟨-, hdil⟩ := all_seventeen_R2 M r hr0 hr1
    obtain ⟨θ, LL, hθ, h⟩ := hdil L hL
    exact ⟨1, θ, LL, hθ, by rw [fin_nH_eq M hL]; exact h⟩
  · refine (hR1c hL hKL).mono ?_
    rintro r ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fin_expSing_of_bdd h2 (fin_shift_bdd _ _ _ _ r)⟩
  · intro r hr0 hr1
    obtain ⟨-, hdil⟩ := all_seventeen_R2 M r hr0 hr1
    obtain ⟨θ, LL, hθ, h⟩ := hdil L hL
    rw [← fin_nH_eq M hL] at h
    obtain ⟨lim', h'⟩ := fin_shift_tendsto _ _ _ _ r θ LL h
    exact ⟨1, θ, lim', hθ, h'⟩

end Final7109

/-- **Corollary 7.10.9** (`p6:cor:final`). Each of Ramanujan's 17 functions is an Eulerian series
convergent on `{q : ℂ | ‖q‖ < 1}` satisfying Ramanujan's three conditions `(R1)`, `(R2)`, `(R3)`
in both its table normalisation `(γ, 1)` and every dilated normalisation `(L γ, L)` (`K_M ∣ L`). -/
theorem seventeen_are_RamanujanMock (M : SeventeenFn) :
    let M20 : TwentyFn := TwentyFn.ofSeventeen M
    IsEulerian M20.series ∧
    DifferentiableOn ℂ M20.series {q : ℂ | ‖q‖ < 1} ∧
    RamanujanConditions M20.series M.gammaExp 1 M.constShift ∧
    RamanujanConditions M20.series M.gammaExp 1 0 ∧
    (∀ {L : ℕ}, 0 < L → M.levelK ∣ L →
      RamanujanConditions M20.series ((L : ℚ) * M.gammaExp) L M.constShift ∧
      RamanujanConditions M20.series ((L : ℚ) * M.gammaExp) L 0) := by
  exact seventeen_are_RamanujanMock' M

/-! ### Row 7.11.1: Zwegers' vector-valued third-order form (`p6:prop:zw45`) -/

namespace Third

/-- **Proposition 7.11.1** (`p6:prop:zw45`). The vector at the end of Zwegers' §4.5 is
`ThirdOrder.thirdOrderVector`, and its completion `ThirdOrder.thirdOrderCompletion` is `C^∞` on `ℍ` with
the `T`-law, `S`-law, and Casimir eigenvalue `3 / 16` of Theorem `3.8.2` (`p2:thm:main2`). -/
theorem F3_is_Zwegers2001 :
    (∀ τ : ℍ,
      let q : ℂ := ee (τ : ℂ)
      thirdOrderVector (τ : ℂ) =
        ![ee (-(1 / 24 : ℂ) * (τ : ℂ)) * thirdOrder .f q,
          2 * ee ((1 / 3 : ℂ) * (τ : ℂ)) * thirdOrder .omega (ee ((τ : ℂ) / 2)),
          2 * ee ((1 / 3 : ℂ) * (τ : ℂ)) * thirdOrder .omega (-ee ((τ : ℂ) / 2))]) ∧
    (∀ j : Fin 3, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ thirdOrderCompletion τ j) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im →
      thirdOrderCompletion (τ + 1) = thirdOrderT *ᵥ thirdOrderCompletion τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      thirdOrderCompletion (-1 / τ) =
        sqrtBranch (-I * τ) • (thirdOrderS *ᵥ thirdOrderCompletion τ)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ j : Fin 3,
      casimirHalf (fun w ↦ thirdOrderCompletion w j) τ =
        (3 / 16 : ℂ) * thirdOrderCompletion τ j) := by
  refine ⟨fun τ => ?_, MockTheta.ThirdOrder.thirdOrder_completion⟩
  have e0 : cexp (2 * π * I * (-(1 / 24 : ℂ) * (τ : ℂ))) = cexp (-π * I * τ / 12) := by
    congr 1; ring
  have e1 : cexp (2 * π * I * ((1 / 3 : ℂ) * (τ : ℂ))) = cexp (2 * π * I * τ / 3) := by
    congr 1; ring
  have e2 : cexp (2 * π * I * ((τ : ℂ) / 2)) = cexp (π * I * τ) := by
    congr 1; ring
  simp only [MockTheta.FifthOrderVector.Theta.ee, e0, e1, e2]
  rfl

end Third

end MockTheta.SeventeenFunctions
