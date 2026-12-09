import MockTheta.SeventeenFunctions.PrincipalPartStability
import MockTheta.SeventeenFunctions.Basic
import MockTheta.MockThetaConjectures.Basic

/-!
# Omitted conjuncts: Kronecker dictionary, theta identities, seventh order convergence, unit Bailey pair

Counterparts for Chapters 5, 7, 8 and 10 of the TeX.

Further conjuncts of the TeX that are corollaries of existing theorems: rows 5.1.2, 7.8.2, 7.9.29,
8.5.7, 10.3.14, 10.8.9.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.kronecker_dictionary_quotients` — row 10.8.9, absolute convergence and the right-hand column.
* `MockTheta.MockThetaConjectures.Hickerson.theta_identities_level12_theta4` — row 10.3.14 with `ϑ₄(q) = J₁²/J₂`.
* `MockTheta.SeventhOrder.F_tendstoLocallyUniformlyOn` — row 5.1.2, locally uniform convergence of the seventh order series.
* `MockTheta.SeventeenFunctions.FOR.U1Finite_mem_adjoin` — row 7.9.29, last clause: `-4 U(ζ) ∈ ℤ[ζ]`.
* `MockTheta.SeventeenFunctions.maxPoleOrder_independent` — row 7.8.2, independence of `σ`.
* `MockTheta.BaileyChain.unitAlpha_displays` — row 8.5.7, the two displays for the unit Bailey pair.

## Numbered statements
None; this file adds corollaries of rows declared elsewhere. No existing declaration is changed.
-/

open Complex Real Filter Topology
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee slashHalf)
open MockTheta.BaileyChain (qPochhammer)

namespace MockTheta.MockThetaConjectures.Hickerson

private lemma mx_row {q sx sy : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hsx : ‖sx‖ = 1) (hsy : ‖sy‖ = 1) {m a b : ℕ}
    (ha0 : 1 ≤ a) (ham : a < m) (hb0 : 1 ≤ b) (hbm : b < m) :
    Summable (fun n : ℤ ↦ ‖(sx * q ^ a) ^ n / (1 - sy * q ^ ((m : ℤ) * n + (b : ℤ)))‖) ∧
    (∑' n : ℤ, (sx * q ^ a) ^ n / (1 - sy * q ^ ((m : ℤ) * n + (b : ℤ)))) =
      Jprod m q ^ 3 * j (sx * sy * q ^ (a + b)) (q ^ m) /
        (j (sx * q ^ a) (q ^ m) * j (sy * q ^ b) (q ^ m)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have h := kronecker_pow_sign hq0 hq1 hsx hsy ha0 ham hb0 hbm
  have e : ∀ n : ℤ, (q ^ m) ^ n * (sy * q ^ b) = sy * q ^ ((m : ℤ) * n + (b : ℤ)) := fun n ↦ by
    rw [← zpow_natCast q m, ← zpow_mul, zpow_add₀ hqne, zpow_natCast]; ring
  simpa only [e] using h

/-- **Row 10.8.9, absolute convergence and the right-hand column.** The nine Lambert series of the
Kronecker dictionary converge absolutely and equal `J_m³ j(xy, Q) / (j(x, Q) j(y, Q))`, `Q = q^m`. -/
theorem kronecker_dictionary_quotients {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (Summable (fun n : ℤ ↦ ‖(-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))‖) ∧
      (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 + q ^ (5 * n + 1))) =
        Jprod 5 q ^ 3 * j (q ^ 3) (q ^ 5) / (j (-q ^ 2) (q ^ 5) * j (-q) (q ^ 5))) ∧
    (Summable (fun n : ℤ ↦ ‖(-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))‖) ∧
      (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (5 * n + 1))) =
        Jprod 5 q ^ 3 * j (-q ^ 3) (q ^ 5) / (j (-q ^ 2) (q ^ 5) * j q (q ^ 5))) ∧
    (Summable (fun n : ℤ ↦ ‖(-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))‖) ∧
      (∑' n : ℤ, (-(q ^ 2)) ^ n / (1 - q ^ (10 * n + 2))) =
        Jprod 10 q ^ 3 * j (-q ^ 4) (q ^ 10) / (j (-q ^ 2) (q ^ 10) * j (q ^ 2) (q ^ 10))) ∧
    (Summable (fun n : ℤ ↦ ‖(-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2))‖) ∧
      (∑' n : ℤ, (-(q ^ 7)) ^ n / (1 - q ^ (10 * n + 2))) =
        Jprod 10 q ^ 3 * j (-q ^ 9) (q ^ 10) / (j (-q ^ 7) (q ^ 10) * j (q ^ 2) (q ^ 10))) ∧
    (Summable (fun n : ℤ ↦ ‖(q ^ 2) ^ n / (1 - q ^ (10 * n + 2))‖) ∧
      (∑' n : ℤ, (q ^ 2) ^ n / (1 - q ^ (10 * n + 2))) =
        Jprod 10 q ^ 3 * j (q ^ 4) (q ^ 10) / (j (q ^ 2) (q ^ 10) * j (q ^ 2) (q ^ 10))) ∧
    (Summable (fun n : ℤ ↦ ‖(q ^ 4) ^ n / (1 - q ^ (20 * n + 12))‖) ∧
      (∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (20 * n + 12))) =
        Jprod 20 q ^ 3 * j (q ^ 16) (q ^ 20) / (j (q ^ 4) (q ^ 20) * j (q ^ 12) (q ^ 20))) ∧
    (Summable (fun n : ℤ ↦ ‖(q ^ 4) ^ n / (1 - q ^ (10 * n + 4))‖) ∧
      (∑' n : ℤ, (q ^ 4) ^ n / (1 - q ^ (10 * n + 4))) =
        Jprod 10 q ^ 3 * j (q ^ 8) (q ^ 10) / (j (q ^ 4) (q ^ 10) * j (q ^ 4) (q ^ 10))) ∧
    (Summable (fun n : ℤ ↦ ‖(-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))‖) ∧
      (∑' n : ℤ, (-(q ^ 4)) ^ n / (1 - q ^ (10 * n + 4))) =
        Jprod 10 q ^ 3 * j (-q ^ 8) (q ^ 10) / (j (-q ^ 4) (q ^ 10) * j (q ^ 4) (q ^ 10))) ∧
    (Summable (fun n : ℤ ↦ ‖(q ^ 8) ^ n / (1 - q ^ (20 * n + 4))‖) ∧
      (∑' n : ℤ, (q ^ 8) ^ n / (1 - q ^ (20 * n + 4))) =
        Jprod 20 q ^ 3 * j (q ^ 12) (q ^ 20) / (j (q ^ 8) (q ^ 20) * j (q ^ 4) (q ^ 20))) := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm : ‖(-1 : ℂ)‖ = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using mx_row (m := 5) (a := 2) (b := 1) hq0 hq1 hm hm (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 5) (a := 2) (b := 1) hq0 hq1 hm h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 10) (a := 2) (b := 2) hq0 hq1 hm h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 10) (a := 7) (b := 2) hq0 hq1 hm h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 10) (a := 2) (b := 2) hq0 hq1 h1 h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 20) (a := 4) (b := 12) hq0 hq1 h1 h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 10) (a := 4) (b := 4) hq0 hq1 h1 h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 10) (a := 4) (b := 4) hq0 hq1 hm h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa using mx_row (m := 20) (a := 8) (b := 4) hq0 hq1 h1 h1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

private lemma mx_J {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℕ) (hm : 1 ≤ m) : Jprod m q ≠ 0 :=
  (j_zeros hq0 hq1).2.2.2 m hm

/-- **Row 10.3.14, the restatement with `ϑ₄(q) = J₁²/J₂`.** -/
theorem theta_identities_level12_theta4 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 (q ^ 3) ^ 2 - theta4 q ^ 2 =
      4 * q * Jprod 1 q * Jprod 3 q * Jprod 12 q ^ 3 / (Jprod 4 q * Jprod 6 q ^ 2) ∧
    theta4 (q ^ 3) ^ 2 + theta4 q ^ 2 =
      2 * Jprod 1 q ^ 2 * Jprod 4 q * Jprod 6 q ^ 7 /
        (Jprod 2 q ^ 3 * Jprod 3 q ^ 2 * Jprod 12 q ^ 3) := by
  have h30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; positivity
  have h31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have e3 : theta4 (q ^ 3) = Jprod 3 q ^ 2 / Jprod 6 q := by
    rw [theta4_eq_J h30 h31]
    simp only [Jprod, ← pow_mul]
  obtain ⟨t1, t2, -, -⟩ := theta_identities_level12 hq1
  have hJ1 := mx_J hq0 hq1 1 le_rfl
  rw [e3, theta4_eq_J hq0 hq1, div_pow, div_pow, ← pow_mul, ← pow_mul]
  refine ⟨?_, by linear_combination t2⟩
  have h := congrArg (fun x ↦ Jprod 1 q * x) t1
  simp only [mul_sub] at h
  have a1 : Jprod 1 q * (Jprod 3 q ^ 4 / (Jprod 1 q * Jprod 6 q ^ 2)) =
      Jprod 3 q ^ 4 / Jprod 6 q ^ 2 := by field_simp
  rw [a1] at h
  linear_combination h

end MockTheta.MockThetaConjectures.Hickerson

namespace MockTheta.SeventhOrder

/-- **Row 5.1.2, locally uniform convergence** of the three seventh order series on `|q| < 1`. -/
theorem F_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦
        ∑ n ∈ Finset.range N, q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n) F0 atTop
      {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦
        ∑ n ∈ Finset.range N, q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)) F1 atTop
      {q : ℂ | ‖q‖ < 1} ∧
    TendstoLocallyUniformlyOn (fun (N : ℕ) (q : ℂ) ↦
        ∑ n ∈ Finset.range N, q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)) F2 atTop
      {q : ℂ | ‖q‖ < 1} := by
  have h := MockTheta.SeventeenFunctions.all_converge.1
  refine ⟨(h (fun n q ↦ q ^ (n ^ 2) / qPochhammer (q ^ (n + 1)) q n) ?_).2,
    (h (fun n q ↦ q ^ ((n + 1) ^ 2) / qPochhammer (q ^ (n + 1)) q (n + 1)) ?_).2,
    (h (fun n q ↦ q ^ (n ^ 2 + n) / qPochhammer (q ^ (n + 1)) q (n + 1)) ?_).2⟩ <;>
    simp [MockTheta.SeventeenFunctions.allTwentyTerms]

end MockTheta.SeventhOrder

namespace MockTheta.SeventeenFunctions

/-- **Row 7.9.29, last clause.** The limit `-4 U(ζ)` lies in `ℤ[ζ]`. -/
theorem FOR.U1Finite_mem_adjoin (k : ℕ) (ζ : ℂ) : -4 * U1Finite k ζ ∈ Algebra.adjoin ℤ {ζ} := by
  have hζ : ζ ∈ Algebra.adjoin ℤ {ζ} := Algebra.subset_adjoin rfl
  refine mul_mem ?_ (sum_mem fun n _ ↦ mul_mem (pow_mem (prod_mem fun i _ ↦ ?_) 2)
    (pow_mem hζ _))
  · exact neg_mem (by exact_mod_cast (Algebra.adjoin ℤ {ζ}).natCast_mem 4)
  · exact sub_mem (one_mem _) (mul_mem (neg_mem hζ) (pow_mem hζ _))

/-- **Row 7.8.2, independence of `σ`.** For two matrices with the same first column, the order `μ`
of the pole read from the principal part of `ĥ_M` is the same. -/
theorem maxPoleOrder_independent (M : TwentyFn) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hcop : Int.gcd h k = 1) {σ σ' : SL(2, ℤ)} (h0 : σ 0 0 = h) (h1 : σ 1 0 = (k : ℤ))
    (h0' : σ' 0 0 = h) (h1' : σ' 1 0 = (k : ℤ)) {S S' : Finset ℚ} {p p' : ℚ → ℂ}
    (hp : HasFinitePrincipalPartAt (completion M) σ S p)
    (hp' : HasFinitePrincipalPartAt (completion M) σ' S' p') :
    maxPoleOrder S p = maxPoleOrder S' p' := by
  obtain ⟨a1, a2⟩ := R1_sharp M hk hcop σ h0 h1 S p hp
  obtain ⟨b1, b2⟩ := R1_sharp M hk hcop σ' h0' h1' S' p' hp'
  have nn : ∀ (E : Finset ℚ) (C : ℚ → ℂ), 0 ≤ maxPoleOrder E C := fun E C ↦ by
    unfold maxPoleOrder; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hkR : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hexp : ∀ {E : Finset ℚ} {C : ℚ → ℂ} {ρ : SL(2, ℤ)}, ρ 0 0 = h → ρ 1 0 = (k : ℤ) →
      HasFinitePrincipalPartAt (completion M) ρ E C → 0 < maxPoleOrder E C →
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift)
        ((h : ℚ) / (k : ℚ)) := by
    intro E C ρ e0 e1 hE hpos
    have hnum : ((h : ℚ) / (k : ℚ)).num = h := by
      have := Rat.num_div_eq_of_coprime (a := h) (b := (k : ℤ)) (by exact_mod_cast hk) hcop
      simpa using this
    have hden : (((h : ℚ) / (k : ℚ)).den : ℤ) = k := by
      have := Rat.den_div_eq_of_coprime (a := h) (b := (k : ℤ)) (by exact_mod_cast hk) hcop
      simpa using this
    refine (completion_nonconstantCusps_iff M _).mp ⟨ρ, by rw [hnum, e0], by rw [hden, e1], E, C,
      hE, ?_⟩
    by_contra hno
    push Not at hno
    have : maxPoleOrder E C ≤ 0 := by
      unfold maxPoleOrder
      refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨m1, m2⟩ :=
          (@Finset.mem_filter ℚ (fun ν ↦ C ν ≠ 0) (Classical.decPred _) E ν).mp hν
        by_contra hc
        exact m2 (hno ν m1 (by linarith))
    exact absurd hpos (not_lt.mpr this)
  rcases (nn S p).eq_or_lt with hz | hpos <;> rcases (nn S' p').eq_or_lt with hz' | hpos'
  · rw [← hz, ← hz']
  · exact absurd (hexp h0' h1' hp' hpos') (a2 hz.symm).2
  · exact absurd (hexp h0 h1 hp hpos) (b2 hz'.symm).2
  · have e := tendsto_nhds_unique (a1 hpos).2.1 (b1 hpos').2.1
    have hπ : (0 : ℝ) < 4 * π ^ 2 := by positivity
    have e2 : (maxPoleOrder S p : ℝ) = (maxPoleOrder S' p' : ℝ) := by
      rw [div_left_inj₀ hkR.ne'] at e
      exact mul_left_cancel₀ hπ.ne' e
    exact_mod_cast e2

end MockTheta.SeventeenFunctions

namespace MockTheta.BaileyChain

/-- **Row 8.5.7, the two displays** for the unit Bailey pair: `a ≠ 1` and `a = 1`. -/
theorem unitAlpha_displays (q : ℂ) :
    (∀ (a : ℂ), a ≠ 1 → ∀ n : ℕ, unitAlpha a q n = (-1 : ℂ) ^ n * q ^ (n.choose 2) *
      ((1 - a * q ^ (2 * n)) * qPochhammer a q n / ((1 - a) * qPochhammer q q n))) ∧
    (unitAlpha 1 q 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → qPochhammer q q n ≠ 0 →
      unitAlpha 1 q n = (-1 : ℂ) ^ n * q ^ (n.choose 2) * (1 + q ^ n)) := by
  refine ⟨fun a ha n ↦ ?_, rfl, fun n hn hq ↦ ?_⟩
  · have h1 : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    cases n with
    | zero => simp [unitAlpha, qPochhammer, h1]
    | succ n =>
      rw [unitAlpha, qPochhammer_succ_left a q n]
      rw [show (1 - a * q ^ (2 * (n + 1))) * ((1 - a) * qPochhammer (a * q) q n) =
        (1 - a) * ((1 - a * q ^ (2 * (n + 1))) * qPochhammer (a * q) q n) by ring,
        mul_div_mul_left _ _ h1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [unitAlpha, one_mul]
    have hs : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
      rw [qPochhammer, Finset.prod_range_succ, ← qPochhammer]; ring
    have hk : qPochhammer q q k ≠ 0 := fun h ↦ hq (by rw [hs, h, zero_mul])
    have hq' : 1 - q ^ (k + 1) ≠ 0 := fun h ↦ hq (by rw [hs, h, mul_zero])
    rw [hs, one_mul, show 1 - q ^ (2 * (k + 1)) = (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) by ring]
    congr 1
    field_simp

end MockTheta.BaileyChain
