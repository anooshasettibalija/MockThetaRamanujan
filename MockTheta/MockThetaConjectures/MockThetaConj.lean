import MockTheta.MockThetaConjectures.NineTheta

/-!
# The mock theta conjectures

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.1 Statement of the result (`p9:thm:MTC`); §10.7 Proof of the mock theta
conjectures.

Proves Ramanujan's first and second mock theta conjectures, following Hickerson: for
`0 < ‖q‖ < 1`, `f₀(q) + 2 Φ(q²)` and the analogous combination of `f₁` and `Ψ` are explicit
infinite products.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f0` — the first mock theta conjecture.
* `MockTheta.MockThetaConjectures.Hickerson.mock_theta_conjecture_f1` — the second mock theta conjecture.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.1.2`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1)

namespace MockTheta.MockThetaConjectures.Hickerson

private noncomputable def ω5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma ω5_pow_five : ω5 ^ 5 = 1 := by
  simp only [ω5, ← Complex.exp_nat_mul]
  rw [show (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * (Real.pi : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private lemma ω5_ne_zero : ω5 ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ω5_zpow_ne_one {k : ℤ} (hk : ¬ (5 : ℤ) ∣ k) : ω5 ^ k ≠ 1 := by
  intro h
  have h1 : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / 5)) = 1 := by
    simpa only [ω5, ← Complex.exp_int_mul] using h
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (k : ℂ) / 5 = (n : ℂ) := by
    apply mul_right_cancel₀ h2pi
    calc ((k : ℂ) / 5) * (2 * Real.pi * Complex.I)
        = (k : ℂ) * (2 * Real.pi * Complex.I / 5) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hkn : (k : ℂ) = (5 * n : ℤ) := by
    push_cast; linear_combination 5 * hdiv
  exact hk ⟨n, Int.cast_injective (α := ℂ) hkn⟩

private lemma sum_ω5_zpow (k : ℤ) :
    (∑ m ∈ Finset.range 5, ω5 ^ (k * (m : ℤ))) = if (5 : ℤ) ∣ k then 5 else 0 := by
  by_cases h5 : (5 : ℤ) ∣ k
  · simp only [h5, ↓reduceIte]
    obtain ⟨t, rfl⟩ := h5
    have hterm : ∀ m ∈ Finset.range 5, ω5 ^ (5 * t * (m : ℤ)) = 1 := fun m _ ↦ by
      rw [show (5 : ℤ) * t * (m : ℤ) = (5 : ℤ) * (t * (m : ℤ)) by ring, zpow_mul,
        zpow_ofNat, ω5_pow_five, one_zpow]
    rw [Finset.sum_congr rfl hterm]; norm_num
  · simp only [h5, ↓reduceIte]
    set u : ℂ := ω5 ^ k
    have hu1 : u ≠ 1 := ω5_zpow_ne_one h5
    have hu5 : u ^ 5 = 1 := by
      dsimp only [u]
      rw [← zpow_natCast (ω5 ^ k) 5, ← zpow_mul, mul_comm k, zpow_mul,
        zpow_natCast, ω5_pow_five, one_zpow]
    have hsum : (∑ m ∈ Finset.range 5, ω5 ^ (k * (m : ℤ))) = ∑ m ∈ Finset.range 5, u ^ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [u, zpow_mul, zpow_natCast]
    rw [hsum]
    have hfac : (u - 1) * (∑ m ∈ Finset.range 5, u ^ m) = u ^ 5 - 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rw [hu5, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)

private lemma inv_one_sub_eq_sum_five {w : ℂ} (hw : w ^ 5 ≠ 1) :
    1 / (1 - w) = ∑ j ∈ Finset.range 5, w ^ j / (1 - w ^ 5) := by
  have h1w5 : 1 - w ^ 5 ≠ 0 := sub_ne_zero.mpr hw.symm
  have h1w : 1 - w ≠ 0 := fun h0 ↦ hw (by rw [← sub_eq_zero.mp h0, one_pow])
  rw [← Finset.sum_div, eq_div_iff h1w5, div_mul_eq_mul_div, one_mul, div_eq_iff h1w]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma real_zpow_injective {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b : ℤ}
    (h : r ^ a = r ^ b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(zpow_lt_zpow_iff_right_of_lt_one₀ hr0 hr1).mpr hlt]
  · linarith [(zpow_lt_zpow_iff_right_of_lt_one₀ hr0 hr1).mpr hgt]

private lemma testPoint_props {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let z : ℂ := (Real.sqrt ‖q‖ : ℂ)
    z ≠ 0 ∧ (∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) ∧ T_nine 1 z q ≠ 0 ∧ T_nine 2 z q ≠ 0 := by
  intro z
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hspos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hq0
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hznorm : ‖z‖ = Real.sqrt ‖q‖ := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg hspos.le]
  have hzsq : ‖z‖ ^ 2 = ‖q‖ := by rw [hznorm, Real.sq_sqrt hq0.le]
  have hzpow : ∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k := by
    intro k hk
    have hn : ‖z‖ ^ 10 = ‖q‖ ^ ((20 : ℤ) * k) := by
      have h1 := congrArg (fun u : ℂ ↦ ‖u‖ ^ 2) hk
      simp only [norm_pow, norm_zpow] at h1
      rw [← pow_mul] at h1
      rw [h1, ← zpow_natCast ((‖q‖ ^ 10) ^ k) 2, ← zpow_natCast ‖q‖ 10, ← zpow_mul, ← zpow_mul,
        Nat.cast_ofNat, Nat.cast_ofNat]
      congr 1; ring
    have hL : ‖z‖ ^ 10 = ‖q‖ ^ (5 : ℤ) := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, hzsq, zpow_ofNat]
    rw [hL] at hn
    have := real_zpow_injective hq0 hq1 hn; omega
  have hT_ne : ∀ r : ℕ, (r = 1 ∨ r = 2) → T_nine r z q ≠ 0 := by
    intro r hr
    simp only [T_nine]
    refine mul_ne_zero (pow_ne_zero r hz0) fun h0 ↦ ?_
    obtain ⟨k, hk⟩ := ((j_zeros hq300 hq301).2.1
      (mul_ne_zero (pow_ne_zero _ hqne) (pow_ne_zero 5 hz0))).mp h0
    have hn : ‖q ^ (6 * r) * z ^ 5‖ ^ 2 = ‖(q ^ 30) ^ k‖ ^ 2 := congrArg (fun u : ℂ ↦ ‖u‖ ^ 2) hk
    have hL : ‖q ^ (6 * r) * z ^ 5‖ ^ 2 = ‖q‖ ^ ((12 * r + 5 : ℕ) : ℤ) := by
      rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul ‖q‖, ← pow_mul ‖z‖,
        show 5 * 2 = 2 * 5 by rfl, pow_mul ‖z‖ 2 5, hzsq, ← pow_add, zpow_natCast]
      congr 1; omega
    have hR : ‖(q ^ 30) ^ k‖ ^ 2 = ‖q‖ ^ ((60 : ℤ) * k) := by
      rw [norm_zpow, norm_pow, ← zpow_natCast ((‖q‖ ^ 30) ^ k) 2, ← zpow_natCast ‖q‖ 30,
        ← zpow_mul, ← zpow_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      congr 1; ring
    rw [hL, hR] at hn
    have := real_zpow_injective hq0 hq1 hn
    rcases hr with rfl | rfl <;> omega
  exact ⟨hz0, hzpow, hT_ne 1 (Or.inl rfl), hT_ne 2 (Or.inr rfl)⟩

private lemma proj_H_nine_eq {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) (hznot : ∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    H_nine i z q =
      -2 * q ^ 3 * g (q ^ (2 * i)) (q ^ 10) * T_nine i z q +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BL (ω5 ^ m * z) q) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BM (ω5 ^ m * z) q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hi0 : i ≠ 0 := by omega
  have hxnot : ∀ k : ℤ, q ^ (2 * i) ≠ (q ^ 10) ^ k := fun k hk ↦ by
    have hk' : q ^ ((2 * i : ℕ) : ℤ) = q ^ ((10 : ℤ) * k) := by
      rw [zpow_natCast, hk, ← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat]
    have := zpow_injective_of_norm_lt_one hq0 hq1 hk'; omega
  have hA := A_expansion hq100 hq101 (pow_ne_zero _ hqne) (pow_ne_zero 5 hz0) hxnot hznot
  -- Show `(1/5) ∑_{m=0}^4 ω^{-i m} BL(ω^m z)` equals the first `tsum` of `-2 q^3 z^i A_expansion`
  have hωz_not : ∀ m : ℕ, ∀ k : ℤ, ω5 ^ m * z ≠ (q ^ 2) ^ k := fun m k hk ↦ by
    have h5 : (ω5 ^ m * z) ^ 5 = (q ^ 10) ^ k := by
      rw [hk, ← zpow_natCast ((q ^ 2) ^ k) 5, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (q ^ 2) ^ 5 = q ^ 10 by ring]
    rw [mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow, one_mul] at h5
    exact hznot k h5
  have hsumL_m : ∀ m : ℕ, Summable (fun r : ℤ ↦
      ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
        (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)))) := fun m ↦
    (summable_BL_BM hq0 hq1 (mul_ne_zero (pow_ne_zero m ω5_ne_zero) hz0) (hωz_not m)).1.mul_left _
  have hsumM_m : ∀ m : ℕ, Summable (fun r : ℤ ↦
      ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
        (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹))) := fun m ↦
    (summable_BL_BM hq0 hq1 (mul_ne_zero (pow_ne_zero m ω5_ne_zero) hz0) (hωz_not m)).2.mul_left _
  have hproj_BL : (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BL (ω5 ^ m * z) q) =
      2 * q ^ 3 * z ^ i * ∑' r : ℤ, (-1 : ℂ) ^ r * (q ^ 10) ^ (3 * r * (r + 1) / 2) *
        (q ^ (2 * i)) ^ (3 * r + 1) * (z ^ 5) ^ (r + 1) / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5) := by
    have hstep1 : (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BL (ω5 ^ m * z) q) =
        2 * ∑' r : ℤ, ∑ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) := by
      simp only [BL]
      have hpull : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) *
            (2 * ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
              (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) =
          2 * (ω5 ^ (-(i : ℤ) * (m : ℤ)) *
            ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
              (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) :=
        fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      refine congrArg (2 * ·) ?_
      have hts : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) =
          ∑' r : ℤ, ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) := fun m _ ↦
        tsum_mul_left.symm
      rw [Finset.sum_congr rfl hts]
      exact (Summable.tsum_finsetSum fun m _ ↦ hsumL_m m).symm
    rw [hstep1, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hw5_ne : ∀ m : ℕ, (q ^ (6 * r + 2) * (ω5 ^ m * z)) ^ 5 ≠ 1 := fun m h1 ↦ by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow, one_mul,
        ← zpow_natCast (q ^ (6 * r + 2)) 5, ← zpow_mul, Nat.cast_ofNat] at h1
      have hz5 : z ^ 5 = (q ^ 10) ^ (-(3 * r + 1)) := by
        rw [← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat,
          show (10 : ℤ) * -(3 * r + 1) = -((6 * r + 2) * 5) by ring, zpow_neg]
        exact eq_inv_of_mul_eq_one_right h1
      exact hznot (-(3 * r + 1)) hz5
    have hinner : (∑ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)))) =
        5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
          (q ^ (6 * r + 2) * z) ^ i / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)) := by
      have hexp_m : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (5 * r + 5) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z))) =
          ∑ j ∈ Finset.range 5,
            ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
              (q ^ (6 * r + 2) * z) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)) *
              ω5 ^ (((j : ℤ) - (i : ℤ)) * (m : ℤ)) := by
        intro m _
        have hω5r : (ω5 ^ m) ^ (5 * r + 5) = 1 := by
          rw [← zpow_natCast ω5 m, ← zpow_mul,
            show (m : ℤ) * (5 * r + 5) = 5 * ((m : ℤ) * (r + 1)) by ring,
            zpow_mul, zpow_ofNat, ω5_pow_five, one_zpow]
        have hden5 : (q ^ (6 * r + 2) * (ω5 ^ m * z)) ^ 5 = (q ^ 10) ^ (3 * r + 1) * z ^ 5 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow, one_mul,
            ← zpow_natCast (q ^ (6 * r + 2)) 5, ← zpow_mul, ← zpow_natCast q 10, ← zpow_mul,
            Nat.cast_ofNat, Nat.cast_ofNat]
          congr 2; ring
        rw [mul_zpow, hω5r, one_mul, div_eq_mul_one_div, inv_one_sub_eq_sum_five (hw5_ne m),
          hden5, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hωj : ω5 ^ (-(i : ℤ) * (m : ℤ)) * (ω5 ^ m) ^ j = ω5 ^ (((j : ℤ) - (i : ℤ)) * (m : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast ω5 (m * j), ← zpow_add₀ ω5_ne_zero]
          congr 1; push_cast; ring
        have hpow_j : (q ^ (6 * r + 2) * (ω5 ^ m * z)) ^ j = (q ^ (6 * r + 2) * z) ^ j * (ω5 ^ m) ^ j := by
          rw [show q ^ (6 * r + 2) * (ω5 ^ m * z) = (q ^ (6 * r + 2) * z) * ω5 ^ m by ring, mul_pow]
        rw [hpow_j]
        calc ω5 ^ (-(i : ℤ) * (m : ℤ)) *
                ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
                  ((q ^ (6 * r + 2) * z) ^ j * (ω5 ^ m) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)))
            = (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
                (q ^ (6 * r + 2) * z) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5) *
                (ω5 ^ (-(i : ℤ) * (m : ℤ)) * (ω5 ^ m) ^ j) := by ring
          _ = _ := by rw [hωj]
      rw [Finset.sum_congr rfl hexp_m, Finset.sum_comm]
      have hpick : ∀ j ∈ Finset.range 5,
          (∑ m ∈ Finset.range 5,
            ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
              (q ^ (6 * r + 2) * z) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)) *
              ω5 ^ (((j : ℤ) - (i : ℤ)) * (m : ℤ))) =
          if j = i then
            5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
              (q ^ (6 * r + 2) * z) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)) else 0 := by
        intro j hj
        rw [← Finset.mul_sum, sum_ω5_zpow]
        have hj5 : j < 5 := Finset.mem_range.mp hj
        have hiff : (5 : ℤ) ∣ ((j : ℤ) - (i : ℤ)) ↔ j = i := by
          constructor
          · rintro ⟨t, ht⟩; omega
          · rintro rfl; simp
        simp only [hiff]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' (Finset.range 5) i]
      simp only [Finset.mem_range, show i < 5 by omega, ↓reduceIte]
    rw [hinner]
    have hq_exp : q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ (6 * r + 2)) ^ i =
        q ^ 3 * (q ^ 10) ^ (3 * r * (r + 1) / 2) * (q ^ (2 * i)) ^ (3 * r + 1) := by
      have hdvd : (2 : ℤ) ∣ 3 * r * (r + 1) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨3 * k * (k + k + 1), by ring⟩
        · exact ⟨3 * (2 * k + 1) * (k + 1), by ring⟩
      have h2 := Int.mul_ediv_cancel' hdvd
      rw [← zpow_natCast (q ^ (6 * r + 2)) i, ← zpow_mul, ← zpow_add₀ hqne,
        ← zpow_natCast q 3, ← zpow_natCast q 10, ← zpow_mul, ← zpow_natCast q (2 * i), ← zpow_mul,
        ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      congr 1; push_cast; linarith
    have hz_exp : z ^ (5 * r + 5) * z ^ i = z ^ i * (z ^ 5) ^ (r + 1) := by
      rw [← zpow_natCast z i, ← zpow_natCast z 5, ← zpow_mul, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
      congr 1; push_cast; ring
    rw [mul_pow]
    calc 1 / 5 * 2 * (5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (5 * r + 5) *
              ((q ^ (6 * r + 2)) ^ i * z ^ i) / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)))
        = 2 * (-1 : ℂ) ^ r * (q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ (6 * r + 2)) ^ i) *
            (z ^ (5 * r + 5) * z ^ i) / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5) := by ring
      _ = 2 * (-1 : ℂ) ^ r * (q ^ 3 * (q ^ 10) ^ (3 * r * (r + 1) / 2) * (q ^ (2 * i)) ^ (3 * r + 1)) *
            (z ^ i * (z ^ 5) ^ (r + 1)) / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5) := by rw [hq_exp, hz_exp]
      _ = 2 * q ^ 3 * z ^ i * ((-1 : ℂ) ^ r * (q ^ 10) ^ (3 * r * (r + 1) / 2) *
            (q ^ (2 * i)) ^ (3 * r + 1) * (z ^ 5) ^ (r + 1) / (1 - (q ^ 10) ^ (3 * r + 1) * z ^ 5)) := by ring
  have hproj_BM : (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BM (ω5 ^ m * z) q) =
      2 * q ^ 3 * z ^ i * ∑' r : ℤ, (-1 : ℂ) ^ r * (q ^ 10) ^ (3 * r * (r + 3) / 2 + 1) *
        (q ^ (2 * i)) ^ (-3 * r - 1) * (z ^ 5) ^ (-r - 1) / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹) := by
    have hstep1 : (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * BM (ω5 ^ m * z) q) =
        2 * ∑' r : ℤ, ∑ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) := by
      simp only [BM]
      have hpull : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) *
            (2 * ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
              (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) =
          2 * (ω5 ^ (-(i : ℤ) * (m : ℤ)) *
            ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
              (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) :=
        fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      refine congrArg (2 * ·) ?_
      have hts : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) =
          ∑' r : ℤ, ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) := fun m _ ↦
        tsum_mul_left.symm
      rw [Finset.sum_congr rfl hts]
      exact (Summable.tsum_finsetSum fun m _ ↦ hsumM_m m).symm
    rw [hstep1, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hw5_ne : ∀ m : ℕ, (q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹) ^ 5 ≠ 1 := fun m h1 ↦ by
      rw [mul_pow, inv_pow, mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow,
        one_mul, ← zpow_natCast (q ^ (6 * r + 2)) 5, ← zpow_mul, Nat.cast_ofNat] at h1
      have hz5 : z ^ 5 = (q ^ 10) ^ (3 * r + 1) := by
        rw [← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat,
          show (10 : ℤ) * (3 * r + 1) = (6 * r + 2) * 5 by ring]
        exact (eq_of_mul_inv_eq_one h1).symm
      exact hznot (3 * r + 1) hz5
    have hinner : (∑ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹))) =
        5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
          (q ^ (6 * r + 2) * z⁻¹) ^ (5 - i) / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)) := by
      have hexp_m : ∀ m ∈ Finset.range 5,
          ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) *
            (ω5 ^ m * z) ^ (-5 * r) / (1 - q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹)) =
          ∑ j ∈ Finset.range 5,
            ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
              (q ^ (6 * r + 2) * z⁻¹) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)) *
              ω5 ^ ((-(j : ℤ) - (i : ℤ)) * (m : ℤ)) := by
        intro m _
        have hω5r : (ω5 ^ m) ^ (-5 * r) = 1 := by
          rw [← zpow_natCast ω5 m, ← zpow_mul,
            show (m : ℤ) * (-5 * r) = 5 * (-(m : ℤ) * r) by ring,
            zpow_mul, zpow_ofNat, ω5_pow_five, one_zpow]
        have hden5 : (q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹) ^ 5 = (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹ := by
          rw [mul_pow, inv_pow, mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow,
            one_mul, ← zpow_natCast (q ^ (6 * r + 2)) 5, ← zpow_mul, ← zpow_natCast q 10, ← zpow_mul,
            Nat.cast_ofNat, Nat.cast_ofNat]
          congr 2; ring
        rw [mul_zpow, hω5r, one_mul, div_eq_mul_one_div, inv_one_sub_eq_sum_five (hw5_ne m),
          hden5, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hωj : ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((ω5 ^ m)⁻¹) ^ j =
            ω5 ^ ((-(j : ℤ) - (i : ℤ)) * (m : ℤ)) := by
          rw [inv_pow, ← pow_mul, ← zpow_natCast ω5 (m * j), ← zpow_neg, ← zpow_add₀ ω5_ne_zero]
          congr 1; push_cast; ring
        have hpow_j : (q ^ (6 * r + 2) * (ω5 ^ m * z)⁻¹) ^ j =
            (q ^ (6 * r + 2) * z⁻¹) ^ j * ((ω5 ^ m)⁻¹) ^ j := by
          rw [mul_inv, show q ^ (6 * r + 2) * ((ω5 ^ m)⁻¹ * z⁻¹) =
            (q ^ (6 * r + 2) * z⁻¹) * (ω5 ^ m)⁻¹ by ring, mul_pow]
        rw [hpow_j]
        calc ω5 ^ (-(i : ℤ) * (m : ℤ)) *
                ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
                  ((q ^ (6 * r + 2) * z⁻¹) ^ j * ((ω5 ^ m)⁻¹) ^ j /
                    (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)))
            = (-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
                (q ^ (6 * r + 2) * z⁻¹) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹) *
                (ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((ω5 ^ m)⁻¹) ^ j) := by ring
          _ = _ := by rw [hωj]
      rw [Finset.sum_congr rfl hexp_m, Finset.sum_comm]
      have hpick : ∀ j ∈ Finset.range 5,
          (∑ m ∈ Finset.range 5,
            ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
              (q ^ (6 * r + 2) * z⁻¹) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)) *
              ω5 ^ ((-(j : ℤ) - (i : ℤ)) * (m : ℤ))) =
          if j = 5 - i then
            5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
              (q ^ (6 * r + 2) * z⁻¹) ^ j / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)) else 0 := by
        intro j hj
        rw [← Finset.mul_sum, sum_ω5_zpow]
        have hj5 : j < 5 := Finset.mem_range.mp hj
        have hiff : (5 : ℤ) ∣ (-(j : ℤ) - (i : ℤ)) ↔ j = 5 - i := by
          constructor
          · rintro ⟨t, ht⟩; omega
          · rintro rfl; exact ⟨-1, by omega⟩
        simp only [hiff]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' (Finset.range 5) (5 - i)]
      simp only [Finset.mem_range, show 5 - i < 5 by omega, ↓reduceIte]
    rw [hinner]
    have hq_exp : q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ (6 * r + 2)) ^ (5 - i) =
        q ^ 3 * (q ^ 10) ^ (3 * r * (r + 3) / 2 + 1) * (q ^ (2 * i)) ^ (-3 * r - 1) := by
      have hdvd : (2 : ℤ) ∣ 3 * r * (r + 3) := by
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨3 * k * (k + k + 3), by ring⟩
        · exact ⟨3 * (2 * k + 1) * (k + 2), by ring⟩
      have h2 := Int.mul_ediv_cancel' hdvd
      rw [← zpow_natCast (q ^ (6 * r + 2)) (5 - i), ← zpow_mul, ← zpow_add₀ hqne,
        ← zpow_natCast q 3, ← zpow_natCast q 10, ← zpow_mul, ← zpow_natCast q (2 * i), ← zpow_mul,
        ← zpow_add₀ hqne, ← zpow_add₀ hqne]
      congr 1; rw [Nat.cast_sub (by omega : i ≤ 5)]; push_cast; linarith
    have hz_exp : z ^ (-5 * r) * (z⁻¹) ^ (5 - i) = z ^ i * (z ^ 5) ^ (-r - 1) := by
      rw [inv_pow, ← zpow_natCast z (5 - i), ← zpow_neg, ← zpow_add₀ hz0,
        ← zpow_natCast z i, ← zpow_natCast z 5, ← zpow_mul, ← zpow_add₀ hz0]
      congr 1; rw [Nat.cast_sub (by omega : i ≤ 5)]; push_cast; ring
    rw [mul_pow]
    calc 1 / 5 * 2 * (5 * ((-1 : ℂ) ^ r * q ^ (15 * r ^ 2 + 15 * r + 3) * z ^ (-5 * r) *
              ((q ^ (6 * r + 2)) ^ (5 - i) * (z⁻¹) ^ (5 - i)) /
                (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)))
        = 2 * (-1 : ℂ) ^ r * (q ^ (15 * r ^ 2 + 15 * r + 3) * (q ^ (6 * r + 2)) ^ (5 - i)) *
            (z ^ (-5 * r) * (z⁻¹) ^ (5 - i)) / (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹) := by ring
      _ = 2 * (-1 : ℂ) ^ r * (q ^ 3 * (q ^ 10) ^ (3 * r * (r + 3) / 2 + 1) *
              (q ^ (2 * i)) ^ (-3 * r - 1)) * (z ^ i * (z ^ 5) ^ (-r - 1)) /
            (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹) := by rw [hq_exp, hz_exp]
      _ = 2 * q ^ 3 * z ^ i * ((-1 : ℂ) ^ r * (q ^ 10) ^ (3 * r * (r + 3) / 2 + 1) *
            (q ^ (2 * i)) ^ (-3 * r - 1) * (z ^ 5) ^ (-r - 1) /
              (1 - (q ^ 10) ^ (3 * r + 1) * (z ^ 5)⁻¹)) := by ring
  -- Combine `H_nine i`, `A_expansion`, `hproj_BL`, `hproj_BM`
  have hT_eq : z ^ i * j ((q ^ (2 * i)) ^ 3 * z ^ 5) ((q ^ 10) ^ 3) = T_nine i z q := by
    simp only [T_nine, show (q ^ (2 * i)) ^ 3 = q ^ (6 * i) by rw [← pow_mul]; congr 1; ring,
      show (q ^ 10) ^ 3 = q ^ 30 by ring]
  simp only [H_nine, hi0, ↓reduceIte, hA, hproj_BL, hproj_BM]
  linear_combination -2 * q ^ 3 * g (q ^ (2 * i)) (q ^ 10) * hT_eq

private lemma proj_zpow_f5 {z : ℂ} (h : ℂ → ℂ) (r i : ℕ) (hr : r < 5) (hi : i < 5) :
    (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) *
      ((ω5 ^ m * z) ^ r * h ((ω5 ^ m * z) ^ 5))) =
    if r = i then z ^ r * h (z ^ 5) else 0 := by
  have hterm : ∀ m ∈ Finset.range 5,
      ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((ω5 ^ m * z) ^ r * h ((ω5 ^ m * z) ^ 5)) =
      (z ^ r * h (z ^ 5)) * ω5 ^ (((r : ℤ) - (i : ℤ)) * (m : ℤ)) := fun m _ ↦ by
    have h5 : (ω5 ^ m * z) ^ 5 = z ^ 5 := by
      rw [mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow, one_mul]
    have hωr : ω5 ^ (-(i : ℤ) * (m : ℤ)) * (ω5 ^ m) ^ r = ω5 ^ (((r : ℤ) - (i : ℤ)) * (m : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast ω5 (m * r), ← zpow_add₀ ω5_ne_zero]
      congr 1; push_cast; ring
    rw [h5, mul_pow]
    calc ω5 ^ (-(i : ℤ) * (m : ℤ)) * ((ω5 ^ m) ^ r * z ^ r * h (z ^ 5))
        = (z ^ r * h (z ^ 5)) * (ω5 ^ (-(i : ℤ) * (m : ℤ)) * (ω5 ^ m) ^ r) := by ring
      _ = _ := by rw [hωr]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_ω5_zpow]
  have hiff : (5 : ℤ) ∣ ((r : ℤ) - (i : ℤ)) ↔ r = i := by
    constructor
    · rintro ⟨t, ht⟩; omega
    · rintro rfl; simp
  simp only [hiff]; split_ifs <;> ring

private lemma proj_main_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    q * f0 q = c1 q - 2 * q ^ 3 * g (q ^ 2) (q ^ 10) ∧
    f1 q = c2 q - 2 * q ^ 3 * g (q ^ 4) (q ^ 10) := by
  obtain ⟨hz0, hznot, hT1_ne, hT2_ne⟩ := testPoint_props hq0 hq1
  set z : ℂ := (Real.sqrt ‖q‖ : ℂ)
  have hωz_ne : ∀ m : ℕ, ω5 ^ m * z ≠ 0 := fun m ↦ mul_ne_zero (pow_ne_zero m ω5_ne_zero) hz0
  have hωz_not5 : ∀ m : ℕ, ∀ k : ℤ, (ω5 ^ m * z) ^ 5 ≠ (q ^ 10) ^ k := fun m k hk ↦ by
    rw [mul_pow, ← pow_mul, mul_comm m 5, pow_mul, ω5_pow_five, one_pow, one_mul] at hk
    exact hznot k hk
  have hωz_not2 : ∀ m : ℕ, ∀ k : ℤ, ω5 ^ m * z ≠ (q ^ 2) ^ k := fun m k hk ↦ by
    apply hωz_not5 m k
    rw [hk, ← zpow_natCast ((q ^ 2) ^ k) 5, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show (q ^ 2) ^ 5 = q ^ 10 by ring]
  -- Equate `B_expansion` and `nine_theta_decomposition` at `ω5^m * z`
  have heq_m : ∀ m : ℕ,
      q * f0 q * (T_nine 1 (ω5 ^ m * z) q + T_nine 4 (ω5 ^ m * z) q) +
      f1 q * (T_nine 2 (ω5 ^ m * z) q + T_nine 3 (ω5 ^ m * z) q) +
      BL (ω5 ^ m * z) q + BM (ω5 ^ m * z) q =
      c1 q * (T_nine 1 (ω5 ^ m * z) q + T_nine 4 (ω5 ^ m * z) q) +
      c2 q * (T_nine 2 (ω5 ^ m * z) q + T_nine 3 (ω5 ^ m * z) q) +
      H_nine 0 (ω5 ^ m * z) q + H_nine 1 (ω5 ^ m * z) q + H_nine 2 (ω5 ^ m * z) q +
      H_nine 3 (ω5 ^ m * z) q + H_nine 4 (ω5 ^ m * z) q := fun m ↦ by
    have h1 := B_expansion hq0 hq1 (hωz_ne m) (hωz_not2 m)
    have h2 := nine_theta_decomposition hq0 hq1 (hωz_ne m) (hωz_not5 m)
    have hsum5 : ∑ r ∈ Finset.range 5, H_nine r (ω5 ^ m * z) q =
        H_nine 0 (ω5 ^ m * z) q + H_nine 1 (ω5 ^ m * z) q + H_nine 2 (ω5 ^ m * z) q +
        H_nine 3 (ω5 ^ m * z) q + H_nine 4 (ω5 ^ m * z) q := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [T_nine, pow_one, show 6 * 1 = 6 by rfl, show 6 * 2 = 12 by rfl,
      show 6 * 3 = 18 by rfl, show 6 * 4 = 24 by rfl]
    rw [hsum5, G_nine] at h2
    simp only [T_nine, pow_one, show 6 * 1 = 6 by rfl, show 6 * 2 = 12 by rfl,
      show 6 * 3 = 18 by rfl, show 6 * 4 = 24 by rfl] at h2
    linear_combination h2 - h1
  have hproj_T : ∀ (r i : ℕ), 1 ≤ r → r ≤ 4 → i < 5 →
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * T_nine r (ω5 ^ m * z) q) =
      if r = i then T_nine r z q else 0 := fun r i _ hr4 hi ↦
    proj_zpow_f5 (fun u ↦ j (q ^ (6 * r) * u) (q ^ 30)) r i (by omega) hi
  have hproj_H : ∀ (r i : ℕ), r ≤ 4 → i < 5 →
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * H_nine r (ω5 ^ m * z) q) =
      if r = i then H_nine r z q else 0 := fun r i hr4 hi ↦ by
    by_cases hr0 : r = 0
    · subst hr0
      have h := proj_zpow_f5 (z := z)
        (fun u ↦ 2 * q ^ 3 * Jprod 10 q ^ 2 * j (u ^ 2) (q ^ 30) / j u (q ^ 10)) 0 i (by omega) hi
      simpa only [H_nine, ↓reduceIte, pow_zero, one_mul, show ∀ w : ℂ, (w ^ 5) ^ 2 = w ^ 10 by intro w; ring] using h
    · have h := proj_zpow_f5 (z := z) (fun u ↦ -2 * q ^ 3 * A u (q ^ (2 * r)) (q ^ 10)) r i (by omega) hi
      have hL : ∀ m : ℕ, H_nine r (ω5 ^ m * z) q =
          (ω5 ^ m * z) ^ r * (-2 * q ^ 3 * A ((ω5 ^ m * z) ^ 5) (q ^ (2 * r)) (q ^ 10)) := fun m ↦ by
        simp only [H_nine, hr0, ↓reduceIte]; ring
      have hR : H_nine r z q = z ^ r * (-2 * q ^ 3 * A (z ^ 5) (q ^ (2 * r)) (q ^ 10)) := by
        simp only [H_nine, hr0, ↓reduceIte]; ring
      simp_rw [hL, hR]; exact h
  have happly_Pi : ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) *
        (q * f0 q * (T_nine 1 (ω5 ^ m * z) q + T_nine 4 (ω5 ^ m * z) q) +
         f1 q * (T_nine 2 (ω5 ^ m * z) q + T_nine 3 (ω5 ^ m * z) q) +
         BL (ω5 ^ m * z) q + BM (ω5 ^ m * z) q)) =
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) *
        (c1 q * (T_nine 1 (ω5 ^ m * z) q + T_nine 4 (ω5 ^ m * z) q) +
         c2 q * (T_nine 2 (ω5 ^ m * z) q + T_nine 3 (ω5 ^ m * z) q) +
         H_nine 0 (ω5 ^ m * z) q + H_nine 1 (ω5 ^ m * z) q + H_nine 2 (ω5 ^ m * z) q +
         H_nine 3 (ω5 ^ m * z) q + H_nine 4 (ω5 ^ m * z) q)) := fun i _ _ ↦
    congrArg ((1 / 5 : ℂ) * ·) (Finset.sum_congr rfl fun m _ ↦ congrArg _ (heq_m m))
  have hlin : ∀ (i : ℕ) (a b : ℂ) (f g1 g2 g3 g4 g5 g6 : ℕ → ℂ),
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) *
        (a * (g1 m + g4 m) + b * (g2 m + g3 m) + g5 m + g6 m)) =
      a * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g1 m) +
      a * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g4 m) +
      b * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g2 m) +
      b * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g3 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g5 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g6 m) := by
    intro i a b _ g1 g2 g3 g4 g5 g6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have hlinR : ∀ (i : ℕ) (a b : ℂ) (g1 g2 g3 g4 h0 h1 h2 h3 h4 : ℕ → ℂ),
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) *
        (a * (g1 m + g4 m) + b * (g2 m + g3 m) + h0 m + h1 m + h2 m + h3 m + h4 m)) =
      a * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g1 m) +
      a * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g4 m) +
      b * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g2 m) +
      b * ((1 / 5 : ℂ) * ∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * g3 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * h0 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * h1 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * h2 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * h3 m) +
      (1 / 5 : ℂ) * (∑ m ∈ Finset.range 5, ω5 ^ (-(i : ℤ) * (m : ℤ)) * h4 m) := by
    intro i a b g1 g2 g3 g4 h0 h1 h2 h3 h4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  constructor
  · have h1 := happly_Pi 1 le_rfl (by omega)
    rw [hlin 1 (q * f0 q) (f1 q) (fun _ ↦ 0), hlinR 1 (c1 q) (c2 q)] at h1
    rw [hproj_T 1 1 (by omega) (by omega) (by omega),
      hproj_T 2 1 (by omega) (by omega) (by omega),
      hproj_T 3 1 (by omega) (by omega) (by omega),
      hproj_T 4 1 (by omega) (by omega) (by omega),
      hproj_H 0 1 (by omega) (by omega),
      hproj_H 1 1 (by omega) (by omega),
      hproj_H 2 1 (by omega) (by omega),
      hproj_H 3 1 (by omega) (by omega),
      hproj_H 4 1 (by omega) (by omega)] at h1
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 1 by omega] at h1
    have hH1 := proj_H_nine_eq hq0 hq1 hz0 hznot (i := 1) le_rfl (by omega)
    rw [show 2 * 1 = 2 by rfl] at hH1
    have hmul : (q * f0 q - (c1 q - 2 * q ^ 3 * g (q ^ 2) (q ^ 10))) * T_nine 1 z q = 0 := by
      linear_combination h1 + hH1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hT1_ne)
  · have h2 := happly_Pi 2 (by omega) le_rfl
    rw [hlin 2 (q * f0 q) (f1 q) (fun _ ↦ 0), hlinR 2 (c1 q) (c2 q)] at h2
    rw [hproj_T 1 2 (by omega) (by omega) (by omega),
      hproj_T 2 2 (by omega) (by omega) (by omega),
      hproj_T 3 2 (by omega) (by omega) (by omega),
      hproj_T 4 2 (by omega) (by omega) (by omega),
      hproj_H 0 2 (by omega) (by omega),
      hproj_H 1 2 (by omega) (by omega),
      hproj_H 2 2 (by omega) (by omega),
      hproj_H 3 2 (by omega) (by omega),
      hproj_H 4 2 (by omega) (by omega)] at h2
    simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 2 by omega] at h2
    have hH2 := proj_H_nine_eq hq0 hq1 hz0 hznot (i := 2) (by omega) le_rfl
    rw [show 2 * 2 = 4 by rfl] at hH2
    have hmul : (f1 q - (c2 q - 2 * q ^ 3 * g (q ^ 4) (q ^ 10))) * T_nine 2 z q = 0 := by
      linear_combination h2 + hH2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hT2_ne)

/-! ### Row 10.1.2: First and second mock theta conjectures (`p9:thm:MTC`) -/

/-- **Theorem 10.1.2 (First mock theta conjecture)** (`p9:thm:MTC`, Hickerson 1988).
For `0 < ‖q‖ < 1`,
`f₀(q) + 2 Φ(q²) = (q⁵; q¹⁰)_∞² (q¹⁰; q¹⁰)_∞ / ((q; q⁵)_∞ (q⁴; q⁵)_∞)`. -/
theorem mock_theta_conjecture_f0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    f0 q + 2 * Phi (q ^ 2) =
      qPochhammerInf (q ^ 5) (q ^ 10) ^ 2 * qPochhammerInf (q ^ 10) (q ^ 10) /
        (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ5_ne : Jprod 5 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 5 (by omega)
  have h15_ne : qPochhammerInf q (q ^ 5) ≠ 0 := by
    simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq1 (a := 1) (m := 5) le_rfl (by omega)
  have h45_ne : qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (a := 4) (m := 5) (by omega) (by omega)
  have hmain := (proj_main_eq hq0 hq1).1
  have hPhi : Phi (q ^ 2) = q ^ 2 * g (q ^ 2) (q ^ 10) := by
    have h := Phi_eq_g (pow_ne_zero 2 hqne)
    simpa only [show (q ^ 2) ^ 5 = q ^ 10 by ring] using h
  have hP2 := (product_identities hq0 hq1).2.1.1
  have hexp4 : ∀ {a m : ℕ}, 1 ≤ a → a < m →
      J (a : ℤ) m q = qPochhammerInf (q ^ a) (q ^ m) * qPochhammerInf (q ^ (m - a)) (q ^ m) *
        qPochhammerInf (q ^ m) (q ^ m) :=
    fun ha ham ↦ ((exponent_function_principle hq0 hq1).2.2.2 ha ham).1
  have hJ510 : J 5 10 q = qPochhammerInf (q ^ 5) (q ^ 10) ^ 2 * qPochhammerInf (q ^ 10) (q ^ 10) := by
    have h := hexp4 (a := 5) (m := 10) (by omega) (by omega)
    simpa only [Nat.cast_ofNat, show 10 - 5 = 5 by rfl, sq] using h
  have hJ15 : J 1 5 q = qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) * Jprod 5 q := by
    have h := hexp4 (a := 1) (m := 5) le_rfl (by omega)
    simpa only [Nat.cast_one, pow_one, show 5 - 1 = 4 by rfl, Jprod] using h
  have hJ15_ne : J 1 5 q ≠ 0 := by rw [hJ15]; exact mul_ne_zero (mul_ne_zero h15_ne h45_ne) hJ5_ne
  have hc1_eq : c1 q / q = J 5 10 q * Jprod 5 q / J 1 5 q := by
    simp only [c1]
    field_simp [hqne, hJ1_ne, hJ15_ne]
    linear_combination J 5 10 q * hP2
  have hf0 : f0 q + 2 * Phi (q ^ 2) = c1 q / q := by
    rw [hPhi]
    apply mul_left_cancel₀ hqne
    rw [mul_div_cancel₀ _ hqne]
    linear_combination hmain
  rw [hf0, hc1_eq, hJ510, hJ15]
  field_simp [h15_ne, h45_ne, hJ5_ne]

/-- **Theorem 10.1.2 (Second mock theta conjecture)** (`p9:thm:MTC`, Hickerson 1988).
For `0 < ‖q‖ < 1`,
`f₁(q) + 2 q⁻¹ Ψ(q²) = (q⁵; q¹⁰)_∞² (q¹⁰; q¹⁰)_∞ / ((q²; q⁵)_∞ (q³; q⁵)_∞)`. -/
theorem mock_theta_conjecture_f1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    f1 q + 2 * q⁻¹ * Psi (q ^ 2) =
      qPochhammerInf (q ^ 5) (q ^ 10) ^ 2 * qPochhammerInf (q ^ 10) (q ^ 10) /
        (qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ5_ne : Jprod 5 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 5 (by omega)
  have h25_ne : qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (a := 2) (m := 5) (by omega) (by omega)
  have h35_ne : qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (a := 3) (m := 5) (by omega) (by omega)
  have hmain := (proj_main_eq hq0 hq1).2
  have hPsi : Psi (q ^ 2) = q ^ 4 * g (q ^ 4) (q ^ 10) := by
    have h := Psi_eq_g (pow_ne_zero 2 hqne)
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 5 = q ^ 10 by ring] using h
  have hP2 := (product_identities hq0 hq1).2.1.1
  have hexp4 : ∀ {a m : ℕ}, 1 ≤ a → a < m →
      J (a : ℤ) m q = qPochhammerInf (q ^ a) (q ^ m) * qPochhammerInf (q ^ (m - a)) (q ^ m) *
        qPochhammerInf (q ^ m) (q ^ m) :=
    fun ha ham ↦ ((exponent_function_principle hq0 hq1).2.2.2 ha ham).1
  have hJ510 : J 5 10 q = qPochhammerInf (q ^ 5) (q ^ 10) ^ 2 * qPochhammerInf (q ^ 10) (q ^ 10) := by
    have h := hexp4 (a := 5) (m := 10) (by omega) (by omega)
    simpa only [Nat.cast_ofNat, show 10 - 5 = 5 by rfl, sq] using h
  have hJ25 : J 2 5 q = qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5) * Jprod 5 q := by
    have h := hexp4 (a := 2) (m := 5) (by omega) (by omega)
    simpa only [Nat.cast_ofNat, show 5 - 2 = 3 by rfl, Jprod] using h
  have hJ25_ne : J 2 5 q ≠ 0 := by rw [hJ25]; exact mul_ne_zero (mul_ne_zero h25_ne h35_ne) hJ5_ne
  have hc2_eq : c2 q = J 5 10 q * Jprod 5 q / J 2 5 q := by
    simp only [c2]
    field_simp [hJ1_ne, hJ25_ne]
    linear_combination J 5 10 q * hP2
  have hf1 : f1 q + 2 * q⁻¹ * Psi (q ^ 2) = c2 q := by
    rw [hPsi]
    have hq3 : 2 * q⁻¹ * (q ^ 4 * g (q ^ 4) (q ^ 10)) = 2 * q ^ 3 * g (q ^ 4) (q ^ 10) := by
      field_simp [hqne]
    rw [hq3]; linear_combination hmain
  rw [hf1, hc2_eq, hJ510, hJ25]
  field_simp [h25_ne, h35_ne, hJ5_ne]

end MockTheta.MockThetaConjectures.Hickerson
