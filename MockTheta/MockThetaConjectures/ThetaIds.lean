import MockTheta.MockThetaConjectures.Functional

/-!
# Hickerson's theta identities

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.3 A functional equation lemma and four theta identities (continued).

Proves Hickerson's cubic identity (`p9:thm:cubic`), the two-product identity and its difference
form (`p9:thm:two-product`, `p9:cor:two-product-diff`), the residues of `1/j`
(`p9:lem:residue`), Kronecker's bilateral sum (`p9:thm:kronecker`), and the double sum with the
sign function `sg` (`p9:thm:double`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.cubic_identity` — the cubic identity.
* `MockTheta.MockThetaConjectures.Hickerson.product_to_sum`, `theta_difference` — the two-product identity and its difference form.
* `MockTheta.MockThetaConjectures.Hickerson.residue_inv_j` — residues of `1/j`.
* `MockTheta.MockThetaConjectures.Hickerson.kronecker_bilateral` — Kronecker's bilateral sum.
* `MockTheta.MockThetaConjectures.Hickerson.sg`, `double_sum_sg` — the sign function and the double sum.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.3.5`, `10.3.6`,
`10.3.7`, `10.3.8`, `10.3.9`, `10.3.10`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Theorem 10.3.5 — Cubic identity (Hickerson Thm. 1.0) -/

/-- Differentiability of `z ↦ j (c * z ^ m) p` on `ℂˣ` for `c ≠ 0`, `0 < ‖p‖ < 1`. -/
lemma differentiableOn_j_mul_pow {p c : ℂ} (hp0 : 0 < ‖p‖) (hp1 : ‖p‖ < 1) (hc : c ≠ 0) (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ j (c * z ^ m) p) {(0 : ℂ)}ᶜ := by
  have hj_diff := (j_zeros hp0 hp1).1
  intro z hz
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  have hcz : c * z ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero m hz')
  have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ j x p) (c * z ^ m) :=
    hj_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hcz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ c * w ^ m) z :=
    (differentiableAt_id.pow m).const_mul c
  exact (DifferentiableAt.comp (g := fun x : ℂ ↦ j x p) (f := fun w : ℂ ↦ c * w ^ m) z h1 h2).differentiableWithinAt

/-- Differentiability of `z ↦ j (c * z⁻¹) p` on `ℂˣ` for `c ≠ 0`, `0 < ‖p‖ < 1`. -/
lemma differentiableOn_j_mul_inv {p c : ℂ} (hp0 : 0 < ‖p‖) (hp1 : ‖p‖ < 1) (hc : c ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ j (c * z⁻¹) p) {(0 : ℂ)}ᶜ := by
  have hj_diff := (j_zeros hp0 hp1).1
  intro z hz
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  have hcz : c * z⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hz')
  have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ j x p) (c * z⁻¹) :=
    hj_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hcz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ c * w⁻¹) z :=
    (differentiableAt_id.inv hz').const_mul c
  exact (DifferentiableAt.comp (g := fun x : ℂ ↦ j x p) (f := fun w : ℂ ↦ c * w⁻¹) z h1 h2).differentiableWithinAt

/-- **Theorem 10.3.5** (`p9:thm:cubic`, Hickerson Thm. 1.0). For `0 < ‖q‖ < 1`, `x ≠ 0`, and
`x ∉ q ^ ℤ`,
`j (q * x ^ 3) (q ^ 3) + x * j (q ^ 2 * x ^ 3) (q ^ 3) = Jprod 1 q * j (x ^ 2) q / j x q`. -/
theorem cubic_identity {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) :
    j (q * x ^ 3) (q ^ 3) + x * j (q ^ 2 * x ^ 3) (q ^ 3) =
      Jprod 1 q * j (x ^ 2) q / j x q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hjx_ne : j x q ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hx).mp h0
    exact hxq k hk
  rw [eq_div_iff hjx_ne, mul_comm _ (j x q)]
  set D : ℂ → ℂ := fun z ↦
    j z q * (j (q * z ^ 3) (q ^ 3) + z * j (q ^ 2 * z ^ 3) (q ^ 3)) - Jprod 1 q * j (z ^ 2) q
  suffices hD0 : ∀ z : ℂ, z ≠ 0 → D z = 0 from sub_eq_zero.mp (hD0 x hx)
  have hD_diff : DifferentiableOn ℂ D {(0 : ℂ)}ᶜ := by
    have h1 : DifferentiableOn ℂ (fun z ↦ j z q) {(0 : ℂ)}ᶜ := (j_zeros hq0 hq1).1
    have h2 : DifferentiableOn ℂ (fun z ↦ j (q * z ^ 3) (q ^ 3)) {(0 : ℂ)}ᶜ :=
      differentiableOn_j_mul_pow hq30 hq31 hqne 3
    have h3 : DifferentiableOn ℂ (fun z ↦ j (q ^ 2 * z ^ 3) (q ^ 3)) {(0 : ℂ)}ᶜ :=
      differentiableOn_j_mul_pow hq30 hq31 (pow_ne_zero 2 hqne) 3
    have h4 : DifferentiableOn ℂ (fun z ↦ j (z ^ 2) q) {(0 : ℂ)}ᶜ := by
      simpa only [one_mul] using differentiableOn_j_mul_pow hq0 hq1 one_ne_zero 2
    exact (h1.mul (h2.add (differentiableOn_id.mul h3))).sub (h4.const_mul (Jprod 1 q))
  have hD_fe : ∀ z : ℂ, z ≠ 0 → D (q * z) = q⁻¹ * z ^ (-(4 : ℕ) : ℤ) * D z := by
    intro z hz
    simp only [D]
    have hj1 : j (q * z) q = -z⁻¹ * j z q := j_mul_q hq0 hq1 hz
    have hj2 : j (q * (q * z) ^ 3) (q ^ 3) = -(q * z ^ 3)⁻¹ * j (q * z ^ 3) (q ^ 3) := by
      rw [show q * (q * z) ^ 3 = q ^ 3 * (q * z ^ 3) by ring]
      exact j_mul_q hq30 hq31 (mul_ne_zero hqne (pow_ne_zero 3 hz))
    have hj3 : j (q ^ 2 * (q * z) ^ 3) (q ^ 3) = -(q ^ 2 * z ^ 3)⁻¹ * j (q ^ 2 * z ^ 3) (q ^ 3) := by
      rw [show q ^ 2 * (q * z) ^ 3 = q ^ 3 * (q ^ 2 * z ^ 3) by ring]
      exact j_mul_q hq30 hq31 (mul_ne_zero (pow_ne_zero 2 hqne) (pow_ne_zero 3 hz))
    have hj4 : j ((q * z) ^ 2) q = q⁻¹ * z ^ (-(4 : ℕ) : ℤ) * j (z ^ 2) q := by
      rw [show (q * z) ^ 2 = q * (q * z ^ 2) by ring,
        j_mul_q hq0 hq1 (mul_ne_zero hqne (pow_ne_zero 2 hz)),
        j_mul_q hq0 hq1 (pow_ne_zero 2 hz), zpow_neg, zpow_natCast]
      field_simp [hqne, hz]
    rw [hj1, hj2, hj3, hj4, zpow_neg, zpow_natCast]
    field_simp [hqne, hz]
    ring
  have hj1_0 : j 1 q = 0 := ((j_zeros hq0 hq1).2.1 one_ne_zero).mpr ⟨0, by simp⟩
  have hD1 : D 1 = 0 := by simp [D, hj1_0]
  have hDm1 : D (-1) = 0 := by
    simp only [D]
    have hsym : j (q ^ 2 * (-1 : ℂ) ^ 3) (q ^ 3) = j (q * (-1 : ℂ) ^ 3) (q ^ 3) := by
      have hdiv : q ^ 3 / (q * (-1 : ℂ) ^ 3) = q ^ 2 * (-1 : ℂ) ^ 3 := by
        field_simp [hqne]
      rw [← hdiv]
      exact j_symm hq30 (by simp [hqne])
    rw [hsym, show (-1 : ℂ) ^ 2 = 1 by norm_num, hj1_0]
    ring
  have hDu : ∀ u : ℂ, u ^ 2 + u + 1 = 0 → D u = 0 := by
    intro u hu
    have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hu
    have hune : u ≠ 0 := fun h0 ↦ by rw [h0] at hu; norm_num at hu
    have hJ13 : j q (q ^ 3) = Jprod 1 q := by
      have h := (J_rules hq0 hq1 (m := 1) (by omega)).1
      simpa [J] using h.symm
    have hJ23 : j (q ^ 2) (q ^ 3) = Jprod 1 q := by
      have hdiv : q ^ 3 / q = q ^ 2 := by field_simp [hqne]
      rw [← hdiv, j_symm hq30 hqne, hJ13]
    have hju2 : j (u ^ 2) q = (1 + u) * j u q := by
      have hu2 : u ^ 2 = q / (q * u) := by
        field_simp [hqne, hune]
        linear_combination (u - 1) * hu
      rw [hu2, j_symm hq0 (mul_ne_zero hqne hune), j_mul_q hq0 hq1 hune]
      have hinv : -u⁻¹ = 1 + u := by
        field_simp [hune]
        linear_combination -hu
      rw [hinv]
    simp only [D, hu3, mul_one, hJ13, hJ23, hju2]
    ring
  set ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * I) / 2
  have hω_eq : ω ^ 2 + ω + 1 = 0 := by
    simp only [ω]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    ring_nf
    rw [Complex.I_sq, hsq3]
    ring
  have hω2_eq : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_eq
    linear_combination ω * hω3 + hω_eq
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [ω, Complex.normSq_div, Complex.normSq_add, Complex.normSq_neg, Complex.normSq_one,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, Complex.normSq_ofNat]
      have hre : ((-1 : ℂ) * starRingEnd ℂ ((Real.sqrt 3 : ℂ) * I)).re = 0 := by
        simp [Complex.conj_ofReal]
      rw [hre, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg ω]
  have hω2_norm : ‖ω ^ 2‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
  set s : ℂ := cexp (Complex.log q / 2)
  have hs2 : s ^ 2 = q := by
    simp only [s, sq, ← Complex.exp_add, add_halves, Complex.exp_log hqne]
  have hsne : s ≠ 0 := Complex.exp_ne_zero _
  have hs_norm : ‖s‖ = Real.sqrt ‖q‖ := by
    simp only [s, Complex.norm_exp, Complex.div_ofNat_re, Complex.log_re,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]
    congr 1; ring
  have hs_mem : s ∈ fundAnnulus q 1 := by
    refine ⟨?_, ?_⟩
    · rw [mul_one, hs_norm]
      have hlt : ‖q‖ ^ 2 < ‖q‖ := by nlinarith
      have h1 : ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
      conv_lhs => rw [h1]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    · rw [hs_norm]
      exact (Real.sqrt_le_one).mpr hq1.le
  have hDs : D s = 0 := by
    simp only [D, hs2]
    have hjq0 : j q q = 0 := ((j_zeros hq0 hq1).2.1 hqne).mpr ⟨1, by simp⟩
    have hq2s : j (q * s ^ 3) (q ^ 3) = j s (q ^ 3) := by
      have h1 : q * s ^ 3 = q ^ 3 / s := by
        field_simp [hsne]
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = q ^ 2 := by rw [hs2]
      rw [h1, j_symm hq30 hsne]
    have hq3s : s * j (q ^ 2 * s ^ 3) (q ^ 3) = -j s (q ^ 3) := by
      have h1 : q ^ 2 * s ^ 3 = q ^ 3 * s := by
        calc q ^ 2 * s ^ 3 = q ^ 2 * (s ^ 2 * s) := by ring
          _ = q ^ 3 * s := by rw [hs2]; ring
      rw [h1, j_mul_q hq30 hq31 hsne]
      field_simp [hsne]
    rw [hjq0, hq2s, hq3s]
    ring
  -- Show the 5 zeros `{1, -1, ω, ω^2, s}` are pairwise distinct
  have h1_m1 : (1 : ℂ) ≠ -1 := by norm_num
  have hω_im : ω.im ≠ 0 := by
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [ω, Complex.div_ofNat_im, Complex.add_im, Complex.neg_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  have hω2_im : (ω ^ 2).im ≠ 0 := by
    have h1 : (ω ^ 2).im = -ω.im := by
      have := congrArg Complex.im hω_eq
      simp only [Complex.add_im, Complex.one_im, Complex.zero_im] at this
      linarith
    rw [h1]; exact neg_ne_zero.mpr hω_im
  have hω_ne_1 : ω ≠ 1 := fun h ↦ hω_im (by rw [h]; simp)
  have hω_ne_m1 : ω ≠ -1 := fun h ↦ hω_im (by rw [h]; simp)
  have hω2_ne_1 : ω ^ 2 ≠ 1 := fun h ↦ hω2_im (by rw [h]; simp)
  have hω2_ne_m1 : ω ^ 2 ≠ -1 := fun h ↦ hω2_im (by rw [h]; simp)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := fun h ↦ by
    have h1 := congrArg Complex.im h
    have h2 : (ω ^ 2).im = -ω.im := by
      have := congrArg Complex.im hω_eq
      simp only [Complex.add_im, Complex.one_im, Complex.zero_im] at this
      linarith
    exact hω_im (by linarith)
  have hs_lt1 : ‖s‖ < 1 := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [hs_norm, h1]
    exact Real.sqrt_lt_sqrt (norm_nonneg q) hq1
  have hs_ne_1 : s ≠ 1 := fun h ↦ by rw [h, norm_one] at hs_lt1; linarith
  have hs_ne_m1 : s ≠ -1 := fun h ↦ by rw [h, norm_neg, norm_one] at hs_lt1; linarith
  have hs_ne_ω : s ≠ ω := fun h ↦ by rw [h, hω_norm] at hs_lt1; linarith
  have hs_ne_ω2 : s ≠ ω ^ 2 := fun h ↦ by rw [h, hω2_norm] at hs_lt1; linarith
  set S : Finset ℂ := {1, -1, ω, ω ^ 2, s}
  have hScard : 4 < S.card := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp [hs_ne_ω2.symm]
    · simp [hω_ne_ω2, hs_ne_ω.symm]
    · simp [hω_ne_m1.symm, hω2_ne_m1.symm, hs_ne_m1.symm]
    · simp [h1_m1, hω_ne_1.symm, hω2_ne_1.symm, hs_ne_1.symm]
  have hS : ∀ w ∈ S, w ∈ fundAnnulus q 1 ∧ D w = 0 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by simp [hq1], by simp⟩, hD1⟩
    · exact ⟨⟨by simp [hq1], by simp⟩, hDm1⟩
    · exact ⟨⟨by simp [hω_norm, hq1], by simp [hω_norm]⟩, hDu ω hω_eq⟩
    · exact ⟨⟨by simp [hω2_norm, hq1], by simp [hω2_norm]⟩, hDu (ω ^ 2) hω2_eq⟩
    · exact ⟨hs_mem, hDs⟩
  exact eq_zero_of_card_zeros_gt hq0 hq1 (inv_ne_zero hqne) hD_diff hD_fe one_pos hScard hS

/-! ### Theorem 10.3.6 — Product-to-sum identity (Hickerson Thm. 1.1) -/

/-- Absolute summability of the Jacobi triple product series for `j x q`. -/
lemma summable_norm_j_jtp {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable (fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * x ^ n‖) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hterm : ∀ n : ℤ, ‖(-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * x ^ n‖ =
      ‖q‖ ^ (n * (n - 1) / 2) * ‖x‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, norm_zpow]
  simp_rw [hterm]
  rw [summable_int_iff_summable_nat_and_neg]
  have haux : ∀ (R : ℝ), 0 < R → Summable (fun n : ℕ ↦ ‖q‖ ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * R ^ n) := by
    intro R hR
    have ht : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
    have hpos : 0 < (2 * R)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
    have hqK : ‖q‖ ^ K * R ≤ (1 / 2 : ℝ) := by
      have h1 : ‖q‖ ^ K < (2 * R)⁻¹ := hK K le_rfl
      have h2 : ‖q‖ ^ K * (2 * R) < 1 := by
        calc ‖q‖ ^ K * (2 * R) < (2 * R)⁻¹ * (2 * R) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop (2 * K + 1)] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (norm_nonneg q) _) (pow_nonneg hR.le _))]
    have hexp : ((K * n : ℕ) : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 := by
      have h1 : 2 * (K * n : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
        have h2 : (2 * K : ℤ) ≤ (n : ℤ) - 1 := by omega
        nlinarith [Int.natCast_nonneg n]
      omega
    have hqle : ‖q‖ ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) ≤ (‖q‖ ^ K) ^ n := by
      rw [← pow_mul, ← zpow_natCast]
      exact (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hexp
    calc ‖q‖ ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * R ^ n
        ≤ (‖q‖ ^ K) ^ n * R ^ n := mul_le_mul_of_nonneg_right hqle (pow_nonneg hR.le _)
      _ = (‖q‖ ^ K * R) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hqK n
  constructor
  · simpa only [zpow_natCast] using haux ‖x‖ hx0
  · have hpos := haux (‖x‖⁻¹ * ‖q‖) (mul_pos (inv_pos.mpr hx0) hq0)
    refine hpos.congr fun n ↦ ?_
    have hexp : (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = (n : ℤ) * ((n : ℤ) - 1) / 2 + (n : ℤ) := by
      have hrew : (-(n : ℤ)) * (-(n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * (n : ℤ) := by ring
      rw [hrew, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
    rw [hexp, zpow_add₀ hq0.ne', zpow_neg, zpow_natCast, zpow_natCast, mul_pow, inv_pow]
    ring

/-- Even/odd parity bijection `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ`:
`inl (r, s) ↦ (r - s, r + s)` (even sum) and `inr (r, s) ↦ (r - s + 1, r + s)` (odd sum). -/
private def parityEquivIntProd : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (r, s) => (r - s, r + s)
    | Sum.inr (r, s) => (r - s + 1, r + s)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.2 - p.1 + 1) / 2)
  left_inv x := by
    rcases x with ⟨r, s⟩ | ⟨r, s⟩
    · have hev : (r - s + (r + s)) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      congr 1; ext <;> omega
    · have hodd : (r - s + 1 + (r + s)) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      congr 1; ext <;> omega
  right_inv p := by
    by_cases hev : (p.1 + p.2) % 2 = 0
    · simp only [hev, ↓reduceIte]
      ext <;> omega
    · simp only [hev, ↓reduceIte]
      ext <;> omega

/-- **Theorem 10.3.6** (`p9:thm:two-product`, Hickerson Thm. 1.1). For `0 < ‖q‖ < 1` and
`x, y ≠ 0`,
`j x q * j y q = j (-x * y) (q ^ 2) * j (-q * x⁻¹ * y) (q ^ 2) - x * j (-q * x * y) (q ^ 2) * j (-x⁻¹ * y) (q ^ 2)`. -/
theorem product_to_sum {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    j x q * j y q =
      j (-x * y) (q ^ 2) * j (-q * x⁻¹ * y) (q ^ 2) -
        x * j (-q * x * y) (q ^ 2) * j (-x⁻¹ * y) (q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  set fx : ℤ → ℂ := fun m ↦ (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * x ^ m
  set fy : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * y ^ n
  have hfx_s : Summable (fun m ↦ ‖fx m‖) := summable_norm_j_jtp hq0 hq1 hx
  have hfy_s : Summable (fun n ↦ ‖fy n‖) := summable_norm_j_jtp hq0 hq1 hy
  have htsum_mul : ∀ {f g : ℤ → ℂ}, Summable (fun m ↦ ‖f m‖) → Summable (fun n ↦ ‖g n‖) →
      (∑' m : ℤ, f m) * (∑' n : ℤ, g n) = ∑' p : ℤ × ℤ, f p.1 * g p.2 := by
    intro f g hf hg
    have hp : Summable (fun p : ℤ × ℤ ↦ f p.1 * g p.2) :=
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
        (fun p ↦ by rw [norm_mul])
    rw [hp.tsum_prod' (fun m ↦ hg.of_norm.mul_left (f m))]
    simp_rw [tsum_mul_left, tsum_mul_right]
  have hprod_s : Summable (fun p : ℤ × ℤ ↦ fx p.1 * fy p.2) :=
    (hfx_s.mul_of_nonneg hfy_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      (fun p ↦ by rw [norm_mul])
  rw [j_jtp hq0 hq1 hx, j_jtp hq0 hq1 hy]
  change (∑' m : ℤ, fx m) * (∑' n : ℤ, fy n) = _
  rw [htsum_mul hfx_s hfy_s, ← parityEquivIntProd.tsum_eq (fun p : ℤ × ℤ ↦ fx p.1 * fy p.2)]
  have hsum_s : Summable (fun u : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦ fx (parityEquivIntProd u).1 * fy (parityEquivIntProd u).2) :=
    parityEquivIntProd.summable_iff.mpr hprod_s
  rw [(hsum_s.comp_injective Sum.inl_injective).tsum_sum (hsum_s.comp_injective Sum.inr_injective)]
  -- Evaluate the two `ℤ × ℤ` sums
  have hne1 : -x * y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx) hy
  have hne2 : -q * x⁻¹ * y ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hqne) (inv_ne_zero hx)) hy
  have hne3 : -q * x * y ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hqne) hx) hy
  have hne4 : -x⁻¹ * y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hx)) hy
  set a1 : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * (q ^ 2) ^ (r * (r - 1) / 2) * (-x * y) ^ r
  set b1 : ℤ → ℂ := fun s ↦ (-1 : ℂ) ^ s * (q ^ 2) ^ (s * (s - 1) / 2) * (-q * x⁻¹ * y) ^ s
  set a2 : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * (q ^ 2) ^ (r * (r - 1) / 2) * (-q * x * y) ^ r
  set b2 : ℤ → ℂ := fun s ↦ (-1 : ℂ) ^ s * (q ^ 2) ^ (s * (s - 1) / 2) * (-x⁻¹ * y) ^ s
  have ha1_s : Summable (fun r ↦ ‖a1 r‖) := summable_norm_j_jtp hq20 hq21 hne1
  have hb1_s : Summable (fun s ↦ ‖b1 s‖) := summable_norm_j_jtp hq20 hq21 hne2
  have ha2_s : Summable (fun r ↦ ‖a2 r‖) := summable_norm_j_jtp hq20 hq21 hne3
  have hb2_s : Summable (fun s ↦ ‖b2 s‖) := summable_norm_j_jtp hq20 hq21 hne4
  have hq2_tri : ∀ k : ℤ, (q ^ 2) ^ (k * (k - 1) / 2) = q ^ (k * (k - 1)) := fun k ↦ by
    have hdvd : (2 : ℤ) ∣ k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, Int.mul_ediv_cancel' hdvd]
  have heven : ∀ p : ℤ × ℤ, fx (p.1 - p.2) * fy (p.1 + p.2) = a1 p.1 * b1 p.2 := by
    rintro ⟨r, s⟩
    simp only [fx, fy, a1, b1, hq2_tri]
    have hsign_L : (-1 : ℂ) ^ (r - s) * (-1 : ℂ) ^ (r + s) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (r - s) + (r + s) = 2 * r by ring,
        zpow_mul]; norm_num
    have hsign_a : (-1 : ℂ) ^ r * (-x * y) ^ r = (x * y) ^ r := by
      rw [← mul_zpow]; congr 1; ring
    have hsign_b : (-1 : ℂ) ^ s * (-q * x⁻¹ * y) ^ s = q ^ s * (x⁻¹ * y) ^ s := by
      rw [← mul_zpow, show (-1 : ℂ) * (-q * x⁻¹ * y) = q * (x⁻¹ * y) by ring, mul_zpow]
    have hexp_q : (r - s) * (r - s - 1) / 2 + (r + s) * (r + s - 1) / 2 =
        r * (r - 1) + (s * (s - 1) + s) := by
      have hd1 : (2 : ℤ) ∣ (r - s) * (r - s - 1) := by
        rcases Int.even_or_odd (r - s) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
      have hd2 : (2 : ℤ) ∣ (r + s) * (r + s - 1) := by
        rcases Int.even_or_odd (r + s) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have hring : (r - s) * (r - s - 1) + (r + s) * (r + s - 1) =
          2 * (r * (r - 1) + (s * (s - 1) + s)) := by ring
      linarith
    have hq_eq : q ^ ((r - s) * (r - s - 1) / 2) * q ^ ((r + s) * (r + s - 1) / 2) =
        q ^ (r * (r - 1)) * q ^ (s * (s - 1)) * q ^ s := by
      rw [← zpow_add₀ hqne, hexp_q, zpow_add₀ hqne, zpow_add₀ hqne, mul_assoc]
    have hxy_eq : x ^ (r - s) * y ^ (r + s) = (x * y) ^ r * (x⁻¹ * y) ^ s := by
      rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_neg, zpow_sub₀ hx, zpow_add₀ hy,
        div_eq_mul_inv, ← zpow_neg]
      ring
    calc (-1 : ℂ) ^ (r - s) * q ^ ((r - s) * (r - s - 1) / 2) * x ^ (r - s) *
          ((-1 : ℂ) ^ (r + s) * q ^ ((r + s) * (r + s - 1) / 2) * y ^ (r + s))
        = ((-1 : ℂ) ^ (r - s) * (-1 : ℂ) ^ (r + s)) *
          (q ^ ((r - s) * (r - s - 1) / 2) * q ^ ((r + s) * (r + s - 1) / 2)) *
          (x ^ (r - s) * y ^ (r + s)) := by ring
      _ = 1 * (q ^ (r * (r - 1)) * q ^ (s * (s - 1)) * q ^ s) *
          ((x * y) ^ r * (x⁻¹ * y) ^ s) := by rw [hsign_L, hq_eq, hxy_eq]
      _ = q ^ (r * (r - 1)) * (x * y) ^ r * (q ^ (s * (s - 1)) * (q ^ s * (x⁻¹ * y) ^ s)) := by ring
      _ = q ^ (r * (r - 1)) * ((-1 : ℂ) ^ r * (-x * y) ^ r) *
          (q ^ (s * (s - 1)) * ((-1 : ℂ) ^ s * (-q * x⁻¹ * y) ^ s)) := by rw [hsign_a, hsign_b]
      _ = (-1 : ℂ) ^ r * q ^ (r * (r - 1)) * (-x * y) ^ r *
          ((-1 : ℂ) ^ s * q ^ (s * (s - 1)) * (-q * x⁻¹ * y) ^ s) := by ring
  have hodd : ∀ p : ℤ × ℤ, fx (p.1 - p.2 + 1) * fy (p.1 + p.2) = -(x * (a2 p.1 * b2 p.2)) := by
    rintro ⟨r, s⟩
    simp only [fx, fy, a2, b2, hq2_tri]
    have hsign_L : (-1 : ℂ) ^ (r - s + 1) * (-1 : ℂ) ^ (r + s) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (r - s + 1) + (r + s) = 2 * r + 1 by ring,
        zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
    have hsign_a : (-1 : ℂ) ^ r * (-q * x * y) ^ r = q ^ r * (x * y) ^ r := by
      rw [← mul_zpow, show (-1 : ℂ) * (-q * x * y) = q * (x * y) by ring, mul_zpow]
    have hsign_b : (-1 : ℂ) ^ s * (-x⁻¹ * y) ^ s = (x⁻¹ * y) ^ s := by
      rw [← mul_zpow]; congr 1; ring
    have hexp_q : (r - s + 1) * (r - s + 1 - 1) / 2 + (r + s) * (r + s - 1) / 2 =
        r * (r - 1) + r + s * (s - 1) := by
      have hd1 : (2 : ℤ) ∣ (r - s + 1) * (r - s + 1 - 1) := by
        rcases Int.even_or_odd (r - s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
      have hd2 : (2 : ℤ) ∣ (r + s) * (r + s - 1) := by
        rcases Int.even_or_odd (r + s) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have hring : (r - s + 1) * (r - s + 1 - 1) + (r + s) * (r + s - 1) =
          2 * (r * (r - 1) + r + s * (s - 1)) := by ring
      linarith
    have hq_eq : q ^ ((r - s + 1) * (r - s + 1 - 1) / 2) * q ^ ((r + s) * (r + s - 1) / 2) =
        q ^ (r * (r - 1)) * q ^ r * q ^ (s * (s - 1)) := by
      rw [← zpow_add₀ hqne, hexp_q, zpow_add₀ hqne, zpow_add₀ hqne]
    have hxy_eq : x ^ (r - s + 1) * y ^ (r + s) = x * ((x * y) ^ r * (x⁻¹ * y) ^ s) := by
      rw [zpow_add_one₀ hx, mul_zpow, mul_zpow, inv_zpow, ← zpow_neg, zpow_sub₀ hx, zpow_add₀ hy,
        div_eq_mul_inv, ← zpow_neg]
      ring
    calc (-1 : ℂ) ^ (r - s + 1) * q ^ ((r - s + 1) * (r - s + 1 - 1) / 2) * x ^ (r - s + 1) *
          ((-1 : ℂ) ^ (r + s) * q ^ ((r + s) * (r + s - 1) / 2) * y ^ (r + s))
        = ((-1 : ℂ) ^ (r - s + 1) * (-1 : ℂ) ^ (r + s)) *
          (q ^ ((r - s + 1) * (r - s + 1 - 1) / 2) * q ^ ((r + s) * (r + s - 1) / 2)) *
          (x ^ (r - s + 1) * y ^ (r + s)) := by ring
      _ = (-1 : ℂ) * (q ^ (r * (r - 1)) * q ^ r * q ^ (s * (s - 1))) *
          (x * ((x * y) ^ r * (x⁻¹ * y) ^ s)) := by rw [hsign_L, hq_eq, hxy_eq]
      _ = -(x * (q ^ (r * (r - 1)) * (q ^ r * (x * y) ^ r) *
          (q ^ (s * (s - 1)) * (x⁻¹ * y) ^ s))) := by ring
      _ = -(x * (q ^ (r * (r - 1)) * ((-1 : ℂ) ^ r * (-q * x * y) ^ r) *
          (q ^ (s * (s - 1)) * ((-1 : ℂ) ^ s * (-x⁻¹ * y) ^ s)))) := by rw [hsign_a, hsign_b]
      _ = -(x * ((-1 : ℂ) ^ r * q ^ (r * (r - 1)) * (-q * x * y) ^ r *
          ((-1 : ℂ) ^ s * q ^ (s * (s - 1)) * (-x⁻¹ * y) ^ s))) := by ring
  have hL1 : (∑' p : ℤ × ℤ, fx (parityEquivIntProd (Sum.inl p)).1 *
      fy (parityEquivIntProd (Sum.inl p)).2) =
      j (-x * y) (q ^ 2) * j (-q * x⁻¹ * y) (q ^ 2) := by
    simp only [parityEquivIntProd, Equiv.coe_fn_mk, heven]
    rw [j_jtp hq20 hq21 hne1, j_jtp hq20 hq21 hne2]
    exact (htsum_mul ha1_s hb1_s).symm
  have hL2 : (∑' p : ℤ × ℤ, fx (parityEquivIntProd (Sum.inr p)).1 *
      fy (parityEquivIntProd (Sum.inr p)).2) =
      -(x * j (-q * x * y) (q ^ 2) * j (-x⁻¹ * y) (q ^ 2)) := by
    simp only [parityEquivIntProd, Equiv.coe_fn_mk, hodd]
    rw [tsum_neg, tsum_mul_left, j_jtp hq20 hq21 hne3, j_jtp hq20 hq21 hne4, mul_assoc]
    have hmul := (htsum_mul ha2_s hb2_s).symm
    exact congrArg (fun t ↦ -(x * t)) hmul
  rw [hL1, hL2, ← sub_eq_add_neg]

/-! ### Corollary 10.3.7 — Theta difference identity (Hickerson Thm. 1.2) -/

/-- **Corollary 10.3.7** (`p9:cor:two-product-diff`, Hickerson Thm. 1.2 (1.19)).
For `0 < ‖q‖ < 1` and `x, y ≠ 0`,
`j (-x) q * j y q - j x q * j (-y) q = 2 * x * j (y / x) (q ^ 2) * j (q * x * y) (q ^ 2)`. -/
theorem theta_difference {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    j (-x) q * j y q - j x q * j (-y) q =
      2 * x * j (y / x) (q ^ 2) * j (q * x * y) (q ^ 2) := by
  have h1 := product_to_sum hq0 hq1 (neg_ne_zero.mpr hx) hy
  have h2 := product_to_sum hq0 hq1 hx (neg_ne_zero.mpr hy)
  have h1' : j (-x) q * j y q =
      j (x * y) (q ^ 2) * j (q * x⁻¹ * y) (q ^ 2) +
        x * j (q * x * y) (q ^ 2) * j (y / x) (q ^ 2) := by
    rw [h1]
    simp only [neg_neg, inv_neg, mul_neg, neg_mul, neg_neg, sub_neg_eq_add]
    rw [show x⁻¹ * y = y / x by ring]
  have h2' : j x q * j (-y) q =
      j (x * y) (q ^ 2) * j (q * x⁻¹ * y) (q ^ 2) -
        x * j (q * x * y) (q ^ 2) * j (y / x) (q ^ 2) := by
    rw [h2]
    simp only [mul_neg, neg_neg]
    rw [show -x * y = -(x * y) by ring, neg_neg,
      show -q * x⁻¹ * y = -(q * x⁻¹ * y) by ring, neg_neg,
      show -q * x * y = -(q * x * y) by ring, neg_neg,
      show -x⁻¹ * y = -(y / x) by ring, neg_neg]
  rw [h1', h2']
  ring

/-! ### Lemma 10.3.8 — Residues of reciprocal theta functions (Hickerson Thm. 1.3) -/

/-- Continuity of `a ↦ qPochhammerInf a p` everywhere on `ℂ` for `‖p‖ < 1`. -/
lemma continuous_qPochhammerInf_left {p : ℂ} (hp : ‖p‖ < 1) :
    Continuous (fun a : ℂ ↦ qPochhammerInf a p) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  set U : Set ℂ := Metric.ball a₀ 1
  have hU : IsOpen U := Metric.isOpen_ball
  have ha₀U : a₀ ∈ U := Metric.mem_ball_self one_pos
  have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ ∏' n : ℕ, (1 + (-a * p ^ n))) U := by
    refine MockTheta.LerchSums.differentiableOn_tprod_one_add hU (fun n ↦ ?_) ?_
    · exact ((differentiableOn_id.neg).mul_const (p ^ n))
    · intro K hKU _
      refine ⟨fun n ↦ (‖a₀‖ + 1) * ‖p‖ ^ n,
        (summable_geometric_of_lt_one (norm_nonneg p) hp).mul_left (‖a₀‖ + 1), ?_⟩
      intro n z hz
      have hzU : dist z a₀ < 1 := hKU hz
      have hzn : ‖z‖ ≤ ‖a₀‖ + 1 := by
        have h1 : ‖z - a₀‖ < 1 := by rwa [dist_eq_norm] at hzU
        have h2 : ‖z‖ - ‖a₀‖ ≤ ‖z - a₀‖ := norm_sub_norm_le z a₀
        linarith
      rw [norm_mul, norm_neg, norm_pow]
      exact mul_le_mul_of_nonneg_right hzn (pow_nonneg (norm_nonneg p) n)
  have heq : (fun a : ℂ ↦ qPochhammerInf a p) = fun a : ℂ ↦ ∏' n : ℕ, (1 + (-a * p ^ n)) := by
    funext a
    unfold qPochhammerInf
    refine tprod_congr fun n ↦ ?_
    ring
  rw [heq]
  exact (hdiff.differentiableAt (hU.mem_nhds ha₀U)).continuousAt

/-- Near `x = 1`, `j x p / (1 - x) → Jprod 1 p ^ 3`. -/
lemma tendsto_j_div_one_sub {p : ℂ} (hp0 : 0 < ‖p‖) (hp1 : ‖p‖ < 1) :
    Tendsto (fun x : ℂ ↦ j x p / (1 - x)) (𝓝[≠] 1) (nhds (Jprod 1 p ^ 3)) := by
  set G : ℂ → ℂ := fun x ↦
    qPochhammerInf (p * x) p * qPochhammerInf (p / x) p * qPochhammerInf p p
  have hG_cont : ContinuousAt G 1 := by
    have h1 : ContinuousAt (fun x : ℂ ↦ qPochhammerInf (p * x) p) 1 :=
      (continuous_qPochhammerInf_left hp1).continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun x : ℂ ↦ qPochhammerInf (p / x) p) 1 :=
      (continuous_qPochhammerInf_left hp1).continuousAt.comp
        (continuousAt_const.div continuousAt_id one_ne_zero)
    exact (h1.mul h2).mul continuousAt_const
  have hG1 : G 1 = Jprod 1 p ^ 3 := by
    simp only [G, Jprod, pow_one, mul_one, div_one]; ring
  rw [← hG1]
  refine (hG_cont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hpeel : qPochhammerInf x p = (1 - x) * qPochhammerInf (p * x) p := by
    have h := MockTheta.BaileyChain.qPochhammerInf_split x hp1 1
    simpa only [MockTheta.BaileyChain.qPochhammer_one, pow_one, mul_comm x p] using h
  simp only [j, G, hpeel]
  field_simp [h1x]

/-- **Lemma 10.3.8** (`p9:lem:residue`, Hickerson Thm. 1.3). For `0 < ‖q‖ < 1`, `a : ℤ`, `b, m ≥ 1`,
`F(z) = 1 / j (q ^ a * z ^ b) (q ^ m)` is holomorphic away from `z = 0` and the poles
`q ^ a * z ^ b = q ^ (k * m)`, and at every such pole `z₀ ≠ 0` has a simple pole with residue
`(-1) ^ (k + 1) * q ^ (m * (k * (k - 1) / 2)) * z₀ / (b * Jprod m q ^ 3)`. -/
theorem residue_inv_j {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ)
    {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (j (q ^ a * z ^ b) (q ^ m))⁻¹)
      {z : ℂ | z ≠ 0 ∧ ∀ k : ℤ, q ^ a * z ^ b ≠ q ^ (k * (m : ℤ))} ∧
    ∀ {z₀ : ℂ} {k : ℤ}, z₀ ≠ 0 → q ^ a * z₀ ^ b = q ^ (k * (m : ℤ)) →
      Tendsto (fun z : ℂ ↦ (z - z₀) * (j (q ^ a * z ^ b) (q ^ m))⁻¹) (𝓝[≠] z₀)
        (nhds ((-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀ /
          ((b : ℂ) * Jprod m q ^ 3))) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  have hqmne : q ^ m ≠ 0 := pow_ne_zero m hqne
  have hJ_ne : Jprod m q ≠ 0 := (j_zeros hq0 hq1).2.2.2 m hm
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro z hz
    have hdiff := (differentiableOn_j_mul_pow hqm0 hqm1 (zpow_ne_zero a hqne) b).differentiableAt
      (isOpen_compl_singleton.mem_nhds hz.1)
    have hjne : j (q ^ a * z ^ b) (q ^ m) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := ((j_zeros hqm0 hqm1).2.1 (mul_ne_zero (zpow_ne_zero a hqne)
        (pow_ne_zero b hz.1))).mp h0
      rw [← zpow_natCast q m, ← zpow_mul, mul_comm (m : ℤ) k] at hk
      exact hz.2 k hk
    exact (hdiff.inv hjne).differentiableWithinAt
  · intro z₀ k hz₀ hpole
    set G : ℂ → ℂ := fun y ↦
      qPochhammerInf (q ^ m * y) (q ^ m) * qPochhammerInf (q ^ m / y) (q ^ m) *
        qPochhammerInf (q ^ m) (q ^ m)
    have hG_cont : ContinuousAt G 1 := by
      have h1 : ContinuousAt (fun y : ℂ ↦ qPochhammerInf (q ^ m * y) (q ^ m)) 1 :=
        (continuous_qPochhammerInf_left hqm1).continuousAt.comp
          (continuousAt_const.mul continuousAt_id)
      have h2 : ContinuousAt (fun y : ℂ ↦ qPochhammerInf (q ^ m / y) (q ^ m)) 1 :=
        (continuous_qPochhammerInf_left hqm1).continuousAt.comp
          (continuousAt_const.div continuousAt_id one_ne_zero)
      exact (h1.mul h2).mul continuousAt_const
    have hG1 : G 1 = Jprod m q ^ 3 := by
      simp only [G, Jprod, mul_one, div_one]; ring
    set P : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range b, (z / z₀) ^ i
    have hP_cont : ContinuousAt P z₀ := by
      have hc : Continuous P := by
        have hsum : ∀ s : Finset ℕ, Continuous (fun z : ℂ ↦ ∑ i ∈ s, (z / z₀) ^ i) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert r t hrt ih =>
            simp_rw [Finset.sum_insert hrt]
            exact ((continuous_id.div_const z₀).pow r).add ih
        exact hsum _
      exact hc.continuousAt
    have hP_val : P z₀ = (b : ℂ) := by
      simp [P, div_self hz₀]
    set F_aux : ℂ → ℂ := fun z ↦
      ((-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀ * (z / z₀) ^ ((b : ℤ) * k)) /
        (P z * G ((z / z₀) ^ b))
    have hF_tendsto : Tendsto F_aux (𝓝 z₀)
        (nhds ((-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀ /
          ((b : ℂ) * Jprod m q ^ 3))) := by
      have hpow_t : Tendsto (fun z : ℂ ↦ (z / z₀) ^ ((b : ℤ) * k)) (𝓝 z₀) (nhds 1) := by
        have h1 : ContinuousAt (fun z : ℂ ↦ (z / z₀) ^ ((b : ℤ) * k)) z₀ :=
          (continuousAt_id.div_const z₀).zpow₀ _ (Or.inl (by simp [div_self hz₀]))
        simpa [div_self hz₀] using h1.tendsto
      have hG_t : Tendsto (fun z : ℂ ↦ G ((z / z₀) ^ b)) (𝓝 z₀) (nhds (Jprod m q ^ 3)) := by
        have hcomp : Tendsto (fun z : ℂ ↦ (z / z₀) ^ b) (𝓝 z₀) (𝓝 1) := by
          have h1 : ContinuousAt (fun z : ℂ ↦ (z / z₀) ^ b) z₀ :=
            (continuousAt_id.div_const z₀).pow b
          simpa [div_self hz₀] using h1.tendsto
        rw [← hG1]
        exact hG_cont.tendsto.comp hcomp
      have hP_t : Tendsto P (𝓝 z₀) (nhds (b : ℂ)) := hP_val ▸ hP_cont.tendsto
      have hnum : Tendsto (fun z : ℂ ↦
          (-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀ * (z / z₀) ^ ((b : ℤ) * k))
          (𝓝 z₀) (nhds ((-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀)) := by
        simpa only [mul_one] using tendsto_const_nhds.mul hpow_t
      exact hnum.div (hP_t.mul hG_t) (mul_ne_zero hb_ne (pow_ne_zero 3 hJ_ne))
    refine (hF_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz₀),
      self_mem_nhdsWithin] with z hzne_mem hzz₀
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hzne_mem
    set x : ℂ := z / z₀
    have hxne : x ≠ 0 := div_ne_zero hzne hz₀
    have hx1 : x ≠ 1 := fun h1 ↦ hzz₀ (by simpa [x, div_eq_one_iff_eq hz₀] using h1)
    have hqazb : q ^ a * z ^ b = (q ^ m) ^ k * x ^ b := by
      have hz_eq : z = z₀ * x := by simp only [x]; rw [mul_div_cancel₀ _ hz₀]
      rw [hz_eq, mul_pow, ← mul_assoc, hpole, ← zpow_natCast q m, ← zpow_mul, mul_comm (m : ℤ) k]
    have hj_shift : j (q ^ a * z ^ b) (q ^ m) =
        (-1 : ℂ) ^ k * (q ^ m) ^ (-(k * (k - 1) / 2)) * (x ^ b) ^ (-k) *
          (1 - x ^ b) * G (x ^ b) := by
      rw [hqazb, j_shift_zpow hqm0 hqm1 (pow_ne_zero b hxne) k]
      have hpeel : qPochhammerInf (x ^ b) (q ^ m) =
          (1 - x ^ b) * qPochhammerInf (q ^ m * x ^ b) (q ^ m) := by
        have h := MockTheta.BaileyChain.qPochhammerInf_split (x ^ b) hqm1 1
        simpa only [MockTheta.BaileyChain.qPochhammer_one, pow_one, mul_comm (x ^ b) (q ^ m)] using h
      simp only [j, G, hpeel]
      ring
    have hgeom : 1 - x ^ b = -(x - 1) * P z := by
      have h1 := geom_sum_mul x b
      have h2 : P z * (x - 1) = x ^ b - 1 := h1
      linear_combination h2
    have hzsub : z - z₀ = z₀ * (x - 1) := by
      simp only [x]; field_simp [hz₀]
    have hpow_q : ((q ^ m) ^ (-(k * (k - 1) / 2)))⁻¹ = q ^ ((m : ℤ) * (k * (k - 1) / 2)) := by
      rw [← zpow_natCast q m, ← zpow_mul, ← zpow_neg, mul_neg, neg_neg]
    have hpow_x : ((x ^ b) ^ (-k))⁻¹ = x ^ ((b : ℤ) * k) := by
      rw [← zpow_natCast x b, ← zpow_mul, ← zpow_neg, mul_neg, neg_neg]
    have hsign : ((-1 : ℂ) ^ k)⁻¹ * (-1 : ℂ) = (-1 : ℂ) ^ (k + 1) := by
      have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
      have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rw [← inv_zpow, inv_neg, inv_one]
      rw [hinv, zpow_add_one₀ hm1]
    have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    simp only [F_aux, hj_shift, hgeom, hzsub]
    rw [mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, hpow_q, hpow_x, inv_neg, neg_mul]
    have hcancel : z₀ * (x - 1) * (x - 1)⁻¹ = z₀ := by rw [mul_assoc, mul_inv_cancel₀ hxm1, mul_one]
    calc (-1 : ℂ) ^ (k + 1) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * z₀ * x ^ ((b : ℤ) * k) /
            (P z * G (x ^ b))
        = (z₀ * (x - 1) * (x - 1)⁻¹) *
            (((-1 : ℂ) ^ k)⁻¹ * (-1 : ℂ)) * q ^ ((m : ℤ) * (k * (k - 1) / 2)) *
              x ^ ((b : ℤ) * k) * (P z)⁻¹ * (G (x ^ b))⁻¹ := by
          rw [hcancel, hsign, div_eq_mul_inv, mul_inv]; ring
      _ = z₀ * (x - 1) *
            (((-1 : ℂ) ^ k)⁻¹ * q ^ ((m : ℤ) * (k * (k - 1) / 2)) * x ^ ((b : ℤ) * k) *
              -((x - 1)⁻¹ * (P z)⁻¹) * (G (x ^ b))⁻¹) := by ring

/-! ### Theorem 10.3.9 — Kronecker bilateral sum (Hickerson Thm. 1.4) -/

/-- Lower bound `∃ c > 0, ∀ n : ℕ, c ≤ ‖1 - q^n * y‖` when `0 < ‖q‖ < 1` and `∀ k : ℤ, y ≠ q^k`. -/
private lemma exists_lower_bound_one_sub_qpow_mul {q y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hyq : ∀ k : ℤ, y ≠ q ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖(1 : ℂ) - q ^ n * y‖ := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hne : ∀ n : ℕ, (1 : ℂ) - q ^ n * y ≠ 0 := fun n h0 ↦ by
    have h1 : q ^ n * y = 1 := (sub_eq_zero.mp h0).symm
    have h2 : y = q ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact mul_left_cancel₀ (pow_ne_zero n hqne) (by rw [h1, mul_inv_cancel₀ (pow_ne_zero n hqne)])
    exact hyq (-(n : ℤ)) h2
  have ht : Tendsto (fun n : ℕ ↦ ‖q ^ n * y‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖y‖) atTop (nhds (0 * ‖y‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).mul_const ‖y‖
    simpa only [zero_mul, norm_mul, norm_pow] using h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hfin : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n < N, c₀ ≤ ‖(1 : ℂ) - q ^ n * y‖ := by
    clear hN
    induction N with
    | zero => exact ⟨1, one_pos, fun _ h ↦ by omega⟩
    | succ M ih =>
      obtain ⟨c₀, hc₀, hM⟩ := ih
      refine ⟨min c₀ ‖(1 : ℂ) - q ^ M * y‖, lt_min hc₀ (norm_pos_iff.mpr (hne M)), fun n hn ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
      · exact le_trans (min_le_left _ _) (hM n hlt)
      · exact min_le_right _ _
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hfin
  refine ⟨min c₀ (1 / 2), lt_min hc₀ (by norm_num), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact le_trans (min_le_left _ _) (hc₀_le n hn)
  · have hlt : ‖q ^ n * y‖ < 1 / 2 := hN n (by omega)
    have htri : (1 : ℝ) - ‖q ^ n * y‖ ≤ ‖(1 : ℂ) - q ^ n * y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ^ n * y)
      simpa only [norm_one] using this
    exact le_trans (min_le_right _ _) (by linarith)

/-- Lower bound `∃ c > 0, ∀ m : ℕ, c ≤ ‖q^(m+1) - y‖` when `0 < ‖q‖ < 1`, `y ≠ 0`, `y ∉ q^ℤ`. -/
private lemma exists_lower_bound_qpow_sub {q y : ℂ} (hq1 : ‖q‖ < 1) (hy : y ≠ 0)
    (hyq : ∀ k : ℤ, y ≠ q ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖q ^ (m + 1) - y‖ := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hne : ∀ m : ℕ, q ^ (m + 1) - y ≠ 0 := fun m h0 ↦ by
    have h1 : y = q ^ ((m + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast]; exact (sub_eq_zero.mp h0).symm
    exact hyq ((m + 1 : ℕ) : ℤ) h1
  have ht : Tendsto (fun m : ℕ ↦ ‖q ^ (m + 1)‖) atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, norm_pow] using h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hy0)))
  have hfin : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m < N, c₀ ≤ ‖q ^ (m + 1) - y‖ := by
    clear hN
    induction N with
    | zero => exact ⟨1, one_pos, fun _ h ↦ by omega⟩
    | succ M ih =>
      obtain ⟨c₀, hc₀, hM⟩ := ih
      refine ⟨min c₀ ‖q ^ (M + 1) - y‖, lt_min hc₀ (norm_pos_iff.mpr (hne M)), fun m hm ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · exact le_trans (min_le_left _ _) (hM m hlt)
      · exact min_le_right _ _
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hfin
  refine ⟨min c₀ (‖y‖ / 2), lt_min hc₀ (half_pos hy0), fun m ↦ ?_⟩
  by_cases hm : m < N
  · exact le_trans (min_le_left _ _) (hc₀_le m hm)
  · have hlt : ‖q ^ (m + 1)‖ < ‖y‖ / 2 := hN m (by omega)
    have htri : ‖y‖ - ‖q ^ (m + 1)‖ ≤ ‖q ^ (m + 1) - y‖ := by
      have := norm_sub_norm_le y (q ^ (m + 1))
      rwa [norm_sub_rev] at this
    exact le_trans (min_le_right _ _) (by linarith)

/-- Holomorphy of the two auxiliary Kronecker series `Λ₁, Λ₂` on `annulus ‖q‖ ‖q‖⁻¹`. -/
private lemma kronecker_aux_differentiableOn {q y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hy : y ≠ 0) (hyq : ∀ k : ℤ, y ≠ q ^ k) :
    DifferentiableOn ℂ (fun x : ℂ ↦ ∑' n : ℕ, (q ^ n * y / (1 - q ^ n * y)) * x ^ n)
      (annulus ‖q‖ ‖q‖⁻¹) ∧
    DifferentiableOn ℂ (fun x : ℂ ↦ ∑' m : ℕ, (q / x) ^ (m + 1) / (q ^ (m + 1) - y))
      (annulus ‖q‖ ‖q‖⁻¹) := by
  obtain ⟨c₁, hc₁, hB₁⟩ := exists_lower_bound_one_sub_qpow_mul hq0 hq1 hyq
  obtain ⟨c₂, hc₂, hB₂⟩ := exists_lower_bound_qpow_sub hq1 hy hyq
  have hopen := isOpen_annulus ‖q‖ ‖q‖⁻¹
  constructor
  · have hloc : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (x : ℂ) ↦ ∑ n ∈ s, (q ^ n * y / (1 - q ^ n * y)) * x ^ n)
        (fun x : ℂ ↦ ∑' n : ℕ, (q ^ n * y / (1 - q ^ n * y)) * x ^ n) atTop (annulus ‖q‖ ‖q‖⁻¹) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
      intro K hKA hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₂, hz₂K, hz₂max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hqb_lt : ‖q‖ * ‖z₂‖ < 1 := by
        have hlt : ‖z₂‖ < ‖q‖⁻¹ := (hKA hz₂K).2
        calc ‖q‖ * ‖z₂‖ < ‖q‖ * ‖q‖⁻¹ := mul_lt_mul_of_pos_left hlt hq0
          _ = 1 := mul_inv_cancel₀ hq0.ne'
      have hsumm : Summable (fun n : ℕ ↦ (‖y‖ / c₁) * (‖q‖ * ‖z₂‖) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) hqb_lt).mul_left (‖y‖ / c₁)
      refine tendstoUniformlyOn_tsum hsumm fun n x hx ↦ ?_
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow]
      have h1 : ‖q‖ ^ n * ‖y‖ / ‖1 - q ^ n * y‖ ≤ ‖q‖ ^ n * ‖y‖ / c₁ :=
        div_le_div_of_nonneg_left (by positivity) hc₁ (hB₁ n)
      have h2 : ‖x‖ ^ n ≤ ‖z₂‖ ^ n := pow_le_pow_left₀ (norm_nonneg x) (hz₂max hx) n
      calc ‖q‖ ^ n * ‖y‖ / ‖1 - q ^ n * y‖ * ‖x‖ ^ n
          ≤ (‖q‖ ^ n * ‖y‖ / c₁) * ‖z₂‖ ^ n :=
            mul_le_mul h1 h2 (pow_nonneg (norm_nonneg x) n) (by positivity)
        _ = (‖y‖ / c₁) * (‖q‖ * ‖z₂‖) ^ n := by rw [mul_pow]; ring
    refine hloc.differentiableOn (Filter.Eventually.of_forall fun s ↦ ?_) hopen
    classical
    induction s using Finset.induction_on with
    | empty => simpa using differentiableOn_const (0 : ℂ)
    | insert r t hrt ih =>
      simp_rw [Finset.sum_insert hrt]
      exact ((differentiableOn_id.pow r).const_mul _).add ih
  · have hloc : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (x : ℂ) ↦ ∑ m ∈ s, (q / x) ^ (m + 1) / (q ^ (m + 1) - y))
        (fun x : ℂ ↦ ∑' m : ℕ, (q / x) ^ (m + 1) / (q ^ (m + 1) - y)) atTop (annulus ‖q‖ ‖q‖⁻¹) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
      intro K hKA hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₁, hz₁K, hz₁min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
      have ha_pos : 0 < ‖z₁‖ := lt_trans hq0 (hKA hz₁K).1
      have hqa_lt : ‖q‖ / ‖z₁‖ < 1 := (div_lt_one ha_pos).mpr (hKA hz₁K).1
      have hsumm : Summable (fun m : ℕ ↦ (1 / c₂) * (‖q‖ / ‖z₁‖) ^ (m + 1)) := by
        have h1 := (summable_geometric_of_lt_one (by positivity) hqa_lt).comp_injective
          Nat.succ_injective
        exact h1.mul_left (1 / c₂)
      refine tendstoUniformlyOn_tsum hsumm fun m x hx ↦ ?_
      rw [norm_div, norm_pow, norm_div]
      have h1 : ‖q‖ / ‖x‖ ≤ ‖q‖ / ‖z₁‖ := div_le_div_of_nonneg_left hq0.le ha_pos (hz₁min hx)
      have h2 : (‖q‖ / ‖x‖) ^ (m + 1) ≤ (‖q‖ / ‖z₁‖) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) h1 (m + 1)
      have h3 : (‖q‖ / ‖x‖) ^ (m + 1) / ‖q ^ (m + 1) - y‖ ≤ (‖q‖ / ‖z₁‖) ^ (m + 1) / c₂ :=
        div_le_div₀ (by positivity) h2 hc₂ (hB₂ m)
      simpa only [one_div, inv_mul_eq_div] using h3
    refine hloc.differentiableOn (Filter.Eventually.of_forall fun s ↦ ?_) hopen
    classical
    induction s using Finset.induction_on with
    | empty => simpa using differentiableOn_const (0 : ℂ)
    | insert r t hrt ih =>
      simp_rw [Finset.sum_insert hrt]
      have hd : DifferentiableOn ℂ (fun x : ℂ ↦ (q / x) ^ (r + 1) / (q ^ (r + 1) - y))
          (annulus ‖q‖ ‖q‖⁻¹) := by
        intro x hx
        have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hx.1)
        exact (((differentiableAt_const q).div differentiableAt_id hxne).pow (r + 1) |>.div_const
          _).differentiableWithinAt
      exact hd.add ih

/-- Split a bilateral `ℤ`-sum into its nonnegative (`n : ℕ`) and negative (`-(m + 1)`) parts. -/
lemma tsum_int_split_nat_neg {f : ℤ → ℂ} (hf : Summable f) :
    (∑' r : ℤ, f r) = (∑' n : ℕ, f (n : ℤ)) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun m : ℕ ↦ -((m + 1 : ℕ) : ℤ))
      invFun := fun r ↦ if 0 ≤ r then Sum.inl r.toNat else Sum.inr ((-r - 1).toNat)
      left_inv := fun x ↦ by
        rcases x with n | m
        · simp
        · have hneg : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
          simp only [Sum.elim_inr, hneg, ↓reduceIte]
          congr 1; omega
      right_inv := fun r ↦ by
        by_cases hr : 0 ≤ r
        · simp only [hr, ↓reduceIte, Sum.elim_inl]; omega
        · simp only [hr, ↓reduceIte, Sum.elim_inr]; omega }
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  have h1 := (hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)
  simpa only [Function.comp_def, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] using h1

/-- **Theorem 10.3.9** (`p9:thm:kronecker`, Hickerson Thm. 1.4). Kronecker's bilateral sum:
for `0 < ‖q‖ < 1`, `‖q‖ < ‖x‖ < 1`, `y ≠ 0`, and `y ∉ q ^ ℤ`,
`∑' r : ℤ, x ^ r / (1 - q ^ r * y) = Jprod 1 q ^ 3 * j (x * y) q / (j x q * j y q)`. -/
theorem kronecker_bilateral {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxq : ‖q‖ < ‖x‖) (hx1 : ‖x‖ < 1) (hy : y ≠ 0) (hyq : ∀ k : ℤ, y ≠ q ^ k) :
    Summable (fun r : ℤ ↦ ‖x ^ r / (1 - q ^ r * y)‖) ∧
    (∑' r : ℤ, x ^ r / (1 - q ^ r * y)) = Jprod 1 q ^ 3 * j (x * y) q / (j x q * j y q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hx0 : 0 < ‖x‖ := lt_trans hq0 hxq
  have hxne : x ≠ 0 := norm_pos_iff.mp hx0
  have hjy_ne : j y q ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hy).mp h0
    exact hyq k hk
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  obtain ⟨c₁, hc₁, hB₁⟩ := exists_lower_bound_one_sub_qpow_mul hq0 hq1 hyq
  obtain ⟨c₂, hc₂, hB₂⟩ := exists_lower_bound_qpow_sub hq1 hy hyq
  have h1m_ne : ∀ r : ℤ, (1 : ℂ) - q ^ r * y ≠ 0 := fun r h0 ↦ by
    have h1 : q ^ r * y = 1 := (sub_eq_zero.mp h0).symm
    have h2 : y = q ^ (-r) := by
      rw [zpow_neg]
      exact mul_left_cancel₀ (zpow_ne_zero r hqne) (by rw [h1, mul_inv_cancel₀ (zpow_ne_zero r hqne)])
    exact hyq (-r) h2
  -- Rewrite negative-index terms
  have hneg_rew : ∀ (z : ℂ) (m : ℕ), z ≠ 0 →
      z ^ (-((m + 1 : ℕ) : ℤ)) / (1 - q ^ (-((m + 1 : ℕ) : ℤ)) * y) =
        (q / z) ^ (m + 1) / (q ^ (m + 1) - y) := fun z m hz ↦ by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    field_simp [pow_ne_zero (m + 1) hz, pow_ne_zero (m + 1) hqne]
  -- Absolute summability for any `z` with `‖q‖ < ‖z‖ < 1`
  have hsumm_L : ∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      Summable (fun r : ℤ ↦ ‖z ^ r / (1 - q ^ r * y)‖) := by
    intro z hzq hz1
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hzq)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have hgeom : Summable (fun n : ℕ ↦ (1 / c₁) * ‖z‖ ^ n) :=
        (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (1 / c₁)
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [zpow_natCast, zpow_natCast, norm_div, norm_pow]
      have h1 : ‖z‖ ^ n / ‖1 - q ^ n * y‖ ≤ ‖z‖ ^ n / c₁ :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n) hc₁ (hB₁ n)
      simpa only [one_div, inv_mul_eq_div] using h1
    · have hqz_lt : ‖q‖ / ‖z‖ < 1 := (div_lt_one (lt_trans hq0 hzq)).mpr hzq
      have hgeom : Summable (fun m : ℕ ↦ (1 / c₂) * (‖q‖ / ‖z‖) ^ (m + 1)) :=
        ((summable_geometric_of_lt_one (by positivity) hqz_lt).comp_injective
          Nat.succ_injective).mul_left (1 / c₂)
      rw [← summable_nat_add_iff 1]
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [hneg_rew z m hzne, norm_div, norm_pow, norm_div]
      have h1 : (‖q‖ / ‖z‖) ^ (m + 1) / ‖q ^ (m + 1) - y‖ ≤ (‖q‖ / ‖z‖) ^ (m + 1) / c₂ :=
        div_le_div_of_nonneg_left (by positivity) hc₂ (hB₂ m)
      simpa only [one_div, inv_mul_eq_div] using h1
  refine ⟨hsumm_L x hxq hx1, ?_⟩
  -- Define `Λ`, `R`, and `D` on `A = annulus ‖q‖ ‖q‖⁻¹`
  set A : Set ℂ := annulus ‖q‖ ‖q‖⁻¹
  set Λ₁ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (q ^ n * y / (1 - q ^ n * y)) * z ^ n
  set Λ₂ : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (q / z) ^ (m + 1) / (q ^ (m + 1) - y)
  set Λ : ℂ → ℂ := fun z ↦ (1 - z)⁻¹ + Λ₁ z + Λ₂ z
  set R : ℂ → ℂ := fun z ↦ Jprod 1 q ^ 3 * j (z * y) q / (j z q * j y q)
  have hΛ_diff := kronecker_aux_differentiableOn hq0 hq1 hy hyq
  -- Summability of `Λ₁` and `Λ₂` terms on `A`
  have hΛ₁_summ : ∀ z ∈ A, Summable (fun n : ℕ ↦ (q ^ n * y / (1 - q ^ n * y)) * z ^ n) := by
    intro z hz
    have hqz : ‖q‖ * ‖z‖ < 1 := by
      calc ‖q‖ * ‖z‖ < ‖q‖ * ‖q‖⁻¹ := mul_lt_mul_of_pos_left hz.2 hq0
        _ = 1 := mul_inv_cancel₀ hq0.ne'
    have hgeom : Summable (fun n : ℕ ↦ (‖y‖ / c₁) * (‖q‖ * ‖z‖) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqz).mul_left (‖y‖ / c₁)
    refine hgeom.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖q‖ ^ n * ‖y‖) hc₁ (hB₁ n)
    calc ‖q‖ ^ n * ‖y‖ / ‖1 - q ^ n * y‖ * ‖z‖ ^ n
        ≤ (‖q‖ ^ n * ‖y‖ / c₁) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) n)
      _ = (‖y‖ / c₁) * (‖q‖ * ‖z‖) ^ n := by rw [mul_pow]; ring
  have hΛ₂_summ : ∀ z ∈ A, Summable (fun m : ℕ ↦ (q / z) ^ (m + 1) / (q ^ (m + 1) - y)) := by
    intro z hz
    have hqz : ‖q‖ / ‖z‖ < 1 := (div_lt_one (lt_trans hq0 hz.1)).mpr hz.1
    have hgeom : Summable (fun m : ℕ ↦ (1 / c₂) * (‖q‖ / ‖z‖) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hqz).comp_injective
        Nat.succ_injective).mul_left (1 / c₂)
    refine hgeom.of_norm_bounded fun m ↦ ?_
    rw [norm_div, norm_pow, norm_div]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (‖q‖ / ‖z‖) ^ (m + 1)) hc₂ (hB₂ m)
    simpa only [one_div, inv_mul_eq_div] using h1
  -- On `‖q‖ < ‖z‖ < 1`, `∑' r : ℤ, z^r / (1 - q^r * y) = Λ z`
  have hL_eq_Λ : ∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      (∑' r : ℤ, z ^ r / (1 - q ^ r * y)) = Λ z := by
    intro z hzq hz1
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hzq)
    have hzA : z ∈ A := ⟨hzq, lt_trans hz1 ((one_lt_inv₀ hq0).mpr hq1)⟩
    have hs := (hsumm_L z hzq hz1).of_norm
    rw [tsum_int_split_nat_neg hs]
    have hgeom_s : Summable (fun n : ℕ ↦ z ^ n) := summable_geometric_of_norm_lt_one hz1
    have h1_eq : (∑' n : ℕ, z ^ (n : ℤ) / (1 - q ^ (n : ℤ) * y)) = (1 - z)⁻¹ + Λ₁ z := by
      rw [← tsum_geometric_of_norm_lt_one hz1, ← hgeom_s.tsum_add (hΛ₁_summ z hzA)]
      refine tsum_congr fun n ↦ ?_
      rw [zpow_natCast, zpow_natCast]
      have hne : (1 : ℂ) - q ^ n * y ≠ 0 := by simpa only [zpow_natCast] using h1m_ne (n : ℤ)
      field_simp [hne]
      ring
    have h2_eq : (∑' m : ℕ, z ^ (-((m + 1 : ℕ) : ℤ)) / (1 - q ^ (-((m + 1 : ℕ) : ℤ)) * y)) = Λ₂ z :=
      tsum_congr fun m ↦ hneg_rew z m hzne
    rw [h1_eq, h2_eq]
  -- Functional equation `Λ (z / q) = y * Λ z` on `‖q‖ < ‖z‖ < 1`
  have hΛ_fe : ∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 → Λ (z / q) = y * Λ z := by
    intro z hzq hz1
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hzq)
    have hzA : z ∈ A := ⟨hzq, lt_trans hz1 ((one_lt_inv₀ hq0).mpr hq1)⟩
    have hzqA : z / q ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [norm_div, lt_div_iff₀ hq0]; nlinarith
      · rw [norm_div, div_lt_iff₀ hq0, inv_mul_cancel₀ hq0.ne']; exact hz1
    have h1 : Λ₁ (z / q) = y * ((1 - z)⁻¹ + Λ₁ z) := by
      have hgeom_s : Summable (fun n : ℕ ↦ z ^ n) := summable_geometric_of_norm_lt_one hz1
      have hsum_eq : (1 - z)⁻¹ + Λ₁ z = ∑' n : ℕ, z ^ n / (1 - q ^ n * y) := by
        rw [← tsum_geometric_of_norm_lt_one hz1, ← hgeom_s.tsum_add (hΛ₁_summ z hzA)]
        refine tsum_congr fun n ↦ ?_
        have hne : (1 : ℂ) - q ^ n * y ≠ 0 := by simpa only [zpow_natCast] using h1m_ne (n : ℤ)
        field_simp [hne]; ring
      rw [hsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [div_pow]; field_simp [pow_ne_zero n hqne]
    have h2 : (1 - z / q)⁻¹ + Λ₂ (z / q) = y * Λ₂ z := by
      have hqz_lt : ‖q / z‖ < 1 := by rw [norm_div, div_lt_one (lt_trans hq0 hzq)]; exact hzq
      have hgeom_s : Summable (fun m : ℕ ↦ (q / z) ^ (m + 1)) :=
        (summable_geometric_of_norm_lt_one hqz_lt).comp_injective Nat.succ_injective
      have hgeom_val : (∑' m : ℕ, (q / z) ^ (m + 1)) = -(1 - z / q)⁻¹ := by
        have hrew : (fun m : ℕ ↦ (q / z) ^ (m + 1)) = fun m ↦ (q / z) * (q / z) ^ m := by
          funext m; rw [pow_succ']
        rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hqz_lt]
        have hqzm1 : 1 - q / z ≠ 0 := by
          intro h0; have : ‖q / z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
          linarith
        have hzq1 : 1 - z / q ≠ 0 := by
          intro h0; have : ‖z / q‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
          rw [norm_div, div_eq_one_iff_eq hq0.ne'] at this; linarith
        field_simp [hzne, hqne, hqzm1, hzq1]
        rw [show q - z = -(z - q) by ring, div_neg, neg_neg]
      have hΛ₂_eq : Λ₂ (z / q) = (∑' m : ℕ, (q / z) ^ (m + 1)) + y * Λ₂ z := by
        rw [← tsum_mul_left, ← hgeom_s.tsum_add ((hΛ₂_summ z hzA).mul_left y)]
        refine tsum_congr fun m ↦ ?_
        have hdiv : q / (z / q) = q * (q / z) := by field_simp [hqne, hzne]
        have hne : q ^ (m + 1) - y ≠ 0 := fun h0 ↦
          hyq ((m + 1 : ℕ) : ℤ) (by rw [zpow_natCast]; exact (sub_eq_zero.mp h0).symm)
        rw [hdiv, mul_pow]
        field_simp [hne]
        ring
      rw [hΛ₂_eq, hgeom_val]
      ring
    simp only [Λ]
    linear_combination h1 + h2
  -- Functional equation `R (z / q) = y * R z` on `‖q‖ < ‖z‖ < 1`
  have hR_fe : ∀ z : ℂ, z ≠ 0 → R (z / q) = y * R z := by
    intro z hz
    simp only [R]
    rw [show z / q * y = z * y / q by ring, j_div_q hq0 hq1 (mul_ne_zero hz hy),
      j_div_q hq0 hq1 hz]
    field_simp [hqne, hz, hjy_ne]
  -- `D_raw = Λ - R` is holomorphic on `A \ {1}` and has a removable singularity at `1`
  set D_raw : ℂ → ℂ := fun z ↦ Λ z - R z
  have hD_diff_punct : DifferentiableOn ℂ D_raw (A \ {1}) := by
    intro z hz
    have hzA : z ∈ A := hz.1
    have hz1 : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz.2
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans hq0 hzA.1)
    have hjz_ne : j z q ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := ((j_zeros hq0 hq1).2.1 hzne).mp h0
      have hkn : ‖q‖ < ‖q‖ ^ k ∧ ‖q‖ ^ k < ‖q‖⁻¹ := by
        simpa only [A, annulus, Set.mem_setOf_eq, hk, norm_zpow] using hzA
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hlt | heq | hgt
        · exfalso
          have hle : k ≤ -1 := by omega
          have := (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hle
          rw [zpow_neg_one] at this; linarith
        · exact heq
        · exfalso
          have hge : 1 ≤ k := by omega
          have := (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hge
          rw [zpow_one] at this; linarith
      subst hk0; simp at hk; exact hz1 hk
    have h1 : DifferentiableAt ℂ (fun w ↦ (1 - w)⁻¹) z :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv (sub_ne_zero.mpr hz1.symm)
    have h2 : DifferentiableAt ℂ Λ₁ z := hΛ_diff.1.differentiableAt ((isOpen_annulus _ _).mem_nhds hzA)
    have h3 : DifferentiableAt ℂ Λ₂ z := hΛ_diff.2.differentiableAt ((isOpen_annulus _ _).mem_nhds hzA)
    have h4 : DifferentiableAt ℂ (fun w ↦ j (w * y) q) z := by
      have hdiff := (differentiableOn_j_mul_pow hq0 hq1 hy 1).differentiableAt
        (isOpen_compl_singleton.mem_nhds hzne)
      simpa only [pow_one, mul_comm y] using hdiff
    have h5 : DifferentiableAt ℂ (fun w ↦ j w q) z :=
      (j_zeros hq0 hq1).1.differentiableAt (isOpen_compl_singleton.mem_nhds hzne)
    have hR_da : DifferentiableAt ℂ R z :=
      (h4.const_mul _).div (h5.mul_const _) (mul_ne_zero hjz_ne hjy_ne)
    exact (((h1.add h2).add h3).sub hR_da).differentiableWithinAt
  have h1A : (1 : ℂ) ∈ A := by
    exact ⟨by simpa only [norm_one] using hq1,
      by simpa only [norm_one] using (one_lt_inv₀ hq0).mpr hq1⟩
  have hD_lim0 : Tendsto (fun z : ℂ ↦ (z - 1) * D_raw z) (𝓝[≠] 1) (nhds 0) := by
    have hΛ₁_c : ContinuousAt Λ₁ 1 :=
      (hΛ_diff.1.differentiableAt ((isOpen_annulus _ _).mem_nhds h1A)).continuousAt
    have hΛ₂_c : ContinuousAt Λ₂ 1 :=
      (hΛ_diff.2.differentiableAt ((isOpen_annulus _ _).mem_nhds h1A)).continuousAt
    have h1mR : Tendsto (fun z : ℂ ↦ (1 - z) * R z) (𝓝[≠] 1) (nhds 1) := by
      have hj_lim := tendsto_j_div_one_sub hq0 hq1
      have hjy_lim : Tendsto (fun z : ℂ ↦ j (z * y) q) (𝓝[≠] 1) (nhds (j y q)) := by
        have hdiff : DifferentiableAt ℂ (fun w ↦ j (w * y) q) 1 := by
          have hd := (differentiableOn_j_mul_pow hq0 hq1 hy 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds one_ne_zero)
          simpa only [pow_one, mul_comm y] using hd
        simpa only [one_mul] using hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hquot : Tendsto (fun z : ℂ ↦ Jprod 1 q ^ 3 * j (z * y) q / ((j z q / (1 - z)) * j y q))
          (𝓝[≠] 1) (nhds (Jprod 1 q ^ 3 * j y q / (Jprod 1 q ^ 3 * j y q))) :=
        (tendsto_const_nhds.mul hjy_lim).div (hj_lim.mul_const _)
          (mul_ne_zero (pow_ne_zero 3 hJ1_ne) hjy_ne)
      rw [div_self (mul_ne_zero (pow_ne_zero 3 hJ1_ne) hjy_ne)] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz1
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      simp only [R]
      field_simp [h1z]
    have hterm1 : Tendsto (fun z : ℂ ↦ (z - 1) * ((1 - z)⁻¹ - R z)) (𝓝[≠] 1) (nhds 0) := by
      have hsub : Tendsto (fun z : ℂ ↦ -1 + (1 - z) * R z) (𝓝[≠] 1) (nhds (-1 + 1)) :=
        tendsto_const_nhds.add h1mR
      rw [neg_add_cancel] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz1
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      have hzm1 : z - 1 = -(1 - z) := by ring
      rw [hzm1]; field_simp [h1z]; ring
    have hterm2 : Tendsto (fun z : ℂ ↦ (z - 1) * (Λ₁ z + Λ₂ z)) (𝓝[≠] 1) (nhds 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] 1) (nhds 0) := by
        have h1 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝 (1 : ℂ)) (nhds (1 - 1)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using
        h0.mul ((hΛ₁_c.tendsto.add hΛ₂_c.tendsto).mono_left nhdsWithin_le_nhds)
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr fun z ↦ ?_
    simp only [D_raw, Λ]; ring
  have hD_littleO : (fun z : ℂ ↦ D_raw z - D_raw 1) =o[𝓝[≠] 1] fun z : ℂ ↦ (z - 1)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h0 : Tendsto (fun z : ℂ ↦ (z - 1) * D_raw 1) (𝓝[≠] 1) (nhds 0) := by
        have hz : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] 1) (nhds 0) := by
          have h1 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝 (1 : ℂ)) (nhds (1 - 1)) :=
            tendsto_id.sub tendsto_const_nhds
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hz.mul_const (D_raw 1)
      have hsub := hD_lim0.sub h0
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz1
      rw [div_inv_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with z hz1 hinv
      exact (inv_ne_zero (sub_ne_zero.mpr hz1) hinv).elim
  set D : ℂ → ℂ := Function.update D_raw 1 (limUnder (𝓝[≠] 1) D_raw)
  have hD_diff : DifferentiableOn ℂ D A :=
    Complex.differentiableOn_update_limUnder_of_isLittleO
      ((isOpen_annulus _ _).mem_nhds h1A) hD_diff_punct hD_littleO
  -- Compare Laurent coefficients on `‖z‖ = ρ := √‖q‖`
  set ρ : ℝ := Real.sqrt ‖q‖
  have hρ_gt : ‖q‖ < ρ := by
    have h1 : ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
    conv_lhs => rw [h1]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hρ_lt1 : ρ < 1 := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [h1]; exact Real.sqrt_lt_sqrt (norm_nonneg q) hq1
  have hρ_lt : ρ < ‖q‖⁻¹ := lt_trans hρ_lt1 ((one_lt_inv₀ hq0).mpr hq1)
  have hρ_pos : 0 < ρ := lt_trans hq0 hρ_gt
  have hρ_div : ρ / ‖q‖ < ‖q‖⁻¹ := by
    rw [div_lt_iff₀ hq0, inv_mul_cancel₀ hq0.ne']; exact hρ_lt1
  have hρ_div_gt : ‖q‖ < ρ / ‖q‖ := by
    rw [lt_div_iff₀ hq0]; nlinarith
  have hd_zero : ∀ n : ℤ, laurentCoeff D n ρ = 0 := by
    intro n
    have hfe_sphere : ∀ z : ℂ, ‖z‖ = ρ → D (z / q) = y * D z := by
      intro z hz
      have hzne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hρ_pos)
      have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hz; linarith
      have hzq_ne1 : z / q ≠ 1 := fun h1 ↦ by
        have : ‖z / q‖ = 1 := by rw [h1, norm_one]
        rw [norm_div, hz, div_eq_one_iff_eq hq0.ne'] at this; linarith
      simp only [D, Function.update_of_ne hzq_ne1, Function.update_of_ne hz_ne1, D_raw]
      rw [hΛ_fe z (hz.symm ▸ hρ_gt) (hz.symm ▸ hρ_lt1), hR_fe z hzne]
      ring
    -- Laurent series of `z ↦ D (z / q)` on `‖z‖ = ρ`
    have hsumm_dq : Summable (fun m : ℤ ↦ ‖laurentCoeff D m ρ * q ^ (-m)‖ * ρ ^ m) := by
      have hz0 : ((ρ / ‖q‖ : ℝ) : ℂ) ∈ A := by
        refine ⟨?_, ?_⟩ <;>
          simpa only [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hρ_pos.le hq0.le)]
      have hs := (laurentCoeff_hasSum (norm_nonneg q) hD_diff hρ_gt hρ_lt hz0).1
      refine hs.congr fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hρ_pos.le hq0.le), div_zpow, div_eq_mul_inv,
        ← zpow_neg, mul_comm (ρ ^ m), mul_assoc]
    have hsum_dq : ∀ z : ℂ, ‖z‖ = ρ →
        HasSum (fun m : ℤ ↦ (laurentCoeff D m ρ * q ^ (-m)) * z ^ m) (y * D z) := by
      intro z hz
      rw [← hfe_sphere z hz]
      have hzqA : z / q ∈ A := by
        refine ⟨by rw [norm_div, hz]; exact hρ_div_gt, by rw [norm_div, hz]; exact hρ_div⟩
      have hs := (laurentCoeff_hasSum (norm_nonneg q) hD_diff hρ_gt hρ_lt hzqA).2
      refine hs.congr_fun fun m ↦ ?_
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg]; ring
    have huniq := laurentCoeff_unique_of_hasSum hρ_pos hsumm_dq hsum_dq n
    rw [laurentCoeff_const_mul] at huniq
    have hsub : (q ^ (-n) - y) * laurentCoeff D n ρ = 0 := by linear_combination huniq
    have hne : q ^ (-n) - y ≠ 0 := sub_ne_zero.mpr (fun h ↦ hyq (-n) h.symm)
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hxA : x ∈ A := ⟨hxq, lt_trans hx1 ((one_lt_inv₀ hq0).mpr hq1)⟩
  have hx_ne1 : x ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hx1; linarith
  have hDx0 : D x = 0 := by
    have hs := (laurentCoeff_hasSum (norm_nonneg q) hD_diff hρ_gt hρ_lt hxA).2
    have hfun : (fun r : ℤ ↦ laurentCoeff D r ρ * x ^ r) = fun _ ↦ (0 : ℂ) := by
      funext r; simp [hd_zero r]
    rw [hfun] at hs
    exact hs.unique hasSum_zero
  simp only [D, Function.update_of_ne hx_ne1, D_raw] at hDx0
  rw [hL_eq_Λ x hxq hx1]
  exact sub_eq_zero.mp hDx0

/-! ### Theorem 10.3.10 — Double sum with `sg` (Hickerson Thm. 1.5) -/

/-- Hickerson's sign function: `sg(s) = 1` for `s ≥ 0` and `-1` for `s < 0`. -/
def sg (s : ℤ) : ℂ := if 0 ≤ s then 1 else -1

lemma sg_eq_iff (r s : ℤ) : sg r = sg s ↔ (0 ≤ r ∧ 0 ≤ s) ∨ (r < 0 ∧ s < 0) := by
  simp only [sg]
  split_ifs with hr hs hs
  · simp [hr, hs]
  · have h1 : (1 : ℂ) ≠ -1 := by norm_num
    simp [h1, hr, hs]
  · have h1 : (-1 : ℂ) ≠ 1 := by norm_num
    simp [h1, hr, hs]
  · simp [hr, hs]; omega

lemma sg_of_nonneg {r : ℤ} (hr : 0 ≤ r) : sg r = 1 := by simp [sg, hr]
lemma sg_of_neg {r : ℤ} (hr : r < 0) : sg r = -1 := by simp [sg, not_le.mpr hr]

/-- **Theorem 10.3.10** (`p9:thm:double`, Hickerson Thm. 1.5). For `0 < ‖q‖ < 1`,
`‖q‖ < ‖x‖ < 1`, and `‖q‖ < ‖y‖ < 1`, the double series converges absolutely and
`∑'_{r,s : ℤ, sg r = sg s} sg(r) * q^(r*s) * x^r * y^s = J₁^3 * j(xy, q) / (j(x, q) * j(y, q))`. -/
theorem double_sum_sg {q x y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hxq : ‖q‖ < ‖x‖) (hx1 : ‖x‖ < 1) (hyq : ‖q‖ < ‖y‖) (hy1 : ‖y‖ < 1) :
    Summable (fun p : ℤ × ℤ ↦
      ‖if sg p.1 = sg p.2 then sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0‖) ∧
    (∑' p : ℤ × ℤ,
      if sg p.1 = sg p.2 then sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0) =
      Jprod 1 q ^ 3 * j (x * y) q / (j x q * j y q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hx0 : 0 < ‖x‖ := lt_trans hq0 hxq
  have hxne : x ≠ 0 := norm_pos_iff.mp hx0
  have hy0 : 0 < ‖y‖ := lt_trans hq0 hyq
  have hyne : y ≠ 0 := norm_pos_iff.mp hy0
  have hy_not_q : ∀ k : ℤ, y ≠ q ^ k := fun k hk ↦ by
    have hnorm : ‖y‖ = ‖q‖ ^ k := by rw [hk, norm_zpow]
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (1 : ℝ) ≤ ‖q‖ ^ k := by
        simpa only [zpow_zero] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hk0
      linarith
    · have : ‖q‖ ^ k ≤ ‖q‖ := by
        simpa only [zpow_one] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr (by omega : 1 ≤ k)
      linarith
  set f : ℤ × ℤ → ℂ := fun p ↦
    if sg p.1 = sg p.2 then sg p.1 * q ^ (p.1 * p.2) * x ^ p.1 * y ^ p.2 else 0
  -- Absolute summability via `ℕ × ℕ` majorants on both quadrants
  have hsumm_norm : Summable (fun p : ℤ × ℤ ↦ ‖f p‖) := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun m : ℕ ↦ -((m + 1 : ℕ) : ℤ))
        invFun := fun r ↦ if 0 ≤ r then Sum.inl r.toNat else Sum.inr ((-r - 1).toNat)
        left_inv := fun u ↦ by
          rcases u with n | m
          · simp
          · have hneg : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
            simp only [Sum.elim_inr, hneg, ↓reduceIte]; congr 1; omega
        right_inv := fun r ↦ by
          by_cases hr : 0 ≤ r
          · simp only [hr, ↓reduceIte, Sum.elim_inl]; omega
          · simp only [hr, ↓reduceIte, Sum.elim_inr]; omega }
    have hq_nn : Summable (fun p : ℕ × ℕ ↦ ‖f ((p.1 : ℤ), (p.2 : ℤ))‖) := by
      have hmaj : Summable (fun p : ℕ × ℕ ↦ ‖x‖ ^ p.1 * ‖y‖ ^ p.2) :=
        (summable_geometric_of_lt_one (norm_nonneg x) hx1).mul_of_nonneg
          (summable_geometric_of_lt_one (norm_nonneg y) hy1)
          (fun _ ↦ pow_nonneg (norm_nonneg x) _) (fun _ ↦ pow_nonneg (norm_nonneg y) _)
      refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨a, b⟩ ↦ ?_
      dsimp only [f]
      rw [sg_of_nonneg (Int.natCast_nonneg a), sg_of_nonneg (Int.natCast_nonneg b), if_pos rfl,
        one_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, zpow_natCast, zpow_natCast]
      have hqle : ‖q‖ ^ ((a : ℤ) * (b : ℤ)) ≤ 1 := by
        rw [← Nat.cast_mul, zpow_natCast]
        exact pow_le_one₀ (norm_nonneg q) hq1.le
      calc ‖q‖ ^ ((a : ℤ) * (b : ℤ)) * ‖x‖ ^ a * ‖y‖ ^ b
          ≤ 1 * ‖x‖ ^ a * ‖y‖ ^ b := by gcongr
        _ = ‖x‖ ^ a * ‖y‖ ^ b := by ring
    have hq_neg : Summable (fun p : ℕ × ℕ ↦
        ‖f (-((p.1 + 1 : ℕ) : ℤ), -((p.2 + 1 : ℕ) : ℤ))‖) := by
      have hqx : ‖q‖ / ‖x‖ < 1 := (div_lt_one hx0).mpr hxq
      have hqy : ‖q‖ / ‖y‖ < 1 := (div_lt_one hy0).mpr hyq
      have hmaj : Summable (fun p : ℕ × ℕ ↦
          ‖q‖⁻¹ * ((‖q‖ / ‖x‖) ^ (p.1 + 1) * (‖q‖ / ‖y‖) ^ (p.2 + 1))) := by
        have hs1 : Summable (fun a : ℕ ↦ (‖q‖ / ‖x‖) ^ (a + 1)) :=
          (summable_geometric_of_lt_one (by positivity) hqx).comp_injective Nat.succ_injective
        have hs2 : Summable (fun b : ℕ ↦ (‖q‖ / ‖y‖) ^ (b + 1)) :=
          (summable_geometric_of_lt_one (by positivity) hqy).comp_injective Nat.succ_injective
        exact (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left ‖q‖⁻¹
      refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨a, b⟩ ↦ ?_
      dsimp only [f]
      rw [sg_of_neg (by omega : -((a + 1 : ℕ) : ℤ) < 0),
        sg_of_neg (by omega : -((b + 1 : ℕ) : ℤ) < 0), if_pos rfl,
        neg_mul, one_mul, neg_mul, neg_mul, norm_neg, norm_mul, norm_mul, norm_zpow, norm_zpow,
        norm_zpow]
      have hprod_eq : (-((a + 1 : ℕ) : ℤ)) * (-((b + 1 : ℕ) : ℤ)) = (((a + 1) * (b + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hprod_eq, zpow_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hge : a + b + 1 ≤ (a + 1) * (b + 1) := by nlinarith
      have hqle : ‖q‖ ^ ((a + 1) * (b + 1)) ≤ ‖q‖ ^ (a + b + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le hge
      have hrhs : ‖q‖⁻¹ * ((‖q‖ / ‖x‖) ^ (a + 1) * (‖q‖ / ‖y‖) ^ (b + 1)) =
          ‖q‖ ^ (a + b + 1) * (‖x‖ ^ (a + 1))⁻¹ * (‖y‖ ^ (b + 1))⁻¹ := by
        rw [div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
        have hqpow : ‖q‖⁻¹ * (‖q‖ ^ (a + 1) * ‖q‖ ^ (b + 1)) = ‖q‖ ^ (a + b + 1) := by
          rw [← pow_add, show (a + 1) + (b + 1) = (a + b + 1) + 1 by omega, pow_succ',
            ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
        calc ‖q‖⁻¹ * (‖q‖ ^ (a + 1) * (‖x‖ ^ (a + 1))⁻¹ * (‖q‖ ^ (b + 1) * (‖y‖ ^ (b + 1))⁻¹))
            = (‖q‖⁻¹ * (‖q‖ ^ (a + 1) * ‖q‖ ^ (b + 1))) *
                (‖x‖ ^ (a + 1))⁻¹ * (‖y‖ ^ (b + 1))⁻¹ := by ring
          _ = ‖q‖ ^ (a + b + 1) * (‖x‖ ^ (a + 1))⁻¹ * (‖y‖ ^ (b + 1))⁻¹ := by rw [hqpow]
      rw [hrhs]
      gcongr
    have hh1 : Summable (fun p : ℤ × ℤ ↦ if 0 ≤ p.1 ∧ 0 ≤ p.2 then ‖f p‖ else 0) := by
      let φ₁ : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
      have hφ₁ : Function.Injective φ₁ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
        simp only [φ₁, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
      rw [← hφ₁.summable_iff]
      · refine hq_nn.congr fun ⟨a, b⟩ ↦ ?_
        simp only [Function.comp_def, φ₁, Int.natCast_nonneg, and_self, ↓reduceIte]
      · intro ⟨r, s⟩ hr
        have hnot : ¬ (0 ≤ r ∧ 0 ≤ s) := by
          intro ⟨hr0, hs0⟩
          exact hr ⟨(r.toNat, s.toNat), by simp only [φ₁, Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hs0]⟩
        simp only [hnot, ↓reduceIte]
    have hh2 : Summable (fun p : ℤ × ℤ ↦ if p.1 < 0 ∧ p.2 < 0 then ‖f p‖ else 0) := by
      let φ₂ : ℕ × ℕ → ℤ × ℤ := fun p ↦ (-((p.1 + 1 : ℕ) : ℤ), -((p.2 + 1 : ℕ) : ℤ))
      have hφ₂ : Function.Injective φ₂ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
        simp only [φ₂, Prod.mk.injEq, neg_inj, Nat.cast_inj, add_left_inj] at h
        exact Prod.ext h.1 h.2
      rw [← hφ₂.summable_iff]
      · refine hq_neg.congr fun ⟨a, b⟩ ↦ ?_
        have h1 : -((a + 1 : ℕ) : ℤ) < 0 := by omega
        have h2 : -((b + 1 : ℕ) : ℤ) < 0 := by omega
        simp only [Function.comp_def, φ₂, h1, h2, and_self, ↓reduceIte]
      · intro ⟨r, s⟩ hr
        have hnot : ¬ (r < 0 ∧ s < 0) := by
          intro ⟨hr0, hs0⟩
          refine hr ⟨((-r - 1).toNat, (-s - 1).toNat), ?_⟩
          simp only [φ₂, Prod.mk.injEq]
          omega
        simp only [hnot, ↓reduceIte]
    refine (hh1.add hh2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨r, s⟩ ↦ ?_
    by_cases hr : 0 ≤ r <;> by_cases hs : 0 ≤ s
    · simp only [hr, hs, and_self, ↓reduceIte, not_lt.mpr hr, false_and, add_zero, le_rfl]
    · have hs' : s < 0 := not_le.mp hs
      dsimp only [f]
      rw [sg_of_nonneg hr, sg_of_neg hs', if_neg (by norm_num : (1 : ℂ) ≠ -1), norm_zero]
      positivity
    · have hr' : r < 0 := not_le.mp hr
      dsimp only [f]
      rw [sg_of_neg hr', sg_of_nonneg hs, if_neg (by norm_num : (-1 : ℂ) ≠ 1), norm_zero]
      positivity
    · have hr' : r < 0 := not_le.mp hr
      have hs' : s < 0 := not_le.mp hs
      simp only [hr, hs, hr', hs', and_self, ↓reduceIte, zero_add, le_rfl]
  refine ⟨hsumm_norm, ?_⟩
  have hf_summ : Summable f := hsumm_norm.of_norm
  rw [hf_summ.tsum_prod' (fun r ↦ hf_summ.comp_injective (Prod.mk_right_injective r))]
  rw [← (kronecker_bilateral hq0 hq1 hxq hx1 hyne hy_not_q).2]
  refine tsum_congr fun r ↦ ?_
  have hs_r : Summable (fun s : ℤ ↦ f (r, s)) := hf_summ.comp_injective (Prod.mk_right_injective r)
  rw [tsum_int_split_nat_neg hs_r]
  by_cases hr : 0 ≤ r
  · have hneg0 : (∑' m : ℕ, f (r, -((m + 1 : ℕ) : ℤ))) = 0 := by
      have h0 : (fun m : ℕ ↦ f (r, -((m + 1 : ℕ) : ℤ))) = fun _ ↦ 0 := by
        funext m
        dsimp only [f]
        rw [sg_of_nonneg hr, sg_of_neg (by omega : -((m + 1 : ℕ) : ℤ) < 0),
          if_neg (by norm_num : (1 : ℂ) ≠ -1)]
      rw [h0, tsum_zero]
    rw [hneg0, add_zero]
    have hqry : ‖q ^ r * y‖ < 1 := by
      rw [norm_mul, norm_zpow]
      have hqle : ‖q‖ ^ r ≤ 1 := by
        simpa only [zpow_zero] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hr
      nlinarith
    have hrew : (fun n : ℕ ↦ f (r, (n : ℤ))) = fun n : ℕ ↦ x ^ r * (q ^ r * y) ^ n := by
      funext n
      dsimp only [f]
      rw [sg_of_nonneg hr, sg_of_nonneg (Int.natCast_nonneg n), if_pos rfl, one_mul,
        mul_pow, ← zpow_natCast (q ^ r), ← zpow_mul, zpow_natCast]
      ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hqry, div_eq_mul_inv]
  · have hrlt : r < 0 := not_le.mp hr
    have hpos0 : (∑' n : ℕ, f (r, (n : ℤ))) = 0 := by
      have h0 : (fun n : ℕ ↦ f (r, (n : ℤ))) = fun _ ↦ 0 := by
        funext n
        dsimp only [f]
        rw [sg_of_neg hrlt, sg_of_nonneg (Int.natCast_nonneg n),
          if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      rw [h0, tsum_zero]
    rw [hpos0, zero_add]
    have hinv_lt : ‖(q ^ r * y)⁻¹‖ < 1 := by
      rw [norm_inv, norm_mul, norm_zpow, inv_lt_one_iff₀]
      right
      have hle : r ≤ -1 := by omega
      have hqge : ‖q‖⁻¹ ≤ ‖q‖ ^ r := by
        simpa only [zpow_neg_one] using (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hle
      have h1 : 1 < ‖q‖⁻¹ * ‖y‖ := by
        rw [← div_eq_inv_mul, one_lt_div hq0]; exact hyq
      nlinarith
    have hrew : (fun m : ℕ ↦ f (r, -((m + 1 : ℕ) : ℤ))) =
        fun m : ℕ ↦ (-(x ^ r * (q ^ r * y)⁻¹)) * ((q ^ r * y)⁻¹) ^ m := by
      funext m
      dsimp only [f]
      rw [sg_of_neg hrlt, sg_of_neg (by omega : -((m + 1 : ℕ) : ℤ) < 0), if_pos rfl]
      have hpow_rhs : (q ^ r * y)⁻¹ * ((q ^ r * y)⁻¹) ^ m =
          q ^ (r * -((m + 1 : ℕ) : ℤ)) * y ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [← pow_succ', inv_pow, mul_pow, mul_inv, ← zpow_natCast, ← zpow_natCast,
          ← zpow_neg, ← zpow_neg, ← zpow_mul, mul_neg]
      calc (-1 : ℂ) * q ^ (r * -((m + 1 : ℕ) : ℤ)) * x ^ r * y ^ (-((m + 1 : ℕ) : ℤ))
          = -(x ^ r * (q ^ (r * -((m + 1 : ℕ) : ℤ)) * y ^ (-((m + 1 : ℕ) : ℤ)))) := by ring
        _ = -(x ^ r * ((q ^ r * y)⁻¹ * ((q ^ r * y)⁻¹) ^ m)) := by rw [← hpow_rhs]
        _ = -(x ^ r * (q ^ r * y)⁻¹) * ((q ^ r * y)⁻¹) ^ m := by ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hinv_lt]
    have hqry_ne : q ^ r * y ≠ 0 := mul_ne_zero (zpow_ne_zero r hqne) hyne
    have h1m_ne : (1 : ℂ) - q ^ r * y ≠ 0 := fun h0 ↦
      hy_not_q (-r) (by
        have h1 : q ^ r * y = 1 := (sub_eq_zero.mp h0).symm
        rw [zpow_neg]
        exact mul_left_cancel₀ (zpow_ne_zero r hqne) (by rw [h1, mul_inv_cancel₀ (zpow_ne_zero r hqne)]))
    have h1minv_ne : (1 : ℂ) - (q ^ r * y)⁻¹ ≠ 0 := fun h0 ↦ by
      have : ‖(q ^ r * y)⁻¹‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have hdenom : (q ^ r * y) * (1 - (q ^ r * y)⁻¹) = -(1 - q ^ r * y) := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hqry_ne]; ring
    calc -(x ^ r * (q ^ r * y)⁻¹) * (1 - (q ^ r * y)⁻¹)⁻¹
        = -(x ^ r * ((q ^ r * y) * (1 - (q ^ r * y)⁻¹))⁻¹) := by
          rw [mul_inv (q ^ r * y) (1 - (q ^ r * y)⁻¹)]; ring
      _ = -(x ^ r * (-(1 - q ^ r * y))⁻¹) := by rw [hdenom]
      _ = x ^ r / (1 - q ^ r * y) := by rw [inv_neg, mul_neg, neg_neg, div_eq_mul_inv]

end MockTheta.MockThetaConjectures.Hickerson
