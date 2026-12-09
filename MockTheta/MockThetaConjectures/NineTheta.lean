import MockTheta.MockThetaConjectures.BExpansion

/-!
# The nine-theta decomposition of `B`

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.6 The nine-theta decomposition of `B`.

Defines the nine theta-quotient terms and the difference `V = B - G - ∑ H_r` (`p9:def:nine`)
and proves their functional equations (`p9:lem:nine-fe`), that `V` extends holomorphically to
`ℂˣ` (`p9:lem:nine-res`), their values (`p9:lem:nine-values`), and Hickerson's decomposition of `B(z, q)` into the nine terms
(`p9:thm:nine-theta`).

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.T_nine`, `G_nine`, `H_nine`, `V_nine` — the nine-theta terms.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_terms` — explicit theta-quotient forms of the terms.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_functional_equations` — functional equations.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_removable` — holomorphic extension of `V`.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_values` — values.
* `MockTheta.MockThetaConjectures.Hickerson.nine_theta_decomposition` — the decomposition of `B`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.6.1`, `10.6.2`,
`10.6.3`, `10.6.4`, `10.6.5`.

`nine_theta_terms` and `nine_theta_functional_equations` are stated without excluding the poles,
where they hold through Lean's `x / 0 = 0`; versions that exclude the poles are in
`MockTheta.MockThetaConjectures.NineThetaPoleFree`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Row 10.6.1: The nine theta terms (`p9:def:nine`) -/

/-- Coefficient `c₁(q) = q J_{5,10} J_{2,5} / J₁` of Definition 10.6.1 (`p9:def:nine`). -/
noncomputable def c1 (q : ℂ) : ℂ :=
  q * J 5 10 q * J 2 5 q / Jprod 1 q

/-- Coefficient `c₂(q) = J_{5,10} J_{1,5} / J₁` of Definition 10.6.1 (`p9:def:nine`). -/
noncomputable def c2 (q : ℂ) : ℂ :=
  J 5 10 q * J 1 5 q / Jprod 1 q

/-- Theta function `T_r(z, q) = z^r j(q^{6r} z^5, q^{30})` (`r = 1, ..., 4`). -/
noncomputable def T_nine (r : ℕ) (z q : ℂ) : ℂ :=
  z ^ r * j (q ^ (6 * r) * z ^ 5) (q ^ 30)

/-- The four-term theta combination `G(z, q) = c₁(T₁ + T₄) + c₂(T₂ + T₃)`. -/
noncomputable def G_nine (z q : ℂ) : ℂ :=
  c1 q * (T_nine 1 z q + T_nine 4 z q) + c2 q * (T_nine 2 z q + T_nine 3 z q)

/-- The five meromorphic theta quotients `H_r(z, q)` (`r = 0, ..., 4`) of Definition 10.6.1:
`H₀(z, q) = 2 q³ J₁₀² j(z¹⁰, q³⁰) / j(z⁵, q¹⁰)`,
`H_r(z, q) = -2 q³ z^r A(z⁵, q^{2r}, q¹⁰)` (`1 ≤ r ≤ 4`). -/
noncomputable def H_nine (r : ℕ) (z q : ℂ) : ℂ :=
  if r = 0 then
    2 * q ^ 3 * Jprod 10 q ^ 2 * j (z ^ 10) (q ^ 30) / j (z ^ 5) (q ^ 10)
  else
    -2 * q ^ 3 * z ^ r * A (z ^ 5) (q ^ (2 * r)) (q ^ 10)

/-- The difference `V(z, q) = B(z, q) - G(z, q) - ∑_{r=0}^4 H_r(z, q)`. -/
noncomputable def V_nine (z q : ℂ) : ℂ :=
  B z q - G_nine z q - ∑ r ∈ Finset.range 5, H_nine r z q

/-- **Definition 10.6.1** (`p9:def:nine`). Explicit theta-quotient forms of `H_r` (`r = 0, ..., 4`)
and defining formulas for `G_nine` and `V_nine`. -/
theorem nine_theta_terms (z q : ℂ) :
    (G_nine z q = c1 q * (T_nine 1 z q + T_nine 4 z q) + c2 q * (T_nine 2 z q + T_nine 3 z q)) ∧
    (H_nine 0 z q = 2 * q ^ 3 * Jprod 10 q ^ 2 * j (z ^ 10) (q ^ 30) / j (z ^ 5) (q ^ 10)) ∧
    (∀ r : ℕ, 1 ≤ r →
      H_nine r z q =
        -2 * q ^ 3 * z ^ r *
          (Jprod 10 q ^ 2 * j (q ^ (2 * r) * z ^ 5) (q ^ 10) * j (z ^ 5) (q ^ 30) /
            (J (2 * (r : ℤ)) 10 q * j (z ^ 5) (q ^ 10)))) ∧
    (V_nine z q = B z q - G_nine z q - ∑ r ∈ Finset.range 5, H_nine r z q) := by
  refine ⟨rfl, rfl, fun r hr ↦ ?_, rfl⟩
  have hr0 : r ≠ 0 := by omega
  simp only [H_nine, hr0, ↓reduceIte, A, Jprod, J, pow_one, show (q ^ 10) ^ 3 = q ^ 30 by ring,
    zpow_mul, zpow_ofNat, zpow_natCast, pow_mul]

/-! ### Row 10.6.3: Functional equations for the nine-theta terms (`p9:lem:nine-fe`) -/

/-- **Lemma 10.6.3** (`p9:lem:nine-fe`). Shift (`z ↦ q⁶ z`) and inversion (`z ↦ z⁻¹`) functional
equations for `T_r`, `H_r`, and `V = B - G - ∑_{r=0}^4 H_r`, plus `V(q⁶ / z) = -V(z)`. -/
theorem nine_theta_functional_equations {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      T_nine r (q ^ 6 * z) q = -z ^ (-5 : ℤ) * T_nine r z q ∧
      T_nine r z⁻¹ q = z ^ (-5 : ℤ) * T_nine (5 - r) z q) ∧
    (∀ r : ℕ, r ≤ 4 →
      H_nine r (q ^ 6 * z) q = -z ^ (-5 : ℤ) * H_nine r z q) ∧
    (H_nine 0 z⁻¹ q = z ^ (-5 : ℤ) * H_nine 0 z q ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
        H_nine r z⁻¹ q = z ^ (-5 : ℤ) * H_nine (5 - r) z q) ∧
    (V_nine (q ^ 6 * z) q = -z ^ (-5 : ℤ) * V_nine z q ∧
      V_nine z⁻¹ q = z ^ (-5 : ℤ) * V_nine z q ∧
      V_nine (q ^ 6 / z) q = -V_nine z q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hz5 : z ^ 5 ≠ 0 := pow_ne_zero 5 hz0
  have hz10 : z ^ 10 ≠ 0 := pow_ne_zero 10 hz0
  have hT_shift : ∀ (w : ℂ), w ≠ 0 → ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      T_nine r (q ^ 6 * w) q = -w ^ (-5 : ℤ) * T_nine r w q := by
    intro w hw r _ _
    simp only [T_nine]
    have harg : q ^ (6 * r) * (q ^ 6 * w) ^ 5 = q ^ 30 * (q ^ (6 * r) * w ^ 5) := by ring
    rw [harg, j_mul_q hq300 hq301 (mul_ne_zero (pow_ne_zero _ hqne) (pow_ne_zero 5 hw)),
      mul_pow, ← pow_mul, zpow_neg, zpow_ofNat]
    field_simp [hqne, hw]
  have hT_inv : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      T_nine r z⁻¹ q = z ^ (-5 : ℤ) * T_nine (5 - r) z q := by
    intro r hr1 hr4
    simp only [T_nine]
    have hq30 : q ^ (6 * r) * q ^ (6 * (5 - r)) = q ^ 30 := by
      rw [← pow_add]; congr 1; omega
    have harg : q ^ 30 / (q ^ (6 * r) * (z⁻¹) ^ 5) = q ^ (6 * (5 - r)) * z ^ 5 := by
      rw [inv_pow, ← hq30]
      field_simp [hqne, hz0]
    rw [← j_symm hq300 (mul_ne_zero (pow_ne_zero _ hqne) (pow_ne_zero 5 (inv_ne_zero hz0))),
      harg, inv_pow, zpow_neg, zpow_ofNat]
    have hzsplit : z ^ r * z ^ (5 - r) = z ^ 5 := by rw [← pow_add]; congr 1; omega
    have hzr : (z ^ r)⁻¹ = (z ^ 5)⁻¹ * z ^ (5 - r) := by
      rw [← hzsplit]; field_simp [hz0]
    rw [hzr]; ring
  have hH_shift : ∀ (w : ℂ), w ≠ 0 → ∀ r : ℕ, r ≤ 4 →
      H_nine r (q ^ 6 * w) q = -w ^ (-5 : ℤ) * H_nine r w q := by
    intro w hw r hr4
    by_cases hr0 : r = 0
    · subst hr0
      simp only [H_nine, ↓reduceIte]
      have hnum : j ((q ^ 6 * w) ^ 10) (q ^ 30) = (q ^ 30)⁻¹ * (w ^ 20)⁻¹ * j (w ^ 10) (q ^ 30) := by
        rw [show (q ^ 6 * w) ^ 10 = (q ^ 30) ^ (2 : ℤ) * w ^ 10 by rw [zpow_ofNat]; ring,
          j_shift_zpow hq300 hq301 (pow_ne_zero 10 hw) 2]
        have h1 : (-(2 * (2 - 1) / 2) : ℤ) = -1 := by norm_num
        rw [h1, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul, zpow_neg_one, zpow_neg,
          zpow_ofNat, ← pow_mul]
      have hden : j ((q ^ 6 * w) ^ 5) (q ^ 10) = -(q ^ 30)⁻¹ * (w ^ 15)⁻¹ * j (w ^ 5) (q ^ 10) := by
        rw [show (q ^ 6 * w) ^ 5 = (q ^ 10) ^ (3 : ℤ) * w ^ 5 by rw [zpow_ofNat]; ring,
          j_shift_zpow hq100 hq101 (pow_ne_zero 5 hw) 3]
        have h1 : (-(3 * (3 - 1) / 2) : ℤ) = -3 := by norm_num
        rw [h1, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num, zpow_neg, zpow_ofNat, ← pow_mul,
          zpow_neg, zpow_ofNat, ← pow_mul]
        ring
      rw [hnum, hden, zpow_neg, zpow_ofNat]
      by_cases hD : j (w ^ 5) (q ^ 10) = 0
      · simp [hD]
      · field_simp [hqne, hw, hD]
    · simp only [H_nine, hr0, ↓reduceIte]
      rw [show (q ^ 6 * w) ^ 5 = (q ^ 10) ^ 3 * w ^ 5 by ring,
        A_shift_q3 hq100 hq101 (pow_ne_zero _ hqne) (pow_ne_zero 5 hw), mul_pow, ← pow_mul, zpow_neg,
        zpow_ofNat, zpow_neg, zpow_ofNat, ← pow_mul]
      have hqr : q ^ (6 * r) * (q ^ (2 * r * 3))⁻¹ = 1 := by
        rw [show 2 * r * 3 = 6 * r by ring]; exact mul_inv_cancel₀ (pow_ne_zero _ hqne)
      calc -2 * q ^ 3 * (q ^ (6 * r) * w ^ r) *
              (-((q ^ (2 * r * 3))⁻¹) * (w ^ 5)⁻¹ * A (w ^ 5) (q ^ (2 * r)) (q ^ 10))
          = -(w ^ 5)⁻¹ * (-2 * q ^ 3 * w ^ r * A (w ^ 5) (q ^ (2 * r)) (q ^ 10)) *
              (q ^ (6 * r) * (q ^ (2 * r * 3))⁻¹) := by ring
        _ = -(w ^ 5)⁻¹ * (-2 * q ^ 3 * w ^ r * A (w ^ 5) (q ^ (2 * r)) (q ^ 10)) := by
            rw [hqr, mul_one]
  have hH0_inv : H_nine 0 z⁻¹ q = z ^ (-5 : ℤ) * H_nine 0 z q := by
    simp only [H_nine, ↓reduceIte]
    have hnum : j ((z⁻¹) ^ 10) (q ^ 30) = -(z ^ 10)⁻¹ * j (z ^ 10) (q ^ 30) := by
      rw [inv_pow]; exact j_inv hq300 hq301 hz10
    have hden : j ((z⁻¹) ^ 5) (q ^ 10) = -(z ^ 5)⁻¹ * j (z ^ 5) (q ^ 10) := by
      rw [inv_pow]; exact j_inv hq100 hq101 hz5
    rw [hnum, hden, zpow_neg, zpow_ofNat]
    by_cases hD : j (z ^ 5) (q ^ 10) = 0
    · simp [hD]
    · field_simp [hz0, hD]
  have hH_inv : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → H_nine r z⁻¹ q = z ^ (-5 : ℤ) * H_nine (5 - r) z q := by
    intro r hr1 hr4
    have hr0 : r ≠ 0 := by omega
    have h5r0 : 5 - r ≠ 0 := by omega
    simp only [H_nine, hr0, h5r0, ↓reduceIte, A, show (q ^ 10) ^ 3 = q ^ 30 by ring]
    have hq10 : q ^ (2 * r) * q ^ (2 * (5 - r)) = q ^ 10 := by
      rw [← pow_add]; congr 1; omega
    have harg1 : q ^ 10 / (q ^ (2 * r) * (z⁻¹) ^ 5) = q ^ (2 * (5 - r)) * z ^ 5 := by
      rw [inv_pow, ← hq10]; field_simp [hqne, hz0]
    have harg2 : q ^ 10 / q ^ (2 * r) = q ^ (2 * (5 - r)) := by
      rw [← hq10]; field_simp [hqne]
    have hj1 : j (q ^ (2 * r) * (z⁻¹) ^ 5) (q ^ 10) = j (q ^ (2 * (5 - r)) * z ^ 5) (q ^ 10) := by
      rw [← j_symm hq100 (mul_ne_zero (pow_ne_zero _ hqne) (pow_ne_zero 5 (inv_ne_zero hz0))), harg1]
    have hj2 : j (q ^ (2 * r)) (q ^ 10) = j (q ^ (2 * (5 - r))) (q ^ 10) := by
      rw [← j_symm hq100 (pow_ne_zero _ hqne), harg2]
    have hj3 : j ((z⁻¹) ^ 5) (q ^ 30) = -(z ^ 5)⁻¹ * j (z ^ 5) (q ^ 30) := by
      rw [inv_pow]; exact j_inv hq300 hq301 hz5
    have hj4 : j ((z⁻¹) ^ 5) (q ^ 10) = -(z ^ 5)⁻¹ * j (z ^ 5) (q ^ 10) := by
      rw [inv_pow]; exact j_inv hq100 hq101 hz5
    have hzsplit : z ^ r * z ^ (5 - r) = z ^ 5 := by rw [← pow_add]; congr 1; omega
    have hzr : (z⁻¹) ^ r = z ^ (-5 : ℤ) * z ^ (5 - r) := by
      rw [inv_pow, zpow_neg, zpow_ofNat, ← hzsplit]; field_simp [hz0]
    rw [hj1, hj2, hj3, hj4, hzr]
    by_cases hD1 : j (q ^ (2 * (5 - r))) (q ^ 10) = 0
    · simp [hD1]
    · by_cases hD2 : j (z ^ 5) (q ^ 10) = 0
      · simp [hD2]
      · field_simp [hz0, hD1, hD2]
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hB_fe := (B_functional_equations hq0 hq1).1 z hz0
  have hV_shift : ∀ (w : ℂ), w ≠ 0 → V_nine (q ^ 6 * w) q = -w ^ (-5 : ℤ) * V_nine w q := by
    intro w hw
    have hBw := (B_functional_equations hq0 hq1).1 w hw
    simp only [V_nine, G_nine, hsum5, hBw.1,
      hT_shift w hw 1 (by omega) (by omega), hT_shift w hw 2 (by omega) (by omega),
      hT_shift w hw 3 (by omega) (by omega), hT_shift w hw 4 (by omega) (by omega),
      hH_shift w hw 0 (by omega), hH_shift w hw 1 (by omega), hH_shift w hw 2 (by omega),
      hH_shift w hw 3 (by omega), hH_shift w hw 4 (by omega)]
    ring
  have hV_inv : V_nine z⁻¹ q = z ^ (-5 : ℤ) * V_nine z q := by
    simp only [V_nine, G_nine, hsum5, hB_fe.2, hH0_inv,
      hT_inv 1 (by omega) (by omega), hT_inv 2 (by omega) (by omega),
      hT_inv 3 (by omega) (by omega), hT_inv 4 (by omega) (by omega),
      hH_inv 1 (by omega) (by omega), hH_inv 2 (by omega) (by omega),
      hH_inv 3 (by omega) (by omega), hH_inv 4 (by omega) (by omega)]
    ring
  have hV_ref : V_nine (q ^ 6 / z) q = -V_nine z q := by
    rw [div_eq_mul_inv, hV_shift z⁻¹ (inv_ne_zero hz0), hV_inv, inv_zpow, zpow_neg, zpow_ofNat,
      inv_inv]
    field_simp [hz0]
  exact ⟨fun r hr1 hr4 ↦ ⟨hT_shift z hz0 r hr1 hr4, hT_inv r hr1 hr4⟩,
    hH_shift z hz0, ⟨hH0_inv, hH_inv⟩, ⟨hV_shift z hz0, hV_inv, hV_ref⟩⟩

/-! ### Row 10.6.4: Holomorphic extension of `V` across poles (`p9:lem:nine-res`) -/

private lemma norm_eq_one_of_pow_five_eq_one {ω : ℂ} (hω5 : ω ^ 5 = 1) : ‖ω‖ = 1 := by
  have h5 : ‖ω‖ ^ 5 = 1 := by rw [← norm_pow, hω5, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pow_lt_one₀ (norm_nonneg ω) hlt (by norm_num : 5 ≠ 0)]
  · linarith [one_lt_pow₀ hgt (by norm_num : 5 ≠ 0)]

private lemma differentiableAt_G_nine {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    DifferentiableAt ℂ (fun u ↦ G_nine u q) w := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hT_d : ∀ r : ℕ, DifferentiableAt ℂ (fun u ↦ T_nine r u q) w := fun r ↦
    (differentiableAt_id.pow r).fun_mul
      ((differentiableOn_j_mul_pow hq300 hq301 (pow_ne_zero _ hqne) 5).differentiableAt
        (isOpen_compl_singleton.mem_nhds hw))
  unfold G_nine
  exact (((differentiableAt_const _).fun_mul ((hT_d 1).fun_add (hT_d 4))).fun_add
    ((differentiableAt_const _).fun_mul ((hT_d 2).fun_add (hT_d 3))))

private lemma tendsto_mul_cont_zero {f : ℂ → ℂ} {z₀ : ℂ} (hf : ContinuousAt f z₀) :
    Tendsto (fun w : ℂ ↦ (w - z₀) * f w) (𝓝[≠] z₀) (nhds 0) := by
  have h0 : Tendsto (fun w : ℂ ↦ w - z₀) (𝓝[≠] z₀) (nhds 0) := by
    have ht : Tendsto (fun w : ℂ ↦ w - z₀) (𝓝 z₀) (nhds (z₀ - z₀)) :=
      tendsto_id.sub (tendsto_const_nhds (x := z₀))
    rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have ht := h0.mul (hf.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at ht; exact ht

private lemma j_pow_2r_10_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) : j (q ^ (2 * r)) (q ^ 10) ≠ 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  intro h0
  obtain ⟨k, hk⟩ := ((j_zeros hq100 hq101).2.1 (pow_ne_zero _ hqne)).mp h0
  have hk' : q ^ ((2 * r : ℕ) : ℤ) = q ^ ((10 : ℤ) * k) := by
    rw [zpow_natCast, hk, ← zpow_natCast q 10, ← zpow_mul, Nat.cast_ofNat]
  have := zpow_injective_of_norm_lt_one hq0 hq1 hk'; omega

private lemma nine_theta_res_omega {q ω : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hω5 : ω ^ 5 = 1) :
    Tendsto (fun w : ℂ ↦ (w - ω) * V_nine w q) (𝓝[≠] ω) (nhds 0) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hω_norm : ‖ω‖ = 1 := norm_eq_one_of_pow_five_eq_one hω5
  have hωne : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  have hres_j5 := (residue_inv_j hq0 hq1 0 (b := 5) (m := 10) (by omega) (by omega)).2
    (z₀ := ω) (k := 0) hωne (by simp [hω5])
  have hj1_30 : j 1 (q ^ 30) = 0 := ((j_zeros hq300 hq301).2.1 one_ne_zero).mpr ⟨0, by simp⟩
  have hB_lim : Tendsto (fun w : ℂ ↦ (w - ω) * B w q) (𝓝[≠] ω) (nhds 0) := by
    by_cases hω1 : ω = 1
    · subst hω1
      have hres_j2 := (residue_inv_j hq0 hq1 0 (b := 1) (m := 2) le_rfl (by omega)).2
        (z₀ := 1) (k := 0) one_ne_zero (by simp)
      have hnum_c : ContinuousAt (fun w : ℂ ↦ w ^ 2 * Jprod 2 q * j (-w) q * j w (q ^ 3)) 1 := by
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) 1 :=
          (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (-w) q) 1 := by
          have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds one_ne_zero)
          simpa only [pow_one, neg_one_mul] using h
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) 1 :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds one_ne_zero)
        exact ((h1.fun_mul h2).fun_mul h3).continuousAt
      have hj13 : j 1 (q ^ 3) = 0 := ((j_zeros hq30 hq31).2.1 one_ne_zero).mpr ⟨0, by simp⟩
      have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j2
      simp only [hj13, mul_zero, zero_mul] at hprod
      refine hprod.congr fun w ↦ by simp only [B, zpow_zero, one_mul, pow_one]; ring
    · have hjω_ne : j ω (q ^ 2) ≠ 0 := fun h0 ↦ by
        obtain ⟨k, hk⟩ := ((j_zeros hq20 hq21).2.1 hωne).mp h0
        have hk0 : k = 0 := by
          have hn : ‖q ^ 2‖ ^ k = 1 := by rw [← norm_zpow, ← hk, hω_norm]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (1 : ℝ) < ‖q ^ 2‖ ^ k := by
              simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr hlt
            linarith
          · have h1 : ‖q ^ 2‖ ^ k < 1 := by
              simpa only [zpow_zero] using (zpow_lt_zpow_iff_right_of_lt_one₀ hq20 hq21).mpr hgt
            linarith
        subst hk0; rw [zpow_zero] at hk; exact hω1 hk
      have hB_c : ContinuousAt (fun w ↦ B w q) ω := by
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Jprod 2 q) ω :=
          (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (-w) q) ω := by
          have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
            (isOpen_compl_singleton.mem_nhds hωne)
          simpa only [pow_one, neg_one_mul] using h
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 3)) ω :=
          (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hωne)
        have h4 : DifferentiableAt ℂ (fun w : ℂ ↦ j w (q ^ 2)) ω :=
          (j_zeros hq20 hq21).1.differentiableAt (isOpen_compl_singleton.mem_nhds hωne)
        unfold B
        exact (((h1.fun_mul h2).fun_mul h3).fun_div h4 hjω_ne).continuousAt
      exact tendsto_mul_cont_zero hB_c
  have hG_lim : Tendsto (fun w : ℂ ↦ (w - ω) * G_nine w q) (𝓝[≠] ω) (nhds 0) :=
    tendsto_mul_cont_zero (differentiableAt_G_nine hq0 hq1 hωne).continuousAt
  have hH0_lim : Tendsto (fun w : ℂ ↦ (w - ω) * H_nine 0 w q) (𝓝[≠] ω) (nhds 0) := by
    have hnum_c : ContinuousAt (fun w : ℂ ↦ 2 * q ^ 3 * Jprod 10 q ^ 2 * j (w ^ 10) (q ^ 30)) ω := by
      have h10 : DifferentiableAt ℂ (fun w : ℂ ↦ j (w ^ 10) (q ^ 30)) ω := by
        simpa only [one_mul] using
          (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 10).differentiableAt
            (isOpen_compl_singleton.mem_nhds hωne)
      exact ((differentiableAt_const _).fun_mul h10).continuousAt
    have hω10 : ω ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hω5, one_pow]
    have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j5
    simp only [hω10, hj1_30, mul_zero, zero_mul] at hprod
    refine hprod.congr fun w ↦ by simp only [H_nine, ↓reduceIte, zpow_zero, one_mul]; ring
  have hHr_lim : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      Tendsto (fun w : ℂ ↦ (w - ω) * H_nine r w q) (𝓝[≠] ω) (nhds 0) := by
    intro r hr1 hr4
    have hr0 : r ≠ 0 := by omega
    have hnum_c : ContinuousAt (fun w : ℂ ↦
        (-2 * q ^ 3 * w ^ r * Jprod 1 (q ^ 10) ^ 2 * j (q ^ (2 * r) * w ^ 5) (q ^ 10) *
          j (w ^ 5) (q ^ 30)) / j (q ^ (2 * r)) (q ^ 10)) ω := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ -2 * q ^ 3 * w ^ r * Jprod 1 (q ^ 10) ^ 2) ω :=
        ((differentiableAt_const _).fun_mul (differentiableAt_id.pow r)).fun_mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (q ^ (2 * r) * w ^ 5) (q ^ 10)) ω :=
        (differentiableOn_j_mul_pow hq100 hq101 (pow_ne_zero _ hqne) 5).differentiableAt
          (isOpen_compl_singleton.mem_nhds hωne)
      have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j (w ^ 5) (q ^ 30)) ω := by
        simpa only [one_mul] using
          (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 5).differentiableAt
            (isOpen_compl_singleton.mem_nhds hωne)
      exact (((h1.fun_mul h2).fun_mul h3).fun_div (differentiableAt_const _)
        (j_pow_2r_10_ne_zero hq0 hq1 hr1 hr4)).continuousAt
    have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j5
    simp only [hω5, hj1_30, mul_zero, zero_div, zero_mul] at hprod
    refine hprod.congr fun w ↦ by
      simp only [H_nine, hr0, ↓reduceIte, A, show (q ^ 10) ^ 3 = q ^ 30 by ring, zpow_zero, one_mul]
      ring
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have htot := (hB_lim.sub hG_lim).sub
    ((((hH0_lim.add (hHr_lim 1 (by omega) (by omega))).add (hHr_lim 2 (by omega) (by omega))).add
      (hHr_lim 3 (by omega) (by omega))).add (hHr_lim 4 (by omega) (by omega)))
  simp only [sub_zero, add_zero] at htot
  refine htot.congr fun w ↦ by simp only [V_nine, hsum5]; ring

private lemma nine_theta_res_omega_q2 {q ω : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hω5 : ω ^ 5 = 1) :
    Tendsto (fun w : ℂ ↦ (w - ω * q ^ 2) * V_nine w q) (𝓝[≠] (ω * q ^ 2)) (nhds 0) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hJ10_ne : Jprod 10 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 10 (by omega)
  have hω_norm : ‖ω‖ = 1 := norm_eq_one_of_pow_five_eq_one hω5
  have hωne : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  set z₀ : ℂ := ω * q ^ 2
  have hz₀ : z₀ ≠ 0 := mul_ne_zero hωne (pow_ne_zero 2 hqne)
  have hz₀5 : z₀ ^ 5 = q ^ 10 := by simp only [z₀, mul_pow, hω5, one_mul]; ring
  have hres_j5 := (residue_inv_j hq0 hq1 0 (b := 5) (m := 10) (by omega) (by omega)).2
    (z₀ := z₀) (k := 1) hz₀ (by rw [zpow_zero, one_mul, one_mul, zpow_natCast, hz₀5])
  have hres_j5' : Tendsto (fun w : ℂ ↦ (w - z₀) * (j (w ^ 5) (q ^ 10))⁻¹) (𝓝[≠] z₀)
      (nhds (z₀ / (5 * Jprod 10 q ^ 3))) := by
    simp only [Nat.cast_ofNat] at hres_j5
    have hval : (-1 : ℂ) ^ ((1 : ℤ) + 1) * q ^ ((10 : ℤ) * (1 * (1 - 1) / 2)) * z₀ /
        ((5 : ℂ) * Jprod 10 q ^ 3) = z₀ / (5 * Jprod 10 q ^ 3) := by
      have h1 : (-1 : ℂ) ^ ((1 : ℤ) + 1) = 1 := by norm_num
      have h2 : ((10 : ℤ) * (1 * (1 - 1) / 2)) = 0 := by norm_num
      rw [h1, h2, zpow_zero, one_mul, one_mul]
    rw [hval] at hres_j5
    simpa only [zpow_zero, one_mul] using hres_j5
  have hj10_30 : j (q ^ 10) (q ^ 30) = Jprod 10 q := by
    have h := (J_rules hq0 hq1 (m := 10) (by omega)).1
    simpa only [J, zpow_natCast, show (3 * 10 : ℕ) = 30 by rfl] using h.symm
  have hj20_30 : j (q ^ 20) (q ^ 30) = Jprod 10 q := by
    have h20 : q ^ 30 / q ^ 10 = q ^ 20 := by field_simp [hqne]
    rw [← h20, j_symm hq300 (pow_ne_zero 10 hqne), hj10_30]
  have hB_lim : Tendsto (fun w : ℂ ↦ (w - z₀) * B w q) (𝓝[≠] z₀)
      (nhds (if ω = 1 then 2 * q ^ 5 else 0)) := by
    by_cases hω1 : ω = 1
    · simp only [hω1, ↓reduceIte, z₀, one_mul]
      exact (B_functional_equations hq0 hq1).2.1
    · simp only [hω1, ↓reduceIte]
      exact tendsto_mul_cont_zero ((B_functional_equations hq0 hq1).2.2 ω hω5 hω1).continuousAt
  have hG_lim : Tendsto (fun w : ℂ ↦ (w - z₀) * G_nine w q) (𝓝[≠] z₀) (nhds 0) :=
    tendsto_mul_cont_zero (differentiableAt_G_nine hq0 hq1 hz₀).continuousAt
  have hH0_lim : Tendsto (fun w : ℂ ↦ (w - z₀) * H_nine 0 w q) (𝓝[≠] z₀)
      (nhds (2 * ω * q ^ 5 / 5)) := by
    have hnum_c : ContinuousAt (fun w : ℂ ↦ 2 * q ^ 3 * Jprod 10 q ^ 2 * j (w ^ 10) (q ^ 30)) z₀ := by
      have h10 : DifferentiableAt ℂ (fun w : ℂ ↦ j (w ^ 10) (q ^ 30)) z₀ := by
        simpa only [one_mul] using
          (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 10).differentiableAt
            (isOpen_compl_singleton.mem_nhds hz₀)
      exact ((differentiableAt_const _).fun_mul h10).continuousAt
    have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j5'
    have hlim_eq : 2 * q ^ 3 * Jprod 10 q ^ 2 * j (z₀ ^ 10) (q ^ 30) *
        (z₀ / (5 * Jprod 10 q ^ 3)) = 2 * ω * q ^ 5 / 5 := by
      rw [show z₀ ^ 10 = (z₀ ^ 5) ^ 2 by ring, hz₀5, show (q ^ 10) ^ 2 = q ^ 20 by ring, hj20_30]
      dsimp only [z₀]; field_simp [hJ10_ne]
    rw [hlim_eq] at hprod
    refine hprod.congr fun w ↦ by simp only [H_nine, ↓reduceIte]; ring
  have hHr_lim : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      Tendsto (fun w : ℂ ↦ (w - z₀) * H_nine r w q) (𝓝[≠] z₀)
        (nhds (2 * ω ^ (r + 1) * q ^ 5 / 5)) := by
    intro r hr1 hr4
    have hr0 : r ≠ 0 := by omega
    have hnum_c : ContinuousAt (fun w : ℂ ↦
        (-2 * q ^ 3 * w ^ r * Jprod 1 (q ^ 10) ^ 2 * j (q ^ (2 * r) * w ^ 5) (q ^ 10) *
          j (w ^ 5) (q ^ 30)) / j (q ^ (2 * r)) (q ^ 10)) z₀ := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ -2 * q ^ 3 * w ^ r * Jprod 1 (q ^ 10) ^ 2) z₀ :=
        ((differentiableAt_const _).fun_mul (differentiableAt_id.pow r)).fun_mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ j (q ^ (2 * r) * w ^ 5) (q ^ 10)) z₀ :=
        (differentiableOn_j_mul_pow hq100 hq101 (pow_ne_zero _ hqne) 5).differentiableAt
          (isOpen_compl_singleton.mem_nhds hz₀)
      have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ j (w ^ 5) (q ^ 30)) z₀ := by
        simpa only [one_mul] using
          (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 5).differentiableAt
            (isOpen_compl_singleton.mem_nhds hz₀)
      exact (((h1.fun_mul h2).fun_mul h3).fun_div (differentiableAt_const _)
        (j_pow_2r_10_ne_zero hq0 hq1 hr1 hr4)).continuousAt
    have hprod := (hnum_c.tendsto.mono_left nhdsWithin_le_nhds).mul hres_j5'
    have hlim_eq : (-2 * q ^ 3 * z₀ ^ r * Jprod 1 (q ^ 10) ^ 2 *
        j (q ^ (2 * r) * z₀ ^ 5) (q ^ 10) * j (z₀ ^ 5) (q ^ 30)) / j (q ^ (2 * r)) (q ^ 10) *
        (z₀ / (5 * Jprod 10 q ^ 3)) = 2 * ω ^ (r + 1) * q ^ 5 / 5 := by
      have hJ1q10 : Jprod 1 (q ^ 10) = Jprod 10 q := by simp [Jprod]
      have hjmul : j (q ^ (2 * r) * z₀ ^ 5) (q ^ 10) =
          -(q ^ (2 * r))⁻¹ * j (q ^ (2 * r)) (q ^ 10) := by
        rw [hz₀5, mul_comm, j_mul_q hq100 hq101 (pow_ne_zero _ hqne)]
      rw [hJ1q10, hjmul, hz₀5, hj10_30]
      dsimp only [z₀]
      have hne1 : j (q ^ (2 * r)) (q ^ 10) ≠ 0 := j_pow_2r_10_ne_zero hq0 hq1 hr1 hr4
      field_simp [hne1, hJ10_ne, hqne]
      rw [mul_pow, ← pow_mul, pow_succ]; ring
    rw [hlim_eq] at hprod
    refine hprod.congr fun w ↦ by
      simp only [H_nine, hr0, ↓reduceIte, A, show (q ^ 10) ^ 3 = q ^ 30 by ring]; ring
  have hHsum_val : 2 * ω * q ^ 5 / 5 + 2 * ω ^ 2 * q ^ 5 / 5 + 2 * ω ^ 3 * q ^ 5 / 5 +
      2 * ω ^ 4 * q ^ 5 / 5 + 2 * ω ^ 5 * q ^ 5 / 5 = if ω = 1 then 2 * q ^ 5 else 0 := by
    by_cases hω1 : ω = 1
    · simp only [hω1, ↓reduceIte, one_pow]; ring
    · simp only [hω1, ↓reduceIte]
      have hcyc : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
        have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = ω ^ 5 - 1 := by ring
        rw [hω5, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
      linear_combination (2 * ω * q ^ 5 / 5) * hcyc
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have htot := (hB_lim.sub hG_lim).sub
    ((((hH0_lim.add (hHr_lim 1 (by omega) (by omega))).add (hHr_lim 2 (by omega) (by omega))).add
      (hHr_lim 3 (by omega) (by omega))).add (hHr_lim 4 (by omega) (by omega)))
  rw [hHsum_val, sub_zero, sub_self] at htot
  refine htot.congr fun w ↦ by simp only [V_nine, hsum5]; ring

/-- **Lemma 10.6.4** (`p9:lem:nine-res`). For `0 < ‖q‖ < 1`, `V_nine · q` extends from
`ℂˣ \ {z | z⁵ ∈ (q¹⁰)^ℤ}` to a holomorphic function `F` on `ℂˣ` satisfying the three functional
equations `F(q⁶ z) = -z⁻⁵ F(z)`, `F(z⁻¹) = z⁻⁵ F(z)`, `F(q⁶ / z) = -F(z)`. -/
theorem nine_theta_removable {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {(0 : ℂ)}ᶜ ∧
      (∀ z : ℂ, z ≠ 0 → (∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) → F z = V_nine z q) ∧
      (∀ z : ℂ, z ≠ 0 → F (q ^ 6 * z) = -z ^ (-5 : ℤ) * F z) ∧
      (∀ z : ℂ, z ≠ 0 → F z⁻¹ = z ^ (-5 : ℤ) * F z) ∧
      (∀ z : ℂ, z ≠ 0 → F (q ^ 6 / z) = -F z) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq30 : 0 < ‖q ^ 3‖ := by rw [norm_pow]; exact pow_pos hq0 3
  have hq31 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq6ne : q ^ 6 ≠ 0 := pow_ne_zero 6 hqne
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  let P : Set ℂ := {z : ℂ | ∃ k : ℤ, z ^ 5 = (q ^ 10) ^ k}
  obtain ⟨hP_disc, hP_closed⟩ := pow_mem_qpow_discrete hq0 hq1 (b := 5) (m := 10) (by omega) (by omega)
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hV_diff_raw : DifferentiableOn ℂ (fun w ↦ V_nine w q) ({(0 : ℂ)}ᶜ \ P) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.1
    have hwP : ∀ k : ℤ, w ^ 5 ≠ (q ^ 10) ^ k := fun k hk ↦ hw.2 ⟨k, hk⟩
    have hjw2_ne : j w (q ^ 2) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := ((j_zeros hq20 hq21).2.1 hw0).mp h0
      exact hwP k (by rw [hk, ← zpow_natCast ((q ^ 2) ^ k) 5, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, show (q ^ 2) ^ 5 = q ^ 10 by ring])
    have hjw5_ne : j (w ^ 5) (q ^ 10) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := ((j_zeros hq100 hq101).2.1 (pow_ne_zero 5 hw0)).mp h0
      exact hwP k hk
    have hB_d : DifferentiableAt ℂ (fun u ↦ B u q) w := by
      have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ 2 * Jprod 2 q) w :=
        (differentiableAt_id.pow 2).fun_mul (differentiableAt_const _)
      have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ j (-u) q) w := by
        have h := (differentiableOn_j_mul_pow hq0 hq1 (neg_ne_zero.mpr one_ne_zero) 1).differentiableAt
          (isOpen_compl_singleton.mem_nhds hw0)
        simpa only [pow_one, neg_one_mul] using h
      have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ j u (q ^ 3)) w :=
        (j_zeros hq30 hq31).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      have h4 : DifferentiableAt ℂ (fun u : ℂ ↦ j u (q ^ 2)) w :=
        (j_zeros hq20 hq21).1.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
      unfold B
      exact ((h1.fun_mul h2).fun_mul h3).fun_div h4 hjw2_ne
    have hjd5 : DifferentiableAt ℂ (fun u ↦ j (u ^ 5) (q ^ 10)) w := by
      simpa only [one_mul] using (differentiableOn_j_mul_pow hq100 hq101 one_ne_zero 5).differentiableAt
        (isOpen_compl_singleton.mem_nhds hw0)
    have hjd5_30 : DifferentiableAt ℂ (fun u ↦ j (u ^ 5) (q ^ 30)) w := by
      simpa only [one_mul] using (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 5).differentiableAt
        (isOpen_compl_singleton.mem_nhds hw0)
    have hH0_d : DifferentiableAt ℂ (fun u ↦ H_nine 0 u q) w := by
      have hnum : DifferentiableAt ℂ (fun u ↦ 2 * q ^ 3 * Jprod 10 q ^ 2 * j (u ^ 10) (q ^ 30)) w := by
        have h10 : DifferentiableAt ℂ (fun u ↦ j (u ^ 10) (q ^ 30)) w := by
          simpa only [one_mul] using
            (differentiableOn_j_mul_pow hq300 hq301 one_ne_zero 10).differentiableAt
              (isOpen_compl_singleton.mem_nhds hw0)
        exact (differentiableAt_const _).fun_mul h10
      have heq : (fun u ↦ H_nine 0 u q) =
          fun u ↦ 2 * q ^ 3 * Jprod 10 q ^ 2 * j (u ^ 10) (q ^ 30) / j (u ^ 5) (q ^ 10) := rfl
      rw [heq]
      exact hnum.fun_div hjd5 hjw5_ne
    have hHr_d : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → DifferentiableAt ℂ (fun u ↦ H_nine r u q) w := by
      intro r hr1 hr4
      have hr0 : r ≠ 0 := by omega
      have h1 : DifferentiableAt ℂ (fun u ↦ -2 * q ^ 3 * u ^ r) w :=
        (differentiableAt_const _).fun_mul (differentiableAt_id.pow r)
      have h2 : DifferentiableAt ℂ (fun u ↦ j (q ^ (2 * r) * u ^ 5) (q ^ 10)) w :=
        (differentiableOn_j_mul_pow hq100 hq101 (pow_ne_zero _ hqne) 5).differentiableAt
          (isOpen_compl_singleton.mem_nhds hw0)
      have hA_d : DifferentiableAt ℂ (fun u ↦ A (u ^ 5) (q ^ (2 * r)) (q ^ 10)) w := by
        have heq : (fun u ↦ A (u ^ 5) (q ^ (2 * r)) (q ^ 10)) =
            fun u ↦ (Jprod 1 (q ^ 10) ^ 2 * j (q ^ (2 * r) * u ^ 5) (q ^ 10) *
              j (u ^ 5) ((q ^ 10) ^ 3)) / (j (q ^ (2 * r)) (q ^ 10) * j (u ^ 5) (q ^ 10)) := rfl
        rw [heq, show (q ^ 10) ^ 3 = q ^ 30 by ring]
        exact (((differentiableAt_const _).fun_mul h2).fun_mul hjd5_30).fun_div
          ((differentiableAt_const _).fun_mul hjd5)
          (mul_ne_zero (j_pow_2r_10_ne_zero hq0 hq1 hr1 hr4) hjw5_ne)
      have heq : (fun u ↦ H_nine r u q) = fun u ↦ (-2 * q ^ 3 * u ^ r) * A (u ^ 5) (q ^ (2 * r)) (q ^ 10) := by
        funext u; simp only [H_nine, hr0, ↓reduceIte]
      rw [heq]
      exact h1.fun_mul hA_d
    have hVeq : (fun u ↦ V_nine u q) = fun u ↦
        B u q - G_nine u q - (H_nine 0 u q + H_nine 1 u q + H_nine 2 u q + H_nine 3 u q + H_nine 4 u q) := by
      funext u; simp only [V_nine, hsum5]
    rw [hVeq]
    exact ((hB_d.fun_sub (differentiableAt_G_nine hq0 hq1 hw0)).fun_sub
      ((((hH0_d.fun_add (hHr_d 1 (by omega) (by omega))).fun_add (hHr_d 2 (by omega) (by omega))).fun_add
        (hHr_d 3 (by omega) (by omega))).fun_add (hHr_d 4 (by omega) (by omega)))).differentiableWithinAt
  have hres_omega_q2i : ∀ ω : ℂ, ω ^ 5 = 1 →
      Tendsto (fun w : ℂ ↦ (w - ω * (q ^ 2)⁻¹) * V_nine w q) (𝓝[≠] (ω * (q ^ 2)⁻¹)) (nhds 0) := by
    intro ω hω5
    have hωne : ω ≠ 0 := norm_pos_iff.mp (by rw [norm_eq_one_of_pow_five_eq_one hω5]; norm_num)
    have hωi5 : ω⁻¹ ^ 5 = 1 := by rw [inv_pow, hω5, inv_one]
    set z₀ : ℂ := ω * (q ^ 2)⁻¹
    have hz₀ : z₀ ≠ 0 := mul_ne_zero hωne (inv_ne_zero (pow_ne_zero 2 hqne))
    have hz₀_inv : z₀⁻¹ = ω⁻¹ * q ^ 2 := by simp only [z₀, mul_inv, inv_inv]
    have hmap : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] z₀) (𝓝[≠] (ω⁻¹ * q ^ 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝 z₀) (nhds z₀⁻¹) := (continuousAt_inv₀ hz₀).tendsto
        rw [hz₀_inv] at hc; exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw heq
        exact hw (by simp only [Set.mem_singleton_iff] at heq ⊢; rw [← inv_inv w, heq, ← hz₀_inv, inv_inv])
    have h1 := (nine_theta_res_omega_q2 hq0 hq1 hωi5).comp hmap
    have h2 : Tendsto (fun w : ℂ ↦ -z₀ * w ^ (6 : ℤ)) (𝓝[≠] z₀) (nhds (-z₀ * z₀ ^ (6 : ℤ))) :=
      ((continuousAt_const.mul (ContinuousAt.zpow₀ continuousAt_id 6 (Or.inl hz₀))).tendsto).mono_left
        nhdsWithin_le_nhds
    have hprod := h2.mul h1
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz₀)] with w hw0
    have hw0' : w ≠ 0 := hw0
    have hVinv := (nine_theta_functional_equations hq0 hq1 hw0').2.2.2.2.1
    change -z₀ * w ^ (6 : ℤ) * ((w⁻¹ - ω⁻¹ * q ^ 2) * V_nine w⁻¹ q) = (w - z₀) * V_nine w q
    rw [hVinv, ← hz₀_inv]
    have hw65 : w ^ (6 : ℤ) * w ^ (-5 : ℤ) = w := by
      rw [← zpow_add₀ hw0', show (6 : ℤ) + -5 = 1 by norm_num, zpow_one]
    calc -z₀ * w ^ (6 : ℤ) * ((w⁻¹ - z₀⁻¹) * (w ^ (-5 : ℤ) * V_nine w q))
        = -z₀ * (w ^ (6 : ℤ) * w ^ (-5 : ℤ)) * (w⁻¹ - z₀⁻¹) * V_nine w q := by ring
      _ = -z₀ * w * (w⁻¹ - z₀⁻¹) * V_nine w q := by rw [hw65]
      _ = (w - z₀) * V_nine w q := by field_simp [hz₀, hw0']; ring
  have hres_all : ∀ w₀ ∈ P, w₀ ≠ 0 →
      Tendsto (fun w : ℂ ↦ (w - w₀) * V_nine w q) (𝓝[≠] w₀) (nhds 0) := by
    intro w₀ hw₀ _
    obtain ⟨k, hk⟩ := hw₀
    set ω : ℂ := w₀ * (q ^ 2) ^ (-k)
    have hω5 : ω ^ 5 = 1 := by
      simp only [ω, mul_pow, hk]
      rw [← zpow_natCast ((q ^ 2) ^ (-k)) 5, ← zpow_mul,
        ← zpow_natCast q 10, ← zpow_mul, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hqne,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
        show (10 : ℤ) * k + 2 * (-k * 5) = 0 by ring, zpow_zero]
    have hωne : ω ≠ 0 := norm_pos_iff.mp (by rw [norm_eq_one_of_pow_five_eq_one hω5]; norm_num)
    have hw₀_eq : w₀ = (q ^ 2) ^ k * ω := by
      dsimp only [ω]
      rw [mul_comm, mul_assoc, ← zpow_add₀ (pow_ne_zero 2 hqne), neg_add_cancel, zpow_zero, mul_one]
    have hshift := fun {z₀ : ℂ} (hz₀ : z₀ ≠ 0) h0 m ↦
      tendsto_mul_zero_of_fe_shift (P := P) (F_raw := fun w ↦ V_nine w q) (p := q ^ 6)
        (C := -1) (n := 5) hq6ne (neg_ne_zero.mpr one_ne_zero) hP_disc
        (fun w hw _ _ ↦ by simpa only [neg_one_mul] using
          (nine_theta_functional_equations hq0 hq1 hw).2.2.2.1) hz₀ h0 m
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hk_eq : w₀ = (q ^ 6) ^ (k / 3) * ω := by
        rw [hw₀_eq]; congr 1
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul,
          Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      rw [hk_eq]; exact hshift hωne (nine_theta_res_omega hq0 hq1 hω5) (k / 3)
    · have hq_eq : (q ^ 2) ^ k = (q ^ 6) ^ (k / 3) * q ^ 2 := by
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hqne,
          Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      have hk_eq : w₀ = (q ^ 6) ^ (k / 3) * (ω * q ^ 2) := by rw [hw₀_eq, hq_eq]; ring
      rw [hk_eq]
      exact hshift (mul_ne_zero hωne (pow_ne_zero 2 hqne)) (nine_theta_res_omega_q2 hq0 hq1 hω5) (k / 3)
    · have hq_eq : (q ^ 2) ^ k = (q ^ 6) ^ (k / 3 + 1) * (q ^ 2)⁻¹ := by
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_neg,
          ← zpow_add₀ hqne, Nat.cast_ofNat, Nat.cast_ofNat]; congr 1; omega
      have hk_eq : w₀ = (q ^ 6) ^ (k / 3 + 1) * (ω * (q ^ 2)⁻¹) := by rw [hw₀_eq, hq_eq]; ring
      rw [hk_eq]
      exact hshift (mul_ne_zero hωne (inv_ne_zero (pow_ne_zero 2 hqne))) (hres_omega_q2i ω hω5) (k / 3 + 1)
  obtain ⟨F, hF_diff, hF_eq⟩ := removable_extension_of_poles
    (fun z₀ _ hz₀ ↦ hP_disc z₀ hz₀) hP_closed hV_diff_raw hres_all
  have hF_shift : ∀ w : ℂ, w ≠ 0 → F (q ^ 6 * w) = -w ^ (-5 : ℤ) * F w := by
    have h := fe_shift_of_dense (P := P) (F := F) (F_raw := fun w ↦ V_nine w q) (p := q ^ 6)
      (C := -1) (n := 5) hq6ne hP_disc hF_diff hF_eq
      (fun w hw _ _ ↦ by simpa only [neg_one_mul] using
        (nine_theta_functional_equations hq0 hq1 hw).2.2.2.1)
    simpa only [neg_one_mul] using h
  have hF_inv : ∀ w : ℂ, w ≠ 0 → F w⁻¹ = w ^ (-5 : ℤ) * F w := by
    have h := fe_inv_of_dense (P := P) (F := F) (F_raw := fun w ↦ V_nine w q) (C := 1) (n := 5)
      hP_disc hF_diff hF_eq
      (fun w hw _ _ ↦ by simpa only [one_mul] using
        (nine_theta_functional_equations hq0 hq1 hw).2.2.2.2.1)
    simpa only [one_mul] using h
  have hF_ref : ∀ w : ℂ, w ≠ 0 → F (q ^ 6 / w) = -F w := fun w hw ↦ by
    rw [div_eq_mul_inv, hF_shift w⁻¹ (inv_ne_zero hw), hF_inv w hw, inv_zpow, zpow_neg, zpow_ofNat,
      inv_inv]
    field_simp [hw]
  exact ⟨F, hF_diff, fun z hz hnot ↦ hF_eq z hz (fun ⟨k, hk⟩ ↦ hnot k hk), hF_shift, hF_inv, hF_ref⟩

/-! ### Row 10.6.5: Vanishing of `V` at `-q` and `-q²` (`p9:lem:nine-values`) -/

private lemma neg_zpow_ne_qpow {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ) {m : ℕ}
    (hm : 1 ≤ m) (k : ℤ) : -q ^ a ≠ (q ^ m) ^ k := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  intro h
  have hn : ‖q‖ ^ a = ‖q‖ ^ ((m : ℤ) * k) := by
    have h1 := congrArg norm h
    rwa [norm_neg, norm_zpow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ m, ← zpow_mul] at h1
  have hab : a = (m : ℤ) * k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hlt]
    · linarith [(zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hgt]
  subst hab
  rw [← zpow_natCast q m, ← zpow_mul] at h
  have h2 : (2 : ℂ) * q ^ ((m : ℤ) * k) = 0 := by linear_combination -h
  exact mul_ne_zero (by norm_num) (zpow_ne_zero _ hqne) h2

private lemma Jbar_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Jbar a m q ≠ 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  intro h0
  obtain ⟨k, hk⟩ := ((j_zeros hqm0 hqm1).2.1 (neg_ne_zero.mpr (zpow_ne_zero a hqne))).mp h0
  exact neg_zpow_ne_qpow hq0 hq1 a hm k hk

private lemma J_ne_zero_of_pos_lt {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {a : ℤ} {m : ℕ}
    (ha : 1 ≤ a) (ham : a < m) : J a m q ≠ 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqm0 : 0 < ‖q ^ m‖ := by rw [norm_pow]; exact pow_pos hq0 m
  have hqm1 : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  intro h0
  obtain ⟨k, hk⟩ := ((j_zeros hqm0 hqm1).2.1 (zpow_ne_zero a hqne)).mp h0
  have hk' : q ^ a = q ^ ((m : ℤ) * k) := by rw [hk, ← zpow_natCast q m, ← zpow_mul]
  have heq := zpow_injective_of_norm_lt_one hq0 hq1 hk'
  have : a % (m : ℤ) = 0 := by rw [heq]; exact Int.mul_emod_right _ _
  have : a % (m : ℤ) = a := Int.emod_eq_of_lt (by omega) (by omega)
  omega

private lemma nine_theta_H_cancel {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (k : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    H_nine (5 - r) (-q ^ k) q = -H_nine r (-q ^ k) q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hr0 : r ≠ 0 := by omega
  have h5r0 : 5 - r ≠ 0 := by omega
  simp only [H_nine, hr0, h5r0, ↓reduceIte, A]
  have hq10 : q ^ (2 * r) * q ^ (2 * (5 - r)) = q ^ 10 := by rw [← pow_add]; congr 1; omega
  have hJsym : j (q ^ (2 * (5 - r))) (q ^ 10) = j (q ^ (2 * r)) (q ^ 10) := by
    have hdiv : q ^ 10 / q ^ (2 * r) = q ^ (2 * (5 - r)) := by rw [← hq10]; field_simp [hqne]
    rw [← hdiv, j_symm hq100 (pow_ne_zero _ hqne)]
  have hpow5 : (-q ^ k) ^ 5 = -q ^ (5 * k) := by
    rw [show -q ^ k = (-1 : ℂ) * q ^ k by ring, mul_pow, ← pow_mul, mul_comm k 5]; norm_num
  have hnum_j : j (q ^ (2 * (5 - r)) * (-q ^ k) ^ 5) (q ^ 10) =
      q ^ ((2 * (r : ℤ) - 5) * (k : ℤ)) * j (q ^ (2 * r) * (-q ^ k) ^ 5) (q ^ 10) := by
    rw [hpow5]
    have hL : q ^ (2 * (5 - r)) * -q ^ (5 * k) = -q ^ (2 * (5 - r) + 5 * k) := by
      rw [mul_neg, ← pow_add]
    have hR : q ^ (2 * r) * -q ^ (5 * k) = -q ^ (2 * r + 5 * k) := by
      rw [mul_neg, ← pow_add]
    rw [hL, hR]
    have hsym_arg : q ^ 10 / -q ^ (2 * (5 - r) + 5 * k) =
        (q ^ 10) ^ (-(k : ℤ)) * -q ^ (2 * r + 5 * k) := by
      rw [div_neg, ← zpow_natCast q 10, ← zpow_natCast q (2 * (5 - r) + 5 * k),
        ← zpow_sub₀ hqne, ← zpow_mul, mul_neg, ← zpow_natCast q (2 * r + 5 * k),
        ← zpow_add₀ hqne]
      congr 2; omega
    rw [← j_symm hq100 (neg_ne_zero.mpr (pow_ne_zero _ hqne)), hsym_arg,
      j_shift_zpow hq100 hq101 (neg_ne_zero.mpr (pow_ne_zero _ hqne)) (-(k : ℤ))]
    congr 1
    rw [neg_neg, zpow_natCast, show (-q ^ (2 * r + 5 * k)) = (-1 : ℂ) * q ^ (2 * r + 5 * k) by ring,
      mul_pow, ← pow_mul, ← zpow_natCast q 10, ← zpow_mul, ← zpow_natCast q ((2 * r + 5 * k) * k),
      ← zpow_natCast (-1 : ℂ) k, Nat.cast_ofNat]
    have hsign : (-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    have hqexp : (10 : ℤ) * -(-(k : ℤ) * (-(k : ℤ) - 1) / 2) + (((2 * r + 5 * k) * k : ℕ) : ℤ) =
        (2 * (r : ℤ) - 5) * (k : ℤ) := by
      have hdvd : (2 : ℤ) ∣ (-(k : ℤ)) * (-(k : ℤ) - 1) := by
        rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(-t) * (-(t + t) - 1), by rw [ht]; ring⟩
        · exact ⟨(-(2 * t + 1)) * (-t - 1), by rw [ht]; ring⟩
      have h2 := Int.mul_ediv_cancel' hdvd
      push_cast; linarith
    calc (-1 : ℂ) ^ (-(k : ℤ)) * q ^ ((10 : ℤ) * -(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) *
            ((-1 : ℂ) ^ (k : ℤ) * q ^ (((2 * r + 5 * k) * k : ℕ) : ℤ))
        = ((-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ (k : ℤ)) *
            (q ^ ((10 : ℤ) * -(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) *
              q ^ (((2 * r + 5 * k) * k : ℕ) : ℤ)) := by ring
      _ = 1 * q ^ ((2 * (r : ℤ) - 5) * (k : ℤ)) := by rw [hsign, ← zpow_add₀ hqne, hqexp]
      _ = q ^ ((2 * (r : ℤ) - 5) * (k : ℤ)) := one_mul _
  have hzfac : (-q ^ k) ^ (5 - r) * q ^ ((2 * (r : ℤ) - 5) * (k : ℤ)) = -(-q ^ k) ^ r := by
    have h1 : (-1 : ℂ) ^ (5 - r) = -((-1 : ℂ) ^ r) := by
      have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    rw [show -q ^ k = (-1 : ℂ) * q ^ k by ring, mul_pow, mul_pow, h1, ← pow_mul, ← pow_mul,
      ← zpow_natCast q (k * (5 - r)), ← zpow_natCast q (k * r), mul_assoc, ← zpow_add₀ hqne]
    congr 2; push_cast; rw [Nat.cast_sub (by omega : r ≤ 5)]; push_cast; ring
  rw [hJsym, hnum_j]
  calc -2 * q ^ 3 * (-q ^ k) ^ (5 - r) *
          (Jprod 1 (q ^ 10) ^ 2 * (q ^ ((2 * (r : ℤ) - 5) * (k : ℤ)) *
            j (q ^ (2 * r) * (-q ^ k) ^ 5) (q ^ 10)) * j ((-q ^ k) ^ 5) ((q ^ 10) ^ 3) /
            (j (q ^ (2 * r)) (q ^ 10) * j ((-q ^ k) ^ 5) (q ^ 10)))
      = -2 * q ^ 3 * ((-q ^ k) ^ (5 - r) * q ^ ((2 * (r : ℤ) - 5) * (k : ℤ))) *
          (Jprod 1 (q ^ 10) ^ 2 * j (q ^ (2 * r) * (-q ^ k) ^ 5) (q ^ 10) *
            j ((-q ^ k) ^ 5) ((q ^ 10) ^ 3) /
            (j (q ^ (2 * r)) (q ^ 10) * j ((-q ^ k) ^ 5) (q ^ 10))) := by ring
    _ = -(-2 * q ^ 3 * (-q ^ k) ^ r *
          (Jprod 1 (q ^ 10) ^ 2 * j (q ^ (2 * r) * (-q ^ k) ^ 5) (q ^ 10) *
            j ((-q ^ k) ^ 5) ((q ^ 10) ^ 3) /
            (j (q ^ (2 * r)) (q ^ 10) * j ((-q ^ k) ^ 5) (q ^ 10)))) := by rw [hzfac]; ring

private lemma nine_theta_val_neg_q {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    V_nine (-q) q = 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ10_30 : j (q ^ 10) (q ^ 30) = Jprod 10 q := by
    have h := (J_rules hq0 hq1 (m := 10) (by omega)).1
    simpa only [J, zpow_natCast, show (3 * 10 : ℕ) = 30 by rfl] using h.symm
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hP := product_identities hq0 hq1
  have hJ1_q10 : Jprod 1 (q ^ 10) = Jprod 10 q := by simp [Jprod]
  have hq10_3 : (q ^ 10) ^ 3 = q ^ 30 := by ring
  have hB0 : B (-q) q = 0 := by
    have hjq : j q q = 0 := ((j_zeros hq0 hq1).2.1 hqne).mpr ⟨1, by simp⟩
    simp [B, hjq]
  have hH14 : H_nine 4 (-q) q = -H_nine 1 (-q) q := by
    simpa only [pow_one] using nine_theta_H_cancel hq0 hq1 1 (r := 1) le_rfl (by omega)
  have hH23 : H_nine 3 (-q) q = -H_nine 2 (-q) q := by
    simpa only [pow_one] using nine_theta_H_cancel hq0 hq1 1 (r := 2) (by omega) le_rfl
  have hH0 : H_nine 0 (-q) q = 2 * q ^ 3 * Jprod 10 q ^ 3 / Jbar 5 10 q := by
    simp only [H_nine, ↓reduceIte, Jbar, zpow_ofNat,
      show (-q) ^ 10 = q ^ 10 by ring, show (-q) ^ 5 = -q ^ 5 by ring, hJ10_30]
    ring
  have hT14 : T_nine 1 (-q) q + T_nine 4 (-q) q = -q * (Jprod 10 q * J 4 10 q / Jbar 3 10 q) := by
    have hcub := cubic_identity hq100 hq101 (x := -q ^ 3) (neg_ne_zero.mpr (pow_ne_zero 3 hqne))
      (fun k ↦ neg_zpow_ne_qpow hq0 hq1 3 (by omega) k)
    have hsym11 : j (-q ^ 11) (q ^ 30) = j (-q ^ 19) (q ^ 30) := by
      have hdiv : q ^ 30 / (-q ^ 11) = -q ^ 19 := by field_simp [hqne]
      rw [← j_symm hq300 (neg_ne_zero.mpr (pow_ne_zero 11 hqne)), hdiv]
    have hsym6 : j (q ^ 6) (q ^ 10) = J 4 10 q := by
      have hdiv : q ^ 10 / q ^ 6 = q ^ 4 := by field_simp [hqne]
      rw [← j_symm hq100 (pow_ne_zero 6 hqne), hdiv]; simp [J]
    simp only [hq10_3, hJ1_q10, show q ^ 10 * (-q ^ 3) ^ 3 = -q ^ 19 by ring,
      show (q ^ 10) ^ 2 * (-q ^ 3) ^ 3 = -q ^ 29 by ring,
      show (-q ^ 3) ^ 2 = q ^ 6 by ring, hsym6] at hcub
    have hJbar3 : j (-q ^ 3) (q ^ 10) = Jbar 3 10 q := by simp [Jbar]
    rw [hJbar3] at hcub
    simp only [T_nine, show q ^ (6 * 1) * (-q) ^ 5 = -q ^ 11 by ring,
      show q ^ (6 * 4) * (-q) ^ 5 = -q ^ 29 by ring, hsym11]
    linear_combination -q * hcub
  have hT23 : T_nine 2 (-q) q + T_nine 3 (-q) q = q ^ 2 * (Jprod 10 q * J 2 10 q / Jbar 1 10 q) := by
    have hcub := cubic_identity hq100 hq101 (x := -q) (neg_ne_zero.mpr hqne)
      (fun k ↦ by simpa only [zpow_one] using neg_zpow_ne_qpow hq0 hq1 1 (by omega) k)
    have hsym17 : j (-q ^ 17) (q ^ 30) = j (-q ^ 13) (q ^ 30) := by
      have hdiv : q ^ 30 / (-q ^ 17) = -q ^ 13 := by field_simp [hqne]
      rw [← j_symm hq300 (neg_ne_zero.mpr (pow_ne_zero 17 hqne)), hdiv]
    simp only [hq10_3, hJ1_q10, show q ^ 10 * (-q) ^ 3 = -q ^ 13 by ring,
      show (q ^ 10) ^ 2 * (-q) ^ 3 = -q ^ 23 by ring,
      show (-q) ^ 2 = q ^ 2 by ring] at hcub
    have hJ2 : j (q ^ 2) (q ^ 10) = J 2 10 q := by simp [J]
    have hJbar1 : j (-q) (q ^ 10) = Jbar 1 10 q := by simp [Jbar]
    rw [hJ2, hJbar1] at hcub
    simp only [T_nine, show q ^ (6 * 2) * (-q) ^ 5 = -q ^ 17 by ring,
      show q ^ (6 * 3) * (-q) ^ 5 = -q ^ 23 by ring, hsym17]
    linear_combination q ^ 2 * hcub
  have hdiff : Jbar 1 10 q * J 3 10 q - J 1 10 q * Jbar 3 10 q =
      2 * q * J 2 20 q * J 14 20 q := by
    have hd := theta_difference hq100 hq101 hqne (pow_ne_zero 3 hqne)
    have hdiv : q ^ 3 / q = q ^ 2 := by field_simp [hqne]
    rw [hdiv, show (q ^ 10) ^ 2 = q ^ 20 by ring, show q ^ 10 * q * q ^ 3 = q ^ 14 by ring] at hd
    simp only [J, Jbar, zpow_ofNat, pow_one]
    exact hd
  have hJbar1_ne : Jbar 1 10 q ≠ 0 := Jbar_ne_zero hq0 hq1 1 (by omega)
  have hJbar3_ne : Jbar 3 10 q ≠ 0 := Jbar_ne_zero hq0 hq1 3 (by omega)
  have hJbar5_ne : Jbar 5 10 q ≠ 0 := Jbar_ne_zero hq0 hq1 5 (by omega)
  simp only [V_nine, G_nine, c1, c2, hsum5, hB0, hH14, hH23, hH0, hT14, hT23]
  have halg : ∀ (J1 J10 J510 J25 J15 J410 J210 J310 J110 Jb1 Jb3 Jb5 J220 J1420 Wv : ℂ),
      J1 ≠ 0 → Jb1 ≠ 0 → Jb3 ≠ 0 → Jb5 ≠ 0 →
      J25 * J410 = Wv * J310 → J15 * J210 = Wv * J110 →
      Jb1 * J310 - J110 * Jb3 = 2 * q * J220 * J1420 →
      J510 * Wv * J220 * J1420 * Jb5 = J1 * J10 ^ 2 * Jb1 * Jb3 →
      0 - (q * J510 * J25 / J1 * (-q * (J10 * J410 / Jb3)) +
          J510 * J15 / J1 * (q ^ 2 * (J10 * J210 / Jb1))) -
        (2 * q ^ 3 * J10 ^ 3 / Jb5 + H_nine 1 (-q) q + H_nine 2 (-q) q +
          -H_nine 2 (-q) q + -H_nine 1 (-q) q) = 0 := by
    intro J1 J10 J510 J25 J15 J410 J210 J310 J110 Jb1 Jb3 Jb5 J220 J1420 Wv
      h1 h2 h3 h4 hp1a hp1b hdf hp3
    field_simp [h1, h2, h3, h4]
    linear_combination q ^ 2 * J10 * J510 * Jb1 * Jb5 * hp1a -
      q ^ 2 * J10 * J510 * Jb3 * Jb5 * hp1b +
      q ^ 2 * J10 * J510 * Wv * Jb5 * hdf + 2 * q ^ 3 * J10 * hp3
  exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ1_ne hJbar1_ne hJbar3_ne hJbar5_ne
    hP.1.1 hP.1.2 hdiff hP.2.2.1

private lemma nine_theta_val_neg_q2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    V_nine (-q ^ 2) q = 0 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq50 : 0 < ‖q ^ 5‖ := by rw [norm_pow]; exact pow_pos hq0 5
  have hq51 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq100 : 0 < ‖q ^ 10‖ := by rw [norm_pow]; exact pow_pos hq0 10
  have hq101 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq300 : 0 < ‖q ^ 30‖ := by rw [norm_pow]; exact pow_pos hq0 30
  have hq301 : ‖q ^ 30‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hJ10_ne : Jprod 10 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 10 (by omega)
  have hJ20_ne : Jprod 20 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 20 (by omega)
  have hJ10_30 : j (q ^ 10) (q ^ 30) = Jprod 10 q := by
    have h := (J_rules hq0 hq1 (m := 10) (by omega)).1
    simpa only [J, zpow_natCast, show (3 * 10 : ℕ) = 30 by rfl] using h.symm
  have hJ20_30 : j (q ^ 20) (q ^ 30) = Jprod 10 q := by
    have hdiv : q ^ 30 / q ^ 10 = q ^ 20 := by field_simp [hqne]
    rw [← hdiv, j_symm hq300 (pow_ne_zero 10 hqne), hJ10_30]
  have hsum5 : ∀ w : ℂ, ∑ r ∈ Finset.range 5, H_nine r w q =
      H_nine 0 w q + H_nine 1 w q + H_nine 2 w q + H_nine 3 w q + H_nine 4 w q := fun w ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hP := product_identities hq0 hq1
  have hJ1_q10 : Jprod 1 (q ^ 10) = Jprod 10 q := by simp [Jprod]
  have hq10_3 : (q ^ 10) ^ 3 = q ^ 30 := by ring
  have hB0 : B (-q ^ 2) q = 0 := by
    have hjq : j (q ^ 2) q = 0 := ((j_zeros hq0 hq1).2.1 (pow_ne_zero 2 hqne)).mpr ⟨2, by simp⟩
    simp [B, hjq]
  have hH14 : H_nine 4 (-q ^ 2) q = -H_nine 1 (-q ^ 2) q :=
    nine_theta_H_cancel hq0 hq1 2 (r := 1) le_rfl (by omega)
  have hH23 : H_nine 3 (-q ^ 2) q = -H_nine 2 (-q ^ 2) q :=
    nine_theta_H_cancel hq0 hq1 2 (r := 2) (by omega) le_rfl
  have hH0 : H_nine 0 (-q ^ 2) q = q ^ 3 * Jprod 10 q ^ 4 / Jprod 20 q ^ 2 := by
    have hjm10 : j (-q ^ 10) (q ^ 10) = 2 * Jprod 20 q ^ 2 / Jprod 10 q := by
      have hdiv : q ^ 10 / (-q ^ 10) = -1 := by field_simp [hqne]
      rw [← j_symm hq100 (neg_ne_zero.mpr (pow_ne_zero 10 hqne)), hdiv, j_neg_one hq100 hq101]
      simp only [Jprod, show (q ^ 10) ^ 2 = q ^ 20 by ring, pow_one]
    simp only [H_nine, ↓reduceIte, show (-q ^ 2) ^ 10 = q ^ 20 by ring,
      show (-q ^ 2) ^ 5 = -q ^ 10 by ring, hJ20_30, hjm10]
    field_simp [hJ10_ne, hJ20_ne]
  have hT14 : T_nine 1 (-q ^ 2) q + T_nine 4 (-q ^ 2) q =
      -q ^ 2 * (Jprod 10 q * J 4 10 q / Jbar 2 10 q) := by
    have hcub := cubic_identity hq100 hq101 (x := -q ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
      (fun k ↦ neg_zpow_ne_qpow hq0 hq1 2 (by omega) k)
    have hj34 : j (-q ^ 34) (q ^ 30) = (q ^ 4)⁻¹ * j (-q ^ 26) (q ^ 30) := by
      have hdiv : q ^ 30 / (-q ^ 4) = -q ^ 26 := by field_simp [hqne]
      have hsym : j (-q ^ 4) (q ^ 30) = j (-q ^ 26) (q ^ 30) := by
        rw [← j_symm hq300 (neg_ne_zero.mpr (pow_ne_zero 4 hqne)), hdiv]
      rw [show -q ^ 34 = q ^ 30 * (-q ^ 4) by ring,
        j_mul_q hq300 hq301 (neg_ne_zero.mpr (pow_ne_zero 4 hqne)), inv_neg, neg_neg, hsym]
    simp only [hq10_3, hJ1_q10, show q ^ 10 * (-q ^ 2) ^ 3 = -q ^ 16 by ring,
      show (q ^ 10) ^ 2 * (-q ^ 2) ^ 3 = -q ^ 26 by ring,
      show (-q ^ 2) ^ 2 = q ^ 4 by ring] at hcub
    have hJ4 : j (q ^ 4) (q ^ 10) = J 4 10 q := by simp [J]
    have hJbar2 : j (-q ^ 2) (q ^ 10) = Jbar 2 10 q := by simp [Jbar]
    rw [hJ4, hJbar2] at hcub
    simp only [T_nine, show q ^ (6 * 1) * (-q ^ 2) ^ 5 = -q ^ 16 by ring,
      show q ^ (6 * 4) * (-q ^ 2) ^ 5 = -q ^ 34 by ring, hj34]
    have hq84 : (-q ^ 2) ^ 4 * (q ^ 4)⁻¹ = q ^ 4 := by field_simp [hqne]
    rw [← mul_assoc, hq84]
    linear_combination -q ^ 2 * hcub
  have hT23 : T_nine 2 (-q ^ 2) q + T_nine 3 (-q ^ 2) q =
      q ^ 4 * (Jprod 10 q * J 2 10 q / Jbar 4 10 q) := by
    have hcub := cubic_identity hq100 hq101 (x := -q ^ 4) (neg_ne_zero.mpr (pow_ne_zero 4 hqne))
      (fun k ↦ neg_zpow_ne_qpow hq0 hq1 4 (by omega) k)
    have hj32 : j (-q ^ 32) (q ^ 30) = (q ^ 2)⁻¹ * j (-q ^ 28) (q ^ 30) := by
      have hdiv : q ^ 30 / (-q ^ 2) = -q ^ 28 := by field_simp [hqne]
      have hsym : j (-q ^ 2) (q ^ 30) = j (-q ^ 28) (q ^ 30) := by
        rw [← j_symm hq300 (neg_ne_zero.mpr (pow_ne_zero 2 hqne)), hdiv]
      rw [show -q ^ 32 = q ^ 30 * (-q ^ 2) by ring,
        j_mul_q hq300 hq301 (neg_ne_zero.mpr (pow_ne_zero 2 hqne)), inv_neg, neg_neg, hsym]
    have hsym8 : j (q ^ 8) (q ^ 10) = J 2 10 q := by
      have hdiv : q ^ 10 / q ^ 8 = q ^ 2 := by field_simp [hqne]
      rw [← j_symm hq100 (pow_ne_zero 8 hqne), hdiv]; simp [J]
    simp only [hq10_3, hJ1_q10, show q ^ 10 * (-q ^ 4) ^ 3 = -q ^ 22 by ring,
      show (q ^ 10) ^ 2 * (-q ^ 4) ^ 3 = -q ^ 32 by ring,
      show (-q ^ 4) ^ 2 = q ^ 8 by ring, hj32, hsym8] at hcub
    have hJbar4 : j (-q ^ 4) (q ^ 10) = Jbar 4 10 q := by simp [Jbar]
    rw [hJbar4] at hcub
    have hq42 : -q ^ 4 * ((q ^ 2)⁻¹ * j (-q ^ 28) (q ^ 30)) = -q ^ 2 * j (-q ^ 28) (q ^ 30) := by
      field_simp [hqne]
    rw [hq42] at hcub
    simp only [T_nine, show q ^ (6 * 2) * (-q ^ 2) ^ 5 = -q ^ 22 by ring,
      show q ^ (6 * 3) * (-q ^ 2) ^ 5 = -q ^ 28 by ring]
    linear_combination q ^ 4 * hcub
  have htwo : J 3 10 q * Jbar 4 10 q - q * J 1 10 q * Jbar 2 10 q =
      J 1 10 q * J 3 10 q * Jbar 2 10 q * Jbar 4 10 q / J 5 20 q ^ 2 := by
    have hmq50 : 0 < ‖-q ^ 5‖ := by rw [norm_neg]; exact hq50
    have hmq51 : ‖-q ^ 5‖ < 1 := by rw [norm_neg]; exact hq51
    have hp2s := product_to_sum hmq50 hmq51 hqne (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
    have hq5sq : (-q ^ 5) ^ 2 = q ^ 10 := by ring
    have harg1 : -(-q ^ 5) * q⁻¹ * -q ^ 2 = -q ^ 6 := by field_simp [hqne]
    have harg2 : -q⁻¹ * -q ^ 2 = q := by field_simp [hqne]
    have hsym6 : j (-q ^ 6) (q ^ 10) = Jbar 4 10 q := by
      have hdiv : q ^ 10 / (-q ^ 6) = -q ^ 4 := by field_simp [hqne]
      rw [← j_symm hq100 (neg_ne_zero.mpr (pow_ne_zero 6 hqne)), hdiv]; simp [Jbar]
    have hsym8 : j (-q ^ 8) (q ^ 10) = Jbar 2 10 q := by
      have hdiv : q ^ 10 / (-q ^ 8) = -q ^ 2 := by field_simp [hqne]
      rw [← j_symm hq100 (neg_ne_zero.mpr (pow_ne_zero 8 hqne)), hdiv]; simp [Jbar]
    rw [hq5sq, show -q * -q ^ 2 = q ^ 3 by ring, harg1,
      show -(-q ^ 5) * q * -q ^ 2 = -q ^ 8 by ring, harg2, hsym6, hsym8] at hp2s
    have hjb1 := (j_base_neg_q hq50 hq51).1 hqne
    have hjb2 := (j_base_neg_q hq50 hq51).1 (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
    have hJ14q5 : J 1 4 (q ^ 5) = J 5 20 q := by
      simp only [J, zpow_ofNat, pow_one, show (q ^ 5) ^ 4 = q ^ 20 by ring]
    have hsym7 : j (q ^ 7) (q ^ 10) = J 3 10 q := by
      have hdiv : q ^ 10 / q ^ 7 = q ^ 3 := by field_simp [hqne]
      rw [← j_symm hq100 (pow_ne_zero 7 hqne), hdiv]; simp [J]
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, hJ14q5, show -q ^ 5 * q = -q ^ 6 by ring, hsym6] at hjb1
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, hJ14q5, show -q ^ 5 * -q ^ 2 = q ^ 7 by ring, hsym7] at hjb2
    rw [hjb1, hjb2] at hp2s
    have hJ1 : j q (q ^ 10) = J 1 10 q := by simp [J]
    have hJ3 : j (q ^ 3) (q ^ 10) = J 3 10 q := by simp [J]
    have hJb2 : j (-q ^ 2) (q ^ 10) = Jbar 2 10 q := by simp [Jbar]
    rw [hJ1, hJ3, hJb2] at hp2s
    linear_combination -hp2s
  have hJbar2_ne : Jbar 2 10 q ≠ 0 := Jbar_ne_zero hq0 hq1 2 (by omega)
  have hJbar4_ne : Jbar 4 10 q ≠ 0 := Jbar_ne_zero hq0 hq1 4 (by omega)
  have hJ520_ne : J 5 20 q ≠ 0 := J_ne_zero_of_pos_lt hq0 hq1 (by omega) (by omega)
  simp only [V_nine, G_nine, c1, c2, hsum5, hB0, hH14, hH23, hH0, hT14, hT23]
  have halg : ∀ (J1 J10 J20 J510 J25 J15 J410 J210 J310 J110 Jb2 Jb4 J520 Wv : ℂ),
      J1 ≠ 0 → J20 ≠ 0 → Jb2 ≠ 0 → Jb4 ≠ 0 → J520 ≠ 0 →
      J25 * J410 = Wv * J310 → J15 * J210 = Wv * J110 →
      J310 * Jb4 - q * J110 * Jb2 = J110 * J310 * Jb2 * Jb4 / J520 ^ 2 →
      Wv * J110 * J310 * J510 * J20 ^ 2 = J1 * J10 ^ 3 * J520 ^ 2 →
      0 - (q * J510 * J25 / J1 * (-q ^ 2 * (J10 * J410 / Jb2)) +
          J510 * J15 / J1 * (q ^ 4 * (J10 * J210 / Jb4))) -
        (q ^ 3 * J10 ^ 4 / J20 ^ 2 + H_nine 1 (-q ^ 2) q + H_nine 2 (-q ^ 2) q +
          -H_nine 2 (-q ^ 2) q + -H_nine 1 (-q ^ 2) q) = 0 := by
    intro J1 J10 J20 J510 J25 J15 J410 J210 J310 J110 Jb2 Jb4 J520 Wv
      h1 h2 h3 h4 h5 hp1a hp1b htw hp4
    have htw' : (J310 * Jb4 - q * J110 * Jb2) * J520 ^ 2 = J110 * J310 * Jb2 * Jb4 := by
      rw [htw]; field_simp [h5]
    field_simp [h1, h2, h3, h4]
    apply mul_right_cancel₀ (pow_ne_zero 2 h5)
    rw [zero_mul]
    linear_combination q ^ 3 * J10 * J510 * J20 ^ 2 * Jb4 * J520 ^ 2 * hp1a -
      q ^ 4 * J10 * J510 * J20 ^ 2 * Jb2 * J520 ^ 2 * hp1b +
      q ^ 3 * J10 * J510 * J20 ^ 2 * Wv * htw' + q ^ 3 * J10 * Jb2 * Jb4 * hp4
  exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ1_ne hJ20_ne hJbar2_ne hJbar4_ne hJ520_ne
    hP.1.1 hP.1.2 htwo hP.2.2.2

/-- **Lemma 10.6.5** (`p9:lem:nine-values`). For `0 < ‖q‖ < 1`, `V(-q, q) = 0` and
`V(-q², q) = 0`. -/
theorem nine_theta_values {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    V_nine (-q) q = 0 ∧ V_nine (-q ^ 2) q = 0 :=
  ⟨nine_theta_val_neg_q hq0 hq1, nine_theta_val_neg_q2 hq0 hq1⟩

/-! ### Row 10.6.2: Nine-theta decomposition of `B` (`p9:thm:nine-theta`, Hickerson Thm. 4.0) -/

/-- **Theorem 10.6.2** (`p9:thm:nine-theta`, Hickerson Thm. 4.0).
For `0 < ‖q‖ < 1` and `z ∈ ℂˣ` with `z⁵ ∉ (q¹⁰)^ℤ`,
`B(z, q) = G(z, q) + ∑_{r=0}^4 H_r(z, q)`. -/
theorem nine_theta_decomposition {q z : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) (hznot : ∀ k : ℤ, z ^ 5 ≠ (q ^ 10) ^ k) :
    B z q = G_nine z q + ∑ r ∈ Finset.range 5, H_nine r z q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq60 : 0 < ‖q ^ 6‖ := by rw [norm_pow]; exact pow_pos hq0 6
  have hq61 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨F, hF_diff, hF_eq, hF_shift, _, hF_ref⟩ := nine_theta_removable hq0 hq1
  have hF_shift' : ∀ w : ℂ, w ≠ 0 → F (q ^ 6 * w) = (-1 : ℂ) * w ^ (-(5 : ℕ) : ℤ) * F w := by
    intro w hw; simpa only [neg_one_mul, Nat.cast_ofNat] using hF_shift w hw
  have hvals := nine_theta_values hq0 hq1
  have hF_mq : F (-q) = 0 := by
    rw [hF_eq (-q) (neg_ne_zero.mpr hqne) (fun k ↦ by
      rw [show (-q) ^ 5 = -q ^ (5 : ℤ) by rw [zpow_ofNat]; ring]
      exact neg_zpow_ne_qpow hq0 hq1 5 (by omega) k), hvals.1]
  have hF_mq2 : F (-q ^ 2) = 0 := by
    rw [hF_eq (-q ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hqne)) (fun k ↦ by
      rw [show (-q ^ 2) ^ 5 = -q ^ (10 : ℤ) by rw [zpow_ofNat]; ring]
      exact neg_zpow_ne_qpow hq0 hq1 10 (by omega) k), hvals.2]
  have hF_q3 : F (q ^ 3) = 0 := by
    have h := hF_ref (q ^ 3) (pow_ne_zero 3 hqne)
    rw [show q ^ 6 / q ^ 3 = q ^ 3 by field_simp [hqne]] at h
    linear_combination (1 / 2 : ℂ) * h
  have hF_mq3 : F (-q ^ 3) = 0 := by
    have h := hF_ref (-q ^ 3) (neg_ne_zero.mpr (pow_ne_zero 3 hqne))
    rw [show q ^ 6 / (-q ^ 3) = -q ^ 3 by field_simp [hqne]] at h
    linear_combination (1 / 2 : ℂ) * h
  have hF_mq4 : F (-q ^ 4) = 0 := by
    have h := hF_ref (-q ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 hqne))
    rw [show q ^ 6 / (-q ^ 2) = -q ^ 4 by field_simp [hqne]] at h
    rw [h, hF_mq2, neg_zero]
  have hF_mq5 : F (-q ^ 5) = 0 := by
    have h := hF_ref (-q) (neg_ne_zero.mpr hqne)
    rw [show q ^ 6 / (-q) = -q ^ 5 by field_simp [hqne]] at h
    rw [h, hF_mq, neg_zero]
  -- Pairwise distinctness of the 6 zeros `{-q, -q^2, q^3, -q^3, -q^4, -q^5}`
  have hpow_lt : ∀ {a b : ℕ}, a < b → ‖q‖ ^ b < ‖q‖ ^ a := fun {a b} hab ↦
    pow_lt_pow_right_of_lt_one₀ hq0 hq1 hab
  have hne_norm : ∀ {u v : ℂ}, ‖u‖ ≠ ‖v‖ → u ≠ v := fun h heq ↦ h (congrArg norm heq)
  have hq3_ne_mq3 : q ^ 3 ≠ -q ^ 3 := fun h ↦
    mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero 3 hqne) (by linear_combination h)
  set S : Finset ℂ := {-q, -q ^ 2, q ^ 3, -q ^ 3, -q ^ 4, -q ^ 5}
  have hScard : 5 < S.card := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp only [Finset.mem_singleton]
      exact hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 4 < 5)).ne')
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 3 < 4)).ne'),
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 3 < 5)).ne')⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hq3_ne_mq3,
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 3 < 4)).ne'),
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 3 < 5)).ne')⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 2 < 3)).ne'),
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 2 < 3)).ne'),
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 2 < 4)).ne'),
        hne_norm (by simp only [norm_neg, norm_pow]; exact (hpow_lt (by omega : 2 < 5)).ne')⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_norm (by simp only [norm_neg, norm_pow]; exact ne_of_gt (by simpa only [pow_one] using hpow_lt (by omega : 1 < 2))),
        hne_norm (by simp only [norm_neg, norm_pow]; exact ne_of_gt (by simpa only [pow_one] using hpow_lt (by omega : 1 < 3))),
        hne_norm (by simp only [norm_neg, norm_pow]; exact ne_of_gt (by simpa only [pow_one] using hpow_lt (by omega : 1 < 3))),
        hne_norm (by simp only [norm_neg, norm_pow]; exact ne_of_gt (by simpa only [pow_one] using hpow_lt (by omega : 1 < 4))),
        hne_norm (by simp only [norm_neg, norm_pow]; exact ne_of_gt (by simpa only [pow_one] using hpow_lt (by omega : 1 < 5)))⟩
  have hS : ∀ w ∈ S, w ∈ fundAnnulus (q ^ 6) 1 ∧ F w = 0 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by simp only [norm_pow, norm_neg, mul_one]; simpa only [pow_one] using hpow_lt (by omega : 1 < 6),
        by simp [hq1.le]⟩, hF_mq⟩
    · exact ⟨⟨by simp only [norm_pow, norm_neg, mul_one]; exact hpow_lt (by omega : 2 < 6),
        by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le⟩, hF_mq2⟩
    · exact ⟨⟨by simp only [norm_pow, mul_one]; exact hpow_lt (by omega : 3 < 6),
        by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le⟩, hF_q3⟩
    · exact ⟨⟨by simp only [norm_pow, norm_neg, mul_one]; exact hpow_lt (by omega : 3 < 6),
        by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le⟩, hF_mq3⟩
    · exact ⟨⟨by simp only [norm_pow, norm_neg, mul_one]; exact hpow_lt (by omega : 4 < 6),
        by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le⟩, hF_mq4⟩
    · exact ⟨⟨by simp only [norm_pow, norm_neg, mul_one]; exact hpow_lt (by omega : 5 < 6),
        by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le⟩, hF_mq5⟩
  have hF0 := eq_zero_of_card_zeros_gt hq60 hq61 (neg_ne_zero.mpr one_ne_zero)
    hF_diff hF_shift' one_pos hScard hS z hz0
  rw [hF_eq z hz0 hznot, V_nine] at hF0
  linear_combination hF0

end MockTheta.MockThetaConjectures.Hickerson
