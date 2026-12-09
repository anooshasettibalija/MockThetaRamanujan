import MockTheta.SeventeenFunctions.ChoiBailey

/-!
# Bilateral reversal identities on the convergence annulus

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.9 Condition (R2): radial limits (`p6:lem:qneg`, row 7.9.17).

In `MockTheta.SeventeenFunctions.ChoiBailey`, conjuncts 4–5 of `qPochhammer_neg_shift` state the
`₂ψ₂` and `₁ψ₁` reversal identities for all nonzero `ζ, y` without a convergence-annulus
hypothesis; outside the convergence annulus both sides collapse to `0 = 0` via `tsum` on
non-summable series. This file proves the identities on the exact convergence annulus, together
with summability of both sides (the reversal map preserves the annulus).

## Main declarations
* `onePsiOne_summable_norm`, `onePsiOne_summable` — absolute and `ℂ`-valued summability of the
  summand of `onePsiOne B C q y` on `‖C / B‖ < ‖y‖ < 1`.
* `twoPsiTwo_summable_norm`, `twoPsiTwo_summable` — the same for `twoPsiTwo α β γ δ q ζ` on
  `‖γ * δ / (α * β)‖ < ‖ζ‖ < 1`.
* `onePsiOne_reversal_guarded`, `twoPsiTwo_reversal_guarded` — the reversal identities with
  `Summable` certificates for both sides.
* `qPochhammer_neg_shift_guarded` — counterpart of `qPochhammer_neg_shift`: conjuncts 1–3
  together with the annulus-restricted, `Summable`-certified conjuncts 4–5.

## Numbered statements
None; this file adds counterparts of row `7.9.17` (declared in
`MockTheta.SeventeenFunctions.ChoiBailey`), whose statement is unchanged.
-/

open Complex
open MockTheta.BaileyChain (qPochhammer qPochhammerInf)

namespace MockTheta.SeventeenFunctions

private lemma not_mem_zpow_div_left_gd {q x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx : ∀ m : ℤ, x ≠ q ^ m) : ∀ m : ℤ, q / x ≠ q ^ m := fun m hm ↦ by
  apply hx (1 - m)
  rw [div_eq_iff hx0] at hm
  rw [zpow_sub₀ hq0, zpow_one, eq_div_iff (zpow_ne_zero m hq0)]
  linear_combination -hm

private lemma mul_pow_ne_one_of_not_zpow_gd {q x : ℂ}
    (hx : ∀ m : ℤ, x ≠ q ^ m) (k : ℕ) : x * q ^ k ≠ 1 := fun h ↦ by
  apply hx (-(k : ℤ))
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left h

private lemma qPochhammerZ_natCast_gd (x q : ℂ) (k : ℕ) :
    qPochhammerZ x q (k : ℤ) = qPochhammer x q k := by
  simp [qPochhammerZ]

/-- Absolute summability of the bilateral `₁Ψ₁(B; C; q, y)` series on its exact convergence
annulus `‖C / B‖ < ‖y‖ < 1`, for `0 < ‖q‖ < 1` and nonzero, non-pole parameters `B, C ∉ q^ℤ`. -/
theorem onePsiOne_summable_norm {q B C y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hB : ∀ m : ℤ, B ≠ q ^ m) (hC : ∀ m : ℤ, C ≠ q ^ m)
    (hlo : ‖C / B‖ < ‖y‖) (hhi : ‖y‖ < 1) :
    Summable (fun n : ℤ ↦ ‖qPochhammerZ B q n / qPochhammerZ C q n * y ^ n‖) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) hlo
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨M₁, _, hb₁⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd B hq1
    obtain ⟨M₂, _, hb₂⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hC)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg y) hhi).mul_left (M₁ * M₂))
    rw [qPochhammerZ_natCast_gd, qPochhammerZ_natCast_gd, zpow_natCast, norm_mul, div_eq_mul_inv,
      norm_mul, norm_pow]
    calc ‖qPochhammer B q k‖ * ‖(qPochhammer C q k)⁻¹‖ * ‖y‖ ^ k
        ≤ (M₁ * M₂) * ‖y‖ ^ k := by
          gcongr
          · exact hb₁ k
          · exact hb₂ k
      _ = M₁ * M₂ * ‖y‖ ^ k := rfl
  · have hqB : ∀ m : ℤ, q / B ≠ q ^ m := not_mem_zpow_div_left_gd hqne hB0 hB
    have hrev := (qPochhammer_neg_shift hq0 hq1).2.2.1 B C hB0 hC0 hB hC
    obtain ⟨M₁, _, hb₁⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / C) hq1
    obtain ⟨M₂, _, hb₂⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hqB)
    have hrat : ‖C / (B * y)‖ < 1 := by
      rw [show C / (B * y) = (C / B) / y by ring, norm_div, div_lt_one hy_pos]
      exact hlo
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (C / (B * y))) hrat).mul_left (M₁ * M₂))
    have hterm : qPochhammerZ B q (-(k : ℤ)) / qPochhammerZ C q (-(k : ℤ)) * y ^ (-(k : ℤ)) =
        qPochhammer (q / C) q k / qPochhammer (q / B) q k * (C / (B * y)) ^ k := by
      rw [hrev (k : ℤ), qPochhammerZ_natCast_gd, qPochhammerZ_natCast_gd, mul_assoc]
      congr 1
      rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow]
      congr 1; field_simp [hB0, hy0]
    rw [hterm, norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
    calc ‖qPochhammer (q / C) q k‖ * ‖(qPochhammer (q / B) q k)⁻¹‖ * ‖C / (B * y)‖ ^ k
        ≤ (M₁ * M₂) * ‖C / (B * y)‖ ^ k := by
          gcongr
          · exact hb₁ k
          · exact hb₂ k
      _ = M₁ * M₂ * ‖C / (B * y)‖ ^ k := rfl

/-- Summability of the `ℤ`-indexed summand of `onePsiOne B C q y` on its exact convergence
annulus `‖C / B‖ < ‖y‖ < 1`. -/
theorem onePsiOne_summable {q B C y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hB : ∀ m : ℤ, B ≠ q ^ m) (hC : ∀ m : ℤ, C ≠ q ^ m)
    (hlo : ‖C / B‖ < ‖y‖) (hhi : ‖y‖ < 1) :
    Summable (fun n : ℤ ↦ qPochhammerZ B q n / qPochhammerZ C q n * y ^ n) :=
  Summable.of_norm (onePsiOne_summable_norm hq0 hq1 hB0 hC0 hB hC hlo hhi)

/-- Absolute summability of the bilateral `₂ψ₂(α, β; γ, δ; q, ζ)` series on its exact convergence
annulus `‖γ * δ / (α * β)‖ < ‖ζ‖ < 1`, for `0 < ‖q‖ < 1` and nonzero, non-pole parameters
`α, β, γ, δ ∉ q^ℤ`. -/
theorem twoPsiTwo_summable_norm {q α β γ δ ζ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hγ0 : γ ≠ 0) (hδ0 : δ ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) (hβ : ∀ m : ℤ, β ≠ q ^ m)
    (hγ : ∀ m : ℤ, γ ≠ q ^ m) (hδ : ∀ m : ℤ, δ ≠ q ^ m)
    (hζ_lo : ‖γ * δ / (α * β)‖ < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) :
    Summable (fun n : ℤ ↦
      ‖qPochhammerZ α q n * qPochhammerZ β q n /
        (qPochhammerZ γ q n * qPochhammerZ δ q n) * ζ ^ n‖) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_lt (norm_nonneg _) hζ_lo
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨Mα, _, hbα⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd α hq1
    obtain ⟨Mβ, _, hbβ⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd β hq1
    obtain ⟨Mγ, _, hbγ⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hγ)
    obtain ⟨Mδ, _, hbδ⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hδ)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg ζ) hζ_hi).mul_left (Mα * Mβ * Mγ * Mδ))
    simp only [qPochhammerZ_natCast_gd, zpow_natCast]
    have hsplit : qPochhammer α q k * qPochhammer β q k /
        (qPochhammer γ q k * qPochhammer δ q k) * ζ ^ k =
        qPochhammer α q k * qPochhammer β q k * (qPochhammer γ q k)⁻¹ * (qPochhammer δ q k)⁻¹ *
          ζ ^ k := by ring
    rw [hsplit, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    gcongr
    · exact hbα k
    · exact hbβ k
    · exact hbγ k
    · exact hbδ k
  · have hqα : ∀ m : ℤ, q / α ≠ q ^ m := not_mem_zpow_div_left_gd hqne hα0 hα
    have hqβ : ∀ m : ℤ, q / β ≠ q ^ m := not_mem_zpow_div_left_gd hqne hβ0 hβ
    have hrev1 := (qPochhammer_neg_shift hq0 hq1).2.2.1 α γ hα0 hγ0 hα hγ
    have hrev2 := (qPochhammer_neg_shift hq0 hq1).2.2.1 β δ hβ0 hδ0 hβ hδ
    obtain ⟨Mγ, _, hbγ⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / γ) hq1
    obtain ⟨Mδ, _, hbδ⟩ := MockTheta.BaileyChain.qPochhammer_norm_bdd (q / δ) hq1
    obtain ⟨Mα, _, hbα⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hqα)
    obtain ⟨Mβ, _, hbβ⟩ :=
      MockTheta.BaileyChain.qPochhammer_inv_norm_bdd hq1 (mul_pow_ne_one_of_not_zpow_gd hqβ)
    have hrat : ‖γ * δ / (α * β * ζ)‖ < 1 := by
      rw [show γ * δ / (α * β * ζ) = (γ * δ / (α * β)) / ζ by ring, norm_div, div_lt_one hζ_pos]
      exact hζ_lo
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg (γ * δ / (α * β * ζ))) hrat).mul_left
        (Mγ * Mδ * Mα * Mβ))
    have hterm : qPochhammerZ α q (-(k : ℤ)) * qPochhammerZ β q (-(k : ℤ)) /
        (qPochhammerZ γ q (-(k : ℤ)) * qPochhammerZ δ q (-(k : ℤ))) * ζ ^ (-(k : ℤ)) =
        qPochhammer (q / γ) q k * qPochhammer (q / δ) q k *
          (qPochhammer (q / α) q k)⁻¹ * (qPochhammer (q / β) q k)⁻¹ *
          (γ * δ / (α * β * ζ)) ^ k := by
      have hsp : qPochhammerZ α q (-(k : ℤ)) * qPochhammerZ β q (-(k : ℤ)) /
          (qPochhammerZ γ q (-(k : ℤ)) * qPochhammerZ δ q (-(k : ℤ))) =
          (qPochhammerZ α q (-(k : ℤ)) / qPochhammerZ γ q (-(k : ℤ))) *
            (qPochhammerZ β q (-(k : ℤ)) / qPochhammerZ δ q (-(k : ℤ))) := by ring
      rw [hsp, hrev1 (k : ℤ), hrev2 (k : ℤ), qPochhammerZ_natCast_gd, qPochhammerZ_natCast_gd,
        qPochhammerZ_natCast_gd, qPochhammerZ_natCast_gd]
      have hζpow : (γ / α) ^ (k : ℤ) * (δ / β) ^ (k : ℤ) * ζ ^ (-(k : ℤ)) =
          (γ * δ / (α * β * ζ)) ^ k := by
        rw [zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1; field_simp [hα0, hβ0, hζ0]
      calc qPochhammer (q / γ) q k / qPochhammer (q / α) q k * (γ / α) ^ (k : ℤ) *
            (qPochhammer (q / δ) q k / qPochhammer (q / β) q k * (δ / β) ^ (k : ℤ)) *
            ζ ^ (-(k : ℤ))
          = qPochhammer (q / γ) q k * qPochhammer (q / δ) q k *
              (qPochhammer (q / α) q k)⁻¹ * (qPochhammer (q / β) q k)⁻¹ *
              ((γ / α) ^ (k : ℤ) * (δ / β) ^ (k : ℤ) * ζ ^ (-(k : ℤ))) := by ring
        _ = _ := by rw [hζpow]
    rw [hterm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    gcongr
    · exact hbγ k
    · exact hbδ k
    · exact hbα k
    · exact hbβ k

/-- Summability of the `ℤ`-indexed summand of `twoPsiTwo α β γ δ q ζ` on its exact convergence
annulus `‖γ * δ / (α * β)‖ < ‖ζ‖ < 1`. -/
theorem twoPsiTwo_summable {q α β γ δ ζ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hγ0 : γ ≠ 0) (hδ0 : δ ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) (hβ : ∀ m : ℤ, β ≠ q ^ m)
    (hγ : ∀ m : ℤ, γ ≠ q ^ m) (hδ : ∀ m : ℤ, δ ≠ q ^ m)
    (hζ_lo : ‖γ * δ / (α * β)‖ < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) :
    Summable (fun n : ℤ ↦
      qPochhammerZ α q n * qPochhammerZ β q n /
        (qPochhammerZ γ q n * qPochhammerZ δ q n) * ζ ^ n) :=
  Summable.of_norm (twoPsiTwo_summable_norm hq0 hq1 hα0 hβ0 hγ0 hδ0 hα hβ hγ hδ hζ_lo hζ_hi)

/-- Guarded `₂ψ₂` reversal identity: on the exact convergence annulus
`‖γ * δ / (α * β)‖ < ‖ζ‖ < 1`, both the LHS and RHS bilateral series are `Summable` (the
reversal map `ζ ↦ γ * δ / (α * β * ζ)` preserves the annulus), and their sums agree. -/
theorem twoPsiTwo_reversal_guarded {q α β γ δ ζ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hγ0 : γ ≠ 0) (hδ0 : δ ≠ 0)
    (hα : ∀ m : ℤ, α ≠ q ^ m) (hβ : ∀ m : ℤ, β ≠ q ^ m)
    (hγ : ∀ m : ℤ, γ ≠ q ^ m) (hδ : ∀ m : ℤ, δ ≠ q ^ m)
    (hζ_lo : ‖γ * δ / (α * β)‖ < ‖ζ‖) (hζ_hi : ‖ζ‖ < 1) :
    Summable (fun n : ℤ ↦
      qPochhammerZ α q n * qPochhammerZ β q n /
        (qPochhammerZ γ q n * qPochhammerZ δ q n) * ζ ^ n) ∧
    Summable (fun n : ℤ ↦
      qPochhammerZ (q / γ) q n * qPochhammerZ (q / δ) q n /
        (qPochhammerZ (q / α) q n * qPochhammerZ (q / β) q n) *
        (γ * δ / (α * β * ζ)) ^ n) ∧
    twoPsiTwo α β γ δ q ζ =
      twoPsiTwo (q / γ) (q / δ) (q / α) (q / β) q (γ * δ / (α * β * ζ)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_lt (norm_nonneg _) hζ_lo
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hS_lhs := twoPsiTwo_summable hq0 hq1 hα0 hβ0 hγ0 hδ0 hα hβ hγ hδ hζ_lo hζ_hi
  have hS_rhs :
      Summable (fun n : ℤ ↦
        qPochhammerZ (q / γ) q n * qPochhammerZ (q / δ) q n /
          (qPochhammerZ (q / α) q n * qPochhammerZ (q / β) q n) *
          (γ * δ / (α * β * ζ)) ^ n) := by
    have hratio_eq : (q / α) * (q / β) / ((q / γ) * (q / δ)) = γ * δ / (α * β) := by
      field_simp [hqne, hα0, hβ0, hγ0, hδ0]
    have hratio_pos : 0 < ‖γ * δ / (α * β)‖ :=
      norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0) (mul_ne_zero hα0 hβ0))
    have hζ'_lo : ‖(q / α) * (q / β) / ((q / γ) * (q / δ))‖ < ‖γ * δ / (α * β * ζ)‖ := by
      rw [hratio_eq, show γ * δ / (α * β * ζ) = (γ * δ / (α * β)) / ζ by ring,
        norm_div (γ * δ / (α * β)) ζ, lt_div_iff₀ hζ_pos]
      exact mul_lt_of_lt_one_right hratio_pos hζ_hi
    have hζ'_hi : ‖γ * δ / (α * β * ζ)‖ < 1 := by
      rw [show γ * δ / (α * β * ζ) = (γ * δ / (α * β)) / ζ by ring, norm_div, div_lt_one hζ_pos]
      exact hζ_lo
    exact twoPsiTwo_summable hq0 hq1
      (div_ne_zero hqne hγ0) (div_ne_zero hqne hδ0)
      (div_ne_zero hqne hα0) (div_ne_zero hqne hβ0)
      (not_mem_zpow_div_left_gd hqne hγ0 hγ) (not_mem_zpow_div_left_gd hqne hδ0 hδ)
      (not_mem_zpow_div_left_gd hqne hα0 hα) (not_mem_zpow_div_left_gd hqne hβ0 hβ)
      hζ'_lo hζ'_hi
  exact ⟨hS_lhs, hS_rhs,
    (qPochhammer_neg_shift hq0 hq1).2.2.2.1 α β γ δ ζ hα0 hβ0 hγ0 hδ0 hζ0 hα hβ hγ hδ⟩

/-- Guarded `₁Ψ₁` reversal identity: on the exact convergence annulus `‖C / B‖ < ‖y‖ < 1`, both
the LHS and RHS bilateral series are `Summable` (the reversal map `y ↦ C / (B * y)` preserves the
annulus), and their sums agree. -/
theorem onePsiOne_reversal_guarded {q B C y : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hB0 : B ≠ 0) (hC0 : C ≠ 0)
    (hB : ∀ m : ℤ, B ≠ q ^ m) (hC : ∀ m : ℤ, C ≠ q ^ m)
    (hlo : ‖C / B‖ < ‖y‖) (hhi : ‖y‖ < 1) :
    Summable (fun n : ℤ ↦ qPochhammerZ B q n / qPochhammerZ C q n * y ^ n) ∧
    Summable (fun n : ℤ ↦
      qPochhammerZ (q / C) q n / qPochhammerZ (q / B) q n * (C / (B * y)) ^ n) ∧
    onePsiOne B C q y = onePsiOne (q / C) (q / B) q (C / (B * y)) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) hlo
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hS_lhs := onePsiOne_summable hq0 hq1 hB0 hC0 hB hC hlo hhi
  have hS_rhs :
      Summable (fun n : ℤ ↦
        qPochhammerZ (q / C) q n / qPochhammerZ (q / B) q n * (C / (B * y)) ^ n) := by
    have hratio_eq : (q / B) / (q / C) = C / B := by field_simp [hqne, hB0, hC0]
    have hratio_pos : 0 < ‖C / B‖ := norm_pos_iff.mpr (div_ne_zero hC0 hB0)
    have hy'_lo : ‖(q / B) / (q / C)‖ < ‖C / (B * y)‖ := by
      rw [hratio_eq, show C / (B * y) = (C / B) / y by ring, norm_div (C / B) y,
        lt_div_iff₀ hy_pos]
      exact mul_lt_of_lt_one_right hratio_pos hhi
    have hy'_hi : ‖C / (B * y)‖ < 1 := by
      rw [show C / (B * y) = (C / B) / y by ring, norm_div, div_lt_one hy_pos]
      exact hlo
    exact onePsiOne_summable hq0 hq1
      (div_ne_zero hqne hC0) (div_ne_zero hqne hB0)
      (not_mem_zpow_div_left_gd hqne hC0 hC) (not_mem_zpow_div_left_gd hqne hB0 hB)
      hy'_lo hy'_hi
  exact ⟨hS_lhs, hS_rhs,
    (qPochhammer_neg_shift hq0 hq1).2.2.2.2 B C y hB0 hC0 hy0 hB hC⟩

/-- **Lemma 7.9.17, guarded** (`p6:lem:qneg`). Full guarded counterpart of
`qPochhammer_neg_shift`: bundles conjuncts 1–3 verbatim with annulus-guarded,
`Summable`-certified conjuncts 4–5 for the `₂ψ₂` and `₁Ψ₁` reversal identities. -/
theorem qPochhammer_neg_shift_guarded {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ (x : ℂ) (n : ℕ), x ≠ 0 →
      qPochhammer (x * q ^ (-(n : ℤ))) q n =
        (-x) ^ n * q ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * qPochhammer (q / x) q n) ∧
    (∀ (x : ℂ), x ≠ 0 → (∀ m : ℤ, x ≠ q ^ m) →
      (∀ (n : ℤ) (r : ℕ),
        qPochhammerZ x q (n - (r : ℤ)) =
          qPochhammerZ x q n * (-1 / x) ^ r * q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - n * (r : ℤ)) /
            qPochhammer (q ^ (1 - n) / x) q r) ∧
      (∀ n : ℤ,
        qPochhammerInf (q ^ (1 - n) / x) q =
          (-q / x) ^ n * q ^ (-(n * (n + 1) / 2)) * qPochhammerZ x q n *
            qPochhammerInf (q / x) q)) ∧
    (∀ (a d : ℂ), a ≠ 0 → d ≠ 0 → (∀ m : ℤ, a ≠ q ^ m) → (∀ m : ℤ, d ≠ q ^ m) →
      ∀ n : ℤ,
        qPochhammerZ a q (-n) / qPochhammerZ d q (-n) =
          qPochhammerZ (q / d) q n / qPochhammerZ (q / a) q n * (d / a) ^ n) ∧
    (∀ (α β γ δ ζ : ℂ),
      α ≠ 0 → β ≠ 0 → γ ≠ 0 → δ ≠ 0 →
      (∀ m : ℤ, α ≠ q ^ m) → (∀ m : ℤ, β ≠ q ^ m) →
      (∀ m : ℤ, γ ≠ q ^ m) → (∀ m : ℤ, δ ≠ q ^ m) →
      ‖γ * δ / (α * β)‖ < ‖ζ‖ → ‖ζ‖ < 1 →
      Summable (fun n : ℤ ↦
        qPochhammerZ α q n * qPochhammerZ β q n /
          (qPochhammerZ γ q n * qPochhammerZ δ q n) * ζ ^ n) ∧
      Summable (fun n : ℤ ↦
        qPochhammerZ (q / γ) q n * qPochhammerZ (q / δ) q n /
          (qPochhammerZ (q / α) q n * qPochhammerZ (q / β) q n) *
          (γ * δ / (α * β * ζ)) ^ n) ∧
      twoPsiTwo α β γ δ q ζ =
        twoPsiTwo (q / γ) (q / δ) (q / α) (q / β) q (γ * δ / (α * β * ζ))) ∧
    (∀ (B C y : ℂ),
      B ≠ 0 → C ≠ 0 →
      (∀ m : ℤ, B ≠ q ^ m) → (∀ m : ℤ, C ≠ q ^ m) →
      ‖C / B‖ < ‖y‖ → ‖y‖ < 1 →
      Summable (fun n : ℤ ↦ qPochhammerZ B q n / qPochhammerZ C q n * y ^ n) ∧
      Summable (fun n : ℤ ↦
        qPochhammerZ (q / C) q n / qPochhammerZ (q / B) q n * (C / (B * y)) ^ n) ∧
      onePsiOne B C q y = onePsiOne (q / C) (q / B) q (C / (B * y))) := by
  obtain ⟨h1, h2, h3, _, _⟩ := qPochhammer_neg_shift hq0 hq1
  exact ⟨h1, h2, h3,
    fun _ _ _ _ _ hα0 hβ0 hγ0 hδ0 hα hβ hγ hδ hζ_lo hζ_hi ↦
      twoPsiTwo_reversal_guarded hq0 hq1 hα0 hβ0 hγ0 hδ0 hα hβ hγ hδ hζ_lo hζ_hi,
    fun _ _ _ hB0 hC0 hB hC hlo hhi ↦
      onePsiOne_reversal_guarded hq0 hq1 hB0 hC0 hB hC hlo hhi⟩

end MockTheta.SeventeenFunctions
