import MockTheta.SeventeenFunctions.ExplicitLimits
import MockTheta.SeventeenFunctions.R2Explicit

/-!
# The seventeen functions theorems with redundant hypotheses dropped

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.7 The master theorem; §7.9 Condition (R2): radial limits.

Counterparts of five `SeventeenFunctions` theorems with redundant hypotheses removed. The original statements
are unchanged.

## Main declarations
* `Rab_radial_limit_rational_clean` — `Rab_radial_limit_rational` without `Int.gcd h' k' = 1`.
* `seventh_R2_explicit_part1_clean` — `seventh_R2_explicit` part (1) without `0 < σ 1 0`.
* `RamanujanConditions.addConst_clean` — `RamanujanConditions.addConst` without `hM` and `hδ`.
* `Theta.extSymbol_eq_one_clean` — `Theta.extSymbol_eq_one` without `0 < L`.
* `R2_unnormalised_clean` — `R2_unnormalised` without `0 ≤ r` and `r < 1`.

## Numbered statements
None; this file contains counterparts of rows declared in other files of this folder.
-/

open Complex Real Filter Topology Matrix Set
open scoped MatrixGroups UpperHalfPlane
open MockTheta.LerchSums (sqrtBranch Rab)
open MockTheta.SeventhOrder (H7)
open MockTheta.FifthOrderVector.Theta (ee extJacobiSym)

namespace MockTheta.SeventeenFunctions

open private H7_sl2_slash from MockTheta.SeventeenFunctions.ExplicitLimits

/-! ### 1. Clean `Rab_radial_limit_rational` (without coprimality) -/

/-- Clean counterpart of `Rab_radial_limit_rational` (`Lemma 7.9.39`), dropping the redundant
coprimality hypothesis `Int.gcd h' k' = 1`. -/
theorem Rab_radial_limit_rational_clean {a b : ℚ} (ha0 : 0 < a) (ha1 : a < 1)
    {h' : ℤ} {k' : ℕ} (hk' : 0 < k')
    {D : ℕ} (hD : 0 < D)
    (hDa : ∃ m : ℤ, (D : ℚ) * a = (m : ℚ)) (hDb : ∃ m : ℤ, (D : ℚ) * b = (m : ℚ)) :
    (∃ C y₀ : ℝ, 0 < C ∧ 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y < y₀ →
      ‖Rab (a : ℝ) (b : ℝ) ((((h' : ℝ) / (k' : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) -
        L_Rab a b h' k' D‖ ≤ C * Real.sqrt y) ∧
    (∀ D' : ℕ, 0 < D' →
      (∃ m : ℤ, (D' : ℚ) * a = (m : ℚ)) → (∃ m : ℤ, (D' : ℚ) * b = (m : ℚ)) →
      L_Rab a b h' k' D' = L_Rab a b h' k' D) := by
  let g : ℕ := Int.gcd h' k'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right h'.natAbs hk'
  have hg_dvd_h : (g : ℤ) ∣ h' := Int.gcd_dvd_left h' (k' : ℤ)
  have hg_dvd_k : g ∣ k' := Nat.gcd_dvd_right h'.natAbs k'
  let h0 : ℤ := h' / (g : ℤ)
  let k0 : ℕ := k' / g
  have hh' : (g : ℤ) * h0 = h' := Int.mul_ediv_cancel' hg_dvd_h
  have hk'_eq : g * k0 = k' := Nat.mul_div_cancel' hg_dvd_k
  have hk0_pos : 0 < k0 := Nat.pos_of_mul_pos_left (hk'_eq.symm ▸ hk')
  have hcop0 : Int.gcd h0 k0 = 1 := by
    have hnat : h0.natAbs = h'.natAbs / g := by
      have h1 : h'.natAbs = g * h0.natAbs := by
        calc h'.natAbs = ((g : ℤ) * h0).natAbs := by rw [hh']
          _ = g * h0.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    change Nat.gcd h0.natAbs k0 = 1
    rw [hnat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (h' : ℝ) / (k' : ℝ) = (h0 : ℝ) / (k0 : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hh'R : (h' : ℝ) = (g : ℝ) * (h0 : ℝ) := by exact_mod_cast hh'.symm
    have hk'R : (k' : ℝ) = (g : ℝ) * (k0 : ℝ) := by exact_mod_cast hk'_eq.symm
    rw [hh'R, hk'R, mul_div_mul_left _ _ hgR]
  have hL_eq : ∀ D0 : ℕ, L_Rab a b h' k' D0 = L_Rab a b h0 k0 (g * D0) := fun D0 ↦ by
    have hP : 2 * k' * D0 = 2 * k0 * (g * D0) := by rw [← hk'_eq]; ring
    simp only [L_Rab, hP, hfrac]
  have hscale : ∀ (q : ℚ) (D0 : ℕ),
      (∃ m : ℤ, (D0 : ℚ) * q = (m : ℚ)) → ∃ m : ℤ, ((g * D0 : ℕ) : ℚ) * q = (m : ℚ) := by
    rintro q D0 ⟨m, hm⟩
    exact ⟨(g : ℤ) * m, by push_cast; rw [mul_assoc, hm]⟩
  obtain ⟨hlim, hind⟩ := Rab_radial_limit_rational ha0 ha1 hk0_pos hcop0 (mul_pos hg_pos hD)
    (hscale a D hDa) (hscale b D hDb)
  refine ⟨?_, ?_⟩
  · simpa only [hfrac, hL_eq D] using hlim
  · intro D' hD' hD'a hD'b
    rw [hL_eq D', hL_eq D]
    exact hind (g * D') (mul_pos hg_pos hD') (hscale a D' hD'a) (hscale b D' hD'b)

/-! ### 2. Clean `seventh_R2_explicit` part (1) (for all `σ : SL(2, ℤ)`) -/

/-- Clean counterpart of `seventh_R2_explicit` part (1) (`Theorem 7.9.40`), holding for every
`σ ∈ SL(2, ℤ)` without requiring `0 < σ 1 0`. -/
theorem seventh_R2_explicit_part1_clean (σ : SL(2, ℤ)) :
    ∃ Aσ : Matrix (Fin 3) (Fin 3) ℂ,
      Aσᴴ * Aσ = 1 ∧
      ∀ w : ℍ,
        H7 ((σ • w : ℍ) : ℂ) =
          sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) • (Aσ *ᵥ H7 (w : ℂ)) := by
  obtain ⟨Aσ, hU, hsl⟩ := H7_sl2_slash σ
  refine ⟨Aσ, hU, fun w ↦ ?_⟩
  funext j
  have h1 := hsl w j
  unfold MockTheta.FifthOrderVector.Theta.slashHalf at h1
  have hsb : sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero σ w)
  rw [Pi.smul_apply, smul_eq_mul]
  calc H7 ((σ • w : ℍ) : ℂ) j
      = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) *
          ((sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)))⁻¹ * H7 ((σ • w : ℍ) : ℂ) j) := by
        field_simp [hsb]
    _ = sqrtBranch ((σ 1 0 : ℂ) * (w : ℂ) + (σ 1 1 : ℂ)) * (Aσ *ᵥ H7 (w : ℂ)) j := by rw [h1]

/-! ### 3. Clean `RamanujanConditions.addConst` (without `hM` and `hδ`) -/

/-- Clean counterpart of `RamanujanConditions.addConst` (`Lemma 7.7.5`), dropping both the unused
differentiability hypothesis `hM` and the unused positivity hypothesis `0 < δ`. -/
theorem RamanujanConditions.addConst_clean (M : ℂ → ℂ) (γ : ℚ) (δ : ℕ) (c : ℂ) :
    let h : ℍ → ℂ := normalisedH M γ δ c
    let h' : ℍ → ℂ := normalisedH M γ δ 0
    let D : ℍ → ℂ := fun τ ↦ c * ee ((γ : ℂ) * (τ : ℂ))
    (∀ τ : ℍ, (τ : ℂ).im ≤ 1 → ‖D τ‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)) ∧
    (∀ r : ℚ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then D (radialTau r ht) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ r : ℚ, IsExponentialSingularityUHP h r ↔ IsExponentialSingularityUHP h' r) ∧
    (∀ (θ : ℍ → ℂ) (r : ℚ) (L : ℂ),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h' (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + c * ee ((γ : ℂ) * (r : ℂ))))) ∧
    (∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C) ↔
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C)) ∧
    (RamanujanConditions M γ δ c ↔ RamanujanConditions M γ δ 0) := by
  intro h h' D
  have hdiff : ∀ τ : ℍ, h τ = h' τ - D τ := fun τ ↦ by
    simp only [h, h', D, normalisedH]; ring
  have hD_bound : ∀ τ : ℍ, (τ : ℂ).im ≤ 1 →
      ‖D τ‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|) := by
    intro τ hτ1
    dsimp only [D]
    rw [norm_mul]
    gcongr
    unfold ee
    rw [Complex.norm_exp]
    have hre : (2 * π * I * ((γ : ℂ) * (τ : ℂ))).re = -2 * π * (γ : ℝ) * (τ : ℂ).im := by
      have hγc : ((γ : ℂ) : ℂ) = ((γ : ℝ) : ℂ) := by norm_cast
      rw [hγc]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, mul_one, sub_zero, zero_mul, add_zero]
      ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hτpos : 0 < (τ : ℂ).im := τ.im_pos
    have h1 : -((γ : ℝ)) ≤ |(γ : ℝ)| := neg_le_abs _
    have h2 : 2 * π * (τ : ℂ).im * (-(γ : ℝ)) ≤ 2 * π * (τ : ℂ).im * |(γ : ℝ)| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * π * (τ : ℂ).im * |(γ : ℝ)| ≤ 2 * π * 1 * |(γ : ℝ)| := by
      have : 0 ≤ 2 * π * |(γ : ℝ)| := by positivity
      nlinarith
    linarith
  have hD_tendsto : ∀ r : ℚ, Tendsto (fun t : ℝ ↦ if ht : 0 < t then D (radialTau r ht) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ)))) := by
    intro r
    let f : ℝ → ℂ := fun t ↦ c * ee ((γ : ℂ) * ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I))
    have hcont : Continuous f := by dsimp only [f, ee]; fun_prop
    have hf0 : f 0 = c * ee ((γ : ℂ) * (r : ℂ)) := by simp [f]
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (c * ee ((γ : ℂ) * (r : ℂ)))) := by
      rw [← hf0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dite_eq_left ht, D, radialTau, f]
  have hD_rad_bound : ∀ (r : ℚ) (t : ℝ) (ht : 0 < t), t < 2 * π →
      ‖D (radialTau r ht)‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|) := by
    intro r t ht hlt
    apply hD_bound
    change ((r : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I).im ≤ 1
    simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [div_le_one (by positivity)]
    exact le_of_lt hlt
  have hExp_step : ∀ (u v : ℍ → ℂ) (r : ℚ),
      (∀ (t : ℝ) (ht : 0 < t), t < 2 * π →
        ‖u (radialTau r ht) - v (radialTau r ht)‖ ≤ ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)) →
      IsExponentialSingularityUHP u r → IsExponentialSingularityUHP v r := by
    intro u v r hbd ⟨c₀, t₀, hc₀, ht₀, hu⟩
    let K : ℝ := ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)
    let B : ℝ := max 2 K
    have hB2 : 2 ≤ B := le_max_left 2 K
    have hBK : K ≤ B := le_max_right 2 K
    have hBpos : 0 < B := by linarith
    have hlog_pos : 0 < Real.log B + 1 := by
      have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
      linarith
    let t₁ : ℝ := min t₀ (min (2 * π) (c₀ / (2 * (Real.log B + 1))))
    have ht₁_pos : 0 < t₁ := lt_min ht₀ (lt_min (by positivity) (by positivity))
    refine ⟨c₀ / 2, t₁, by linarith, ht₁_pos, fun t ht hlt ↦ ?_⟩
    have hlt0 : t < t₀ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2π : t < 2 * π := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hltB : t < c₀ / (2 * (Real.log B + 1)) :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hratio : Real.log B < c₀ / (2 * t) := by
      have h1 : 2 * (Real.log B + 1) * t < c₀ := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (Real.log B + 1) by positivity)).mp hltB
        linarith
      have h2 : Real.log B + 1 < c₀ / (2 * t) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hxB : B ≤ Real.exp (c₀ / (2 * t)) := by
      rw [← Real.exp_log hBpos]
      exact Real.exp_le_exp.mpr (le_of_lt hratio)
    have hsq : Real.exp (c₀ / t) = Real.exp (c₀ / (2 * t)) * Real.exp (c₀ / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu_ge : Real.exp (c₀ / t) ≤ ‖u (radialTau r ht)‖ := hu t ht hlt0
    have hsub_le : ‖u (radialTau r ht)‖ - ‖v (radialTau r ht)‖ ≤ K :=
      le_trans (norm_sub_norm_le _ _) (hbd t ht hlt2π)
    have hquad : Real.exp (c₀ / 2 / t) + K ≤ Real.exp (c₀ / t) := by
      rw [show c₀ / 2 / t = c₀ / (2 * t) by ring, hsq]
      nlinarith
    linarith
  have hExp : ∀ r : ℚ, IsExponentialSingularityUHP h r ↔ IsExponentialSingularityUHP h' r := by
    intro r
    refine ⟨hExp_step h h' r (fun t ht hlt ↦ ?_), hExp_step h' h r (fun t ht hlt ↦ ?_)⟩
    · rw [show h (radialTau r ht) - h' (radialTau r ht) = -D (radialTau r ht) by
        rw [hdiff]; ring, norm_neg]
      exact hD_rad_bound r t ht hlt
    · rw [show h' (radialTau r ht) - h (radialTau r ht) = D (radialTau r ht) by
        rw [hdiff]; ring]
      exact hD_rad_bound r t ht hlt
  have hR2_iff : ∀ (θ : ℍ → ℂ) (r : ℚ) (L : ℂ),
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then h' (radialTau r ht) - θ (radialTau r ht) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (L + c * ee ((γ : ℂ) * (r : ℂ)))) := by
    intro θ r L
    constructor
    · intro hL
      refine (hL.add (hD_tendsto r)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dite_eq_left ht, hdiff]; ring
    · intro hL'
      have := hL'.sub (hD_tendsto r)
      rw [add_sub_cancel_right] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [dite_eq_left ht, hdiff]; ring
  have hBdd_iff : ∀ (g : ℍ → ℂ) (r : ℚ),
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C) ↔
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
        ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C) := by
    intro g r
    let K : ℝ := ‖c‖ * Real.exp (2 * π * |(γ : ℝ)|)
    constructor
    · rintro ⟨C, t₀, ht₀, hC⟩
      refine ⟨C + K, min t₀ (2 * π), lt_min ht₀ (by positivity), fun t ht hlt ↦ ?_⟩
      have h1 : ‖h (radialTau r ht) - g (radialTau r ht)‖ ≤ C :=
        hC t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 : ‖D (radialTau r ht)‖ ≤ K :=
        hD_rad_bound r t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      have heq : h' (radialTau r ht) - g (radialTau r ht) =
          (h (radialTau r ht) - g (radialTau r ht)) + D (radialTau r ht) := by
        rw [hdiff]; ring
      rw [heq]
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    · rintro ⟨C, t₀, ht₀, hC⟩
      refine ⟨C + K, min t₀ (2 * π), lt_min ht₀ (by positivity), fun t ht hlt ↦ ?_⟩
      have h1 : ‖h' (radialTau r ht) - g (radialTau r ht)‖ ≤ C :=
        hC t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 : ‖D (radialTau r ht)‖ ≤ K :=
        hD_rad_bound r t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      have heq : h (radialTau r ht) - g (radialTau r ht) =
          (h' (radialTau r ht) - g (radialTau r ht)) - D (radialTau r ht) := by
        rw [hdiff]; ring
      rw [heq]
      exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  refine ⟨hD_bound, hD_tendsto, hExp, hR2_iff, hBdd_iff, ?_⟩
  constructor
  · intro ⟨hR1, hR2, hR3⟩
    refine ⟨?_, ?_, ?_⟩
    · convert hR1 using 1; ext r; simp only [mem_ofPred_eq]; rw [hExp r]
    · intro r hr0 hr1
      obtain ⟨k2, θζ, L, hcut, hlim⟩ := hR2 r hr0 hr1
      exact ⟨k2, θζ, L + c * ee ((γ : ℂ) * (r : ℂ)), hcut, (hR2_iff θζ r L).mp hlim⟩
    · intro k2 g hcut hall
      exact hR3 k2 g hcut fun r hr0 hr1 ↦ (hBdd_iff g r).mpr (hall r hr0 hr1)
  · intro ⟨hR1, hR2, hR3⟩
    refine ⟨?_, ?_, ?_⟩
    · convert hR1 using 1; ext r; simp only [mem_ofPred_eq]; rw [hExp r]
    · intro r hr0 hr1
      obtain ⟨k2, θζ, L', hcut, hlim⟩ := hR2 r hr0 hr1
      refine ⟨k2, θζ, L' - c * ee ((γ : ℂ) * (r : ℂ)), hcut, (hR2_iff θζ r _).mpr ?_⟩
      rwa [sub_add_cancel]
    · intro k2 g hcut hall
      exact hR3 k2 g hcut fun r hr0 hr1 ↦ (hBdd_iff g r).mp (hall r hr0 hr1)

/-! ### 4. Clean `Theta.extSymbol_eq_one` (without `0 < L`) -/

namespace Theta

/-- Clean counterpart of `Theta.extSymbol_eq_one` (`Lemma 7.7.24`), dropping the redundant
positivity hypothesis `0 < L` (which follows from `Odd L'` and `L = 2 ^ x * L'`). -/
theorem extSymbol_eq_one_clean {L x L' : ℕ} (hL' : Odd L') (hfac : L = 2 ^ x * L')
    {d : ℤ} (hd8 : d ≡ 1 [ZMOD 8]) (hdL' : d ≡ 1 [ZMOD (L' : ℤ)]) :
    extJacobiSym (L : ℤ) d = 1 := by
  have hL : 0 < L := by
    rw [hfac]
    exact mul_pos (pow_pos two_pos x) hL'.pos
  exact extSymbol_eq_one hL hL' hfac hd8 hdL'

end Theta

/-! ### 5. Clean `R2_unnormalised` (for all `r : ℚ`) -/

/-- Clean counterpart of `R2_unnormalised` (`Proposition 7.9.10`), holding for every `r : ℚ`
without requiring `0 ≤ r` or `r < 1`. -/
theorem R2_unnormalised_clean (M : SeventeenFn) (r : ℚ) :
    ∃ (θζ : ℍ → ℂ) (L : ℂ),
      WeaklyHolomorphicCutter 1 θζ ∧
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        M.series (ee (radialTau r ht : ℂ)) -
          ee (-(M.gammaExp : ℂ) * (radialTau r ht : ℂ)) * θζ (radialTau r ht)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨Lζ, -, -, N, hN, p, -, -, hcut, -, -, hlim⟩ := R2_explicit (TwentyFn.ofSeventeen M) r
  have hγ : (TwentyFn.ofSeventeen M).gammaExp = M.gammaExp := by cases M <;> rfl
  refine ⟨fun τ ↦ MockTheta.FifthOrderVector.Theta.thetaZero (τ : ℂ) * p.eval (R2.jN N hN τ),
    ee (-(M.gammaExp : ℂ) * (r : ℂ)) * (-Lζ) + (TwentyFn.ofSeventeen M).constShift, hcut, ?_⟩
  rw [hγ] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [dite_eq_left ht]
  have hq : ‖ee (radialTau r ht : ℂ)‖ < 1 := by
    unfold ee
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have him : 0 < (radialTau r ht : ℂ).im := (radialTau r ht).im_pos
    have hre : (2 * π * I * (radialTau r ht : ℂ)).re = -(2 * π * (radialTau r ht : ℂ).im) := by
      simp [Complex.mul_re]
    rw [hre]
    have : 0 < 2 * π * (radialTau r ht : ℂ).im := mul_pos (by positivity) him
    linarith
  rw [TwentyFn.series_ofSeventeen M hq]

end MockTheta.SeventeenFunctions
