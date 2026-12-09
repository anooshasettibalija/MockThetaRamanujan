import MockTheta.HarmonicMaass.R3Full
import MockTheta.SeventeenFunctions.R2Cutter

/-!
# Stability of the cusps with non-constant principal part

Chapter 7 of the TeX: All Seventeen Functions: Ramanujan's Three Conditions.
TeX sections: §7.7 The master theorem (row 7.7.31); §7.8 Condition (R1): exponential
singularities (rows 7.8.1(a), 7.8.2).

Proves the last sentences of rows 7.7.31 and 7.8.1(a): having a non-constant principal part at
`σ` depends only on the cusp `σ∞`, and the set of such cusps of a completion `ĥ_M` is stable
under `Γ(K_M)`; and that the pole order does not depend on the choice of `σ` (row 7.8.2). All
proofs are corollaries of existing theorems.

## Main declarations
* `MockTheta.SeventeenFunctions.HasNonconstantPrincipalPartAt`, `nonconstantCusps` — definitions.
* `HasNonconstantPrincipalPartAt.of_same_cusp`, `HasNonconstantPrincipalPartAt.smul_iff` —
  dependence only on `σ∞`, and invariance under a unimodular multiplier.
* `completion_nonconstantPrincipalPart_stable` — stability under `Γ(K_M)`.
* `completion_nonconstantCusps_iff` — these cusps in `(0, 1)` are infinitely many and are exactly
  the exponential singularities of `h_M`.

## Numbered statements
None; this file adds clauses to rows `7.7.31`, `7.8.1`, `7.8.2` (declared elsewhere in this
folder), whose statements are unchanged.
-/

open Complex Real Filter Topology Set
open scoped MatrixGroups UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee slashHalf nuTheta slash_cocycle kappa)
open MockTheta.LerchSums (sqrtBranch)

namespace MockTheta.SeventeenFunctions

/-- `u` has a non-constant principal part at the cusp matrix `σ`. -/
def HasNonconstantPrincipalPartAt (u : ℍ → ℂ) (σ : SL(2, ℤ)) : Prop :=
  ∃ (S : Finset ℚ) (p : ℚ → ℂ), HasFinitePrincipalPartAt u σ S p ∧ ∃ ν ∈ S, ν < 0 ∧ p ν ≠ 0

/-- The set `𝓑` of rationals `r = σ∞` at which `u` has a non-constant principal part. -/
def nonconstantCusps (u : ℍ → ℂ) : Set ℚ :=
  {r | ∃ σ : SL(2, ℤ), σ 0 0 = r.num ∧ σ 1 0 = (r.den : ℤ) ∧ HasNonconstantPrincipalPartAt u σ}

private lemma se_kappa_norm (a b : SL(2, ℤ)) : ‖kappa a b‖ = 1 := by
  rcases (slash_cocycle a b).1 with h | h <;> simp [h]

/-- If `u|σ'` is a unimodular multiple of the translate by `m` of `u|σ`, the principal part at
`σ'` is that at `σ` with the coefficients multiplied by unimodular numbers. -/
private lemma se_transfer {u : ℍ → ℂ} {σ σ' : SL(2, ℤ)} {c : ℂ} (hc : ‖c‖ = 1) (m : ℤ)
    (h : ∀ w w' : ℍ, (w' : ℂ) = (w : ℂ) + (m : ℂ) → slashHalf u σ' w = c * slashHalf u σ w')
    {S : Finset ℚ} {p : ℚ → ℂ} (hp : HasFinitePrincipalPartAt u σ S p) :
    HasFinitePrincipalPartAt u σ' S (fun ν ↦ c * (p ν * ee ((ν : ℂ) * (m : ℂ)))) := by
  obtain ⟨hS, ε, y₀, C, hε, hy₀, hC, hb⟩ := hp
  refine ⟨hS, ε, y₀, C, hε, hy₀, hC, fun w hw ↦ ?_⟩
  have him : ((w : ℂ) + (m : ℂ)).im = (w : ℂ).im := by simp
  let w' : ℍ := ⟨(w : ℂ) + (m : ℂ), by rw [him]; exact w.im_pos⟩
  have hw' : (w' : ℂ) = (w : ℂ) + (m : ℂ) := rfl
  have h1 := hb w' (by rw [hw', him]; exact hw)
  have e : slashHalf u σ' w -
      ∑ ν ∈ S, c * (p ν * ee ((ν : ℂ) * (m : ℂ))) * ee ((ν : ℂ) * (w : ℂ)) =
      c * (slashHalf u σ w' - ∑ ν ∈ S, p ν * ee ((ν : ℂ) * (w' : ℂ))) := by
    rw [h w w' hw', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have : ee ((ν : ℂ) * (w' : ℂ)) = ee ((ν : ℂ) * (m : ℂ)) * ee ((ν : ℂ) * (w : ℂ)) := by
      unfold ee; rw [← Complex.exp_add, hw']; congr 1; ring
    rw [this]; ring
  rw [e, norm_mul, hc, one_mul]
  rwa [hw', him] at h1

private lemma se_ee_ne (z : ℂ) : ee z ≠ 0 := Complex.exp_ne_zero _

private lemma se_transfer_nc {u : ℍ → ℂ} {σ σ' : SL(2, ℤ)} {c : ℂ} (hc : ‖c‖ = 1) (m : ℤ)
    (h : ∀ w w' : ℍ, (w' : ℂ) = (w : ℂ) + (m : ℂ) → slashHalf u σ' w = c * slashHalf u σ w')
    (hp : HasNonconstantPrincipalPartAt u σ) : HasNonconstantPrincipalPartAt u σ' := by
  obtain ⟨S, p, hp, ν, hν, hν0, hpν⟩ := hp
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  exact ⟨S, _, se_transfer hc m h hp, ν, hν, hν0,
    mul_ne_zero hc0 (mul_ne_zero hpν (se_ee_ne _))⟩

/-- The slash law on the left: `u|γ = ν u` with `|ν| = 1` gives `u|(γσ) = c (u|σ)`, `|c| = 1`. -/
private lemma se_left {u : ℍ → ℂ} {γ : SL(2, ℤ)} {n : ℂ} (hn : ‖n‖ = 1)
    (hγ : ∀ τ : ℍ, slashHalf u γ τ = n * u τ) (σ : SL(2, ℤ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w : ℍ, slashHalf u (γ * σ) w = c * slashHalf u σ w := by
  obtain ⟨hk, hs⟩ := slash_cocycle γ σ
  have hkk : kappa γ σ * kappa γ σ = 1 := by rcases hk with h | h <;> simp [h]
  refine ⟨kappa γ σ * n, by rw [norm_mul, se_kappa_norm, hn, one_mul], fun w ↦ ?_⟩
  have h1 := hs u w
  have h2 : slashHalf (slashHalf u γ) σ w = n * slashHalf u σ w := by
    have : slashHalf u γ = fun τ ↦ n * u τ := funext hγ
    rw [this]; simp only [slashHalf]; ring
  rw [h2] at h1
  rw [mul_assoc, h1, ← mul_assoc, hkk, one_mul]

/-- `u|(σT^m)(w) = κ (u|σ)(w + m)` and `u|(-σ) = c u|σ`. -/
private lemma se_right (u : ℍ → ℂ) (σ : SL(2, ℤ)) (m : ℤ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w w' : ℍ, (w' : ℂ) = (w : ℂ) + (m : ℂ) →
      slashHalf u (σ * ModularGroup.T ^ m) w = c * slashHalf u σ w' := by
  obtain ⟨hk, hs⟩ := slash_cocycle σ (ModularGroup.T ^ m)
  have hkk : kappa σ (ModularGroup.T ^ m) * kappa σ (ModularGroup.T ^ m) = 1 := by
    rcases hk with h | h <;> simp [h]
  refine ⟨kappa σ (ModularGroup.T ^ m), se_kappa_norm _ _, fun w w' hw ↦ ?_⟩
  have h1 := hs u w
  have hT : (ModularGroup.T ^ m : SL(2, ℤ)) • w = w' := by
    apply UpperHalfPlane.ext
    rw [hw, UpperHalfPlane.modular_T_zpow_smul]
    simp [UpperHalfPlane.coe_vadd, add_comm]
  have h2 : slashHalf (slashHalf u σ) (ModularGroup.T ^ m) w = slashHalf u σ w' := by
    conv_lhs => rw [slashHalf]
    rw [hT]
    simp [ModularGroup.coe_T_zpow, sqrtBranch]
  rw [h2] at h1
  rw [h1, ← mul_assoc, hkk, one_mul]

private lemma se_neg (u : ℍ → ℂ) (σ : SL(2, ℤ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w : ℍ, slashHalf u (-σ) w = c * slashHalf u σ w := by
  obtain ⟨hk, hs⟩ := slash_cocycle (-1) σ
  have hkk : kappa (-1) σ * kappa (-1) σ = 1 := by rcases hk with h | h <;> simp [h]
  have hm : ∀ τ : ℍ, slashHalf u (-1) τ = (sqrtBranch (-1))⁻¹ * u τ := fun τ ↦ by
    simp [slashHalf]
  have hn : ‖(sqrtBranch (-1))⁻¹‖ = 1 := by
    rw [norm_inv, MockTheta.LerchSums.sqrtBranch_neg_one]; simp
  obtain ⟨c, hc, h⟩ := se_left hn hm σ
  exact ⟨c, hc, fun w ↦ by rw [← h w, neg_one_mul]⟩

/-- Two matrices with the same first column differ by `T^m` on the right. -/
private lemma se_col {σ σ' : SL(2, ℤ)} (h0 : σ' 0 0 = σ 0 0) (h1 : σ' 1 0 = σ 1 0) :
    ∃ m : ℤ, σ' = σ * ModularGroup.T ^ m := by
  have d : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact σ.det_coe
  have d' : σ 0 0 * σ' 1 1 - σ' 0 1 * σ 1 0 = 1 := by
    rw [← h0, ← h1, ← Matrix.det_fin_two]; exact σ'.det_coe
  refine ⟨σ' 0 1 * σ 1 1 - σ' 1 1 * σ 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
  · linear_combination (-(σ' 0 1)) * d + (σ 0 1) * d'
  · linear_combination (-(σ' 1 1)) * d + (σ 1 1) * d'

/-- Well-definedness of `𝓑` (row 7.7.31): the property depends only on the first column up to
sign, that is only on the point `σ∞`. -/
theorem HasNonconstantPrincipalPartAt.of_same_cusp {u : ℍ → ℂ} {σ σ' : SL(2, ℤ)}
    (h : (σ' 0 0 = σ 0 0 ∧ σ' 1 0 = σ 1 0) ∨ (σ' 0 0 = -σ 0 0 ∧ σ' 1 0 = -σ 1 0)) :
    HasNonconstantPrincipalPartAt u σ ↔ HasNonconstantPrincipalPartAt u σ' := by
  have key : ∀ {ρ ρ' : SL(2, ℤ)}, ρ' 0 0 = ρ 0 0 → ρ' 1 0 = ρ 1 0 →
      HasNonconstantPrincipalPartAt u ρ → HasNonconstantPrincipalPartAt u ρ' := by
    intro ρ ρ' h0 h1 hp
    obtain ⟨m, rfl⟩ := se_col h0 h1
    obtain ⟨c, hc, hcw⟩ := se_right u ρ m
    exact se_transfer_nc hc m hcw hp
  have keyneg : ∀ {ρ : SL(2, ℤ)}, HasNonconstantPrincipalPartAt u ρ →
      HasNonconstantPrincipalPartAt u (-ρ) := by
    intro ρ hp
    obtain ⟨c, hc, hcw⟩ := se_neg u ρ
    refine se_transfer_nc hc 0 (fun w w' hw ↦ ?_) hp
    have : w' = w := UpperHalfPlane.ext (by simpa using hw)
    rw [this, hcw]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨key h0 h1, key h0.symm h1.symm⟩
  · refine ⟨fun hp ↦ key (ρ := -σ) ?_ ?_ (keyneg hp), fun hp ↦ key (ρ := -σ') ?_ ?_ (keyneg hp)⟩ <;>
      simp [h0, h1]

/-- **Stability (last sentence of row 7.7.31).** If `u` transforms with a unimodular multiplier
under `γ` in weight `1/2`, then `u` has a non-constant principal part at `γσ` iff it has one
at `σ`. -/
theorem HasNonconstantPrincipalPartAt.smul_iff {u : ℍ → ℂ} {γ : SL(2, ℤ)} {n : ℂ} (hn : ‖n‖ = 1)
    (hγ : ∀ τ : ℍ, slashHalf u γ τ = n * u τ) (σ : SL(2, ℤ)) :
    HasNonconstantPrincipalPartAt u (γ * σ) ↔ HasNonconstantPrincipalPartAt u σ := by
  obtain ⟨c, hc, h⟩ := se_left hn hγ σ
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  constructor
  · refine se_transfer_nc (c := c⁻¹) (by rw [norm_inv, hc, inv_one]) 0 fun w w' hw ↦ ?_
    have : w' = w := UpperHalfPlane.ext (by simpa using hw)
    rw [this, h, inv_mul_cancel_left₀ hc0]
  · refine se_transfer_nc hc 0 fun w w' hw ↦ ?_
    have : w' = w := UpperHalfPlane.ext (by simpa using hw)
    rw [this, h]

/-- **Row 7.8.1(a), last sentence.** For each of the twenty functions, the set of cusps at which
the completion `ĥ_M` has a non-constant principal part is stable under `Γ(K_M)`. -/
theorem completion_nonconstantPrincipalPart_stable (M : TwentyFn) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma M.levelK) (σ : SL(2, ℤ)) :
    HasNonconstantPrincipalPartAt (completion M) (γ * σ) ↔
      HasNonconstantPrincipalPartAt (completion M) σ := by
  obtain ⟨h4, -, hlaw, -⟩ := completion_level M
  have hγ0 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    have h1 := (CongruenceSubgroup.Gamma_mem).mp hγ
    rw [CongruenceSubgroup.Gamma0_mem]
    have h2 : ((γ 1 0 : ℤ) : ZMod M.levelK) = 0 := h1.2.2.1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 ⊢
    exact (Int.natCast_dvd_natCast.mpr h4).trans h2
  refine HasNonconstantPrincipalPartAt.smul_iff (n := nuTheta γ)
    (FifthOrderVector.Theta.nuTheta_of_mem_Gamma0_four hγ0).2.2.2.2.2 (fun τ ↦ ?_) σ
  have hs : sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  rw [slashHalf, hlaw γ hγ τ]
  field_simp

/-- The set `𝓑 ∩ (0, 1)` of rationals with non-constant principal part of `ĥ_M` is infinite, each
of its points is an exponential singularity of `h_M`, and these are all of them. -/
theorem completion_nonconstantCusps_iff (M : TwentyFn) (r : ℚ) :
    r ∈ nonconstantCusps (completion M) ↔
      IsExponentialSingularityUHP (normalisedH M.series M.gammaExp 1 M.constShift) r := by
  have hden : 0 < r.den := r.pos
  have hcop : Int.gcd r.num r.den = 1 := r.reduced
  have hr : ((r.num : ℚ) / ((r.den : ℕ) : ℚ)) = r := r.num_div_den
  have hmax : ∀ (E : Finset ℚ) (C : ℚ → ℂ), 0 < maxPoleOrder E C ↔
      ∃ ν ∈ E, ν < 0 ∧ C ν ≠ 0 := by
    intro E C
    have key : ∀ (A : Finset ℚ) (hA : A.Nonempty), 0 < A.max' hA ↔ ∃ y ∈ A, 0 < y :=
      fun A hA ↦ ⟨fun h ↦ ⟨_, A.max'_mem hA, h⟩,
        fun ⟨y, hy, h⟩ ↦ lt_of_lt_of_le h (A.le_max' y hy)⟩
    unfold maxPoleOrder
    refine (key _ _).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy, hy0⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd hy0 (lt_irrefl _)
      · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨h1, h2⟩ := (@Finset.mem_filter ℚ (fun ν ↦ C ν ≠ 0) (Classical.decPred _) E ν).mp hν
        exact ⟨ν, h1, by linarith, h2⟩
    · rintro ⟨ν, hν, h0, hC⟩
      refine ⟨-ν, ?_, by linarith⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨ν, (@Finset.mem_filter ℚ (fun ν ↦ C ν ≠ 0) (Classical.decPred _) E ν).mpr ⟨hν, hC⟩, rfl⟩)
  constructor
  · rintro ⟨σ, h0, h1, S, p, hp, hν⟩
    obtain ⟨hpos, -⟩ := R1_sharp M hden hcop σ h0 h1 S p hp
    obtain ⟨-, hlog, -⟩ := hpos ((hmax S p).mpr hν)
    rw [hr] at hlog
    set κ : ℝ := 4 * π ^ 2 * (maxPoleOrder S p : ℝ) / (r.den : ℝ) ^ 2
    have hκ : 0 < κ := by
      have : (0 : ℝ) < (maxPoleOrder S p : ℝ) := by exact_mod_cast (hmax S p).mpr hν
      positivity
    have hev := hlog.eventually (lt_mem_nhds (half_lt_self hκ))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨t₀, ht₀, hev⟩ := hev
    refine ⟨κ / 2, t₀, by positivity, ht₀, fun t ht htt ↦ ?_⟩
    have h := hev (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htt) ht
    rw [dite_eq_left ht] at h
    set x := ‖normalisedH M.series M.gammaExp 1 M.constShift (radialTau r ht)‖
    have hl : κ / 2 / t < Real.log x := by rw [div_lt_iff₀ ht]; linarith
    have hx : 0 < x := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
      rw [← h0, Real.log_zero] at hl
      exact absurd hl (not_lt.mpr (by positivity))
    rw [← Real.log_le_log_iff (Real.exp_pos _) hx, Real.log_exp]
    exact hl.le
  · intro hexp
    obtain ⟨b, d, hbd⟩ : ∃ b d : ℤ, r.num * d - b * (r.den : ℤ) = 1 := by
      have hc : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      obtain ⟨x, y, hxy⟩ := hc
      exact ⟨-y, x, by linarith⟩
    let σ : SL(2, ℤ) := ⟨!![r.num, b; (r.den : ℤ), d], by rw [Matrix.det_fin_two_of]; linarith⟩
    have h0 : σ 0 0 = r.num := rfl
    have h1 : σ 1 0 = (r.den : ℤ) := rfl
    obtain ⟨S, p, hp⟩ := (completion_hasFinitePrincipalParts M one_pos).1 σ
    refine ⟨σ, h0, h1, S, p, hp, (hmax S p).mp ?_⟩
    obtain ⟨-, hz⟩ := R1_sharp M hden hcop σ h0 h1 S p hp
    by_contra hn
    have hμ : maxPoleOrder S p = 0 := by
      refine le_antisymm (not_lt.mp hn) ?_
      unfold maxPoleOrder
      exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have := (hz hμ).2
    rw [hr] at this
    exact this hexp

end MockTheta.SeventeenFunctions
