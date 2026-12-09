import Mathlib
import MockTheta.ThirdOrder.Eichler
import MockTheta.ThirdSeventhVectors.Principal
import MockTheta.HarmonicMaass.Core
import MockTheta.SeventeenFunctions.MockModular

/-!
# Dilated completions as harmonic Maass forms, and (R3) for the seventeen functions

Chapter 9 of the TeX: Condition (R3): Harmonic Maass Forms and the Bruinier–Funke Pairing.
TeX sections: §9.2 Harmonic Maass forms (Proposition 9.2.14, `p8:prop:master`), §9.7 Ramanujan's
condition (R3) (Corollary 9.7.2, `p8:cor:final`).

The dilated completions of Ramanujan's seventeen functions are harmonic Maass forms of weight
`1/2` with square-class support of the non-holomorphic part; from this and Theorem 9.7.1 follows
(R3) for the seventeen functions and for Watson's `ω, ν, ρ`.

## Main declarations
* `WatsonFn`, `WatsonFn.series`, `WatsonFn.completion` — Watson's `ω, ν, ρ` and their completions.
* `dilated_completion_mem_harmonic` — Proposition 9.2.14 (`p8:prop:master`), a restatement of `SeventeenFunctions`.
* `R3Conclusion` — the conclusion of row 9.7.1 for one function.
* `R3_for_seventeen` — Corollary 9.7.2 (`p8:cor:final`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `7.10.8`, `9.2.14`, `9.7.2`.

The completions are those of `SeventeenFunctions`, Definition `p6:def:completions`, as given in Lean by
`MockTheta.ThirdSeventhVectors.seventeenCompletion` (row 12.9.3); for `ω, ν, ρ` they are written out here from
the same table (`ĥ_ω = ½ H₂(2τ)`, `ĥ_ρ = 3/2 E_ρ - ¼ H₂(2τ)`, `ĥ_ν = E_ν - ½ H₂(4τ)`, with `H₂` the
second component of `ThirdOrder`'s completion `MockTheta.ThirdOrder.thirdOrderCompletion`). The version of
`R3_for_seventeen` with the TeX reading of "radially bounded" in (P3) is `R3_for_seventeen_TeX`
(`HarmonicMaass/RadialBoundTeXReading.lean`).
-/

namespace MockTheta.HarmonicMaass

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions (SeventeenFn)

/-- A function on `ℍ` viewed as a function on `ℂ` (value `0` off `ℍ`, irrelevant). -/
noncomputable def liftUHP (u : ℍ → ℂ) (z : ℂ) : ℂ :=
  if hz : 0 < z.im then u ⟨z, hz⟩ else 0

/-- Watson's three third order functions `ω, ν, ρ`. -/
inductive WatsonFn where
  | omega | nu | rho
  deriving DecidableEq

/-- The series `ω, ν, ρ` (`p2:def:seven`). -/
noncomputable def WatsonFn.series : WatsonFn → ℂ → ℂ
  | .omega => ThirdOrder.thirdOrder .omega
  | .nu => ThirdOrder.thirdOrder .nu
  | .rho => ThirdOrder.thirdOrder .rho

/-- The exponent `γ` of the table of `SeventeenFunctions` (`q^{2/3} ω`, `q^{1/3} ν`, `q^{2/3} ρ`). -/
def WatsonFn.gammaExp : WatsonFn → ℚ
  | .omega => 2 / 3
  | .nu => 1 / 3
  | .rho => 2 / 3

/-- The completions `ĥ_ω = ½ H₂(2τ)`, `ĥ_ν = E_ν(τ) - ½ H₂(4τ)`, `ĥ_ρ = 3/2 E_ρ(τ) - ¼ H₂(2τ)` of
`p6:def:completions`, with `E_ν = η(4τ)³/η(2τ)²`, `E_ρ = η(6τ)⁴/(η(2τ) η(3τ)²)`. -/
noncomputable def WatsonFn.completion : WatsonFn → ℂ → ℂ
  | .omega, τ => (1 / 2 : ℂ) * ThirdOrder.thirdOrderCompletion (2 * τ) 1
  | .nu, τ => LerchSums.eta (4 * τ) ^ 3 / LerchSums.eta (2 * τ) ^ 2 -
      (1 / 2 : ℂ) * ThirdOrder.thirdOrderCompletion (4 * τ) 1
  | .rho, τ => (3 / 2 : ℂ) * (LerchSums.eta (6 * τ) ^ 4 / (LerchSums.eta (2 * τ) * LerchSums.eta (3 * τ) ^ 2)) -
      (1 / 4 : ℂ) * ThirdOrder.thirdOrderCompletion (2 * τ) 1

/-! ### Row 9.2.14: the dilated form of `SeventeenFunctions`'s master theorem (`p8:prop:master`) -/

/-! ### Proof of row 9.2.14 (`p8:prop:master`) -/

section DC9214

open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions (SeventeenFn)

namespace DC

open MockTheta.LerchSums (sqrtBranch Rab)
open MockTheta.SeventeenFunctions.ThirdLocal (thirdF)
open MockTheta.SeventeenFunctions (TwentyFn completion completionC nonholPart nonholBricks)
open MockTheta.SeventhOrder (zeta)

private lemma dc_eich_eq {τ : ℂ} (hτ : 0 < τ.im) :
    MockTheta.ThirdOrder.thirdOrderEichler τ 0 = 2 * LerchSums.Rab (1 / 6) 0 (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [Complex.mul_im]; linarith
  have hR := LerchSums.Rab_eq_periodIntegral (show (1 / 6 : ℝ) ∈ Set.Ioo 0 1 by norm_num) 0 h3τ
  rw [neg_zero] at hR
  have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
    rw [LerchSums.sqrtBranch, Complex.sqrt, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx.le, Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  have hV : MockTheta.LerchSums.verticalRayIntegral
      (fun z ↦ MockTheta.ThirdOrder.thirdOrderThetaTilde z 0 / sqrtBranch (-I * (z + τ)))
      (-starRingEnd ℂ τ) =
      -(1 / (Real.sqrt 3 : ℂ)) * MockTheta.LerchSums.verticalRayIntegral
        (fun z ↦ LerchSums.unaryTheta (1 / 6) 0 z / sqrtBranch (-I * (z + 3 * τ)))
        (-starRingEnd ℂ (3 * τ)) := by
    unfold MockTheta.LerchSums.verticalRayIntegral
    set g : ℝ → ℂ := fun s ↦ LerchSums.unaryTheta (1 / 6) 0 (-starRingEnd ℂ (3 * τ) + s * I) /
      sqrtBranch (-I * (-starRingEnd ℂ (3 * τ) + s * I + 3 * τ))
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
    rw [mul_zero] at h3
    have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have e1 : ∀ t ∈ Set.Ioi (0 : ℝ),
        MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 /
          sqrtBranch (-I * (-starRingEnd ℂ τ + t * I + τ)) =
        -(Real.sqrt 3 : ℂ) * g (3 * t) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      have hz : 0 < (-starRingEnd ℂ τ + t * I).im := by simp; linarith
      have htilde : MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 =
          -LerchSums.unaryTheta (1 / 6) 0 (3 * (-starRingEnd ℂ τ + t * I)) := by
        have h1 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).2.1
        simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_zero]
        rw [h1]
        unfold MockTheta.ThirdOrder.Theta
        norm_num
      have r1 : -I * (-starRingEnd ℂ τ + t * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have r3 : -I * (-starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
          ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have harg : 3 * (-starRingEnd ℂ τ + t * I) =
          -starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
        rw [map_mul, map_ofNat]; push_cast; ring
      simp only [g]
      rw [htilde, r1, r3, harg, hsqrt_pos _ (by positivity), hsqrt_pos _ (by positivity),
        Real.sqrt_mul (by norm_num)]
      have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
      push_cast
      field_simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e1,
      MeasureTheory.integral_const_mul, h3, Complex.real_smul]
    have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    have key : (Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹ = 1 / (Real.sqrt 3 : ℂ) := by
      rw [eq_div_iff hs3']; linear_combination (1 / 3 : ℂ) * h33
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hmul : I * (-(Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x)) =
        -((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹) * (I * ∫ x in Set.Ioi (0 : ℝ), g x) := by ring
    rw [hmul, key]
  unfold MockTheta.ThirdOrder.thirdOrderEichler
  rw [hV, hR]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

private lemma dc_H1_eq (τ : ℍ) : ThirdSeventhVectors.H1_third τ = ThirdSeventhVectors.Third.hHat_f τ := by
  have h1 := (ThirdSeventhVectors.Third.f_omega_principal.1 τ).1
  rw [dc_eich_eq τ.im_pos, MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at h1
  unfold ThirdSeventhVectors.H1_third
  linear_combination -h1

private lemma dc_completion_eq (M : SeventeenFn) (w : ℍ) :
    ThirdSeventhVectors.seventeenCompletion M w = completion (TwentyFn.ofSeventeen M) w := by
  cases M <;> simp only [ThirdSeventhVectors.seventeenCompletion, TwentyFn.ofSeventeen, completion,
    dc_H1_eq]


private lemma typeN_betaFn_eq {x : ℝ} (hx : 0 ≤ x) :
    MockTheta.LerchSums.betaFn x = π ^ (-(1 / 2 : ℝ)) * incGamma (1 / 2) (π * x) := by
  unfold MockTheta.LerchSums.betaFn incGamma
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) x Real.pi_pos
  have h2 : ∫ u in Ioi x, (π * u) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(π * u)) =
      ∫ u in Ioi x, π ^ (-(1 / 2 : ℝ)) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 ≤ u := hx.trans (le_of_lt hu)
    rw [Real.mul_rpow Real.pi_pos.le hu0]
    norm_num; ring
  rw [h2, integral_const_mul, smul_eq_mul] at h
  generalize (∫ u in Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)) = B at h ⊢
  generalize (∫ t in Ioi (π * x), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) = J at h ⊢
  have hJ : J = π * (π ^ (-(1 / 2 : ℝ)) * B) := by
    rw [h]; field_simp
  have hs : π ^ (-(1 / 2 : ℝ)) * π * π ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [mul_comm _ π, mul_assoc, ← Real.rpow_add Real.pi_pos]
    norm_num
    rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ Real.pi_pos.ne'
  rw [hJ]
  calc B = (π ^ (-(1 / 2 : ℝ)) * π * π ^ (-(1 / 2 : ℝ))) * B := by rw [hs, one_mul]
    _ = _ := by ring


private noncomputable def typeNBrickTerm (c : ℂ) (a b r : ℝ) (n : ℤ) : ℂ :=
  c * ((Real.sign ((n : ℝ) + a) * π ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * r - 2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b)

private lemma norm_typeNBrickTerm_le (c : ℂ) (a b r : ℝ) (n : ℤ) :
    ‖typeNBrickTerm c a b r n‖ ≤ ‖c‖ := by
  rw [typeNBrickTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-π * I * ((((n : ℝ) + a : ℝ)) : ℂ) ^ 2 * r -
      2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b).re = 0 := by
    simp [pow_two]
  rw [hre, Real.exp_zero, mul_one]
  have h1 : |Real.sign ((n : ℝ) + a)| ≤ 1 := by
    rcases Real.sign_apply_eq ((n : ℝ) + a) with h | h | h <;> simp [h]
  have h2 : 0 ≤ π ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg Real.pi_pos.le _
  have h3 : π ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  rw [abs_mul, abs_of_nonneg h2]
  calc ‖c‖ * (|Real.sign ((n : ℝ) + a)| * π ^ (-(1 / 2 : ℝ))) ≤ ‖c‖ * (1 * 1) := by gcongr
    _ = ‖c‖ := by ring


private lemma typeN_ne_zero {p d : ℕ} (hp : 0 < p) (hpd : p < d) (n : ℤ) :
    (n * d + p : ℤ) ≠ 0 := by
  intro h
  rcases le_or_gt 0 n with hn | hn
  · have : (0 : ℤ) ≤ n * d := mul_nonneg hn (by positivity)
    omega
  · have : n * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
    omega

private lemma typeN_inj {m p d : ℕ} (hm : 0 < m) (hp : 0 < p) (hpd : p < d) (h2 : 2 * p ≠ d) :
    Function.Injective (fun n : ℤ ↦ m * (n * d + p).natAbs ^ 2) := by
  intro n n' h
  simp only at h
  have h' : (n * d + p).natAbs = (n' * d + p).natAbs := by
    have := Nat.eq_of_mul_eq_mul_left hm h
    exact Nat.pow_left_injective (by norm_num) this
  rcases Int.natAbs_eq_natAbs_iff.1 h' with h'' | h''
  · have : (n - n') * (d : ℤ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · omega
  · exfalso
    have hs : (n + n') * (d : ℤ) = -2 * p := by linarith
    rcases lt_trichotomy (n + n') (-1) with hl | hl | hl
    · have : (n + n') * (d : ℤ) ≤ -2 * d := by nlinarith
      omega
    · rw [hl] at hs; omega
    · have : (0 : ℤ) ≤ (n + n') * d := mul_nonneg (by omega) (by positivity)
      omega


/-- Square-class type-(N) expansion with integral exponents. -/
private def TypeNS (S : Finset ℕ) (N : ℂ → ℂ) : Prop :=
  (∀ d ∈ S, 0 < d) ∧ ∃ cm : ℕ → ℂ,
    (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ cm n *
        (incGamma (1 / 2) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ)) (N τ)) ∧
    ∀ n : ℕ, cm n ≠ 0 → ∃ d ∈ S, ∃ m : ℤ, ((n : ℤ) + 1) = (d : ℤ) * m ^ 2

private lemma TypeNS.add {S₁ S₂ : Finset ℕ} {N₁ N₂ : ℂ → ℂ} (h₁ : TypeNS S₁ N₁)
    (h₂ : TypeNS S₂ N₂) : TypeNS (S₁ ∪ S₂) (fun τ ↦ N₁ τ + N₂ τ) := by
  obtain ⟨hp₁, c₁, hs₁, hc₁⟩ := h₁
  obtain ⟨hp₂, c₂, hs₂, hc₂⟩ := h₂
  refine ⟨fun d hd ↦ ?_, c₁ + c₂, fun τ hτ ↦ ?_, fun n hn ↦ ?_⟩
  · rcases Finset.mem_union.1 hd with h | h
    · exact hp₁ d h
    · exact hp₂ d h
  · convert (hs₁ τ hτ).add (hs₂ τ hτ) using 1
    funext n; simp only [Pi.add_apply]; ring
  · by_cases h : c₁ n = 0
    · have : c₂ n ≠ 0 := by simpa [h] using hn
      obtain ⟨d, hd, m, hm⟩ := hc₂ n this
      exact ⟨d, Finset.mem_union_right _ hd, m, hm⟩
    · obtain ⟨d, hd, m, hm⟩ := hc₁ n h
      exact ⟨d, Finset.mem_union_left _ hd, m, hm⟩

private noncomputable def brickCoef (c : ℂ) (a b r : ℝ) (δ p d : ℕ) (k : ℕ) : ℂ := by
  classical
  exact if h : ∃ n : ℤ, δ * (n * d + p).natAbs ^ 2 = k then typeNBrickTerm c a b r h.choose else 0

private lemma brickS (c : ℂ) (a b r : ℝ) (μ p d δ : ℕ) (hδ : 0 < δ) (hp : 0 < p)
    (hpd : p < d) (h2 : 2 * p ≠ d) (ha : a = p / d) (hμ : μ = 2 * d ^ 2 * δ) :
    TypeNS {δ} (fun τ ↦ c * Rab a b ((μ : ℂ) * τ + (r : ℂ))) := by
  refine ⟨fun d hd ↦ by rw [Finset.mem_singleton.1 hd]; exact hδ,
    fun k ↦ brickCoef c a b r δ p d (k + 1), fun τ hτ ↦ ?_, fun k hk ↦ ?_⟩
  rotate_left
  · have hex : ∃ n : ℤ, δ * (n * d + p).natAbs ^ 2 = k + 1 := by
      by_contra hne
      apply hk
      unfold brickCoef
      exact dif_neg hne
    obtain ⟨n, hn⟩ := hex
    refine ⟨δ, Finset.mem_singleton_self _, n * d + p, ?_⟩
    have : ((δ * (n * d + p).natAbs ^ 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by rw [hn]
    push_cast at this
    rw [sq_abs] at this
    linarith
  have hτ' : 0 < τ.im := hτ
  set φ : ℤ → ℕ := fun n ↦ δ * (n * d + p).natAbs ^ 2 with hφ
  have hφinj : Function.Injective φ := typeN_inj hδ hp hpd h2
  have hφpos : ∀ n, 1 ≤ φ n := fun n ↦ by
    have h0 := Int.natAbs_pos.2 (typeN_ne_zero hp hpd n)
    have : 1 ≤ (n * d + p).natAbs ^ 2 := Nat.one_le_pow _ _ h0
    simp only [hφ]; nlinarith
  set g : ℤ → ℕ := fun n ↦ φ n - 1 with hg
  have hgφ : ∀ n, g n + 1 = φ n := fun n ↦ Nat.sub_add_cancel (hφpos n)
  have hginj : Function.Injective g := fun n n' h ↦ hφinj (by rw [← hgφ, ← hgφ n', h])
  have hcoef : ∀ n, brickCoef c a b r δ p d (φ n) = typeNBrickTerm c a b r n := by
    intro n
    have hex : ∃ n' : ℤ, δ * (n' * d + p).natAbs ^ 2 = φ n := ⟨n, rfl⟩
    unfold brickCoef
    simp only [hex, ↓reduceDIte]
    rw [hφinj hex.choose_spec]
  set w : ℂ := (μ : ℂ) * τ + (r : ℂ) with hw
  have hwim : w.im = μ * τ.im := by simp [hw]
  have hμpos : 0 < μ := by rw [hμ]; have : 0 < d := hp.trans hpd; positivity
  have hwpos : 0 < w.im := by rw [hwim]; exact mul_pos (by exact_mod_cast hμpos) hτ'
  have hR := ((MockTheta.LerchSums.Rab_summable a b hwpos).of_norm.hasSum).mul_left c
  apply (hginj.hasSum_iff ?_).1
  · convert hR using 1
    · funext n
      simp only [Function.comp_apply]
      rw [hgφ, hcoef]
      have hgR : ((g n : ℕ) : ℝ) + 1 = ((φ n : ℕ) : ℝ) := by exact_mod_cast hgφ n
      have hgC : ((g n : ℕ) : ℂ) + 1 = (((φ n : ℕ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_natCast]; exact_mod_cast hgφ n
      rw [hgR, hgC]
      have hd : (0 : ℝ) < d := by exact_mod_cast (hp.trans hpd)
      have hμ' : ((φ n : ℕ) : ℝ) = μ * ((n : ℝ) + a) ^ 2 / 2 := by
        simp only [hφ, ha, hμ]
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        push_cast
        field_simp
      rw [hμ']
      have hν0 : 0 ≤ 2 * ((n : ℝ) + a) ^ 2 * w.im := by positivity
      unfold MockTheta.LerchSums.RabTerm typeNBrickTerm ee
      rw [typeN_betaFn_eq hν0]
      have harg : π * (2 * ((n : ℝ) + a) ^ 2 * w.im) =
          4 * π * (μ * ((n : ℝ) + a) ^ 2 / 2) * τ.im := by rw [hwim]; ring
      rw [harg]
      have hexp : cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * w -
            2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) =
          cexp (-π * I * (((n : ℝ) + a : ℝ) : ℂ) ^ 2 * r -
            2 * π * I * (((n : ℝ) + a : ℝ) : ℂ) * b) *
          cexp (2 * π * I * (-(((μ * ((n : ℝ) + a) ^ 2 / 2 : ℝ)) : ℂ) * τ)) := by
        rw [← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
      rw [hexp]
      push_cast
      ring
    · rfl
  · intro k hk
    have : brickCoef c a b r δ p d (k + 1) = 0 := by
      unfold brickCoef
      refine dite_eq_right_of_eq_false (eq_false ?_)
      rintro ⟨n, hn⟩
      have hn' : φ n = k + 1 := hn
      exact hk ⟨n, by simp only [hg]; omega⟩
    simp [this]

end DC

namespace DC

open MockTheta.LerchSums (Rab)
open MockTheta.SeventeenFunctions (TwentyFn completion completionC nonholPart nonholBricks)
open MockTheta.SeventhOrder (zeta)

private lemma TypeNS.congr {S : Finset ℕ} {N₁ N₂ : ℂ → ℂ} (h : TypeNS S N₁)
    (he : ∀ τ, N₁ τ = N₂ τ) : TypeNS S N₂ := by
  have : N₁ = N₂ := funext he
  subst this; exact h

private lemma bricks_dil (M : SeventeenFn) {L : ℕ} (hL : 0 < L) (hKL : M.levelK ∣ L) :
    ∃ S : Finset ℕ, TypeNS S (fun τ ↦ nonholBricks (TwentyFn.ofSeventeen M) ((L : ℂ) * τ)) := by
  cases M
  case f =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, (brickS (-2) (1/6) (0) (0) (3 * (216 * k)) 1 6 (9 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case chi =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, (brickS (-(1/2 : ℂ)) (1/6) (0) (0) (3 * (1296 * k)) 1 6 (54 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case phi =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, (brickS (-ee (1/48)) (1/6) (0) (3/2) (3 * (864 * k)) 1 6 (36 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case psi =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, (brickS ((1/2 : ℂ) * ee (1/48)) (1/6) (0) (3/2) (3 * (864 * k)) 1 6 (36 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case f0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS (-zeta 12) (1/30) (5/2) (0) (30 * (108000 * k)) 1 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS (-(zeta 12)⁻¹) (11/30) (5/2) (0) (30 * (108000 * k)) 11 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case f1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS (-zeta 12) (13/30) (5/2) (0) (30 * (108000 * k)) 13 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS (-(zeta 12)⁻¹) (23/30) (5/2) (0) (30 * (108000 * k)) 23 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case psi0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS ((1/2 : ℂ) * zeta 12) (1/30) (5/2) (0) (30 * (108000 * k)) 1 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ) * (zeta 12)⁻¹) (11/30) (5/2) (0) (30 * (108000 * k)) 11 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case psi1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS ((1/2 : ℂ) * zeta 12) (13/30) (5/2) (0) (30 * (108000 * k)) 13 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ) * (zeta 12)⁻¹) (23/30) (5/2) (0) (30 * (108000 * k)) 23 30 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case F0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((1/2 : ℂ)) (19/60) (0) (0) (60 * (216000 * k)) 19 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ)) (29/60) (0) (0) (60 * (216000 * k)) 29 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(1/2 : ℂ)) (49/60) (0) (0) (60 * (216000 * k)) 49 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(1/2 : ℂ)) (59/60) (0) (0) (60 * (216000 * k)) 59 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case chi0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((3/2 : ℂ)) (19/60) (0) (0) (60 * (216000 * k)) 19 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((3/2 : ℂ)) (29/60) (0) (0) (60 * (216000 * k)) 29 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(3/2 : ℂ)) (49/60) (0) (0) (60 * (216000 * k)) 49 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(3/2 : ℂ)) (59/60) (0) (0) (60 * (216000 * k)) 59 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case F1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((1/2 : ℂ)) (13/60) (0) (0) (60 * (216000 * k)) 13 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ)) (23/60) (0) (0) (60 * (216000 * k)) 23 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(1/2 : ℂ)) (43/60) (0) (0) (60 * (216000 * k)) 43 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(1/2 : ℂ)) (53/60) (0) (0) (60 * (216000 * k)) 53 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case chi1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((3/2 : ℂ)) (13/60) (0) (0) (60 * (216000 * k)) 13 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((3/2 : ℂ)) (23/60) (0) (0) (60 * (216000 * k)) 23 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(3/2 : ℂ)) (43/60) (0) (0) (60 * (216000 * k)) 43 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS (-(3/2 : ℂ)) (53/60) (0) (0) (60 * (216000 * k)) 53 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case phi0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((1/2 : ℂ) * zeta 24 ^ (-5 : ℤ)) (19/60) (5/2) (0) (60 * (216000 * k)) 19 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ) * zeta 24 ^ (5 : ℤ)) (29/60) (5/2) (0) (60 * (216000 * k)) 29 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS ((1/2 : ℂ) * zeta 24) (49/60) (5/2) (0) (60 * (216000 * k)) 49 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS ((1/2 : ℂ) * (zeta 24)⁻¹) (59/60) (5/2) (0) (60 * (216000 * k)) 59 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case phi1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((((brickS ((1/2 : ℂ) * zeta 24) (13/60) (5/2) (0) (60 * (216000 * k)) 13 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS ((1/2 : ℂ) * (zeta 24)⁻¹) (23/60) (5/2) (0) (60 * (216000 * k)) 23 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS ((1/2 : ℂ) * zeta 24 ^ (-5 : ℤ)) (43/60) (5/2) (0) (60 * (216000 * k)) 43 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).add (brickS ((1/2 : ℂ) * zeta 24 ^ (5 : ℤ)) (53/60) (5/2) (0) (60 * (216000 * k)) 53 60 (1800 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case sevF0 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS (zeta 84 ^ (-13 : ℤ)) (13/42) (-(1/2)) (0) (21 * (74088 * k)) 13 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS (zeta 84) (41/42) (-(1/2)) (0) (21 * (74088 * k)) 41 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case sevF2 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS (zeta 84 ^ (29 : ℤ)) (11/42) (-(5/2)) (0) (21 * (74088 * k)) 11 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS (zeta 84 ^ (-41 : ℤ)) (25/42) (-(5/2)) (0) (21 * (74088 * k)) 25 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf
  case sevF1 =>
    simp only [SeventeenFn.levelK] at hKL
    obtain ⟨k, rfl⟩ := hKL
    have hk : 0 < k := by omega
    refine ⟨_, ((brickS (zeta 28 ^ (5 : ℤ)) (23/42) (-(3/2)) (0) (21 * (74088 * k)) 23 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)).add (brickS (zeta 28 ^ (-9 : ℤ)) (37/42) (-(3/2)) (0) (21 * (74088 * k)) 37 42 (441 * k) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring))).congr fun τ ↦ ?_⟩
    simp only [TwentyFn.ofSeventeen, nonholBricks]; push_cast; ring_nf

private lemma norm_ee_lt_one' {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  have hn : ‖ee z‖ = Real.exp (-2 * π * z.im) := by
    simp only [ee, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [hn, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

end DC

open MockTheta.SeventeenFunctions (TwentyFn completion completionC nonholPart nonholBricks) in
private theorem dilated_completion_mem_harmonic' (M : SeventeenFn) {L : ℕ} (hL : 0 < L)
    (hKL : M.levelK ∣ L) :
    let f : ℂ → ℂ := fun τ ↦ liftUHP (ThirdSeventhVectors.seventeenCompletion M) ((L : ℂ) * τ)
    f ∈ HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    ∃ (δs : Finset ℕ) (cm : ℕ → ℂ), (∀ d ∈ δs, 0 < d) ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ cm n *
          (incGamma (1 / 2) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))
        (f τ - ee (((L : ℂ) * (M.gammaExp : ℂ)) * τ) *
          (M.series (ee ((L : ℂ) * τ)) - M.constShift))) ∧
      ∀ n : ℕ, cm n ≠ 0 → ∃ d ∈ δs, ∃ m : ℤ, ((n : ℤ) + 1) = (d : ℤ) * m ^ 2 := by
  intro f
  set M20 := TwentyFn.ofSeventeen M with hM20
  have hK : M20.levelK = M.levelK := by cases M <;> rfl
  have hγ : M20.gammaExp = M.gammaExp := by cases M <;> rfl
  have hc : M20.constShift = M.constShift := by cases M <;> rfl
  have hKL' : M20.levelK ∣ L := hK ▸ hKL
  obtain ⟨-, hH, -⟩ := MockTheta.SeventeenFunctions.completion_dilate_mem_H M20 hL hKL'
  have hf : f = fun z ↦ completionC M20 ((L : ℂ) * z) := by
    funext z
    simp only [f, liftUHP, completionC]
    split_ifs with hz
    · exact DC.dc_completion_eq M _
    · rfl
  refine ⟨hf ▸ hH, ?_⟩
  obtain ⟨S, hpos, cm, hs, hsupp⟩ := DC.bricks_dil M hL hKL
  refine ⟨S, cm, hpos, fun τ hτ ↦ ?_, hsupp⟩
  convert hs τ hτ using 1
  have hτ' : 0 < τ.im := hτ
  have hLτ : 0 < ((L : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hL) hτ'
  have hN := (MockTheta.SeventeenFunctions.shadow_explicit M20).2.2.1 ⟨(L : ℂ) * τ, hLτ⟩
  simp only at hN
  show _ = nonholBricks M20 ((L : ℂ) * τ)
  rw [← hN, hf]
  simp only [nonholPart, TwentyFn.holoPart, hγ, hc]
  congr 3
  all_goals first
    | exact (TwentyFn.series_ofSeventeen M (DC.norm_ee_lt_one' hLτ)).symm
    | ring



end DC9214

/-- **Proposition 9.2.14** (`p8:prop:master`, a restatement of `SeventeenFunctions`). Let `M` be one of
Ramanujan's seventeen functions with completion `ĥ_M`, level `K_M`, exponent `γ` and constant
`c_M`, and `L` a positive multiple of `K_M`. Then `f(τ) = ĥ_M(Lτ)` lies in `H_{1/2}(Γ₁(L²))`
with the standard multiplier (the slash of row 9.2.3, trivial Nebentypus; `4 ∣ L²` since every
`K_M` is even), its holomorphic part is `q^{Lγ}(M(q^L) - c_M)`, and its
non-holomorphic part `f⁻ = ∑_{n<0} c⁻(n) Γ(½, -4πnv) qⁿ` has square-class support: there are
finitely many positive integers `δ_i` with `c⁻(n) = 0` unless `n = -δ_i m²` (indices
`n ↦ -(n + 1)` below). -/
theorem dilated_completion_mem_harmonic (M : SeventeenFn) {L : ℕ} (hL : 0 < L)
    (hKL : M.levelK ∣ L) :
    let f : ℂ → ℂ := fun τ ↦ liftUHP (ThirdSeventhVectors.seventeenCompletion M) ((L : ℂ) * τ)
    f ∈ HarmonicMaassForm 1 (CongruenceSubgroup.Gamma1 (L ^ 2)) (fun _ ↦ 1) ∧
    ∃ (δs : Finset ℕ) (cm : ℕ → ℂ), (∀ d ∈ δs, 0 < d) ∧
      (∀ τ ∈ uhp, HasSum (fun n : ℕ ↦ cm n *
          (incGamma (1 / 2) (4 * π * ((n : ℝ) + 1) * τ.im) : ℂ) * ee (-((n : ℂ) + 1) * τ))
        (f τ - ee (((L : ℂ) * (M.gammaExp : ℂ)) * τ) *
          (M.series (ee ((L : ℂ) * τ)) - M.constShift))) ∧
      ∀ n : ℕ, cm n ≠ 0 → ∃ d ∈ δs, ∃ m : ℤ, ((n : ℤ) + 1) = (d : ℤ) * m ^ 2 := by
  exact dilated_completion_mem_harmonic' M hL hKL

/-! ### Row 9.7.2: (R3) for the seventeen, and for `ω, ν, ρ` (`p8:cor:final`) -/

/-- The conclusion of row 9.7.1 for `M`, `γ`, `c_M`: against every weakly holomorphic cutter
`g` of any real weight on any subgroup of finite index with any unitary multiplier and every
`c ∈ ℝ`, both `h_M - g` and `M(e(τ)) - e(cτ) g` have exponential singularities at rationals of
every non-empty open interval. -/
def R3Conclusion (M : ℂ → ℂ) (γ : ℝ) (cM : ℂ) : Prop :=
  ∀ (lam : ℝ) (Γ' : Subgroup SL(2, ℤ)) (vg : SL(2, ℤ) → ℂ) (g : ℂ → ℂ),
    WeaklyHolomorphicForm lam Γ' vg g → ∀ (c a b : ℝ), a < b →
      (∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ ee ((γ : ℂ) * τ) * (M (ee τ) - cM) - g τ) r) ∧
      (∃ r' : ℚ, (r' : ℝ) ∈ Ioo a b ∧
        HasExpSingAt (fun τ ↦ M (ee τ) - ee ((c : ℂ) * τ) * g τ) r')

/-! ### Proof of row 9.7.2 (`p8:cor:final`) -/

section R3Final


open Complex Real Filter Topology MeasureTheory Set
open scoped ContDiff MatrixGroups ComplexConjugate UpperHalfPlane
open MockTheta.FifthOrderVector.Theta (ee)
open MockTheta.SeventeenFunctions (SeventeenFn)

namespace R3F

open MockTheta.SeventeenFunctions (TwentyFn completion completionC nonholPart shadowFn)
open MockTheta.FifthOrderVector.Theta (slashHalf nuTheta extJacobiSym)
open MockTheta.LerchSums (sqrtBranch)

private lemma uhp_open : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im

private lemma mob_eq (γ : SL(2, ℤ)) (τ : ℍ) : mob γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [mob, jAut]

private lemma jAut_ne (γ : SL(2, ℤ)) (τ : ℍ) : jAut γ (τ : ℂ) ≠ 0 := by
  intro h0
  unfold jAut at h0
  have him := congrArg Complex.im h0
  simp at him
  rcases him with hc | hc
  · have hre := congrArg Complex.re h0
    simp [hc] at hre
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have h1 : γ 1 0 = 0 := by exact_mod_cast hc
    have h2 : γ 1 1 = 0 := by exact_mod_cast hre
    rw [h1, h2] at hdet; simp at hdet
  · exact absurd hc τ.im_pos.ne'

private lemma cpow_sqrt {z : ℂ} (hz : z ≠ 0) :
    z ^ (-((1 : ℂ) / 2)) * sqrtBranch z = 1 := by
  have : sqrtBranch z = z ^ ((1 : ℂ) / 2) := by
    rw [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]; norm_num
  rw [this, Complex.cpow_neg, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hz))]

private lemma half_cast : -(((1 / 2 : ℝ)) : ℂ) = -((1 : ℂ) / 2) := by push_cast; ring

private lemma norm_nuTheta (γ : SL(2, ℤ)) : ‖nuTheta γ‖ = 1 := by
  have hgcd : (γ 1 0).gcd ((γ 1 1).natAbs : ℤ) = 1 := by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have : (γ 1 0).gcd (γ 1 1) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.1 ⟨-(γ 0 1), γ 0 0, by linarith⟩
    simpa [Int.gcd, Int.natAbs_abs] using this
  have hsq : (extJacobiSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 := by
    have : extJacobiSym (γ 1 0) (γ 1 1) ^ 2 = 1 := by
      unfold extJacobiSym
      split_ifs <;> simp [jacobiSym.sq_one hgcd]
    exact_mod_cast this
  have hJ : ‖(extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ = 1 := by
    have h1 : ‖(extJacobiSym (γ 1 0) (γ 1 1) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_one]
    have h0 := norm_nonneg (extJacobiSym (γ 1 0) (γ 1 1) : ℂ)
    nlinarith
  have hE : ‖MockTheta.FifthOrderVector.Theta.epsD (γ 1 1)‖ = 1 := by
    unfold MockTheta.FifthOrderVector.Theta.epsD; split_ifs <;> simp
  unfold nuTheta
  rw [norm_mul, norm_inv, hE, hJ]; norm_num

private lemma levelK_ne (M : TwentyFn) : NeZero M.levelK := ⟨by cases M <;> simp [TwentyFn.levelK]⟩

private lemma series_diff (M : TwentyFn) : DifferentiableOn ℂ M.series {q : ℂ | ‖q‖ < 1} := by
  open MockTheta.SeventeenFunctions in
  have hall := all_converge.2
  open MockTheta.SeventeenFunctions in
  have hmem : ∀ f ∈ allTwentySeries, DifferentiableOn ℂ f {q : ℂ | ‖q‖ < 1} := hall
  open MockTheta.SeventeenFunctions in
  cases M with
  | f => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_f_eq_thirdF])
  | phi => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_phi_eq_thirdPhi])
  | psi => exact hmem _ (by simp [allTwentySeries, TwentyFn.series, thirdOrder_psi_eq_thirdPsi])
  | chi =>
    have hd := hmem ThirdLocal.thirdChiProd (by simp [allTwentySeries])
    exact hd.congr fun q hq ↦ by
      simp only [TwentyFn.series]
      rw [thirdOrder_chi_eq_thirdChi hq, (chi_product_form hq).2]
  | omega =>
    have hd := hmem ThirdLocal.thirdOmega (by simp [allTwentySeries])
    exact hd.congr fun q _ ↦ by simp [TwentyFn.series, thirdOrder_omega_eq_thirdOmega]
  | nu =>
    have hd := hmem ThirdLocal.thirdNu (by simp [allTwentySeries])
    exact hd.congr fun q _ ↦ by simp [TwentyFn.series, thirdOrder_nu_eq_thirdNu]
  | rho =>
    have hd := hmem ThirdLocal.thirdRhoProd (by simp [allTwentySeries])
    exact hd.congr fun q hq ↦ by
      simp only [TwentyFn.series]
      rw [thirdOrder_rho_eq_thirdRho hq, (rho_product_form hq).2]
  | f0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | f1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | F0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | F1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | phi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | phi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | psi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | psi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | chi0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | chi1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | sevF0 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | sevF1 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])
  | sevF2 => exact hmem _ (by simp [allTwentySeries, TwentyFn.series])


private lemma lap_congr {k : ℝ} {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) :
    hyperbolicLaplacian k F τ = hyperbolicLaplacian k G τ := by
  have h1 : fderiv ℝ F =ᶠ[𝓝 τ] fderiv ℝ G := h.fderiv
  have hU : partialU F =ᶠ[𝓝 τ] partialU G := h1.mono fun z hz => by simp [partialU, hz]
  have hV : partialV F =ᶠ[𝓝 τ] partialV G := h1.mono fun z hz => by simp [partialV, hz]
  unfold hyperbolicLaplacian
  have e1 : partialU (partialU F) τ = partialU (partialU G) τ := by
    unfold partialU; rw [show fderiv ℝ (fun z ↦ fderiv ℝ F z 1) τ = fderiv ℝ (partialU G) τ from
      hU.fderiv_eq]; rfl
  have e2 : partialV (partialV F) τ = partialV (partialV G) τ := by
    unfold partialV; rw [show fderiv ℝ (fun z ↦ fderiv ℝ F z I) τ = fderiv ℝ (partialV G) τ from
      hV.fderiv_eq]; rfl
  rw [e1, e2, hU.eq_of_nhds, hV.eq_of_nhds]

private lemma ee_norm_lt {z : ℂ} (hz : 0 < z.im) : ‖ee z‖ < 1 := by
  unfold ee; rw [Complex.norm_exp]
  have : (2 * π * I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re]
  rw [this]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hz])

private lemma completionC_coe (M : TwentyFn) (w : ℍ) : completionC M (w : ℂ) = completion M w := by
  unfold completionC; rw [dif_pos (show 0 < (w : ℂ).im from w.coe_im_pos)]

private theorem twenty_main (M : TwentyFn) (F : ℂ → ℂ) (hF : ∀ z ∈ uhp, F z = completionC M z)
    (S : ℂ → ℂ) (hS : ∀ q : ℂ, ‖q‖ < 1 → S q = M.series q) (c : ℂ) (hc : c = M.constShift)
    (γ : ℚ) (hγ : γ = M.gammaExp) :
    (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
      F ∈ harmonicSpace (1 / 2) Γ v) ∧
    (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
    (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (S (ee τ) - c)) r) ∧
    R3Conclusion S (γ : ℝ) c := by
  classical
  have hev : ∀ z ∈ uhp, F =ᶠ[𝓝 z] completionC M := fun z hz =>
    Filter.eventuallyEq_of_mem (uhp_open.mem_nhds hz) hF
  have hFw : ∀ w : ℍ, F (w : ℂ) = completion M w := fun w => by
    rw [hF _ w.im_pos, completionC_coe]
  -- smoothness
  have hsm : ContDiffOn ℝ ∞ F uhp := by
    have hN := (MockTheta.SeventeenFunctions.AdmissibleCompletion.nonhol_series.2.1 (nonholPart M)
      (MockTheta.SeventeenFunctions.nonholPart_typeN M)).1
    have hh : ContDiffOn ℝ ∞ M.holoPart {z : ℂ | 0 < z.im} :=
      ((MockTheta.SeventeenFunctions.shadow_explicit M).1.contDiffOn uhp_open).restrict_scalars ℝ
    have he : completionC M = fun z ↦ M.holoPart z + nonholPart M z := by
      funext z; unfold nonholPart; ring
    have h2 : ContDiffOn ℝ ∞ (completionC M) uhp := by rw [he]; exact hh.add hN
    exact h2.congr hF
  -- weight / multiplier
  have hwt : HasWeightMultiplier (1 / 2) (CongruenceSubgroup.Gamma M.levelK) nuTheta F := by
    intro g hg
    refine ⟨norm_nuTheta g, fun τ hτ => ?_⟩
    set w : ℍ := ⟨τ, hτ⟩
    have hw : (w : ℂ) = τ := rfl
    unfold slashR
    rw [← hw, mob_eq, hFw, hFw, (MockTheta.SeventeenFunctions.completion_level M).2.2.1 g hg w]
    have hc := cpow_sqrt (jAut_ne g w)
    have hjj : jAut g (w : ℂ) = (g 1 0 : ℂ) * (w : ℂ) + (g 1 1 : ℂ) := rfl
    rw [hjj] at hc ⊢
    rw [half_cast]
    linear_combination (nuTheta g * completion M w) * hc
  -- Laplacian
  have hlap : ∀ τ ∈ uhp, hyperbolicLaplacian (1 / 2) F τ = 0 := fun τ hτ => by
    rw [lap_congr (hev τ hτ)]
    exact (MockTheta.SeventeenFunctions.completion_harmonic M one_pos ⟨τ, hτ⟩).1
  -- cusps
  have hcusp : ∀ A : SL(2, ℤ), ∃ P : FinExpSum, CuspCondAt (1 / 2) F A P := by
    intro A
    obtain ⟨E, p, hneg, ε, y₀, C, hε, hy₀, hC, hb⟩ :=
      (MockTheta.SeventeenFunctions.completion_hasFinitePrincipalParts M one_pos).1 A
    have hinj : Function.Injective (fun ν : ℚ ↦ (ν : ℝ)) := Rat.cast_injective
    let P : FinExpSum :=
      ⟨E.image (fun ν : ℚ ↦ (ν : ℝ)),
        fun x ↦ if h : ∃ ν ∈ E, (ν : ℝ) = x then p (Classical.choose h) else 0,
        fun x hx => by
          obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
          exact_mod_cast hneg ν hν⟩
    have hevP : ∀ τ : ℂ, P.eval τ = ∑ ν ∈ E, p ν * ee ((ν : ℂ) * τ) := by
      intro τ
      show ∑ x ∈ E.image (fun ν : ℚ ↦ (ν : ℝ)), P.coeff x * ee ((x : ℂ) * τ) = _
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) := ⟨ν, hν, rfl⟩
      show (if h : ∃ ν' ∈ E, (ν' : ℝ) = (ν : ℝ) then p (Classical.choose h) else 0) *
        ee (((ν : ℝ) : ℂ) * τ) = _
      rw [dif_pos h]
      have hch : Classical.choose h = ν := hinj (Classical.choose_spec h).2
      rw [hch]; push_cast; rfl
    refine ⟨P, C, ε, max y₀ 1, hε, le_max_right _ _, fun τ hτ => ?_⟩
    have hτpos : 0 < τ.im := lt_of_lt_of_le hy₀ ((le_max_left _ _).trans hτ)
    set w : ℍ := ⟨τ, hτpos⟩
    have hw : (w : ℂ) = τ := rfl
    have hbw := hb w (by rw [hw]; exact (le_max_left _ _).trans hτ)
    rw [hw] at hbw
    rw [hevP]
    convert hbw using 3
    unfold slashR MockTheta.FifthOrderVector.Theta.slashHalf
    rw [← hw, mob_eq A w, hFw]
    congr 1
    have hc := cpow_sqrt (jAut_ne A w)
    have hjj : jAut A (w : ℂ) = (A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ) := rfl
    rw [hjj] at hc ⊢
    rw [half_cast]
    exact eq_inv_of_mul_eq_one_left hc
  have hP1 : F ∈ harmonicSpace (1 / 2) (CongruenceSubgroup.Gamma M.levelK) nuTheta :=
    ⟨hsm, hwt, hlap, hcusp⟩
  have := levelK_ne M
  have hΓ : (CongruenceSubgroup.Gamma M.levelK).FiniteIndex := inferInstance
  -- P2
  have hP2 : ∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0 := by
    obtain ⟨τ0, hτ0⟩ := MockTheta.SeventeenFunctions.shadow_ne_zero M
    refine ⟨τ0, τ0.im_pos, ?_⟩
    have hx := (MockTheta.SeventeenFunctions.shadow_explicit M).2.2.2.2 τ0
    have hxi : xiOperator (1 / 2) F τ0 = MockTheta.ThirdOrder.xiHalf (completionC M) τ0 := by
      unfold xiOperator MockTheta.ThirdOrder.xiHalf MockTheta.LerchSums.wirtingerUBar
      rw [(hev _ τ0.im_pos).fderiv_eq, Real.sqrt_eq_rpow]
    rw [hxi, hx]; exact hτ0
  -- P3
  have hP3 : ∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ - ee ((γ : ℂ) * τ) * (S (ee τ) - c)) r := by
    intro r
    obtain ⟨-, B, hB⟩ := MockTheta.SeventeenFunctions.nonholPart_radial_limit M r (K := 1) one_pos
    refine ⟨B, 1, one_pos, fun t ht0 ht1 => ?_⟩
    have hB' := hB t ht0 ht1.le
    have him : 0 < (((r : ℝ) : ℂ) + (t : ℂ) * I).im := by simpa using ht0
    have e : F (((r : ℝ) : ℂ) + (t : ℂ) * I) - ee ((γ : ℂ) * (((r : ℝ) : ℂ) + (t : ℂ) * I)) *
        (S (ee (((r : ℝ) : ℂ) + (t : ℂ) * I)) - c) =
        nonholPart M ((((1 : ℚ)) : ℂ) * (((r : ℚ) : ℂ) + (t : ℂ) * I)) := by
      rw [hF _ him, hS _ (ee_norm_lt him), hc, hγ]
      unfold nonholPart TwentyFn.holoPart
      push_cast; simp
    simpa only [e] using hB'
  have hM : DifferentiableOn ℂ S (Metric.ball 0 1) := by
    have hb : Metric.ball (0 : ℂ) 1 = {q : ℂ | ‖q‖ < 1} := by ext; simp
    rw [hb]
    exact (series_diff M).congr fun q hq => hS q hq
  refine ⟨⟨_, _, hΓ, hP1⟩, hP2, hP3, ?_⟩
  intro lam Γ' vg g hg c' a b hab
  have hP3' : ∀ r : ℚ, RadiallyBoundedAt
      (fun τ ↦ F τ - ee ((((γ : ℝ)) : ℂ) * τ) * (S (ee τ) - c)) r := by
    simpa only [Complex.ofReal_ratCast] using hP3
  obtain ⟨h1, h2, -, -⟩ := R3_all_seventeen hM (γ : ℝ) c hΓ hP1 hP2 hP3' hg c' hab
  exact ⟨h1, h2⟩


end R3F

namespace R3B

open MockTheta.LerchSums (sqrtBranch)
open MockTheta.SeventeenFunctions.ThirdLocal (thirdF)
open MockTheta.SeventeenFunctions (TwentyFn completion completionC)

private lemma thirdOrderEichler_zero_eq_two_Rab {τ : ℂ} (hτ : 0 < τ.im) :
    MockTheta.ThirdOrder.thirdOrderEichler τ 0 = 2 * LerchSums.Rab (1 / 6) 0 (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [Complex.mul_im]; linarith
  have hR := LerchSums.Rab_eq_periodIntegral (show (1 / 6 : ℝ) ∈ Set.Ioo 0 1 by norm_num) 0 h3τ
  rw [neg_zero] at hR
  have hsqrt_pos : ∀ x : ℝ, 0 < x → sqrtBranch (x : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
    rw [LerchSums.sqrtBranch, Complex.sqrt, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx.le, Real.sqrt_eq_rpow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
  have hV : MockTheta.LerchSums.verticalRayIntegral
      (fun z ↦ MockTheta.ThirdOrder.thirdOrderThetaTilde z 0 / sqrtBranch (-I * (z + τ)))
      (-starRingEnd ℂ τ) =
      -(1 / (Real.sqrt 3 : ℂ)) * MockTheta.LerchSums.verticalRayIntegral
        (fun z ↦ LerchSums.unaryTheta (1 / 6) 0 z / sqrtBranch (-I * (z + 3 * τ)))
        (-starRingEnd ℂ (3 * τ)) := by
    unfold MockTheta.LerchSums.verticalRayIntegral
    set g : ℝ → ℂ := fun s ↦ LerchSums.unaryTheta (1 / 6) 0 (-starRingEnd ℂ (3 * τ) + s * I) /
      sqrtBranch (-I * (-starRingEnd ℂ (3 * τ) + s * I + 3 * τ))
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (show (0 : ℝ) < 3 by norm_num)
    rw [mul_zero] at h3
    have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    have e1 : ∀ t ∈ Set.Ioi (0 : ℝ),
        MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 /
          sqrtBranch (-I * (-starRingEnd ℂ τ + t * I + τ)) =
        -(Real.sqrt 3 : ℂ) * g (3 * t) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      have hz : 0 < (-starRingEnd ℂ τ + t * I).im := by simp; linarith
      have htilde : MockTheta.ThirdOrder.thirdOrderThetaTilde (-starRingEnd ℂ τ + t * I) 0 =
          -LerchSums.unaryTheta (1 / 6) 0 (3 * (-starRingEnd ℂ τ + t * I)) := by
        have h1 := (MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta hz).2.1
        simp only [MockTheta.ThirdOrder.thirdOrderThetaTilde, Matrix.cons_val_zero]
        rw [h1]
        unfold MockTheta.ThirdOrder.Theta
        norm_num
      have r1 : -I * (-starRingEnd ℂ τ + t * I + τ) = ((2 * τ.im + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have r3 : -I * (-starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I + 3 * τ) =
          ((3 * (2 * τ.im + t) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have harg : 3 * (-starRingEnd ℂ τ + t * I) =
          -starRingEnd ℂ (3 * τ) + ((3 * t : ℝ) : ℂ) * I := by
        rw [map_mul, map_ofNat]; push_cast; ring
      simp only [g]
      rw [htilde, r1, r3, harg, hsqrt_pos _ (by positivity), hsqrt_pos _ (by positivity),
        Real.sqrt_mul (by norm_num)]
      have h2 : (0 : ℝ) < Real.sqrt (2 * τ.im + t) := Real.sqrt_pos.2 (by positivity)
      push_cast
      field_simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e1,
      MeasureTheory.integral_const_mul, h3, Complex.real_smul]
    have h33 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs3' : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    have key : (Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹ = 1 / (Real.sqrt 3 : ℂ) := by
      rw [eq_div_iff hs3']; linear_combination (1 / 3 : ℂ) * h33
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hmul : I * (-(Real.sqrt 3 : ℂ) * ((3 : ℂ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x)) =
        -((Real.sqrt 3 : ℂ) * (3 : ℂ)⁻¹) * (I * ∫ x in Set.Ioi (0 : ℝ), g x) := by ring
    rw [hmul, key]
  unfold MockTheta.ThirdOrder.thirdOrderEichler
  rw [hV, hR]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

private lemma H1_third_eq_hHat_f (τ : ℍ) : ThirdSeventhVectors.H1_third τ = ThirdSeventhVectors.Third.hHat_f τ := by
  have h1 := (ThirdSeventhVectors.Third.f_omega_principal.1 τ).1
  rw [thirdOrderEichler_zero_eq_two_Rab τ.im_pos, MockTheta.SeventeenFunctions.thirdOrder_f_eq_thirdF] at h1
  unfold ThirdSeventhVectors.H1_third
  linear_combination -h1

private lemma seventeen_completion_eq (M : SeventeenFn) (w : ℍ) :
    ThirdSeventhVectors.seventeenCompletion M w = completion (TwentyFn.ofSeventeen M) w := by
  cases M <;> simp only [ThirdSeventhVectors.seventeenCompletion, TwentyFn.ofSeventeen, completion,
    H1_third_eq_hHat_f]

private def toTwenty : WatsonFn → TwentyFn
  | .omega => .omega | .nu => .nu | .rho => .rho

private lemma watson_completion_eq (W : WatsonFn) (w : ℍ) :
    W.completion (w : ℂ) = completion (toTwenty W) w := by
  cases W
  · simp only [WatsonFn.completion, toTwenty, completion, ThirdSeventhVectors.Third.hHat_omega]
  · simp only [WatsonFn.completion, toTwenty, completion, ThirdSeventhVectors.Third.hHat_omega,
      ThirdSeventhVectors.Third.E_nu, MockTheta.FifthOrderVector.Theta.scaleUHP, UpperHalfPlane.coe_mk]
    rw [zpow_neg, div_eq_mul_inv]
    have h4 : (2 : ℂ) * (((2 : ℕ) : ℂ) * (w : ℂ)) = 4 * (w : ℂ) := by push_cast; ring
    rw [h4]; norm_cast
  · simp only [WatsonFn.completion, toTwenty, completion, ThirdSeventhVectors.Third.hHat_omega,
      ThirdSeventhVectors.Third.E_rho]
    ring

end R3B

open MockTheta.SeventeenFunctions (TwentyFn completion completionC) in
private theorem R3_for_seventeen' :
    (∀ M : SeventeenFn,
      let F : ℂ → ℂ := liftUHP (ThirdSeventhVectors.seventeenCompletion M)
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ -
        ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift)) r) ∧
      R3Conclusion M.series (M.gammaExp : ℝ) M.constShift) ∧
    (∀ W : WatsonFn,
      let F : ℂ → ℂ := W.completion
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ -
        ee ((W.gammaExp : ℂ) * τ) * W.series (ee τ)) r) ∧
      R3Conclusion W.series (W.gammaExp : ℝ) 0) := by
  refine ⟨fun M => ?_, fun W => ?_⟩
  · intro F
    refine R3F.twenty_main (TwentyFn.ofSeventeen M) F (fun z hz => ?_) M.series
      (fun q hq => (TwentyFn.series_ofSeventeen M hq).symm) M.constShift
      (by cases M <;> rfl) M.gammaExp (by cases M <;> rfl)
    have hz' : 0 < z.im := hz
    simp only [F, liftUHP, completionC, dif_pos hz']
    exact R3B.seventeen_completion_eq M ⟨z, hz'⟩
  · intro F
    have h := R3F.twenty_main (R3B.toTwenty W) F (fun z hz => ?_) W.series
      (fun q _ => by cases W <;> rfl) 0 (by cases W <;> rfl) W.gammaExp (by cases W <;> rfl)
    · simpa only [sub_zero] using h
    · have hz' : 0 < z.im := hz
      simp only [F, completionC, dif_pos hz']
      exact R3B.watson_completion_eq W ⟨z, hz'⟩


end R3Final

/-- **Corollary 9.7.2** (`p8:cor:final`). For each of Ramanujan's seventeen functions `M` (with
`γ`, `c_M` of `SeventeenFunctions` and `F = ĥ_M`) and for each of Watson's `ω, ν, ρ` (`c_M = 0`), conditions
(P1)–(P3) of row 9.7.1 hold for some subgroup of finite index and unitary multiplier, and hence
`M` satisfies (R3) in the normalised and in the unnormalised reading. -/
theorem R3_for_seventeen :
    (∀ M : SeventeenFn,
      let F : ℂ → ℂ := liftUHP (ThirdSeventhVectors.seventeenCompletion M)
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ -
        ee ((M.gammaExp : ℂ) * τ) * (M.series (ee τ) - M.constShift)) r) ∧
      R3Conclusion M.series (M.gammaExp : ℝ) M.constShift) ∧
    (∀ W : WatsonFn,
      let F : ℂ → ℂ := W.completion
      (∃ (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ), Γ.FiniteIndex ∧
        F ∈ harmonicSpace (1 / 2) Γ v) ∧
      (∃ τ ∈ uhp, xiOperator (1 / 2) F τ ≠ 0) ∧
      (∀ r : ℚ, RadiallyBoundedAt (fun τ ↦ F τ -
        ee ((W.gammaExp : ℂ) * τ) * W.series (ee τ)) r) ∧
      R3Conclusion W.series (W.gammaExp : ℝ) 0) := by
  exact R3_for_seventeen'

end MockTheta.HarmonicMaass
