import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder
import MockTheta.LerchSums.Lerch
import MockTheta.ThirdOrder.Defs
import MockTheta.ThirdOrder.MockFiniteSums
import MockTheta.SeventeenFunctions.CompanionHol
import MockTheta.BaileyChain.Bailey
import MockTheta.BaileyChain.ChiRelations
import MockTheta.HarmonicMaass.Defs
import MockTheta.FifthOrderVector.ThetaLaw

/-!
# Guarded, well-defined and formal versions

Counterparts for Chapters 2–9, 11 and 12 of the TeX.

Statements with domain guards, well-definedness certificates, formal power series versions and
bundled comparisons for the entries of `docs/KNOWN_DIFFERENCES.md` of the kinds `JUNK-VALUE`,
`TOTAL-FUNCTION` and `OTHER`, and guarded versions of `nuTheta` helpers of `FifthOrderVector` and `ThirdSeventhVectors`:
* guarded public counterparts `sc_slash_guarded` (to the private `FifthOrderVector.Fifth.sc_slash`) and
  `thetaLawProp_guarded`;
* the `JUNK-VALUE` entries `8.2.4`, `2.4.4`, `2.4.5`, `3.2.10`, `8.12.1`, `6.9.2`, `7.6.1`;
* the `TOTAL-FUNCTION` entry `3.1.3`;
* the `OTHER` entries `5.2.1`, `7.2.1`, `7.3.2`, `9.2.4`, `MockFull.1`.
The declarations live in the namespace `MockTheta.Extras.Guarded2`.

## Main declarations
* `gaussBinomPoly_aeval_eq` — row 8.2.4: Gaussian binomials as polynomials in `ℤ[X]`.
* `lerchMuWellDefined`, `lerchMu_prop14_guarded` — rows 2.4.4, 2.4.5: Zwegers' Proposition 1.4 with pole-free certificates.
* `chi0_chi1_rel_full_disk` — rows 8.12.1, 6.9.2, 7.6.1 on the whole disc.
* `qPochhammerInf_guarded` — row 3.1.3.
* `BaileyPairFPS`, `baileyPairFPS_to_complex`, `unitBaileyPairFPS_one` — row 5.2.1: formal Bailey pairs over `ℤ[[q]]` and the bridge to `ℂ`.
* `IsEulerianFPS`, `isEulerian_zero`, `isEulerian_one`, `isEulerian_countable` — row 7.2.1.
* `HarmonicMaassFormGuarded`, `HarmonicMaassFormGuarded_eq` — row 9.2.4 with group, character and finite-index guards.
* `isMockThetaFull_and_unnormalised_and_finiteSums_seventeen` — row `MockFull.1`.

## Numbered statements
None; this file adds counterparts of rows declared elsewhere. No existing declaration is modified.

Notes. Formal Bailey pairs here (`BaileyPairFPS`) are over `ℤ[[q]]` only; the TeX speaks of
"sequences of formal power series in `q`" and does not name the coefficient ring. The guards of `HarmonicMaassFormGuarded` are unused proof arguments, and its character
guard asks only for unitarity on units modulo `N`, not for a Dirichlet character (see `HarmonicMaass/DirichletCharacterSpaces.lean` for spaces with a Dirichlet character).
-/

open Complex Real Filter Topology Set
open scoped MatrixGroups UpperHalfPlane

namespace MockTheta.Extras.Guarded2

/-! ============================================================================
    Guarded `nuTheta` / `thetaLawProp` wrappers for `FifthOrderVector` and `ThirdSeventhVectors`
    ============================================================================ -/

section NuThetaAudit

open MockTheta.LerchSums (sqrtBranch)
open MockTheta.FifthOrderVector.Theta (nuTheta thetaLawProp theta_gamma0_four)

private lemma gamma0_four_odd_d_aux {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    Odd (γ 1 1) := by
  have hc4 : (4 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp ((CongruenceSubgroup.Gamma0_mem).mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  obtain ⟨k, hk⟩ := hc4
  have hnot : ¬ (2 : ℤ) ∣ γ 1 1 := by
    rintro ⟨m, hm⟩
    have h21 : (2 : ℤ) ∣ 1 :=
      ⟨γ 0 0 * m - γ 0 1 * (2 * k), by linear_combination -hdet + γ 0 0 * hm - γ 0 1 * hk⟩
    omega
  exact Int.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ hnot ⟨m, by omega⟩

/-- Guarded public counterpart to private `MockTheta.FifthOrderVector.Fifth.sc_slash`
(`FifthOrderVector/Congruence.lean:781`), carrying explicit `γ, γ' ∈ Γ₀(4)` guards and witnessing
oddness of both lower-right entries alongside the slash identity. -/
theorem sc_slash_guarded {F : ℍ → ℂ} {g : ℍ → ℍ} {γ γ' : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (hγ' : γ' ∈ CongruenceSubgroup.Gamma0 4)
    (hlaw : ∀ τ : ℍ, F (γ' • τ) = nuTheta γ' *
      sqrtBranch ((γ' 1 0 : ℂ) * (τ : ℂ) + (γ' 1 1 : ℂ)) * F τ)
    (hg : ∀ τ : ℍ, g (γ • τ) = γ' • g τ)
    (hj : ∀ τ : ℍ, (γ' 1 0 : ℂ) * ((g τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))
    (hν : nuTheta γ' = nuTheta γ) (τ : ℍ) :
    Odd (γ 1 1) ∧ Odd (γ' 1 1) ∧
      (sqrtBranch ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)))⁻¹ * F (g (γ • τ)) =
        nuTheta γ * F (g τ) := by
  refine ⟨gamma0_four_odd_d_aux hγ, gamma0_four_odd_d_aux hγ', ?_⟩
  have hs := MockTheta.LerchSums.sqrtBranch_ne_zero (MockTheta.LerchSums.j_ne_zero γ τ)
  rw [hg, hlaw, hj, hν]
  field_simp

/-- Guarded version of `thetaLawProp` restricting the predicate to `γ ∈ Γ₀(4)`. -/
def thetaLawProp_guarded (γ : SL(2, ℤ)) : Prop :=
  γ ∈ CongruenceSubgroup.Gamma0 4 ∧ thetaLawProp γ

/-- Every `γ ∈ Γ₀(4)` satisfies `thetaLawProp_guarded γ`. -/
theorem thetaLawProp_guarded_of_mem_Gamma0_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) :
    thetaLawProp_guarded γ :=
  ⟨hγ, theta_gamma0_four hγ⟩

end NuThetaAudit

/-! ============================================================================
    Row 8.2.4 (`gaussBinom_succ_left`): unconditional `ℤ[X]` Pascal
    recurrences and evaluation bridge for `BaileyChain.gaussBinomPoly`
    ============================================================================ -/

section Entry8_2_4

open MockTheta.BaileyChain (qPochhammer gaussBinom gaussBinomPoly gaussBinom_eq_aeval_poly)

@[simp]
theorem gaussBinomPoly_zero (N : ℕ) : gaussBinomPoly N 0 = 1 := by
  cases N <;> rfl

theorem gaussBinomPoly_of_gt {N k : ℕ} (hk : N < k) : gaussBinomPoly N k = 0 := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ N ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [gaussBinomPoly]
      rw [ih (by omega : N < k), ih (by omega : N < k + 1)]
      simp

@[simp]
theorem gaussBinomPoly_self (N : ℕ) : gaussBinomPoly N N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [gaussBinomPoly]
    rw [ih, gaussBinomPoly_of_gt (Nat.lt_succ_self N)]
    simp

/-- Unconditional first Pascal recurrence in `ℤ[X]` (no division, no `(q)_{N+1} ≠ 0` guard). -/
theorem gaussBinomPoly_succ_left (N k : ℕ) :
    gaussBinomPoly (N + 1) (k + 1) =
      gaussBinomPoly N k + Polynomial.X ^ (k + 1) * gaussBinomPoly N (k + 1) :=
  rfl

/-- Unconditional second Pascal recurrence in `ℤ[X]` (no division, no `(q)_{N+1} ≠ 0` guard). -/
theorem gaussBinomPoly_succ_right (N k : ℕ) :
    gaussBinomPoly (N + 1) (k + 1) =
      Polynomial.X ^ (N - k) * gaussBinomPoly N k + gaussBinomPoly N (k + 1) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussBinomPoly]
    | succ k => simp [gaussBinomPoly]
  | succ N ih =>
    rcases lt_trichotomy k (N + 1) with hlt | rfl | hgt
    · cases k with
      | zero =>
        have h0 := ih 0
        simp only [Nat.sub_zero, gaussBinomPoly_zero, mul_one] at h0
        calc
          gaussBinomPoly (N + 1 + 1) (0 + 1)
              = 1 + Polynomial.X * gaussBinomPoly (N + 1) 1 := by
                rw [gaussBinomPoly_succ_left, gaussBinomPoly_zero, pow_one]
          _ = 1 + Polynomial.X * (Polynomial.X ^ N + gaussBinomPoly N 1) := by rw [h0]
          _ = Polynomial.X ^ (N + 1) + (1 + Polynomial.X * gaussBinomPoly N 1) := by
                rw [pow_succ']; ring
          _ = Polynomial.X ^ (N + 1 - 0) * gaussBinomPoly (N + 1) 0 +
                gaussBinomPoly (N + 1) (0 + 1) := by
                rw [Nat.sub_zero, gaussBinomPoly_zero, mul_one,
                  gaussBinomPoly_succ_left N 0, gaussBinomPoly_zero, pow_one]
      | succ k =>
        have hkN : k < N := by omega
        have h1 : N + 1 - (k + 1) = N - k := by omega
        have hpow : (Polynomial.X : Polynomial ℤ) ^ (k + 2) * Polynomial.X ^ (N - (k + 1)) =
            Polynomial.X ^ (N - k) * Polynomial.X ^ (k + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        calc
          gaussBinomPoly (N + 1 + 1) (k + 1 + 1)
              = gaussBinomPoly (N + 1) (k + 1) +
                  Polynomial.X ^ (k + 2) * gaussBinomPoly (N + 1) (k + 2) :=
                gaussBinomPoly_succ_left (N + 1) (k + 1)
          _ = (Polynomial.X ^ (N - k) * gaussBinomPoly N k + gaussBinomPoly N (k + 1)) +
                Polynomial.X ^ (k + 2) *
                  (Polynomial.X ^ (N - (k + 1)) * gaussBinomPoly N (k + 1) +
                    gaussBinomPoly N (k + 2)) := by
                rw [ih k, ih (k + 1)]
          _ = Polynomial.X ^ (N - k) *
                (gaussBinomPoly N k + Polynomial.X ^ (k + 1) * gaussBinomPoly N (k + 1)) +
                (gaussBinomPoly N (k + 1) + Polynomial.X ^ (k + 2) * gaussBinomPoly N (k + 2)) := by
                linear_combination (gaussBinomPoly N (k + 1)) * hpow
          _ = Polynomial.X ^ (N + 1 - (k + 1)) * gaussBinomPoly (N + 1) (k + 1) +
                gaussBinomPoly (N + 1) (k + 1 + 1) := by
                rw [h1, ← gaussBinomPoly_succ_left N k, ← gaussBinomPoly_succ_left N (k + 1)]
    · rw [Nat.sub_self, pow_zero, one_mul, gaussBinomPoly_self (N + 2),
        gaussBinomPoly_self (N + 1), gaussBinomPoly_of_gt (Nat.lt_succ_self (N + 1)), add_zero]
    · rw [gaussBinomPoly_of_gt (Nat.succ_lt_succ hgt), gaussBinomPoly_of_gt hgt,
        gaussBinomPoly_of_gt (Nat.lt_succ_of_lt hgt), mul_zero, add_zero]

/-- Symmetry of Gaussian binomial polynomials in `ℤ[X]`. -/
theorem gaussBinomPoly_symm {N k : ℕ} (hk : k ≤ N) :
    gaussBinomPoly N (N - k) = gaussBinomPoly N k := by
  induction N generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ N ih =>
    cases k with
    | zero => simp [gaussBinomPoly_self, gaussBinomPoly_zero]
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · simp [gaussBinomPoly_self, gaussBinomPoly_zero]
      · have hsub1 : N + 1 - (k + 1) = (N - (k + 1)) + 1 := by omega
        have hsub2 : N - (N - (k + 1)) = k + 1 := by omega
        have hsub3 : N - k = (N - (k + 1)) + 1 := by omega
        rw [hsub1, gaussBinomPoly_succ_right N (N - (k + 1)), hsub2,
          ih (by omega : k + 1 ≤ N), ← hsub3, ih (by omega : k ≤ N),
          gaussBinomPoly_succ_left N k, add_comm]

/-- Both Pascal recurrences evaluated at EVERY `q : ℂ` (including roots of unity where `(q)_N = 0`). -/
theorem gaussBinomPoly_aeval_pascal (N k : ℕ) (q : ℂ) :
    Polynomial.aeval q (gaussBinomPoly (N + 1) (k + 1)) =
      Polynomial.aeval q (gaussBinomPoly N k) +
        q ^ (k + 1) * Polynomial.aeval q (gaussBinomPoly N (k + 1)) ∧
    Polynomial.aeval q (gaussBinomPoly (N + 1) (k + 1)) =
      q ^ (N - k) * Polynomial.aeval q (gaussBinomPoly N k) +
        Polynomial.aeval q (gaussBinomPoly N (k + 1)) := by
  constructor
  · rw [gaussBinomPoly_succ_left]; simp
  · rw [gaussBinomPoly_succ_right]; simp

/-- Away from `(q; q)_N = 0`, evaluation of `gaussBinomPoly N k` agrees with `BaileyChain.gaussBinom`. -/
theorem gaussBinomPoly_aeval_eq (N k : ℕ) {q : ℂ} (hq : qPochhammer q q N ≠ 0) :
    Polynomial.aeval q (gaussBinomPoly N k) = gaussBinom N k q :=
  (gaussBinom_eq_aeval_poly N k hq).symm

end Entry8_2_4

/-! ============================================================================
    Rows 2.4.4 & 2.4.5 (`lerchMu_*`, Zwegers Props. 1.4 & 1.5):
    well-definedness (non-vanishing denominators & summability) + guarded laws
    ============================================================================ -/

section Entries2_4_4_and_2_4_5

open MockTheta.LerchSums

/-- Explicit pole-free well-definedness of `lerchMu u v τ`:
`ϑ(v; τ) ≠ 0`, every series denominator `1 - e(nτ + u) ≠ 0`, and the defining bilateral series
is summable (no division-by-zero collapse). -/
def lerchMuWellDefined (u v τ : ℂ) : Prop :=
  jacobiTheta v τ ≠ 0 ∧
  (∀ n : ℤ, 1 - cexp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0) ∧
  Summable (fun n : ℤ ↦ lerchTerm n u v τ)

theorem lerchMuWellDefined_of_not_mem {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined u v τ := by
  refine ⟨?_, ?_, (lerchSeries_summable hτ hu).of_norm⟩
  · intro h0
    obtain ⟨n, m, hnm⟩ := (jacobiTheta_eq_zero_iff v τ hτ).mp h0
    exact hv ⟨n, m, hnm⟩
  · intro n hden
    have hexp : cexp (2 * π * I * n * τ + 2 * π * I * u) = 1 := (sub_eq_zero.mp hden).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
    have hlin : (n : ℂ) * τ + u = m := by
      apply mul_left_cancel₀ h2pi
      linear_combination hm
    exact hu ⟨-n, m, by push_cast; linear_combination hlin⟩

private lemma add_one_not_mem_lattice {w τ : ℂ} (hw : w ∉ lattice τ) : w + 1 ∉ lattice τ := by
  rintro ⟨n, m, h⟩
  exact hw ⟨n, m - 1, by push_cast; linear_combination h⟩

private lemma add_tau_not_mem_lattice {w τ : ℂ} (hw : w ∉ lattice τ) : w + τ ∉ lattice τ := by
  rintro ⟨n, m, h⟩
  exact hw ⟨n - 1, m, by push_cast; linear_combination h⟩

private lemma neg_not_mem_lattice {w τ : ℂ} (hw : w ∉ lattice τ) : -w ∉ lattice τ := by
  rintro ⟨n, m, h⟩
  exact hw ⟨-n, -m, by push_cast; linear_combination -h⟩

private lemma not_mem_lattice_tau_add_one {w τ : ℂ} (hw : w ∉ lattice τ) :
    w ∉ lattice (τ + 1) := by
  rintro ⟨n, m, h⟩
  exact hw ⟨n, n + m, by push_cast; linear_combination h⟩

private lemma im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]; ring
  rw [this]
  exact div_pos hτ hns

private lemma div_tau_not_mem_lattice_S {w τ : ℂ} (hτ : 0 < τ.im) (hw : w ∉ lattice τ) :
    w / τ ∉ lattice (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  rintro ⟨n, m, h⟩
  apply hw
  refine ⟨m, -n, ?_⟩
  have hmul := congrArg (· * τ) h
  field_simp [hτ0] at hmul
  push_cast
  linear_combination hmul

/-- Guarded Proposition 2.4.4(1): `u, v ∉ Λ` certifies pole-free well-definedness on both sides
together with `μ(u + 1, v; τ) = -μ(u, v; τ)`. -/
theorem lerchMu_add_one_left_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined (u + 1) v τ ∧ lerchMuWellDefined u v τ ∧
      lerchMu (u + 1) v τ = -lerchMu u v τ :=
  ⟨lerchMuWellDefined_of_not_mem hτ (add_one_not_mem_lattice hu) hv,
   lerchMuWellDefined_of_not_mem hτ hu hv,
   lerchMu_add_one_left hτ hu hv⟩

/-- Guarded Proposition 2.4.4(2): `u, v ∉ Λ` certifies pole-free well-definedness on both sides
together with `μ(u, v + 1; τ) = -μ(u, v; τ)`. -/
theorem lerchMu_add_one_right_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined u (v + 1) τ ∧ lerchMuWellDefined u v τ ∧
      lerchMu u (v + 1) τ = -lerchMu u v τ :=
  ⟨lerchMuWellDefined_of_not_mem hτ hu (add_one_not_mem_lattice hv),
   lerchMuWellDefined_of_not_mem hτ hu hv,
   lerchMu_add_one_right hτ hu hv⟩

/-- Guarded Proposition 2.4.4(5): `u, v ∉ Λ` certifies pole-free well-definedness on both sides
together with `μ(-u, -v; τ) = μ(u, v; τ)`. -/
theorem lerchMu_neg_neg_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined (-u) (-v) τ ∧ lerchMuWellDefined u v τ ∧
      lerchMu (-u) (-v) τ = lerchMu u v τ :=
  ⟨lerchMuWellDefined_of_not_mem hτ (neg_not_mem_lattice hu) (neg_not_mem_lattice hv),
   lerchMuWellDefined_of_not_mem hτ hu hv,
   lerchMu_neg_neg hτ hu hv⟩

/-- Guarded bundle of Zwegers Proposition 1.4 (Row 2.4.4): every hypothesis `hτ`, `hu`, `hv` is
genuinely witnessed via `lerchMuWellDefined` (non-vanishing `ϑ`-denominator, non-vanishing series
denominators `1 - e(nτ + u)`, and absolute convergence) alongside all 8 parts of Prop. 1.4. -/
theorem lerchMu_prop14_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined u v τ ∧
    (lerchMuWellDefined (u + 1) v τ ∧ lerchMu (u + 1) v τ = -lerchMu u v τ) ∧
    (lerchMuWellDefined u (v + 1) τ ∧ lerchMu u (v + 1) τ = -lerchMu u v τ) ∧
    (lerchMuWellDefined (u + τ) v τ ∧
      lerchMu u v τ + cexp (-2 * π * I * (u - v) - π * I * τ) * lerchMu (u + τ) v τ =
        -I * cexp (-π * I * (u - v) - π * I * τ / 4)) ∧
    (lerchMuWellDefined (u + τ) (v + τ) τ ∧ lerchMu (u + τ) (v + τ) τ = lerchMu u v τ) ∧
    (lerchMuWellDefined (-u) (-v) τ ∧ lerchMu (-u) (-v) τ = lerchMu u v τ) ∧
    (MeromorphicOn (fun w ↦ lerchMu w v τ) Set.univ ∧
      DifferentiableOn ℂ (fun w ↦ lerchMu w v τ) (lattice τ)ᶜ ∧
      DifferentiableOn ℂ (fun w ↦ lerchMu u w τ) (lattice τ)ᶜ) ∧
    (∀ z : ℂ, u + z ∉ lattice τ → v + z ∉ lattice τ →
      lerchMuWellDefined (u + z) (v + z) τ ∧
      lerchMu (u + z) (v + z) τ - lerchMu u v τ =
        1 / (2 * π * I) *
          (deriv (fun w ↦ jacobiTheta w τ) 0 * jacobiTheta (u + v + z) τ * jacobiTheta z τ /
            (jacobiTheta u τ * jacobiTheta v τ * jacobiTheta (u + z) τ *
              jacobiTheta (v + z) τ))) ∧
    (lerchMuWellDefined v u τ ∧ lerchMu v u τ = lerchMu u v τ) := by
  refine ⟨lerchMuWellDefined_of_not_mem hτ hu hv,
    ⟨lerchMuWellDefined_of_not_mem hτ (add_one_not_mem_lattice hu) hv,
      lerchMu_add_one_left hτ hu hv⟩,
    ⟨lerchMuWellDefined_of_not_mem hτ hu (add_one_not_mem_lattice hv),
      lerchMu_add_one_right hτ hu hv⟩,
    ⟨lerchMuWellDefined_of_not_mem hτ (add_tau_not_mem_lattice hu) hv,
      lerchMu_add_tau_left hτ hu hv⟩,
    ⟨lerchMuWellDefined_of_not_mem hτ (add_tau_not_mem_lattice hu) (add_tau_not_mem_lattice hv),
      lerchMu_add_tau_add_tau hτ hu hv⟩,
    ⟨lerchMuWellDefined_of_not_mem hτ (neg_not_mem_lattice hu) (neg_not_mem_lattice hv),
      lerchMu_neg_neg hτ hu hv⟩,
    ⟨lerchMu_meromorphicOn hτ hv, lerchMu_differentiableOn_u hτ hv,
      lerchMu_differentiableOn_v hτ hu⟩,
    fun z huz hvz ↦ ⟨lerchMuWellDefined_of_not_mem hτ huz hvz,
      lerchMu_add_add_sub hτ hu hv huz hvz⟩,
    ⟨lerchMuWellDefined_of_not_mem hτ hv hu, lerchMu_symm hτ hu hv⟩⟩

/-- Guarded Proposition 2.4.5(1) (`T`-law of `μ`): `hu, hv` are genuinely used to certify
pole-free well-definedness of `μ(u, v; τ + 1)` and `μ(u, v; τ)`. -/
theorem lerchMu_tau_add_one_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined u v (τ + 1) ∧ lerchMuWellDefined u v τ ∧
      lerchMu u v (τ + 1) = cexp (-π * I / 4) * lerchMu u v τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  exact ⟨lerchMuWellDefined_of_not_mem hτ1 (not_mem_lattice_tau_add_one hu)
      (not_mem_lattice_tau_add_one hv),
    lerchMuWellDefined_of_not_mem hτ hu hv,
    lerchMu_tau_add_one hτ hu hv⟩

/-- Clean hypothesis-minimized version of `lerchMu_tau_add_one` dropping unused `hu, hv`
(valid unconditionally on `ℍ` as a totalized identity, since `jacobiTheta_tau_add_one` and
`lerchSeries_tau_add_one` hold for all `u, v : ℂ`). -/
theorem lerchMu_tau_add_one_clean {u v τ : ℂ} (hτ : 0 < τ.im) :
    lerchMu u v (τ + 1) = cexp (-π * I / 4) * lerchMu u v τ := by
  by_cases hu : u ∈ lattice τ
  · -- Prove directly without `hu, hv` using `lerchMu` unfolding
    unfold lerchMu
    have hL : lerchSeries u v (τ + 1) = lerchSeries u v τ := by
      unfold lerchSeries
      refine tsum_congr fun n ↦ ?_
      unfold lerchTerm
      have h1 : cexp (π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v) =
          cexp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := by
        have heven : ∃ k : ℤ, n ^ 2 + n = 2 * k := by
          rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
          · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
        obtain ⟨k, hk⟩ := heven
        have harg : π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v =
            (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) +
              (k : ℂ) * (2 * π * I) := by
          have hkC : (n : ℂ) ^ 2 + n = 2 * (k : ℂ) := by exact_mod_cast hk
          linear_combination (π * I) * hkC
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : cexp (2 * π * I * n * (τ + 1) + 2 * π * I * u) =
          cexp (2 * π * I * n * τ + 2 * π * I * u) := by
        have harg : 2 * π * I * n * (τ + 1) + 2 * π * I * u =
            (2 * π * I * n * τ + 2 * π * I * u) + (n : ℂ) * (2 * π * I) := by ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2]
    rw [hL, jacobiTheta_tau_add_one v τ hτ]
    have he : cexp (-π * I / 4) * cexp (π * I / 4) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have he0 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
    rw [show cexp (π * I * u) / (cexp (π * I / 4) * jacobiTheta v τ) * lerchSeries u v τ =
        (cexp (-π * I / 4) * cexp (π * I / 4)) *
          (cexp (π * I * u) / (cexp (π * I / 4) * jacobiTheta v τ) * lerchSeries u v τ) by
        rw [he, one_mul]]
    field_simp
  · by_cases hv : v ∈ lattice τ
    · have hθ0 : jacobiTheta v τ = 0 := (jacobiTheta_eq_zero_iff v τ hτ).2 hv
      have hθ1 : jacobiTheta v (τ + 1) = 0 := by
        rw [jacobiTheta_tau_add_one v τ hτ, hθ0, mul_zero]
      simp [lerchMu, hθ0, hθ1]
    · exact lerchMu_tau_add_one hτ hu hv

/-- Guarded Proposition 2.4.5(2) (`S`-law of `μ`): certifies pole-free well-definedness of both
`μ(u/τ, v/τ; -1/τ)` and `μ(u, v; τ)` alongside the modular transformation law. -/
theorem lerchMu_S_guarded {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : u ∉ lattice τ) (hv : v ∉ lattice τ) :
    lerchMuWellDefined (u / τ) (v / τ) (-1 / τ) ∧ lerchMuWellDefined u v τ ∧
      1 / sqrtBranch (-I * τ) * cexp (π * I * (u - v) ^ 2 / τ) *
          lerchMu (u / τ) (v / τ) (-1 / τ) + lerchMu u v τ =
        1 / (2 * I) * mordellH (u - v) τ :=
  ⟨lerchMuWellDefined_of_not_mem (im_neg_inv_pos hτ)
      (div_tau_not_mem_lattice_S hτ hu) (div_tau_not_mem_lattice_S hτ hv),
   lerchMuWellDefined_of_not_mem hτ hu hv,
   lerchMu_S hτ hu hv⟩

end Entries2_4_4_and_2_4_5

/-! ============================================================================
    Row 3.2.10 (`ThirdOrder.g3`, `g3Term`, `g3_summable`):
    well-definedness certifying non-vanishing denominators & summability
    ============================================================================ -/

section Entry3_2_10

open MockTheta.ThirdOrder (g3Term g3 g3_summable)
open MockTheta.BaileyChain (qPochhammerInf qPochhammerInf_self_ne_zero)

/-- Guarded version of Row 3.2.10 (`g3_summable`): genuinely uses `hζ : ∀ n : ℤ, ζ ≠ q ^ n`
to certify that NO pole denominator `1 - ζ q^n` or `1 - ζ⁻¹ q^n` vanishes (zero `0 / 0`
collapse), alongside `Summable (g3Term ζ q)`, `Summable (fun n ↦ ‖g3Term ζ q n‖)`, and
`(q; q)_∞ ≠ 0`. -/
theorem g3_summable_wellDefined {ζ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hζ0 : ζ ≠ 0) (hζ : ∀ n : ℤ, ζ ≠ q ^ n) :
    Summable (g3Term ζ q) ∧
    Summable (fun n : ℤ ↦ ‖g3Term ζ q n‖) ∧
    qPochhammerInf q q ≠ 0 ∧
    (∀ n : ℤ, 1 - ζ * q ^ n ≠ 0 ∧ 1 - ζ⁻¹ * q ^ n ≠ 0) := by
  have hq : q ≠ 0 := norm_pos_iff.mp hq0
  have hnorm := g3_summable hq0 hq1 hζ0 hζ
  refine ⟨hnorm.of_norm, hnorm, qPochhammerInf_self_ne_zero hq1, fun n ↦ ⟨?_, ?_⟩⟩
  · intro h0
    have hmul : ζ * q ^ n = 1 := (sub_eq_zero.mp h0).symm
    have hqn : q ^ n ≠ 0 := zpow_ne_zero n hq
    apply hζ (-n)
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left hmul
  · intro h0
    have hmul : ζ⁻¹ * q ^ n = 1 := (sub_eq_zero.mp h0).symm
    apply hζ n
    have := congrArg (ζ * ·) hmul
    simp only [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul, mul_one] at this
    exact this.symm

end Entry3_2_10

/-! ============================================================================
    Rows 8.12.1, 6.9.2, 7.6.1 (`FifthOrder.Fifth.chi0_rel`, `chi1_rel`):
    analytic extension of `q⁻¹ φ₁(-q)` across the removable singularity at `q = 0`
    ============================================================================ -/

section Entries8_12_1_6_9_2_7_6_1

open MockTheta.BaileyChain (qPochhammer)
open MockTheta.SeventeenFunctions.Fifth (F0 F1 phi0 phi1 chi0 chi1 companionHol)

/-- Analytic power series representing `q⁻¹ φ₁(-q)` on the entire open unit disc `‖q‖ < 1`,
including the removable singularity at `q = 0` where its value is `-1`. -/
noncomputable def phi1NegDivQ (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ (n ^ 2 + 2 * n) * qPochhammer q (q ^ 2) n

theorem phi1NegDivQ_zero : phi1NegDivQ 0 = -1 := by
  unfold phi1NegDivQ
  rw [tsum_eq_single 0]
  · simp [qPochhammer]
  · intro n hn
    have hpos : n ^ 2 + 2 * n ≠ 0 := by positivity
    rw [zero_pow hpos, mul_zero, zero_mul]

/-- For every `q ≠ 0`, `phi1NegDivQ q = q⁻¹ * phi1 (-q)`. -/
theorem phi1NegDivQ_eq {q : ℂ} (hq : q ≠ 0) :
    phi1NegDivQ q = q⁻¹ * phi1 (-q) := by
  have hmul : q * phi1NegDivQ q = phi1 (-q) := by
    unfold phi1NegDivQ phi1
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hneg_sq : (-q) ^ 2 = q ^ 2 := neg_sq q
    have hneg_neg : -(-q) = q := neg_neg q
    rw [hneg_neg, hneg_sq]
    have hpow : (-q) ^ ((n + 1) ^ 2) = q * ((-1 : ℂ) ^ (n + 1) * q ^ (n ^ 2 + 2 * n)) := by
      have hexp : (n + 1) ^ 2 = (n ^ 2 + 2 * n) + 1 := by ring
      have hsign : (-1 : ℂ) ^ (n ^ 2 + 2 * n + 1) = (-1 : ℂ) ^ (n + 1) := by
        have hpar : Even (n ^ 2 + n) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨2 * k ^ 2 + k, by ring⟩
          · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
        obtain ⟨k, hk⟩ := hpar
        have hsum : n ^ 2 + 2 * n + 1 = (n + 1) + 2 * k := by omega
        rw [hsum, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [neg_eq_neg_one_mul, mul_pow, hexp, hsign, pow_succ]
      ring
    rw [hpow]
    ring
  rw [← hmul, inv_mul_cancel_left₀ hq]

/-- Full-disc `chi1_rel` (rows `8.12.1`, `6.9.2`, `7.6.1`): holds for ALL `q : ℂ` with `‖q‖ < 1`,
INCLUDING `q = 0` (where `χ₁(0) = 1`, `2 F₁(0) = 2`, and `phi1NegDivQ 0 = -1`). -/
theorem chi1_rel_full_disk {q : ℂ} (hq : ‖q‖ < 1) :
    chi1 q = 2 * F1 q + phi1NegDivQ q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [MockTheta.SeventeenFunctions.Fifth.chi1_at_zero, MockTheta.SeventeenFunctions.Fifth.F1_at_zero, phi1NegDivQ_zero]
    norm_num
  · rw [phi1NegDivQ_eq hq0]
    exact MockTheta.FifthOrder.Fifth.chi1_rel (norm_pos_iff.mpr hq0) hq

/-- Identification of `phi1NegDivQ` with `F₁ - companionHol .F1` on the entire open unit disc. -/
theorem phi1NegDivQ_eq_sub_companionHol {q : ℂ} (hq : ‖q‖ < 1) :
    phi1NegDivQ q = F1 q - companionHol .F1 q := by
  unfold companionHol
  have h := chi1_rel_full_disk hq
  linear_combination -h

/-- `phi1NegDivQ` is holomorphic on the entire open unit disc `‖q‖ < 1`. -/
theorem phi1NegDivQ_differentiableOn :
    DifferentiableOn ℂ phi1NegDivQ {q : ℂ | ‖q‖ < 1} := by
  have hF : DifferentiableOn ℂ F1 {q : ℂ | ‖q‖ < 1} :=
    (MockTheta.SeventeenFunctions.seventeen_are_RamanujanMock .F1).2.1
  have hC : DifferentiableOn ℂ (companionHol .F1) {q : ℂ | ‖q‖ < 1} :=
    MockTheta.SeventeenFunctions.Fifth.companionHol_F1_chi1_differentiableOn.1
  exact (hF.sub hC).congr fun q hq ↦ phi1NegDivQ_eq_sub_companionHol hq

/-- Bundled full-disc Watson relations `χ₀` and `χ₁` for ALL `‖q‖ < 1` (including `q = 0`). -/
theorem chi0_chi1_rel_full_disk {q : ℂ} (hq : ‖q‖ < 1) :
    chi0 q = 2 * F0 q - phi0 (-q) ∧ chi1 q = 2 * F1 q + phi1NegDivQ q :=
  ⟨MockTheta.FifthOrder.Fifth.chi0_rel hq, chi1_rel_full_disk hq⟩

end Entries8_12_1_6_9_2_7_6_1

/-! ============================================================================
    Row 3.1.3 (`qPochhammer`, `qPochhammerInf`):
    guarded infinite `q`-Pochhammer convergence & non-vanishing bundle
    ============================================================================ -/

section Entry3_1_3

open MockTheta.BaileyChain

/-- Guarded wrapper for `qPochhammerInf a q` on `‖q‖ < 1`: certifies unconditional
multipliability, `HasProd`, convergence of finite partial products `(a; q)_n → (a; q)_∞`,
and non-vanishing when no factor vanishes. -/
theorem qPochhammerInf_guarded {a q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ ↦ 1 - a * q ^ n) ∧
    HasProd (fun n : ℕ ↦ 1 - a * q ^ n) (qPochhammerInf a q) ∧
    Tendsto (fun n : ℕ ↦ qPochhammer a q n) atTop (𝓝 (qPochhammerInf a q)) ∧
    ((∀ n : ℕ, a * q ^ n ≠ 1) → qPochhammerInf a q ≠ 0) :=
  ⟨multipliable_qPochhammerInf a hq,
   (multipliable_qPochhammerInf a hq).hasProd,
   tendsto_qPochhammer_qPochhammerInf a hq,
   fun ha ↦ qPochhammerInf_ne_zero hq ha⟩

end Entry3_1_3

/-! ============================================================================
    Row 5.2.1 (`BaileyChain.BaileyPair`):
    formal power series `BaileyPairFPS` over `PowerSeries ℤ` + bridge to `ℂ`
    and instantiation on the unit Bailey pair (over `ℤ[[q]]` only; the TeX does not
    name the coefficient ring)
    ============================================================================ -/

section Entry5_2_1

open MockTheta.BaileyChain (qPochhammer BaileyPair unitAlpha unitBeta unitBaileyPair
  qPochhammer_ne_zero qPochhammer_self_ne_zero)

/-- Finite `q`-Pochhammer symbol `(x; q)_n` in the formal power series ring `ℤ[[q]]`. -/
noncomputable def qPochhammerFPS (x q : PowerSeries ℤ) (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range n, (1 - x * q ^ k)

/-- For any `a : PowerSeries ℤ` and `n : ℕ`, `(a X; X)_n` has constant term `1` and is therefore
a unit in `PowerSeries ℤ`. -/
theorem qPochhammerFPS_mul_X_isUnit (a : PowerSeries ℤ) (n : ℕ) :
    IsUnit (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hc : PowerSeries.constantCoeff (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X n) = 1 := by
    unfold qPochhammerFPS
    rw [map_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp [PowerSeries.constantCoeff_X]
  rw [hc]
  exact isUnit_one

theorem qPochhammerFPS_self_isUnit (n : ℕ) :
    IsUnit (qPochhammerFPS PowerSeries.X PowerSeries.X n) := by
  simpa using qPochhammerFPS_mul_X_isUnit 1 n

/-- Formal power series Bailey pair over `PowerSeries ℤ` (`p4:def:bailey`):
`β_n = ∑_{r=0}^n α_r ((X; X)_{n-r} (a X; X)_{n+r})⁻¹` in `ℤ[[X]]`, where every denominator is a
unit in `PowerSeries ℤ`. Formal Bailey pairs here are over `ℤ[[q]]` only: the TeX (row 5.2.1,
l. 10747–10760) speaks of sequences of formal power series in `q` and does not name the
coefficient ring, so pairs with rational or complex coefficients are not covered. -/
noncomputable def BaileyPairFPS (a : PowerSeries ℤ) (α β : ℕ → PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, β n =
    ∑ r ∈ Finset.range (n + 1),
      α r *
        Ring.inverse
          (qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r))

/-- Denominator-cleared characterization of `BaileyPairFPS` in `PowerSeries ℤ` (no inverses). -/
theorem baileyPairFPS_iff_cleared (a : PowerSeries ℤ) (α β : ℕ → PowerSeries ℤ) :
    BaileyPairFPS a α β ↔
      ∀ n : ℕ,
        qPochhammerFPS PowerSeries.X PowerSeries.X n *
          qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n) * β n =
        ∑ r ∈ Finset.range (n + 1),
          α r *
            ((∏ k ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ k)) *
             (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - (a * PowerSeries.X) * PowerSeries.X ^ k))) := by
  have hsplit : ∀ (x : PowerSeries ℤ) {m N : ℕ}, m ≤ N →
      qPochhammerFPS x PowerSeries.X N =
        qPochhammerFPS x PowerSeries.X m *
          ∏ k ∈ Finset.Ico m N, (1 - x * PowerSeries.X ^ k) := by
    intro x m N hm
    unfold qPochhammerFPS
    rw [← Finset.prod_range_mul_prod_Ico _ hm]
  constructor
  · intro h n
    rw [h n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := hsplit PowerSeries.X (Nat.sub_le n r)
    have h2 := hsplit (a * PowerSeries.X) (by omega : n + r ≤ 2 * n)
    set d : PowerSeries ℤ :=
      qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
        qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r)
    have hd : IsUnit d :=
      (qPochhammerFPS_self_isUnit (n - r)).mul (qPochhammerFPS_mul_X_isUnit a (n + r))
    calc
      qPochhammerFPS PowerSeries.X PowerSeries.X n *
          qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n) *
          (α r * Ring.inverse d)
          = α r *
              ((∏ k ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ k)) *
               (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - (a * PowerSeries.X) * PowerSeries.X ^ k))) *
              (d * Ring.inverse d) := by
            rw [h1, h2]; simp only [d]; ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hd, mul_one]
  · intro h n
    have hD : IsUnit (qPochhammerFPS PowerSeries.X PowerSeries.X n *
        qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n)) :=
      (qPochhammerFPS_self_isUnit n).mul (qPochhammerFPS_mul_X_isUnit a (2 * n))
    apply hD.mul_left_cancel
    rw [h n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := hsplit PowerSeries.X (Nat.sub_le n r)
    have h2 := hsplit (a * PowerSeries.X) (by omega : n + r ≤ 2 * n)
    set d : PowerSeries ℤ :=
      qPochhammerFPS PowerSeries.X PowerSeries.X (n - r) *
        qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (n + r)
    have hd : IsUnit d :=
      (qPochhammerFPS_self_isUnit (n - r)).mul (qPochhammerFPS_mul_X_isUnit a (n + r))
    calc
      α r *
          ((∏ k ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ k)) *
           (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - (a * PowerSeries.X) * PowerSeries.X ^ k)))
          = α r *
              ((∏ k ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ k)) *
               (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - (a * PowerSeries.X) * PowerSeries.X ^ k))) *
              (d * Ring.inverse d) := by rw [Ring.mul_inverse_cancel _ hd, mul_one]
      _ = qPochhammerFPS PowerSeries.X PowerSeries.X n *
            qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n) *
            (α r * Ring.inverse d) := by
          rw [h1, h2]; simp only [d]; ring

/-- Complex evaluation of a formal power series `f ∈ ℤ[[q]]` at `q : ℂ`. -/
noncomputable def evalFPSInt (f : PowerSeries ℤ) (q : ℂ) : ℂ :=
  ∑' k : ℕ, (f.coeff k : ℂ) * q ^ k

private lemma evalFPSInt_summable_of_poly (P : Polynomial ℤ) (q : ℂ) :
    Summable (fun k : ℕ ↦ ‖(((P : PowerSeries ℤ).coeff k : ℂ) * q ^ k)‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun k hk ↦ ?_
  have hgt : P.natDegree < k := by
    simp only [Finset.mem_range, not_lt] at hk; omega
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  simp

private lemma evalFPSInt_coe_poly (P : Polynomial ℤ) (q : ℂ) :
    evalFPSInt (P : PowerSeries ℤ) q = Polynomial.aeval q P := by
  unfold evalFPSInt
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coeff_coe]
  · intro k hk
    have hgt : P.natDegree < k := by
      simp only [Finset.mem_range, not_lt] at hk; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

private lemma evalFPSInt_add {f g : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖))
    (hg : Summable (fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)) :
    evalFPSInt (f + g) q = evalFPSInt f q + evalFPSInt g q := by
  unfold evalFPSInt
  simp_rw [map_add, Int.cast_add, add_mul]
  exact hf.of_norm.tsum_add hg.of_norm

private lemma evalFPSInt_summable_add {f g : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖))
    (hg : Summable (fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)) :
    Summable (fun k : ℕ ↦ ‖((f + g).coeff k : ℂ) * q ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hf.add hg)
  rw [map_add, Int.cast_add, add_mul]
  exact norm_add_le _ _

private lemma evalFPSInt_summable_mul {f g : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖))
    (hg : Summable (fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)) :
    Summable (fun k : ℕ ↦ ‖((f * g).coeff k : ℂ) * q ^ k‖) := by
  have hprod : Summable (fun k : ℕ ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      ‖(f.coeff p.1 : ℂ) * q ^ p.1‖ * ‖(g.coeff p.2 : ℂ) * q ^ p.2‖) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖)
      (g := fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hprod
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  calc
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ((f.coeff p.1 * g.coeff p.2 : ℤ) : ℂ) * q ^ k‖
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            ‖((f.coeff p.1 * g.coeff p.2 : ℤ) : ℂ) * q ^ k‖ :=
          norm_sum_le _ _
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ‖(f.coeff p.1 : ℂ) * q ^ p.1‖ * ‖(g.coeff p.2 : ℂ) * q ^ p.2‖ := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hadd : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hadd, pow_add, Int.cast_mul, ← norm_mul]
        congr 1; ring

private lemma evalFPSInt_mul {f g : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖))
    (hg : Summable (fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)) :
    evalFPSInt (f * g) q = evalFPSInt f q * evalFPSInt g q := by
  unfold evalFPSInt
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun k ↦ ?_
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hadd, pow_add, Int.cast_mul]; ring

private lemma evalFPSInt_one (q : ℂ) : evalFPSInt 1 q = 1 := by
  simpa using evalFPSInt_coe_poly 1 q

private lemma evalFPSInt_X (q : ℂ) : evalFPSInt PowerSeries.X q = q := by
  simpa using evalFPSInt_coe_poly Polynomial.X q

private lemma evalFPSInt_summable_one (q : ℂ) :
    Summable (fun k : ℕ ↦ ‖((1 : PowerSeries ℤ).coeff k : ℂ) * q ^ k‖) := by
  simpa using evalFPSInt_summable_of_poly 1 q

private lemma evalFPSInt_summable_X (q : ℂ) :
    Summable (fun k : ℕ ↦ ‖((PowerSeries.X : PowerSeries ℤ).coeff k : ℂ) * q ^ k‖) := by
  simpa using evalFPSInt_summable_of_poly Polynomial.X q

private lemma evalFPSInt_summable_neg {f : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖)) :
    Summable (fun k : ℕ ↦ ‖((-f).coeff k : ℂ) * q ^ k‖) := by
  simpa [neg_mul] using hf

private lemma evalFPSInt_sub {f g : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖))
    (hg : Summable (fun k : ℕ ↦ ‖(g.coeff k : ℂ) * q ^ k‖)) :
    evalFPSInt (f - g) q = evalFPSInt f q - evalFPSInt g q := by
  rw [sub_eq_add_neg, evalFPSInt_add hf (evalFPSInt_summable_neg hg), sub_eq_add_neg]
  congr 1
  unfold evalFPSInt
  simp [neg_mul, tsum_neg]

private lemma evalFPSInt_summable_pow {f : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖)) (m : ℕ) :
    Summable (fun k : ℕ ↦ ‖((f ^ m).coeff k : ℂ) * q ^ k‖) := by
  induction m with
  | zero => simpa using evalFPSInt_summable_one q
  | succ m ih => rw [pow_succ]; exact evalFPSInt_summable_mul ih hf

private lemma evalFPSInt_pow {f : PowerSeries ℤ} {q : ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖(f.coeff k : ℂ) * q ^ k‖)) (m : ℕ) :
    evalFPSInt (f ^ m) q = (evalFPSInt f q) ^ m := by
  induction m with
  | zero => simpa using evalFPSInt_one q
  | succ m ih => rw [pow_succ, pow_succ, evalFPSInt_mul (evalFPSInt_summable_pow hf m) hf, ih]

private lemma evalFPSInt_summable_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℤ)
    {q : ℂ} (hF : ∀ i ∈ s, Summable (fun k : ℕ ↦ ‖((F i).coeff k : ℂ) * q ^ k‖)) :
    Summable (fun k : ℕ ↦ ‖((∏ i ∈ s, F i).coeff k : ℂ) * q ^ k‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalFPSInt_summable_one q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact evalFPSInt_summable_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma evalFPSInt_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℤ)
    {q : ℂ} (hF : ∀ i ∈ s, Summable (fun k : ℕ ↦ ‖((F i).coeff k : ℂ) * q ^ k‖)) :
    evalFPSInt (∏ i ∈ s, F i) q = ∏ i ∈ s, evalFPSInt (F i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalFPSInt_one q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalFPSInt_mul (hF a (Finset.mem_insert_self a s))
        (evalFPSInt_summable_prod s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma evalFPSInt_summable_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℤ)
    {q : ℂ} (hF : ∀ i ∈ s, Summable (fun k : ℕ ↦ ‖((F i).coeff k : ℂ) * q ^ k‖)) :
    Summable (fun k : ℕ ↦ ‖((∑ i ∈ s, F i).coeff k : ℂ) * q ^ k‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact evalFPSInt_summable_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma evalFPSInt_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℤ)
    {q : ℂ} (hF : ∀ i ∈ s, Summable (fun k : ℕ ↦ ‖((F i).coeff k : ℂ) * q ^ k‖)) :
    evalFPSInt (∑ i ∈ s, F i) q = ∑ i ∈ s, evalFPSInt (F i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalFPSInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalFPSInt_add (hF a (Finset.mem_insert_self a s))
        (evalFPSInt_summable_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Bridge lemma (Row 5.2.1): any formal `BaileyPairFPS a α β` over `PowerSeries ℤ` whose entries
converge absolutely at `q : ℂ` (`‖q‖ < 1`, no denominator zeros `a(q) q^{k+1} ≠ 1`) yields a
complex `BaileyChain.BaileyPair (evalFPSInt a q) q` at `q`. -/
theorem baileyPairFPS_to_complex {a : PowerSeries ℤ} {α β : ℕ → PowerSeries ℤ}
    (hbp : BaileyPairFPS a α β) {q : ℂ} (hq : ‖q‖ < 1)
    (ha_sum : Summable (fun k : ℕ ↦ ‖(a.coeff k : ℂ) * q ^ k‖))
    (hα_sum : ∀ r : ℕ, Summable (fun k : ℕ ↦ ‖((α r).coeff k : ℂ) * q ^ k‖))
    (hβ_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖((β n).coeff k : ℂ) * q ^ k‖))
    (ha_ne : ∀ k : ℕ, evalFPSInt a q * q ^ (k + 1) ≠ 1) :
    BaileyPair (evalFPSInt a q) q (fun r ↦ evalFPSInt (α r) q) (fun n ↦ evalFPSInt (β n) q) := by
  have hcl := (baileyPairFPS_iff_cleared a α β).mp hbp
  have hX := evalFPSInt_summable_X q
  have haX : Summable (fun k : ℕ ↦ ‖((a * PowerSeries.X).coeff k : ℂ) * q ^ k‖) :=
    evalFPSInt_summable_mul ha_sum hX
  have hfac : ∀ (x : PowerSeries ℤ), Summable (fun k : ℕ ↦ ‖(x.coeff k : ℂ) * q ^ k‖) →
      ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖((1 - x * PowerSeries.X ^ k).coeff j : ℂ) * q ^ j‖) := by
    intro x hx k
    rw [sub_eq_add_neg]
    exact evalFPSInt_summable_add (evalFPSInt_summable_one q)
      (evalFPSInt_summable_neg (evalFPSInt_summable_mul hx (evalFPSInt_summable_pow hX k)))
  have hfac_eval : ∀ (x : PowerSeries ℤ), Summable (fun k : ℕ ↦ ‖(x.coeff k : ℂ) * q ^ k‖) →
      ∀ k : ℕ, evalFPSInt (1 - x * PowerSeries.X ^ k) q = 1 - evalFPSInt x q * q ^ k := by
    intro x hx k
    rw [evalFPSInt_sub (evalFPSInt_summable_one q)
        (evalFPSInt_summable_mul hx (evalFPSInt_summable_pow hX k)),
      evalFPSInt_one, evalFPSInt_mul hx (evalFPSInt_summable_pow hX k),
      evalFPSInt_pow hX k, evalFPSInt_X]
  intro n
  have heval := congrArg (fun f ↦ evalFPSInt f q) (hcl n)
  have hp1_s : Summable (fun k ↦ ‖((qPochhammerFPS PowerSeries.X PowerSeries.X n).coeff k : ℂ) * q ^ k‖) :=
    evalFPSInt_summable_prod _ _ fun k _ ↦ hfac PowerSeries.X hX k
  have hp2_s : Summable (fun k ↦ ‖((qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n)).coeff k : ℂ) * q ^ k‖) :=
    evalFPSInt_summable_prod _ _ fun k _ ↦ hfac (a * PowerSeries.X) haX k
  have hp1_e : evalFPSInt (qPochhammerFPS PowerSeries.X PowerSeries.X n) q = qPochhammer q q n := by
    unfold qPochhammerFPS qPochhammer
    rw [evalFPSInt_prod _ _ fun k _ ↦ hfac PowerSeries.X hX k]
    refine Finset.prod_congr rfl fun k _ ↦ by rw [hfac_eval PowerSeries.X hX k, evalFPSInt_X]
  have hp2_e : evalFPSInt (qPochhammerFPS (a * PowerSeries.X) PowerSeries.X (2 * n)) q =
      qPochhammer (evalFPSInt a q * q) q (2 * n) := by
    unfold qPochhammerFPS qPochhammer
    rw [evalFPSInt_prod _ _ fun k _ ↦ hfac (a * PowerSeries.X) haX k]
    refine Finset.prod_congr rfl fun k _ ↦ by
      rw [hfac_eval (a * PowerSeries.X) haX k, evalFPSInt_mul ha_sum hX, evalFPSInt_X]
  rw [evalFPSInt_mul (evalFPSInt_summable_mul hp1_s hp2_s) (hβ_sum n),
    evalFPSInt_mul hp1_s hp2_s, hp1_e, hp2_e] at heval
  have hrhs_s : ∀ r ∈ Finset.range (n + 1),
      Summable (fun k ↦ ‖((α r *
        ((∏ j ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ j)) *
         (∏ j ∈ Finset.Ico (n + r) (2 * n), (1 - (a * PowerSeries.X) * PowerSeries.X ^ j)))).coeff k : ℂ) * q ^ k‖) := by
    intro r _
    exact evalFPSInt_summable_mul (hα_sum r)
      (evalFPSInt_summable_mul
        (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac PowerSeries.X hX j)
        (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac (a * PowerSeries.X) haX j))
  rw [evalFPSInt_sum _ _ hrhs_s] at heval
  have hD1 : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq n
  have hD2 : qPochhammer (evalFPSInt a q * q) q (2 * n) ≠ 0 := by
    apply qPochhammer_ne_zero
    intro k _
    rw [mul_assoc, ← pow_succ']
    exact ha_ne k
  have hD : qPochhammer q q n * qPochhammer (evalFPSInt a q * q) q (2 * n) ≠ 0 :=
    mul_ne_zero hD1 hD2
  apply mul_left_cancel₀ hD
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [evalFPSInt_mul (hα_sum r)
      (evalFPSInt_summable_mul
        (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac PowerSeries.X hX j)
        (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac (a * PowerSeries.X) haX j)),
    evalFPSInt_mul
      (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac PowerSeries.X hX j)
      (evalFPSInt_summable_prod _ _ fun j _ ↦ hfac (a * PowerSeries.X) haX j),
    evalFPSInt_prod _ _ fun j _ ↦ hfac PowerSeries.X hX j,
    evalFPSInt_prod _ _ fun j _ ↦ hfac (a * PowerSeries.X) haX j]
  have hs1 : qPochhammer q q n =
      qPochhammer q q (n - r) * ∏ j ∈ Finset.Ico (n - r) n, (1 - q * q ^ j) := by
    unfold qPochhammer; rw [← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n r)]
  have hs2 : qPochhammer (evalFPSInt a q * q) q (2 * n) =
      qPochhammer (evalFPSInt a q * q) q (n + r) *
        ∏ j ∈ Finset.Ico (n + r) (2 * n), (1 - (evalFPSInt a q * q) * q ^ j) := by
    unfold qPochhammer; rw [← Finset.prod_range_mul_prod_Ico _ (by omega : n + r ≤ 2 * n)]
  have hpA : ∏ j ∈ Finset.Ico (n - r) n, evalFPSInt (1 - PowerSeries.X * PowerSeries.X ^ j) q =
      ∏ j ∈ Finset.Ico (n - r) n, (1 - q * q ^ j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hfac_eval PowerSeries.X hX j, evalFPSInt_X]
  have hpB : ∏ j ∈ Finset.Ico (n + r) (2 * n),
        evalFPSInt (1 - (a * PowerSeries.X) * PowerSeries.X ^ j) q =
      ∏ j ∈ Finset.Ico (n + r) (2 * n), (1 - (evalFPSInt a q * q) * q ^ j) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [hfac_eval (a * PowerSeries.X) haX j, evalFPSInt_mul ha_sum hX, evalFPSInt_X]
  have hdn1 : qPochhammer q q (n - r) ≠ 0 := qPochhammer_self_ne_zero hq (n - r)
  have hdn2 : qPochhammer (evalFPSInt a q * q) q (n + r) ≠ 0 := by
    apply qPochhammer_ne_zero; intro k _; rw [mul_assoc, ← pow_succ']; exact ha_ne k
  rw [hpA, hpB, hs1, hs2]
  set aq : ℂ := evalFPSInt a q * q
  set P1 : ℂ := ∏ j ∈ Finset.Ico (n - r) n, (1 - q * q ^ j)
  set P2 : ℂ := ∏ j ∈ Finset.Ico (n + r) (2 * n), (1 - aq * q ^ j)
  calc
    evalFPSInt (α r) q * (P1 * P2)
        = (qPochhammer q q (n - r) * P1) * (qPochhammer aq q (n + r) * P2) *
            (evalFPSInt (α r) q / (qPochhammer q q (n - r) * qPochhammer aq q (n + r))) := by
          field_simp [hdn1, hdn2]

/-- The unit Bailey pair relative to `a = 1` in `ℤ[X] ⊆ PowerSeries ℤ`. -/
noncomputable def unitAlphaOnePoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => (-1 : Polynomial ℤ) ^ (n + 1) * Polynomial.X ^ ((n + 1).choose 2) *
      (1 + Polynomial.X ^ (n + 1))

noncomputable def unitBetaPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | _ + 1 => 0

/-- Instantiation of `BaileyPairFPS` on the `a = 1` unit Bailey pair in `PowerSeries ℤ`. -/
theorem unitBaileyPairFPS_one :
    BaileyPairFPS 1 (fun r ↦ (unitAlphaOnePoly r : PowerSeries ℤ))
      (fun n ↦ (unitBetaPoly n : PowerSeries ℤ)) := by
  rw [baileyPairFPS_iff_cleared]
  intro n
  -- Both sides are coerced from `Polynomial ℤ`; compare via evaluation at `q = 1 / (m + 2)`
  let qP : ℕ → Polynomial ℤ := fun m ↦ ∏ k ∈ Finset.range m, (1 - Polynomial.X * Polynomial.X ^ k)
  let LHS_p : Polynomial ℤ := qP n * qP (2 * n) * unitBetaPoly n
  let RHS_p : Polynomial ℤ :=
    ∑ r ∈ Finset.range (n + 1),
      unitAlphaOnePoly r *
        ((∏ k ∈ Finset.Ico (n - r) n, (1 - Polynomial.X * Polynomial.X ^ k)) *
         (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - Polynomial.X * Polynomial.X ^ k)))
  have hLHS : (LHS_p : PowerSeries ℤ) =
      qPochhammerFPS PowerSeries.X PowerSeries.X n *
        qPochhammerFPS (1 * PowerSeries.X) PowerSeries.X (2 * n) * (unitBetaPoly n : PowerSeries ℤ) := by
    change Polynomial.coeToPowerSeries.ringHom LHS_p = _
    simp only [LHS_p, qP, qPochhammerFPS, map_mul, map_prod, map_sub, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, one_mul]
  have hRHS : (RHS_p : PowerSeries ℤ) =
      ∑ r ∈ Finset.range (n + 1),
        (unitAlphaOnePoly r : PowerSeries ℤ) *
          ((∏ k ∈ Finset.Ico (n - r) n, (1 - PowerSeries.X * PowerSeries.X ^ k)) *
           (∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - (1 * PowerSeries.X) * PowerSeries.X ^ k))) := by
    change Polynomial.coeToPowerSeries.ringHom RHS_p = _
    simp only [RHS_p, map_sum, map_mul, map_prod, map_sub, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, one_mul]
  rw [← hLHS, ← hRHS]
  congr 1
  -- Show `LHS_p = RHS_p` in `Polynomial ℤ` by evaluating at infinitely many `q ∈ (0, 1)`
  have heval_eq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      Polynomial.aeval q LHS_p = Polynomial.aeval q RHS_p := by
    intro q hq0 hq1
    have h1 : ∀ k : ℕ, (1 : ℂ) * q ^ (k + 1) ≠ 1 := by
      intro k hk
      have hn : ‖(1 : ℂ) * q ^ (k + 1)‖ = 1 := by rw [hk, norm_one]
      rw [one_mul, norm_pow] at hn
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
      linarith
    have hbp := unitBaileyPair (a := 1) hq0 hq1 one_ne_zero h1 n
    have hα_eq : ∀ r : ℕ, Polynomial.aeval q (unitAlphaOnePoly r) = unitAlpha 1 q r := by
      intro r
      cases r with
      | zero => simp [unitAlphaOnePoly, unitAlpha]
      | succ r =>
        simp only [unitAlphaOnePoly, unitAlpha, map_mul, map_pow, map_neg, map_one, map_add,
          Polynomial.aeval_X, one_mul]
        have hqr : qPochhammer q q r ≠ 0 := qPochhammer_self_ne_zero hq1 r
        have hq1r : 1 - q ^ (r + 1) ≠ 0 := by
          intro h0; exact h1 r (by rw [one_mul]; exact (sub_eq_zero.mp h0).symm)
        have hsucc : qPochhammer q q (r + 1) = qPochhammer q q r * (1 - q ^ (r + 1)) := by
          rw [MockTheta.BaileyChain.qPochhammer_succ_right, pow_succ']
        have hsq : 1 - q ^ (2 * (r + 1)) = (1 - q ^ (r + 1)) * (1 + q ^ (r + 1)) := by
          rw [pow_mul']; ring
        rw [hsucc, hsq]
        field_simp [hqr, hq1r]
    have hβ_eq : Polynomial.aeval q (unitBetaPoly n) = unitBeta n := by
      cases n <;> simp [unitBetaPoly, unitBeta]
    have hqP_eq : ∀ m : ℕ, Polynomial.aeval q (qP m) = qPochhammer q q m := fun m ↦ by
      simp [qP, qPochhammer]
    simp only [LHS_p, RHS_p, map_mul, map_sum, map_prod, map_sub, map_one, map_pow,
      Polynomial.aeval_X, hqP_eq, hβ_eq, hα_eq]
    rw [hbp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hs1 : qPochhammer q q n =
        qPochhammer q q (n - r) * ∏ k ∈ Finset.Ico (n - r) n, (1 - q * q ^ k) := by
      unfold qPochhammer; rw [← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n r)]
    have hs2 : qPochhammer q q (2 * n) =
        qPochhammer q q (n + r) * ∏ k ∈ Finset.Ico (n + r) (2 * n), (1 - q * q ^ k) := by
      unfold qPochhammer; rw [← Finset.prod_range_mul_prod_Ico _ (by omega : n + r ≤ 2 * n)]
    have hd1 : qPochhammer q q (n - r) ≠ 0 := qPochhammer_self_ne_zero hq1 (n - r)
    have hd2 : qPochhammer q q (n + r) ≠ 0 := qPochhammer_self_ne_zero hq1 (n + r)
    rw [one_mul, hs1, hs2]
    field_simp [hd1, hd2]
  -- `LHS_p - RHS_p` vanishes at `1 / (m + 2)` for all `m : ℕ`, so it is `0` in `Polynomial ℤ`
  by_contra hne
  have hsub : (LHS_p - RHS_p).map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0
    apply hne
    have hmap : (LHS_p - RHS_p).map (Int.castRingHom ℂ) = Polynomial.map (Int.castRingHom ℂ) 0 := by
      rw [Polynomial.map_zero]; exact h0
    have : LHS_p - RHS_p = 0 := Polynomial.map_injective _ Int.cast_injective hmap
    exact sub_eq_zero.mp this
  have hinf : Set.Infinite {z : ℂ | Polynomial.eval z ((LHS_p - RHS_p).map (Int.castRingHom ℂ)) = 0} := by
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ ((1 / (m + 2 : ℝ) : ℝ) : ℂ)) ?_ ?_
    · intro m₁ m₂ h
      have hR : (1 / (m₁ + 2 : ℝ)) = 1 / (m₂ + 2 : ℝ) := Complex.ofReal_injective h
      have : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := by
        have := congrArg Inv.inv hR
        simpa [one_div] using this
      exact_mod_cast (by linarith : (m₁ : ℝ) = m₂)
    · intro m
      change Polynomial.eval _ _ = 0
      rw [Polynomial.eval_map]
      change Polynomial.aeval _ (LHS_p - RHS_p) = 0
      rw [map_sub]
      have hpos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
      have hlt : 1 / (m + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < m + 2)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hq0 : (((1 / (m + 2 : ℝ) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hq1 : ‖(((1 / (m + 2 : ℝ) : ℝ) : ℂ))‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hlt
      exact sub_eq_zero.mpr (heval_eq _ hq0 hq1)
  have hfin : {z : ℂ | Polynomial.eval z ((LHS_p - RHS_p).map (Int.castRingHom ℂ)) = 0}.Finite := by
    have hsub_roots : {z : ℂ | Polynomial.eval z ((LHS_p - RHS_p).map (Int.castRingHom ℂ)) = 0} ⊆
        ↑((LHS_p - RHS_p).map (Int.castRingHom ℂ)).roots.toFinset := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
        Polynomial.IsRoot.def]
      exact hz
    exact Set.Finite.subset (Finset.finite_toSet _) hsub_roots
  exact hinf hfin

end Entry5_2_1

/-! ============================================================================
    Row 7.2.1 (`SeventeenFunctions.IsEulerian`):
    formal power series predicate `IsEulerianFPS`, analytic bridge, vacuity
    (`isEulerian_zero`, `isEulerian_one`), and countability on the unit disc
    ============================================================================ -/

section Entry7_2_1

open MockTheta.SeventeenFunctions (EulerianFactor EulerianTerm IsEulerian)
open MockTheta.BaileyChain (qPochhammer)

/-- `0` is Eulerian (`L = []`). -/
theorem isEulerian_zero : IsEulerian (fun _ ↦ 0) :=
  ⟨[], fun _ _ ↦ by simp⟩

/-- `1` is Eulerian (single term with numerator factor `(1; q)_n`, which is `1` at `n = 0` and
`0` for all `n ≥ 1`). -/
theorem isEulerian_one : IsEulerian (fun _ ↦ 1) := by
  let f : EulerianFactor := ⟨1, ⟨1, Nat.one_pos, pow_one 1⟩, 0, 1, Nat.one_pos, 0⟩
  let T : EulerianTerm :=
    { α_num := 2
      β_num := 0
      γ_num := 0
      he_nat := fun n ↦ ⟨n ^ 2, by push_cast; ring⟩
      he_grow := Or.inl (by norm_num)
      num := [f]
      den := []
      hden_inv := fun _ h ↦ absurd h (List.not_mem_nil) }
  refine ⟨[T], fun q _ ↦ ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold EulerianTerm.eval
  rw [tsum_eq_single 0]
  · have h0 : T.expNat 0 = 0 := by
      have hspec := Classical.choose_spec (T.he_nat 0)
      change ((2 : ℕ) : ℚ) / 2 * ((0 : ℕ) : ℚ) ^ 2 + ((0 : ℤ) : ℚ) / 2 * ((0 : ℕ) : ℚ) +
        ((0 : ℤ) : ℚ) / 2 = ((T.expNat 0 : ℕ) : ℚ) at hspec
      have : ((T.expNat 0 : ℕ) : ℚ) = 0 := by linarith
      exact_mod_cast this
    simp [T, f, h0, qPochhammer]
  · intro n hn
    have hzero : qPochhammer 1 q n = 0 := by
      rw [MockTheta.BaileyChain.qPochhammer_eq_zero_iff]
      exact ⟨0, by omega, by simp⟩
    simp [T, f, hzero]

/-- The set of Eulerian functions restricted to the open unit disc `{q : ℂ // ‖q‖ < 1}` is
countable (so `IsEulerian` does not hold for every constant function). -/
theorem isEulerian_countable :
    Set.Countable {f : {q : ℂ // ‖q‖ < 1} → ℂ | ∃ M, IsEulerian M ∧ ∀ q, f q = M q} := by
  have hroots_cnt : Set.Countable {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1} := by
    have heq : {c : ℂ | ∃ N : ℕ, 0 < N ∧ c ^ N = 1} =
        ⋃ N : {N : ℕ // 0 < N}, {c : ℂ | c ^ N.1 = 1} := by
      ext c; simp
    rw [heq]
    refine Set.countable_iUnion fun N ↦ ?_
    have hpoly_ne : (Polynomial.X ^ N.1 - 1 : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hpos : 0 < N.1 := N.2
      have h1 : (Polynomial.X ^ N.1 - 1 : Polynomial ℂ).natDegree = N.1 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp [hpos]
      rw [h1, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : {c : ℂ | c ^ N.1 = 1} ⊆ ↑(Polynomial.X ^ N.1 - 1 : Polynomial ℂ).roots.toFinset := by
      intro c hc
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      exact sub_eq_zero.mpr hc
    exact (Set.Finite.subset (Finset.finite_toSet _) hsub).countable
  have : Countable {c : ℂ // ∃ N : ℕ, 0 < N ∧ c ^ N = 1} := hroots_cnt.to_subtype
  have : Countable EulerianFactor := by
    refine Function.Injective.countable
      (f := fun e : EulerianFactor ↦
        ((⟨e.c, e.hc_root⟩ : {c : ℂ // ∃ N : ℕ, 0 < N ∧ c ^ N = 1}), e.u, e.m, e.s)) ?_
    intro e₁ e₂ h
    cases e₁; cases e₂
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have : Countable EulerianTerm := by
    refine Function.Injective.countable
      (f := fun T : EulerianTerm ↦ (T.α_num, T.β_num, T.γ_num, T.num, T.den)) ?_
    intro T₁ T₂ h
    cases T₁; cases T₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  let evalList : List EulerianTerm → ({q : ℂ // ‖q‖ < 1} → ℂ) :=
    fun L q ↦ (L.map (fun T ↦ T.eval q.1)).sum
  refine (Set.countable_range evalList).mono ?_
  rintro f ⟨M, ⟨L, hL⟩, hf⟩
  refine ⟨L, funext fun q ↦ ?_⟩
  exact ((hf q).trans (hL q.1 q.2)).symm

/-- Formal power series of a single `EulerianFactor` `(c X^u; X^m)_{n + s}` in `ℂ[[X]]`. -/
noncomputable def eulerianFactorFPS (f : EulerianFactor) (n : ℕ) : PowerSeries ℂ :=
  ∏ k ∈ Finset.range (n + f.s), (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))

/-- Every denominator factor of an `EulerianTerm` is a unit in `PowerSeries ℂ`. -/
theorem eulerianFactorFPS_isUnit_of_den {f : EulerianFactor}
    (hf : ¬(f.c = 1 ∧ f.u = 0)) (n : ℕ) :
    IsUnit (eulerianFactorFPS f n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hne : PowerSeries.constantCoeff (eulerianFactorFPS f n) ≠ 0 := by
    unfold eulerianFactorFPS
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X]
    by_cases h0 : f.u + k * f.m = 0
    · have hu0 : f.u = 0 := by omega
      have hc1 : f.c ≠ 1 := fun h ↦ hf ⟨h, hu0⟩
      rw [h0, pow_zero, mul_one]
      exact sub_ne_zero.mpr hc1.symm
    · rw [zero_pow h0, mul_zero, sub_zero]
      exact one_ne_zero
  exact isUnit_iff_ne_zero.mpr hne

/-- Formal power series of the `n`-th summand of an `EulerianTerm` in `ℂ[[X]]`. -/
noncomputable def eulerianTermSummandFPS (T : EulerianTerm) (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.X ^ (T.expNat n) *
    (T.num.map (fun f ↦ eulerianFactorFPS f n)).prod *
    Ring.inverse ((T.den.map (fun f ↦ eulerianFactorFPS f n)).prod)

/-- Coefficientwise formal power series `∑_{n ≥ 0} summand_n ∈ ℂ[[X]]` of an `EulerianTerm`
(finite sum at every degree `d : ℕ` because `T.expNat n → ∞`). -/
noncomputable def eulerianTermToFPS (T : EulerianTerm) : PowerSeries ℂ :=
  PowerSeries.mk fun d ↦ ∑' n : ℕ, (eulerianTermSummandFPS T n).coeff d

/-- **Formal Power Series Eulerian Predicate** (TeX Def. 7.2.1 in `ℂ[[q]]`):
`F ∈ ℂ[[q]]` is a finite sum of formal Eulerian terms. -/
def IsEulerianFPS (F : PowerSeries ℂ) : Prop :=
  ∃ L : List EulerianTerm, F = (L.map eulerianTermToFPS).sum

/-- Complex evaluation of a formal power series `F ∈ ℂ[[q]]` at `q : ℂ`. -/
noncomputable def evalFPSC (F : PowerSeries ℂ) (q : ℂ) : ℂ :=
  ∑' d : ℕ, F.coeff d * q ^ d

private lemma eulerian_expNat_spec (T : EulerianTerm) (n : ℕ) :
    2 * (T.expNat n : ℤ) = (T.α_num : ℤ) * (n : ℤ) ^ 2 + T.β_num * (n : ℤ) + T.γ_num := by
  have h := Classical.choose_spec (T.he_nat n)
  change ((T.α_num : ℚ) / 2 * (n : ℚ) ^ 2 + (T.β_num : ℚ) / 2 * (n : ℚ) + (T.γ_num : ℚ) / 2) =
    (T.expNat n : ℚ) at h
  have hQ : (2 * (T.expNat n : ℤ) : ℚ) =
      ((T.α_num : ℤ) * (n : ℤ) ^ 2 + T.β_num * (n : ℤ) + T.γ_num : ℤ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- Clean linear lower bound `n ≤ 2 * T.expNat n + C` for every `EulerianTerm`. -/
private lemma eulerian_expNat_lower (T : EulerianTerm) :
    ∃ C : ℕ, ∀ n : ℕ, n ≤ 2 * T.expNat n + C := by
  rcases T.he_grow with hα | hβ
  · let N₀ := T.β_num.natAbs + T.γ_num.natAbs + 2
    refine ⟨N₀, fun n ↦ ?_⟩
    by_cases hn : n < N₀
    · omega
    · have hsp := eulerian_expNat_spec T n
      have h1 : (1 : ℤ) ≤ (T.α_num : ℤ) := by omega
      have h2 : -(T.β_num.natAbs : ℤ) ≤ T.β_num := by omega
      have h3 : -(T.γ_num.natAbs : ℤ) ≤ T.γ_num := by omega
      have hge : (N₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : N₀ ≤ n)
      have hnsq : (n : ℤ) * (N₀ : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      have ha : (n : ℤ) ^ 2 ≤ (T.α_num : ℤ) * (n : ℤ) ^ 2 := by nlinarith
      have hN0 : (N₀ : ℤ) = (T.β_num.natAbs : ℤ) + (T.γ_num.natAbs : ℤ) + 2 := by
        simp [N₀]
      have : (n : ℤ) ≤ 2 * (T.expNat n : ℤ) := by nlinarith
      omega
  · refine ⟨T.γ_num.natAbs, fun n ↦ ?_⟩
    have hsp := eulerian_expNat_spec T n
    have h1 : (0 : ℤ) ≤ (T.α_num : ℤ) * (n : ℤ) ^ 2 := by positivity
    have h2 : (1 : ℤ) ≤ T.β_num := by omega
    have h3 : -(T.γ_num.natAbs : ℤ) ≤ T.γ_num := by omega
    have : (n : ℤ) ≤ 2 * (T.expNat n : ℤ) + (T.γ_num.natAbs : ℤ) := by nlinarith
    omega

/-- Absolute convergence of a `PowerSeries ℂ` at radius `r ≥ 0`. -/
private def AbsConvFPSC (F : PowerSeries ℂ) (r : ℝ) : Prop :=
  Summable (fun d : ℕ ↦ ‖F.coeff d‖ * r ^ d)

private noncomputable def fpsNormC (F : PowerSeries ℂ) (r : ℝ) : ℝ :=
  ∑' d : ℕ, ‖F.coeff d‖ * r ^ d

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := (hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hfs hga

private lemma list_isUnit_prod {R : Type*} [CommRing R] (L : List R)
    (hL : ∀ x ∈ L, IsUnit x) : IsUnit L.prod := by
  induction L with
  | nil => exact isUnit_one
  | cons a t ih =>
    rw [List.prod_cons]
    exact (hL a (List.mem_cons_self ..)).mul (ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx))

private lemma absConvFPSC_summable_eval {F : PowerSeries ℂ} {q : ℂ}
    (hF : AbsConvFPSC F ‖q‖) :
    Summable (fun d : ℕ ↦ ‖F.coeff d * q ^ d‖) := by
  simpa [AbsConvFPSC, norm_mul, norm_pow] using hF

private lemma absConvFPSC_one (r : ℝ) :
    AbsConvFPSC 1 r ∧ fpsNormC 1 r = 1 ∧ ∀ q : ℂ, evalFPSC 1 q = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by simpa using hd
    simp [PowerSeries.coeff_one, hd0]
  · unfold fpsNormC
    rw [tsum_eq_single 0]
    · simp
    · intro d hd; simp [PowerSeries.coeff_one, hd]
  · intro q
    unfold evalFPSC
    rw [tsum_eq_single 0]
    · simp
    · intro d hd; simp [PowerSeries.coeff_one, hd]

private lemma absConvFPSC_X_pow (m : ℕ) (r : ℝ) :
    AbsConvFPSC (PowerSeries.X ^ m) r ∧ fpsNormC (PowerSeries.X ^ m) r = r ^ m ∧
      ∀ q : ℂ, evalFPSC (PowerSeries.X ^ m) q = q ^ m := by
  refine ⟨?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {m}) fun d hd ↦ ?_
    have hdm : d ≠ m := by simpa using hd
    simp [PowerSeries.coeff_X_pow, hdm]
  · unfold fpsNormC
    rw [tsum_eq_single m]
    · simp
    · intro d hd; simp [PowerSeries.coeff_X_pow, hd]
  · intro q
    unfold evalFPSC
    rw [tsum_eq_single m]
    · simp
    · intro d hd; simp [PowerSeries.coeff_X_pow, hd]

private lemma absConvFPSC_mul {F G : PowerSeries ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : AbsConvFPSC F r) (hG : AbsConvFPSC G r) :
    AbsConvFPSC (F * G) r ∧
    fpsNormC (F * G) r ≤ fpsNormC F r * fpsNormC G r := by
  have hprod : Summable (fun d : ℕ ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      (‖F.coeff p.1‖ * r ^ p.1) * (‖G.coeff p.2‖ * r ^ p.2)) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun k : ℕ ↦ ‖F.coeff k‖ * r ^ k)
      (g := fun k : ℕ ↦ ‖G.coeff k‖ * r ^ k)
      (hF.mul_of_nonneg hG (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hle : ∀ d : ℕ, ‖(F * G).coeff d‖ * r ^ d ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (‖F.coeff p.1‖ * r ^ p.1) * (‖G.coeff p.2‖ * r ^ p.2) := by
    intro d
    rw [PowerSeries.coeff_mul]
    calc
      ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, F.coeff p.1 * G.coeff p.2‖ * r ^ d
          ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ‖F.coeff p.1 * G.coeff p.2‖) * r ^ d :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr d)
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            (‖F.coeff p.1‖ * r ^ p.1) * (‖G.coeff p.2‖ * r ^ p.2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [← hadd, pow_add, norm_mul]; ring
  have hFG : AbsConvFPSC (F * G) r :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hprod
  refine ⟨hFG, ?_⟩
  unfold fpsNormC
  calc
    ∑' d : ℕ, ‖(F * G).coeff d‖ * r ^ d
        ≤ ∑' d : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            (‖F.coeff p.1‖ * r ^ p.1) * (‖G.coeff p.2‖ * r ^ p.2) :=
          hFG.tsum_le_tsum hle hprod
    _ = (∑' d : ℕ, ‖F.coeff d‖ * r ^ d) * (∑' d : ℕ, ‖G.coeff d‖ * r ^ d) := by
          have hFn : Summable (fun d : ℕ ↦ ‖‖F.coeff d‖ * r ^ d‖) :=
            hF.congr fun d ↦ (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr d))).symm
          have hGn : Summable (fun d : ℕ ↦ ‖‖G.coeff d‖ * r ^ d‖) :=
            hG.congr fun d ↦ (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr d))).symm
          exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn).symm

private lemma evalFPSC_mul {F G : PowerSeries ℂ} {q : ℂ}
    (hF : AbsConvFPSC F ‖q‖) (hG : AbsConvFPSC G ‖q‖) :
    evalFPSC (F * G) q = evalFPSC F q * evalFPSC G q := by
  unfold evalFPSC
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (absConvFPSC_summable_eval hF) (absConvFPSC_summable_eval hG)]
  refine tsum_congr fun d ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hadd, pow_add]; ring

private lemma norm_eq_one_of_root_of_unity {c : ℂ} (hc : ∃ N : ℕ, 0 < N ∧ c ^ N = 1) :
    ‖c‖ = 1 := by
  obtain ⟨N, hN, hcN⟩ := hc
  have h1 : ‖c‖ ^ N = 1 := by rw [← norm_pow, hcN, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hN.ne').mp h1

private lemma absConvFPSC_linear_factor (c : ℂ) (m : ℕ) (r : ℝ) :
    AbsConvFPSC (1 - PowerSeries.C c * PowerSeries.X ^ m) r ∧
    fpsNormC (1 - PowerSeries.C c * PowerSeries.X ^ m) r ≤ 1 + ‖c‖ * r ^ m ∧
    ∀ q : ℂ, evalFPSC (1 - PowerSeries.C c * PowerSeries.X ^ m) q = 1 - c * q ^ m := by
  set F : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ m
  have hsupp : ∀ d : ℕ, d ∉ ({0, m} : Finset ℕ) → F.coeff d = 0 := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [F, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hd.1, hd.2]
  have hsum : AbsConvFPSC F r := by
    refine summable_of_ne_finset_zero (s := {0, m}) fun d hd ↦ ?_
    rw [hsupp d hd, norm_zero, zero_mul]
  refine ⟨hsum, ?_, ?_⟩
  · unfold fpsNormC
    rw [tsum_eq_sum (s := {0, m}) fun d hd ↦ by rw [hsupp d hd, norm_zero, zero_mul]]
    by_cases hm : m = 0
    · subst hm
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self 0), Finset.sum_singleton,
        pow_zero, mul_one, F, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_one,
        PowerSeries.constantCoeff_C]
      exact (norm_sub_le 1 c).trans_eq (by rw [norm_one])
    · rw [Finset.sum_pair (Ne.symm hm)]
      have h0 : F.coeff 0 = 1 := by simp [F, hm]
      have h1 : F.coeff m = -c := by simp [F, hm]
      rw [h0, h1, norm_one, pow_zero, mul_one, norm_neg]
  · intro q
    unfold evalFPSC
    rw [tsum_eq_sum (s := {0, m}) fun d hd ↦ by rw [hsupp d hd, zero_mul]]
    by_cases hm : m = 0
    · subst hm
      simp [F, pow_zero]
    · rw [Finset.sum_pair (Ne.symm hm)]
      have h0 : F.coeff 0 = 1 := by simp [F, hm]
      have h1 : F.coeff m = -c := by simp [F, hm]
      rw [h0, h1, pow_zero, mul_one]; ring

/-- Explicit geometric inverse of `1 - C c * X^m` in `PowerSeries ℂ` for `m ≥ 1`,
with exact `fpsNormC` bound `(1 - r^m)⁻¹` and evaluation `(1 - c * q^m)⁻¹` on `‖q‖ < 1`. -/
private lemma absConvFPSC_inv_linear_pos {c : ℂ} (hc : ‖c‖ = 1) {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AbsConvFPSC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m)) r ∧
    fpsNormC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m)) r ≤ (1 - r ^ m)⁻¹ ∧
    ∀ q : ℂ, ‖q‖ ≤ r →
      evalFPSC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m)) q = (1 - c * q ^ m)⁻¹ := by
  let G : PowerSeries ℂ := PowerSeries.mk fun d ↦ if m ∣ d then c ^ (d / m) else 0
  have hmul_eq : (1 - PowerSeries.C c * PowerSeries.X ^ m) * G = 1 := by
    ext d
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    have hX : (PowerSeries.C c * PowerSeries.X ^ m * G).coeff d =
        if m ≤ d then c * G.coeff (d - m) else 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hX]
    simp only [G, PowerSeries.coeff_mk]
    by_cases hd0 : d = 0
    · subst hd0
      have hnotle : ¬ m ≤ 0 := by omega
      simp [hnotle]
    · simp only [hd0, ↓reduceIte]
      by_cases hmd : m ∣ d
      · have hle : m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd
        obtain ⟨j, rfl⟩ := hmd
        have hj : 1 ≤ j := by
          rcases j with _ | j
          · simp at hd0
          · omega
        have hdvd_sub : m ∣ m * j - m := ⟨j - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        have hdiv1 : m * j / m = j := Nat.mul_div_cancel_left j hm
        have hdiv2 : (m * j - m) / m = j - 1 := by
          have : m * j - m = m * (j - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, Nat.mul_div_cancel_left _ hm]
        simp only [dvd_mul_right, hle, hdvd_sub, ↓reduceIte, hdiv1, hdiv2]
        have : c ^ j = c * c ^ (j - 1) := by
          cases j with
          | zero => omega
          | succ j => simp [pow_succ']
        rw [this, sub_self]
      · by_cases hle : m ≤ d
        · have hnotdvd : ¬ m ∣ d - m := by
            rintro ⟨k, hk⟩; exact hmd ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
          simp [hmd, hle, hnotdvd]
        · simp [hmd, hle]
  have hinv_eq : Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m) = G := by
    have hunit : IsUnit (1 - PowerSeries.C c * PowerSeries.X ^ m) :=
      isUnit_iff_exists_inv.mpr ⟨G, hmul_eq⟩
    have h1 := Ring.inverse_mul_cancel _ hunit
    calc
      Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m)
          = Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m) *
              ((1 - PowerSeries.C c * PowerSeries.X ^ m) * G) := by rw [hmul_eq, mul_one]
      _ = (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ m) *
              (1 - PowerSeries.C c * PowerSeries.X ^ m)) * G := by rw [mul_assoc]
      _ = G := by rw [h1, one_mul]
  rw [hinv_eq]
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr0 hr1 hm.ne'
  have hgeom : Summable (fun j : ℕ ↦ (r ^ m) ^ j) :=
    summable_geometric_of_lt_one (pow_nonneg hr0 m) hrm_lt
  have hG_sum : AbsConvFPSC G r := by
    have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm.ne'
    have hcomp : Summable (fun j : ℕ ↦ ‖G.coeff (m * j)‖ * r ^ (m * j)) := by
      refine hgeom.congr fun j ↦ ?_
      simp [G, PowerSeries.coeff_mk, hc, pow_mul]
    rw [AbsConvFPSC, ← hinj.summable_iff]
    · exact hcomp
    · intro d hd
      have hndvd : ¬ m ∣ d := fun ⟨j, hj⟩ ↦ hd ⟨j, hj.symm⟩
      simp [G, PowerSeries.coeff_mk, hndvd]
  refine ⟨hG_sum, ?_, ?_⟩
  · unfold fpsNormC
    have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm.ne'
    have htsum : ∑' d : ℕ, ‖G.coeff d‖ * r ^ d = ∑' j : ℕ, (r ^ m) ^ j := by
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun j ↦ ?_
        simp [G, PowerSeries.coeff_mk, hc, pow_mul]
      · intro d hd
        by_contra hnot
        have hndvd : ¬ m ∣ d := fun ⟨j, hj⟩ ↦ hnot ⟨j, hj.symm⟩
        apply hd
        simp [G, PowerSeries.coeff_mk, hndvd]
    rw [htsum, tsum_geometric_of_lt_one (pow_nonneg hr0 m) hrm_lt]
  · intro q hqr
    have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqr hr1
    have hG_q : AbsConvFPSC G ‖q‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_) hG_sum
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hqr d) (norm_nonneg _)
    have hlin := absConvFPSC_linear_factor c m ‖q‖
    have he := evalFPSC_mul hlin.1 hG_q
    rw [hmul_eq, (absConvFPSC_one ‖q‖).2.2 q, hlin.2.2 q] at he
    have hne : 1 - c * q ^ m ≠ 0 := by
      intro h0
      have h1 : ‖c * q ^ m‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, hc, one_mul, norm_pow] at h1
      have := pow_lt_one₀ (norm_nonneg q) hq1 hm.ne'
      linarith
    exact eq_inv_of_mul_eq_one_right he.symm

private lemma absConvFPSC_inv_linear_zero {c : ℂ} (hc : c ≠ 1) (r : ℝ) :
    AbsConvFPSC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ 0)) r ∧
    fpsNormC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ 0)) r = ‖1 - c‖⁻¹ ∧
    ∀ q : ℂ, evalFPSC (Ring.inverse (1 - PowerSeries.C c * PowerSeries.X ^ 0)) q = (1 - c * q ^ 0)⁻¹ := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hlin : (1 - PowerSeries.C c * PowerSeries.X ^ 0 : PowerSeries ℂ) = PowerSeries.C (1 - c) := by
    rw [pow_zero, mul_one, map_sub, map_one]
  have hinv : Ring.inverse (PowerSeries.C (1 - c)) = PowerSeries.C (1 - c)⁻¹ := by
    have hm : PowerSeries.C (1 - c) * PowerSeries.C (1 - c)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h1c, map_one]
    have hu : IsUnit (PowerSeries.C (1 - c)) := isUnit_iff_exists_inv.mpr ⟨_, hm⟩
    have h1 := Ring.inverse_mul_cancel _ hu
    calc
      Ring.inverse (PowerSeries.C (1 - c))
          = Ring.inverse (PowerSeries.C (1 - c)) * (PowerSeries.C (1 - c) * PowerSeries.C (1 - c)⁻¹) := by
            rw [hm, mul_one]
      _ = (Ring.inverse (PowerSeries.C (1 - c)) * PowerSeries.C (1 - c)) * PowerSeries.C (1 - c)⁻¹ := by
            rw [mul_assoc]
      _ = PowerSeries.C (1 - c)⁻¹ := by rw [h1, one_mul]
  rw [hlin, hinv]
  refine ⟨?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by simpa using hd
    simp [PowerSeries.coeff_C, hd0]
  · unfold fpsNormC
    rw [tsum_eq_single 0]
    · simp [norm_inv]
    · intro d hd; simp [PowerSeries.coeff_C, hd]
  · intro q
    unfold evalFPSC
    rw [tsum_eq_single 0]
    · simp [pow_zero]
    · intro d hd; simp [PowerSeries.coeff_C, hd]

private lemma ring_inverse_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → R) (hF : ∀ i ∈ s, IsUnit (F i)) :
    Ring.inverse (∏ i ∈ s, F i) = ∏ i ∈ s, Ring.inverse (F i) := by
  classical
  have hmul : (∏ i ∈ s, F i) * (∏ i ∈ s, Ring.inverse (F i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi ↦ Ring.mul_inverse_cancel (F i) (hF i hi)
  have hprod_u : IsUnit (∏ i ∈ s, F i) := isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  have h1 := Ring.inverse_mul_cancel _ hprod_u
  calc
    Ring.inverse (∏ i ∈ s, F i)
        = Ring.inverse (∏ i ∈ s, F i) * ((∏ i ∈ s, F i) * (∏ i ∈ s, Ring.inverse (F i))) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (∏ i ∈ s, F i) * (∏ i ∈ s, F i)) * (∏ i ∈ s, Ring.inverse (F i)) := by
          rw [mul_assoc]
    _ = ∏ i ∈ s, Ring.inverse (F i) := by rw [h1, one_mul]

private lemma ring_inverse_list_prod {R : Type*} [CommRing R] (L : List R)
    (hL : ∀ x ∈ L, IsUnit x) :
    Ring.inverse L.prod = (L.map Ring.inverse).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : IsUnit a := hL a (List.mem_cons_self ..)
    have ht : IsUnit t.prod := list_isUnit_prod t fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      ← ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)]
    have hmul : (a * t.prod) * (Ring.inverse a * Ring.inverse t.prod) = 1 := by
      calc (a * t.prod) * (Ring.inverse a * Ring.inverse t.prod)
          = (a * Ring.inverse a) * (t.prod * Ring.inverse t.prod) := by ring
        _ = 1 * 1 := by rw [Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ ht]
        _ = 1 := one_mul 1
    have h1 := Ring.inverse_mul_cancel _ (ha.mul ht)
    calc
      Ring.inverse (a * t.prod)
          = Ring.inverse (a * t.prod) * ((a * t.prod) * (Ring.inverse a * Ring.inverse t.prod)) := by
            rw [hmul, mul_one]
      _ = (Ring.inverse (a * t.prod) * (a * t.prod)) * (Ring.inverse a * Ring.inverse t.prod) := by
            ring
      _ = Ring.inverse a * Ring.inverse t.prod := by rw [h1, one_mul]

private lemma absConvFPSC_finset_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hF : ∀ i ∈ s, AbsConvFPSC (F i) r) :
    AbsConvFPSC (∏ i ∈ s, F i) r ∧
    fpsNormC (∏ i ∈ s, F i) r ≤ ∏ i ∈ s, fpsNormC (F i) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ⟨(absConvFPSC_one r).1, le_of_eq (absConvFPSC_one r).2.1⟩
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    obtain ⟨hFs, hle_s⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨hprod, hle_prod⟩ := absConvFPSC_mul hr hFa hFs
    refine ⟨by rwa [Finset.prod_insert ha], ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hnonneg : 0 ≤ fpsNormC (F a) r := tsum_nonneg fun _ ↦ by positivity
    exact hle_prod.trans (mul_le_mul_of_nonneg_left hle_s hnonneg)

private lemma evalFPSC_finset_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℂ)
    {q : ℂ} (hF : ∀ i ∈ s, AbsConvFPSC (F i) ‖q‖) :
    evalFPSC (∏ i ∈ s, F i) q = ∏ i ∈ s, evalFPSC (F i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (absConvFPSC_one ‖q‖).2.2 q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs := (absConvFPSC_finset_prod s F (norm_nonneg q)
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)).1
    rw [evalFPSC_mul hFa hFs, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma absConvFPSC_list_prod (L : List (PowerSeries ℂ)) {r : ℝ} (hr : 0 ≤ r)
    (hL : ∀ F ∈ L, AbsConvFPSC F r) :
    AbsConvFPSC L.prod r ∧ fpsNormC L.prod r ≤ (L.map (fun F ↦ fpsNormC F r)).prod := by
  induction L with
  | nil => simpa using ⟨(absConvFPSC_one r).1, le_of_eq (absConvFPSC_one r).2.1⟩
  | cons F t ih =>
    have hF := hL F (List.mem_cons_self ..)
    obtain ⟨ht, hle_t⟩ := ih fun G hG ↦ hL G (List.mem_cons_of_mem F hG)
    obtain ⟨hm, hle_m⟩ := absConvFPSC_mul hr hF ht
    refine ⟨by simpa using hm, ?_⟩
    simp only [List.prod_cons, List.map_cons]
    exact hle_m.trans (mul_le_mul_of_nonneg_left hle_t (tsum_nonneg fun _ ↦ by positivity))

private lemma evalFPSC_list_prod (L : List (PowerSeries ℂ)) {q : ℂ}
    (hL : ∀ F ∈ L, AbsConvFPSC F ‖q‖) :
    evalFPSC L.prod q = (L.map (fun F ↦ evalFPSC F q)).prod := by
  induction L with
  | nil => simpa using (absConvFPSC_one ‖q‖).2.2 q
  | cons F t ih =>
    have hF := hL F (List.mem_cons_self ..)
    have ht := (absConvFPSC_list_prod t (norm_nonneg q)
      fun G hG ↦ hL G (List.mem_cons_of_mem F hG)).1
    simp only [List.prod_cons, List.map_cons]
    rw [evalFPSC_mul hF ht, ih fun G hG ↦ hL G (List.mem_cons_of_mem F hG)]

/-- Uniform upper bound on `∏_{k=0}^{N-1} (1 + r^{u + k*m})` independent of `N`. -/
private lemma prod_one_add_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u m N : ℕ) (hm : 0 < m) :
    ∏ k ∈ Finset.range N, (1 + r ^ (u + k * m)) ≤ Real.exp ((1 - r)⁻¹) := by
  have h1 : ∀ k : ℕ, 1 + r ^ (u + k * m) ≤ Real.exp (r ^ (u + k * m)) := fun k ↦ by
    linarith [Real.add_one_le_exp (r ^ (u + k * m))]
  calc
    ∏ k ∈ Finset.range N, (1 + r ^ (u + k * m))
        ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (u + k * m)) :=
          finset_prod_le_prod_real _ (fun k _ ↦ by positivity) (fun k _ ↦ h1 k)
    _ = Real.exp (∑ k ∈ Finset.range N, r ^ (u + k * m)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ k ∈ Finset.range N, r ^ k) := by
          apply Real.exp_le_exp.mpr
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
    _ ≤ Real.exp ((1 - r)⁻¹) := by
          apply Real.exp_le_exp.mpr
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Uniform upper bound on `∏_{k=0}^{N-1} (1 - r^{u + k*m})⁻¹` (skipping `k = 0` if `u = 0`)
independent of `N`, for `0 ≤ r < 1`. -/
private lemma prod_inv_one_sub_le_const {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : EulerianFactor) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∏ k ∈ Finset.range N,
        (if f.u + k * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + k * f.m))⁻¹) ≤ C := by
  let C0 : ℝ := max 1 ‖1 - f.c‖⁻¹
  have hC0_ge : 1 ≤ C0 := le_max_left _ _
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hstep : ∀ k : ℕ, 0 < f.u + k * f.m →
      (1 - r ^ (f.u + k * f.m))⁻¹ ≤ Real.exp (r ^ k / (1 - r)) := by
    intro k hk
    have hle_r : r ^ (f.u + k * f.m) ≤ r := by
      have := pow_le_pow_of_le_one hr0 hr1.le (show 1 ≤ f.u + k * f.m by omega)
      simpa using this
    have hden_pos : 0 < 1 - r ^ (f.u + k * f.m) := by linarith
    have hle_rk : r ^ (f.u + k * f.m) ≤ r ^ k :=
      pow_le_pow_of_le_one hr0 hr1.le (by have := f.hm_pos; nlinarith)
    have hinv_le : (1 - r ^ (f.u + k * f.m))⁻¹ ≤ 1 + r ^ k / (1 - r) := by
      rw [inv_le_iff_one_le_mul₀ hden_pos]
      have h1 : 1 - r ≤ 1 - r ^ (f.u + k * f.m) := by linarith
      have h2 : r ^ (f.u + k * f.m) ≤ r ^ k / (1 - r) * (1 - r ^ (f.u + k * f.m)) := by
        calc r ^ (f.u + k * f.m) ≤ r ^ k := hle_rk
          _ = r ^ k / (1 - r) * (1 - r) := by field_simp [h1r.ne']
          _ ≤ r ^ k / (1 - r) * (1 - r ^ (f.u + k * f.m)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    exact hinv_le.trans (by linarith [Real.add_one_le_exp (r ^ k / (1 - r))])
  have hterm_nonneg : ∀ k : ℕ,
      0 ≤ (if f.u + k * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + k * f.m))⁻¹) := by
    intro k
    split_ifs with h0
    · positivity
    · have hle_r : r ^ (f.u + k * f.m) ≤ r := by
        have := pow_le_pow_of_le_one hr0 hr1.le (show 1 ≤ f.u + k * f.m by omega)
        simpa using this
      have : 0 < 1 - r ^ (f.u + k * f.m) := by linarith
      positivity
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, r ^ k / (1 - r) ≤ ((1 - r) ^ 2)⁻¹ := by
    intro N
    rw [← Finset.sum_div]
    calc
      (∑ k ∈ Finset.range N, r ^ k) / (1 - r)
          ≤ (∑' k : ℕ, r ^ k) / (1 - r) := by
            gcongr
            exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = (1 - r)⁻¹ / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1]
      _ = ((1 - r) ^ 2)⁻¹ := by rw [div_eq_mul_inv, sq, mul_inv]
  refine ⟨C0 * Real.exp (((1 - r) ^ 2)⁻¹), by positivity, fun N ↦ ?_⟩
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have hexp : 1 ≤ Real.exp (((1 - r) ^ 2)⁻¹) := Real.one_le_exp (by positivity)
    nlinarith
  | succ N =>
    rw [Finset.prod_range_succ']
    have hrest : ∏ k ∈ Finset.range N,
        (if f.u + (k + 1) * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + (k + 1) * f.m))⁻¹) ≤
        Real.exp (((1 - r) ^ 2)⁻¹) := by
      calc
        ∏ k ∈ Finset.range N,
            (if f.u + (k + 1) * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + (k + 1) * f.m))⁻¹)
            ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (k + 1) / (1 - r)) := by
              refine finset_prod_le_prod_real _ (fun k _ ↦ hterm_nonneg (k + 1)) fun k _ ↦ ?_
              have hpos : 0 < f.u + (k + 1) * f.m := by have := f.hm_pos; nlinarith
              simp only [hpos.ne', ↓reduceIte]
              exact hstep (k + 1) hpos
        _ = Real.exp (∑ k ∈ Finset.range N, r ^ (k + 1) / (1 - r)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑ k ∈ Finset.range (N + 1), r ^ k / (1 - r)) := by
              apply Real.exp_le_exp.mpr
              rw [Finset.sum_range_succ']
              have : 0 ≤ r ^ 0 / (1 - r) := by positivity
              linarith
        _ ≤ Real.exp (((1 - r) ^ 2)⁻¹) := Real.exp_le_exp.mpr (hsum_le (N + 1))
    by_cases hu0 : f.u = 0
    · have h0 : f.u + 0 * f.m = 0 := by simp [hu0]
      simp only [h0, ↓reduceIte]
      calc
        (∏ k ∈ Finset.range N,
            (if f.u + (k + 1) * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + (k + 1) * f.m))⁻¹)) *
            ‖1 - f.c‖⁻¹
            ≤ Real.exp (((1 - r) ^ 2)⁻¹) * C0 :=
              mul_le_mul hrest (le_max_right _ _) (by positivity) (by positivity)
        _ = C0 * Real.exp (((1 - r) ^ 2)⁻¹) := mul_comm _ _
    · have hpos : 0 < f.u + 0 * f.m := by omega
      have h0le : (1 - r ^ (f.u + 0 * f.m))⁻¹ ≤ Real.exp (r ^ 0 / (1 - r)) := hstep 0 hpos
      have h0nn : 0 ≤ (1 - r ^ (f.u + 0 * f.m))⁻¹ := by
        have := hterm_nonneg 0; simp only [hpos.ne', ↓reduceIte] at this; exact this
      simp only [hpos.ne', ↓reduceIte]
      calc
        (∏ k ∈ Finset.range N,
            (if f.u + (k + 1) * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + (k + 1) * f.m))⁻¹)) *
            (1 - r ^ (f.u + 0 * f.m))⁻¹
            ≤ (∏ k ∈ Finset.range N, Real.exp (r ^ (k + 1) / (1 - r))) *
                Real.exp (r ^ 0 / (1 - r)) := by
              refine mul_le_mul ?_ h0le h0nn (by positivity)
              refine finset_prod_le_prod_real _ (fun k _ ↦ hterm_nonneg (k + 1)) fun k _ ↦ ?_
              have hp : 0 < f.u + (k + 1) * f.m := by have := f.hm_pos; nlinarith
              simp only [hp.ne', ↓reduceIte]
              exact hstep (k + 1) hp
        _ = Real.exp (∑ k ∈ Finset.range (N + 1), r ^ k / (1 - r)) := by
              rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_range_succ']
        _ ≤ Real.exp (((1 - r) ^ 2)⁻¹) := Real.exp_le_exp.mpr (hsum_le (N + 1))
        _ ≤ C0 * Real.exp (((1 - r) ^ 2)⁻¹) := by
              have : 0 ≤ Real.exp (((1 - r) ^ 2)⁻¹) := by positivity
              nlinarith

/-- Bridge theorem (Row 7.2.1): for every `T : EulerianTerm` and every `q : ℂ` with `‖q‖ < 1`,
the formal power series `eulerianTermToFPS T ∈ ℂ[[q]]` converges absolutely to `T.eval q`. -/
theorem eulerianTerm_toFPS_hasSum (T : EulerianTerm) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d : ℕ ↦ (eulerianTermToFPS T).coeff d * q ^ d) (T.eval q) := by
  set r : ℝ := ‖q‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg q
  have hq_exp_eq : ∀ (f : EulerianFactor) (n : ℕ),
      (∏ k ∈ Finset.range (n + f.s), (1 - f.c * q ^ (f.u + k * f.m))) =
        qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s) := by
    intro f n
    unfold qPochhammer
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_add, ← pow_mul, mul_comm k f.m]; ring
  -- 1. Uniform bound & evaluation of each numerator factor `eulerianFactorFPS f n`
  have hnum_factor : ∀ (f : EulerianFactor) (n : ℕ),
      AbsConvFPSC (eulerianFactorFPS f n) r ∧
      fpsNormC (eulerianFactorFPS f n) r ≤ Real.exp ((1 - r)⁻¹) ∧
      evalFPSC (eulerianFactorFPS f n) q = qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s) := by
    intro f n
    have hfc : ‖f.c‖ = 1 := norm_eq_one_of_root_of_unity f.hc_root
    have hF : ∀ k ∈ Finset.range (n + f.s),
        AbsConvFPSC (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m)) r :=
      fun k _ ↦ (absConvFPSC_linear_factor f.c (f.u + k * f.m) r).1
    obtain ⟨hprod, hle⟩ := absConvFPSC_finset_prod (Finset.range (n + f.s))
      (fun k ↦ 1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m)) hr0 hF
    refine ⟨hprod, ?_, ?_⟩
    · calc
        fpsNormC (eulerianFactorFPS f n) r
            ≤ ∏ k ∈ Finset.range (n + f.s),
                fpsNormC (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m)) r := hle
        _ ≤ ∏ k ∈ Finset.range (n + f.s), (1 + r ^ (f.u + k * f.m)) := by
              refine finset_prod_le_prod_real _ (fun k _ ↦ tsum_nonneg fun _ ↦ by positivity) fun k _ ↦ ?_
              have h1 := (absConvFPSC_linear_factor f.c (f.u + k * f.m) r).2.1
              rwa [hfc, one_mul] at h1
        _ ≤ Real.exp ((1 - r)⁻¹) := prod_one_add_le_exp hr0 hq f.u f.m (n + f.s) f.hm_pos
    · unfold eulerianFactorFPS
      rw [evalFPSC_finset_prod _ _ (by simpa [hr_def] using hF), ← hq_exp_eq f n]
      refine Finset.prod_congr rfl fun k _ ↦
        (absConvFPSC_linear_factor f.c (f.u + k * f.m) r).2.2 q
  -- 2. Uniform bound & evaluation of each inverse denominator factor `Ring.inverse (eulerianFactorFPS f n)`
  have hden_factor : ∀ f ∈ T.den, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      AbsConvFPSC (Ring.inverse (eulerianFactorFPS f n)) r ∧
      fpsNormC (Ring.inverse (eulerianFactorFPS f n)) r ≤ C ∧
      evalFPSC (Ring.inverse (eulerianFactorFPS f n)) q =
        (qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))⁻¹ := by
    intro f hf
    have hinv_f := T.hden_inv f hf
    have hfc : ‖f.c‖ = 1 := norm_eq_one_of_root_of_unity f.hc_root
    obtain ⟨C, hC0, hC⟩ := prod_inv_one_sub_le_const hr0 hq f
    refine ⟨C, hC0, fun n ↦ ?_⟩
    have hunit_k : ∀ k ∈ Finset.range (n + f.s),
        IsUnit (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m)) := by
      intro k _
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sub, map_one, map_mul,
        PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X]
      by_cases h0 : f.u + k * f.m = 0
      · have hu0 : f.u = 0 := by omega
        have hc1 : f.c ≠ 1 := fun h ↦ hinv_f ⟨h, hu0⟩
        rw [h0, pow_zero, mul_one]; exact sub_ne_zero.mpr hc1.symm
      · rw [zero_pow h0, mul_zero, sub_zero]; exact one_ne_zero
    have hinv_prod : Ring.inverse (eulerianFactorFPS f n) =
        ∏ k ∈ Finset.range (n + f.s),
          Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m)) :=
      ring_inverse_prod _ _ hunit_k
    have hFk : ∀ k ∈ Finset.range (n + f.s),
        AbsConvFPSC (Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))) r ∧
        fpsNormC (Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))) r ≤
          (if f.u + k * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + k * f.m))⁻¹) ∧
        evalFPSC (Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))) q =
          (1 - f.c * q ^ (f.u + k * f.m))⁻¹ := by
      intro k _
      by_cases h0 : f.u + k * f.m = 0
      · have hu0 : f.u = 0 := by omega
        have hc1 : f.c ≠ 1 := fun h ↦ hinv_f ⟨h, hu0⟩
        simp only [h0, ↓reduceIte]
        have hz := absConvFPSC_inv_linear_zero hc1 r
        exact ⟨hz.1, le_of_eq hz.2.1, hz.2.2 q⟩
      · simp only [h0, ↓reduceIte]
        have hp := absConvFPSC_inv_linear_pos hfc (Nat.pos_of_ne_zero h0) hr0 hq
        exact ⟨hp.1, hp.2.1, hp.2.2 q le_rfl⟩
    rw [hinv_prod]
    obtain ⟨hprod, hle⟩ := absConvFPSC_finset_prod (Finset.range (n + f.s))
      (fun k ↦ Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))) hr0
      (fun k hk ↦ (hFk k hk).1)
    refine ⟨hprod, ?_, ?_⟩
    · calc
        fpsNormC _ r ≤ ∏ k ∈ Finset.range (n + f.s),
            fpsNormC (Ring.inverse (1 - PowerSeries.C f.c * PowerSeries.X ^ (f.u + k * f.m))) r := hle
        _ ≤ ∏ k ∈ Finset.range (n + f.s),
              (if f.u + k * f.m = 0 then ‖1 - f.c‖⁻¹ else (1 - r ^ (f.u + k * f.m))⁻¹) :=
            finset_prod_le_prod_real _ (fun k _ ↦ tsum_nonneg fun _ ↦ by positivity)
              (fun k hk ↦ (hFk k hk).2.1)
        _ ≤ C := hC (n + f.s)
    · rw [evalFPSC_finset_prod _ _ (fun k hk ↦ by simpa [hr_def] using (hFk k hk).1),
        ← hq_exp_eq f n, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ (hFk k hk).2.2
  -- 3. Combine across `T.num` and `T.den` to get a constant `M ≥ 0` independent of `n`
  have hden_list : ∃ M_den : ℝ, 0 ≤ M_den ∧ ∀ n : ℕ,
      AbsConvFPSC (Ring.inverse ((T.den.map (fun f ↦ eulerianFactorFPS f n)).prod)) r ∧
      fpsNormC (Ring.inverse ((T.den.map (fun f ↦ eulerianFactorFPS f n)).prod)) r ≤ M_den ∧
      evalFPSC (Ring.inverse ((T.den.map (fun f ↦ eulerianFactorFPS f n)).prod)) q =
        ((T.den.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod)⁻¹ := by
    have haux : ∀ L : List EulerianFactor, (∀ f ∈ L, f ∈ T.den) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
          AbsConvFPSC (Ring.inverse ((L.map (fun f ↦ eulerianFactorFPS f n)).prod)) r ∧
          fpsNormC (Ring.inverse ((L.map (fun f ↦ eulerianFactorFPS f n)).prod)) r ≤ M ∧
          evalFPSC (Ring.inverse ((L.map (fun f ↦ eulerianFactorFPS f n)).prod)) q =
            ((L.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod)⁻¹ := by
      intro L hL
      induction L with
      | nil =>
        refine ⟨1, zero_le_one, fun n ↦ ?_⟩
        simp only [List.map_nil, List.prod_nil, Ring.inverse_one, inv_one]
        exact ⟨(absConvFPSC_one r).1, le_of_eq (absConvFPSC_one r).2.1, (absConvFPSC_one r).2.2 q⟩
      | cons f rest ih =>
        obtain ⟨Cf, hCf0, hCf⟩ := hden_factor f (hL f (List.mem_cons_self ..))
        obtain ⟨Cr, hCr0, hCr⟩ := ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
        refine ⟨Cf * Cr, mul_nonneg hCf0 hCr0, fun n ↦ ?_⟩
        have huf : IsUnit (eulerianFactorFPS f n) :=
          eulerianFactorFPS_isUnit_of_den (T.hden_inv f (hL f (List.mem_cons_self ..))) n
        have hur : IsUnit ((rest.map (fun g ↦ eulerianFactorFPS g n)).prod) := by
          refine list_isUnit_prod _ fun x hx ↦ ?_
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
          exact eulerianFactorFPS_isUnit_of_den (T.hden_inv g (hL g (List.mem_cons_of_mem f hg))) n
        have hinv_cons : Ring.inverse (((f :: rest).map (fun g ↦ eulerianFactorFPS g n)).prod) =
            Ring.inverse (eulerianFactorFPS f n) *
              Ring.inverse ((rest.map (fun g ↦ eulerianFactorFPS g n)).prod) := by
          rw [List.map_cons, List.prod_cons]
          have hmul := ring_inverse_list_prod
            [eulerianFactorFPS f n, (rest.map (fun g ↦ eulerianFactorFPS g n)).prod]
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> assumption)
          simpa using hmul
        rw [hinv_cons]
        obtain ⟨hm, hle⟩ := absConvFPSC_mul hr0 (hCf n).1 (hCr n).1
        refine ⟨hm, ?_, ?_⟩
        · exact hle.trans (mul_le_mul (hCf n).2.1 (hCr n).2.1
            (tsum_nonneg fun _ ↦ by positivity) hCf0)
        · rw [evalFPSC_mul (by simpa [hr_def] using (hCf n).1) (by simpa [hr_def] using (hCr n).1),
            (hCf n).2.2, (hCr n).2.2, List.map_cons, List.prod_cons, mul_inv]
    exact haux T.den fun _ h ↦ h
  obtain ⟨M_den, hMden0, hMden⟩ := hden_list
  let M_num : ℝ := Real.exp ((1 - r)⁻¹) ^ T.num.length
  have hnum_list : ∀ n : ℕ,
      AbsConvFPSC ((T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) r ∧
      fpsNormC ((T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) r ≤ M_num ∧
      evalFPSC ((T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) q =
        (T.num.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod := by
    intro n
    have hL : ∀ F ∈ T.num.map (fun f ↦ eulerianFactorFPS f n), AbsConvFPSC F r := by
      intro F hF
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hF
      exact (hnum_factor f n).1
    obtain ⟨hprod, hle⟩ := absConvFPSC_list_prod _ hr0 hL
    refine ⟨hprod, ?_, ?_⟩
    · calc
        fpsNormC _ r ≤ ((T.num.map (fun f ↦ eulerianFactorFPS f n)).map (fun F ↦ fpsNormC F r)).prod := hle
        _ ≤ M_num := by
              rw [List.map_map]
              have hlen : ∀ L : List EulerianFactor,
                  (L.map ((fun F ↦ fpsNormC F r) ∘ fun f ↦ eulerianFactorFPS f n)).prod ≤
                    Real.exp ((1 - r)⁻¹) ^ L.length := by
                intro L
                induction L with
                | nil => simp
                | cons f rest ih =>
                  simp only [List.map_cons, Function.comp_apply, List.prod_cons, List.length_cons,
                    pow_succ']
                  exact mul_le_mul (hnum_factor f n).2.1 ih
                    (List.prod_nonneg fun x hx ↦ by
                      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
                      exact tsum_nonneg fun _ ↦ by positivity)
                    (by positivity)
              exact hlen T.num
    · rw [evalFPSC_list_prod _ (by simpa [hr_def] using hL), List.map_map]
      congr 1
      refine List.map_congr_left fun f _ ↦ (hnum_factor f n).2.2
  -- 4. Summand bound & evaluation for every `n : ℕ`
  let M : ℝ := M_num * M_den
  have hM0 : 0 ≤ M := by positivity
  have hsummand : ∀ n : ℕ,
      AbsConvFPSC (eulerianTermSummandFPS T n) r ∧
      fpsNormC (eulerianTermSummandFPS T n) r ≤ r ^ (T.expNat n) * M ∧
      evalFPSC (eulerianTermSummandFPS T n) q =
        q ^ (T.expNat n) *
          (T.num.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod /
          (T.den.map (fun f ↦ qPochhammer (f.c * q ^ f.u) (q ^ f.m) (n + f.s))).prod := by
    intro n
    have hX := absConvFPSC_X_pow (T.expNat n) r
    obtain ⟨hN, hNle, hNe⟩ := hnum_list n
    obtain ⟨hD, hDle, hDe⟩ := hMden n
    obtain ⟨hXN, hXNle⟩ := absConvFPSC_mul hr0 hX.1 hN
    obtain ⟨hXND, hXNDle⟩ := absConvFPSC_mul hr0 hXN hD
    refine ⟨hXND, ?_, ?_⟩
    · have hXN_nn : 0 ≤ fpsNormC (PowerSeries.X ^ T.expNat n) r *
          fpsNormC ((T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) r :=
        mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
      calc
        fpsNormC (eulerianTermSummandFPS T n) r
            ≤ fpsNormC (PowerSeries.X ^ T.expNat n * (T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) r *
                fpsNormC (Ring.inverse ((T.den.map (fun f ↦ eulerianFactorFPS f n)).prod)) r := hXNDle
        _ ≤ (fpsNormC (PowerSeries.X ^ T.expNat n) r *
              fpsNormC ((T.num.map (fun f ↦ eulerianFactorFPS f n)).prod) r) * M_den :=
              mul_le_mul hXNle hDle (tsum_nonneg fun _ ↦ by positivity) hXN_nn
        _ ≤ (r ^ T.expNat n * M_num) * M_den := by
              rw [hX.2.1]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hNle (pow_nonneg hr0 _)) hMden0
        _ = r ^ T.expNat n * M := by simp only [M]; ring
    · unfold eulerianTermSummandFPS
      rw [evalFPSC_mul (by simpa [hr_def] using hXN) (by simpa [hr_def] using hD),
        evalFPSC_mul (by simpa [hr_def] using hX.1) (by simpa [hr_def] using hN),
        hX.2.2 q, hNe, hDe, div_eq_mul_inv]
  -- 5. Summability of `r ^ (T.expNat n)` from `eulerian_expNat_lower`
  obtain ⟨Cexp, hCexp⟩ := eulerian_expNat_lower T
  have hsum_exp : Summable (fun n : ℕ ↦ r ^ (T.expNat n)) := by
    by_cases hr_pos : r = 0
    · refine summable_of_ne_finset_zero (s := Finset.range (Cexp + 1)) fun n hn ↦ ?_
      have hgt : Cexp < n := by simp only [Finset.mem_range, not_lt] at hn; omega
      have hpos : T.expNat n ≠ 0 := by have := hCexp n; omega
      rw [hr_pos, zero_pow hpos]
    · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_pos)
      have hsr : Real.sqrt r < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; simpa using hq
      have hgeom : Summable (fun n : ℕ ↦ (Real.sqrt r) ^ n) :=
        summable_geometric_of_lt_one (Real.sqrt_nonneg r) hsr
      have hmul := hgeom.mul_left ((Real.sqrt r) ^ Cexp)⁻¹
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmul
      have h1 : (Real.sqrt r) ^ (2 * T.expNat n + Cexp) ≤ (Real.sqrt r) ^ n :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg r) hsr.le (hCexp n)
      have h2 : (Real.sqrt r) ^ (2 * T.expNat n + Cexp) = r ^ (T.expNat n) * (Real.sqrt r) ^ Cexp := by
        rw [pow_add, pow_mul, Real.sq_sqrt hr0]
      have hposC : 0 < (Real.sqrt r) ^ Cexp := pow_pos (Real.sqrt_pos.mpr hrp) Cexp
      rw [h2] at h1
      calc
        r ^ (T.expNat n) = ((Real.sqrt r) ^ Cexp)⁻¹ * (r ^ (T.expNat n) * (Real.sqrt r) ^ Cexp) := by
          field_simp [hposC.ne']
        _ ≤ ((Real.sqrt r) ^ Cexp)⁻¹ * (Real.sqrt r) ^ n :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  -- 6. Double-sum Fubini over `ℕ × ℕ`
  let F : ℕ × ℕ → ℂ := fun p ↦ (eulerianTermSummandFPS T p.1).coeff p.2 * q ^ p.2
  have hF_norm_summable : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · have h1 := (hsummand n).1
      simpa [F, AbsConvFPSC, norm_mul, norm_pow, hr_def] using h1
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hsum_exp.mul_right M)
      simpa [F, norm_mul, norm_pow, hr_def, fpsNormC] using (hsummand n).2.1
  have hF_summable : Summable F := hF_norm_summable.of_norm
  have hF_swap_summable : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_summable
  have hcoeff_fin : ∀ d : ℕ, Summable (fun n : ℕ ↦ (eulerianTermSummandFPS T n).coeff d) := by
    intro d
    refine summable_of_ne_finset_zero (s := Finset.range (2 * d + Cexp + 1)) fun n hn ↦ ?_
    have hgt : 2 * d + Cexp < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    have hdlt : d < T.expNat n := by have := hCexp n; omega
    unfold eulerianTermSummandFPS
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hnotle : ¬ T.expNat n ≤ d := by omega
    simp [hnotle]
  have hF_norm_swap : Summable (fun p : ℕ × ℕ ↦ ‖F (p.2, p.1)‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_norm_summable
  have hsum_d_norm : Summable (fun d : ℕ ↦ ∑' n : ℕ, ‖F (n, d)‖) :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hF_norm_swap).2
  have hsum_d : Summable (fun d : ℕ ↦ ∑' n : ℕ, F (n, d)) := by
    refine Summable.of_norm_bounded hsum_d_norm fun d ↦ ?_
    exact norm_tsum_le_tsum_norm (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hF_norm_swap).1 d)
  have htsum_eq : ∑' d : ℕ, ∑' n : ℕ, F (n, d) = ∑' n : ℕ, ∑' d : ℕ, F (n, d) := by
    rw [← hF_swap_summable.tsum_prod]
    have hswap : (∑' p : ℕ × ℕ, F (p.2, p.1)) = ∑' p : ℕ × ℕ, F p :=
      (Equiv.prodComm ℕ ℕ).tsum_eq F
    rw [hswap, hF_summable.tsum_prod]
  have hhasSum_d : HasSum (fun d : ℕ ↦ ∑' n : ℕ, F (n, d)) (∑' n : ℕ, ∑' d : ℕ, F (n, d)) :=
    htsum_eq ▸ hsum_d.hasSum
  have hcol : (fun d : ℕ ↦ ∑' n : ℕ, F (n, d)) = (fun d : ℕ ↦ (eulerianTermToFPS T).coeff d * q ^ d) := by
    funext d
    simp only [F, eulerianTermToFPS, PowerSeries.coeff_mk]
    exact (hcoeff_fin d).tsum_mul_right (q ^ d)
  have hrow : (∑' n : ℕ, ∑' d : ℕ, F (n, d)) = T.eval q := by
    unfold EulerianTerm.eval
    refine tsum_congr fun n ↦ (hsummand n).2.2
  rw [hcol, hrow] at hhasSum_d
  exact hhasSum_d

/-- Bridge theorem (Row 7.2.1): any formal Eulerian power series `F ∈ ℂ[[q]]` (`IsEulerianFPS F`)
evaluates on the open unit disc `{q | ‖q‖ < 1}` to an analytic Eulerian function
(`SeventeenFunctions.IsEulerian (evalFPSC F)`). -/
theorem isEulerianFPS_implies_isEulerian {F : PowerSeries ℂ} (hF : IsEulerianFPS F) :
    IsEulerian (evalFPSC F) := by
  obtain ⟨L, rfl⟩ := hF
  refine ⟨L, fun q hq ↦ ?_⟩
  have hhas : HasSum (fun d : ℕ ↦ ((L.map eulerianTermToFPS).sum.coeff d) * q ^ d)
      ((L.map (fun T ↦ T.eval q)).sum) := by
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, map_zero, zero_mul]
      exact hasSum_zero
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add, add_mul]
      exact (eulerianTerm_toFPS_hasSum T hq).add ih
  exact hhas.tsum_eq

end Entry7_2_1

/-! ============================================================================
    Row 7.3.2 (`SeventeenFunctions.Fifth.f0` — all ten fifth-order functions)
    ============================================================================ -/

section Entry7_3_2

open MockTheta.SeventeenFunctions (IsEulerian allTwentySeries all_twenty_eulerian all_converge)
open MockTheta.SeventeenFunctions.Fifth
open MockTheta.BaileyChain (qPochhammer)

/-- Enumeration of all ten fifth-order mock theta functions (alias of `SeventeenFunctions.Fifth.FifthFn`). -/
abbrev FifthOrderFn := MockTheta.SeventeenFunctions.Fifth.FifthFn

/-- Explicit list of all ten fifth-order mock theta functions in TeX order. -/
noncomputable def allTenFifthOrderList : List (ℂ → ℂ) :=
  [f0, f1, F0, F1, psi0, psi1, phi0, phi1, chi0, chi1]

/-- All ten fifth-order functions exposed by `FifthOrderFn.series` match their exact defining
`q`-series in `MockTheta.Kernel.FifthOrder`. -/
theorem allTenFifthOrder_eq_kernel :
    (FifthFn.f0.series = fun q ↦ ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer (-q) q n) ∧
    (FifthFn.f1.series = fun q ↦ ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer (-q) q n) ∧
    (FifthFn.F0.series = fun q ↦ ∑' n : ℕ, q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n) ∧
    (FifthFn.F1.series = fun q ↦ ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1)) ∧
    (FifthFn.psi0.series = fun q ↦ ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * qPochhammer (-q) q n) ∧
    (FifthFn.psi1.series = fun q ↦ ∑' n : ℕ, q ^ (n * (n + 1) / 2) * qPochhammer (-q) q n) ∧
    (FifthFn.phi0.series = fun q ↦ ∑' n : ℕ, q ^ (n ^ 2) * qPochhammer (-q) (q ^ 2) n) ∧
    (FifthFn.phi1.series = fun q ↦ ∑' n : ℕ, q ^ ((n + 1) ^ 2) * qPochhammer (-q) (q ^ 2) n) ∧
    (FifthFn.chi0.series = fun q ↦ ∑' n : ℕ, q ^ n / qPochhammer (q ^ (n + 1)) q n) ∧
    (FifthFn.chi1.series = fun q ↦ ∑' n : ℕ, q ^ n / qPochhammer (q ^ (n + 1)) q (n + 1)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every one of the ten fifth-order mock theta functions is Eulerian (`SeventeenFunctions.IsEulerian`) and
holomorphic on the open unit disc `‖q‖ < 1`. -/
theorem allTenFifthOrder_isEulerian_and_differentiableOn (M : FifthOrderFn) :
    IsEulerian M.series ∧ DifferentiableOn ℂ M.series {q : ℂ | ‖q‖ < 1} := by
  have hmem : M.series ∈ allTwentySeries := by
    cases M <;> simp [FifthFn.series, allTwentySeries]
  obtain ⟨T, hT⟩ := all_twenty_eulerian M.series hmem
  exact ⟨⟨[T], fun q hq ↦ by simpa using hT q hq⟩, all_converge.2 M.series hmem⟩

end Entry7_3_2

/-! ============================================================================
    Row 9.2.4 (`HarmonicMaassForm`, `HarmonicMaassFormMG`,
    `harmonicSpace`): guarded definitions carrying TeX group/character/finite-index
    constraints + equivalence with existing `HarmonicMaass` definitions
    ============================================================================ -/

section Entry9_2_4

open MockTheta.HarmonicMaass (HarmonicMaassForm HarmonicMaassFormMG harmonicSpace)

/-- Guarded wrapper around `HarmonicMaassForm k2 Γ χ` taking proof arguments `0 < N`,
`Odd k2 → 4 ∣ N`, `Γ ∈ {Γ₀(N), Γ₁(N)}`, and `∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1`.
Caveats:
1. The `χ` guard `_hχ` imposes **only** unitarity on integers coprime to `N` (units mod `N`),
   **not** periodicity modulo `N` or multiplicativity — `χ` is not required to be a
   `DirichletCharacter ℂ N` (unlike the TeX's Nebentypus modulo `N`, l. 24543–24544).
2. All four guards (`_hN`, `_hN4`, `_hΓ`, `_hχ`) are unused proof arguments, so this set is
   `rfl`-equal to the unguarded `HarmonicMaassForm k2 Γ χ` (`HarmonicMaassFormGuarded_eq`). -/
def HarmonicMaassFormGuarded (k2 : ℤ) (N : ℕ) (_hN : 0 < N) (_hN4 : Odd k2 → 4 ∣ N)
    (Γ : Subgroup SL(2, ℤ))
    (_hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : ℤ → ℂ) (_hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) : Set (ℂ → ℂ) :=
  HarmonicMaassForm k2 Γ χ

/-- Guarded wrapper around `HarmonicMaassFormMG k2 Γ χ` with the same proof arguments as
`HarmonicMaassFormGuarded`. As there, `_hχ` imposes **only** unitarity on integers coprime to `N`
(`∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1`, **not** periodicity or multiplicativity — not a
`DirichletCharacter ℂ N`), and all four guards are unused proof arguments so this set is
`rfl`-equal to the unguarded `HarmonicMaassFormMG k2 Γ χ` (`HarmonicMaassFormMGGuarded_eq`). -/
def HarmonicMaassFormMGGuarded (k2 : ℤ) (N : ℕ) (_hN : 0 < N) (_hN4 : Odd k2 → 4 ∣ N)
    (Γ : Subgroup SL(2, ℤ))
    (_hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : ℤ → ℂ) (_hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) : Set (ℂ → ℂ) :=
  HarmonicMaassFormMG k2 Γ χ

/-- Guarded wrapper around `harmonicSpace w Γ v` carrying `_hΓ : Γ.FiniteIndex` as a parameter.
The guard `_hΓ` is an unused proof argument, so this set is `rfl`-equal to the unguarded
`harmonicSpace w Γ v` (`harmonicSpaceGuarded_eq`). -/
def harmonicSpaceGuarded (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (_hΓ : Γ.FiniteIndex)
    (v : SL(2, ℤ) → ℂ) : Set (ℂ → ℂ) :=
  harmonicSpace w Γ v

theorem HarmonicMaassFormGuarded_eq (k2 : ℤ) (N : ℕ) (hN : 0 < N) (hN4 : Odd k2 → 4 ∣ N)
    (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : ℤ → ℂ) (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) :
    HarmonicMaassFormGuarded k2 N hN hN4 Γ hΓ χ hχ = HarmonicMaassForm k2 Γ χ :=
  rfl

theorem HarmonicMaassFormMGGuarded_eq (k2 : ℤ) (N : ℕ) (hN : 0 < N) (hN4 : Odd k2 → 4 ∣ N)
    (Γ : Subgroup SL(2, ℤ))
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    (χ : ℤ → ℂ) (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) :
    HarmonicMaassFormMGGuarded k2 N hN hN4 Γ hΓ χ hχ = HarmonicMaassFormMG k2 Γ χ :=
  rfl

theorem harmonicSpaceGuarded_eq (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (hΓ : Γ.FiniteIndex)
    (v : SL(2, ℤ) → ℂ) :
    harmonicSpaceGuarded w Γ hΓ v = harmonicSpace w Γ v :=
  rfl

/-- Under the guard hypotheses of `HarmonicMaassFormGuarded` (`hN4`, `hΓ`, and unitarity `hχ` on
integers coprime to `N`), half-integral weight (`Odd k2`) guarantees `Γ ≤ Γ₀(4)` (so `slash k2`
evaluates `epsD`/`extJacobiSym` exclusively on `Γ₀(4)`) and `∀ γ ∈ Γ, ‖χ (γ 1 1)‖ = 1`. -/
theorem HarmonicMaassFormGuarded_domain_props {k2 : ℤ} {N : ℕ} (hN4 : Odd k2 → 4 ∣ N)
    {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ = CongruenceSubgroup.Gamma0 N ∨ Γ = CongruenceSubgroup.Gamma1 N)
    {χ : ℤ → ℂ} (hχ : ∀ d : ℤ, IsCoprime d (N : ℤ) → ‖χ d‖ = 1) :
    (Odd k2 → Γ ≤ CongruenceSubgroup.Gamma0 4) ∧
    (∀ γ ∈ Γ, ‖χ (γ 1 1)‖ = 1) := by
  have hGamma0_le : ∀ γ ∈ Γ, (N : ℤ) ∣ γ 1 0 := by
    intro γ hγ
    rcases hΓ with rfl | rfl
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp
        ((CongruenceSubgroup.Gamma0_mem).mp hγ)
    · have h1 := ((CongruenceSubgroup.Gamma1_mem N γ).mp hγ).2.2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp h1
  refine ⟨fun hodd γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (hN4 hodd)) (hGamma0_le γ hγ)
  · apply hχ (γ 1 1)
    obtain ⟨k, hk⟩ := hGamma0_le γ hγ
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
    exact ⟨γ 0 0, -(γ 0 1 * k), by rw [hk] at hdet; linarith⟩

end Entry9_2_4

/-! ============================================================================
    Row MockFull.1 (`ThirdOrder.IsMockThetaFull`):
    unified comparison across `IsMockThetaFull`, `IsMockThetaUnnormalised`, and
    `IsMockThetaFiniteSums` for all 17 functions and `1/(q; q)_∞`
    ============================================================================ -/

section EntryMockFull_1

open MockTheta.ThirdOrder (IsMockThetaFull IsMockThetaUnnormalised IsMockThetaFiniteSums
  seventeen_series_isMockThetaFull seventeen_isMockThetaUnnormalised
  seventeen_isMockThetaFiniteSums not_isMockThetaFull_inv_qPochhammerInf
  not_isMockThetaUnnormalised_inv_qPochhammerInf not_isMockThetaFiniteSums_inv_qPochhammerInf)
open MockTheta.SeventeenFunctions (SeventeenFn)
open MockTheta.BaileyChain (qPochhammerInf)

/-- Unified comparison of the three mock theta predicates (`IsMockThetaFull`,
`IsMockThetaUnnormalised`, `IsMockThetaFiniteSums`): every one of Ramanujan's 17 functions
satisfies all three, while the modular form `1 / (q; q)_∞` fails all three. -/
theorem isMockThetaFull_and_unnormalised_and_finiteSums_seventeen :
    (∀ M : SeventeenFn,
      IsMockThetaFull M.series ∧
      IsMockThetaUnnormalised M.series ∧
      IsMockThetaFiniteSums M.series) ∧
    (¬ IsMockThetaFull (fun q ↦ (qPochhammerInf q q)⁻¹) ∧
     ¬ IsMockThetaUnnormalised (fun q ↦ (qPochhammerInf q q)⁻¹) ∧
     ¬ IsMockThetaFiniteSums (fun q ↦ (qPochhammerInf q q)⁻¹)) :=
  ⟨fun M ↦ ⟨seventeen_series_isMockThetaFull M,
            seventeen_isMockThetaUnnormalised M,
            seventeen_isMockThetaFiniteSums M⟩,
   ⟨not_isMockThetaFull_inv_qPochhammerInf,
    not_isMockThetaUnnormalised_inv_qPochhammerInf,
    not_isMockThetaFiniteSums_inv_qPochhammerInf⟩⟩

end EntryMockFull_1

end MockTheta.Extras.Guarded2
