import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Setup
import MockTheta.IndefiniteTheta.Theta
import MockTheta.IndefiniteTheta.Convergence

/-!
# Elliptic and modular properties of indefinite theta series

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.4 Elliptic and modular properties.

Zwegers' Proposition 2.7 for `ϑ = ϑ^{c₁,c₂}_A(z; τ)`: the cocycle relation in the cone vectors, the
elliptic law, the symmetry `z ↦ -z`, continuity in the cone vectors, the boundary behaviour, the
`T`-law and the `S`-law; and the analytic inputs: the Fourier transform of a Gaussian on `ℝ^r` (real
and complex matrix), Poisson summation on `ℝ^r`, and the Fourier transform of the weight (Zwegers 2.8).

## Main declarations
* `MockTheta.IndefiniteTheta.indefThetaZ_cocycle`, `MockTheta.IndefiniteTheta.indefThetaZ_elliptic`,
  `MockTheta.IndefiniteTheta.indefThetaZ_neg`, `MockTheta.IndefiniteTheta.indefThetaZ_continuousOn_cones`,
  `MockTheta.IndefiniteTheta.indefThetaZ_boundary`, `MockTheta.IndefiniteTheta.indefThetaZ_T` — Proposition
  `p3:prop:props`(1)–(6).
* `MockTheta.IndefiniteTheta.gaussian_fourier_rdim` — Lemma `p3:lem:gaussFT`.
* `MockTheta.IndefiniteTheta.gaussian_fourier_complex_matrix` — Lemma `p3:lem:gaussFTcx`.
* `MockTheta.IndefiniteTheta.poisson_summation_rdim` — Lemma `p3:lem:poissonr`.
* `MockTheta.IndefiniteTheta.indefWeight_fourier` — Lemma `p3:lem:fourier` (Zwegers 2.8).
* `MockTheta.IndefiniteTheta.indefTheta_Slaw` — Proposition `p3:prop:Slaw` (the `S`-law).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.4.1`, `4.4.2`, `4.4.3`,
`4.4.4`, `4.4.5`, `4.4.6`.

`ϑ = ϑ^{c₁,c₂}_A(z; τ)` is `indefThetaZ A c₁ c₂ z τ`. `(-iτ)^{r/2}` is `sqrtBranch (-I * τ) ^ r` and
`(-iτ)^{-r/2}` is `(sqrtBranch (-I * τ))⁻¹ ^ r` (`r`-th powers of the principal root, as in the TeX).
Sums over `p ∈ A⁻¹ℤ^r / ℤ^r` run over a finite set of representatives `P` (`IsDualReps A P`). `z / τ`
and `z + p τ` are taken componentwise. Integrals over `ℝ^r` are over `Fin r → ℝ` with its product
Lebesgue measure. In `poisson_summation_rdim` the norm is Mathlib's sup norm; a Gaussian bound in it is
equivalent to one in the Euclidean norm.
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix Filter Topology Set MeasureTheory
open MockTheta.LerchSums (sqrtBranch)

variable {r : ℕ}

/-- `ℝ^r → ℂ^r`, componentwise. -/
noncomputable def toC (x : Fin r → ℝ) : Fin r → ℂ := fun i ↦ (x i : ℂ)

/-! ## Row 4.4.1 (`p3:prop:props`) -/
private lemma B_add_left (F : IndefForm r) (x y z : Fin r → ℝ) : F.B (x + y) z = F.B x z + F.B y z := by
  simp [IndefForm.B, bilinForm, add_dotProduct]
private lemma B_add_right (F : IndefForm r) (x y z : Fin r → ℝ) : F.B x (y + z) = F.B x y + F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_add, dotProduct_add]
private lemma B_smul_left (F : IndefForm r) (t : ℝ) (x z : Fin r → ℝ) : F.B (t • x) z = t * F.B x z := by
  simp [IndefForm.B, bilinForm, smul_dotProduct]
private lemma B_smul_right (F : IndefForm r) (t : ℝ) (x z : Fin r → ℝ) : F.B x (t • z) = t * F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_smul, dotProduct_smul]
private lemma B_neg_left (F : IndefForm r) (x z : Fin r → ℝ) : F.B (-x) z = -F.B x z := by
  simp [IndefForm.B, bilinForm]
private lemma B_sub_left (F : IndefForm r) (x y z : Fin r → ℝ) : F.B (x - y) z = F.B x z - F.B y z := by
  simp [IndefForm.B, bilinForm, sub_dotProduct]
private lemma B_sub_right (F : IndefForm r) (x y z : Fin r → ℝ) : F.B x (y - z) = F.B x y - F.B x z := by
  simp [IndefForm.B, bilinForm, mulVec_sub, dotProduct_sub]
private lemma B_comm (F : IndefForm r) (x y : Fin r → ℝ) : F.B x y = F.B y x := by
  have hs : (F.A.map (Int.cast : ℤ → ℝ))ᵀ = F.A.map (Int.cast : ℤ → ℝ) := by
    rw [← transpose_map, F.isSymm.eq]
  simp only [IndefForm.B, bilinForm]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
private lemma B_self (F : IndefForm r) (x : Fin r → ℝ) : F.B x x = 2 * F.Q x := by
  simp only [IndefForm.B, IndefForm.Q, quadForm, bilinForm]; ring
private lemma Q_add (F : IndefForm r) (x y : Fin r → ℝ) : F.Q (x + y) = F.Q x + F.Q y + F.B x y := by
  have h := B_self F (x + y)
  rw [B_add_left, B_add_right, B_add_right, B_self, B_self, B_comm F y x] at h
  linarith
private lemma Q_smul (F : IndefForm r) (t : ℝ) (x : Fin r → ℝ) : F.Q (t • x) = t ^ 2 * F.Q x := by
  have h := B_self F (t • x)
  rw [B_smul_left, B_smul_right, B_self] at h
  linarith
private lemma Q_zero (F : IndefForm r) : F.Q 0 = 0 := by
  simp [IndefForm.Q, quadForm]
private lemma B_zero_right (F : IndefForm r) (x : Fin r → ℝ) : F.B x 0 = 0 := by
  simp [IndefForm.B, bilinForm]
private lemma B_zero_left (F : IndefForm r) (x : Fin r → ℝ) : F.B 0 x = 0 := by
  simp [IndefForm.B, bilinForm]
/-- Non-degeneracy: `B(w, ·) ≠ 0` for `w ≠ 0`. -/
private lemma B_nondeg (F : IndefForm r) {w : Fin r → ℝ} (hw : w ≠ 0) : ∃ y, F.B w y ≠ 0 := by
  set M := F.A.map (Int.cast : ℤ → ℝ)
  have hdet : M.det ≠ 0 := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact_mod_cast F.det_ne_zero
  have hMw : M *ᵥ w ≠ 0 := fun h ↦ hw (eq_zero_of_mulVec_eq_zero hdet h)
  refine ⟨M *ᵥ w, ?_⟩
  rw [B_comm]
  simp only [IndefForm.B, bilinForm]
  change M *ᵥ w ⬝ᵥ M *ᵥ w ≠ 0
  exact fun h ↦ hMw (dotProduct_self_eq_zero.1 h)



/-! ### Complex `B`, `Q` -/

private lemma BC_add_left (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A (x + y) z = bilinFormC A x z + bilinFormC A y z := by
  simp [bilinFormC, add_dotProduct]
private lemma BC_add_right (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A x (y + z) = bilinFormC A x y + bilinFormC A x z := by
  simp [bilinFormC, mulVec_add, dotProduct_add]
private lemma BC_sub_left (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A (x - y) z = bilinFormC A x z - bilinFormC A y z := by
  simp [bilinFormC, sub_dotProduct]
private lemma BC_sub_right (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A x (y - z) = bilinFormC A x y - bilinFormC A x z := by
  simp [bilinFormC, mulVec_sub, dotProduct_sub]
private lemma BC_smul_right (A : Matrix (Fin r) (Fin r) ℤ) (t : ℂ) (x z : Fin r → ℂ) :
    bilinFormC A x (t • z) = t * bilinFormC A x z := by
  simp [bilinFormC, mulVec_smul, dotProduct_smul]
private lemma BC_neg_left (A : Matrix (Fin r) (Fin r) ℤ) (x z : Fin r → ℂ) :
    bilinFormC A (-x) z = -bilinFormC A x z := by
  simp [bilinFormC]
private lemma BC_neg_right (A : Matrix (Fin r) (Fin r) ℤ) (x z : Fin r → ℂ) :
    bilinFormC A x (-z) = -bilinFormC A x z := by
  simp [bilinFormC, mulVec_neg]
private lemma BC_comm (F : IndefForm r) (x y : Fin r → ℂ) :
    bilinFormC F.A x y = bilinFormC F.A y x := by
  have hs : (F.A.map (Int.cast : ℤ → ℂ))ᵀ = F.A.map (Int.cast : ℤ → ℂ) := by
    rw [← transpose_map, F.isSymm.eq]
  simp only [bilinFormC]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
private lemma QC_eq (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℂ) :
    quadFormC A x = bilinFormC A x x / 2 := by
  simp only [quadFormC]; ring
private lemma BC_ofReal (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    bilinFormC A (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) = (bilinForm A x y : ℂ) := by
  simp only [bilinFormC, bilinForm, dotProduct, mulVec, Matrix.map_apply]
  push_cast; rfl
private lemma QC_ofReal (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℝ) :
    quadFormC A (fun i ↦ (x i : ℂ)) = (quadForm A x : ℂ) := by
  rw [quadFormC, BC_ofReal, quadForm]
  simp only [bilinForm]; push_cast; ring
/-- `B(n, μ) ∈ ℤ` for `n ∈ ℤ^r`, `μ ∈ A⁻¹ℤ^r`. -/
private lemma B_dual_int (A : Matrix (Fin r) (Fin r) ℤ) {μ : Fin r → ℝ} (hμ : μ ∈ dualLattice A)
    (n : Fin r → ℤ) : ∃ k : ℤ, bilinForm A (fun i ↦ (n i : ℝ)) μ = k := by
  obtain ⟨m, hm⟩ := hμ
  refine ⟨∑ i, n i * m i, ?_⟩
  simp only [bilinForm, hm, dotProduct]; push_cast; rfl

/-! ### Termwise identities -/

private lemma charA_add_real (z : Fin r → ℂ) (τ : ℂ) (μ : Fin r → ℝ) :
    charA (fun i ↦ z i + (μ i : ℂ)) τ = charA z τ := by
  funext i; simp [charA]

/-- `ρ` is odd in `ν`. -/
private lemma indefWeight_neg (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ ν : Fin r → ℝ) (τ : ℂ) :
    indefWeight A c₁ c₂ (-ν) τ = -indefWeight A c₁ c₂ ν τ := by
  have h : ∀ c, indefWeightSingle A c (-ν) τ = -indefWeightSingle A c ν τ := by
    intro c
    have hb : bilinForm A c (-ν) = -bilinForm A c ν := by simp [bilinForm, mulVec_neg]
    simp only [indefWeightSingle, hb]
    split_ifs
    · rw [← MockTheta.LerchSums.errE_neg]; congr 1; push_cast; ring
    · rw [Real.sign_neg]; push_cast; ring
  rw [indefWeight, indefWeight, h, h]; ring

/-- `ρ(ν; τ)` depends on `τ` only through `Im τ`. -/
private lemma indefWeight_im (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ ν : Fin r → ℝ) {τ τ' : ℂ}
    (h : τ.im = τ'.im) : indefWeight A c₁ c₂ ν τ = indefWeight A c₁ c₂ ν τ' := by
  simp only [indefWeight, indefWeightSingle, h]


private lemma cexp_two_pi_I_int (k : ℤ) : cexp (2 * π * I * (k : ℂ)) = 1 := by
  rw [show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Shifting `z` by `μ ∈ A⁻¹ℤ^r` leaves `ϑ(z; τ)` unchanged (termwise). -/
private lemma indefThetaZ_add_dual (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ)
    {μ : Fin r → ℝ} (hμ : μ ∈ dualLattice F.A) :
    indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (μ i : ℂ)) τ = indefThetaZ F.A c₁ c₂ z τ := by
  refine tsum_congr fun n ↦ ?_
  obtain ⟨k, hk⟩ := B_dual_int F.A hμ n
  have hE : bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + (μ i : ℂ)) =
      bilinFormC F.A (fun i ↦ (n i : ℂ)) z + (k : ℂ) := by
    have e : (fun i ↦ z i + (μ i : ℂ)) = z + fun i ↦ (μ i : ℂ) := rfl
    rw [e, BC_add_right, show (fun i ↦ (n i : ℂ)) = fun i ↦ ((n i : ℝ) : ℂ) by simp, BC_ofReal, hk]
    push_cast; rfl
  simp only [indefThetaZTerm]
  rw [charA_add_real, hE, mul_add, ← add_assoc, Complex.exp_add, cexp_two_pi_I_int, mul_one]

/-- `Q(n) - ½ ∑ A_ii n_i ∈ ℤ`. -/
private lemma quadForm_sub_half_diag (F : IndefForm r) (n : Fin r → ℤ) :
    ∃ k : ℤ, quadForm F.A (fun i ↦ (n i : ℝ)) - (1 / 2) * ∑ i, (n i : ℝ) * F.A i i = k := by
  set U : Matrix (Fin r) (Fin r) ℤ := fun i j ↦ if i ≤ j then F.A i j else 0
  have hA : ∀ i j, F.A i j = U i j + U j i - if i = j then F.A i i else 0 := by
    intro i j
    simp only [U]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, not_le.2 h, h.ne]
    · simp
    · simp [h.le, not_le.2 h, h.ne', F.isSymm.apply j i]
  have hsum : ∑ i, ∑ j, n i * F.A i j * n j =
      2 * ∑ i, ∑ j, n i * U i j * n j - ∑ i, F.A i i * n i ^ 2 := by
    have h1 : ∑ i, ∑ j, n i * F.A i j * n j = ∑ i, ∑ j, n i * U i j * n j +
        ∑ i, ∑ j, n i * U j i * n j - ∑ i, ∑ j, n i * (if i = j then F.A i i else 0) * n j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA i j]; ring
    have h2 : ∑ i, ∑ j, n i * U j i * n j = ∑ i, ∑ j, n i * U i j * n j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : ∑ i, ∑ j, n i * (if i = j then F.A i i else 0) * n j = ∑ i, F.A i i * n i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [h1, h2, h3]; ring
  have heven : ∀ i, ∃ t : ℤ, n i * (n i + 1) = 2 * t := by
    intro i; obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n i); exact ⟨t, by rw [ht]; ring⟩
  choose t ht using heven
  refine ⟨∑ i, ∑ j, n i * U i j * n j - ∑ i, F.A i i * t i, ?_⟩
  have hQ : quadForm F.A (fun i ↦ (n i : ℝ)) = (1 / 2) * ((∑ i, ∑ j, n i * F.A i j * n j : ℤ) : ℝ) := by
    simp only [quadForm, dotProduct, mulVec, Matrix.map_apply]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQ, hsum]
  have ht' : ∀ i, ((n i : ℝ) * (n i + 1)) = 2 * t i := fun i ↦ by exact_mod_cast ht i
  push_cast
  have e : ∑ i, (F.A i i : ℝ) * (n i : ℝ) ^ 2 = 2 * ∑ i, (F.A i i : ℝ) * t i - ∑ i, (n i : ℝ) * F.A i i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (F.A i i : ℝ) * ht' i
  rw [e]; ring

/-- `ϑ(z; τ + 1) = ϑ(z + ½A⁻¹A*; τ)` (termwise, any `z`). -/
private lemma indefThetaZ_T1 (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ) :
    indefThetaZ F.A c₁ c₂ z (τ + 1) =
      indefThetaZ F.A c₁ c₂
        (fun i ↦ z i + ((((F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F.A) i / 2 : ℝ) : ℂ)) τ := by
  set M := F.A.map (Int.cast : ℤ → ℝ)
  set v := M⁻¹ *ᵥ diagVec F.A
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  have hMv : M *ᵥ v = diagVec F.A := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine tsum_congr fun n ↦ ?_
  have hcA : charA z (τ + 1) = charA z τ := by funext i; simp [charA]
  set nR : Fin r → ℝ := fun i ↦ (n i : ℝ)
  have hn : (fun i ↦ (n i : ℂ)) = fun i ↦ (nR i : ℂ) := by simp [nR]
  have hBv : bilinForm F.A nR v = ∑ i, (n i : ℝ) * F.A i i := by
    simp only [bilinForm]; rw [hMv]; simp [dotProduct, diagVec, nR]
  obtain ⟨k, hk⟩ := quadForm_sub_half_diag F n
  have hB : bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) =
      bilinFormC F.A (fun i ↦ (n i : ℂ)) z + (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) := by
    have e : (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) = z + fun i ↦ (((1 / 2 : ℝ) • v) i : ℂ) := by
      funext i; simp; ring
    have hB2 : bilinForm F.A nR ((1 / 2 : ℝ) • v) = (1 / 2) * bilinForm F.A nR v := by
      simp [bilinForm, mulVec_smul, dotProduct_smul]
    rw [e, BC_add_right, hn, BC_ofReal, hB2, hBv]
  have hQ : quadFormC F.A (fun i ↦ (n i : ℂ)) =
      (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + (k : ℂ) := by
    have hk' : quadForm F.A nR = (1 / 2) * ∑ i, (n i : ℝ) * F.A i i + k := by
      have := hk; simp only [nR] at this ⊢; linarith
    rw [hn, QC_ofReal, hk']; push_cast; ring
  have hexp : cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * (τ + 1) +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z) =
      cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * τ +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ))) := by
    rw [hB, hQ]
    have : 2 * π * I * ((((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + k) * (τ + 1) +
        2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z =
        (2 * π * I * ((((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ) + k) * τ +
          2 * π * I * (bilinFormC F.A (fun i ↦ (n i : ℂ)) z +
            (((1 / 2) * ∑ i, (n i : ℝ) * F.A i i : ℝ) : ℂ))) + 2 * π * I * (k : ℂ) := by ring
    rw [this, Complex.exp_add, cexp_two_pi_I_int, mul_one]
  simp only [indefThetaZTerm]
  rw [charA_add_real, hcA, indefWeight_im F.A c₁ c₂ _ (show (τ + 1).im = τ.im by simp), hexp]

/-- **Proposition 4.4.1(1)** (cocycle). For `c₁, c₂, c₃ ∈ C̄_Q`:
`ϑ^{c₁,c₂} + ϑ^{c₂,c₁} = 0` on `D(c₁) ∩ D(c₂)`, and
`ϑ^{c₁,c₂} + ϑ^{c₂,c₃} + ϑ^{c₃,c₁} = 0` on `D(c₁) ∩ D(c₂) ∩ D(c₃)`. -/
theorem indefThetaZ_cocycle (F : IndefForm r) {c₀ c₁ c₂ c₃ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀)
    (hc₃ : c₃ ∈ coneCQbar F.A c₀) :
    (∀ p ∈ domainD F.A c₁ ∩ domainD F.A c₂,
      indefThetaZ F.A c₁ c₂ p.1 p.2 + indefThetaZ F.A c₂ c₁ p.1 p.2 = 0) ∧
    (∀ p ∈ domainD F.A c₁ ∩ domainD F.A c₂ ∩ domainD F.A c₃,
      indefThetaZ F.A c₁ c₂ p.1 p.2 + indefThetaZ F.A c₂ c₃ p.1 p.2 +
        indefThetaZ F.A c₃ c₁ p.1 p.2 = 0) := by
  have hswap : ∀ (d₁ d₂ : Fin r → ℝ) (z : Fin r → ℂ) (τ : ℂ),
      indefThetaZ F.A d₂ d₁ z τ = -indefThetaZ F.A d₁ d₂ z τ := by
    intro d₁ d₂ z τ
    rw [indefThetaZ, indefThetaZ, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [indefThetaZTerm, indefWeight]; ring
  refine ⟨fun p _ ↦ by rw [hswap c₁ c₂]; ring, fun p hp ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have s12 := ((indefThetaZ_tendstoUniformlyOn F hc₀ hc₁ hc₂).1 p ⟨h1, h2⟩).of_norm
  have s23 := ((indefThetaZ_tendstoUniformlyOn F hc₀ hc₂ hc₃).1 p ⟨h2, h3⟩).of_norm
  have e : indefThetaZ F.A c₃ c₁ p.1 p.2 = -(indefThetaZ F.A c₁ c₂ p.1 p.2 +
      indefThetaZ F.A c₂ c₃ p.1 p.2) := by
    rw [indefThetaZ, indefThetaZ, indefThetaZ, ← s12.tsum_add s23, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [indefThetaZTerm, indefWeight]; ring
  rw [e]; ring

/-- **Proposition 4.4.1(2)** (elliptic). For `(z, τ) ∈ D(c₁) ∩ D(c₂)`, `λ ∈ ℤ^r`,
`μ ∈ A⁻¹ ℤ^r`: `ϑ(z + λτ + μ; τ) = e^{-2πi Q(λ) τ - 2πi B(z, λ)} ϑ(z; τ)`. -/
theorem indefThetaZ_elliptic (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {z : Fin r → ℂ} {τ : ℂ}
    (hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂) (lam : Fin r → ℤ) {μ : Fin r → ℝ}
    (hμ : μ ∈ dualLattice F.A) :
    indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (lam i : ℂ) * τ + (μ i : ℂ)) τ =
      cexp (-2 * π * I * (F.Q (fun i ↦ (lam i : ℝ)) : ℂ) * τ -
          2 * π * I * bilinFormC F.A z (fun i ↦ (lam i : ℂ))) *
        indefThetaZ F.A c₁ c₂ z τ := by
  have hτ : 0 < τ.im := hz.1.1
  clear hz hc₁ hc₂ hc₀
  -- first the `μ`-shift
  have e1 : (fun i ↦ z i + (lam i : ℂ) * τ + (μ i : ℂ)) =
      fun i ↦ (fun i ↦ z i + (lam i : ℂ) * τ) i + (μ i : ℂ) := rfl
  rw [e1, indefThetaZ_add_dual F c₁ c₂ _ τ hμ]
  -- then `n ↦ n - λ`
  set z' : Fin r → ℂ := fun i ↦ z i + (lam i : ℂ) * τ
  rw [indefThetaZ, ← (Equiv.subRight lam).tsum_eq, indefThetaZ, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  set X : Fin r → ℂ := fun i ↦ (m i : ℂ)
  set L : Fin r → ℂ := fun i ↦ (lam i : ℂ)
  have hcA : charA z' τ = charA z τ + fun i ↦ (lam i : ℝ) := by
    funext i; simp only [charA, z', Pi.add_apply, add_im, mul_im, intCast_re, intCast_im, zero_mul,
      add_zero]
    field_simp [hτ.ne']
  have hν : (fun i ↦ (((Equiv.subRight lam) m) i : ℝ)) + charA z' τ =
      (fun i ↦ (m i : ℝ)) + charA z τ := by
    rw [hcA]; funext i; simp
  have hXL : (fun i ↦ ((((Equiv.subRight lam) m) i : ℤ) : ℂ)) = X - L := by
    funext i; simp [X, L]
  have hz' : z' = z + τ • L := by funext i; simp [z', L]; ring
  have hQ : quadFormC F.A (X - L) = quadFormC F.A X - bilinFormC F.A X L + quadFormC F.A L := by
    rw [QC_eq, QC_eq, QC_eq, BC_sub_left, BC_sub_right, BC_sub_right, BC_comm F L X]; ring
  have hB : bilinFormC F.A (X - L) (z + τ • L) = bilinFormC F.A X z + τ * bilinFormC F.A X L -
      bilinFormC F.A L z - τ * (2 * quadFormC F.A L) := by
    rw [BC_sub_left, BC_add_right, BC_add_right, BC_smul_right, BC_smul_right, QC_eq]; ring
  have hQL : ((F.Q fun i ↦ (lam i : ℝ)) : ℂ) = quadFormC F.A L := by
    rw [show L = fun i ↦ ((lam i : ℝ) : ℂ) by simp [L], QC_ofReal]; rfl
  have hexp : 2 * π * I * (quadFormC F.A X - bilinFormC F.A X L + quadFormC F.A L) * τ +
      2 * π * I * (bilinFormC F.A X z + τ * bilinFormC F.A X L - bilinFormC F.A L z -
        τ * (2 * quadFormC F.A L)) =
      (-2 * π * I * quadFormC F.A L * τ - 2 * π * I * bilinFormC F.A L z) +
        (2 * π * I * quadFormC F.A X * τ + 2 * π * I * bilinFormC F.A X z) := by ring
  simp only [indefThetaZTerm]
  rw [hν, hXL, hz', hQ, hB, hQL, BC_comm F z L, hexp, Complex.exp_add]
  ring

/-- **Proposition 4.4.1(3)** (odd). `ϑ(-z; τ) = -ϑ(z; τ)` on `D(c₁) ∩ D(c₂)`. -/
theorem indefThetaZ_neg (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {z : Fin r → ℂ} {τ : ℂ}
    (hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂) :
    indefThetaZ F.A c₁ c₂ (-z) τ = -indefThetaZ F.A c₁ c₂ z τ := by
  rw [indefThetaZ, ← (Equiv.neg _).tsum_eq, indefThetaZ, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hcA : charA (-z) τ = -charA z τ := by funext i; simp [charA, neg_div]
  have hν : (fun i ↦ (((Equiv.neg _) n) i : ℝ)) + charA (-z) τ = -((fun i ↦ (n i : ℝ)) + charA z τ) := by
    rw [hcA]; funext i; simp; ring
  have hX : (fun i ↦ ((((Equiv.neg (Fin r → ℤ)) n) i : ℤ) : ℂ)) = -fun i ↦ (n i : ℂ) := by
    funext i; simp
  simp only [indefThetaZTerm]
  rw [hν, hX, indefWeight_neg, QC_eq, QC_eq, BC_neg_left, BC_neg_right, BC_neg_left, BC_neg_right,
    neg_neg, neg_neg]
  ring

open MockTheta.LerchSums (betaFn)

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma continuous_Q (F : IndefForm r) : Continuous fun x ↦ F.Q x := by
  change Continuous fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x)
  exact continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))

private lemma continuous_B_left' (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B c x := by
  change Continuous fun x ↦ c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x
  exact continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)

private lemma bilinForm_eq_sum' (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    bilinForm A x y = ∑ i, ∑ j, x i * (A i j : ℝ) * y j := by
  simp only [bilinForm, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bilinFormC_eq_sum' (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℂ) :
    bilinFormC A x y = ∑ i, ∑ j, x i * (A i j : ℂ) * y j := by
  simp only [bilinFormC, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `ρ_c = sgn B(c, ν) (1 - β(-B(c, ν)² y / Q(c)))` for `c ∈ C_Q` (proof of `p3:lem:decomp`). -/
private lemma weightSingle_cone (F : IndefForm r) {c : Fin r → ℝ} (hQ : F.Q c < 0)
    (ν : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    indefWeightSingle F.A c ν τ =
      ((Real.sign (F.B c ν) - Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im) : ℝ) : ℂ) := by
  have hQ' : quadForm F.A c < 0 := hQ
  rw [indefWeightSingle]
  simp only [hQ', ↓reduceIte]
  rw [MockTheta.LerchSums.errE_eq_sgn_beta]
  have hq : 0 < Real.sqrt (-quadForm F.A c) := Real.sqrt_pos.2 (by linarith)
  have hy : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hτ
  set x := bilinForm F.A c ν / Real.sqrt (-quadForm F.A c) * Real.sqrt τ.im
  have hsign : Real.sign x = Real.sign (F.B c ν) := by
    change Real.sign x = Real.sign (bilinForm F.A c ν)
    rcases lt_trichotomy (bilinForm F.A c ν) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hq) hy
    · simp [x, h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos]; positivity
  have hsq : x ^ 2 = -(F.B c ν ^ 2 / F.Q c) * τ.im := by
    change x ^ 2 = -(bilinForm F.A c ν ^ 2 / quadForm F.A c) * τ.im
    simp only [x]
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
    field_simp
  rw [hsign, hsq]; push_cast; ring

private lemma norm_indefThetaZTerm (F : IndefForm r) (c₁ c₂ : Fin r → ℝ) (z : Fin r → ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) (n : Fin r → ℤ) :
    ‖indefThetaZTerm F.A c₁ c₂ z τ n‖ =
      ‖indefWeight F.A c₁ c₂ ((fun i ↦ (n i : ℝ)) + charA z τ) τ‖ *
        (Real.exp (2 * π * τ.im * F.Q (charA z τ)) *
          Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + charA z τ) * τ.im)) := by
  rw [indefThetaZTerm, norm_mul, Complex.norm_exp, ← Real.exp_add]
  congr 2
  set nR : Fin r → ℝ := fun i ↦ (n i : ℝ)
  set a := charA z τ with ha
  have hQ : quadFormC F.A (fun i ↦ (n i : ℂ)) = (F.Q nR : ℂ) := by
    simp only [quadFormC, IndefForm.Q, quadForm, bilinFormC_eq_sum']
    rw [show dotProduct nR ((F.A.map (Int.cast : ℤ → ℝ)).mulVec nR) = bilinForm F.A nR nR from rfl,
      bilinForm_eq_sum']
    push_cast; simp [nR]
  have hBim : (bilinFormC F.A (fun i ↦ (n i : ℂ)) z).im = τ.im * F.B nR a := by
    rw [bilinFormC_eq_sum', Complex.im_sum]
    simp only [Complex.im_sum, IndefForm.B, bilinForm_eq_sum', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_im, mul_re, intCast_re, intCast_im, zero_mul, add_zero, mul_zero, sub_zero, nR,
      ha, charA]
    field_simp
  have hQa : F.Q (nR + a) = F.Q nR + F.Q a + F.B nR a := by
    rw [Q_add, B_comm F nR a]
  rw [hQ, add_re, mul_re, mul_re, mul_re, hQa]
  simp only [re_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_im, im_ofNat, mul_zero, zero_mul,
    sub_zero, mul_one, zero_add, add_zero]
  rw [show (2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z).re =
      -(2 * π * (bilinFormC F.A (fun i ↦ (n i : ℂ)) z).im) by
    simp only [mul_re, re_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_im, im_ofNat]; ring, hBim]
  simp only [mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero]
  ring

/-- `e^{-2π κ y ‖ν‖²} ≤ e^{2π κ ε} e^{-2π κ ε ‖ν‖}` for `y ≥ ε`. -/
private lemma exp_quad_le {κ ε y : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hy : ε ≤ y) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-2 * π * κ * y * t ^ 2) ≤
      Real.exp (2 * π * κ * ε) * Real.exp (-(2 * π * κ * ε) * t) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have h1 : t - 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : 0 ≤ 2 * π * κ := by positivity
  have h3 : 2 * π * κ * ε * t ^ 2 ≤ 2 * π * κ * y * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy h2
    nlinarith [sq_nonneg t]
  have h4 : 2 * π * κ * ε * (t - 1) ≤ 2 * π * κ * ε * t ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- `e^{-m ‖n + a‖} ≤ e^{m R} e^{-m ‖n‖}` for `‖a‖ ≤ R`. -/
private lemma exp_shift_le {m R : ℝ} (hm : 0 ≤ m) (n a : Fin r → ℝ) (ha : ‖a‖ ≤ R) :
    Real.exp (-m * ‖n + a‖) ≤ Real.exp (m * R) * Real.exp (-m * ‖n‖) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have : ‖n‖ ≤ ‖n + a‖ + ‖a‖ := by
    calc ‖n‖ = ‖(n + a) - a‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖n + a‖ + ‖a‖ := norm_sub_le _ _
  nlinarith

private lemma Qc_smul (F : IndefForm r) (c : Fin r → ℝ) (t : ℝ) (ν : Fin r → ℝ) :
    quadFormQc F.A c (t • ν) = t ^ 2 * quadFormQc F.A c ν := by
  change F.Q (t • ν) - F.B c (t • ν) ^ 2 / (2 * F.Q c) = t ^ 2 * (F.Q ν - F.B c ν ^ 2 / (2 * F.Q c))
  rw [Q_smul, B_smul_right]; ring

private lemma continuous_Qc (F : IndefForm r) (c : Fin r → ℝ) :
    Continuous fun ν ↦ quadFormQc F.A c ν := by
  change Continuous fun ν ↦ F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
  exact (continuous_Q F).sub (((continuous_B_left' F c).pow 2).div_const _)

/-- `Q_c ≥ κ ‖ν‖²` uniformly for `c` in a compact set (joint minimum over `N × sphere`). -/
private lemma uniform_coercive {N : Set (Fin r → ℝ)} (hN : IsCompact N)
    (f : (Fin r → ℝ) → (Fin r → ℝ) → ℝ)
    (hf : ContinuousOn (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ f p.1 p.2) (N ×ˢ univ))
    (hhom : ∀ c ∈ N, ∀ (t : ℝ) v, f c (t • v) = t ^ 2 * f c v)
    (hpos : ∀ c ∈ N, ∀ v, v ≠ 0 → 0 < f c v) :
    ∃ κ > 0, ∀ c ∈ N, ∀ v, κ * ‖v‖ ^ 2 ≤ f c v := by
  have hf0 : ∀ c ∈ N, f c 0 = 0 := fun c hc ↦ by have := hhom c hc 0 0; simpa using this
  set S := N ×ˢ Metric.sphere (0 : Fin r → ℝ) 1
  have hS : IsCompact S := hN.prod (isCompact_sphere 0 1)
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun c hc w ↦ ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, hf0 c hc]; simp
    · exfalso
      have : (c, ‖w‖⁻¹ • w) ∈ S := ⟨hc, by simp [norm_smul, hw0]⟩
      rw [he] at this; exact this
  obtain ⟨⟨c₀, w₀⟩, ⟨hc₀, hw₀⟩, hmin⟩ := hS.exists_isMinOn hne
    (hf.mono (prod_mono subset_rfl (subset_univ _)))
  have hw₀0 : w₀ ≠ 0 := by intro h; simp [h] at hw₀
  refine ⟨f c₀ w₀, hpos c₀ hc₀ w₀ hw₀0, fun c hc w ↦ ?_⟩
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, hf0 c hc]; simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hmem : (c, ‖w‖⁻¹ • w) ∈ S := ⟨hc, by simp [norm_smul, hw0]⟩
    have h1 := hmin hmem
    simp only [mem_ofPred_eq] at h1
    rw [hhom c hc] at h1
    have e : f c w = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * f c w) := by field_simp
    rw [e]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)]

/-- `|B(u, ν)| ≤ K ‖u‖ ‖ν‖`. -/
private lemma abs_B_le (F : IndefForm r) : ∃ K ≥ 0, ∀ u ν : Fin r → ℝ, |F.B u ν| ≤ K * ‖u‖ * ‖ν‖ := by
  refine ⟨∑ i, ∑ j, |(F.A i j : ℝ)|, by positivity, fun u ν ↦ ?_⟩
  change |bilinForm F.A u ν| ≤ _
  rw [bilinForm_eq_sum', Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 : |u i| ≤ ‖u‖ := by have := norm_le_pi_norm u i; rwa [Real.norm_eq_abs] at this
  have h2 : |ν j| ≤ ‖ν‖ := by have := norm_le_pi_norm ν j; rwa [Real.norm_eq_abs] at this
  calc |u i| * |(F.A i j : ℝ)| * |ν j| ≤ ‖u‖ * |(F.A i j : ℝ)| * ‖ν‖ := by gcongr
    _ = |(F.A i j : ℝ)| * ‖u‖ * ‖ν‖ := by ring

private lemma continuous_B_right' (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B x c := by
  change Continuous fun x ↦ x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ c
  exact continuous_id.dotProduct continuous_const

/-- `c ↦ ρ_c(ν; τ)` is continuous on `{Q < 0}`. -/
private lemma continuousOn_weightSingle (F : IndefForm r) (ν : Fin r → ℝ) (τ : ℂ) :
    ContinuousOn (fun c ↦ indefWeightSingle F.A c ν τ) {c | F.Q c < 0} := by
  have hg : ContinuousOn (fun c : Fin r → ℝ ↦ MockTheta.LerchSums.errE
      (((bilinForm F.A c ν / Real.sqrt (-quadForm F.A c)) * Real.sqrt τ.im : ℝ) : ℂ))
      {c | F.Q c < 0} := by
    refine MockTheta.LerchSums.errE_differentiable.continuous.comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ?_)
    have hB : Continuous fun c : Fin r → ℝ ↦ bilinForm F.A c ν := continuous_B_right' F ν
    refine ((hB.continuousOn.div ((Real.continuous_sqrt.comp
      (continuous_Q F).neg).continuousOn) fun c hc ↦ ?_).mul continuousOn_const)
    exact (Real.sqrt_pos.2 (by have : F.Q c < 0 := hc; simp only [Function.comp, Pi.neg_apply]; linarith)).ne'
  refine hg.congr fun c hc ↦ ?_
  have hc' : quadForm F.A c < 0 := hc
  simp only [indefWeightSingle, hc', ↓reduceIte]

private lemma isOpen_coneCQ (F : IndefForm r) (c₀ : Fin r → ℝ) : IsOpen (coneCQ F.A c₀) :=
  (isOpen_lt (continuous_Q F) continuous_const).inter
    (isOpen_lt (continuous_B_right' F c₀) continuous_const)

/-- Continuity of `c ↦ ϑ^{c, c*}(z; τ)` at `c* ∈ C_Q`. -/
private lemma continuousAt_indefThetaZ_left (F : IndefForm r) {c₀ cs : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hcs : cs ∈ coneCQ F.A c₀) (z : Fin r → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousAt (fun c ↦ indefThetaZ F.A c cs z τ) cs := by
  have hQs : F.Q cs < 0 := hcs.1
  have hQc_cont : ∀ N : Set (Fin r → ℝ), N ⊆ coneCQ F.A c₀ → ContinuousOn
      (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ quadFormQc F.A p.1 p.2) (N ×ˢ univ) := by
    intro N hN
    change ContinuousOn (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦
      F.Q p.2 - F.B p.1 p.2 ^ 2 / (2 * F.Q p.1)) (N ×ˢ univ)
    have hB : Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ F.B p.1 p.2 := by
      change Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦
        p.1 ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ p.2
      exact continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)
    refine ((continuous_Q F).comp continuous_snd).continuousOn.sub
      ((hB.pow 2).continuousOn.div (continuous_const.mul ((continuous_Q F).comp
        continuous_fst)).continuousOn fun p hp ↦ ?_)
    have : F.Q p.1 < 0 := (hN hp.1).1
    nlinarith
  -- coercivity of `Q_{c*}`
  obtain ⟨κs, hκs, hcoS⟩ := uniform_coercive isCompact_singleton (fun c ν ↦ quadFormQc F.A c ν)
    (hQc_cont {cs} (Set.singleton_subset_iff.2 hcs)) (fun c _ t ν ↦ Qc_smul F c t ν)
    (fun c hc ν hν ↦ Qc_posdef F hc₀ ((Set.mem_singleton_iff.1 hc) ▸ hcs) hν)
  obtain ⟨KB, hKB, hBle⟩ := abs_B_le F
  -- a closed ball `N ⊆ C_Q` with `(K_B η)² ≤ κ* |Q(c*)|`
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 (isOpen_coneCQ F c₀) cs hcs
  set η := min (ρ₁ / 2) (Real.sqrt (κs * -F.Q cs) / (KB + 1))
  have hη : 0 < η := lt_min (by positivity)
    (div_pos (Real.sqrt_pos.2 (mul_pos hκs (by linarith))) (by positivity))
  set N := Metric.closedBall cs η
  have hNsub : N ⊆ coneCQ F.A c₀ := fun c hc ↦ hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hc)
    ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))
  have hNc : IsCompact N := isCompact_closedBall cs η
  have hKη : (KB * η) ^ 2 ≤ κs * -F.Q cs := by
    have h1 : KB * η ≤ Real.sqrt (κs * -F.Q cs) := by
      have : η ≤ Real.sqrt (κs * -F.Q cs) / (KB + 1) := min_le_right _ _
      calc KB * η ≤ (KB + 1) * η := by nlinarith
        _ ≤ (KB + 1) * (Real.sqrt (κs * -F.Q cs) / (KB + 1)) := by gcongr
        _ = _ := by field_simp
    calc (KB * η) ^ 2 ≤ Real.sqrt (κs * -F.Q cs) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (by nlinarith)
  -- uniform coercivity of `Q_c` on `N`
  obtain ⟨κN, hκN, hcoN⟩ := uniform_coercive hNc (fun c ν ↦ quadFormQc F.A c ν)
    (hQc_cont N hNsub) (fun c _ t ν ↦ Qc_smul F c t ν)
    (fun c hc ν hν ↦ Qc_posdef F hc₀ (hNsub hc) hν)
  set a := charA z τ
  set y := τ.im
  set κ := min (κs / 2) (min κN κs)
  have hκ : 0 < κ := lt_min (by positivity) (lt_min hκN hκs)
  have hκ1 : κ ≤ κs / 2 := min_le_left _ _
  have hκ2 : κ ≤ κN := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ κs := (min_le_right _ _).trans (min_le_right _ _)
  set m := 2 * π * κ * y
  have hm : 0 < m := by positivity
  set u : (Fin r → ℤ) → ℝ := fun n ↦ Real.exp (2 * π * y * F.Q a) *
    (4 * (Real.exp (2 * π * κ * y) * (Real.exp (m * ‖a‖) * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖))))
  have hu : Summable u :=
    ((((summable_exp_neg_norm hm).mul_left _).mul_left _).mul_left _).mul_left _
  obtain ⟨hI_N, -⟩ : (∀ c ∈ N, ∀ (ν : Fin r → ℝ),
      |Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * y)| *
          Real.exp (-2 * π * F.Q ν * y) ≤ Real.exp (-2 * π * quadFormQc F.A c ν * y)) ∧ True :=
    ⟨fun c hc ν ↦ (indefWeight_bound F hc₀ (hNsub hc) (hNsub hc)).1 c (Set.mem_insert _ _) ν τ hτ,
      trivial⟩
  have hbd : ∀ n, ∀ c ∈ N, ‖indefThetaZTerm F.A c cs z τ n‖ ≤ u n := by
    intro n c hc
    have hcC := hNsub hc
    have hQc : F.Q c < 0 := hcC.1
    set ν := (fun i ↦ (n i : ℝ)) + a
    rw [norm_indefThetaZTerm F c cs z hτ n]
    rw [indefWeight, weightSingle_cone F hQc ν hτ, weightSingle_cone F hQs ν hτ,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    set s₁ := Real.sign (F.B c ν)
    set s₂ := Real.sign (F.B cs ν)
    set E₁ := s₁ * betaFn (-(F.B c ν ^ 2 / F.Q c) * y)
    set E₂ := s₂ * betaFn (-(F.B cs ν ^ 2 / F.Q cs) * y)
    set Ex := Real.exp (-2 * π * F.Q ν * y)
    have hEx : 0 < Ex := Real.exp_pos _
    set G := Real.exp (-2 * π * κ * y * ‖ν‖ ^ 2)
    -- the three pieces
    have b1 : |E₁| * Ex ≤ G := by
      refine (hI_N c hc ν).trans (Real.exp_le_exp.2 ?_)
      have h1 := hcoN c hc ν
      have h2 : κ * ‖ν‖ ^ 2 ≤ κN * ‖ν‖ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg Real.pi_pos.le hτ.le)
      nlinarith
    have b2 : |E₂| * Ex ≤ G := by
      have hcs' : cs ∈ N := Metric.mem_closedBall_self hη.le
      refine (hI_N cs hcs' ν).trans (Real.exp_le_exp.2 ?_)
      have h1 := hcoS cs rfl ν
      have h2 : κ * ‖ν‖ ^ 2 ≤ κs * ‖ν‖ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg Real.pi_pos.le hτ.le)
      nlinarith
    have b3 : |s₁ - s₂| * Ex ≤ 2 * G := by
      by_cases hs : s₁ = s₂
      · rw [hs, sub_self, abs_zero, zero_mul]; positivity
      have hx : F.B c ν * F.B cs ν ≤ 0 := by
        by_contra h
        push Not at h
        rcases lt_trichotomy (F.B c ν) 0 with h1 | h1 | h1
        · have h2 : F.B cs ν < 0 := by nlinarith
          exact hs (by simp only [s₁, s₂]; rw [Real.sign_of_neg h1, Real.sign_of_neg h2])
        · rw [h1, zero_mul] at h; exact lt_irrefl _ h
        · have h2 : 0 < F.B cs ν := by nlinarith
          exact hs (by simp only [s₁, s₂]; rw [Real.sign_of_pos h1, Real.sign_of_pos h2])
      -- `|B(c*, ν)| ≤ |B(c* - c, ν)| ≤ K_B η ‖ν‖`
      have hxs : |F.B cs ν| ≤ KB * η * ‖ν‖ := by
        have h1 : |F.B cs ν| ≤ |F.B cs ν - F.B c ν| := by
          refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).1 ?_
          rw [sq_abs, sq_abs]; nlinarith
        have h2 : F.B cs ν - F.B c ν = F.B (cs - c) ν := (B_sub_left F cs c ν).symm
        have h3 : ‖cs - c‖ ≤ η := by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.1 hc
        calc |F.B cs ν| ≤ |F.B (cs - c) ν| := h2 ▸ h1
          _ ≤ KB * ‖cs - c‖ * ‖ν‖ := hBle _ _
          _ ≤ KB * η * ‖ν‖ := by gcongr
      have hQν : κs / 2 * ‖ν‖ ^ 2 ≤ F.Q ν := by
        have h1 := hcoS cs rfl ν
        have e : F.Q ν = quadFormQc F.A cs ν + F.B cs ν ^ 2 / (2 * F.Q cs) := by
          change F.Q ν = (F.Q ν - F.B cs ν ^ 2 / (2 * F.Q cs)) + F.B cs ν ^ 2 / (2 * F.Q cs); ring
        have h2 : F.B cs ν ^ 2 ≤ (KB * η) ^ 2 * ‖ν‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs (F.B cs ν)]; gcongr
        have h3 : F.B cs ν ^ 2 / (2 * F.Q cs) ≥ -(κs / 2 * ‖ν‖ ^ 2) := by
          rw [ge_iff_le, le_div_iff_of_neg (by linarith)]
          nlinarith [sq_nonneg ‖ν‖, mul_le_mul_of_nonneg_right hKη (sq_nonneg ‖ν‖)]
        nlinarith
      have habs : |s₁ - s₂| ≤ 2 := by
        have := abs_sign_le_one (F.B c ν); have := abs_sign_le_one (F.B cs ν)
        calc |s₁ - s₂| ≤ |s₁| + |s₂| := abs_sub _ _
          _ ≤ 2 := by linarith
      have he : Ex ≤ G := by
        apply Real.exp_le_exp.2
        have h2 : κ * ‖ν‖ ^ 2 ≤ κs / 2 * ‖ν‖ ^ 2 := by gcongr
        have := mul_le_mul_of_nonneg_left (h2.trans hQν) (mul_nonneg Real.pi_pos.le hτ.le)
        nlinarith
      exact mul_le_mul habs he hEx.le (by norm_num)
    have habs : |s₁ - E₁ - (s₂ - E₂)| ≤ |s₁ - s₂| + |E₁| + |E₂| := by
      have h1 := abs_add_le (s₁ - s₂ - E₁) E₂
      have h2 := abs_sub (s₁ - s₂) E₁
      have e : s₁ - E₁ - (s₂ - E₂) = s₁ - s₂ - E₁ + E₂ := by ring
      rw [e]; linarith
    have h4 : |s₁ - E₁ - (s₂ - E₂)| * Ex ≤ 4 * G := by
      have := mul_le_mul_of_nonneg_right habs hEx.le
      rw [add_mul, add_mul] at this; linarith
    have hG : G ≤ Real.exp (2 * π * κ * y) * (Real.exp (m * ‖a‖) * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)) := by
      refine (exp_quad_le hκ hτ le_rfl _ (norm_nonneg ν)).trans ?_
      gcongr
      have := exp_shift_le hm.le (fun i ↦ (n i : ℝ)) a le_rfl
      simpa [m, neg_mul] using this
    have hA : 0 < Real.exp (2 * π * y * F.Q a) := Real.exp_pos _
    calc |s₁ - E₁ - (s₂ - E₂)| * (Real.exp (2 * π * y * F.Q a) * Ex)
        = Real.exp (2 * π * y * F.Q a) * (|s₁ - E₁ - (s₂ - E₂)| * Ex) := by ring
      _ ≤ Real.exp (2 * π * y * F.Q a) * (4 * G) := by gcongr
      _ ≤ u n := by simp only [u]; gcongr
  have hcont : ContinuousOn (fun c ↦ ∑' n, indefThetaZTerm F.A c cs z τ n) N := by
    refine continuousOn_tsum (fun n ↦ ?_) hu (fun n c hc ↦ hbd n c hc)
    exact ContinuousOn.mul (ContinuousOn.sub ((continuousOn_weightSingle F
      ((fun i ↦ (n i : ℝ)) + charA z τ) τ).mono fun c hc ↦ (hNsub hc).1) continuousOn_const)
      continuousOn_const
  exact hcont.continuousAt (Metric.closedBall_mem_nhds cs hη)

/-- **Proposition 4.4.1(4)** (continuity). For every `(z, τ) ∈ ℂ^r × ℍ`, the map
`(c₁, c₂) ↦ ϑ^{c₁,c₂}(z; τ)` is continuous on `C_Q × C_Q`. -/
theorem indefThetaZ_continuousOn_cones (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (z : Fin r → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousOn (fun c : (Fin r → ℝ) × (Fin r → ℝ) ↦ indefThetaZ F.A c.1 c.2 z τ)
      (coneCQ F.A c₀ ×ˢ coneCQ F.A c₀) := by
  have hD : ∀ c ∈ coneCQ F.A c₀, (z, τ) ∈ domainD F.A c := by
    intro c hc
    have hQ : quadForm F.A c < 0 := hc.1
    exact ⟨hτ, by simp [admissibleR, hQ]⟩
  have hbar : ∀ c ∈ coneCQ F.A c₀, c ∈ coneCQbar F.A c₀ := fun c hc ↦ Or.inl hc
  -- `ϑ^{c₁,c₂} = ϑ^{c₁,c₁*} + ϑ^{c₁*,c₂*} - ϑ^{c₂,c₂*}` on `C_Q × C_Q`
  have hsplit : ∀ c₁ ∈ coneCQ F.A c₀, ∀ c₂ ∈ coneCQ F.A c₀, ∀ d₁ ∈ coneCQ F.A c₀,
      ∀ d₂ ∈ coneCQ F.A c₀, indefThetaZ F.A c₁ c₂ z τ =
        indefThetaZ F.A c₁ d₁ z τ + indefThetaZ F.A d₁ d₂ z τ - indefThetaZ F.A c₂ d₂ z τ := by
    intro c₁ h₁ c₂ h₂ d₁ hd₁ d₂ hd₂
    have k1 := (indefThetaZ_cocycle F hc₀ (hbar c₁ h₁) (hbar d₁ hd₁) (hbar c₂ h₂)).2 (z, τ)
      ⟨⟨hD c₁ h₁, hD d₁ hd₁⟩, hD c₂ h₂⟩
    have k2 := (indefThetaZ_cocycle F hc₀ (hbar d₁ hd₁) (hbar d₂ hd₂) (hbar c₂ h₂)).2 (z, τ)
      ⟨⟨hD d₁ hd₁, hD d₂ hd₂⟩, hD c₂ h₂⟩
    have k3 := (indefThetaZ_cocycle F hc₀ (hbar c₁ h₁) (hbar c₂ h₂) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₁ h₁, hD c₂ h₂⟩
    have k4 := (indefThetaZ_cocycle F hc₀ (hbar c₂ h₂) (hbar d₂ hd₂) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₂ h₂, hD d₂ hd₂⟩
    have k5 := (indefThetaZ_cocycle F hc₀ (hbar c₂ h₂) (hbar d₁ hd₁) (hbar c₂ h₂)).1 (z, τ)
      ⟨hD c₂ h₂, hD d₁ hd₁⟩
    simp only at k1 k2 k3 k4 k5
    linear_combination k3 - k1 - k2 + k4 + k5
  rintro ⟨d₁, d₂⟩ ⟨hd₁, hd₂⟩
  have hg : ContinuousAt (fun c : (Fin r → ℝ) × (Fin r → ℝ) ↦
      indefThetaZ F.A c.1 d₁ z τ + indefThetaZ F.A d₁ d₂ z τ - indefThetaZ F.A c.2 d₂ z τ) (d₁, d₂) :=
    (((continuousAt_indefThetaZ_left F hc₀ hd₁ z hτ).comp continuousAt_fst).add
      continuousAt_const).sub ((continuousAt_indefThetaZ_left F hc₀ hd₂ z hτ).comp continuousAt_snd)
  refine hg.continuousWithinAt.congr (fun c hc ↦ hsplit c.1 hc.1 c.2 hc.2 d₁ hd₁ d₂ hd₂) ?_
  exact hsplit d₁ hd₁ d₂ hd₂ d₁ hd₁ d₂ hd₂

/-- For a cusp `c` (an integer vector), `B(c, n) ∈ ℤ`. -/
private lemma B_cusp_int (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc : c ∈ cuspSQ F.A c₀)
    (n : Fin r → ℤ) : ∃ k : ℤ, F.B c (fun i ↦ (n i : ℝ)) = k := by
  obtain ⟨v, hv, -, -, -⟩ := hc
  refine ⟨∑ i, ∑ j, v i * F.A i j * n j, ?_⟩
  change bilinForm F.A c _ = _
  rw [bilinForm_eq_sum']
  push_cast
  simp only [hv]

/-- For a cusp `c` and compact `K ⊆ R(c)`, `|B(c, n + a)| ≥ δ > 0` on `K + ℤ^r`. -/
private lemma cusp_delta (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc : c ∈ cuspSQ F.A c₀)
    {K : Set (Fin r → ℝ)} (hK : IsCompact K) (hKR : K ⊆ admissibleR F.A c) :
    ∃ δ > 0, ∀ a ∈ K, ∀ n : Fin r → ℤ, δ ≤ |F.B c ((fun i ↦ (n i : ℝ)) + a)| := by
  have hQ : ¬ quadForm F.A c < 0 := by obtain ⟨v, -, -, h, -⟩ := hc; rw [h]; exact lt_irrefl 0
  set Z : Set ℝ := Set.range ((↑) : ℤ → ℝ)
  have hZ : IsClosed Z := Real.isClosed_range_intCast
  have hZne : Z.Nonempty := ⟨0, 0, by simp⟩
  set f : (Fin r → ℝ) → ℝ := fun a ↦ Metric.infDist (F.B c a) Z
  have hf : Continuous f := (Metric.continuous_infDist_pt Z).comp (continuous_B_left' F c)
  have hfpos : ∀ a ∈ K, 0 < f a := by
    intro a ha
    have h := hKR ha
    simp only [admissibleR, hQ, ↓reduceIte, mem_ofPred_eq] at h
    refine (hZ.notMem_iff_infDist_pos hZne).1 ?_
    rintro ⟨k, hk⟩; exact h k hk.symm
  have key : ∀ a ∈ K, ∀ n : Fin r → ℤ, f a ≤ |F.B c ((fun i ↦ (n i : ℝ)) + a)| := by
    intro a _ n
    obtain ⟨k, hk⟩ := B_cusp_int F hc n
    rw [B_add_right, hk, show (k : ℝ) + F.B c a = F.B c a - ((-k : ℤ) : ℝ) by push_cast; ring,
      ← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨-k, rfl⟩
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun a ha ↦ by rw [he] at ha; exact absurd ha (Set.notMem_empty a)⟩
  obtain ⟨a₀, ha₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  exact ⟨f a₀, hfpos a₀ ha₀, fun a ha n ↦ (hmin ha).trans (key a ha n)⟩

/-- Non-proportional vectors are linearly independent (pairs). -/
private lemma linIndep_of_not_prop {c c' : Fin r → ℝ} (hc : c ≠ 0) (h : ¬ ∃ t : ℝ, c' = t • c) :
    LinearIndependent ℝ ![c, c'] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hc, rfl⟩
  · exfalso; apply h
    refine ⟨-s / t, ?_⟩
    have : t • c' = -(s • c) := eq_neg_of_add_eq_zero_right hst
    have e : c' = t⁻¹ • (t • c') := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [e, this, smul_neg, smul_smul, neg_div, neg_smul, div_eq_inv_mul]

/-- Coordinates along a plane: `‖ν‖ ≤ ‖w‖ + L (|B(p₁, ν)| + |B(p₂, ν)|)`. -/
private lemma plane_norm_bound (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 ≠ 0) :
    ∃ L ≥ 0, ∀ ν νP w : Fin r → ℝ, νP ∈ Submodule.span ℝ ({p₁, p₂} : Set (Fin r → ℝ)) →
      F.B w p₁ = 0 → F.B w p₂ = 0 → ν = νP + w →
        ‖ν‖ ≤ ‖w‖ + L * (|F.B p₁ ν| + |F.B p₂ ν|) := by
  set Q₁ := F.Q p₁
  set Q₂ := F.Q p₂
  set B₁₂ := F.B p₁ p₂
  set Δ := 4 * Q₁ * Q₂ - B₁₂ ^ 2
  have hΔa : 0 < |Δ| := abs_pos.2 hΔ
  set S := 2 * |Q₁| + 2 * |Q₂| + |B₁₂|
  refine ⟨S * (‖p₁‖ + ‖p₂‖) / |Δ|, by positivity, fun ν νP w hP hw1 hw2 hν ↦ ?_⟩
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hP
  set x₁ := F.B p₁ ν
  set x₂ := F.B p₂ ν
  have hc1w : F.B p₁ w = 0 := by rw [B_comm]; exact hw1
  have hc2w : F.B p₂ w = 0 := by rw [B_comm]; exact hw2
  have hx1 : x₁ = α * (2 * Q₁) + β * B₁₂ := by
    simp only [x₁]; rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hc1w, B_self]; ring
  have hx2 : x₂ = α * B₁₂ + β * (2 * Q₂) := by
    simp only [x₂]
    rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hc2w, B_self, B_comm F p₂ p₁]; ring
  have hα : α * Δ = 2 * Q₂ * x₁ - B₁₂ * x₂ := by rw [hx1, hx2]; ring
  have hβ : β * Δ = 2 * Q₁ * x₂ - B₁₂ * x₁ := by rw [hx1, hx2]; ring
  have hαb : |α| ≤ S * (|x₁| + |x₂|) / |Δ| := by
    rw [le_div_iff₀ hΔa, ← abs_mul, hα]
    calc |2 * Q₂ * x₁ - B₁₂ * x₂| ≤ 2 * |Q₂| * |x₁| + |B₁₂| * |x₂| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ S * (|x₁| + |x₂|) := by
          simp only [S]; nlinarith [abs_nonneg Q₁, abs_nonneg Q₂, abs_nonneg B₁₂, abs_nonneg x₁,
            abs_nonneg x₂]
  have hβb : |β| ≤ S * (|x₁| + |x₂|) / |Δ| := by
    rw [le_div_iff₀ hΔa, ← abs_mul, hβ]
    calc |2 * Q₁ * x₂ - B₁₂ * x₁| ≤ 2 * |Q₁| * |x₂| + |B₁₂| * |x₁| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ S * (|x₁| + |x₂|) := by
          simp only [S]; nlinarith [abs_nonneg Q₁, abs_nonneg Q₂, abs_nonneg B₁₂, abs_nonneg x₁,
            abs_nonneg x₂]
  have h1 : ‖α • p₁ + β • p₂‖ ≤ |α| * ‖p₁‖ + |β| * ‖p₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |α| * ‖p₁‖ + |β| * ‖p₂‖ ≤ S * (‖p₁‖ + ‖p₂‖) / |Δ| * (|x₁| + |x₂|) := by
    have e : S * (‖p₁‖ + ‖p₂‖) / |Δ| * (|x₁| + |x₂|) = S * (|x₁| + |x₂|) / |Δ| * (‖p₁‖ + ‖p₂‖) := by
      ring
    rw [e]
    have k1 := mul_le_mul_of_nonneg_right hαb (norm_nonneg p₁)
    have k2 := mul_le_mul_of_nonneg_right hβb (norm_nonneg p₂)
    rw [mul_add]; linarith
  rw [hν]
  calc ‖α • p₁ + β • p₂ + w‖ ≤ ‖α • p₁ + β • p₂‖ + ‖w‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private lemma lin_le_sq {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) : κ * u - κ ≤ κ * u ^ 2 := by
  nlinarith [sq_nonneg (u - 1)]

/-- The weight-difference estimate of the proof of (5), with all data as real numbers. -/
private lemma weight_diff_bound {x T t ε y Q Lν : ℝ} (hx0 : x ≠ 0) (ht : 0 < t) (hε : 0 < ε)
    (hy : 0 < y) (hL1 : x * T ≤ 0 → Lν ≤ Q)
    (hL2 : 0 < x * T → Lν ≤ Q + (x + t * T) ^ 2 / (2 * ε)) :
    |Real.sign x - (Real.sign (x + t * T) -
        Real.sign (x + t * T) * betaFn ((x + t * T) ^ 2 * y / ε))| * Real.exp (-2 * π * Q * y) ≤
      3 * Real.exp (-2 * π * y * Lν) := by
  set s := Real.sign (x + t * T)
  set βv := betaFn ((x + t * T) ^ 2 * y / ε)
  have hβ0 : 0 ≤ βv := MockTheta.LerchSums.betaFn_nonneg (by positivity)
  have hβle : βv ≤ Real.exp (-π * ((x + t * T) ^ 2 * y / ε)) :=
    MockTheta.LerchSums.betaFn_le_exp (by positivity)
  set Ex := Real.exp (-2 * π * Q * y)
  have hEx : 0 < Ex := Real.exp_pos _
  set G := Real.exp (-2 * π * y * Lν)
  have hGLe : ∀ X : ℝ, Lν ≤ X → Real.exp (-2 * π * X * y) ≤ G := by
    intro X hX; apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * π * y)
    calc -2 * π * X * y = -(2 * π * y * X) := by ring
      _ ≤ -(2 * π * y * Lν) := neg_le_neg h
      _ = -2 * π * y * Lν := by ring
  have b1 : |Real.sign x - s| * Ex ≤ 2 * G := by
    by_cases hs : Real.sign x = s
    · rw [hs, sub_self, abs_zero, zero_mul]; positivity
    have hxx : x * (x + t * T) ≤ 0 := by
      by_contra h
      push Not at h
      rcases lt_trichotomy x 0 with h1 | h1 | h1
      · exact hs (by simp only [s]; rw [Real.sign_of_neg h1, Real.sign_of_neg (neg_of_mul_pos_right h h1.le)])
      · exact hx0 h1
      · exact hs (by simp only [s]; rw [Real.sign_of_pos h1, Real.sign_of_pos (pos_of_mul_pos_right h h1.le)])
    have hneg : x * T ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 : 0 < t * (x * T) := mul_pos ht hc
      have h6 : 0 < x ^ 2 := by positivity
      have h7 : x * (x + t * T) = x ^ 2 + t * (x * T) := by ring
      linarith
    have habs : |Real.sign x - s| ≤ 2 := by
      have h1 := abs_sign_le_one x
      have h2 := abs_sign_le_one (x + t * T)
      calc |Real.sign x - s| ≤ |Real.sign x| + |s| := abs_sub _ _
        _ ≤ 2 := by linarith
    have he : Ex ≤ G := by
      have := hGLe _ (hL1 hneg); exact this
    exact mul_le_mul habs he hEx.le (by norm_num)
  have b2 : |s * βv| * Ex ≤ G := by
    rw [abs_mul, abs_of_nonneg hβ0]
    have h1 : |s| * βv ≤ βv := mul_le_of_le_one_left hβ0 (abs_sign_le_one _)
    have h2 : βv * Ex ≤ Real.exp (-2 * π * (Q + (x + t * T) ^ 2 / (2 * ε)) * y) := by
      calc βv * Ex ≤ Real.exp (-π * ((x + t * T) ^ 2 * y / ε)) * Ex :=
            mul_le_mul_of_nonneg_right hβle hEx.le
        _ = _ := by
            simp only [Ex]; rw [← Real.exp_add]; congr 1; field_simp; ring
    have h3 : Lν ≤ Q + (x + t * T) ^ 2 / (2 * ε) := by
      rcases le_or_gt (x * T) 0 with h | h
      · have h4 := hL1 h
        have h5 : 0 ≤ (x + t * T) ^ 2 / (2 * ε) := by positivity
        linarith
      · exact hL2 h
    calc |s| * βv * Ex ≤ βv * Ex := mul_le_mul_of_nonneg_right h1 hEx.le
      _ ≤ _ := h2
      _ ≤ G := hGLe _ h3
  have habs : |Real.sign x - (s - s * βv)| ≤ |Real.sign x - s| + |s * βv| := by
    have h := abs_add_le (Real.sign x - s) (s * βv)
    have e : Real.sign x - s + s * βv = Real.sign x - (s - s * βv) := by ring
    rw [e] at h; exact h
  have := mul_le_mul_of_nonneg_right habs hEx.le
  rw [add_mul] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 4.4.1(5)** (boundary values). For `c₁, c₃ ∈ C_Q`, `c₂ ∈ S_Q` and
`(z, τ) ∈ D(c₂)`: `c(t) = c₂ + t c₃ ∈ C_Q` for every `t > 0`, and
`ϑ^{c₁, c(t)}(z; τ) → ϑ^{c₁, c₂}(z; τ)` as `t ↓ 0`. -/
theorem indefThetaZ_boundary (F : IndefForm r) {c₀ c₁ c₂ c₃ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ cuspSQ F.A c₀) (hc₃ : c₃ ∈ coneCQ F.A c₀)
    {z : Fin r → ℂ} {τ : ℂ} (hz : (z, τ) ∈ domainD F.A c₂) :
    (∀ t : ℝ, 0 < t → c₂ + t • c₃ ∈ coneCQ F.A c₀) ∧
    Tendsto (fun t : ℝ ↦ indefThetaZ F.A c₁ (c₂ + t • c₃) z τ) (𝓝[>] 0)
      (𝓝 (indefThetaZ F.A c₁ c₂ z τ)) := by
  have hτ : 0 < τ.im := hz.1
  obtain ⟨v₂, -, -, hQ2', hB2⟩ := id hc₂
  have hQ2 : F.Q c₂ = 0 := hQ2'
  have hB20 : F.B c₂ c₀ < 0 := hB2
  have hQ3 : F.Q c₃ < 0 := hc₃.1
  have hB23 : F.B c₂ c₃ < 0 := cusp_pairing_neg F hc₀ hc₂ hc₃
  have hQt : ∀ t : ℝ, F.Q (c₂ + t • c₃) = t * F.B c₂ c₃ + t ^ 2 * F.Q c₃ := by
    intro t; rw [Q_add, Q_smul, B_smul_right, hQ2]; ring
  have hQtneg : ∀ t : ℝ, 0 < t → F.Q (c₂ + t • c₃) < 0 := by
    intro t ht; rw [hQt]; nlinarith [mul_pos ht ht]
  have hmem : ∀ t : ℝ, 0 < t → c₂ + t • c₃ ∈ coneCQ F.A c₀ := by
    intro t ht
    refine ⟨hQtneg t ht, ?_⟩
    change F.B (c₂ + t • c₃) c₀ < 0
    have h3 : F.B c₃ c₀ < 0 := hc₃.2
    rw [B_add_left, B_smul_left]; nlinarith [mul_pos ht (neg_pos.2 h3)]
  refine ⟨hmem, ?_⟩
  set a := charA z τ
  set y := τ.im
  -- the cusp distance
  obtain ⟨δ, hδ, hδb⟩ := cusp_delta F hc₂ isCompact_singleton (Set.singleton_subset_iff.2 hz.2)
  -- the plane `span{c₂, c₃}`
  have hc2ne : c₂ ≠ 0 := by rintro rfl; rw [B_zero_left] at hB20; exact lt_irrefl _ hB20
  have hlin : LinearIndependent ℝ ![c₂, c₃] := linIndep_of_not_prop hc2ne (by
    rintro ⟨t, ht⟩; rw [ht, Q_smul, hQ2, mul_zero] at hQ3; exact lt_irrefl 0 hQ3)
  obtain ⟨-, -, ⟨-, hΔ⟩, ⟨-, -, hdec, κ, hκ, hcoer⟩, hform, hd⟩ :=
    closure_pair F hc₀ (Or.inr hc₂) (Or.inl hc₃) hlin
  simp only at hΔ hdec hcoer hform hd
  obtain ⟨Lc, hLc, hnorm⟩ := plane_norm_bound F hΔ.ne
  set Bv := |F.B c₂ c₃|
  set Qv := |F.Q c₃|
  have hBv : 0 < Bv := abs_pos.2 hB23.ne
  have hQv : 0 < Qv := abs_pos.2 hQ3.ne
  have hBv' : F.B c₂ c₃ = -Bv := by
    rw [show Bv = -F.B c₂ c₃ from abs_of_neg hB23]; ring
  have hQv' : F.Q c₃ = -Qv := by
    rw [show Qv = -F.Q c₃ from abs_of_neg hQ3]; ring
  have hΔv : 4 * F.Q c₂ * F.Q c₃ - F.B c₂ c₃ ^ 2 = -Bv ^ 2 := by rw [hQ2, hBv']; ring
  set t₀ := Bv / (2 * Qv)
  have ht₀ : 0 < t₀ := by positivity
  set M := min κ (min (Qv / Bv ^ 2) (δ / (3 * Bv)))
  have hM : 0 < M := lt_min hκ (lt_min (by positivity) (by positivity))
  set μ := M / (1 + Lc)
  have hμ : 0 < μ := by positivity
  set C₀ := κ + Qv / Bv ^ 2
  -- the key estimate for one term of `ϑ^{c₂, c(t)}`
  have key : ∀ (n : Fin r → ℤ) (t : ℝ), 0 < t → t ≤ t₀ →
      ‖indefThetaZTerm F.A c₂ (c₂ + t • c₃) z τ n‖ ≤
        Real.exp (2 * π * y * F.Q a) *
          (3 * Real.exp (-2 * π * y * (μ * ‖(fun i ↦ (n i : ℝ)) + a‖ - C₀))) := by
    intro n t ht htt
    set ν := (fun i ↦ (n i : ℝ)) + a
    set x := F.B c₂ ν
    set T := F.B c₃ ν
    have hx : δ ≤ |x| := hδb a rfl n
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, abs_zero] at hx; linarith
    obtain ⟨⟨νP, w⟩, ⟨hP, hw1, hw2, hν⟩, -⟩ := hdec ν
    simp only at hP hw1 hw2 hν
    have hQν : F.Q ν = F.Q w + (Qv * x ^ 2 - Bv * x * T) / Bv ^ 2 := by
      rw [hform ν νP w hP hw1 hw2 hν, hΔv, hQ2, hBv', hQv']
      field_simp; ring
    have hw := hcoer w hw1 hw2
    set Lν := κ * ‖w‖ ^ 2 + Qv * x ^ 2 / Bv ^ 2 + δ * |T| / (3 * Bv)
    have hxT : δ * |T| ≤ |x| * |T| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have hL1 : x * T ≤ 0 → Lν ≤ F.Q ν := by
      intro hneg
      have hq := (hd x T hneg).1
      have e1 : (|F.Q c₃| * x ^ 2 + |F.Q c₂| * T ^ 2 + |F.B c₂ c₃| * |x| * |T|) /
          |4 * F.Q c₂ * F.Q c₃ - F.B c₂ c₃ ^ 2| = Qv * x ^ 2 / Bv ^ 2 + |x| * |T| / Bv := by
        rw [hΔv, hQ2, abs_zero, abs_neg, abs_of_pos (pow_pos hBv 2)]
        field_simp; ring
      rw [hform ν νP w hP hw1 hw2 hν]
      rw [hq, e1]
      have h3 : δ * |T| / (3 * Bv) ≤ |x| * |T| / Bv := by
        rw [div_le_div_iff₀ (by positivity) hBv]
        nlinarith [mul_le_mul_of_nonneg_right hxT hBv.le,
          mul_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg T)) hBv.le]
      simp only [Lν]; linarith
    set ε := t * Bv + t ^ 2 * Qv
    have hε : 0 < ε := by positivity
    have hεQ : F.Q (c₂ + t • c₃) = -ε := by rw [hQt, hBv', hQv']; ring
    have hBt : F.B (c₂ + t • c₃) ν = x + t * T := by rw [B_add_left, B_smul_left]
    have hL2 : 0 < x * T → Lν ≤ F.Q ν + (x + t * T) ^ 2 / (2 * ε) := by
      intro hpos
      have hεb : ε ≤ 3 / 2 * Bv * t := by
        have : t * Qv ≤ Bv / 2 := by
          calc t * Qv ≤ t₀ * Qv := by gcongr
            _ = Bv / 2 := by simp only [t₀]; field_simp
        nlinarith
      have hxTa : |x| * |T| = x * T := by rw [← abs_mul, abs_of_pos hpos]
      have hsq : 4 * t * (x * T) ≤ (x + t * T) ^ 2 := by nlinarith [sq_nonneg (x - t * T)]
      have hfrac : 4 * (x * T) / (3 * Bv) ≤ (x + t * T) ^ 2 / (2 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hxT0 : 0 ≤ 4 * (x * T) := by positivity
        calc 4 * (x * T) * (2 * ε) ≤ 4 * (x * T) * (3 * Bv * t) :=
              mul_le_mul_of_nonneg_left (by linarith) hxT0
          _ = 3 * Bv * (4 * t * (x * T)) := by ring
          _ ≤ 3 * Bv * (x + t * T) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (x + t * T) ^ 2 * (3 * Bv) := by ring
      rw [hQν]
      have e2 : (Qv * x ^ 2 - Bv * x * T) / Bv ^ 2 = Qv * x ^ 2 / Bv ^ 2 - x * T / Bv := by
        first | (field_simp; done) | (field_simp; ring)
      rw [e2]
      have h3 : δ * |T| / (3 * Bv) ≤ x * T / (3 * Bv) :=
        div_le_div_of_nonneg_right (by rw [← hxTa]; exact hxT) (by positivity)
      simp only [Lν]
      have : 4 * (x * T) / (3 * Bv) - x * T / Bv = x * T / (3 * Bv) := by field_simp; ring
      linarith
    -- the weight difference
    have hρ2 : indefWeightSingle F.A c₂ ν τ = ((Real.sign x : ℝ) : ℂ) := by
      have hq : ¬ quadForm F.A c₂ < 0 := by rw [show quadForm F.A c₂ = F.Q c₂ from rfl, hQ2]; exact lt_irrefl 0
      simp only [indefWeightSingle, hq, ↓reduceIte]; rfl
    have hρt := weightSingle_cone F (hQtneg t ht) ν hτ
    rw [hBt, hεQ] at hρt
    have harg : -((x + t * T) ^ 2 / -ε) * y = (x + t * T) ^ 2 * y / ε := by field_simp
    rw [norm_indefThetaZTerm F c₂ (c₂ + t • c₃) z hτ n, indefWeight, hρ2, hρt, harg,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hwd := weight_diff_bound (Q := F.Q ν) hx0 ht hε hτ hL1 hL2
    have hLν : μ * ‖ν‖ - C₀ ≤ Lν := by
      have hn := hnorm ν νP w hP hw1 hw2 hν
      have k1 : κ * ‖w‖ - κ ≤ κ * ‖w‖ ^ 2 := lin_le_sq hκ.le _
      have k2 : Qv / Bv ^ 2 * |x| - Qv / Bv ^ 2 ≤ Qv * x ^ 2 / Bv ^ 2 := by
        have h := lin_le_sq (by positivity : (0 : ℝ) ≤ Qv / Bv ^ 2) |x|
        rw [sq_abs x] at h
        calc _ ≤ Qv / Bv ^ 2 * x ^ 2 := h
          _ = _ := by ring
      have k3 : δ / (3 * Bv) * |T| = δ * |T| / (3 * Bv) := by ring
      have m1 : M ≤ κ := min_le_left _ _
      have m2 : M ≤ Qv / Bv ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      have m3 : M ≤ δ / (3 * Bv) := (min_le_right _ _).trans (min_le_right _ _)
      have k4 : M * (‖w‖ + |x| + |T|) ≤ κ * ‖w‖ + Qv / Bv ^ 2 * |x| + δ / (3 * Bv) * |T| := by
        have := mul_le_mul_of_nonneg_right m1 (norm_nonneg w)
        have := mul_le_mul_of_nonneg_right m2 (abs_nonneg x)
        have := mul_le_mul_of_nonneg_right m3 (abs_nonneg T)
        rw [mul_add, mul_add]; linarith
      have k5 : μ * ‖ν‖ ≤ M * (‖w‖ + |x| + |T|) := by
        have h0 : 0 ≤ Lc * ‖w‖ + (|x| + |T|) := by positivity
        have h3 : (1 + Lc) * (‖w‖ + |x| + |T|) = ‖w‖ + Lc * (|x| + |T|) + (Lc * ‖w‖ + (|x| + |T|)) := by
          ring
        have : ‖ν‖ ≤ (1 + Lc) * (‖w‖ + |x| + |T|) := by rw [h3]; linarith
        calc μ * ‖ν‖ ≤ μ * ((1 + Lc) * (‖w‖ + |x| + |T|)) := mul_le_mul_of_nonneg_left this hμ.le
          _ = M * (‖w‖ + |x| + |T|) := by simp only [μ]; field_simp
      simp only [Lν, C₀]; linarith
    have hG : Real.exp (-2 * π * y * Lν) ≤ Real.exp (-2 * π * y * (μ * ‖ν‖ - C₀)) := by
      apply Real.exp_le_exp.2
      have h := mul_le_mul_of_nonneg_left hLν (by positivity : (0 : ℝ) ≤ 2 * π * y)
      calc -2 * π * y * Lν = -(2 * π * y * Lν) := by ring
        _ ≤ -(2 * π * y * (μ * ‖ν‖ - C₀)) := neg_le_neg h
        _ = _ := by ring
    have hA := Real.exp_pos (2 * π * y * F.Q a)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hwd.trans (mul_le_mul_of_nonneg_left hG (by norm_num))) hA.le
  -- dominated convergence for the series
  set g : (Fin r → ℤ) → ℂ := fun n ↦ indefThetaZTerm F.A c₁ c₂ z τ n
  have hD1 : (z, τ) ∈ domainD F.A c₁ := ⟨hτ, by simp [admissibleR, hc₁.1, show quadForm F.A c₁ < 0 from hc₁.1]⟩
  have hgs : Summable fun n ↦ ‖g n‖ :=
    (indefThetaZ_tendstoUniformlyOn F hc₀ (Or.inl hc₁) (Or.inr hc₂)).1 (z, τ) ⟨hD1, hz⟩
  set m := 2 * π * y * μ
  have hm : 0 < m := by positivity
  set bound : (Fin r → ℤ) → ℝ := fun n ↦ ‖g n‖ + Real.exp (2 * π * y * F.Q a) *
    (3 * (Real.exp (2 * π * y * C₀) * (Real.exp (m * ‖a‖) * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖))))
  have hbs : Summable bound :=
    hgs.add (((((summable_exp_neg_norm hm).mul_left _).mul_left _).mul_left _).mul_left _)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t n ↦ indefThetaZTerm F.A c₁ (c₂ + t • c₃) z τ n) (g := g) hbs ?_ ?_
  · exact hlim
  · -- pointwise limits
    intro n
    set ν := (fun i ↦ (n i : ℝ)) + a
    set x := F.B c₂ ν
    set T := F.B c₃ ν
    have hx : δ ≤ |x| := hδb a rfl n
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, abs_zero] at hx; linarith
    have hρ2 : indefWeightSingle F.A c₂ ν τ = ((Real.sign x : ℝ) : ℂ) := by
      have hq : ¬ quadForm F.A c₂ < 0 := by rw [show quadForm F.A c₂ = F.Q c₂ from rfl, hQ2]; exact lt_irrefl 0
      simp only [indefWeightSingle, hq, ↓reduceIte]; rfl
    -- `ρ_{c(t)}(ν) = E(u_t)` with `u_t → ±∞`
    set ε : ℝ → ℝ := fun t ↦ t * Bv + t ^ 2 * Qv
    have hεt : Tendsto ε (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto ε (𝓝 0) (𝓝 (0 * Bv + 0 ^ 2 * Qv)) := by
          simp only [ε]; exact ((continuous_id.mul continuous_const).add
            ((continuous_id.pow 2).mul continuous_const)).tendsto 0
        simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : (0 : ℝ) < t := ht
        simp only [mem_Ioi, ε]; positivity
    have hsq : Tendsto (fun t ↦ (Real.sqrt (ε t))⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Real.continuous_sqrt.tendsto 0).comp (hεt.mono_right nhdsWithin_le_nhds)
        rw [Real.sqrt_zero] at this
        exact this
      · filter_upwards [hεt self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.2 ht
    have hnum : Tendsto (fun t : ℝ ↦ (x + t * T) * Real.sqrt y) (𝓝[>] 0) (𝓝 (x * Real.sqrt y)) := by
      have : Tendsto (fun t : ℝ ↦ (x + t * T) * Real.sqrt y) (𝓝 0) (𝓝 ((x + 0 * T) * Real.sqrt y)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hτ
    have hE : Tendsto (fun t : ℝ ↦ MockTheta.LerchSums.errE
        (((x + t * T) * Real.sqrt y * (Real.sqrt (ε t))⁻¹ : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((Real.sign x : ℝ) : ℂ)) := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · rw [Real.sign_of_neg hneg, Complex.ofReal_neg, Complex.ofReal_one]
        exact MockTheta.LerchSums.errE_tendsto_atBot.comp
          (hnum.neg_mul_atTop (mul_neg_of_neg_of_pos hneg hy0) hsq)
      · rw [Real.sign_of_pos hpos, Complex.ofReal_one]
        exact MockTheta.LerchSums.errE_tendsto_atTop.comp
          (hnum.pos_mul_atTop (mul_pos hpos hy0) hsq)
    have hev : (fun t ↦ indefThetaZTerm F.A c₁ (c₂ + t • c₃) z τ n) =ᶠ[𝓝[>] 0]
        fun t ↦ (indefWeightSingle F.A c₁ ν τ - MockTheta.LerchSums.errE
          (((x + t * T) * Real.sqrt y * (Real.sqrt (ε t))⁻¹ : ℝ) : ℂ)) *
          cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * τ +
            2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      have hq : quadForm F.A (c₂ + t • c₃) < 0 := hQtneg t ht'
      have hBt : bilinForm F.A (c₂ + t • c₃) ν = x + t * T := by
        change F.B (c₂ + t • c₃) ν = _; rw [B_add_left, B_smul_left]
      have hεQ : -quadForm F.A (c₂ + t • c₃) = ε t := by
        change -F.Q (c₂ + t • c₃) = _; rw [hQt, hBv', hQv']; ring
      have hw : indefWeightSingle F.A (c₂ + t • c₃) ν τ = MockTheta.LerchSums.errE
          (((x + t * T) * Real.sqrt y * (Real.sqrt (ε t))⁻¹ : ℝ) : ℂ) := by
        rw [indefWeightSingle, if_pos hq, hBt, hεQ,
          show (x + t * T) / Real.sqrt (ε t) * Real.sqrt τ.im =
            (x + t * T) * Real.sqrt y * (Real.sqrt (ε t))⁻¹ by rw [div_eq_mul_inv]; ring]
      show indefThetaZTerm F.A c₁ (c₂ + t • c₃) z τ n = _
      rw [indefThetaZTerm, indefWeight, hw]
    refine Tendsto.congr' hev.symm ?_
    have hg : g n = (indefWeightSingle F.A c₁ ν τ - ((Real.sign x : ℝ) : ℂ)) *
        cexp (2 * π * I * quadFormC F.A (fun i ↦ (n i : ℂ)) * τ +
          2 * π * I * bilinFormC F.A (fun i ↦ (n i : ℂ)) z) := by
      show indefThetaZTerm F.A c₁ c₂ z τ n = _
      rw [indefThetaZTerm, indefWeight, hρ2]
    rw [hg]
    exact (tendsto_const_nhds.sub hE).mul tendsto_const_nhds
  · -- the bound, for `t ∈ (0, t₀]`
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht n
    have hdiff : indefThetaZTerm F.A c₁ (c₂ + t • c₃) z τ n =
        g n + indefThetaZTerm F.A c₂ (c₂ + t • c₃) z τ n := by
      simp only [g, indefThetaZTerm, indefWeight]; ring
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((key n t ht.1 ht.2.le).trans ?_))
    gcongr
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hs : ‖fun i ↦ (n i : ℝ)‖ ≤ ‖(fun i ↦ (n i : ℝ)) + a‖ + ‖a‖ := by
      calc ‖fun i ↦ (n i : ℝ)‖ = ‖((fun i ↦ (n i : ℝ)) + a) - a‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    have h := mul_le_mul_of_nonneg_left hs hm.le
    rw [mul_add] at h
    have e : -2 * π * y * (μ * ‖(fun i ↦ (n i : ℝ)) + a‖ - C₀) =
        -m * ‖(fun i ↦ (n i : ℝ)) + a‖ + 2 * π * y * C₀ := by simp only [m]; ring
    rw [e]
    linarith

/-- **Proposition 4.4.1(6)** (`T`). On `D(c₁) ∩ D(c₂)`,
`ϑ(z; τ + 1) = ϑ(z + ½ A⁻¹A*; τ)` with `A* = (A₁₁, …, A_rr)ᵀ`; hence `ϑ(z; τ + 2) = ϑ(z; τ)`,
and `ϑ(z; τ + 1) = ϑ(z; τ)` when `A` is even (all `A_ii` even). -/
theorem indefThetaZ_T (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {z : Fin r → ℂ} {τ : ℂ}
    (hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂) :
    let v : Fin r → ℝ := (F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F.A
    indefThetaZ F.A c₁ c₂ z (τ + 1) =
        indefThetaZ F.A c₁ c₂ (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) τ ∧
      indefThetaZ F.A c₁ c₂ z (τ + 2) = indefThetaZ F.A c₁ c₂ z τ ∧
      ((∀ i, Even (F.A i i)) → indefThetaZ F.A c₁ c₂ z (τ + 1) = indefThetaZ F.A c₁ c₂ z τ) := by
  intro v
  clear hz hc₁ hc₂ hc₀
  set M := F.A.map (Int.cast : ℤ → ℝ)
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  have hMv : M *ᵥ v = diagVec F.A := by
    simp only [v]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := indefThetaZ_T1 F c₁ c₂ z τ
  refine ⟨h1, ?_, fun heven ↦ ?_⟩
  · have hv : v ∈ dualLattice F.A := ⟨fun i ↦ F.A i i, by rw [hMv]; rfl⟩
    rw [show τ + 2 = (τ + 1) + 1 by ring, indefThetaZ_T1 F c₁ c₂ z (τ + 1), indefThetaZ_T1]
    have e : (fun i ↦ (fun i ↦ z i + ((v i / 2 : ℝ) : ℂ)) i + ((v i / 2 : ℝ) : ℂ)) =
        fun i ↦ z i + (v i : ℂ) := by funext i; push_cast; ring
    rw [e, indefThetaZ_add_dual F c₁ c₂ z τ hv]
  · have hv2 : (fun i ↦ v i / 2) ∈ dualLattice F.A := by
      choose k hk using heven
      refine ⟨k, ?_⟩
      have : (fun i ↦ v i / 2) = (1 / 2 : ℝ) • v := by funext i; simp; ring
      rw [this, mulVec_smul, hMv]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, diagVec, hk i]; push_cast; ring
    rw [h1]
    exact indefThetaZ_add_dual F c₁ c₂ z τ hv2

/-- Orthogonal diagonalisation of a real positive definite matrix. -/
private lemma posDef_diag {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef) :
    ∃ (U : Matrix (Fin r) (Fin r) ℝ) (lam : Fin r → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ i, 0 < lam i) ∧ P = U * diagonal lam * Uᵀ ∧ P.det = ∏ i, lam i := by
  have hH := hP.1
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ), hH.eigenvalues, ?_, ?_,
    hP.eigenvalues_pos, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  · rw [hH.det_eq_prod_eigenvalues]; rfl

/-- An orthogonal matrix preserves Lebesgue measure on `ℝ^r`. -/
private lemma integral_orth {U : Matrix (Fin r) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {g : (Fin r → ℝ) → ℂ} (hg : Continuous g) :
    ∫ x, g x = ∫ u, g (U *ᵥ u) := by
  have hdet : U.det ^ 2 = 1 := by
    have := congrArg Matrix.det hU
    rw [det_mul, det_transpose, det_one] at this; rw [sq]; exact this
  have hdet0 : U.det ≠ 0 := fun h ↦ by rw [h] at hdet; norm_num at hdet
  have habs : |U.det⁻¹| = 1 := by
    rw [abs_inv]
    have : |U.det| = 1 := by
      have h4 : (U.det - 1) * (U.det + 1) = 0 := by linear_combination hdet
      rcases mul_eq_zero.1 h4 with h | h
      · rw [show U.det = 1 by linarith]; simp
      · rw [show U.det = -1 by linarith]; simp
    rw [this, inv_one]
  have hmap : Measure.map (fun u ↦ U *ᵥ u) (volume : Measure (Fin r → ℝ)) = volume := by
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Matrix.toLin' U)
      (by rw [LinearMap.det_toLin']; exact hdet0)
    rw [LinearMap.det_toLin', habs, ENNReal.ofReal_one, one_smul] at h
    have e : (⇑(Matrix.toLin' U)) = fun u ↦ U *ᵥ u := by funext u; rfl
    rw [e] at h; exact h
  have hmeas : Measurable fun u : Fin r → ℝ ↦ U *ᵥ u :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  calc ∫ x, g x = ∫ x, g x ∂(Measure.map (fun u ↦ U *ᵥ u) volume) := by rw [hmap]
    _ = ∫ u, g (U *ᵥ u) := integral_map hmeas.aemeasurable hg.aestronglyMeasurable

/-! ## Row 4.4.2 (`p3:lem:gaussFT`) -/

/-- **Lemma 4.4.2** (`p3:lem:gaussFT`). For `P` real symmetric positive definite, `τ ∈ ℍ` and
`ξ ∈ ℂ^r`, `∫_{ℝ^r} e^{πiτ⟨x, Px⟩} e^{2πi⟨x, ξ⟩} dx
  = (det P)^{-1/2} (-iτ)^{-r/2} e^{-πi⟨ξ, P⁻¹ξ⟩/τ}`, with `(det P)^{-1/2} > 0`. -/
theorem gaussian_fourier_rdim {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef) {τ : ℂ}
    (hτ : 0 < τ.im) (ξ : Fin r → ℂ) :
    ∫ x : Fin r → ℝ, cexp (π * I * τ * ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) *
        cexp (2 * π * I * (toC x ⬝ᵥ ξ)) =
      ((Real.sqrt P.det)⁻¹ : ℝ) * (sqrtBranch (-I * τ))⁻¹ ^ r *
        cexp (-π * I * (ξ ⬝ᵥ ((P⁻¹).map (fun t : ℝ ↦ (t : ℂ)) *ᵥ ξ)) / τ) := by
  obtain ⟨U, lam, hUU, hUU', hlam, hPd, hdet⟩ := posDef_diag hP
  set UC : Matrix (Fin r) (Fin r) ℂ := U.map (fun t : ℝ ↦ (t : ℂ))
  set η : Fin r → ℂ := UCᵀ *ᵥ ξ
  -- change of variables `x = U u`
  have hc1 : Continuous fun x : Fin r → ℝ ↦ toC x :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hcont : Continuous fun x : Fin r → ℝ ↦ cexp (π * I * τ * ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) *
      cexp (2 * π * I * (toC x ⬝ᵥ ξ)) := by
    have h1 : Continuous fun x : Fin r → ℝ ↦ ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.dotProduct
        (continuous_const.matrix_mulVec continuous_id))
    exact ((continuous_const.mul h1).cexp).mul
      ((continuous_const.mul (hc1.dotProduct continuous_const)).cexp)
  rw [integral_orth hUU hcont]
  have hq : ∀ u : Fin r → ℝ, (U *ᵥ u) ⬝ᵥ (P *ᵥ (U *ᵥ u)) = ∑ i, lam i * u i ^ 2 := by
    intro u
    have h1 : P *ᵥ (U *ᵥ u) = U *ᵥ (diagonal lam *ᵥ u) := by
      rw [hPd, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUU, one_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hl : ∀ u : Fin r → ℝ, toC (U *ᵥ u) ⬝ᵥ ξ = ∑ i, (u i : ℂ) * η i := by
    intro u
    have h1 : toC (U *ᵥ u) = UC *ᵥ toC u := by
      funext i; simp [toC, UC, mulVec, dotProduct]
    rw [h1, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [dotProduct, toC, η]
  set s := sqrtBranch (-I * τ)
  set b : Fin r → ℂ := fun i ↦ -(π * I * τ * lam i)
  set c : Fin r → ℂ := fun i ↦ 2 * π * I * η i
  have hb : ∀ i, 0 < (b i).re := by
    intro i
    simp only [b, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
      mul_im, one_mul, zero_sub, neg_mul, neg_neg]
    have := hlam i
    nlinarith [Real.pi_pos, mul_pos (mul_pos Real.pi_pos hτ) this]
  have hint : ∀ u : Fin r → ℝ, cexp (π * I * τ * (((U *ᵥ u) ⬝ᵥ (P *ᵥ (U *ᵥ u)) : ℝ) : ℂ)) *
      cexp (2 * π * I * (toC (U *ᵥ u) ⬝ᵥ ξ)) =
      cexp (-∑ i, b i * (u i : ℂ) ^ 2 + ∑ i, c i * u i) := by
    intro u
    rw [← Complex.exp_add, hq, hl]
    congr 1
    push_cast
    simp only [b, c, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hint]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb c, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hs2 : s ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hsre : 0 < s.re := by
    simp only [s, MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]
    apply Real.sqrt_pos.2
    have h1 : (-I * τ).re = τ.im := by simp
    have h2 : |(-I * τ).re| ≤ ‖-I * τ‖ := abs_re_le_norm _
    rw [h1] at h2 ⊢
    have := le_abs_self τ.im
    linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hsre; simp at hsre
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  -- the square roots
  have hroot : ∀ i, (π / b i) ^ (1 / 2 : ℂ) = s⁻¹ * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) := by
    intro i
    have hl := hlam i
    have hq : 0 < Real.sqrt (lam i) := Real.sqrt_pos.2 hl
    rw [one_div]
    change MockTheta.LerchSums.sqrtBranch (π / b i) = _
    refine MockTheta.LerchSums.sqrtBranch_eq_of_sq ?_ ?_
    · rw [mul_comm, Complex.re_ofReal_mul]
      refine mul_pos (inv_pos.2 hq) ?_
      rw [Complex.inv_re]
      exact div_pos hsre (Complex.normSq_pos.2 hs0)
    · rw [mul_pow, inv_pow, hs2, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hl.le]
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hl0 : (lam i : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      simp only [b]
      push_cast
      field_simp
      try ring_nf
      try (rw [I_sq]; ring)
  have hsq : Real.sqrt P.det = ∏ i, Real.sqrt (lam i) := by
    rw [hdet, Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ ↦ (hlam i).le)
      (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.mul_self_sqrt (hlam i).le).symm
  have hprod : ∏ i, (π / b i) ^ (1 / 2 : ℂ) =
      (((Real.sqrt P.det)⁻¹ : ℝ) : ℂ) * s⁻¹ ^ r := by
    rw [Finset.prod_congr rfl fun i _ ↦ hroot i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hsq, ← Finset.prod_inv_distrib]
    push_cast
    ring
  -- the exponent
  set Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal fun i ↦ (lam i)⁻¹
  have hPinv : P⁻¹ = U * Dinv * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hPd]
    have hdd : diagonal lam * Dinv = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one with i
      exact mul_inv_cancel₀ (hlam i).ne'
    calc U * diagonal lam * Uᵀ * (U * Dinv * Uᵀ) = U * (diagonal lam * (Uᵀ * U) * Dinv) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hdd, Matrix.mul_one, hUU']
  have hquad : ξ ⬝ᵥ ((P⁻¹).map (fun t : ℝ ↦ (t : ℂ)) *ᵥ ξ) = ∑ i, η i ^ 2 / lam i := by
    have hmap : (P⁻¹).map (fun t : ℝ ↦ (t : ℂ)) =
        UC * Dinv.map (fun t : ℝ ↦ (t : ℂ)) * UCᵀ := by
      rw [hPinv]
      change (U * Dinv * Uᵀ).map Complex.ofRealHom = U.map Complex.ofRealHom *
        Dinv.map Complex.ofRealHom * (U.map Complex.ofRealHom)ᵀ
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    change η ⬝ᵥ (Dinv.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ η) = _
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (Dinv.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ η) i = ((lam i)⁻¹ : ℝ) * η i := by
      simp only [Dinv, mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp
    rw [this]
    have hl0 : (lam i : ℂ) ≠ 0 := by exact_mod_cast (hlam i).ne'
    push_cast; field_simp
  have hexp : ∑ i, c i ^ 2 / (4 * b i) =
      -π * I * (ξ ⬝ᵥ ((P⁻¹).map (fun t : ℝ ↦ (t : ℂ)) *ᵥ ξ)) / τ := by
    rw [hquad, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hl0 : (lam i : ℂ) ≠ 0 := by exact_mod_cast (hlam i).ne'
    simp only [b, c]
    field_simp
    try ring_nf
    try (rw [I_sq]; ring)
  rw [hprod, hexp]

/-! ### Helpers for row 4.4.3 -/

private lemma re_quadC (M : Matrix (Fin r) (Fin r) ℂ) (a : Fin r → ℝ) :
    (toC a ⬝ᵥ (M *ᵥ toC a)).re = a ⬝ᵥ ((M.map Complex.re) *ᵥ a) := by
  simp only [toC, dotProduct, mulVec, Complex.re_sum, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_zero]

private lemma quadC_ofReal (P : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ toC a) = ((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ) := by
  simp only [toC, dotProduct, mulVec, Matrix.map_apply]; push_cast; rfl

private lemma abs_quad_le (Q : Matrix (Fin r) (Fin r) ℝ) :
    ∃ K ≥ 0, ∀ a : Fin r → ℝ, |a ⬝ᵥ (Q *ᵥ a)| ≤ K * ‖a‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, |Q i j|, by positivity, fun a ↦ ?_⟩
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1 : |a i| ≤ ‖a‖ := by have := norm_le_pi_norm a i; rwa [Real.norm_eq_abs] at this
  have h2 : |a j| ≤ ‖a‖ := by have := norm_le_pi_norm a j; rwa [Real.norm_eq_abs] at this
  rw [abs_mul, abs_mul]
  calc |a i| * (|Q i j| * |a j|) ≤ ‖a‖ * (|Q i j| * ‖a‖) := by gcongr
    _ = |Q i j| * ‖a‖ ^ 2 := by ring

private lemma integrable_exp_neg_sq_norm {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun a : Fin r → ℝ ↦ Real.exp (-κ * ‖a‖ ^ 2)) := by
  set b : ℝ := κ / (r + 1)
  have hb : 0 < b := by positivity
  have hI := (GaussianFourier.integrable_cexp_neg_sum_mul_add (ι := Fin r) (b := fun _ ↦ (b : ℂ))
    (fun _ ↦ by simpa using hb) 0).norm
  refine hI.mono' (by fun_prop) (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  apply Real.exp_le_exp.2
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_re, re_sum]
  have hre : ∀ i, ((b : ℂ) * (a i : ℂ) ^ 2).re = b * a i ^ 2 := fun i ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [hre]
  have hsq : ∑ i, a i ^ 2 ≤ (r + 1) * ‖a‖ ^ 2 := by
    have h1 : ∀ i, a i ^ 2 ≤ ‖a‖ ^ 2 := fun i ↦ by
      have := norm_le_pi_norm a i
      rw [Real.norm_eq_abs] at this
      rw [← sq_abs]; gcongr
    calc ∑ i, a i ^ 2 ≤ ∑ _i : Fin r, ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = r * ‖a‖ ^ 2 := by simp
      _ ≤ (r + 1) * ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]
  have : b * ∑ i, a i ^ 2 ≤ κ * ‖a‖ ^ 2 := by
    calc b * ∑ i, a i ^ 2 ≤ b * ((r + 1) * ‖a‖ ^ 2) := by gcongr
      _ = κ * ‖a‖ ^ 2 := by simp only [b]; field_simp
  rw [← Finset.mul_sum]; linarith

private lemma coercive_of_posDef {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef) :
    ∃ κ > 0, ∀ a : Fin r → ℝ, κ * ‖a‖ ^ 2 ≤ a ⬝ᵥ (P *ᵥ a) := by
  obtain ⟨κ, hκ, h⟩ := uniform_coercive (N := {0}) isCompact_singleton
    (fun _ v ↦ v ⬝ᵥ (P *ᵥ v))
    ((continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)).continuousOn)
    (fun _ _ t v ↦ by simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring)
    (fun _ _ v hv ↦ by
      have := hP.dotProduct_mulVec_pos hv
      simpa using this)
  exact ⟨κ, hκ, fun a ↦ h 0 rfl a⟩

private lemma map_inv_ofReal {P : Matrix (Fin r) (Fin r) ℝ} (hP : IsUnit P.det) :
    (P⁻¹).map (fun t : ℝ ↦ (t : ℂ)) = (P.map (fun t : ℝ ↦ (t : ℂ)))⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  change P.map Complex.ofRealHom * (P⁻¹).map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, mul_nonsing_inv _ hP]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The real case of the complex Gaussian (from 4.4.2 with `τ = i`). -/
private lemma gauss_real {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef) (ξ : Fin r → ℝ) :
    ∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ toC a)) +
        2 * π * I * (toC a ⬝ᵥ toC ξ)) =
      (((Real.sqrt P.det)⁻¹ : ℝ) : ℂ) *
        cexp (-π * (toC ξ ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ)))⁻¹ *ᵥ toC ξ))) := by
  have h := gaussian_fourier_rdim hP (τ := I) (by simp) (toC ξ)
  have h1 : MockTheta.LerchSums.sqrtBranch (-I * I) = 1 := by
    rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg]]
    simp [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]
  have hdet : IsUnit P.det := isUnit_iff_ne_zero.2 hP.det_pos.ne'
  rw [h1, inv_one, one_pow, mul_one] at h
  have hint : (fun a : Fin r → ℝ ↦ cexp (-π * (toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ toC a)) +
      2 * π * I * (toC a ⬝ᵥ toC ξ))) = fun a ↦ cexp (π * I * I * ((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ)) *
        cexp (2 * π * I * (toC a ⬝ᵥ toC ξ)) := by
    funext a
    rw [← Complex.exp_add, quadC_ofReal, show π * I * I = -π by rw [mul_assoc, I_mul_I]; ring]
  rw [hint, h, map_inv_ofReal hdet]
  congr 2
  field_simp

/-- `det M ≠ 0` for complex symmetric `M` with `Re M` positive definite. -/
private lemma det_ne_zero_of_re_posDef {M : Matrix (Fin r) (Fin r) ℂ} (hS : M.IsSymm)
    (hP : (M.map Complex.re).PosDef) : M.det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  set P := M.map Complex.re
  set x : Fin r → ℝ := fun i ↦ (v i).re
  set y : Fin r → ℝ := fun i ↦ (v i).im
  have hsym : ∀ i j, M i j = M j i := fun i j ↦ by rw [← hS.apply i j]
  have key : (star v ⬝ᵥ (M *ᵥ v)).re = x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
    have hQ : ∑ i, ∑ j, (M i j).im * (y i * x j - x i * y j) = 0 := by
      have h1 : ∑ i, ∑ j, (M i j).im * (y i * x j) = ∑ i, ∑ j, (M i j).im * (x i * y j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym]; ring
      simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
    have e : (star v ⬝ᵥ (M *ᵥ v)).re = ∑ i, ∑ j, ((M i j).re * (x i * x j + y i * y j) +
        (M i j).im * (y i * x j - x i * y j)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [x, y, mul_re, star_def, conj_re, conj_im, mul_im]; ring
    rw [e]
    have hsplit : ∀ f g : Fin r → Fin r → ℝ, ∑ i, ∑ j, (f i j + g i j) =
        ∑ i, ∑ j, f i j + ∑ i, ∑ j, g i j := fun f g ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    rw [hsplit, hQ, add_zero]
    simp only [dotProduct, mulVec, Finset.mul_sum, P, Matrix.map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero : (star v ⬝ᵥ (M *ᵥ v)).re = 0 := by rw [hMv]; simp
  have hx0 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    by_cases hx : x = 0
    · rw [hx]; simp
    · have := hP.dotProduct_mulVec_pos hx; simpa using this.le
  have hy0 : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by
    by_cases hy : y = 0
    · rw [hy]; simp
    · have := hP.dotProduct_mulVec_pos hy; simpa using this.le
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv0; funext i
    apply Complex.ext
    · exact congrFun hc.1 i
    · exact congrFun hc.2 i
  rcases hxy with hx | hy
  · have := hP.dotProduct_mulVec_pos hx
    simp only [star_trivial] at this
    linarith
  · have := hP.dotProduct_mulVec_pos hy
    simp only [star_trivial] at this
    linarith

private lemma diff_finset_prod {ι : Type*} (u : Finset ι) {g : ι → ℂ → ℂ}
    (h : ∀ i, Differentiable ℂ (g i)) : Differentiable ℂ fun s ↦ ∏ i ∈ u, g i s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => simp_rw [Finset.prod_insert ha]; exact (h a).mul ih

/-- Determinants of entrywise-holomorphic matrix families are holomorphic. -/
private lemma differentiable_det_comp {F : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hF : ∀ i j, Differentiable ℂ fun s ↦ F s i j) : Differentiable ℂ fun s ↦ (F s).det := by
  simp_rw [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul
    (diff_finset_prod _ fun i ↦ hF _ _)

/-- `s ↦ ξᵀ (A + s B)⁻¹ ξ` is holomorphic where `det (A + s B) ≠ 0`. -/
private lemma differentiableAt_quad_inv (A B : Matrix (Fin r) (Fin r) ℂ) (ξ : Fin r → ℂ) {s : ℂ}
    (hs : (A + s • B).det ≠ 0) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ξ ⬝ᵥ ((A + s • B)⁻¹ *ᵥ ξ)) s := by
  have hent : ∀ i j, Differentiable ℂ fun s : ℂ ↦ (A + s • B) i j := fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hdet := differentiable_det_comp hent
  have hadj : ∀ i j, Differentiable ℂ fun s : ℂ ↦ (A + s • B).adjugate i j := by
    intro i j
    simp_rw [Matrix.adjugate_apply]
    refine differentiable_det_comp fun k l ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiable_const _
    · exact hent k l
  have e : (fun s : ℂ ↦ ξ ⬝ᵥ ((A + s • B)⁻¹ *ᵥ ξ)) =
      fun s : ℂ ↦ ((A + s • B).det)⁻¹ * ∑ i, ∑ j, ξ i * (A + s • B).adjugate i j * ξ j := by
    funext s
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  refine ((hdet s).inv hs).mul ?_
  exact (Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
    ((differentiable_const _).mul (hadj i j)).mul (differentiable_const _)) s

private lemma mul_exp_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t * Real.exp (-c * t) ≤ 2 / c * Real.exp (-(c / 2) * t) := by
  have h1 : c / 2 * t ≤ Real.exp (c / 2 * t) := by linarith [Real.add_one_le_exp (c / 2 * t)]
  have e : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have h2 : Real.exp (c / 2 * t) * Real.exp (-(c / 2) * t) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(c / 2) * t)
  have h4 : t ≤ 2 / c * Real.exp (c / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  calc t * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t))
      ≤ 2 / c * Real.exp (c / 2 * t) * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) := by
        gcongr
    _ = 2 / c * Real.exp (-(c / 2) * t) * (Real.exp (c / 2 * t) * Real.exp (-(c / 2) * t)) := by
        ring
    _ = _ := by rw [h2, mul_one]

private lemma quadC_split (P Q : Matrix (Fin r) (Fin r) ℝ) (s : ℂ) (a : Fin r → ℝ) :
    toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ)) + s • Q.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ toC a) =
      ((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ) + s * ((a ⬝ᵥ (Q *ᵥ a) : ℝ) : ℂ) := by
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, quadC_ofReal, quadC_ofReal,
    smul_eq_mul]

private lemma linC_ofReal (a ξ : Fin r → ℝ) : toC a ⬝ᵥ toC ξ = ((a ⬝ᵥ ξ : ℝ) : ℂ) := by
  simp only [toC, dotProduct]; push_cast; rfl

/-- Holomorphy of `s ↦ ∫ e^{-π aᵀ(P + sQ)a + 2πi aᵀξ} da` on a vertical strip. -/
private lemma holo_gauss {P Q : Matrix (Fin r) (Fin r) ℝ} {κ K δ : ℝ} (hκ : 0 < κ)
    (hco : ∀ a : Fin r → ℝ, κ * ‖a‖ ^ 2 ≤ a ⬝ᵥ (P *ᵥ a))
    (hK : ∀ a : Fin r → ℝ, |a ⬝ᵥ (Q *ᵥ a)| ≤ K * ‖a‖ ^ 2) (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (hδK : δ * K ≤ κ / 2) (ξ : Fin r → ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ a : Fin r → ℝ,
      cexp (-π * (toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ)) + s • Q.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ
        toC a)) + 2 * π * I * (toC a ⬝ᵥ toC ξ))) {s | |s.re| < δ} := by
  set G : ℂ → (Fin r → ℝ) → ℂ := fun s a ↦ cexp (-π * (((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ) +
    s * ((a ⬝ᵥ (Q *ᵥ a) : ℝ) : ℂ)) + 2 * π * I * ((a ⬝ᵥ ξ : ℝ) : ℂ))
  have hG : (fun s : ℂ ↦ ∫ a : Fin r → ℝ,
      cexp (-π * (toC a ⬝ᵥ ((P.map (fun t : ℝ ↦ (t : ℂ)) + s • Q.map (fun t : ℝ ↦ (t : ℂ))) *ᵥ
        toC a)) + 2 * π * I * (toC a ⬝ᵥ toC ξ))) = fun s ↦ ∫ a, G s a := by
    funext s
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    show _ = G s a
    simp only [G]
    rw [quadC_split, linC_ofReal]
  rw [hG]
  set U : Set ℂ := {s | |s.re| < δ}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  set c := π * κ / 2
  have hc : 0 < c := by positivity
  have hnorm : ∀ s ∈ U, ∀ a, ‖G s a‖ ≤ Real.exp (-c * ‖a‖ ^ 2) := by
    intro s hs a
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hre : (-π * (((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ) + s * ((a ⬝ᵥ (Q *ᵥ a) : ℝ) : ℂ)) +
        2 * π * I * ((a ⬝ᵥ ξ : ℝ) : ℂ)).re =
        -π * (a ⬝ᵥ (P *ᵥ a) + s.re * (a ⬝ᵥ (Q *ᵥ a))) := by
      simp only [add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, mul_im,
        re_ofNat, im_ofNat, neg_zero, zero_mul, mul_zero, sub_zero, add_zero]; try ring
    rw [hre]
    have h1 := hco a
    have h2 : |s.re * (a ⬝ᵥ (Q *ᵥ a))| ≤ δ * K * ‖a‖ ^ 2 := by
      rw [abs_mul]
      calc |s.re| * |a ⬝ᵥ (Q *ᵥ a)| ≤ δ * (K * ‖a‖ ^ 2) :=
            mul_le_mul (le_of_lt hs) (hK a) (abs_nonneg _) hδ.le
        _ = _ := by ring
    have h3 := neg_abs_le (s.re * (a ⬝ᵥ (Q *ᵥ a)))
    have h4 : δ * K * ‖a‖ ^ 2 ≤ κ / 2 * ‖a‖ ^ 2 := by gcongr
    simp only [c]
    nlinarith [Real.pi_pos, sq_nonneg ‖a‖]
  have hGc : ∀ s, Continuous (G s) := fun s ↦ by
    have h1 : Continuous fun a : Fin r → ℝ ↦ a ⬝ᵥ (P *ᵥ a) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have h2 : Continuous fun a : Fin r → ℝ ↦ a ⬝ᵥ (Q *ᵥ a) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have h3 : Continuous fun a : Fin r → ℝ ↦ a ⬝ᵥ ξ := continuous_id.dotProduct continuous_const
    simp only [G]
    fun_prop
  intro s₀ hs₀
  set bound : (Fin r → ℝ) → ℝ := fun a ↦ π * K * (2 / c * Real.exp (-(c / 2) * ‖a‖ ^ 2))
  have hbi : Integrable bound := ((integrable_exp_neg_sq_norm (half_pos hc)).const_mul _).const_mul _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s₀)
    (F := G) (F' := fun s a ↦ G s a * (-π * ((a ⬝ᵥ (Q *ᵥ a) : ℝ) : ℂ))) (bound := bound)
    (hU.mem_nhds hs₀) (Eventually.of_forall fun s ↦ (hGc s).aestronglyMeasurable)
    ((integrable_exp_neg_sq_norm hc).mono' (hGc s₀).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ hnorm s₀ hs₀ a))
    ((hGc s₀).mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))))).aestronglyMeasurable
    (Eventually.of_forall fun a s hs ↦ ?_) hbi (Eventually.of_forall fun a s _ ↦ ?_)
  · exact hd.2.differentiableAt.differentiableWithinAt
  · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h1 := hnorm s hs a
    have h2 := hK a
    have h3 := mul_exp_le hc (sq_nonneg ‖a‖)
    simp only [bound]
    calc ‖G s a‖ * (π * |a ⬝ᵥ (Q *ᵥ a)|) ≤ Real.exp (-c * ‖a‖ ^ 2) * (π * (K * ‖a‖ ^ 2)) := by
          gcongr
      _ = π * K * (‖a‖ ^ 2 * Real.exp (-c * ‖a‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  · have := (((hasDerivAt_id s).mul_const (((a ⬝ᵥ (Q *ᵥ a) : ℝ) : ℂ))).const_add
      (((a ⬝ᵥ (P *ᵥ a) : ℝ) : ℂ))).const_mul (-π : ℂ) |>.add_const
      (2 * π * I * ((a ⬝ᵥ ξ : ℝ) : ℂ)) |>.cexp
    simp only [id, one_mul] at this
    convert this using 1 <;> (try simp only [G]) <;> (try ring)

private lemma abs_quad_le' (Q : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    |a ⬝ᵥ (Q *ᵥ a)| ≤ (∑ i, ∑ j, |Q i j|) * ‖a‖ ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1 : |a i| ≤ ‖a‖ := by have := norm_le_pi_norm a i; rwa [Real.norm_eq_abs] at this
  have h2 : |a j| ≤ ‖a‖ := by have := norm_le_pi_norm a j; rwa [Real.norm_eq_abs] at this
  rw [abs_mul, abs_mul]
  calc |a i| * (|Q i j| * |a j|) ≤ ‖a‖ * (|Q i j| * ‖a‖) := by gcongr
    _ = |Q i j| * ‖a‖ ^ 2 := by ring

private lemma isHermitian_re_of_symm {X : Matrix (Fin r) (Fin r) ℂ} (hS : X.IsSymm) :
    (X.map Complex.re).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, star_trivial]
  rw [← hS.apply i j]

private lemma isHermitian_im_of_symm {X : Matrix (Fin r) (Fin r) ℂ} (hS : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, star_trivial]
  rw [← hS.apply i j]

private lemma herm_add_smul {X Y : Matrix (Fin r) (Fin r) ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (t : ℝ) : (X + t • Y).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have h1 := hX.apply i j
  have h2 := hY.apply i j
  simp only [star_trivial] at h1 h2 ⊢
  simp [h1, h2]

/-- An identity principle on a vertical strip: agreement on a real interval around `0`. -/
private lemma strip_identity {f g : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f {s | |s.re| < δ}) (hg : DifferentiableOn ℂ g {s | |s.re| < δ})
    (hfg : ∀ t : ℝ, |t| < δ → f t = g t) : EqOn f g {s | |s.re| < δ} := by
  have hU : IsOpen {s : ℂ | |s.re| < δ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hconv : Convex ℝ {s : ℂ | |s.re| < δ} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
    calc |a * x.re + b * y.re| ≤ a * |x.re| + b * |y.re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * δ + b * δ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [abs_nonneg y.re]
          · subst ha'; simp at hab; subst hab; simpa using hy
      _ = δ := by rw [← add_mul, hab, one_mul]
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    hconv.isPreconnected (show (0 : ℂ) ∈ {s : ℂ | |s.re| < δ} by simpa using hδ) ?_
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hV
  set t : ℝ := min ε δ / 2
  have ht : 0 < t := by positivity
  refine ⟨(t : ℂ), hball ⟨?_, ?_⟩, hfg t ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    simp only [t]; linarith [min_le_left ε δ]
  · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]; exact ht.ne'
  · rw [abs_of_pos ht]; simp only [t]; linarith [min_le_right ε δ]

/-! ## Row 4.4.3 (`p3:lem:gaussFTcx`) -/

/-- **Lemma 4.4.3** (`p3:lem:gaussFTcx`). Let `Ω` be the set of complex symmetric `r × r`
matrices `M` with `Re M` positive definite. Then `det M ≠ 0` on `Ω`, `Ω` is convex, and there
is a unique continuous `(det M)^{-1/2}` on `Ω` with square `1 / det M` and value `1` at `M = I`;
it equals `(det P)^{-1/2} > 0` at real positive definite `P`. For `M ∈ Ω`, `ξ ∈ ℝ^r`,
`∫_{ℝ^r} e^{-π aᵀMa + 2πi aᵀξ} da = (det M)^{-1/2} e^{-π ξᵀM⁻¹ξ}`. -/
theorem gaussian_fourier_complex_matrix :
    let Ω : Set (Matrix (Fin r) (Fin r) ℂ) := {M | M.IsSymm ∧ (M.map Complex.re).PosDef}
    (∀ M ∈ Ω, M.det ≠ 0) ∧ Convex ℝ Ω ∧
    ∃ f : Matrix (Fin r) (Fin r) ℂ → ℂ,
      ContinuousOn f Ω ∧ (∀ M ∈ Ω, f M ^ 2 = (M.det)⁻¹) ∧ f 1 = 1 ∧
      (∀ g : Matrix (Fin r) (Fin r) ℂ → ℂ, ContinuousOn g Ω → (∀ M ∈ Ω, g M ^ 2 = (M.det)⁻¹) →
        g 1 = 1 → ∀ M ∈ Ω, g M = f M) ∧
      (∀ P : Matrix (Fin r) (Fin r) ℝ, P.PosDef →
        f (P.map (fun t : ℝ ↦ (t : ℂ))) = ((Real.sqrt P.det)⁻¹ : ℝ)) ∧
      ∀ M ∈ Ω, ∀ ξ : Fin r → ℝ,
        ∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a)) + 2 * π * I * (toC a ⬝ᵥ toC ξ)) =
          f M * cexp (-π * (toC ξ ⬝ᵥ (M⁻¹ *ᵥ toC ξ))) := by
  intro Ω
  set ofR : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℂ := fun X ↦ X.map (fun t : ℝ ↦ (t : ℂ))
  set fM : Matrix (Fin r) (Fin r) ℂ → ℂ := fun M ↦ ∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a)))
  have htoC0 : toC (0 : Fin r → ℝ) = 0 := by funext i; simp [toC]
  have hdet : ∀ M ∈ Ω, M.det ≠ 0 := fun M hM ↦ det_ne_zero_of_re_posDef hM.1 hM.2
  -- the real case
  have hreal0 : ∀ P : Matrix (Fin r) (Fin r) ℝ, P.PosDef →
      fM (ofR P) = (((Real.sqrt P.det)⁻¹ : ℝ) : ℂ) := by
    intro P hP
    have := gauss_real hP 0
    simp only [htoC0, dotProduct_zero, mul_zero, add_zero, zero_dotProduct, Complex.exp_zero,
      mul_one] at this
    exact this
  -- convexity
  have hconv : Convex ℝ Ω := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    have hS : (a • M₁ + b • M₂).IsSymm := (hM₁.1.smul a).add (hM₂.1.smul b)
    refine ⟨hS, PosDef.of_dotProduct_mulVec_pos (isHermitian_re_of_symm hS) fun x hx ↦ ?_⟩
    have hmap : (a • M₁ + b • M₂).map Complex.re = a • M₁.map Complex.re + b • M₂.map Complex.re := by
      ext i j; simp
    rw [hmap, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hM₁.2.dotProduct_mulVec_pos hx
    have h2 := hM₂.2.dotProduct_mulVec_pos hx
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · subst ha'; simp at hab; subst hab; simpa using h2
  -- the strip around `M`
  have hstrip : ∀ M ∈ Ω, ∃ δ > 0, ∀ ξ : Fin r → ℝ,
      (∀ t : ℝ, |t| < δ → (M.map Complex.re + t • M.map Complex.im).PosDef) ∧
      DifferentiableOn ℂ (fun s : ℂ ↦ ∫ a : Fin r → ℝ,
        cexp (-π * (toC a ⬝ᵥ ((ofR (M.map Complex.re) + s • ofR (M.map Complex.im)) *ᵥ toC a)) +
          2 * π * I * (toC a ⬝ᵥ toC ξ))) {s | |s.re| < δ} ∧
      ∀ s : ℂ, |s.re| < δ → ofR (M.map Complex.re) + s • ofR (M.map Complex.im) ∈ Ω := by
    intro M hM
    set P := M.map Complex.re
    set Q := M.map Complex.im
    obtain ⟨κ, hκ, hco⟩ := coercive_of_posDef hM.2
    set K := ∑ i, ∑ j, |Q i j|
    have hK0 : 0 ≤ K := by positivity
    set δ := κ / (2 * (K + 1))
    have hδ : 0 < δ := by positivity
    have hδK : δ * K ≤ κ / 2 := by
      simp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have hpos : ∀ t : ℝ, |t| < δ → ∀ x : Fin r → ℝ, κ / 2 * ‖x‖ ^ 2 ≤ x ⬝ᵥ ((P + t • Q) *ᵥ x) := by
      intro t ht x
      rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := hco x
      have h2 := abs_quad_le' Q x
      have h3 : |t * (x ⬝ᵥ (Q *ᵥ x))| ≤ κ / 2 * ‖x‖ ^ 2 := by
        rw [abs_mul]
        calc |t| * |x ⬝ᵥ (Q *ᵥ x)| ≤ δ * (K * ‖x‖ ^ 2) :=
              mul_le_mul ht.le h2 (abs_nonneg _) hδ.le
          _ = δ * K * ‖x‖ ^ 2 := by ring
          _ ≤ κ / 2 * ‖x‖ ^ 2 := by gcongr
      have := neg_abs_le (t * (x ⬝ᵥ (Q *ᵥ x)))
      nlinarith [sq_nonneg ‖x‖]
    have hHQ := isHermitian_im_of_symm hM.1
    refine ⟨δ, hδ, fun ξ ↦ ⟨fun t ht ↦ ?_, holo_gauss hκ hco (abs_quad_le' Q) hK0 hδ hδK ξ,
      fun s hs ↦ ?_⟩⟩
    · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
      · exact herm_add_smul hM.2.1 hHQ t
      · have := hpos t ht x
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        have := mul_pos (half_pos hκ) (pow_pos hx' 2)
        simp only [star_trivial]; linarith
    · refine ⟨?_, ?_⟩
      · refine Matrix.IsSymm.add ?_ (Matrix.IsSymm.smul ?_ s)
        · ext i j; simp only [ofR, Matrix.transpose_apply, Matrix.map_apply, P]
          rw [← hM.1.apply i j]
        · ext i j; simp only [ofR, Matrix.transpose_apply, Matrix.map_apply, Q]
          rw [← hM.1.apply i j]
      · have hmap : (ofR P + s • ofR Q).map Complex.re = P + s.re • Q := by
          ext i j; simp [ofR, P, Q]
        rw [hmap]
        refine PosDef.of_dotProduct_mulVec_pos (herm_add_smul hM.2.1 hHQ _) fun x hx ↦ ?_
        have := hpos s.re hs x
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        have := mul_pos (half_pos hκ) (pow_pos hx' 2)
        simp only [star_trivial]; linarith
  -- `ofR P + I • ofR Q = M` and real slices
  have hdecomp : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      ofR (M.map Complex.re) + I • ofR (M.map Complex.im) = M := by
    intro M; ext i j
    apply Complex.ext <;> simp [ofR]
  have hslice : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (t : ℝ),
      ofR (M.map Complex.re) + (t : ℂ) • ofR (M.map Complex.im) =
        ofR (M.map Complex.re + t • M.map Complex.im) := by
    intro M t; ext i j; simp [ofR]
  have hdetR : ∀ X : Matrix (Fin r) (Fin r) ℝ, (ofR X).det = ((X.det : ℝ) : ℂ) :=
    fun X ↦ (RingHom.map_det Complex.ofRealHom X).symm
  -- the integral at `ξ = 0` along the strip is `fM`
  have hL0 : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (s : ℂ),
      (∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ ((ofR (M.map Complex.re) + s • ofR (M.map Complex.im)) *ᵥ
        toC a)) + 2 * π * I * (toC a ⬝ᵥ toC 0))) =
      fM (ofR (M.map Complex.re) + s • ofR (M.map Complex.im)) := by
    intro M s
    simp only [htoC0, dotProduct_zero, mul_zero, add_zero, fM]
  -- `fM² det = 1`
  have hsq : ∀ M ∈ Ω, fM M ^ 2 = (M.det)⁻¹ := by
    intro M hM
    obtain ⟨δ, hδ, hdat⟩ := hstrip M hM
    obtain ⟨hPD, hhol, hmem⟩ := hdat 0
    set Φ : ℂ → ℂ := fun s ↦ (∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ
      ((ofR (M.map Complex.re) + s • ofR (M.map Complex.im)) *ᵥ toC a)) +
        2 * π * I * (toC a ⬝ᵥ toC 0))) ^ 2 *
      (ofR (M.map Complex.re) + s • ofR (M.map Complex.im)).det
    have hΦ : DifferentiableOn ℂ Φ {s | |s.re| < δ} := by
      refine (hhol.pow 2).mul ?_
      refine (differentiable_det_comp fun i j ↦ ?_).differentiableOn
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hEq := strip_identity hδ hΦ (differentiableOn_const 1) fun t ht ↦ by
      simp only [Φ]
      rw [hL0, hslice, hreal0 _ (hPD t ht), hdetR]
      have hd := (hPD t ht).det_pos
      have hq : Real.sqrt (M.map Complex.re + t • M.map Complex.im).det ≠ 0 :=
        (Real.sqrt_pos.2 hd).ne'
      have hd' : (((M.map Complex.re + t • M.map Complex.im).det : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hd.ne'
      push_cast
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hd.le]
      field_simp
    have hI := hEq (show I ∈ {s : ℂ | |s.re| < δ} by simpa using hδ)
    simp only [Φ] at hI
    rw [hL0, hdecomp] at hI
    exact eq_inv_of_mul_eq_one_left hI
  -- continuity
  have hcont : ContinuousOn fM Ω := by
    intro M₀ hM₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨κ, hκ, hco⟩ := coercive_of_posDef hM₀.2
    set η := κ / (2 * ((r : ℝ) * r + 1))
    have hη : 0 < η := by positivity
    have hnear : ∀ᶠ M in 𝓝 M₀, ∀ i j, ‖M i j - M₀ i j‖ < η := by
      refine Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ ?_
      have hc : Continuous fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j :=
        (continuous_apply j).comp (continuous_apply i)
      have := (hc.tendsto M₀).eventually (Metric.ball_mem_nhds (M₀ i j) hη)
      filter_upwards [this] with M hM
      rw [← dist_eq_norm]; exact hM
    have hbound : ∀ᶠ M in 𝓝 M₀, ∀ a : Fin r → ℝ,
        ‖cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a)))‖ ≤ Real.exp (-(π * (κ / 2)) * ‖a‖ ^ 2) := by
      filter_upwards [hnear] with M hM a
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hre : (-π * (toC a ⬝ᵥ (M *ᵥ toC a))).re = -π * (a ⬝ᵥ ((M.map Complex.re) *ᵥ a)) := by
        rw [← re_quadC]; simp
      rw [hre]
      set E := M.map Complex.re - M₀.map Complex.re
      have hE : ∑ i, ∑ j, |E i j| ≤ (r : ℝ) * r * η := by
        calc ∑ i, ∑ j, |E i j| ≤ ∑ _i : Fin r, ∑ _j : Fin r, η :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                simp only [E, Matrix.sub_apply, Matrix.map_apply, ← Complex.sub_re]
                exact (abs_re_le_norm _).trans (hM i j).le
          _ = (r : ℝ) * r * η := by simp; ring
      have h1 := abs_quad_le' E a
      have h2 : a ⬝ᵥ ((M.map Complex.re) *ᵥ a) = a ⬝ᵥ ((M₀.map Complex.re) *ᵥ a) + a ⬝ᵥ (E *ᵥ a) := by
        simp only [E, sub_mulVec, dotProduct_sub]; ring
      have h3 := hco a
      have h4 : (r : ℝ) * r * η ≤ κ / 2 := by
        simp only [η]; rw [mul_div_assoc']; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have h5 := neg_abs_le (a ⬝ᵥ (E *ᵥ a))
      have h6 : (∑ i, ∑ j, |E i j|) * ‖a‖ ^ 2 ≤ κ / 2 * ‖a‖ ^ 2 := by gcongr; linarith
      nlinarith [Real.pi_pos, sq_nonneg ‖a‖]
    have hcontF : ∀ a : Fin r → ℝ, Continuous fun M : Matrix (Fin r) (Fin r) ℂ ↦
        cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a))) := fun a ↦
      (continuous_const.mul (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))).cexp
    haveI : FirstCountableTopology (Matrix (Fin r) (Fin r) ℂ) :=
      inferInstanceAs (FirstCountableTopology (Fin r → Fin r → ℂ))
    refine continuousAt_of_dominated (bound := fun a ↦ Real.exp (-(π * (κ / 2)) * ‖a‖ ^ 2)) ?_ ?_
      (integrable_exp_neg_sq_norm (by positivity)) (Eventually.of_forall fun a ↦ (hcontF a).continuousAt)
    · refine Eventually.of_forall fun M ↦ ?_
      have : Continuous fun a : Fin r → ℝ ↦ cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a))) := by
        have hc1 : Continuous fun x : Fin r → ℝ ↦ toC x :=
          continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
        exact (continuous_const.mul (hc1.dotProduct (continuous_const.matrix_mulVec hc1))).cexp
      exact this.aestronglyMeasurable
    · filter_upwards [hbound] with M hM using Eventually.of_forall (hM ·)
  -- `fM 1 = 1`
  have h1 : fM 1 = 1 := by
    have := hreal0 1 Matrix.PosDef.one
    rw [show ofR 1 = 1 from Matrix.map_one _ (by simp) (by simp), det_one, Real.sqrt_one,
      inv_one, Complex.ofReal_one] at this
    exact this
  have h1Ω : (1 : Matrix (Fin r) (Fin r) ℂ) ∈ Ω := by
    refine ⟨Matrix.isSymm_one, ?_⟩
    rw [show (1 : Matrix (Fin r) (Fin r) ℂ).map Complex.re = 1 from
      Matrix.map_one _ (by simp) (by simp)]
    exact Matrix.PosDef.one
  refine ⟨hdet, hconv, fM, hcont, hsq, h1, ?_, hreal0, ?_⟩
  · -- uniqueness
    intro g hg hg2 hg1 M hM
    have hf0 : ∀ M ∈ Ω, fM M ≠ 0 := fun M hM h ↦ by
      have := hsq M hM; rw [h, zero_pow two_ne_zero] at this
      exact inv_ne_zero (hdet M hM) this.symm
    have hmaps : MapsTo (fun M ↦ g M / fM M) Ω ({1, -1} : Set ℂ) := by
      intro M hM
      have h2 : (g M / fM M) ^ 2 = 1 := by
        rw [div_pow, hg2 M hM, hsq M hM, div_self (inv_ne_zero (hdet M hM))]
      have h3 : (g M / fM M - 1) * (g M / fM M + 1) = 0 := by linear_combination h2
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases mul_eq_zero.1 h3 with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hdisc : IsDiscrete ({1, -1} : Set ℂ) :=
      isDiscrete_iff_discreteTopology.2 Finite.instDiscreteTopology
    have hconst := hconv.isPreconnected.constant_of_mapsTo hdisc (hg.div hcont hf0) hmaps hM h1Ω
    simp only [Pi.div_apply] at hconst
    rw [hg1, h1, div_one] at hconst
    exact (div_eq_one_iff_eq (hf0 M hM)).1 hconst
  · -- the Gaussian formula
    intro M hM ξ
    obtain ⟨δ, hδ, hdat⟩ := hstrip M hM
    obtain ⟨hPD, hholξ, hmem⟩ := hdat ξ
    obtain ⟨-, hhol0, -⟩ := hdat 0
    set R : ℂ → ℂ := fun s ↦ (∫ a : Fin r → ℝ, cexp (-π * (toC a ⬝ᵥ
      ((ofR (M.map Complex.re) + s • ofR (M.map Complex.im)) *ᵥ toC a)) +
        2 * π * I * (toC a ⬝ᵥ toC 0))) *
      cexp (-π * (toC ξ ⬝ᵥ ((ofR (M.map Complex.re) + s • ofR (M.map Complex.im))⁻¹ *ᵥ toC ξ)))
    have hR : DifferentiableOn ℂ R {s | |s.re| < δ} := by
      refine hhol0.mul fun s hs ↦ ?_
      refine (DifferentiableAt.cexp ((differentiableAt_const _).mul
        (differentiableAt_quad_inv _ _ (toC ξ) (hdet _ (hmem s hs))))).differentiableWithinAt
    have hEq := strip_identity hδ hholξ hR fun t ht ↦ by
      simp only [R]
      rw [hL0, hslice, gauss_real (hPD t ht) ξ, hreal0 _ (hPD t ht)]
    have hI := hEq (show I ∈ {s : ℂ | |s.re| < δ} by simpa using hδ)
    simp only [R] at hI
    rw [hL0, hdecomp] at hI
    exact hI

/-- The Gaussian bound gives a summable bound on `f(x + n)` locally uniformly in `x`. -/
private lemma gauss_shift_bound {f : (Fin r → ℝ) → ℂ} {C ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x, ‖f x‖ ≤ C * Real.exp (-ε * ‖x‖ ^ 2)) {R : ℝ} {x : Fin r → ℝ} (hx : ‖x‖ ≤ R)
    (n : Fin r → ℝ) :
    ‖f (x + n)‖ ≤ C * Real.exp (ε + ε * R) * Real.exp (-ε * ‖n‖) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hbound 0); simpa using this
  refine (hbound _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h1 : ‖n‖ ≤ ‖x + n‖ + R := by
    calc ‖n‖ = ‖(x + n) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + n‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖x + n‖ + R := by gcongr
  have h2 : ‖x + n‖ - 1 ≤ ‖x + n‖ ^ 2 := by nlinarith [sq_nonneg (‖x + n‖ - 1)]
  nlinarith

/-- The `ℤ^r`-periodisation `G(x) = ∑_n f(x + n)` is continuous. -/
private lemma continuous_periodise {f : (Fin r → ℝ) → ℂ} (hf : Continuous f) {C ε : ℝ}
    (hε : 0 < ε) (hbound : ∀ x, ‖f x‖ ≤ C * Real.exp (-ε * ‖x‖ ^ 2)) :
    Continuous fun x ↦ ∑' n : Fin r → ℤ, f (x + fun i ↦ (n i : ℝ)) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set R := ‖x₀‖ + 1
  have hball : ContinuousOn (fun x ↦ ∑' n : Fin r → ℤ, f (x + fun i ↦ (n i : ℝ)))
      (Metric.closedBall x₀ 1) := by
    refine continuousOn_tsum (fun n ↦ (hf.comp (continuous_id.add continuous_const)).continuousOn)
      ((summable_exp_neg_norm hε).mul_left (C * Real.exp (ε + ε * R))) fun n x hx ↦ ?_
    have hx' : ‖x‖ ≤ R := by
      have := Metric.mem_closedBall.1 hx
      rw [dist_eq_norm] at this
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ R := by simp only [R]; linarith
    have := gauss_shift_bound hε hbound hx' (fun i ↦ (n i : ℝ))
    rwa [mul_assoc] at this ⊢
  exact hball.continuousAt (Metric.closedBall_mem_nhds x₀ one_pos)

/-- The projection `ℝ^r → (ℝ/ℤ)^r`. -/
private noncomputable def torusProj (x : Fin r → ℝ) : UnitAddTorus (Fin r) :=
  fun i ↦ (x i : AddCircle (1 : ℝ))

private lemma isQuotientMap_torusProj : IsQuotientMap (torusProj (r := r)) :=
  (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

private lemma torusProj_eq_iff {x y : Fin r → ℝ} :
    torusProj x = torusProj y → ∃ m : Fin r → ℤ, y = x + fun i ↦ (m i : ℝ) := by
  intro h
  have hi : ∀ i, ∃ k : ℤ, y i = x i + k := by
    intro i
    have h1 : ((x i : ℝ) : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := congrFun h i
    have h2 := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 h1
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose m hm using hi
  exact ⟨m, funext fun i ↦ hm i⟩

private lemma mFourier_torusProj (m : Fin r → ℤ) (x : Fin r → ℝ) :
    UnitAddTorus.mFourier m (torusProj x) =
      cexp (2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [dotProduct]; push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The translated unit boxes `n + (0,1]^r`. -/
private def unitBox (n : Fin r → ℤ) : Set (Fin r → ℝ) := {y | ∀ i, y i ∈ Ioc (n i : ℝ) (n i + 1)}

private lemma measurableSet_unitBox (n : Fin r → ℤ) : MeasurableSet (unitBox n) :=
  MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc

private lemma unitBox_disjoint : Pairwise (Function.onFun Disjoint (unitBox (r := r))) := by
  intro n m hnm
  refine Set.disjoint_left.2 fun y hn hm ↦ hnm (funext fun i ↦ ?_)
  have h1 := hn i
  have h2 := hm i
  have e1 : n i = ⌈y i⌉ - 1 := by
    have := Int.ceil_eq_iff.2 (show ((n i + 1 : ℤ) : ℝ) - 1 < y i ∧ y i ≤ ((n i + 1 : ℤ) : ℝ) by
      push_cast; exact ⟨by linarith [h1.1], h1.2⟩)
    omega
  have e2 : m i = ⌈y i⌉ - 1 := by
    have := Int.ceil_eq_iff.2 (show ((m i + 1 : ℤ) : ℝ) - 1 < y i ∧ y i ≤ ((m i + 1 : ℤ) : ℝ) by
      push_cast; exact ⟨by linarith [h2.1], h2.2⟩)
    omega
  rw [e1, e2]

private lemma iUnion_unitBox : (⋃ n : Fin r → ℤ, unitBox n) = univ := by
  refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨fun i ↦ ⌈y i⌉ - 1, fun i ↦ ?_⟩
  push_cast
  exact ⟨by linarith [Int.ceil_lt_add_one (y i)], by linarith [Int.le_ceil (y i)]⟩

private lemma volume_unitBox (n : Fin r → ℤ) : volume (unitBox n) = 1 := by
  rw [show unitBox n = Set.pi univ fun i ↦ Ioc (n i : ℝ) (n i + 1) by ext; simp [unitBox],
    Real.volume_pi_Ioc]
  simp

private lemma setIntegral_unitBox {g : (Fin r → ℝ) → ℂ} (n : Fin r → ℤ) :
    ∫ y in unitBox n, g y = ∫ x in unitBox 0, g (x + fun i ↦ (n i : ℝ)) := by
  have hmp := measurePreserving_add_right (volume : Measure (Fin r → ℝ)) (fun i ↦ (n i : ℝ))
  have hpre : (fun x ↦ x + fun i ↦ (n i : ℝ)) ⁻¹' unitBox n = unitBox 0 := by
    ext x
    simp only [unitBox, mem_preimage, mem_setOf_eq, Pi.add_apply, mem_Ioc, Pi.zero_apply,
      Int.cast_zero, zero_add]
    exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _)]

/-- `∫_{ℝ^r} g = ∑_n ∫_{(0,1]^r} g(x + n)` for continuous `g` with summable box bounds. -/
private lemma integral_eq_tsum_unitBox {g : (Fin r → ℝ) → ℂ} (hg : Continuous g)
    {u : (Fin r → ℤ) → ℝ} (hu : Summable u) (hb : ∀ n, ∀ y ∈ unitBox n, ‖g y‖ ≤ u n) :
    ∫ y, g y = ∑' n : Fin r → ℤ, ∫ x in unitBox 0, g (x + fun i ↦ (n i : ℝ)) := by
  have hint : ∀ n, IntegrableOn g (unitBox n) :=
    fun n ↦ Measure.integrableOn_of_bounded (by rw [volume_unitBox]; simp)
      hg.aestronglyMeasurable ((ae_restrict_iff' (measurableSet_unitBox n)).2
        (Eventually.of_forall (hb n)))
  have hnorm : Summable fun n ↦ ∫ y in unitBox n, ‖g y‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ setIntegral_nonneg (measurableSet_unitBox n)
      fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_) hu
    calc ∫ y in unitBox n, ‖g y‖ ≤ ∫ _ in unitBox n, u n :=
          setIntegral_mono_on (hint n).norm (by
            exact integrableOn_const (by rw [volume_unitBox]; simp) enorm_ne_top)
            (measurableSet_unitBox n) (hb n)
      _ = u n := by
          rw [setIntegral_const, Measure.real, volume_unitBox]; simp
  have hall : IntegrableOn g (⋃ n, unitBox n) :=
    integrableOn_iUnion_of_summable_integral_norm hint hnorm
  have hs := hasSum_integral_iUnion measurableSet_unitBox unitBox_disjoint hall
  rw [iUnion_unitBox, Measure.restrict_univ] at hs
  rw [← hs.tsum_eq]
  exact tsum_congr fun n ↦ setIntegral_unitBox n

private lemma norm_le_one_of_mem_unitBox {x : Fin r → ℝ} (hx : x ∈ unitBox 0) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have := hx i
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc] at this
  rw [Real.norm_eq_abs, abs_of_pos this.1]; exact this.2

/-! ## Row 4.4.4 (`p3:lem:poissonr`) -/

/-- **Lemma 4.4.4** (`p3:lem:poissonr`). Let `f : ℝ^r → ℂ` be continuous with
`|f(x)| ≤ C e^{-ε‖x‖²}` (`ε > 0`) and `f̂(m) = ∫ f(x) e^{-2πi⟨m, x⟩} dx` with
`∑_{m ∈ ℤ^r} |f̂(m)| < ∞`. Then `∑_{n ∈ ℤ^r} f(a + n) = ∑_{m ∈ ℤ^r} f̂(m) e^{2πi⟨m, a⟩}` for
every `a ∈ ℝ^r`. -/
theorem poisson_summation_rdim {f : (Fin r → ℝ) → ℂ} (hf : Continuous f) {C ε : ℝ}
    (hε : 0 < ε) (hbound : ∀ x, ‖f x‖ ≤ C * Real.exp (-ε * ‖x‖ ^ 2))
    (hsum : Summable (fun m : Fin r → ℤ ↦
      ‖∫ x : Fin r → ℝ, f x * cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ))‖))
    (a : Fin r → ℝ) :
    ∑' n : Fin r → ℤ, f (a + fun i ↦ (n i : ℝ)) =
      ∑' m : Fin r → ℤ,
        (∫ x : Fin r → ℝ, f x * cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ))) *
          cexp (2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ a : ℝ) : ℂ)) := by
  set G : (Fin r → ℝ) → ℂ := fun x ↦ ∑' n : Fin r → ℤ, f (x + fun i ↦ (n i : ℝ))
  have hG : Continuous G := continuous_periodise hf hε hbound
  have hper : ∀ x (m : Fin r → ℤ), G (x + fun i ↦ (m i : ℝ)) = G x := by
    intro x m
    simp only [G]
    rw [← (Equiv.subRight m).tsum_eq]
    refine tsum_congr fun n ↦ congrArg f ?_
    funext i; simp
  have hfac : Function.FactorsThrough G torusProj := by
    intro x y h
    obtain ⟨m, rfl⟩ := torusProj_eq_iff h
    exact (hper x m).symm
  set TP : C(Fin r → ℝ, UnitAddTorus (Fin r)) := ⟨torusProj, isQuotientMap_torusProj.continuous⟩
  have hTP : IsQuotientMap TP := isQuotientMap_torusProj
  set F := hTP.lift ⟨G, hG⟩ hfac
  have hF : ∀ x, F (torusProj x) = G x := fun x ↦
    DFunLike.congr_fun (IsQuotientMap.lift_comp hTP ⟨G, hG⟩ hfac) x
  -- the bound on the unit box
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (hbound 0); simpa using this
  set K := C * Real.exp (ε + ε * 1)
  have hboxb : ∀ n : Fin r → ℤ, ∀ x ∈ unitBox 0, ‖f (x + fun i ↦ (n i : ℝ))‖ ≤
      K * Real.exp (-ε * ‖fun i ↦ (n i : ℝ)‖) := fun n x hx ↦
    gauss_shift_bound hε hbound (norm_le_one_of_mem_unitBox hx) _
  have hsumK := (summable_exp_neg_norm (r := r) hε).mul_left K
  -- the Fourier coefficients
  have hcoef : ∀ m : Fin r → ℤ, UnitAddTorus.mFourierCoeff F m =
      ∫ x : Fin r → ℝ, f x * cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ)) := by
    intro m
    set e : (Fin r → ℝ) → ℂ := fun x ↦ cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ))
    have he : ∀ x (n : Fin r → ℤ), e (x + fun i ↦ (n i : ℝ)) = e x := by
      intro x n
      simp only [e]
      rw [dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]
      have : ((fun i ↦ (m i : ℝ)) ⬝ᵥ fun i ↦ (n i : ℝ)) = ((∑ i, m i * n i : ℤ) : ℝ) := by
        simp [dotProduct]
      rw [this, show -2 * π * I * (((∑ i, m i * n i : ℤ) : ℝ) : ℂ) =
        (-(∑ i, m i * n i) : ℤ) * (2 * π * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hset : {x : Fin r → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin r → ℝ) i) ((0 : Fin r → ℝ) i + 1)} =
        unitBox 0 := by ext x; simp [unitBox]
    rw [UnitAddTorus.mFourierCoeff_eq_integral F m 0, hset]
    have h1 : ∀ x : Fin r → ℝ, UnitAddTorus.mFourier (-m) (fun i ↦ (x i : AddCircle (1 : ℝ))) •
        F (fun i ↦ (x i : AddCircle (1 : ℝ))) =
        ∑' n : Fin r → ℤ, e x * f (x + fun i ↦ (n i : ℝ)) := by
      intro x
      change UnitAddTorus.mFourier (-m) (torusProj x) • F (torusProj x) = _
      rw [hF, mFourier_torusProj, smul_eq_mul, tsum_mul_left]
      congr 2
      simp only [Pi.neg_apply, Int.cast_neg, e, dotProduct]
      push_cast
      simp only [Finset.sum_neg_distrib, neg_mul]; ring
    simp_rw [h1]
    -- swap sum and integral
    have hint : ∀ n : Fin r → ℤ, Integrable (fun x ↦ e x * f (x + fun i ↦ (n i : ℝ)))
        (volume.restrict (unitBox 0)) := by
      intro n
      refine Measure.integrableOn_of_bounded (M := K * Real.exp (-ε * ‖fun i ↦ (n i : ℝ)‖))
        (by rw [volume_unitBox]; simp) ?_ ?_
      · exact ((by fun_prop : Continuous e).mul
          (hf.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      · refine (ae_restrict_iff' (measurableSet_unitBox 0)).2 (Eventually.of_forall fun x hx ↦ ?_)
        rw [norm_mul, show ‖e x‖ = 1 by simp only [e]; rw [Complex.norm_exp]; simp, one_mul]
        exact hboxb n x hx
    have hnorm : Summable fun n : Fin r → ℤ ↦ ∫ x in unitBox 0, ‖e x * f (x + fun i ↦ (n i : ℝ))‖ := by
      refine Summable.of_nonneg_of_le (fun n ↦ setIntegral_nonneg (measurableSet_unitBox 0)
        fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_) hsumK
      calc ∫ x in unitBox 0, ‖e x * f (x + fun i ↦ (n i : ℝ))‖
          ≤ ∫ _ in unitBox 0, K * Real.exp (-ε * ‖fun i ↦ (n i : ℝ)‖) :=
            setIntegral_mono_on (hint n).norm
              (integrableOn_const (by rw [volume_unitBox]; simp) enorm_ne_top)
              (measurableSet_unitBox 0) fun x hx ↦ by
                rw [norm_mul, show ‖e x‖ = 1 by simp only [e]; rw [Complex.norm_exp]; simp, one_mul]
                exact hboxb n x hx
        _ = K * Real.exp (-ε * ‖fun i ↦ (n i : ℝ)‖) := by
            rw [setIntegral_const, Measure.real, volume_unitBox]; simp
    rw [← integral_tsum_of_summable_integral_norm hint hnorm]
    -- tile `ℝ^r`
    have hcont : Continuous fun y ↦ f y * e y := hf.mul (by fun_prop)
    rw [integral_eq_tsum_unitBox hcont hsumK (fun n y hy ↦ ?_)]
    · refine tsum_congr fun n ↦ setIntegral_congr_fun (measurableSet_unitBox 0) fun x _ ↦ ?_
      rw [he, mul_comm]
    · -- `y = (y - n) + n` with `y - n` in the unit box
      have hx : y - (fun i ↦ (n i : ℝ)) ∈ unitBox 0 := by
        intro i
        have := hy i
        simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc]
        constructor <;> linarith [this.1, this.2]
      have := hboxb n _ hx
      rw [sub_add_cancel] at this
      rw [norm_mul, show ‖e y‖ = 1 by simp only [e]; rw [Complex.norm_exp]; simp, mul_one]
      exact this
  -- conclusion
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [show UnitAddTorus.mFourierCoeff F = _ from funext hcoef]; exact hsum.of_norm
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (torusProj a)
  rw [hF] at hh
  show G a = _
  rw [← hh.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hcoef, mFourier_torusProj, smul_eq_mul]

/-! ### copies (private in Props; drop on integration) -/

/-- `v ↦ B(c, v)` as a continuous linear map. -/
private noncomputable def BcL (F : IndefForm r) (c : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ F.B c v
      map_add' := fun x y ↦ by simp [IndefForm.B, bilinForm, mulVec_add, dotProduct_add]
      map_smul' := fun t x ↦ by simp [IndefForm.B, bilinForm, mulVec_smul, dotProduct_smul] }

private lemma BcL_apply (F : IndefForm r) (c v : Fin r → ℝ) : BcL F c v = F.B c v := rfl

/-- The derivative of `ρ_c(·; τ)` for `Q(c) < 0`. -/
private lemma hasFDerivAt_weightSingle (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0)
    (τ : ℂ) (a : Fin r → ℝ) :
    HasFDerivAt (fun a ↦ indefWeightSingle F.A c a τ)
      ((2 * cexp (-π * (((F.B c a / Real.sqrt (-F.Q c) * Real.sqrt τ.im : ℝ) : ℂ)) ^ 2) *
        ((Real.sqrt τ.im / Real.sqrt (-F.Q c) : ℝ) : ℂ)) • (ofRealCLM.comp (BcL F c))) a := by
  have hc' : quadForm F.A c < 0 := hc
  set k : ℝ := Real.sqrt τ.im / Real.sqrt (-F.Q c)
  have he : (fun a ↦ indefWeightSingle F.A c a τ) =
      fun a ↦ MockTheta.LerchSums.errE (((BcL F c a * k : ℝ) : ℂ)) := by
    funext a
    simp only [indefWeightSingle, hc', ↓reduceIte, BcL_apply, k]
    congr 2
    change bilinForm F.A c a / Real.sqrt (-quadForm F.A c) * Real.sqrt τ.im =
      bilinForm F.A c a * (Real.sqrt τ.im / Real.sqrt (-quadForm F.A c))
    ring
  rw [he]
  have h1 : HasFDerivAt (fun a ↦ (((BcL F c a * k : ℝ) : ℂ)))
      ((k : ℂ) • ofRealCLM.comp (BcL F c)) a := by
    have := ((ofRealCLM.comp (BcL F c)).hasFDerivAt (x := a)).const_mul (k : ℂ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply]; push_cast; ring
  have hE : HasDerivAt MockTheta.LerchSums.errE (2 * cexp (-π * (((BcL F c a * k : ℝ) : ℂ)) ^ 2))
      (((BcL F c a * k : ℝ) : ℂ)) := by
    rw [← MockTheta.LerchSums.deriv_errE]
    exact (MockTheta.LerchSums.errE_differentiable _).hasDerivAt
  have h2 := (hE.hasFDerivAt.restrictScalars ℝ).comp a h1
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smul_apply, ofRealCLM_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply, BcL_apply, k]
  have e : F.B c a * (Real.sqrt τ.im / Real.sqrt (-F.Q c)) =
      F.B c a / Real.sqrt (-F.Q c) * Real.sqrt τ.im := by ring
  rw [e]; ring

/-- `B(x, y)` on `ℂ^r` restricted to real vectors. -/
private lemma toC_dot_mulVec (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    toC x ⬝ᵥ (A.map (Int.cast : ℤ → ℂ) *ᵥ toC y) = ((bilinForm A x y : ℝ) : ℂ) := by
  simp only [toC, bilinForm, dotProduct, mulVec, Matrix.map_apply]; push_cast; rfl

private lemma toC_dot (x y : Fin r → ℝ) : toC x ⬝ᵥ toC y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp only [toC, dotProduct]; push_cast; rfl

private lemma toC_mulVec (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℝ) :
    A.map (Int.cast : ℤ → ℂ) *ᵥ toC x = toC (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  funext i; simp only [toC, mulVec, dotProduct, Matrix.map_apply]; push_cast; rfl

private lemma toC_smul (t : ℝ) (x : Fin r → ℝ) : toC (t • x) = (t : ℂ) • toC x := by
  funext i; simp [toC]

/-- `(Ac) ⬝ x = B(c, x)`. -/
private lemma mulVec_dot (F : IndefForm r) (c x : Fin r → ℝ) :
    (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c) ⬝ᵥ x = F.B c x := by
  change _ = c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ) *ᵥ x)
  have hs : (F.A.map (Int.cast : ℤ → ℝ))ᵀ = F.A.map (Int.cast : ℤ → ℝ) := by
    rw [← transpose_map, F.isSymm.eq]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

/-- The matrix `M = -iτ A + (y/|Q(c)|) u uᵀ`, `u = Ac`, of the proof of `p3:lem:fourier`. -/
private noncomputable def fourierM (F : IndefForm r) (c : Fin r → ℝ) (τ : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (-I * τ) • F.A.map (Int.cast : ℤ → ℂ) + ((τ.im / -F.Q c : ℝ) : ℂ) •
    (replicateCol (Fin 1) (toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c)) *
      replicateRow (Fin 1) (toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c)))

private lemma colrow_mulVec (u w : Fin r → ℂ) :
    (replicateCol (Fin 1) u * replicateRow (Fin 1) u) *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
    Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fourierM_quad (F : IndefForm r) (c : Fin r → ℝ) (τ : ℂ) (a : Fin r → ℝ) :
    toC a ⬝ᵥ (fourierM F c τ *ᵥ toC a) =
      (-I * τ) * ((2 * F.Q a : ℝ) : ℂ) + ((τ.im / -F.Q c : ℝ) : ℂ) * ((F.B c a : ℝ) : ℂ) ^ 2 := by
  simp only [fourierM, add_mulVec, smul_mulVec, colrow_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, toC_dot_mulVec]
  have h1 : toC a ⬝ᵥ toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c) = ((F.B c a : ℝ) : ℂ) := by
    rw [dotProduct_comm, toC_dot, mulVec_dot]
  have h2 : toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c) ⬝ᵥ toC a = ((F.B c a : ℝ) : ℂ) := by
    rw [toC_dot, mulVec_dot]
  rw [h2, h1, show bilinForm F.A a a = 2 * F.Q a from B_self F a]
  push_cast; ring

private lemma fourierM_symm (F : IndefForm r) (c : Fin r → ℝ) (τ : ℂ) :
    (fourierM F c τ).IsSymm := by
  refine Matrix.IsSymm.add (Matrix.IsSymm.smul ?_ _) (Matrix.IsSymm.smul ?_ _)
  · ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]; rw [F.isSymm.apply i j]
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma fourierM_mem (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im) :
    (fourierM F c τ).IsSymm ∧ ((fourierM F c τ).map Complex.re).PosDef := by
  have hS := fourierM_symm F c τ
  refine ⟨hS, PosDef.of_dotProduct_mulVec_pos (isHermitian_re_of_symm hS) fun x hx ↦ ?_⟩
  rw [star_trivial, ← re_quadC, fourierM_quad]
  have hq : 0 < -F.Q c := by have := hc.1; change F.Q c < 0 at this; linarith
  have hre : ((-I * τ) * ((2 * F.Q x : ℝ) : ℂ) + ((τ.im / -F.Q c : ℝ) : ℂ) *
      ((F.B c x : ℝ) : ℂ) ^ 2).re = 2 * τ.im * (F.Q x - F.B c x ^ 2 / (2 * F.Q c)) := by
    rw [← Complex.ofReal_pow]
    simp only [add_re, mul_re, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
    field_simp
    ring
  rw [hre]
  have := Qc_posdef F hc₀ hc hx
  exact mul_pos (by positivity) this

private lemma detAC_ne (F : IndefForm r) : IsUnit (F.A.map (Int.cast : ℤ → ℂ)).det := by
  rw [show (F.A.map (Int.cast : ℤ → ℂ)).det = ((F.A.det : ℤ) : ℂ) from
    (RingHom.map_det (Int.castRingHom ℂ) F.A).symm]
  exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)

private lemma AC_inv_u (F : IndefForm r) (c : Fin r → ℝ) :
    (F.A.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c) = toC c := by
  rw [← toC_mulVec, mulVec_mulVec, nonsing_inv_mul _ (detAC_ne F), one_mulVec]

private lemma u_dot_c (F : IndefForm r) (c : Fin r → ℝ) :
    toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c) ⬝ᵥ toC c = ((2 * F.Q c : ℝ) : ℂ) := by
  rw [toC_dot, mulVec_dot, B_self]

private lemma fourierM_det (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) {τ : ℂ}
    (hτ : 0 < τ.im) :
    (fourierM F c τ).det = (-I * τ) ^ r * ((F.A.det : ℤ) : ℂ) * ((starRingEnd ℂ) τ / τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hIτ : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0
  set u := toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c)
  set k : ℂ := ((τ.im / -F.Q c : ℝ) : ℂ)
  have hM : fourierM F c τ = (-I * τ) • (F.A.map (Int.cast : ℤ → ℂ) +
      replicateCol (Fin 1) ((k / (-I * τ)) • u) * replicateRow (Fin 1) u) := by
    simp only [fourierM, smul_add, replicateCol_smul, Matrix.smul_mul, smul_smul]
    rw [mul_div_cancel₀ k hIτ]
  have hdl := det_add_replicateCol_mul_replicateRow (ι := Fin 1) (detAC_ne F) ((k / (-I * τ)) • u) u
  rw [hM, det_smul, Fintype.card_fin]
  erw [hdl, Matrix.det_fin_one]
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + replicateRow (Fin 1) u *
      (F.A.map (Int.cast : ℤ → ℂ))⁻¹ * replicateCol (Fin 1) ((k / (-I * τ)) • u)) 0 0 =
      starRingEnd ℂ τ / τ := by
    have e : (replicateRow (Fin 1) u * (F.A.map (Int.cast : ℤ → ℂ))⁻¹ *
        replicateCol (Fin 1) ((k / (-I * τ)) • u)) 0 0 =
        (k / (-I * τ)) * (u ⬝ᵥ ((F.A.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ u)) := by
      rw [Matrix.mul_assoc, ← replicateCol_mulVec]
      simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, mulVec_smul,
        Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.add_apply, Matrix.one_apply_eq, e, AC_inv_u, u_dot_c]
    simp only [k]
    have hq : F.Q c ≠ 0 := hc.ne
    have hn : τ.re * τ.re + τ.im * τ.im ≠ 0 := by
      have := mul_pos hτ hτ; nlinarith [mul_self_nonneg τ.re]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
      field_simp <;> ring
  erw [h1]
  rw [show (F.A.map (Int.cast : ℤ → ℂ)).det = ((F.A.det : ℤ) : ℂ) from
    (RingHom.map_det (Int.castRingHom ℂ) F.A).symm]
  ring

private lemma fourierM_inv_quad (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im) (α : Fin r → ℝ) :
    toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ α) ⬝ᵥ
        ((fourierM F c τ)⁻¹ *ᵥ toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ α)) =
      I / τ * ((2 * F.Q α : ℝ) : ℂ) +
        ((τ.im / (-F.Q c * Complex.normSq τ) : ℝ) : ℂ) * ((F.B c α : ℝ) : ℂ) ^ 2 := by
  have hcQ : F.Q c < 0 := hc.1
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set u := toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ c)
  set X := toC (F.A.map (Int.cast : ℤ → ℝ) *ᵥ α)
  set k : ℂ := ((τ.im / -F.Q c : ℝ) : ℂ)
  set k₂ : ℂ := ((τ.im / (-F.Q c * Complex.normSq τ) : ℝ) : ℂ)
  set β : ℂ := ((F.B c α : ℝ) : ℂ)
  set w : Fin r → ℂ := (I / τ) • toC α + (k₂ * β) • toC c
  have hs : (-I * τ) * (I / τ) = 1 := by
    field_simp; rw [I_sq]; ring
  have hb : (-I * τ) * k₂ + k * (I / τ) + k * k₂ * ((2 * F.Q c : ℝ) : ℂ) = 0 := by
    have hq : F.Q c ≠ 0 := hcQ.ne
    have hn : Complex.normSq τ ≠ 0 := (Complex.normSq_pos.2 hτ0).ne'
    have hn' : τ.re * τ.re + τ.im * τ.im ≠ 0 := by
      have := mul_pos hτ hτ; nlinarith [mul_self_nonneg τ.re]
    simp only [k, k₂]
    apply Complex.ext <;>
      simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> field_simp <;> ring
  have hAw : F.A.map (Int.cast : ℤ → ℂ) *ᵥ w = (I / τ) • X + (k₂ * β) • u := by
    simp only [w, mulVec_add, mulVec_smul, toC_mulVec, X, u]
  have huw : u ⬝ᵥ w = (I / τ) * β + k₂ * β * ((2 * F.Q c : ℝ) : ℂ) := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [u_dot_c, toC_dot, mulVec_dot]
  have hMw : fourierM F c τ *ᵥ w = X := by
    have e : fourierM F c τ = (-I * τ) • F.A.map (Int.cast : ℤ → ℂ) +
        k • (replicateCol (Fin 1) u * replicateRow (Fin 1) u) := rfl
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, colrow_mulVec, hAw, huw]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination X i * hs + (β * u i) * hb
  have hdetM : IsUnit (fourierM F c τ).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_re_posDef (fourierM_mem F hc₀ hc hτ).1
      (fourierM_mem F hc₀ hc hτ).2)
  have hinv : (fourierM F c τ)⁻¹ *ᵥ X = w := by
    rw [← hMw, mulVec_mulVec, nonsing_inv_mul _ hdetM, one_mulVec]
  rw [hinv]
  simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul, X]
  rw [toC_dot, toC_dot, mulVec_dot, mulVec_dot, B_self, B_comm F α c]
  ring

/-- The constant `K = i (-det A)^{-1/2} (-iτ)^{-r/2}` of `p3:lem:fourier`. -/
private noncomputable def fourierK (F : IndefForm r) (τ : ℂ) : ℂ :=
  I / ((Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r)

private lemma sqrtBranch_neg_I_mul_ne {τ : ℂ} (hτ : 0 < τ.im) : sqrtBranch (-I * τ) ≠ 0 :=
  MockTheta.LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
    (fun h ↦ by rw [h] at hτ; simp at hτ))

private lemma detA_neg' (F : IndefForm r) : (F.A.det : ℝ) < 0 := by
  have := det_neg F; exact_mod_cast this

set_option maxHeartbeats 1600000 in

/-- Branch identification: `(det M)^{-1/2} = -(τ/|τ|) K`. -/
private lemma fourier_branch (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) {f : Matrix (Fin r) (Fin r) ℂ → ℂ}
    (hfc : ContinuousOn f {M | M.IsSymm ∧ (M.map Complex.re).PosDef})
    (hf2 : ∀ M ∈ {M : Matrix (Fin r) (Fin r) ℂ | M.IsSymm ∧ (M.map Complex.re).PosDef},
      f M ^ 2 = (M.det)⁻¹)
    (hfr : ∀ P : Matrix (Fin r) (Fin r) ℝ, P.PosDef →
      f (P.map (fun t : ℝ ↦ (t : ℂ))) = ((Real.sqrt P.det)⁻¹ : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    f (fourierM F c τ) = -(τ / (‖τ‖ : ℂ)) * fourierK F τ := by
  set H : Set ℂ := {τ | 0 < τ.im}
  set F2 : ℂ → ℂ := fun τ ↦ -(τ / (‖τ‖ : ℂ)) * fourierK F τ
  have hdA := detA_neg' F
  have hsA : 0 < Real.sqrt (-(F.A.det : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hF2sq : ∀ τ ∈ H, F2 τ ^ 2 = ((fourierM F c τ).det)⁻¹ := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ'; simp at hτ'
    rw [fourierM_det F hc.1 hτ']
    simp only [F2, fourierK]
    have hs2 := MockTheta.LerchSums.sqrtBranch_sq (-I * τ)
    have hsne := sqrtBranch_neg_I_mul_ne hτ'
    have hn : (‖τ‖ : ℂ) ^ 2 = τ * starRingEnd ℂ τ := by
      rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]
    have hnorm : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hτ0
    have hsqA : ((Real.sqrt (-(F.A.det : ℝ)) : ℝ) : ℂ) ^ 2 = -((F.A.det : ℤ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_neg,
        Complex.ofReal_intCast]
    have hconj : starRingEnd ℂ τ ≠ 0 := (map_ne_zero _).2 hτ0
    have hAne : ((F.A.det : ℤ) : ℂ) ≠ 0 := by exact_mod_cast F.det_ne_zero
    have hsA' : ((Real.sqrt (-(F.A.det : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsA.ne'
    rw [mul_pow, neg_sq, div_pow, div_pow, mul_pow, hsqA, ← pow_mul, mul_comm r 2, pow_mul, hs2,
      I_sq, hn]
    field_simp
  -- continuity on `ℍ`
  have hHopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
    · subst ha'; simp at hab; subst hab; simpa using hy
  have hMc : Continuous fun τ ↦ fourierM F c τ := by
    unfold fourierM
    refine ((continuous_const.mul continuous_id).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.div_const _)).smul continuous_const)
  have hfM : ContinuousOn (fun τ ↦ f (fourierM F c τ)) H :=
    hfc.comp hMc.continuousOn fun τ hτ ↦ fourierM_mem F hc₀ hc hτ
  have hF2ne : ∀ τ ∈ H, F2 τ ≠ 0 := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ'; simp at hτ'
    have hnorm : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hτ0
    have hsA' : ((Real.sqrt (-(F.A.det : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsA.ne'
    simp only [F2, fourierK]
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hτ0 hnorm))
      (div_ne_zero I_ne_zero (mul_ne_zero hsA' (pow_ne_zero _ (sqrtBranch_neg_I_mul_ne hτ'))))
  have hF2c : ContinuousOn F2 H := by
    intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ'; simp at hτ'
    have hnorm : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hτ0
    have hsA' : ((Real.sqrt (-(F.A.det : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsA.ne'
    have hslit : -I * τ ∈ slitPlane := Or.inl (by simpa using hτ')
    have hsq : ContinuousAt (fun τ : ℂ ↦ sqrtBranch (-I * τ)) τ := by
      have := (continuousAt_cpow_const (b := (2⁻¹ : ℂ)) hslit).comp
        ((continuous_const.mul continuous_id).continuousAt (x := τ))
      exact this
    refine ContinuousAt.continuousWithinAt ?_
    simp only [F2, fourierK]
    refine ((continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      hnorm).neg).mul (continuousAt_const.div (continuousAt_const.mul (hsq.pow r)) ?_)
    exact mul_ne_zero hsA' (pow_ne_zero _ (sqrtBranch_neg_I_mul_ne hτ'))
  have hmaps : MapsTo (fun τ ↦ f (fourierM F c τ) / F2 τ) H ({1, -1} : Set ℂ) := by
    intro τ hτ
    have hdet0 : (fourierM F c τ).det ≠ 0 := by
      have := (fourierM_mem F hc₀ hc hτ)
      exact det_ne_zero_of_re_posDef this.1 this.2
    have h2 : (f (fourierM F c τ) / F2 τ) ^ 2 = 1 := by
      rw [div_pow, hf2 _ (fourierM_mem F hc₀ hc hτ), hF2sq τ hτ, div_self (inv_ne_zero hdet0)]
    have h3 : (f (fourierM F c τ) / F2 τ - 1) * (f (fourierM F c τ) / F2 τ + 1) = 0 := by
      linear_combination h2
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases mul_eq_zero.1 h3 with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hdisc : IsDiscrete ({1, -1} : Set ℂ) :=
    isDiscrete_iff_discreteTopology.2 Finite.instDiscreteTopology
  have hIH : I ∈ H := by simp [H]
  have hconst := hHconv.isPreconnected.constant_of_mapsTo hdisc (hfM.div hF2c hF2ne) hmaps hτ hIH
  -- the value at `τ = i`
  have hvalI : f (fourierM F c I) / F2 I = 1 := by
    set u := F.A.map (Int.cast : ℤ → ℝ) *ᵥ c
    set P : Matrix (Fin r) (Fin r) ℝ := F.A.map (Int.cast : ℤ → ℝ) +
      (1 / -F.Q c) • (replicateCol (Fin 1) u * replicateRow (Fin 1) u)
    have hMI : fourierM F c I = P.map (fun t : ℝ ↦ (t : ℂ)) := by
      ext i j
      simp only [fourierM, P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
        replicateCol_apply, replicateRow_apply, smul_eq_mul, I_im, toC, u]
      push_cast
      rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg]]
      ring
    have hPD : P.PosDef := by
      have := (fourierM_mem F hc₀ hc (show 0 < I.im by simp)).2
      rw [hMI] at this
      have e : (P.map (fun t : ℝ ↦ (t : ℂ))).map Complex.re = P := by ext i j; simp
      rwa [e] at this
    have hF2I : F2 I = (((Real.sqrt (-(F.A.det : ℝ)))⁻¹ : ℝ) : ℂ) := by
      simp only [F2, fourierK]
      rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg]]
      have h1 : sqrtBranch 1 = 1 := by simp [MockTheta.LerchSums.sqrtBranch, Complex.sqrt]
      rw [h1, one_pow, mul_one, norm_I, Complex.ofReal_one, div_one]
      have hsA' : ((Real.sqrt (-(F.A.det : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsA.ne'
      push_cast
      field_simp
      rw [I_sq]; ring
    have hpos : 0 < (Real.sqrt P.det)⁻¹ / (Real.sqrt (-(F.A.det : ℝ)))⁻¹ := by
      have := hPD.det_pos
      positivity
    have hm := hmaps hIH
    simp only [hMI, hfr P hPD, hF2I] at hm ⊢
    rw [← Complex.ofReal_div] at hm ⊢
    rcases hm with h | h
    · exact h
    · exfalso
      rw [Set.mem_singleton_iff] at h
      have h' : (Real.sqrt P.det)⁻¹ / (Real.sqrt (-(F.A.det : ℝ)))⁻¹ = -1 := by exact_mod_cast h
      linarith
  have := hconst
  simp only [Pi.div_apply] at this
  rw [hvalI] at this
  exact (div_eq_one_iff_eq (hF2ne τ hτ)).1 this

/-- `ψ(a) = e^{2πi Q(aτ + α)/τ} = e^{2πi (τ Q(a) + B(a, α) + Q(α)/τ)}`. -/
private noncomputable def fourierPsi (F : IndefForm r) (τ : ℂ) (α a : Fin r → ℝ) : ℂ :=
  cexp (2 * π * I * (τ * (F.Q a : ℂ) + (F.B a α : ℂ) + (F.Q α : ℂ) / τ))

/-- The Gaussian integral for one `c ∈ C_Q`. -/
private lemma gauss_c (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im) (α : Fin r → ℝ) :
    ∫ a : Fin r → ℝ, cexp (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)) * fourierPsi F τ α a =
      -(τ / (‖τ‖ : ℂ)) * fourierK F τ *
        cexp (-π * (((τ.im / Complex.normSq τ) * F.B c α ^ 2 / -F.Q c : ℝ) : ℂ)) := by
  obtain ⟨-, -, f, hfc, hf2, -, -, hfr, hform⟩ := gaussian_fourier_complex_matrix (r := r)
  have hcQ : F.Q c < 0 := hc.1
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set M := fourierM F c τ
  set ξ : Fin r → ℝ := F.A.map (Int.cast : ℤ → ℝ) *ᵥ α
  have hint : ∀ a : Fin r → ℝ, cexp (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)) *
      fourierPsi F τ α a = cexp (2 * π * I * (F.Q α : ℂ) / τ) *
        cexp (-π * (toC a ⬝ᵥ (M *ᵥ toC a)) + 2 * π * I * (toC a ⬝ᵥ toC ξ)) := by
    intro a
    rw [fourierPsi, ← Complex.exp_add, ← Complex.exp_add, fourierM_quad, toC_dot]
    congr 1
    have hB : a ⬝ᵥ ξ = F.B a α := rfl
    rw [hB]
    push_cast
    ring
  simp_rw [hint]
  rw [integral_const_mul, hform M (fourierM_mem F hc₀ hc hτ) ξ,
    fourier_branch F hc₀ hc hfc hf2 hfr hτ, fourierM_inv_quad F hc₀ hc hτ α]
  have hq : F.Q c ≠ 0 := hcQ.ne
  have hn : Complex.normSq τ ≠ 0 := (Complex.normSq_pos.2 hτ0).ne'
  have hexp : 2 * π * I * (F.Q α : ℂ) / τ + -π * (I / τ * ((2 * F.Q α : ℝ) : ℂ) +
      ((τ.im / (-F.Q c * Complex.normSq τ) : ℝ) : ℂ) * ((F.B c α : ℝ) : ℂ) ^ 2) =
      -π * (((τ.im / Complex.normSq τ) * F.B c α ^ 2 / -F.Q c : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [show ∀ x y z w : ℂ, x * (y * z * w) = y * z * (x * w) from fun x y z w ↦ by ring,
    ← Complex.exp_add, hexp]

/-- `α ↦ Q(α)` has derivative `B(α, ·)`. -/
private lemma hasFDerivAt_Q (F : IndefForm r) (α : Fin r → ℝ) :
    HasFDerivAt (fun α ↦ F.Q α) (BcL F α) α := by
  obtain ⟨K, hK, hBle⟩ := abs_B_le F
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have e : (fun h ↦ F.Q (α + h) - F.Q α - BcL F α h) = fun h ↦ F.Q h := by
    funext h; rw [BcL_apply, Q_add]; ring
  rw [e]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : Fin r → ℝ ↦ ‖h‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (K / 2) (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖h‖ ^ 2)]
    have h1 := hBle h h
    rw [B_self, abs_mul, abs_two] at h1
    nlinarith [abs_nonneg (F.Q h)]
  · have : (fun h : Fin r → ℝ ↦ ‖h‖ ^ 2) = fun h ↦ ‖h‖ * ‖h‖ := by funext h; ring
    rw [this]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Fin r → ℝ) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

private lemma B_comm' (F : IndefForm r) (x y : Fin r → ℝ) : F.B x y = F.B y x := B_comm F x y

/-- Derivative of `ψ` in `α`. -/
private lemma hasFDerivAt_psi_alpha (F : IndefForm r) (τ : ℂ) (a α : Fin r → ℝ) :
    HasFDerivAt (fun α ↦ fourierPsi F τ α a)
      (fourierPsi F τ α a • ((2 * π * I) • (ofRealCLM.comp (BcL F a) +
        (1 / τ) • ofRealCLM.comp (BcL F α)))) α := by
  have h1 : HasFDerivAt (fun α : Fin r → ℝ ↦ ((F.B a α : ℝ) : ℂ)) (ofRealCLM.comp (BcL F a)) α :=
    (ofRealCLM.comp (BcL F a)).hasFDerivAt
  have h2 : HasFDerivAt (fun α : Fin r → ℝ ↦ ((F.Q α : ℝ) : ℂ)) (ofRealCLM.comp (BcL F α)) α :=
    ofRealCLM.hasFDerivAt.comp α (hasFDerivAt_Q F α)
  have h3 := (((hasFDerivAt_const (τ * (F.Q a : ℂ)) α).add h1).add (h2.mul_const (1 / τ))).const_mul
    (2 * π * I)
  have h4 := h3.cexp
  have h5 : HasFDerivAt (fun α ↦ fourierPsi F τ α a) _ α :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun α ↦ by
      simp only [fourierPsi, Pi.add_apply]; congr 1; ring)
  refine h5.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, fourierPsi, Pi.add_apply,
    ContinuousLinearMap.zero_apply, zero_add]
  rw [mul_one_div]

/-- Derivative of `ψ` in `a`: `∂_a ψ = τ ∂_α ψ`. -/
private lemma hasFDerivAt_psi_a (F : IndefForm r) {τ : ℂ} (hτ : τ ≠ 0) (α a : Fin r → ℝ) :
    HasFDerivAt (fun a ↦ fourierPsi F τ α a)
      (τ • (fourierPsi F τ α a • ((2 * π * I) • (ofRealCLM.comp (BcL F a) +
        (1 / τ) • ofRealCLM.comp (BcL F α))))) a := by
  have h1 : HasFDerivAt (fun a : Fin r → ℝ ↦ ((F.B a α : ℝ) : ℂ)) (ofRealCLM.comp (BcL F α)) a := by
    have := (ofRealCLM.comp (BcL F α)).hasFDerivAt (x := a)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, BcL_apply, B_comm F a α]
  have h2 : HasFDerivAt (fun a : Fin r → ℝ ↦ ((F.Q a : ℝ) : ℂ)) (ofRealCLM.comp (BcL F a)) a :=
    ofRealCLM.hasFDerivAt.comp a (hasFDerivAt_Q F a)
  have h3 := (((h2.const_mul τ).add h1).add (hasFDerivAt_const ((F.Q α : ℂ) / τ) a)).const_mul
    (2 * π * I)
  have h4 := h3.cexp
  have h5 : HasFDerivAt (fun a ↦ fourierPsi F τ α a) _ a :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
      simp only [fourierPsi, Pi.add_apply])
  refine h5.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, fourierPsi, Pi.add_apply,
    ContinuousLinearMap.zero_apply, add_zero]
  field_simp

private lemma norm_psi (F : IndefForm r) (τ : ℂ) (α a : Fin r → ℝ) :
    ‖fourierPsi F τ α a‖ = Real.exp (-2 * π * F.Q a * τ.im) *
      ‖cexp (2 * π * I * (F.Q α : ℂ) / τ)‖ := by
  have e : 2 * π * I * (τ * (F.Q a : ℂ) + (F.B a α : ℂ) + (F.Q α : ℂ) / τ) =
      ((-2 * π * F.Q a * τ.im : ℝ) : ℂ) + I * ((2 * π * (F.Q a * τ.re + F.B a α) : ℝ) : ℂ) +
        2 * π * I * (F.Q α : ℂ) / τ := by
    apply Complex.ext <;> simp [mul_re, mul_im, div_re, div_im] <;> ring
  rw [fourierPsi, e, Complex.exp_add, norm_mul, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- `(1 + ‖a‖) e^{-c‖a‖²}` is integrable. -/
private lemma integrable_poly_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun a : Fin r → ℝ ↦ (1 + ‖a‖) * Real.exp (-c * ‖a‖ ^ 2)) := by
  have h1 := integrable_exp_neg_sq_norm (r := r) hc
  have h2 := (integrable_exp_neg_sq_norm (r := r) (half_pos hc)).const_mul (2 / c)
  refine (h1.add (h1.add h2)).mono' (by fun_prop) (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 : ‖a‖ ≤ 1 + ‖a‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - 1)]
  have h4 := mul_exp_le hc (sq_nonneg ‖a‖)
  have h5 := Real.exp_pos (-c * ‖a‖ ^ 2)
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right h3 h5.le]

private lemma norm_BcL_le (F : IndefForm r) {KB : ℝ} (hKB : 0 ≤ KB)
    (hBle : ∀ u ν : Fin r → ℝ, |F.B u ν| ≤ KB * ‖u‖ * ‖ν‖) (x : Fin r → ℝ) :
    ‖ofRealCLM.comp (BcL F x)‖ ≤ KB * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs,
    BcL_apply]
  exact hBle x v

set_option maxHeartbeats 2000000 in

/-- The derivative of `α ↦ ∫ ρ(a) ψ(α, a) da` (differentiation under the integral). -/
private lemma hasFDerivAt_Phi (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (α : Fin r → ℝ) :
    Integrable (fun a ↦ indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a • ((2 * π * I) •
      (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))))) ∧
    HasFDerivAt (fun α ↦ ∫ a : Fin r → ℝ, indefWeight F.A c₁ c₂ a τ * fourierPsi F τ α a)
      (∫ a : Fin r → ℝ, indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a • ((2 * π * I) •
        (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))))) α := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  obtain ⟨-, -, -, ε₀, hε₀, hbd⟩ := indefWeight_bound F hc₀ hc₁ hc₂
  obtain ⟨KB, hKB, hBle⟩ := abs_B_le F
  set y := τ.im
  set m := 2 * π * ε₀ * y
  have hm : 0 < m := by positivity
  -- uniform bound of the `α`-factor on `ball α 1`
  set R := ‖α‖ + 1
  set Cα := Real.exp (2 * π * (KB / 2 * R ^ 2) / ‖τ‖)
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hCα : ∀ α' ∈ Metric.ball α 1, ‖cexp (2 * π * I * (F.Q α' : ℂ) / τ)‖ ≤ Cα := by
    intro α' hα'
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hn : ‖α'‖ ≤ R := by
      have := Metric.mem_ball.1 hα'; rw [dist_eq_norm] at this
      calc ‖α'‖ = ‖(α' - α) + α‖ := by rw [sub_add_cancel]
        _ ≤ ‖α' - α‖ + ‖α‖ := norm_add_le _ _
        _ ≤ R := by simp only [R]; linarith
    have hQ : |F.Q α'| ≤ KB / 2 * R ^ 2 := by
      have h1 := hBle α' α'
      rw [B_self, abs_mul, abs_two] at h1
      have : KB * ‖α'‖ * ‖α'‖ ≤ KB * R * R := by gcongr
      nlinarith
    calc (2 * π * I * (F.Q α' : ℂ) / τ).re ≤ ‖2 * π * I * (F.Q α' : ℂ) / τ‖ := re_le_norm _
      _ = 2 * π * |F.Q α'| / ‖τ‖ := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_I,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
          simp
      _ ≤ 2 * π * (KB / 2 * R ^ 2) / ‖τ‖ := by gcongr
  have hρψ : ∀ α' a, ‖indefWeight F.A c₁ c₂ a τ‖ * ‖fourierPsi F τ α' a‖ ≤
      4 * Real.exp (-m * ‖a‖ ^ 2) * ‖cexp (2 * π * I * (F.Q α' : ℂ) / τ)‖ := by
    intro α' a
    rw [norm_psi, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hbd a τ hτ).trans_eq ?_) (norm_nonneg _)
    simp only [m, y]; ring_nf
  have hcont_ρ : Continuous fun a ↦ indefWeight F.A c₁ c₂ a τ := by
    have h1 : ∀ c ∈ coneCQ F.A c₀, Continuous fun a ↦ indefWeightSingle F.A c a τ := fun c hc ↦
      continuous_iff_continuousAt.2 fun a ↦ (hasFDerivAt_weightSingle F hc.1 τ a).continuousAt
    exact (h1 c₁ hc₁).sub (h1 c₂ hc₂)
  have hcont_ψ : ∀ α', Continuous fun a ↦ fourierPsi F τ α' a := fun α' ↦
    continuous_iff_continuousAt.2 fun a ↦ (hasFDerivAt_psi_a F hτ0 α' a).continuousAt
  set bound : (Fin r → ℝ) → ℝ := fun a ↦ 4 * Cα * (2 * π) * (KB * (1 + ‖a‖) * (1 + R / ‖τ‖)) *
    Real.exp (-m * ‖a‖ ^ 2)
  have hbound_int : Integrable bound := by
    have := (integrable_poly_gauss (r := r) hm).const_mul (4 * Cα * (2 * π) * KB * (1 + R / ‖τ‖))
    refine this.congr (Eventually.of_forall fun a ↦ ?_)
    simp only [bound]; ring
  have hderiv_le : ∀ α' ∈ Metric.ball α 1, ∀ a,
      ‖indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α' a • ((2 * π * I) •
        (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α'))))‖ ≤ bound a := by
    intro α' hα' a
    have hn : ‖α'‖ ≤ R := by
      have := Metric.mem_ball.1 hα'; rw [dist_eq_norm] at this
      calc ‖α'‖ = ‖(α' - α) + α‖ := by rw [sub_add_cancel]
        _ ≤ ‖α' - α‖ + ‖α‖ := norm_add_le _ _
        _ ≤ R := by simp only [R]; linarith
    have hL : ‖(2 * π * I) • (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α'))‖ ≤
        2 * π * (KB * (1 + ‖a‖) * (1 + R / ‖τ‖)) := by
      rw [norm_smul]
      have h1 := norm_BcL_le F hKB hBle a
      have h2 := norm_BcL_le F hKB hBle α'
      have h3 : ‖(1 / τ) • ofRealCLM.comp (BcL F α')‖ ≤ KB * R / ‖τ‖ := by
        rw [norm_smul, norm_div, norm_one, one_div, inv_mul_eq_div]
        gcongr; exact h2.trans (by gcongr)
      have h4 : ‖2 * π * I‖ = 2 * π := by
        rw [norm_mul, norm_mul, Complex.norm_real, norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        simp
      rw [h4]
      gcongr
      calc _ ≤ KB * ‖a‖ + KB * R / ‖τ‖ := (norm_add_le _ _).trans (add_le_add h1 h3)
        _ ≤ KB * (1 + ‖a‖) * (1 + R / ‖τ‖) := by
            have hR0 : 0 ≤ R / ‖τ‖ := by positivity
            have he : KB * R / ‖τ‖ = KB * (R / ‖τ‖) := by ring
            rw [he]
            nlinarith [mul_nonneg hKB (norm_nonneg a), mul_nonneg hKB hR0,
              mul_nonneg (mul_nonneg hKB (norm_nonneg a)) hR0]
    rw [norm_smul, norm_smul]
    calc ‖indefWeight F.A c₁ c₂ a τ‖ * (‖fourierPsi F τ α' a‖ *
          ‖(2 * π * I) • (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α'))‖)
        = (‖indefWeight F.A c₁ c₂ a τ‖ * ‖fourierPsi F τ α' a‖) *
          ‖(2 * π * I) • (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α'))‖ := by
          ring
      _ ≤ (4 * Real.exp (-m * ‖a‖ ^ 2) * Cα) * (2 * π * (KB * (1 + ‖a‖) * (1 + R / ‖τ‖))) := by
          refine mul_le_mul ((hρψ α' a).trans ?_) hL (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (hCα α' hα') (by positivity)
      _ = bound a := by simp only [bound]; ring
  have hLc : Continuous fun x : Fin r → ℝ ↦ ofRealCLM.comp (BcL F x) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨KB, hKB⟩) fun x x' ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have e : ofRealCLM.comp (BcL F x) - ofRealCLM.comp (BcL F x') =
        ofRealCLM.comp (BcL F (x - x')) := by
      ext v; simp [BcL_apply, B_sub_left]
    rw [e]; exact norm_BcL_le F hKB hBle _
  have hF'meas : AEStronglyMeasurable (fun a ↦ indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a •
      ((2 * π * I) • (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))))) volume := by
    have h1 : Continuous fun a : Fin r → ℝ ↦ ((2 * π * I) • (ofRealCLM.comp (BcL F a) +
        (1 / τ) • ofRealCLM.comp (BcL F α)) : (Fin r → ℝ) →L[ℝ] ℂ) :=
      (hLc.add continuous_const).const_smul (2 * π * I)
    have h2 : Continuous fun a : Fin r → ℝ ↦ (fourierPsi F τ α a • ((2 * π * I) •
        (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))) :
          (Fin r → ℝ) →L[ℝ] ℂ) := (hcont_ψ α).smul h1
    have h3 : Continuous fun a : Fin r → ℝ ↦ (indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a •
        ((2 * π * I) • (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α)))) :
          (Fin r → ℝ) →L[ℝ] ℂ) := hcont_ρ.smul h2
    exact h3.aestronglyMeasurable
  refine ⟨(hbound_int.mono' hF'meas (Eventually.of_forall (hderiv_le α (Metric.mem_ball_self one_pos)))), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds α one_pos)
    (Eventually.of_forall fun α' ↦ (hcont_ρ.mul (hcont_ψ α')).aestronglyMeasurable)
    ?_ hF'meas (Eventually.of_forall fun a α' hα' ↦ hderiv_le α' hα' a) hbound_int
    (Eventually.of_forall fun a α' _ ↦ (hasFDerivAt_psi_alpha F τ a α').const_mul _)
  refine Integrable.mono' ((integrable_exp_neg_sq_norm hm).const_mul (4 * Cα))
    (hcont_ρ.mul (hcont_ψ α)).aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
  rw [Pi.mul_apply, norm_mul]
  refine (hρψ α a).trans ?_
  rw [mul_right_comm]; gcongr; exact hCα α (Metric.mem_ball_self one_pos)

/-- Coercivity of `Q_c` for `c ∈ C_Q`. -/
private lemma Qc_coercive (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) : ∃ κ > 0, ∀ a, κ * ‖a‖ ^ 2 ≤ quadFormQc F.A c a := by
  obtain ⟨κ, hκ, h⟩ := uniform_coercive (N := {c}) isCompact_singleton
    (fun c a ↦ quadFormQc F.A c a)
    (((continuous_Q F).comp continuous_snd).sub
      ((((continuous_B_left' F c).comp continuous_snd).pow 2).div_const _) |>.continuousOn.congr
        fun p hp ↦ by simp only [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.1]; rfl)
    (fun c' _ t v ↦ Qc_smul F c' t v)
    (fun c' hc' v hv ↦ by rw [Set.mem_singleton_iff] at hc'; rw [hc']; exact Qc_posdef F hc₀ hc hv)
  exact ⟨κ, hκ, fun a ↦ h c rfl a⟩

/-- The Gaussian piece for one `c` is integrable. -/
private lemma integrable_gauss_piece (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im) (α : Fin r → ℝ) :
    Integrable (fun a ↦ cexp (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)) *
      fourierPsi F τ α a) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  obtain ⟨κ, hκ, hco⟩ := Qc_coercive F hc₀ hc
  have hcQ : F.Q c < 0 := hc.1
  set C := ‖cexp (2 * π * I * (F.Q α : ℂ) / τ)‖
  refine Integrable.mono' ((integrable_exp_neg_sq_norm (r := r)
    (by positivity : (0 : ℝ) < 2 * π * τ.im * κ)).const_mul C) ?_ (Eventually.of_forall fun a ↦ ?_)
  · have h1 : Continuous fun a : Fin r → ℝ ↦ cexp (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul ((continuous_B_left' F c).pow 2)).div_const _)))).cexp
    exact (h1.mul (continuous_iff_continuousAt.2 fun a ↦
      (hasFDerivAt_psi_a F hτ0 α a).continuousAt)).aestronglyMeasurable
  · rw [norm_mul, norm_psi, Complex.norm_exp]
    have hre : (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)).re =
        -π * (τ.im * F.B c a ^ 2 / -F.Q c) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, ← mul_assoc, ← Real.exp_add, mul_comm C]
    gcongr
    have h1 := hco a
    change κ * ‖a‖ ^ 2 ≤ F.Q a - F.B c a ^ 2 / (2 * F.Q c) at h1
    have e : -π * (τ.im * F.B c a ^ 2 / -F.Q c) + -2 * π * F.Q a * τ.im =
        -2 * π * τ.im * (F.Q a - F.B c a ^ 2 / (2 * F.Q c)) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * τ.im)
    nlinarith

/-- The coefficient `ρ_c'(a) = 2 e^{-π x²} √y/√|Q(c)|`. -/
private noncomputable def dW (F : IndefForm r) (c : Fin r → ℝ) (τ : ℂ) (a : Fin r → ℝ) : ℂ :=
  2 * cexp (-π * (((F.B c a / Real.sqrt (-F.Q c) * Real.sqrt τ.im : ℝ) : ℂ)) ^ 2) *
    ((Real.sqrt τ.im / Real.sqrt (-F.Q c) : ℝ) : ℂ)

private lemma hasFDerivAt_weight (F : IndefForm r) {c₁ c₂ : Fin r → ℝ} (hq₁ : F.Q c₁ < 0)
    (hq₂ : F.Q c₂ < 0) (τ : ℂ) (a : Fin r → ℝ) :
    HasFDerivAt (fun a ↦ indefWeight F.A c₁ c₂ a τ)
      (dW F c₁ τ a • ofRealCLM.comp (BcL F c₁) - dW F c₂ τ a • ofRealCLM.comp (BcL F c₂)) a :=
  (hasFDerivAt_weightSingle F hq₁ τ a).sub (hasFDerivAt_weightSingle F hq₂ τ a)

private lemma dW_gauss (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) {τ : ℂ}
    (hτ : 0 < τ.im) (a : Fin r → ℝ) :
    dW F c τ a = 2 * ((Real.sqrt τ.im / Real.sqrt (-F.Q c) : ℝ) : ℂ) *
      cexp (-π * ((τ.im * F.B c a ^ 2 / -F.Q c : ℝ) : ℂ)) := by
  rw [dW, mul_right_comm]
  congr 3
  rw [← Complex.ofReal_pow]
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hτ.le]
  ring

private lemma integrable_rho_psi (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (α : Fin r → ℝ) :
    Integrable (fun a ↦ indefWeight F.A c₁ c₂ a τ * fourierPsi F τ α a) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  obtain ⟨-, -, -, ε₀, hε₀, hbd⟩ := indefWeight_bound F hc₀ hc₁ hc₂
  have hcont : Continuous fun a ↦ indefWeight F.A c₁ c₂ a τ * fourierPsi F τ α a :=
    (continuous_iff_continuousAt.2 fun a ↦ (hasFDerivAt_weight F hc₁.1 hc₂.1 τ a).continuousAt).mul
      (continuous_iff_continuousAt.2 fun a ↦ (hasFDerivAt_psi_a F hτ0 α a).continuousAt)
  refine Integrable.mono' ((integrable_exp_neg_sq_norm (r := r)
    (by positivity : (0 : ℝ) < 2 * π * ε₀ * τ.im)).const_mul
      (4 * ‖cexp (2 * π * I * (F.Q α : ℂ) / τ)‖)) hcont.aestronglyMeasurable
    (Eventually.of_forall fun a ↦ ?_)
  rw [norm_mul, norm_psi, ← mul_assoc]
  have := hbd a τ hτ
  calc ‖indefWeight F.A c₁ c₂ a τ‖ * Real.exp (-2 * π * F.Q a * τ.im) *
        ‖cexp (2 * π * I * (F.Q α : ℂ) / τ)‖
      ≤ 4 * Real.exp (-2 * π * ε₀ * τ.im * ‖a‖ ^ 2) * ‖cexp (2 * π * I * (F.Q α : ℂ) / τ)‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

private lemma im_neg_inv {τ : ℂ} : (-1 / τ).im = τ.im / Complex.normSq τ := by
  simp [Complex.div_im]; ring

set_option maxHeartbeats 2000000 in

/-- The value of the derivative: `∂_v Φ(α) = K ∂_v ρ(α; -1/τ)`. -/
private lemma Phi_deriv_apply (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (α v : Fin r → ℝ) :
    (∫ a : Fin r → ℝ, indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a • ((2 * π * I) •
      (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))))) v =
      fourierK F τ * (dW F c₁ (-1 / τ) α * (F.B c₁ v : ℂ) -
        dW F c₂ (-1 / τ) α * (F.B c₂ v : ℂ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  obtain ⟨hint', -⟩ := hasFDerivAt_Phi F hc₀ hc₁ hc₂ hτ α
  set ρ : (Fin r → ℝ) → ℂ := fun a ↦ indefWeight F.A c₁ c₂ a τ
  set ψ : (Fin r → ℝ) → ℂ := fun a ↦ fourierPsi F τ α a
  rw [ContinuousLinearMap.integral_apply hint']
  have hψa : ∀ a, fderiv ℝ ψ a v = τ * (ψ a * (2 * π * I * ((F.B a v : ℂ) +
      1 / τ * (F.B α v : ℂ)))) := by
    intro a
    rw [(hasFDerivAt_psi_a F hτ0 α a).fderiv]
    simp [BcL_apply, ψ]; ring
  have hρa : ∀ a, fderiv ℝ ρ a v = dW F c₁ τ a * (F.B c₁ v : ℂ) - dW F c₂ τ a * (F.B c₂ v : ℂ) := by
    intro a
    rw [(hasFDerivAt_weight F hq₁ hq₂ τ a).fderiv]
    simp [BcL_apply]
  -- the integrand in terms of `∂_a ψ`
  have h1 : (fun a ↦ (indefWeight F.A c₁ c₂ a τ • (fourierPsi F τ α a • ((2 * π * I) •
      (ofRealCLM.comp (BcL F a) + (1 / τ) • ofRealCLM.comp (BcL F α))))) v) =
      fun a ↦ (1 / τ) * (ρ a * fderiv ℝ ψ a v) := by
    funext a
    rw [hψa]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, BcL_apply, smul_eq_mul, ρ, ψ]
    field_simp
  rw [h1, integral_const_mul]
  -- integration by parts
  set G₁ : (Fin r → ℝ) → ℂ := fun a ↦ cexp (-π * ((τ.im * F.B c₁ a ^ 2 / -F.Q c₁ : ℝ) : ℂ)) * ψ a
  set G₂ : (Fin r → ℝ) → ℂ := fun a ↦ cexp (-π * ((τ.im * F.B c₂ a ^ 2 / -F.Q c₂ : ℝ) : ℂ)) * ψ a
  set k₁ : ℂ := 2 * ((Real.sqrt τ.im / Real.sqrt (-F.Q c₁) : ℝ) : ℂ) * (F.B c₁ v : ℂ)
  set k₂ : ℂ := 2 * ((Real.sqrt τ.im / Real.sqrt (-F.Q c₂) : ℝ) : ℂ) * (F.B c₂ v : ℂ)
  have hρψ' : (fun a ↦ fderiv ℝ ρ a v * ψ a) = fun a ↦ k₁ * G₁ a - k₂ * G₂ a := by
    funext a
    rw [hρa, dW_gauss F hq₁ hτ, dW_gauss F hq₂ hτ]
    simp only [G₁, G₂, k₁, k₂]; ring
  have hG₁ : Integrable G₁ := integrable_gauss_piece F hc₀ hc₁ hτ α
  have hG₂ : Integrable G₂ := integrable_gauss_piece F hc₀ hc₂ hτ α
  have hibp : ∫ a, ρ a * fderiv ℝ ψ a v = -∫ a, fderiv ℝ ρ a v * ψ a := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_
      (integrable_rho_psi F hc₀ hc₁ hc₂ hτ α) (fun a _ ↦ ?_) (fun a _ ↦ ?_)
    · rw [hρψ']; exact (hG₁.const_mul k₁).sub (hG₂.const_mul k₂)
    · have := ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hint').const_mul τ
      refine this.congr (Eventually.of_forall fun a ↦ ?_)
      simp only [Function.comp, ContinuousLinearMap.apply_apply]
      rw [hψa]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ofRealCLM_apply, BcL_apply, smul_eq_mul, ρ, ψ]
      ring
    · exact (hasFDerivAt_weight F hq₁ hq₂ τ a).differentiableAt
    · exact (hasFDerivAt_psi_a F hτ0 α a).differentiableAt
  rw [hibp, hρψ', integral_sub (hG₁.const_mul k₁) (hG₂.const_mul k₂), integral_const_mul,
    integral_const_mul, gauss_c F hc₀ hc₁ hτ α, gauss_c F hc₀ hc₂ hτ α,
    dW_gauss F hq₁ (by rw [im_neg_inv]; exact div_pos hτ (Complex.normSq_pos.2 hτ0)),
    dW_gauss F hq₂ (by rw [im_neg_inv]; exact div_pos hτ (Complex.normSq_pos.2 hτ0)), im_neg_inv]
  -- the constants
  have hnorm : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hτ0
  have hsq : Real.sqrt (τ.im / Complex.normSq τ) = Real.sqrt τ.im / ‖τ‖ := by
    rw [Real.sqrt_div' _ (Complex.normSq_nonneg τ), Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hsq]
  simp only [k₁, k₂]
  push_cast
  field_simp
  ring

private lemma psi_neg (F : IndefForm r) (τ : ℂ) (α a : Fin r → ℝ) :
    fourierPsi F τ (-α) (-a) = fourierPsi F τ α a := by
  have h1 : F.Q (-a) = F.Q a := by rw [show -a = (-1 : ℝ) • a by simp, Q_smul]; ring
  have h2 : F.Q (-α) = F.Q α := by rw [show -α = (-1 : ℝ) • α by simp, Q_smul]; ring
  have h3 : F.B (-a) (-α) = F.B a α := by
    rw [show -a = (-1 : ℝ) • a by simp, show -α = (-1 : ℝ) • α by simp, B_smul_left, B_smul_right]
    ring
  simp only [fourierPsi, h1, h2, h3]

/-! ## Row 4.4.5 (`p3:lem:fourier`) -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.4.5** (`p3:lem:fourier`, Zwegers 2.8). For `c₁, c₂ ∈ C_Q`, `α ∈ ℝ^r`, `τ ∈ ℍ`,
`∫_{ℝ^r} ρ(a; τ) e^{2πi Q(a) τ + 2πi B(a, α)} da
  = i / (√(-det A) (-iτ)^{r/2}) · ρ(α; -1/τ) e^{-2πi Q(α)/τ}`.
(The cusp case is not claimed: there the integral diverges.) -/
theorem indefWeight_fourier (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) (α : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ∫ a : Fin r → ℝ, indefWeight F.A c₁ c₂ a τ *
        cexp (2 * π * I * (F.Q a : ℂ) * τ + 2 * π * I * (F.B a α : ℂ)) =
      I / ((Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r) *
        indefWeight F.A c₁ c₂ α (-1 / τ) * cexp (-2 * π * I * (F.Q α : ℂ) / τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  set Φ : (Fin r → ℝ) → ℂ := fun α ↦ ∫ a, indefWeight F.A c₁ c₂ a τ * fourierPsi F τ α a
  set ρ' : (Fin r → ℝ) → ℂ := fun α ↦ indefWeight F.A c₁ c₂ α (-1 / τ)
  set K := fourierK F τ
  set g : (Fin r → ℝ) → ℂ := fun α ↦ Φ α - K * ρ' α
  have hg : ∀ α, HasFDerivAt g ((∫ a : Fin r → ℝ, indefWeight F.A c₁ c₂ a τ •
      (fourierPsi F τ α a • ((2 * π * I) • (ofRealCLM.comp (BcL F a) +
        (1 / τ) • ofRealCLM.comp (BcL F α))))) -
      K • (dW F c₁ (-1 / τ) α • ofRealCLM.comp (BcL F c₁) -
        dW F c₂ (-1 / τ) α • ofRealCLM.comp (BcL F c₂))) α := fun α ↦
    (hasFDerivAt_Phi F hc₀ hc₁ hc₂ hτ α).2.sub
      ((hasFDerivAt_weight F hq₁ hq₂ (-1 / τ) α).const_mul K)
  have hg0 : ∀ α, fderiv ℝ g α = 0 := by
    intro α
    rw [(hg α).fderiv]
    ext v
    rw [ContinuousLinearMap.sub_apply, Phi_deriv_apply F hc₀ hc₁ hc₂ hτ α v]
    simp [BcL_apply, K]
  have hconst : ∀ α, g α = g 0 := fun α ↦
    is_const_of_fderiv_eq_zero (fun α ↦ (hg α).differentiableAt) hg0 α 0
  -- oddness
  have hodd : ∀ α, g (-α) = -g α := by
    intro α
    have hΦ : Φ (-α) = -Φ α := by
      simp only [Φ]
      rw [← integral_neg, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      simp only [psi_neg, indefWeight_neg]; ring
    simp only [g, hΦ, ρ', indefWeight_neg]; ring
  have hg00 : g 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linear_combination this / 2
  have hclaim : Φ α = K * ρ' α := by
    have := hconst α; rw [hg00] at this; simp only [g] at this; linear_combination this
  -- conclusion
  have hpsi : ∀ a, indefWeight F.A c₁ c₂ a τ *
      cexp (2 * π * I * (F.Q a : ℂ) * τ + 2 * π * I * (F.B a α : ℂ)) =
      indefWeight F.A c₁ c₂ a τ * fourierPsi F τ α a * cexp (-2 * π * I * (F.Q α : ℂ) / τ) := by
    intro a
    rw [fourierPsi, mul_assoc (indefWeight F.A c₁ c₂ a τ) (cexp _) (cexp _), ← Complex.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hpsi]
  rw [integral_mul_const]
  change Φ α * _ = _
  rw [hclaim]
  simp only [K, fourierK, ρ']

/-! ### Helpers for row 4.4.6 -/

/-- `√(I/τ) = (√(-iτ))⁻¹`, i.e. `(-i τ̃)^{1/2} = (-iτ)^{-1/2}` for `τ̃ = -1/τ`. -/
private lemma sqrtBranch_tilde {τ : ℂ} (hτ : 0 < τ.im) :
    sqrtBranch (-I * (-1 / τ)) = (sqrtBranch (-I * τ))⁻¹ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set s := sqrtBranch (-I * τ)
  have hs2 : s ^ 2 = -I * τ := MockTheta.LerchSums.sqrtBranch_sq _
  have hsre : 0 < s.re := by
    simp only [s, MockTheta.LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]
    apply Real.sqrt_pos.2
    have h1 : (-I * τ).re = τ.im := by simp
    have h2 : |(-I * τ).re| ≤ ‖-I * τ‖ := abs_re_le_norm _
    rw [h1] at h2 ⊢
    have := le_abs_self τ.im
    linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hsre; simp at hsre
  refine MockTheta.LerchSums.sqrtBranch_eq_of_sq ?_ ?_
  · rw [Complex.inv_re]; exact div_pos hsre (Complex.normSq_pos.2 hs0)
  · rw [inv_pow, hs2]; field_simp; rw [I_sq]

/-- `‖x‖ ≤ K ‖A x‖` for the invertible integer matrix `A` (sup norms). -/
private lemma norm_le_mul_norm_A (F : IndefForm r) :
    ∃ K > 0, ∀ m : Fin r → ℝ, ‖m‖ ≤ K * ‖(F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ m‖ := by
  set M := F.A.map (Int.cast : ℤ → ℝ)
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  refine ⟨∑ i, ∑ j, |M i j| + 1, by positivity, fun m ↦ ?_⟩
  set x := M⁻¹ *ᵥ m
  have hm : m = M *ᵥ x := by simp only [x]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [hm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ j, |M i j * x j| ≤ |M i j| * ‖x‖ := fun j ↦ by
    rw [abs_mul]; gcongr
    have := norm_le_pi_norm x j; rwa [Real.norm_eq_abs] at this
  calc ∑ j, |M i j * x j| ≤ ∑ j, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦ h1 j
    _ = (∑ j, |M i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |M i j| + 1) * ‖x‖ := by
        gcongr
        have : ∑ j, |M i j| ≤ ∑ i, ∑ j, |M i j| :=
          Finset.single_le_sum (f := fun i ↦ ∑ j, |M i j|) (fun i _ ↦ by positivity)
            (Finset.mem_univ i)
        linarith


private lemma continuous_weight (F : IndefForm r) {c₁ c₂ : Fin r → ℝ} (hq₁ : F.Q c₁ < 0)
    (hq₂ : F.Q c₂ < 0) (τ : ℂ) : Continuous fun ν ↦ indefWeight F.A c₁ c₂ ν τ := by
  have h : ∀ c, F.Q c < 0 → Continuous fun ν ↦ indefWeightSingle F.A c ν τ := by
    intro c hc
    have hc' : quadForm F.A c < 0 := hc
    have e : (fun ν ↦ indefWeightSingle F.A c ν τ) = fun ν ↦ MockTheta.LerchSums.errE
        (((bilinForm F.A c ν / Real.sqrt (-quadForm F.A c)) * Real.sqrt τ.im : ℝ) : ℂ) := by
      funext ν; simp only [indefWeightSingle, hc', ↓reduceIte]
    rw [e]
    have hB : Continuous fun ν : Fin r → ℝ ↦ bilinForm F.A c ν :=
      continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact MockTheta.LerchSums.errE_differentiable.continuous.comp
      (Complex.continuous_ofReal.comp ((hB.div_const _).mul continuous_const))
  exact (h c₁ hq₁).sub (h c₂ hq₂)

private lemma norm_cexp_theta (q β : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (q : ℂ) * τ + 2 * π * I * (β : ℂ))‖ = Real.exp (-2 * π * q * τ.im) := by
  rw [Complex.norm_exp]; congr 1
  simp [mul_re, mul_im]

/-- The Fourier coefficients in the proof of the `S`-law. -/
private lemma fourier_coeff_S (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (a : Fin r → ℝ) (m : Fin r → ℤ) :
    ∫ x : Fin r → ℝ, indefWeight F.A c₁ c₂ x (-1 / τ) *
        cexp (2 * π * I * (F.Q x : ℂ) * (-1 / τ) + 2 * π * I * (F.B x a : ℂ)) *
        cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ)) =
      I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
        indefWeight F.A c₁ c₂ (a - (F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i ↦ (m i : ℝ)) τ *
        cexp (2 * π * I * (F.Q (a - (F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i ↦ (m i : ℝ)) : ℂ) * τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  set M := F.A.map (Int.cast : ℤ → ℝ)
  have hdet : IsUnit M.det := by
    rw [show M.det = ((F.A.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)
  set α := a - M⁻¹ *ᵥ fun i ↦ (m i : ℝ)
  have hB : ∀ x : Fin r → ℝ, F.B x α = F.B x a - ((fun i ↦ (m i : ℝ)) ⬝ᵥ x) := by
    intro x
    rw [B_sub_right]
    congr 1
    change x ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ _)) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, dotProduct_comm]
  have hint : ∀ x : Fin r → ℝ, indefWeight F.A c₁ c₂ x (-1 / τ) *
      cexp (2 * π * I * (F.Q x : ℂ) * (-1 / τ) + 2 * π * I * (F.B x a : ℂ)) *
      cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ)) =
      indefWeight F.A c₁ c₂ x (-1 / τ) *
        cexp (2 * π * I * (F.Q x : ℂ) * (-1 / τ) + 2 * π * I * (F.B x α : ℂ)) := by
    intro x
    rw [mul_assoc, ← Complex.exp_add, hB]
    congr 2; push_cast; ring
  simp_rw [hint]
  rw [indefWeight_fourier F hc₀ hc₁ hc₂ α hτ', show -1 / (-1 / τ) = τ by field_simp]
  have hs := sqrtBranch_tilde hτ
  have hsne : sqrtBranch (-I * τ) ≠ 0 :=
    MockTheta.LerchSums.sqrtBranch_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0)
  rw [hs, inv_pow]
  have hexp : -2 * π * I * (F.Q α : ℂ) / (-1 / τ) = 2 * π * I * (F.Q α : ℂ) * τ := by
    field_simp
  rw [hexp]
  field_simp


private lemma isUnit_detM (F : IndefForm r) : IsUnit (F.A.map (Int.cast : ℤ → ℝ)).det := by
  rw [show (F.A.map (Int.cast : ℤ → ℝ)).det = ((F.A.det : ℤ) : ℝ) from
    (RingHom.map_det (Int.castRingHom ℝ) F.A).symm]
  exact isUnit_iff_ne_zero.2 (by exact_mod_cast F.det_ne_zero)

private lemma neg_inv_mem_dual (F : IndefForm r) (m : Fin r → ℤ) :
    -((F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i ↦ (m i : ℝ)) ∈ dualLattice F.A := by
  refine ⟨-m, ?_⟩
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_detM F), one_mulVec]
  funext i; simp

private lemma intVec_mulVec (F : IndefForm r) (n : Fin r → ℤ) :
    (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (n i : ℝ)) = fun i ↦ ((F.A *ᵥ n) i : ℝ) := by
  funext i; simp [mulVec, dotProduct]

/-- The bijection `ℤ^r ≃ P × ℤ^r`, `m ↦ (p, n)` with `-A⁻¹m = p + n`. -/
private noncomputable def dualEquiv (F : IndefForm r) {P : Finset (Fin r → ℝ)}
    (hP : IsDualReps F.A P) : (Fin r → ℤ) ≃ P × (Fin r → ℤ) where
  toFun m := (hP.2 _ (neg_inv_mem_dual F m)).exists.choose
  invFun q := -((hP.1 q.1.1 q.1.2).choose + F.A *ᵥ q.2)
  left_inv m := by
    set q := (hP.2 _ (neg_inv_mem_dual F m)).exists.choose
    have hq := (hP.2 _ (neg_inv_mem_dual F m)).exists.choose_spec
    have hk := (hP.1 q.1.1 q.1.2).choose_spec
    set M := F.A.map (Int.cast : ℤ → ℝ)
    apply funext; intro i
    have h1 : M *ᵥ (-(M⁻¹ *ᵥ fun i ↦ (m i : ℝ))) = M *ᵥ (q.1.1 + fun i ↦ (q.2 i : ℝ)) := by
      rw [← hq]
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_detM F), one_mulVec, mulVec_add, hk,
      intVec_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.neg_apply, Pi.add_apply] at h2
    have : -(m i : ℝ) = (((hP.1 q.1.1 q.1.2).choose i + (F.A *ᵥ q.2) i : ℤ) : ℝ) := by
      push_cast; linarith
    have h3 : -m i = (hP.1 q.1.1 q.1.2).choose i + (F.A *ᵥ q.2) i := by exact_mod_cast this
    simp only [Pi.neg_apply, Pi.add_apply]; linarith
  right_inv q := by
    set m := -((hP.1 q.1.1 q.1.2).choose + F.A *ᵥ q.2)
    have hk := (hP.1 q.1.1 q.1.2).choose_spec
    set M := F.A.map (Int.cast : ℤ → ℝ)
    have hμ : -(M⁻¹ *ᵥ fun i ↦ (m i : ℝ)) = q.1.1 + fun i ↦ (q.2 i : ℝ) := by
      have e : (fun i ↦ (m i : ℝ)) = -(M *ᵥ (q.1.1 + fun i ↦ (q.2 i : ℝ))) := by
        rw [mulVec_add, hk, intVec_mulVec]; funext i; simp [m]
      rw [e, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnit_detM F), one_mulVec]
    have huniq := (hP.2 _ (neg_inv_mem_dual F m)).unique
      (hP.2 _ (neg_inv_mem_dual F m)).exists.choose_spec (by rw [hμ])
    exact huniq

private lemma dualEquiv_spec (F : IndefForm r) {P : Finset (Fin r → ℝ)} (hP : IsDualReps F.A P)
    (q : P × (Fin r → ℤ)) :
    -((F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i ↦ (((dualEquiv F hP).symm q) i : ℝ)) =
      q.1.1 + fun i ↦ (q.2 i : ℝ) := by
  have h := (dualEquiv F hP).apply_symm_apply q
  set m := (dualEquiv F hP).symm q
  have hq := (hP.2 _ (neg_inv_mem_dual F m)).exists.choose_spec
  have e : (dualEquiv F hP) m = (hP.2 _ (neg_inv_mem_dual F m)).exists.choose := rfl
  rw [e] at h
  rw [h] at hq
  exact hq


set_option maxHeartbeats 2000000 in
/-- The `S`-law in characteristic form, for `c₁, c₂ ∈ C_Q`. -/
private lemma Slaw_core (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (a b : Fin r → ℝ) {P : Finset (Fin r → ℝ)} (hP : IsDualReps F.A P) :
    indefTheta F.A c₁ c₂ (-b) a (-1 / τ) =
      I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
        cexp (-2 * π * I * (F.B a b : ℂ)) * ∑ p ∈ P, indefTheta F.A c₁ c₂ (a + p) b τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  set τ' := -1 / τ
  have hτ' : 0 < τ'.im := by
    rw [show τ'.im = τ.im / Complex.normSq τ by simp [τ', Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  obtain ⟨-, -, -, ε₀, hε₀, hbd⟩ := indefWeight_bound F hc₀ hc₁ hc₂
  set M := F.A.map (Int.cast : ℤ → ℝ)
  set K := I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r
  set f : (Fin r → ℝ) → ℂ := fun x ↦ indefWeight F.A c₁ c₂ x τ' *
    cexp (2 * π * I * (F.Q x : ℂ) * τ' + 2 * π * I * (F.B x a : ℂ))
  have hfc : Continuous f := by
    have hQ : Continuous fun x : Fin r → ℝ ↦ F.Q x :=
      continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
    have hB : Continuous fun x : Fin r → ℝ ↦ F.B x a :=
      continuous_id.dotProduct continuous_const
    exact (continuous_weight F hq₁ hq₂ τ').mul ((((continuous_const.mul
      (Complex.continuous_ofReal.comp hQ)).mul continuous_const).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hB))).cexp)
  have hfb : ∀ x, ‖f x‖ ≤ 4 * Real.exp (-(2 * π * ε₀ * τ'.im) * ‖x‖ ^ 2) := by
    intro x
    rw [norm_mul, norm_cexp_theta]
    refine (hbd x τ' hτ').trans_eq ?_
    ring_nf
  -- the Fourier coefficients and their summability
  set α : (Fin r → ℤ) → (Fin r → ℝ) := fun m ↦ a - M⁻¹ *ᵥ fun i ↦ (m i : ℝ)
  have hfhat : ∀ m : Fin r → ℤ, ∫ x : Fin r → ℝ, f x *
      cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ)) =
      K * indefWeight F.A c₁ c₂ (α m) τ * cexp (2 * π * I * (F.Q (α m) : ℂ) * τ) :=
    fun m ↦ fourier_coeff_S F hc₀ hc₁ hc₂ hτ a m
  obtain ⟨KA, hKA, hKAle⟩ := norm_le_mul_norm_A F
  set c := 2 * π * ε₀ * τ.im
  have hc : 0 < c := by positivity
  have hsum : Summable fun m : Fin r → ℤ ↦ ‖∫ x : Fin r → ℝ, f x *
      cexp (-2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ x : ℝ) : ℂ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_exp_neg_norm (r := r) (div_pos hc hKA)).mul_left
        (‖K‖ * 4 * Real.exp c * Real.exp (c * ‖a‖)))
    have hQn : ‖cexp (2 * π * I * (F.Q (α m) : ℂ) * τ)‖ = Real.exp (-2 * π * F.Q (α m) * τ.im) := by
      have := norm_cexp_theta (F.Q (α m)) 0 τ
      simpa using this
    rw [hfhat, norm_mul, norm_mul, hQn, mul_assoc ‖K‖]
    have h1 := hbd (α m) τ hτ
    have h2 := exp_quad_le hε₀ hτ le_rfl ‖α m‖ (norm_nonneg _)
    have h3 : ‖(fun i ↦ (m i : ℝ))‖ / KA - ‖a‖ ≤ ‖α m‖ := by
      have h4 := hKAle (fun i ↦ (m i : ℝ))
      have h5 : ‖M⁻¹ *ᵥ fun i ↦ (m i : ℝ)‖ ≤ ‖α m‖ + ‖a‖ := by
        calc ‖M⁻¹ *ᵥ fun i ↦ (m i : ℝ)‖ = ‖a - α m‖ := by simp [α]
          _ ≤ ‖a‖ + ‖α m‖ := norm_sub_le _ _
          _ = ‖α m‖ + ‖a‖ := add_comm _ _
      have h7 : ‖(fun i ↦ (m i : ℝ))‖ / KA ≤ ‖M⁻¹ *ᵥ fun i ↦ (m i : ℝ)‖ := by
        rw [div_le_iff₀ hKA]; linarith
      linarith
    have h6 : Real.exp (-(2 * π * ε₀ * τ.im) * ‖α m‖) ≤
        Real.exp (c * ‖a‖) * Real.exp (-(c / KA) * ‖fun i ↦ (m i : ℝ)‖) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left h3 hc.le
      simp only [c] at this ⊢
      have e : 2 * π * ε₀ * τ.im * (‖(fun i ↦ (m i : ℝ))‖ / KA - ‖a‖) =
          2 * π * ε₀ * τ.im / KA * ‖(fun i ↦ (m i : ℝ))‖ - 2 * π * ε₀ * τ.im * ‖a‖ := by
        field_simp
      rw [e] at this
      linarith
    calc ‖K‖ * (‖indefWeight F.A c₁ c₂ (α m) τ‖ * Real.exp (-2 * π * F.Q (α m) * τ.im))
        ≤ ‖K‖ * (4 * Real.exp (-2 * π * ε₀ * τ.im * ‖α m‖ ^ 2)) := by gcongr
      _ ≤ ‖K‖ * (4 * (Real.exp (2 * π * ε₀ * τ.im) *
          Real.exp (-(2 * π * ε₀ * τ.im) * ‖α m‖))) := by gcongr
      _ ≤ ‖K‖ * (4 * (Real.exp c * (Real.exp (c * ‖a‖) *
          Real.exp (-(c / KA) * ‖fun i ↦ (m i : ℝ)‖)))) := by gcongr
      _ = _ := by ring
  -- Poisson summation
  have hpois := poisson_summation_rdim hfc (C := 4) (ε := 2 * π * ε₀ * τ'.im) (by positivity)
    hfb hsum (-b)
  have hLHS : indefTheta F.A c₁ c₂ (-b) a τ' = ∑' n : Fin r → ℤ, f (-b + fun i ↦ (n i : ℝ)) := rfl
  rw [hLHS, hpois]
  simp_rw [hfhat]
  set G : (Fin r → ℤ) → ℂ := fun m ↦ K * indefWeight F.A c₁ c₂ (α m) τ *
    cexp (2 * π * I * (F.Q (α m) : ℂ) * τ) *
    cexp (2 * π * I * (((fun i ↦ (m i : ℝ)) ⬝ᵥ -b : ℝ) : ℂ))
  have hunit : ∀ x : ℝ, ‖cexp (2 * π * I * (x : ℂ))‖ = 1 := by
    intro x; rw [Complex.norm_exp]; simp
  have hG : Summable G := by
    refine Summable.of_norm (hsum.congr fun m ↦ ?_)
    symm
    simp only [G]
    rw [norm_mul (K * indefWeight F.A c₁ c₂ (α m) τ * cexp (2 * π * I * (F.Q (α m) : ℂ) * τ)),
      hunit, mul_one, hfhat]
  -- regroup along `ℤ^r ≃ P × ℤ^r`
  set e := dualEquiv F hP
  have hα : ∀ q : P × (Fin r → ℤ), α (e.symm q) = a + (q.1.1 + fun i ↦ (q.2 i : ℝ)) := by
    intro q
    simp only [α]
    rw [sub_eq_add_neg, dualEquiv_spec F hP q]
  have hm : ∀ q : P × (Fin r → ℤ), ((fun i ↦ ((e.symm q) i : ℝ)) ⬝ᵥ -b) =
      F.B (q.1.1 + fun i ↦ (q.2 i : ℝ)) b := by
    intro q
    have h1 : (fun i ↦ ((e.symm q) i : ℝ)) = -(M *ᵥ (q.1.1 + fun i ↦ (q.2 i : ℝ))) := by
      rw [← dualEquiv_spec F hP q, mulVec_neg, neg_neg, mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_detM F), one_mulVec]
    rw [h1, neg_dotProduct, dotProduct_neg, neg_neg]
    have hs : Mᵀ = M := by simp only [M]; rw [← transpose_map, F.isSymm.eq]
    change _ = _ ⬝ᵥ (M *ᵥ b)
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  rw [← e.symm.tsum_eq]
  have hG' : Summable fun q ↦ G (e.symm q) := (e.symm.summable_iff).2 hG
  rw [hG'.tsum_prod' fun p ↦ hG'.prod_factor p, tsum_fintype, Finset.mul_sum]
  rw [← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [indefTheta, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [G]
  rw [hα (p, n), hm (p, n)]
  simp only
  rw [show a + (p.1 + fun i ↦ (n i : ℝ)) = (a + p.1) + fun i ↦ (n i : ℝ) by abel]
  have hBs : F.B ((a + p.1) + fun i ↦ (n i : ℝ)) b =
      F.B a b + F.B (p.1 + fun i ↦ (n i : ℝ)) b := by
    rw [add_assoc, B_add_left]
  change _ = _ * (indefWeight F.A c₁ c₂ ((a + p.1) + fun i ↦ (n i : ℝ)) τ *
    cexp (2 * π * I * (F.Q ((a + p.1) + fun i ↦ (n i : ℝ)) : ℂ) * τ +
      2 * π * I * (F.B ((a + p.1) + fun i ↦ (n i : ℝ)) b : ℂ)))
  rw [hBs]
  push_cast
  rw [show ∀ x y z : ℂ, cexp (x + 2 * π * I * (y + z)) = cexp x * cexp (2 * π * I * y) *
    cexp (2 * π * I * z) from fun x y z ↦ by rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf]
  have h1 : cexp (-2 * π * I * (F.B a b : ℂ)) * cexp (2 * π * I * (F.B a b : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (-(K * indefWeight F.A c₁ c₂ (a + p.1 + fun i ↦ (n i : ℝ)) τ) *
    cexp (2 * π * I * (F.Q (a + p.1 + fun i ↦ (n i : ℝ)) : ℂ) * τ) *
    cexp (2 * π * I * (F.B (p.1 + fun i ↦ (n i : ℝ)) b : ℂ))) * h1


private lemma charA_mk (a b : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    charA (fun i ↦ (a i : ℂ) * τ + (b i : ℂ)) τ = a := by
  funext i; simp only [charA]; simp; field_simp

private lemma charB_mk (a b : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    charB (fun i ↦ (a i : ℂ) * τ + (b i : ℂ)) τ = b := by
  funext i; simp only [charB]
  simp [mul_im, mul_re, conj_re, conj_im]
  field_simp; ring

private lemma QC_affine (F : IndefForm r) (x y : Fin r → ℝ) (τ : ℂ) :
    quadFormC F.A (fun i ↦ (x i : ℂ) * τ + (y i : ℂ)) =
      (F.Q x : ℂ) * τ ^ 2 + (F.B x y : ℂ) * τ + (F.Q y : ℂ) := by
  set X : Fin r → ℂ := fun i ↦ ((x i : ℝ) : ℂ)
  set Y : Fin r → ℂ := fun i ↦ ((y i : ℝ) : ℂ)
  have e : (fun i ↦ (x i : ℂ) * τ + (y i : ℂ)) = τ • X + Y := by
    funext i; simp [X, Y, mul_comm]
  have hXX : bilinFormC F.A X X = (F.B x x : ℂ) := BC_ofReal F.A x x
  have hXY : bilinFormC F.A X Y = (F.B x y : ℂ) := BC_ofReal F.A x y
  have hYX : bilinFormC F.A Y X = (F.B x y : ℂ) := by
    rw [BC_ofReal]; congr 1; exact B_comm F y x
  have hYY : bilinFormC F.A Y Y = (F.B y y : ℂ) := BC_ofReal F.A y y
  rw [e, QC_eq, BC_add_left, BC_add_right, BC_add_right, BC_smul_right, BC_smul_right,
    BC_comm F (τ • X) X, BC_comm F (τ • X) Y, BC_smul_right, BC_smul_right, hXX, hYX, hYY,
    B_self, B_self]
  push_cast; ring


set_option maxHeartbeats 1000000 in
/-- The `S`-law (`z`-form) for `c₁, c₂ ∈ C_Q`. -/
private lemma Slaw_cones (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    (a b : Fin r → ℝ) {P : Finset (Fin r → ℝ)} (hP : IsDualReps F.A P) :
    indefThetaZ F.A c₁ c₂ (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ) (-1 / τ) =
      I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
        ∑ p ∈ P, cexp (2 * π * I * quadFormC F.A
          (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) / τ) *
          indefThetaZ F.A c₁ c₂ (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hz' : (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ) =
      fun i ↦ (((-b) i : ℝ) : ℂ) * (-1 / τ) + ((a i : ℝ) : ℂ) := by
    funext i; simp only [Pi.neg_apply, Complex.ofReal_neg]; field_simp; ring
  have hzp : ∀ p : Fin r → ℝ, (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) =
      fun i ↦ (((a + p) i : ℝ) : ℂ) * τ + ((b i : ℝ) : ℂ) := by
    intro p; funext i; simp only [Pi.add_apply, Complex.ofReal_add]; ring
  rw [hz', indefThetaZ_eq F c₁ c₂ _ hτ', charA_mk _ _ hτ', charB_mk _ _ hτ',
    Slaw_core F hc₀ hc₁ hc₂ hτ a b hP]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hzp p, indefThetaZ_eq F c₁ c₂ _ hτ, charA_mk _ _ hτ, charB_mk _ _ hτ, QC_affine]
  have hQb : F.Q (-b) = F.Q b := by rw [show -b = (-1 : ℝ) • b by simp, Q_smul]; ring
  have hBba : F.B (-b) a = -F.B a b := by
    rw [show -b = (-1 : ℝ) • b by simp, B_smul_left, B_comm F b a]; ring
  rw [hQb, hBba]
  have hexp : -2 * π * I * (F.Q b : ℂ) * (-1 / τ) - 2 * π * I * ((-F.B a b : ℝ) : ℂ) +
      -2 * π * I * (F.B a b : ℂ) =
      2 * π * I * ((F.Q (a + p) : ℂ) * τ ^ 2 + (F.B (a + p) b : ℂ) * τ + (F.Q b : ℂ)) / τ +
        (-2 * π * I * (F.Q (a + p) : ℂ) * τ - 2 * π * I * (F.B (a + p) b : ℂ)) := by
    push_cast; field_simp; ring
  have e1 := congrArg cexp hexp
  rw [Complex.exp_add, Complex.exp_add] at e1
  linear_combination (I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
    indefTheta F.A c₁ c₂ (a + p) b τ) * e1


/-- `B(c, p) ∈ ℤ` for a cusp `c` and `p ∈ A⁻¹ℤ^r`. -/
private lemma B_cusp_dual_int (F : IndefForm r) {c₀ c p : Fin r → ℝ} (hc : c ∈ cuspSQ F.A c₀)
    (hp : p ∈ dualLattice F.A) : ∃ k : ℤ, F.B c p = k := by
  obtain ⟨v, hv, -, -, -⟩ := hc
  obtain ⟨m, hm⟩ := hp
  refine ⟨∑ i, v i * m i, ?_⟩
  change c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ) *ᵥ p) = _
  rw [hm]; simp only [dotProduct, hv]; push_cast; rfl

private lemma admissibleR_add_dual (F : IndefForm r) {c₀ c x p : Fin r → ℝ}
    (hc : c ∈ coneCQbar F.A c₀) (hx : x ∈ admissibleR F.A c) (hp : p ∈ dualLattice F.A) :
    x + p ∈ admissibleR F.A c := by
  rcases hc with hc | hc
  · have hq : quadForm F.A c < 0 := hc.1
    simp [admissibleR, hq]
  · have hq : ¬ quadForm F.A c < 0 := by obtain ⟨v, -, -, h, -⟩ := hc; rw [h]; exact lt_irrefl 0
    simp only [admissibleR, hq, ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨k, hk⟩ := B_cusp_dual_int F hc hp
    intro n hn
    apply hx (n - k)
    have : bilinForm F.A c (x + p) = bilinForm F.A c x + bilinForm F.A c p := B_add_right F c x p
    change F.B c p = k at hk
    change bilinForm F.A c p = k at hk
    push_cast; linarith

private lemma admissibleR_neg (F : IndefForm r) {c₀ c x : Fin r → ℝ}
    (hc : c ∈ coneCQbar F.A c₀) (hx : x ∈ admissibleR F.A c) : -x ∈ admissibleR F.A c := by
  rcases hc with hc | hc
  · have hq : quadForm F.A c < 0 := hc.1
    simp [admissibleR, hq]
  · have hq : ¬ quadForm F.A c < 0 := by obtain ⟨v, -, -, h, -⟩ := hc; rw [h]; exact lt_irrefl 0
    simp only [admissibleR, hq, ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
    intro n hn
    apply hx (-n)
    have : bilinForm F.A c (-x) = -bilinForm F.A c x := by
      simp [bilinForm, mulVec_neg, dotProduct_neg]
    push_cast; linarith

private lemma mem_domainD_mk (F : IndefForm r) {c x y : Fin r → ℝ} {τ : ℂ} (hτ : 0 < τ.im)
    (hx : x ∈ admissibleR F.A c) :
    (fun i ↦ (x i : ℂ) * τ + (y i : ℂ), τ) ∈ domainD F.A c :=
  ⟨hτ, by rw [charA_mk x y hτ]; exact hx⟩

/-- `ϑ^{d₁,d₂} = ϑ^{c₀,d₂} - ϑ^{c₀,d₁}` (cocycle with the reference vector `c₀ ∈ C_Q`). -/
private lemma theta_split (F : IndefForm r) {c₀ d₁ d₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hd₁ : d₁ ∈ coneCQbar F.A c₀) (hd₂ : d₂ ∈ coneCQbar F.A c₀) {w : Fin r → ℂ} {τ : ℂ}
    (hw : (w, τ) ∈ domainD F.A d₁ ∩ domainD F.A d₂) :
    indefThetaZ F.A d₁ d₂ w τ = indefThetaZ F.A c₀ d₂ w τ - indefThetaZ F.A c₀ d₁ w τ := by
  have hc₀C : c₀ ∈ coneCQ F.A c₀ := ⟨hc₀, by change F.B c₀ c₀ < 0; rw [B_self]; linarith⟩
  have hD0 : (w, τ) ∈ domainD F.A c₀ := ⟨hw.1.1, by simp [admissibleR, show quadForm F.A c₀ < 0 from hc₀]⟩
  have k1 := (indefThetaZ_cocycle F hc₀ hd₁ (Or.inl hc₀C) hd₂).2 (w, τ) ⟨⟨hw.1, hD0⟩, hw.2⟩
  have k2 := (indefThetaZ_cocycle F hc₀ hd₁ (Or.inl hc₀C) hd₂).1 (w, τ) ⟨hw.1, hD0⟩
  have k3 := (indefThetaZ_cocycle F hc₀ hd₁ hd₂ hd₂).1 (w, τ) ⟨hw.1, hw.2⟩
  simp only at k1 k2 k3
  linear_combination k2 + k3 - k1


private lemma c₀_mem (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0) :
    c₀ ∈ coneCQ F.A c₀ := ⟨hc₀, by change F.B c₀ c₀ < 0; rw [B_self]; linarith⟩

private lemma charA_div (a b : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    charA (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ) (-1 / τ) = -b := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hz' : (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ) =
      fun i ↦ (((-b) i : ℝ) : ℂ) * (-1 / τ) + ((a i : ℝ) : ℂ) := by
    funext i; simp only [Pi.neg_apply, Complex.ofReal_neg]; field_simp; ring
  rw [hz', charA_mk _ _ hτ']

private lemma charA_shift (a b p : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    charA (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) τ = a + p := by
  have e : (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) =
      fun i ↦ (((a + p) i : ℝ) : ℂ) * τ + ((b i : ℝ) : ℂ) := by
    funext i; simp only [Pi.add_apply, Complex.ofReal_add]; ring
  rw [e, charA_mk _ _ hτ]

/-- The `S`-law for the pair `(c₀, d)`, `d ∈ C̄_Q`. -/
private lemma Slaw_pair (F : IndefForm r) {c₀ d : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hd : d ∈ coneCQbar F.A c₀) {τ : ℂ} (hτ : 0 < τ.im) {a b : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A d) (hb : b ∈ admissibleR F.A d)
    {P : Finset (Fin r → ℝ)} (hP : IsDualReps F.A P) :
    indefThetaZ F.A c₀ d (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ) (-1 / τ) =
      I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
        ∑ p ∈ P, cexp (2 * π * I * quadFormC F.A
          (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) / τ) *
          indefThetaZ F.A c₀ d (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) τ := by
  have hc₀C := c₀_mem F hc₀
  rcases hd with hd | hd
  · exact Slaw_cones F hc₀ hc₀C hd hτ a b hP
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hdbar : d ∈ coneCQbar F.A c₀ := Or.inr hd
  have hD1 : (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ, -1 / τ) ∈ domainD F.A d :=
    ⟨hτ', by rw [charA_div a b hτ]; exact admissibleR_neg F hdbar hb⟩
  have hD2 : ∀ p ∈ P, (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ, τ) ∈
      domainD F.A d := fun p hp ↦
    ⟨hτ, by rw [charA_shift a b p hτ]; exact admissibleR_add_dual F hdbar ha (hP.1 p hp)⟩
  obtain ⟨hmem, hL⟩ := indefThetaZ_boundary F hc₀ hc₀C hd hc₀C hD1
  have hR : Tendsto (fun t : ℝ ↦ I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
      ∑ p ∈ P, cexp (2 * π * I * quadFormC F.A
        (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) / τ) *
        indefThetaZ F.A c₀ (d + t • c₀) (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) τ)
      (𝓝[>] 0) (𝓝 (I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
      ∑ p ∈ P, cexp (2 * π * I * quadFormC F.A
        (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) / τ) *
        indefThetaZ F.A c₀ d (fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) + (p i : ℂ) * τ) τ)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun p hp ↦ Tendsto.const_mul _ ?_)
    exact (indefThetaZ_boundary F hc₀ hc₀C hd hc₀C (hD2 p hp)).2
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Slaw_cones F hc₀ hc₀C (hmem t ht) hτ a b hP).symm

/-! ## Row 4.4.6 (`p3:prop:Slaw`) -/

/-- **Proposition 4.4.6** (`p3:prop:Slaw`, Zwegers 2.7, the `S`-law). Let `c₁, c₂ ∈ C̄_Q`,
`τ ∈ ℍ` and `z = a τ + b` with `a, b ∈ R(c₁) ∩ R(c₂)` (i.e. `(z, τ) ∈ D'(c₁) ∩ D'(c₂)`). The
summand `e^{2πi Q(z + pτ)/τ} ϑ(z + pτ; τ)` is unchanged under `p ↦ p + λ`, `λ ∈ ℤ^r`, and for
every set `P` of representatives of `A⁻¹ℤ^r / ℤ^r`,
`ϑ(z/τ; -1/τ) = i/√(-det A) · (-iτ)^{r/2} ∑_{p ∈ P} e^{2πi Q(z + pτ)/τ} ϑ(z + pτ; τ)`. -/
theorem indefTheta_Slaw (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {τ : ℂ} (hτ : 0 < τ.im)
    {a b : Fin r → ℝ} (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂)
    (hb : b ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) :
    let z : Fin r → ℂ := fun i ↦ (a i : ℂ) * τ + (b i : ℂ)
    let summand : (Fin r → ℝ) → ℂ := fun p ↦
      cexp (2 * π * I * quadFormC F.A (fun i ↦ z i + (p i : ℂ) * τ) / τ) *
        indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (p i : ℂ) * τ) τ
    (∀ p ∈ dualLattice F.A, ∀ lam : Fin r → ℤ,
      summand (p + fun i ↦ (lam i : ℝ)) = summand p) ∧
    ∀ P : Finset (Fin r → ℝ), IsDualReps F.A P →
      indefThetaZ F.A c₁ c₂ (fun i ↦ z i / τ) (-1 / τ) =
        I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
          ∑ p ∈ P, summand p := by
  intro z summand
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  -- domain memberships
  have hDp : ∀ p ∈ dualLattice F.A, (fun i ↦ z i + (p i : ℂ) * τ, τ) ∈
      domainD F.A c₁ ∩ domainD F.A c₂ := fun p hp ↦
    ⟨⟨hτ, by rw [charA_shift a b p hτ]; exact admissibleR_add_dual F hc₁ ha.1 hp⟩,
     ⟨hτ, by rw [charA_shift a b p hτ]; exact admissibleR_add_dual F hc₂ ha.2 hp⟩⟩
  refine ⟨fun p hp lam ↦ ?_, fun P hP ↦ ?_⟩
  · -- periodicity, from the elliptic transformation law with `μ = 0`
    set w : Fin r → ℂ := fun i ↦ z i + (p i : ℂ) * τ
    have hw : (fun i ↦ z i + (((p + fun i ↦ (lam i : ℝ)) i : ℝ) : ℂ) * τ) =
        fun i ↦ w i + (lam i : ℂ) * τ + (((0 : Fin r → ℝ) i : ℝ) : ℂ) := by
      funext i; simp only [w, Pi.add_apply, Pi.zero_apply, Complex.ofReal_add,
        Complex.ofReal_zero, Complex.ofReal_intCast]; ring
    have h0 : (0 : Fin r → ℝ) ∈ dualLattice F.A := ⟨0, by funext i; simp⟩
    have hDw : (w, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂ := hDp p hp
    have hell := indefThetaZ_elliptic F hc₀ hc₁ hc₂ hDw lam h0
    have hQ : quadFormC F.A (fun i ↦ w i + (lam i : ℂ) * τ + (((0 : Fin r → ℝ) i : ℝ) : ℂ)) =
        quadFormC F.A w + τ * bilinFormC F.A w (fun i ↦ (lam i : ℂ)) +
          τ ^ 2 * (F.Q (fun i ↦ (lam i : ℝ)) : ℂ) := by
      have e : (fun i ↦ w i + (lam i : ℂ) * τ + (((0 : Fin r → ℝ) i : ℝ) : ℂ)) =
          w + τ • fun i ↦ (((fun i ↦ (lam i : ℝ)) i : ℝ) : ℂ) := by
        funext i; simp [mul_comm]
      rw [e, QC_eq, QC_eq, BC_add_left, BC_add_right, BC_add_right, BC_smul_right,
        BC_smul_right, BC_comm F (τ • _) w, BC_comm F (τ • _) _, BC_smul_right, BC_smul_right,
        BC_ofReal]
      have : bilinFormC F.A w (fun i ↦ (((fun i ↦ (lam i : ℝ)) i : ℝ) : ℂ)) =
          bilinFormC F.A w (fun i ↦ (lam i : ℂ)) := by
        congr 1
      rw [this, show F.Q (fun i ↦ (lam i : ℝ)) = 1 / 2 * bilinForm F.A (fun i ↦ (lam i : ℝ))
        (fun i ↦ (lam i : ℝ)) from rfl]
      push_cast; ring
    change cexp (2 * π * I * quadFormC F.A
        (fun i ↦ z i + (((p + fun i ↦ (lam i : ℝ)) i : ℝ) : ℂ) * τ) / τ) *
        indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (((p + fun i ↦ (lam i : ℝ)) i : ℝ) : ℂ) * τ) τ =
      cexp (2 * π * I * quadFormC F.A w / τ) * indefThetaZ F.A c₁ c₂ w τ
    rw [hw, hell, hQ, ← mul_assoc, ← Complex.exp_add]
    clear_value w
    congr 2
    field_simp
    ring
  · -- reduce to pairs `(c₀, d)`
    have hz : (fun i ↦ z i / τ) = fun i ↦ ((a i : ℂ) * τ + (b i : ℂ)) / τ := rfl
    have hL : (fun i ↦ z i / τ, -1 / τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂ :=
      ⟨⟨hτ', by rw [hz, charA_div a b hτ]; exact admissibleR_neg F hc₁ hb.1⟩,
       ⟨hτ', by rw [hz, charA_div a b hτ]; exact admissibleR_neg F hc₂ hb.2⟩⟩
    rw [theta_split F hc₀ hc₁ hc₂ hL, hz, Slaw_pair F hc₀ hc₂ hτ ha.2 hb.2 hP,
      Slaw_pair F hc₀ hc₁ hτ ha.1 hb.1 hP, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    change _ = cexp _ * indefThetaZ F.A c₁ c₂ (fun i ↦ z i + (p i : ℂ) * τ) τ
    rw [theta_split F hc₀ hc₁ hc₂ (hDp p (hP.1 p hp)), mul_sub]

end MockTheta.IndefiniteTheta
