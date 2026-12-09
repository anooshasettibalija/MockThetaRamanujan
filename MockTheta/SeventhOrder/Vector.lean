import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.Ambient
import MockTheta.LerchSums.Rab
import MockTheta.SeventhOrder.Defs
import MockTheta.SeventhOrder.Indef
import MockTheta.SeventhOrder.Eval
import MockTheta.IndefiniteTheta.CharForm

/-!
# The vector-valued picture and modularity

Chapter 5 of the TeX: The Seventh Order Mock Theta Functions.
TeX sections: §5.7 The vector-valued picture and modularity.

The vector-valued functions `F₇, H₇, G₇, g₇`, the normalisation of `g₇`, the splitting `F₇ = H₇ + G₇`,
the `T`-transformation, the reduction to a basis of three theta functions, the real symmetric involution
`M₇`, the `S`-transformation, and Zwegers' Proposition 4.5 (`H₇` is smooth, satisfies the weight-`1/2`
`T`- and `S`-laws and is an eigenfunction of `Ω_{1/2}` with eigenvalue `3/16`; `G₇` is bounded at the
rational cusps).

## Main declarations
* `MockTheta.SeventhOrder.F7`, `MockTheta.SeventhOrder.H7`, `MockTheta.SeventhOrder.G7`, `MockTheta.SeventhOrder.g7` — Definition
  `p4:def:vectors`.
* `MockTheta.SeventhOrder.g7_normalisation` — Lemma `p4:lem:g7norm`.
* `MockTheta.SeventhOrder.F7_eq_H7_add_G7` — Theorem `p4:thm:split`: `F₇ = H₇ + G₇`.
* `MockTheta.SeventhOrder.vth7_T`, `MockTheta.SeventhOrder.H7_T` — Lemma `p4:lem:T7`.
* `MockTheta.SeventhOrder.vth7_basis` — Lemma `p4:lem:basis`.
* `MockTheta.SeventhOrder.M7`, `MockTheta.SeventhOrder.M7_sq` — Definition `p4:def:M7`, Lemma `p4:lem:M7`.
* `MockTheta.SeventhOrder.vth7_S`, `MockTheta.SeventhOrder.H7_S` — Proposition `p4:prop:S7`.
* `MockTheta.SeventhOrder.H7_modular`, `MockTheta.SeventhOrder.G7_bounded` — Proposition `p4:prop:45`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `5.7.1`, `5.7.2`, `5.7.3`,
`5.7.4`, `5.7.6`, `5.7.7`, `5.7.8`, `5.7.9`, `5.7.10`.
-/

namespace MockTheta.SeventhOrder

open Complex Real Matrix
open scoped ContDiff
open MockTheta.LerchSums (unaryTheta Rab casimirHalf)
open MockTheta.LerchSums (sqrtBranch)

/-! ### Row 5.7.1: The vector-valued functions `F₇`, `H₇`, `G₇`, `g₇` (`p4:def:vectors`) -/

/-- **Definition 5.7.1** (`p4:def:vectors`). Vector of seventh-order mock theta functions
`F₇(τ) = (q^{-1/168} ℱ₀(q), q^{47/168} ℱ₂(q), q^{-25/168} ℱ₁(q))ᵀ`. -/
noncomputable def F7 (τ : ℂ) : Fin 3 → ℂ :=
  let q : ℂ := cexp (2 * π * I * τ)
  ![cexp (2 * π * I * (-1 / 168 : ℂ) * τ) * F0 q,
    cexp (2 * π * I * (47 / 168 : ℂ) * τ) * F2 q,
    cexp (2 * π * I * (-25 / 168 : ℂ) * τ) * F1 q]

/-- **Definition 5.7.1** (`p4:def:vectors`). Modular completion vector
`H₇(τ) = (ζ₁₄⁻¹ / (2 η(τ))) (ϑ[1, 1](τ), ϑ[3, 5](τ), ϑ[5, 3](τ))ᵀ`. -/
noncomputable def H7 (τ : ℂ) : Fin 3 → ℂ :=
  (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) •
    ![vth7 1 1 τ, vth7 3 5 τ, vth7 5 3 τ]

/-- **Definition 5.7.1** (`p4:def:vectors`). Non-holomorphic correction vector `G₇(τ)`. -/
noncomputable def G7 (τ : ℂ) : Fin 3 → ℂ :=
  -![zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
       zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * τ),
     zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
       zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ),
     zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
       zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ)]

/-- **Definition 5.7.1** (`p4:def:vectors`). Weight-3/2 shadow vector `g₇(τ)`. -/
noncomputable def g7 (τ : ℂ) : Fin 3 → ℂ :=
  ![zeta 84 ^ (-13 : ℤ) * unaryTheta (13 / 42) (1 / 2) (21 * τ) +
      zeta 84 * unaryTheta (41 / 42) (1 / 2) (21 * τ),
    zeta 84 ^ (73 : ℤ) * unaryTheta (11 / 42) (1 / 2) (21 * τ) +
      zeta 84 ^ (59 : ℤ) * unaryTheta (25 / 42) (1 / 2) (21 * τ),
    zeta 84 ^ (61 : ℤ) * unaryTheta (23 / 42) (1 / 2) (21 * τ) +
      zeta 84 ^ (47 : ℤ) * unaryTheta (37 / 42) (1 / 2) (21 * τ)]

/-- Diagonal `T`-multiplier `diag(ζ₁₆₈⁻¹, ζ₁₆₈⁴⁷, ζ₁₆₈⁻²⁵)` for `F₇` and `H₇`. -/
noncomputable def T7Diag : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![zeta 168 ^ (-1 : ℤ), zeta 168 ^ (47 : ℤ), zeta 168 ^ (-25 : ℤ)]

/-! ### Row 5.7.2: Normalisation of `g₇` (`p4:lem:g7norm`) -/

private lemma zeta_zpow (n : ℕ) (k : ℤ) : zeta n ^ k = cexp (2 * π * I * k / n) := by
  unfold zeta; rw [← Complex.exp_int_mul]; ring_nf

private lemma g7_coeff₁ : zeta 84 ^ (73 : ℤ) = zeta 84 ^ (29 : ℤ) *
    (cexp (2 * π * I * ((11 / 42 : ℝ) : ℂ)) * cexp (2 * π * I * ((11 / 42 : ℝ) : ℂ))) := by
  rw [zeta_zpow, zeta_zpow, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma g7_coeff₂ : zeta 84 ^ (59 : ℤ) = zeta 84 ^ (-41 : ℤ) *
    (cexp (2 * π * I * ((25 / 42 : ℝ) : ℂ)) * cexp (2 * π * I * ((25 / 42 : ℝ) : ℂ))) := by
  rw [zeta_zpow, zeta_zpow, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma g7_coeff₃ :
    zeta 84 ^ (61 : ℤ) = zeta 28 ^ (5 : ℤ) * cexp (2 * π * I * ((23 / 42 : ℝ) : ℂ)) := by
  rw [zeta_zpow, zeta_zpow, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma g7_coeff₄ :
    zeta 84 ^ (47 : ℤ) = zeta 28 ^ (-9 : ℤ) * cexp (2 * π * I * ((37 / 42 : ℝ) : ℂ)) := by
  rw [zeta_zpow, zeta_zpow, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Lemma 5.7.2** (`p4:lem:g7norm`). Shift law `g_{a, b + 1} = e^{2πi a} g_{a, b}` and
equivalent expressions for the second and third components of `g₇(τ)`. -/
theorem g7_normalisation {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ a b : ℝ, unaryTheta a (b + 1) τ = cexp (2 * π * I * (a : ℂ)) * unaryTheta a b τ) ∧
    g7 τ 1 =
      zeta 84 ^ (29 : ℤ) * unaryTheta (11 / 42) (5 / 2) (21 * τ) +
        zeta 84 ^ (-41 : ℤ) * unaryTheta (25 / 42) (5 / 2) (21 * τ) ∧
    g7 τ 2 =
      zeta 28 ^ (5 : ℤ) * unaryTheta (23 / 42) (3 / 2) (21 * τ) +
        zeta 28 ^ (-9 : ℤ) * unaryTheta (37 / 42) (3 / 2) (21 * τ) := by
  have h21 : 0 < (21 * τ).im := by simp; linarith
  have sh := fun a b ↦ LerchSums.unaryTheta_add_one_right a b h21
  have h52 : (5 / 2 : ℝ) = 1 / 2 + 1 + 1 := by norm_num
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  refine ⟨fun a b ↦ LerchSums.unaryTheta_add_one_right a b hτ, ?_, ?_⟩
  · show zeta 84 ^ (73 : ℤ) * unaryTheta (11 / 42) (1 / 2) (21 * τ) +
        zeta 84 ^ (59 : ℤ) * unaryTheta (25 / 42) (1 / 2) (21 * τ) = _
    rw [h52]; simp only [sh]; rw [g7_coeff₁, g7_coeff₂]; ring
  · show zeta 84 ^ (61 : ℤ) * unaryTheta (23 / 42) (1 / 2) (21 * τ) +
        zeta 84 ^ (47 : ℤ) * unaryTheta (37 / 42) (1 / 2) (21 * τ) = _
    rw [h32]; simp only [sh]; rw [g7_coeff₃, g7_coeff₄]; ring

/-! ### Row 5.7.3: Splitting `F₇ = H₇ + G₇` (`p4:thm:split`) -/

/-- **Theorem 5.7.3** (`p4:thm:split`). `F₇(τ) = H₇(τ) + G₇(τ)` for all `τ ∈ ℍ`. -/
theorem F7_eq_H7_add_G7 {τ : ℂ} (hτ : 0 < τ.im) :
    F7 τ = H7 τ + G7 τ := by
  obtain ⟨h0, h1, h2⟩ := vth7_completion hτ
  funext i
  fin_cases i
  · show cexp (2 * π * I * (-1 / 168 : ℂ) * τ) * F0 (cexp (2 * π * I * τ)) = (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 1 1 τ +
      -(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * τ) +
        zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * τ))
    rw [h0]; ring
  · show cexp (2 * π * I * (47 / 168 : ℂ) * τ) * F2 (cexp (2 * π * I * τ)) = (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 3 5 τ +
      -(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * τ) +
        zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * τ))
    rw [h1]; ring
  · show cexp (2 * π * I * (-25 / 168 : ℂ) * τ) * F1 (cexp (2 * π * I * τ)) = (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta τ)) * vth7 5 3 τ +
      -(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * τ) +
        zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * τ))
    rw [h2]; ring

/-! ### Row 5.7.4: The `T`-transformation (`p4:lem:T7`) -/

section T7Aux

open MockTheta.IndefiniteTheta (IndefForm coneCQbar coneCQ admissibleR indefTheta dualLattice diagVec
  IsDualReps)

private noncomputable def F7form : IndefForm 2 where
  A := A7
  isSymm := A7_facts.2.1
  det_ne_zero := by rw [A7_facts.1]; norm_num
  exists_neg := ⟨c1, by have := A7_facts.2.2.2.2.1; unfold Q7 at this; rw [this]; norm_num⟩
  max_neg_dim := A7_facts.2.2.1

private lemma F7form_A : F7form.A = A7 := rfl

private lemma F7_hc₀ : F7form.Q c1 < 0 := by
  have := A7_facts.2.2.2.2.1; unfold Q7 at this
  show MockTheta.IndefiniteTheta.quadForm A7 c1 < 0; rw [this]; norm_num

private lemma F7_hc₁ : c1 ∈ coneCQbar F7form.A c1 := Or.inl A7_facts.2.2.2.2.2.2.2.1
private lemma F7_hc₂ : c2 ∈ coneCQbar F7form.A c1 := Or.inl A7_facts.2.2.2.2.2.2.2.2.1

private lemma F7_adm (a : Fin 2 → ℝ) : a ∈ admissibleR F7form.A c1 ∩ admissibleR F7form.A c2 := by
  rw [F7form_A, A7_facts.2.2.2.2.2.2.2.2.2.1, A7_facts.2.2.2.2.2.2.2.2.2.2.1]; trivial

private lemma vth7_eq (k j : ℤ) (τ : ℂ) :
    vth7 k j τ = indefTheta F7form.A c1 c2 (aVec k) (aVec j) τ := rfl

private lemma A7R_mulVec_e7 : (A7.map (Int.cast : ℤ → ℝ)) *ᵥ e7 = (7 : ℝ) • e7 :=
  A7_facts.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma A7_inv_diag :
    (F7form.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F7form.A = (3 / 7 : ℝ) • e7 := by
  have hdet : IsUnit (F7form.A.map (Int.cast : ℤ → ℝ)).det := by
    rw [isUnit_iff_ne_zero, F7form_A, det_fin_two]; simp [A7]; norm_num
  have hd : diagVec F7form.A = (F7form.A.map (Int.cast : ℤ → ℝ)) *ᵥ ((3 / 7 : ℝ) • e7) := by
    rw [mulVec_smul, F7form_A, A7R_mulVec_e7, smul_smul]
    ext i; fin_cases i <;> simp [diagVec, A7, e7]
  rw [hd, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]


private lemma Q7_aVec (k : ℤ) : Q7 (aVec k) = (k : ℝ) ^ 2 / 28 := by
  unfold Q7 MockTheta.IndefiniteTheta.quadForm aVec A7 e7
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma B7_e7_aVec (x : ℝ) (k : ℤ) : B7 (x • e7) (aVec k) = x * k := by
  unfold B7 MockTheta.IndefiniteTheta.bilinForm aVec A7 e7
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma aVec_add (k j : ℤ) : aVec k + aVec j = aVec (k + j) := by
  unfold aVec; rw [← add_smul]; push_cast; ring_nf

private lemma aVec_dual (l : ℤ) : ((l : ℝ) / 7) • e7 ∈ dualLattice F7form.A := by
  refine ⟨fun _ ↦ l, ?_⟩
  rw [mulVec_smul, F7form_A, A7R_mulVec_e7, smul_smul]
  ext i; fin_cases i <;> simp [e7]

private lemma zeta_zpow' (n : ℕ) (k : ℤ) : zeta n ^ k = cexp (2 * π * I * k / n) := by
  unfold zeta; rw [← Complex.exp_int_mul]; ring_nf

private lemma vth7_shift (k j l : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 k (j + 2 * l) τ = zeta 7 ^ (k * l) * vth7 k j τ := by
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_add_dual F7form F7_hc₀ F7_hc₁ F7_hc₂ (F7_adm (aVec k))
    (aVec j) (aVec_dual l) hτ
  have e : aVec j + ((l : ℝ) / 7) • e7 = aVec (j + 2 * l) := by
    unfold aVec; rw [← add_smul]; push_cast; ring_nf
  rw [e] at h
  rw [vth7_eq, h, ← vth7_eq]
  congr 1
  have hB : F7form.B (aVec k) (((l : ℝ) / 7) • e7) = k * l / 7 := by
    show B7 _ _ = _
    unfold B7 MockTheta.IndefiniteTheta.bilinForm aVec A7 e7
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hB, zeta_zpow']; congr 1; push_cast; ring

private lemma vth7_T_gen (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 k j (τ + 1) =
        cexp (-2 * π * I * (Q7 (aVec k) : ℂ) -
          π * I * (B7 ((3 / 7 : ℝ) • e7) (aVec k) : ℂ)) *
          vth7 k (k + j + 3) τ := by
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_T F7form F7_hc₀ F7_hc₁ F7_hc₂ (F7_adm (aVec k))
    (aVec j) hτ
  simp only [A7_inv_diag] at h
  have e : aVec k + aVec j + (1 / 2 : ℝ) • (3 / 7 : ℝ) • e7 = aVec (k + j + 3) := by
    unfold aVec; rw [← add_smul, smul_smul, ← add_smul]; push_cast; ring_nf
  rw [e] at h
  exact h

private lemma cexp_eq_of_int {x y : ℂ} (n : ℤ) (h : x = y + n * (2 * π * I)) : cexp x = cexp y := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma T7_ratio₁ : zeta 168 ^ (-1 : ℤ) * cexp (π * I / 12) = zeta 28 := by
  rw [zeta_zpow', ← Complex.exp_add, zeta]; refine cexp_eq_of_int 0 ?_; push_cast; ring
private lemma T7_ratio₂ : zeta 168 ^ (47 : ℤ) * cexp (π * I / 12) = zeta 28 ^ (9 : ℤ) := by
  rw [zeta_zpow', zeta_zpow', ← Complex.exp_add]; refine cexp_eq_of_int 0 ?_; push_cast; ring
private lemma T7_ratio₃ : zeta 168 ^ (-25 : ℤ) * cexp (π * I / 12) = zeta 28 ^ (25 : ℤ) := by
  rw [zeta_zpow', zeta_zpow', ← Complex.exp_add]; refine cexp_eq_of_int (-1) ?_; push_cast; ring

end T7Aux


/-- **Lemma 5.7.4 (first part)** (`p4:lem:T7`). General `T`-law and second-characteristic shift
for `ϑ[k, j]`, and the three explicit `T`-eigenvalues for `(1, 1)`, `(3, 5)`, `(5, 3)`. -/
theorem vth7_T {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ k j : ℤ, Odd k → Odd j →
      vth7 k j (τ + 1) =
        cexp (-2 * π * I * (Q7 (aVec k) : ℂ) -
          π * I * (B7 ((3 / 7 : ℝ) • e7) (aVec k) : ℂ)) *
          vth7 k (k + j + 3) τ) ∧
    (∀ k j l : ℤ, Odd k → Odd j →
      vth7 k (j + 2 * l) τ = zeta 7 ^ (k * l) * vth7 k j τ) ∧
    vth7 1 1 (τ + 1) = zeta 28 * vth7 1 1 τ ∧
    vth7 3 5 (τ + 1) = zeta 28 ^ (9 : ℤ) * vth7 3 5 τ ∧
    vth7 5 3 (τ + 1) = zeta 28 ^ (25 : ℤ) * vth7 5 3 τ := by
  refine ⟨fun k j _ _ ↦ vth7_T_gen k j hτ, fun k j l _ _ ↦ vth7_shift k j l hτ, ?_, ?_, ?_⟩
  · rw [vth7_T_gen _ _ hτ, Q7_aVec, B7_e7_aVec, show (1 + 1 + 3 : ℤ) = 1 + 2 * 2 by norm_num,
      vth7_shift _ _ _ hτ, ← mul_assoc]
    congr 1
    rw [zeta_zpow', ← Complex.exp_add, zeta]
    refine cexp_eq_of_int 0 ?_
    push_cast
    ring
  · rw [vth7_T_gen _ _ hτ, Q7_aVec, B7_e7_aVec, show (3 + 5 + 3 : ℤ) = 5 + 2 * 3 by norm_num,
      vth7_shift _ _ _ hτ, ← mul_assoc]
    congr 1
    rw [zeta_zpow', zeta_zpow', ← Complex.exp_add]
    refine cexp_eq_of_int 0 ?_
    push_cast
    ring
  · rw [vth7_T_gen _ _ hτ, Q7_aVec, B7_e7_aVec, show (5 + 3 + 3 : ℤ) = 3 + 2 * 4 by norm_num,
      vth7_shift _ _ _ hτ, ← mul_assoc]
    congr 1
    rw [zeta_zpow', zeta_zpow', ← Complex.exp_add]
    refine cexp_eq_of_int 0 ?_
    push_cast
    ring

/-- **Lemma 5.7.4 (second part)** (`p4:lem:T7`).
`H₇(τ + 1) = diag(ζ₁₆₈⁻¹, ζ₁₆₈⁴⁷, ζ₁₆₈⁻²⁵) H₇(τ)`. -/
theorem H7_T {τ : ℂ} (hτ : 0 < τ.im) :
    H7 (τ + 1) = T7Diag *ᵥ H7 τ := by
  have hT := (LerchSums.eta_T_and_S τ hτ).1
  have hη := LerchSums.eta_ne_zero τ hτ
  have he : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, -, h1, h2, h3⟩ := vth7_T hτ
  ext i
  fin_cases i <;>
    simp only [H7, T7Diag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hT]
  · rw [h1, ← T7_ratio₁]; field_simp
  · rw [h2, ← T7_ratio₂]; field_simp
  · rw [h3, ← T7_ratio₃]; field_simp

/-! ### Row 5.7.6: Reduction to a basis (`p4:lem:basis`) -/

section BasisAux

open MockTheta.IndefiniteTheta (IndefForm coneCQbar coneCQ admissibleR indefTheta dualLattice diagVec
  IsDualReps)

private lemma vth7_period (m j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) : vth7 (m + 14) j τ = vth7 m j τ := by
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_add_int F7form F7_hc₀ F7_hc₁ F7_hc₂ (F7_adm (aVec m))
    (aVec j) (fun _ ↦ 1) hτ
  have e : aVec m + (fun i ↦ (((fun _ ↦ (1 : ℤ)) : Fin 2 → ℤ) i : ℝ)) = aVec (m + 14) := by
    ext i; fin_cases i <;> simp [aVec, e7] <;> field_simp <;> ring
  rw [e] at h; exact h

private lemma vth7_neg (m j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) : vth7 (-m) (-j) τ = -vth7 m j τ := by
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_neg F7form F7_hc₀ F7_hc₁ F7_hc₂ (F7_adm (aVec m))
    (aVec j) hτ
  have e : ∀ k : ℤ, -aVec k = aVec (-k) := fun k ↦ by
    unfold aVec; rw [← neg_smul]; push_cast; ring_nf
  rw [e, e] at h; exact h

private lemma zeta7_pow7 : zeta 7 ^ (7 : ℤ) = 1 := by
  rw [zeta_zpow']; push_cast
  rw [show 2 * (π : ℂ) * I * 7 / 7 = 2 * π * I by ring, Complex.exp_two_pi_mul_I]

private lemma vth7_reflect (m : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 (14 - m) 1 τ = -(zeta 7 ^ (-m)) * vth7 m 1 τ := by
  have h1 : vth7 (14 - m) 1 τ = vth7 (-m) 1 τ := by
    rw [show 14 - m = -m + 14 by ring, vth7_period _ _ hτ]
  have h2 : vth7 (-m) 1 τ = -vth7 m (-1) τ := by
    rw [← vth7_neg _ _ hτ, neg_neg]
  have h3 : vth7 m (-1) τ = zeta 7 ^ (-m) * vth7 m 1 τ := by
    rw [show (-1 : ℤ) = 1 + 2 * (-1) by norm_num, vth7_shift _ _ _ hτ, mul_neg_one]
  rw [h1, h2, h3]; ring

end BasisAux


/-- **Lemma 5.7.6** (`p4:lem:basis`). With `ω = ζ₇` and `u_m = ϑ[m, 1]`, reduction of all
odd-index `ϑ[m, j]` to the three basis functions `ϑ[1, 1]`, `ϑ[3, 5]`, `ϑ[5, 3]`. -/
theorem vth7_basis {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ m j : ℤ, Odd m → Odd j →
      vth7 m j τ = zeta 7 ^ (m * ((j - 1) / 2)) * vth7 m 1 τ) ∧
    (∀ m : ℤ, Odd m → vth7 (m + 14) 1 τ = vth7 m 1 τ) ∧
    (∀ m' : ℤ, m' ∈ ({1, 3, 5} : Finset ℤ) →
      vth7 (14 - m') 1 τ = -(zeta 7 ^ (-m')) * vth7 m' 1 τ) ∧
    vth7 7 1 τ = 0 ∧
    vth7 3 1 τ = zeta 7 * vth7 3 5 τ ∧
    vth7 5 1 τ = zeta 7 ^ (2 : ℤ) * vth7 5 3 τ := by
  have hz : zeta 7 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun m j _ hj ↦ ?_, fun m _ ↦ vth7_period m 1 hτ, fun m' _ ↦ vth7_reflect m' hτ,
    ?_, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hj
    rw [show 2 * t + 1 - 1 = 2 * t by ring, Int.mul_ediv_cancel_left _ (by norm_num),
      show 2 * t + 1 = 1 + 2 * t by ring, vth7_shift _ _ _ hτ]
  · have h := vth7_reflect 7 hτ
    rw [show (14 - 7 : ℤ) = 7 by norm_num, _root_.zpow_neg, zeta7_pow7, inv_one] at h
    linear_combination h / 2
  · rw [show (5 : ℤ) = 1 + 2 * 2 by norm_num, vth7_shift _ _ _ hτ, ← mul_assoc,
      ← zpow_one_add₀ hz]
    norm_num; rw [show zeta 7 ^ 7 = 1 by simpa using zeta7_pow7, one_mul]
  · rw [show (3 : ℤ) = 1 + 2 * 1 by norm_num, vth7_shift _ _ _ hτ, ← mul_assoc,
      ← zpow_add₀ hz]
    norm_num; rw [show zeta 7 ^ 7 = 1 by simpa using zeta7_pow7, one_mul]

/-! ### Row 5.7.7 & Row 5.7.8: The matrix `M₇` (`p4:def:M7`, `p4:lem:M7`) -/

/-- **Definition 5.7.7** (`p4:def:M7`). Real `3 × 3` matrix `M₇` with entries
`(2 / √7) sin(k π / 7)`. -/
noncomputable def M7 : Matrix (Fin 3) (Fin 3) ℝ :=
  let s1 : ℝ := Real.sin (π / 7)
  let s2 : ℝ := Real.sin (2 * π / 7)
  let s3 : ℝ := Real.sin (3 * π / 7)
  (2 / Real.sqrt 7) • !![s1, s3, s2; s3, -s2, s1; s2, s1, -s3]

/-- Complexified `M₇` acting on `ℂ³`. -/
noncomputable def M7C : Matrix (Fin 3) (Fin 3) ℂ :=
  M7.map Complex.ofReal

private lemma sin_add_sub_sin_sub (a b : ℝ) : Real.sin (a + b) - Real.sin (a - b) = 2 * Real.cos a * Real.sin b := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma cos_sub_cos_add (a b : ℝ) : Real.cos (a - b) - Real.cos (a + b) = 2 * Real.sin a * Real.sin b := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- `Real.cos(2π/7) + Real.cos(4π/7) + Real.cos(6π/7) = -1/2`. -/
private lemma hept_cos_sum :
    Real.cos (2 * (π / 7)) + Real.cos (4 * (π / 7)) + Real.cos (6 * (π / 7)) = -1 / 2 := by
  set x := π / 7 with hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [hx]; linarith [Real.pi_pos])
  have e1 := sin_add_sub_sin_sub (2 * x) x
  have e2 := sin_add_sub_sin_sub (4 * x) x
  have e3 := sin_add_sub_sin_sub (6 * x) x
  rw [show 2 * x + x = 3 * x by ring, show 2 * x - x = x by ring] at e1
  rw [show 4 * x + x = 5 * x by ring, show 4 * x - x = 3 * x by ring] at e2
  rw [show 6 * x + x = π by rw [hx]; ring, show 6 * x - x = 5 * x by ring, Real.sin_pi] at e3
  have : 2 * Real.sin x * (Real.cos (2 * x) + Real.cos (4 * x) + Real.cos (6 * x) + 1 / 2) = 0 := by
    linear_combination -(e1 + e2 + e3)
  have h2 : (2 * Real.sin x) ≠ 0 := by positivity
  have := (mul_eq_zero.mp this).resolve_left h2
  linarith

private lemma hept_sin_sq :
    Real.sin (π / 7) ^ 2 + Real.sin (2 * π / 7) ^ 2 + Real.sin (3 * π / 7) ^ 2 = 7 / 4 := by
  have h := hept_cos_sum
  have key : ∀ y : ℝ, Real.sin y ^ 2 = (1 - Real.cos (2 * y)) / 2 := fun y ↦ by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq y]
  rw [key, key, key]
  rw [show 2 * (2 * π / 7) = 4 * (π / 7) by ring, show 2 * (3 * π / 7) = 6 * (π / 7) by ring]
  linarith

private lemma hept_sin_prod :
    Real.sin (π / 7) * Real.sin (2 * π / 7) + Real.sin (π / 7) * Real.sin (3 * π / 7) -
      Real.sin (2 * π / 7) * Real.sin (3 * π / 7) = 0 := by
  have p12 := cos_sub_cos_add (π / 7) (2 * π / 7)
  have p13 := cos_sub_cos_add (π / 7) (3 * π / 7)
  have p23 := cos_sub_cos_add (2 * π / 7) (3 * π / 7)
  have r5 : Real.cos (π / 7 + 2 * π / 7 + 2 * π / 7) = -Real.cos (2 * π / 7) := by
    rw [show π / 7 + 2 * π / 7 + 2 * π / 7 = π - 2 * π / 7 by ring, Real.cos_pi_sub]
  have r4 : Real.cos (π / 7 + 3 * π / 7) = -Real.cos (3 * π / 7) := by
    rw [show π / 7 + 3 * π / 7 = π - 3 * π / 7 by ring, Real.cos_pi_sub]
  rw [show π / 7 - 2 * π / 7 = -(π / 7) by ring, Real.cos_neg,
    show π / 7 + 2 * π / 7 = 3 * π / 7 by ring] at p12
  rw [show π / 7 - 3 * π / 7 = -(2 * π / 7) by ring, Real.cos_neg, r4] at p13
  rw [show 2 * π / 7 - 3 * π / 7 = -(π / 7) by ring, Real.cos_neg,
    show 2 * π / 7 + 3 * π / 7 = π / 7 + 2 * π / 7 + 2 * π / 7 by ring, r5] at p23
  linear_combination (-(p12 + p13 - p23)) / 2

/-- **Lemma 5.7.8** (`p4:lem:M7`). `M₇` is a real symmetric involution:
`M₇ᵀ = M₇` and `M₇² = I`. -/
theorem M7_sq :
    M7.transpose = M7 ∧ M7 * M7 = 1 := by
  have hA := hept_sin_sq
  have hB := hept_sin_prod
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7' : Real.sqrt 7 ≠ 0 := by positivity
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M7]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M7, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring_nf at hA hB h7 ⊢ <;>
      first
        | linear_combination 4 * hA - h7
        | linear_combination -(4 * hA) + h7
        | linear_combination 4 * hB
        | linear_combination -(4 * hB)

/-! ### Row 5.7.9: The `S`-transformation (`p4:prop:S7`) -/

section S7Aux

open MockTheta.IndefiniteTheta (IndefForm coneCQbar coneCQ admissibleR indefTheta dualLattice diagVec
  IsDualReps)

private noncomputable def P7 : Finset (Fin 2 → ℝ) :=
  (Finset.range 7).image fun l : ℕ ↦ ((l : ℝ) / 7) • e7

private lemma P7_inj : Set.InjOn (fun l : ℕ ↦ ((l : ℝ) / 7) • e7) (Finset.range 7) := by
  intro a _ b _ h
  have := congrFun h 0
  simp [e7] at this
  exact_mod_cast this

private lemma A7R_inv_mul :
    (F7form.A.map (Int.cast : ℤ → ℝ))⁻¹ * F7form.A.map (Int.cast : ℤ → ℝ) = 1 := by
  refine nonsing_inv_mul _ ?_
  rw [isUnit_iff_ne_zero, F7form_A, det_fin_two]; simp [A7]; norm_num

private lemma P7_reps : IsDualReps F7form.A P7 := by
  refine ⟨fun p hp ↦ ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hp
    have := aVec_dual (l : ℤ); rwa [Int.cast_natCast] at this
  · obtain ⟨m, hm⟩ := hμ
    obtain ⟨l, u, hlu⟩ := (A7_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (m 0) (m 1)
    have hμeq : μ = (((l : ℕ) : ℝ) / 7) • e7 + fun i ↦ (u i : ℝ) := by
      have h1 : (A7.map (Int.cast : ℤ → ℝ)) *ᵥ μ =
          (A7.map (Int.cast : ℤ → ℝ)) *ᵥ ((((l : ℕ) : ℝ) / 7) • e7 + fun i ↦ (u i : ℝ)) := by
        rw [hlu]; rw [F7form_A] at hm; rw [hm]; ext i; fin_cases i <;> simp
      have h2 := congrArg (fun v ↦ (F7form.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ v) h1
      have hI := A7R_inv_mul
      simp only [F7form_A] at h2 hI
      simp only [mulVec_mulVec, hI, one_mulVec] at h2
      exact h2
    have hmem : (((l : ℕ) : ℝ) / 7) • e7 ∈ P7 :=
      Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.2, rfl⟩
    refine ⟨(⟨_, hmem⟩, u), hμeq, ?_⟩
    rintro ⟨⟨p, hp⟩, v⟩ hv
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hp
    simp only at hv
    rw [hμeq] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [e7] at h0 h1
    have hl7 := Finset.mem_range.1 hl'
    have hl7' := l.2
    have hll : (l : ℕ) = l' ∧ u 0 = v 0 := by
      have : ((l : ℕ) : ℝ) + 7 * (u 0 : ℝ) = (l' : ℝ) + 7 * (v 0 : ℝ) := by linarith
      have hZ : ((l : ℕ) : ℤ) + 7 * u 0 = (l' : ℤ) + 7 * v 0 := by exact_mod_cast this
      omega
    have hu1 : u 1 = v 1 := by
      have : (u 1 : ℝ) = v 1 := by rw [hll.1] at h1; linarith
      exact_mod_cast this
    have huv : u = v := by ext i; fin_cases i; exacts [hll.2, hu1]
    subst huv
    simp only [Prod.mk.injEq, and_true]
    ext1; simp [hll.1]

end S7Aux

section S7Aux2

open MockTheta.IndefiniteTheta (IndefForm coneCQbar coneCQ admissibleR indefTheta dualLattice diagVec
  IsDualReps)

private lemma vth7_S_gen (k j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 k j (-1 / τ) = I / (Real.sqrt 7 : ℂ) * (-I * τ) * zeta 14 ^ (k * j) *
      ∑ l ∈ Finset.range 7, vth7 (j + 2 * l) (-k) τ := by
  have h := MockTheta.IndefiniteTheta.indefTheta_ab_S F7form F7_hc₀ F7_hc₁ F7_hc₂ (F7_adm (aVec k))
    (F7_adm (aVec j)) hτ P7_reps
  rw [vth7_eq, h, P7, Finset.sum_image P7_inj, LerchSums.sqrtBranch_sq]
  have hdet : ((F7form.A.det : ℤ) : ℝ) = -7 := by rw [F7form_A, A7_facts.1]; norm_num
  have hB : F7form.B (aVec k) (aVec j) = k * j / 14 := by
    show B7 _ _ = _
    unfold B7 MockTheta.IndefiniteTheta.bilinForm aVec A7 e7
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hneg : -aVec k = aVec (-k) := by unfold aVec; rw [← neg_smul]; push_cast; ring_nf
  rw [hdet, neg_neg, hB, hneg, zeta_zpow']
  have hS : ∑ x ∈ Finset.range 7, indefTheta F7form.A c1 c2 (aVec j + ((x : ℝ) / 7) • e7)
      (aVec (-k)) τ = ∑ l ∈ Finset.range 7, vth7 (j + 2 * l) (-k) τ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have e : aVec j + ((l : ℝ) / 7) • e7 = aVec (j + 2 * l) := by
      unfold aVec; rw [← add_smul]; push_cast; ring_nf
    rw [e]; rfl
  have hE : cexp (2 * π * I * (((k : ℝ) * j / 14 : ℝ) : ℂ)) =
      cexp (2 * π * I * ((k * j : ℤ) : ℂ) / ((14 : ℕ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hS, hE]

end S7Aux2

section S7Aux3

private lemma zeta14_pow7 : zeta 14 ^ 7 = -1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  rw [show ((7 : ℕ) : ℂ) * (2 * π * I / ((14 : ℕ) : ℂ)) = π * I by push_cast; ring,
    Complex.exp_pi_mul_I]

private lemma z7w (a : ℤ) (n : ℕ) (q : ℤ) (h : 2 * a = n + 14 * q) : zeta 7 ^ a = zeta 14 ^ n := by
  rw [zeta_zpow', zeta, ← Complex.exp_nat_mul]
  refine cexp_eq_of_int q ?_
  have h' : (2 * a : ℂ) = n + 14 * q := by exact_mod_cast h
  push_cast
  linear_combination (π * I / 7) * h'

private lemma z14w (a : ℤ) (n : ℕ) (q : ℤ) (h : a = n + 14 * q) : zeta 14 ^ a = zeta 14 ^ n := by
  rw [zeta_zpow', zeta, ← Complex.exp_nat_mul]
  refine cexp_eq_of_int q ?_
  have h' : (a : ℂ) = n + 14 * q := by exact_mod_cast h
  push_cast
  linear_combination (2 * π * I / 14) * h'

private lemma sinC (x : ℝ) (n m : ℕ) (hx : x = n * π / 7) (hm : m + n = 14) :
    ((Real.sin x : ℝ) : ℂ) = (zeta 14 ^ m - zeta 14 ^ n) * I / 2 := by
  have hm' : (m : ℂ) = 14 - n := by
    have : ((m + n : ℕ) : ℂ) = 14 := by exact_mod_cast hm
    push_cast at this; linear_combination this
  rw [Complex.ofReal_sin, Complex.sin, zeta, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have e1 : cexp (-(x : ℂ) * I) = cexp ((m : ℂ) * (2 * π * I / ((14 : ℕ) : ℂ))) :=
    cexp_eq_of_int (-1) (by rw [hx, hm']; push_cast; ring)
  have e2 : cexp ((x : ℂ) * I) = cexp ((n : ℂ) * (2 * π * I / ((14 : ℕ) : ℂ))) :=
    cexp_eq_of_int 0 (by rw [hx]; push_cast; ring)
  rw [e1, e2]

private lemma vth7_negk (m k l : ℤ) (h : -k = 1 + 2 * l) {τ : ℂ} (hτ : 0 < τ.im) :
    vth7 m (-k) τ = zeta 7 ^ (m * l) * vth7 m 1 τ := by
  rw [h, vth7_shift _ _ _ hτ]

end S7Aux3


/-- The triple `Θ(τ) = (ϑ[1, 1](τ), ϑ[3, 5](τ), ϑ[5, 3](τ))ᵀ` (`p4:prop:S7`). -/
noncomputable def vth7Vec (τ : ℂ) : Fin 3 → ℂ :=
  ![vth7 1 1 τ, vth7 3 5 τ, vth7 5 3 τ]

/-- **Proposition 5.7.9 (first part)** (`p4:prop:S7`).
`Θ(-1/τ) = (-i τ) M₇ Θ(τ)` for `τ ∈ ℍ`. -/
theorem vth7_S {τ : ℂ} (hτ : 0 < τ.im) :
    vth7Vec (-1 / τ) = (-I * τ) • (M7C *ᵥ vth7Vec τ) := by
  have h7 := zeta14_pow7
  have s1 : ((Real.sin (π / 7) : ℝ) : ℂ) = (zeta 14 ^ 13 - zeta 14 ^ 1) * I / 2 :=
    sinC _ 1 13 (by ring) rfl
  have s2 : ((Real.sin (2 * π / 7) : ℝ) : ℂ) = (zeta 14 ^ 12 - zeta 14 ^ 2) * I / 2 :=
    sinC _ 2 12 (by push_cast; ring) rfl
  have s3 : ((Real.sin (3 * π / 7) : ℝ) : ℂ) = (zeta 14 ^ 11 - zeta 14 ^ 3) * I / 2 :=
    sinC _ 3 11 (by push_cast; ring) rfl
  obtain ⟨-, hper, hrefl, hu7, h3, h5⟩ := vth7_basis hτ
  have hu3 : vth7 3 1 τ = zeta 14 ^ 2 * vth7 3 5 τ := by
    rw [h3, ← zpow_one (zeta 7), z7w 1 2 0 (by norm_num)]
  have hu5 : vth7 5 1 τ = zeta 14 ^ 4 * vth7 5 3 τ := by
    rw [h5, z7w 2 4 0 (by norm_num)]
  have hu9 : vth7 9 1 τ = -(zeta 14 ^ 4) * vth7 5 1 τ := by
    have := hrefl 5 (by simp); rw [show (14 : ℤ) - 5 = 9 by norm_num] at this
    rw [this, z7w (-5) 4 (-1) (by norm_num)]
  have hu11 : vth7 11 1 τ = -(zeta 14 ^ 8) * vth7 3 1 τ := by
    have := hrefl 3 (by simp); rw [show (14 : ℤ) - 3 = 11 by norm_num] at this
    rw [this, z7w (-3) 8 (-1) (by norm_num)]
  have hu13 : vth7 13 1 τ = -(zeta 14 ^ 12) * vth7 1 1 τ := by
    have := hrefl 1 (by simp); rw [show (14 : ℤ) - 1 = 13 by norm_num] at this
    rw [this, z7w (-1) 12 (-1) (by norm_num)]
  have hu15 : vth7 15 1 τ = vth7 1 1 τ := hper 1 (by decide)
  have hu17 : vth7 17 1 τ = vth7 3 1 τ := hper 3 (by decide)
  ext i
  fin_cases i <;>
    simp only [vth7Vec, M7C, M7, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  · rw [vth7_S_gen 1 1 hτ]
    have hsum : ∑ l ∈ Finset.range 7, vth7 (1 + 2 * (l : ℤ)) (-1) τ = vth7 1 (-1) τ +
        vth7 3 (-1) τ + vth7 5 (-1) τ + vth7 7 (-1) τ + vth7 9 (-1) τ + vth7 11 (-1) τ +
        vth7 13 (-1) τ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    rw [hsum]
    rw [vth7_negk 1 1 (-1) (by norm_num) hτ, z7w _ 12 (-1) (by norm_num)]
    rw [vth7_negk 3 1 (-1) (by norm_num) hτ, z7w _ 8 (-1) (by norm_num)]
    rw [vth7_negk 5 1 (-1) (by norm_num) hτ, z7w _ 4 (-1) (by norm_num)]
    rw [vth7_negk 7 1 (-1) (by norm_num) hτ, z7w _ 0 (-1) (by norm_num)]
    rw [vth7_negk 9 1 (-1) (by norm_num) hτ, z7w _ 10 (-2) (by norm_num)]
    rw [vth7_negk 11 1 (-1) (by norm_num) hτ, z7w _ 6 (-2) (by norm_num)]
    rw [vth7_negk 13 1 (-1) (by norm_num) hτ, z7w _ 2 (-2) (by norm_num)]
    simp only [hu9, hu11, hu13, hu3, hu5, hu7]
    rw [z14w (1 * 1) 1 (0) (by norm_num)]
    simp only [s1, s2, s3]
    linear_combination (I / (Real.sqrt 7 : ℂ) * (-I * τ) * (((1) * zeta 14 ^ 1 +
        (-1) * zeta 14 ^ 8) * vth7 1 1 τ + ((1) * zeta 14 ^ 3 + (-1) * zeta 14 ^ 10) * vth7 3 5 τ +
        ((1) * zeta 14 ^ 2 + (-1) * zeta 14 ^ 12) * vth7 5 3 τ)) * h7
  · rw [vth7_S_gen 3 5 hτ]
    have hsum : ∑ l ∈ Finset.range 7, vth7 (5 + 2 * (l : ℤ)) (-3) τ = vth7 5 (-3) τ +
        vth7 7 (-3) τ + vth7 9 (-3) τ + vth7 11 (-3) τ + vth7 13 (-3) τ + vth7 15 (-3) τ +
        vth7 17 (-3) τ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    rw [hsum]
    rw [vth7_negk 5 3 (-2) (by norm_num) hτ, z7w _ 8 (-2) (by norm_num)]
    rw [vth7_negk 7 3 (-2) (by norm_num) hτ, z7w _ 0 (-2) (by norm_num)]
    rw [vth7_negk 9 3 (-2) (by norm_num) hτ, z7w _ 6 (-3) (by norm_num)]
    rw [vth7_negk 11 3 (-2) (by norm_num) hτ, z7w _ 12 (-4) (by norm_num)]
    rw [vth7_negk 13 3 (-2) (by norm_num) hτ, z7w _ 4 (-4) (by norm_num)]
    rw [vth7_negk 15 3 (-2) (by norm_num) hτ, z7w _ 10 (-5) (by norm_num)]
    rw [vth7_negk 17 3 (-2) (by norm_num) hτ, z7w _ 2 (-5) (by norm_num)]
    simp only [hu9, hu11, hu13, hu15, hu17, hu3, hu5, hu7]
    rw [z14w (3 * 5) 1 (1) (by norm_num)]
    simp only [s1, s2, s3]
    linear_combination (I / (Real.sqrt 7 : ℂ) * (-I * τ) * (((1) * zeta 14 ^ 3 +
        (-1) * zeta 14 ^ 10) * vth7 1 1 τ + ((-1) * zeta 14 ^ 2 + (1) * zeta 14 ^ 5 +
        (1) * zeta 14 ^ 9 + (-1) * zeta 14 ^ 16) * vth7 3 5 τ + ((1) * zeta 14 ^ 1 +
        (-1) * zeta 14 ^ 8) * vth7 5 3 τ)) * h7
  · rw [vth7_S_gen 5 3 hτ]
    have hsum : ∑ l ∈ Finset.range 7, vth7 (3 + 2 * (l : ℤ)) (-5) τ = vth7 3 (-5) τ +
        vth7 5 (-5) τ + vth7 7 (-5) τ + vth7 9 (-5) τ + vth7 11 (-5) τ + vth7 13 (-5) τ +
        vth7 15 (-5) τ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    rw [hsum]
    rw [vth7_negk 3 5 (-3) (by norm_num) hτ, z7w _ 10 (-2) (by norm_num)]
    rw [vth7_negk 5 5 (-3) (by norm_num) hτ, z7w _ 12 (-3) (by norm_num)]
    rw [vth7_negk 7 5 (-3) (by norm_num) hτ, z7w _ 0 (-3) (by norm_num)]
    rw [vth7_negk 9 5 (-3) (by norm_num) hτ, z7w _ 2 (-4) (by norm_num)]
    rw [vth7_negk 11 5 (-3) (by norm_num) hτ, z7w _ 4 (-5) (by norm_num)]
    rw [vth7_negk 13 5 (-3) (by norm_num) hτ, z7w _ 6 (-6) (by norm_num)]
    rw [vth7_negk 15 5 (-3) (by norm_num) hτ, z7w _ 8 (-7) (by norm_num)]
    simp only [hu9, hu11, hu13, hu15, hu3, hu5, hu7]
    rw [z14w (5 * 3) 1 (1) (by norm_num)]
    simp only [s1, s2, s3]
    linear_combination (I / (Real.sqrt 7 : ℂ) * (-I * τ) * (((1) * zeta 14 ^ 2 +
        (-1) * zeta 14 ^ 12) * vth7 1 1 τ + ((1) * zeta 14 ^ 1 + (-1) * zeta 14 ^ 8) * vth7 3 5 τ +
        ((-1) * zeta 14 ^ 3 + (1) * zeta 14 ^ 10) * vth7 5 3 τ)) * h7

/-- **Proposition 5.7.9 (second part)** (`p4:prop:S7`).
`H₇(-1/τ) = √(-i τ) M₇ H₇(τ)` for `τ ∈ ℍ`. -/
theorem H7_S {τ : ℂ} (hτ : 0 < τ.im) :
    H7 (-1 / τ) = sqrtBranch (-I * τ) • (M7C *ᵥ H7 τ) := by
  have hτ' : 0 < (-1 / τ).im := by
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hH : ∀ σ : ℂ, H7 σ = (zeta 14 ^ (-1 : ℤ) / (2 * LerchSums.eta σ)) • vth7Vec σ := fun _ ↦ rfl
  have hη := LerchSums.eta_ne_zero τ hτ
  have hs : sqrtBranch (-I * τ) ≠ 0 :=
    LerchSums.sqrtBranch_ne_zero (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  rw [hH, hH, vth7_S hτ, (LerchSums.eta_T_and_S τ hτ).2, mulVec_smul, smul_smul, smul_smul]
  congr 1
  generalize hS : sqrtBranch (-I * τ) = s at hs ⊢
  have hsq : s ^ 2 = -I * τ := by rw [← hS, LerchSums.sqrtBranch_sq]
  rw [← hsq]
  field_simp

/-! ### Row 5.7.10: Zwegers Proposition 4.5 (`p4:prop:45`) -/

section CasimirAux

open MockTheta.LerchSums (wirtingerU wirtingerUBar)
open Set

private lemma uhp_open : IsOpen {τ : ℂ | 0 < τ.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma dbar_contDiffOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (wirtingerUBar f) U := by
  have hd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  unfold wirtingerUBar
  exact ((hd.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (hd.clm_apply contDiffOn_const))).div_const _

private lemma wirtingerUBar_congr' {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    wirtingerUBar f τ = wirtingerUBar g τ := by
  unfold wirtingerUBar; rw [h.fderiv_eq]

private lemma wirtingerU_congr' {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    wirtingerU f τ = wirtingerU g τ := by
  unfold wirtingerU; rw [h.fderiv_eq]

private lemma casimir_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[nhds τ] g) :
    casimirHalf f τ = casimirHalf g τ := by
  have h2 : wirtingerUBar f =ᶠ[nhds τ] wirtingerUBar g := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using wirtingerUBar_congr' hw
  unfold casimirHalf
  rw [wirtingerU_congr' h2, wirtingerUBar_congr' h, h.eq_of_nhds]

/-- Linearity of `∂_τ̄` for `-(c₁ f₁ + c₂ f₂)`. -/
private lemma wirtingerUBar_neg_lin' (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerUBar (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      -(c₁ * wirtingerUBar f₁ τ + c₂ * wirtingerUBar f₂ τ) := by
  have h := ((h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)).neg
  unfold wirtingerUBar
  rw [show (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =
    -((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma wirtingerU_neg_lin' (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {τ : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ τ) (h₂ : DifferentiableAt ℝ f₂ τ) :
    wirtingerU (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      -(c₁ * wirtingerU f₁ τ + c₂ * wirtingerU f₂ τ) := by
  have h := ((h₁.hasFDerivAt.const_mul c₁).add (h₂.hasFDerivAt.const_mul c₂)).neg
  unfold wirtingerU
  rw [show (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =
    -((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The `Ω_{1/2}`-eigenspace (eigenvalue `3/16`) of smooth functions on an open set is closed under
`f ↦ -(c₁ f₁ + c₂ f₂)`. -/
private lemma casimir_neg_lin (c₁ c₂ : ℂ) {f₁ f₂ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U)
    (he₁ : ∀ w ∈ U, casimirHalf f₁ w = 3 / 16 * f₁ w)
    (he₂ : ∀ w ∈ U, casimirHalf f₂ w = 3 / 16 * f₂ w) {τ : ℂ} (hτ : τ ∈ U) :
    casimirHalf (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) τ =
      3 / 16 * -(c₁ * f₁ τ + c₂ * f₂ τ) := by
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g U → ∀ w ∈ U, DifferentiableAt ℝ g w :=
    fun hg w hw ↦ (hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ -(c₁ * f₁ w + c₂ * f₂ w)) =ᶠ[nhds τ]
      fun w ↦ -(c₁ * wirtingerUBar f₁ w + c₂ * wirtingerUBar f₂ w) := by
    filter_upwards [hU.mem_nhds hτ] with w hw
      using wirtingerUBar_neg_lin' c₁ c₂ (d hf₁ w hw) (d hf₂ w hw)
  have e₁ := he₁ τ hτ
  have e₂ := he₂ τ hτ
  unfold casimirHalf at e₁ e₂ ⊢
  rw [wirtingerU_congr' h2, wirtingerU_neg_lin' c₁ c₂ (d (dbar_contDiffOn hU hf₁) τ hτ)
    (d (dbar_contDiffOn hU hf₂) τ hτ), wirtingerUBar_neg_lin' c₁ c₂ (d hf₁ τ hτ) (d hf₂ τ hτ)]
  linear_combination (-c₁) * e₁ + (-c₂) * e₂

/-- `∂_τ̄ [f(cτ)] = c (∂_τ̄ f)(cτ)` for real `c`, and likewise for `∂_τ`. -/
private lemma wirtinger_comp_real_mul (c : ℝ) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f ((c : ℂ) * τ)) :
    wirtingerUBar (fun w ↦ f ((c : ℂ) * w)) τ = c * wirtingerUBar f ((c : ℂ) * τ) ∧
    wirtingerU (fun w ↦ f ((c : ℂ) * w)) τ = c * wirtingerU f ((c : ℂ) * τ) := by
  have hl : HasFDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c • ContinuousLinearMap.id ℝ ℂ) τ := by
    have := (hasFDerivAt_id (𝕜 := ℝ) τ).const_smul c
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [Complex.real_smul]
  have hc : HasFDerivAt (fun w ↦ f ((c : ℂ) * w))
      ((fderiv ℝ f ((c : ℂ) * τ)).comp (c • ContinuousLinearMap.id ℝ ℂ)) τ :=
    hf.hasFDerivAt.comp τ hl
  have hL : ∀ v : ℂ, fderiv ℝ f ((c : ℂ) * τ) ((c : ℂ) * v) = c * fderiv ℝ f ((c : ℂ) * τ) v :=
    fun v ↦ by simpa [Complex.real_smul] using (fderiv ℝ f ((c : ℂ) * τ)).map_smul c v
  unfold wirtingerUBar wirtingerU
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, Complex.real_smul]
  rw [hL 1, hL I]
  constructor <;> ring

/-- `Ω_{1/2}` commutes with real dilations `τ ↦ c τ`, `c > 0`. -/
private lemma casimir_dilate {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {τ : ℂ | 0 < τ.im}) {τ : ℂ} (hτ : 0 < τ.im) :
    casimirHalf (fun w ↦ f ((c : ℂ) * w)) τ = casimirHalf f ((c : ℂ) * τ) := by
  have hU := uhp_open
  have hmem : ∀ w : ℂ, 0 < w.im → (c : ℂ) * w ∈ {τ : ℂ | 0 < τ.im} := fun w hw ↦ by
    show 0 < ((c : ℂ) * w).im; simp; positivity
  have d : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g {τ : ℂ | 0 < τ.im} → ∀ w : ℂ, 0 < w.im →
      DifferentiableAt ℝ g ((c : ℂ) * w) :=
    fun hg w hw ↦ (hg.contDiffAt (hU.mem_nhds (hmem w hw))).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ f ((c : ℂ) * w)) =ᶠ[nhds τ]
      fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w) := by
    filter_upwards [hU.mem_nhds hτ] with w hw using (wirtinger_comp_real_mul c (d hf w hw)).1
  have hA : wirtingerU (fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w)) τ =
      c * (c * wirtingerU (wirtingerUBar f) ((c : ℂ) * τ)) := by
    have hd := d (dbar_contDiffOn hU hf) τ hτ
    have hcomp : DifferentiableAt ℝ (fun w ↦ wirtingerUBar f ((c : ℂ) * w)) τ :=
      hd.comp τ (by fun_prop)
    have h := hcomp.hasFDerivAt.const_mul (c : ℂ)
    have := (wirtinger_comp_real_mul c hd).2
    unfold wirtingerU at this ⊢
    rw [show fderiv ℝ (fun w ↦ (c : ℂ) * wirtingerUBar f ((c : ℂ) * w)) τ = _ from h.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← this]; ring
  unfold casimirHalf
  rw [wirtingerU_congr' h2, hA, (wirtinger_comp_real_mul c (d hf τ hτ)).1]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  push_cast; ring

end CasimirAux

section Prop45Aux

open MockTheta.LerchSums (wirtingerU wirtingerUBar)
open Set

private lemma F7_holo {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    DifferentiableAt ℂ (fun w ↦ F7 w i) τ := by
  obtain ⟨-, d0, d1, d2⟩ := F_eulerian
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by simp [Complex.mul_re]
    rw [this]; nlinarith [Real.pi_pos]
  have hU : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ := by fun_prop
  have hF : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {q : ℂ | ‖q‖ < 1} →
      DifferentiableAt ℂ (fun w : ℂ ↦ F (cexp (2 * π * I * w))) τ := fun F hF ↦
    (hF.differentiableAt (hU.mem_nhds hq)).comp τ hexp
  fin_cases i
  · exact (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ cexp (2 * π * I * (-1 / 168 : ℂ) * w)) τ).mul (hF F0 d0)
  · exact (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ cexp (2 * π * I * (47 / 168 : ℂ) * w)) τ).mul (hF F2 d2)
  · exact (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ cexp (2 * π * I * (-25 / 168 : ℂ) * w)) τ).mul (hF F1 d1)

private lemma Rab21_smooth {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ContDiffOn ℝ ∞ (fun w ↦ Rab a b (21 * w)) {τ : ℂ | 0 < τ.im} := by
  refine (LerchSums.Rab_casimir_eigen ha b).1.comp
    ((by fun_prop : ContDiff ℝ ∞ (fun w : ℂ ↦ (21 : ℂ) * w)).contDiffOn) ?_
  intro w hw; show 0 < ((21 : ℂ) * w).im; simp; exact hw

private lemma Rab21_eigen {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∀ w ∈ {τ : ℂ | 0 < τ.im},
      casimirHalf (fun w ↦ Rab a b (21 * w)) w = 3 / 16 * Rab a b (21 * w) := by
  intro w hw
  have h := casimir_dilate (c := 21) (by norm_num) (LerchSums.Rab_casimir_eigen ha b).1 hw
  simp only [Complex.ofReal_ofNat] at h
  rw [h, (LerchSums.Rab_casimir_eigen ha b).2 _ (by show 0 < ((21 : ℂ) * w).im; simp; exact hw)]

private lemma G7_comp_smooth (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun w ↦ G7 w i) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (fun w ↦ G7 w i) τ = 3 / 16 * G7 τ i := by
  have s := fun (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) ↦ Rab21_smooth ha b
  have e := fun (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) ↦ Rab21_eigen ha b
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun w ↦ G7 w 0) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (fun w ↦ G7 w 0) τ = 3 / 16 * G7 τ 0
    have hfun : (fun w ↦ G7 w 0) = fun w ↦
      -(zeta 84 ^ (-13 : ℤ) * Rab (13 / 42) (-(1 / 2)) (21 * w) +
        zeta 84 * Rab (41 / 42) (-(1 / 2)) (21 * w)) := rfl
    have s1 := s (13 / 42) (by norm_num) (-(1 / 2))
    have s2 := s (41 / 42) (by norm_num) (-(1 / 2))
    refine ⟨hfun ▸ ((contDiffOn_const.mul s1).add (contDiffOn_const.mul s2)).neg,
      fun τ hτ ↦ ?_⟩
    rw [hfun]
    exact casimir_neg_lin _ _ uhp_open s1 s2 (e _ (by norm_num) _) (e _ (by norm_num) _) hτ
  · show ContDiffOn ℝ ∞ (fun w ↦ G7 w 1) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (fun w ↦ G7 w 1) τ = 3 / 16 * G7 τ 1
    have hfun : (fun w ↦ G7 w 1) = fun w ↦
      -(zeta 84 ^ (29 : ℤ) * Rab (11 / 42) (-(5 / 2)) (21 * w) +
        zeta 84 ^ (-41 : ℤ) * Rab (25 / 42) (-(5 / 2)) (21 * w)) := rfl
    have s1 := s (11 / 42) (by norm_num) (-(5 / 2))
    have s2 := s (25 / 42) (by norm_num) (-(5 / 2))
    refine ⟨hfun ▸ ((contDiffOn_const.mul s1).add (contDiffOn_const.mul s2)).neg,
      fun τ hτ ↦ ?_⟩
    rw [hfun]
    exact casimir_neg_lin _ _ uhp_open s1 s2 (e _ (by norm_num) _) (e _ (by norm_num) _) hτ
  · show ContDiffOn ℝ ∞ (fun w ↦ G7 w 2) {τ : ℂ | 0 < τ.im} ∧
      ∀ τ : ℂ, 0 < τ.im → casimirHalf (fun w ↦ G7 w 2) τ = 3 / 16 * G7 τ 2
    have hfun : (fun w ↦ G7 w 2) = fun w ↦
      -(zeta 28 ^ (5 : ℤ) * Rab (23 / 42) (-(3 / 2)) (21 * w) +
        zeta 28 ^ (-9 : ℤ) * Rab (37 / 42) (-(3 / 2)) (21 * w)) := rfl
    have s1 := s (23 / 42) (by norm_num) (-(3 / 2))
    have s2 := s (37 / 42) (by norm_num) (-(3 / 2))
    refine ⟨hfun ▸ ((contDiffOn_const.mul s1).add (contDiffOn_const.mul s2)).neg,
      fun τ hτ ↦ ?_⟩
    rw [hfun]
    exact casimir_neg_lin _ _ uhp_open s1 s2 (e _ (by norm_num) _) (e _ (by norm_num) _) hτ

private lemma H7_eq_F7_sub_G7 {τ : ℂ} (hτ : 0 < τ.im) (i : Fin 3) :
    H7 τ i = F7 τ i - G7 τ i := by
  have := congrFun (F7_eq_H7_add_G7 hτ) i
  simp only [Pi.add_apply] at this
  rw [this]; ring

/-- `Ω_{1/2}(F - G) = (3/16)(F - G)` for `F` holomorphic and `G` a smooth eigenfunction. -/
private lemma casimir_holo_sub {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ w ∈ U, DifferentiableAt ℂ F w) (hG : ContDiffOn ℝ ∞ G U) {τ : ℂ} (hτ : τ ∈ U)
    (he : casimirHalf G τ = 3 / 16 * G τ) :
    casimirHalf (fun w ↦ F w - G w) τ = 3 / 16 * (F τ - G τ) := by
  have dG : ∀ w ∈ U, DifferentiableAt ℝ G w :=
    fun w hw ↦ (hG.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have h2 : wirtingerUBar (fun w ↦ F w - G w) =ᶠ[nhds τ] fun w ↦ -wirtingerUBar G w := by
    filter_upwards [hU.mem_nhds hτ] with w hw
    have h := ((hF w hw).hasFDerivAt.restrictScalars ℝ).sub (dG w hw).hasFDerivAt
    unfold wirtingerUBar
    rw [show (fun w ↦ F w - G w) = F - G from rfl, h.fderiv]
    have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hF w hw)
    unfold wirtingerUBar at h0
    rw [← (hF w hw).fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.sub_apply]
    linear_combination h0
  have h3 : wirtingerU (fun w ↦ -wirtingerUBar G w) τ = -wirtingerU (wirtingerUBar G) τ := by
    unfold wirtingerU
    rw [show (fun w ↦ -wirtingerUBar G w) = -wirtingerUBar G from rfl, fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]; ring
  unfold casimirHalf at he ⊢
  have h0 := LerchSums.wirtingerUBar_eq_zero_of_differentiableAt (hF τ hτ)
  rw [wirtingerU_congr' h2, h3, h2.eq_of_nhds]
  linear_combination -he

end Prop45Aux


section G7BoundAux

open Set Filter Topology

private lemma Rab21_bounded {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (b : ℝ) (ξ : ℚ) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y → y ≤ 1 → ‖Rab a b (21 * ((ξ : ℂ) + I * (y : ℂ)))‖ ≤ C := by
  obtain ⟨C, hC⟩ := LerchSums.Rab_bounded_at_cusp ha b (21 * ξ)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hC
  have hu' : 0 < u := hu
  set g : ℝ → ℂ := fun v ↦ Rab a b ((((21 * ξ : ℚ) : ℝ) : ℂ) + (v : ℂ) * I) with hg
  have hcont : ContinuousOn g (Icc (u / 2) 21) := by
    refine (LerchSums.Rab_casimir_eigen ha b).1.continuousOn.comp (by fun_prop) ?_
    intro v hv
    show 0 < ((((21 * ξ : ℚ) : ℝ) : ℂ) + (v : ℂ) * I).im
    simp; linarith [hv.1, hu']
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C C₂, fun y hy hy1 ↦ ?_⟩
  have heq : (21 : ℂ) * ((ξ : ℂ) + I * (y : ℂ)) =
      ((((21 * ξ : ℚ) : ℝ) : ℂ) + ((21 * y : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [heq]
  by_cases hv : 21 * y < u
  · have := hsub ⟨by positivity, hv⟩
    simp only [Set.mem_setOf_eq] at this
    push_cast at this ⊢
    exact this.trans (le_max_left _ _)
  · have := hC₂ (21 * y) ⟨by linarith, by linarith⟩
    exact this.trans (le_max_right _ _)

private lemma norm_zeta' (n : ℕ) (k : ℤ) : ‖zeta n ^ k‖ = 1 := by
  rw [norm_zpow]
  have : ‖zeta n‖ = 1 := by
    unfold zeta; rw [Complex.norm_exp]; simp [Complex.div_re]
  rw [this, _root_.one_zpow]

end G7BoundAux



/-- **Proposition 5.7.10 (first part)** (`p4:prop:45`, Zwegers Prop. 4.5(1)).
`H₇` is `C^∞` on `ℍ`, satisfies the weight-`1/2` `T`- and `S`-transformation laws, and each
component is an eigenfunction of the weight-`1/2` Casimir operator `Ω_{1/2}` with eigenvalue
`3/16`. -/
theorem H7_modular :
    (∀ i : Fin 3, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ H7 τ i) {τ : ℂ | 0 < τ.im}) ∧
    (∀ τ : ℂ, 0 < τ.im → H7 (τ + 1) = T7Diag *ᵥ H7 τ) ∧
    (∀ τ : ℂ, 0 < τ.im → H7 (-1 / τ) = sqrtBranch (-I * τ) • (M7C *ᵥ H7 τ)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ i : Fin 3,
      casimirHalf (fun w ↦ H7 w i) τ = (3 / 16 : ℂ) * H7 τ i) := by
  have hU := uhp_open
  have hFs : ∀ i, ContDiffOn ℝ ∞ (fun τ : ℂ ↦ F7 τ i) {τ : ℂ | 0 < τ.im} := by
    intro i
    have hd : DifferentiableOn ℂ (fun τ ↦ F7 τ i) {τ : ℂ | 0 < τ.im} :=
      fun w hw ↦ (F7_holo hw i).differentiableWithinAt
    exact (hd.contDiffOn hU).restrict_scalars ℝ
  refine ⟨fun i ↦ ?_, fun τ hτ ↦ H7_T hτ, fun τ hτ ↦ H7_S hτ, fun τ hτ i ↦ ?_⟩
  · exact ((hFs i).sub (G7_comp_smooth i).1).congr fun w hw ↦ H7_eq_F7_sub_G7 hw i
  · have heq : (fun w ↦ H7 w i) =ᶠ[nhds τ] fun w ↦ F7 w i - G7 w i := by
      filter_upwards [hU.mem_nhds hτ] with w hw using H7_eq_F7_sub_G7 hw i
    rw [casimir_congr heq, casimir_holo_sub hU (fun w hw ↦ F7_holo hw i) (G7_comp_smooth i).1 hτ
      ((G7_comp_smooth i).2 τ hτ), H7_eq_F7_sub_G7 hτ i]

/-- **Proposition 5.7.10 (second part)** (`p4:prop:45`, Zwegers Prop. 4.5(2)).
For every rational cusp `ξ ∈ ℚ`, `G₇(ξ + i y)` is bounded as `y ↓ 0`. -/
theorem G7_bounded (ξ : ℚ) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ i : Fin 3,
      ‖G7 ((ξ : ℂ) + I * (y : ℂ)) i‖ ≤ C := by
  obtain ⟨C1, h1⟩ := Rab21_bounded (a := 13 / 42) (by norm_num) (-(1 / 2)) ξ
  obtain ⟨C2, h2⟩ := Rab21_bounded (a := 41 / 42) (by norm_num) (-(1 / 2)) ξ
  obtain ⟨C3, h3⟩ := Rab21_bounded (a := 11 / 42) (by norm_num) (-(5 / 2)) ξ
  obtain ⟨C4, h4⟩ := Rab21_bounded (a := 25 / 42) (by norm_num) (-(5 / 2)) ξ
  obtain ⟨C5, h5⟩ := Rab21_bounded (a := 23 / 42) (by norm_num) (-(3 / 2)) ξ
  obtain ⟨C6, h6⟩ := Rab21_bounded (a := 37 / 42) (by norm_num) (-(3 / 2)) ξ
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6|, fun y hy hy1 i ↦ ?_⟩
  specialize h1 y hy hy1; specialize h2 y hy hy1; specialize h3 y hy hy1
  specialize h4 y hy hy1; specialize h5 y hy hy1; specialize h6 y hy hy1
  have a1 := le_abs_self C1; have a2 := le_abs_self C2; have a3 := le_abs_self C3
  have a4 := le_abs_self C4; have a5 := le_abs_self C5; have a6 := le_abs_self C6
  have b1 := abs_nonneg C1; have b2 := abs_nonneg C2; have b3 := abs_nonneg C3
  have b4 := abs_nonneg C4; have b5 := abs_nonneg C5; have b6 := abs_nonneg C6
  fin_cases i <;> simp only [G7, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, norm_neg] <;>
    refine (norm_add_le _ _).trans ?_ <;>
    simp only [norm_mul, norm_zeta', one_mul] <;>
    [rw [show ‖zeta 84‖ = 1 by simpa using norm_zeta' 84 1]; skip; skip] <;> linarith

end MockTheta.SeventhOrder
