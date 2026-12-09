import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Props

/-!
# The characteristic form `ϑ_{a,b}`

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.5 The characteristic form.

Zwegers' Corollary 2.9 for `ϑ_{a,b}(τ) = ϑ^{c₁,c₂}_{a,b}(τ)`: shifts of `a` by `ℤ^r` and of `b` by the dual
lattice, the symmetry `(a, b) ↦ (-a, -b)`, and the `T`- and `S`-laws.

## Main declarations
* `MockTheta.IndefiniteTheta.indefTheta_ab_add_int` — Corollary `p3:cor:ab`(1).
* `MockTheta.IndefiniteTheta.indefTheta_ab_add_dual` — Corollary `p3:cor:ab`(2).
* `MockTheta.IndefiniteTheta.indefTheta_ab_neg` — Corollary `p3:cor:ab`(3).
* `MockTheta.IndefiniteTheta.indefTheta_ab_T` — Corollary `p3:cor:ab`(4).
* `MockTheta.IndefiniteTheta.indefTheta_ab_S` — Corollary `p3:cor:ab`(5).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.5.1`.

`ϑ_{a,b}(τ)` is `indefTheta A c₁ c₂ a b τ` (Definition 4.2.2), defined for `a ∈ R(c₁) ∩ R(c₂)`; that
hypothesis is kept in every item, as in the TeX.
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix
open MockTheta.LerchSums (sqrtBranch)

variable {r : ℕ}

/-! ### Helpers (private copies of IndefiniteTheta/Props.lean helpers) -/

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









private lemma BC_add_left (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A (x + y) z = bilinFormC A x z + bilinFormC A y z := by
  simp [bilinFormC, add_dotProduct]

private lemma BC_add_right (A : Matrix (Fin r) (Fin r) ℤ) (x y z : Fin r → ℂ) :
    bilinFormC A x (y + z) = bilinFormC A x y + bilinFormC A x z := by
  simp [bilinFormC, mulVec_add, dotProduct_add]

private lemma BC_smul_right (A : Matrix (Fin r) (Fin r) ℤ) (t : ℂ) (x z : Fin r → ℂ) :
    bilinFormC A x (t • z) = t * bilinFormC A x z := by
  simp [bilinFormC, mulVec_smul, dotProduct_smul]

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



/-- `ϑ_{a,b}(τ) = e^{2πi Q(a) τ + 2πi B(a, b)} ϑ(a τ + b; τ)`. -/
private lemma theta_ab_eq (F : IndefForm r) (c₁ c₂ a b : Fin r → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    indefTheta F.A c₁ c₂ a b τ =
      cexp (2 * π * I * (F.Q a : ℂ) * τ + 2 * π * I * (F.B a b : ℂ)) *
        indefThetaZ F.A c₁ c₂ (fun i ↦ (a i : ℂ) * τ + (b i : ℂ)) τ := by
  rw [indefThetaZ_eq F c₁ c₂ _ hτ, charA_mk a b hτ, charB_mk a b hτ, ← mul_assoc,
    ← Complex.exp_add]
  ring_nf; rw [Complex.exp_zero, one_mul]

private lemma Q_neg (F : IndefForm r) (x : Fin r → ℝ) : F.Q (-x) = F.Q x := by
  rw [show -x = (-1 : ℝ) • x by simp, Q_smul]; ring

private lemma B_neg_neg (F : IndefForm r) (x y : Fin r → ℝ) : F.B (-x) (-y) = F.B x y := by
  simp [IndefForm.B, bilinForm, mulVec_neg]


/-! ## Row 4.5.1 (`p3:cor:ab`) -/

/-- **Corollary 4.5.1(1)** (`p3:cor:ab`). `ϑ_{a+λ,b} = ϑ_{a,b}` for `λ ∈ ℤ^r`. -/
theorem indefTheta_ab_add_int (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) (lam : Fin r → ℤ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    indefTheta F.A c₁ c₂ (a + fun i ↦ (lam i : ℝ)) b τ = indefTheta F.A c₁ c₂ a b τ := by
  clear hc₀ hc₁ hc₂ ha hτ
  rw [indefTheta, indefTheta]
  conv_rhs => rw [← (Equiv.addRight lam).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have e : a + (fun i ↦ (((Equiv.addRight lam) n) i : ℝ)) =
      (a + fun i ↦ (lam i : ℝ)) + fun i ↦ (n i : ℝ) := by
    funext i; simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]; ring
  rw [e]

/-- **Corollary 4.5.1(2)**. `ϑ_{a,b+μ} = e^{2πi B(a, μ)} ϑ_{a,b}` for `μ ∈ A⁻¹ℤ^r`. -/
theorem indefTheta_ab_add_dual (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) {μ : Fin r → ℝ}
    (hμ : μ ∈ dualLattice F.A) {τ : ℂ} (hτ : 0 < τ.im) :
    indefTheta F.A c₁ c₂ a (b + μ) τ =
      cexp (2 * π * I * (F.B a μ : ℂ)) * indefTheta F.A c₁ c₂ a b τ := by
  have hD : ((fun i ↦ (a i : ℂ) * τ + (b i : ℂ)), τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂ :=
    ⟨⟨hτ, by rw [charA_mk a b hτ]; exact ha.1⟩, ⟨hτ, by rw [charA_mk a b hτ]; exact ha.2⟩⟩
  have hell := indefThetaZ_elliptic F hc₀ hc₁ hc₂ hD 0 hμ
  have e : (fun i ↦ (a i : ℂ) * τ + (b i : ℂ) + (((0 : Fin r → ℤ) i : ℤ) : ℂ) * τ + (μ i : ℂ)) =
      fun i ↦ (a i : ℂ) * τ + (((b + μ) i : ℝ) : ℂ) := by
    funext i; simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, Pi.add_apply,
      Complex.ofReal_add]; ring
  rw [e] at hell
  rw [theta_ab_eq F c₁ c₂ a (b + μ) hτ, theta_ab_eq F c₁ c₂ a b hτ, hell, B_add_right]
  have hQ0 : F.Q (fun i ↦ (((0 : Fin r → ℤ) i : ℤ) : ℝ)) = 0 := by
    rw [show (fun i ↦ (((0 : Fin r → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp]; exact Q_zero F
  have hB0 : bilinFormC F.A (fun i ↦ (a i : ℂ) * τ + (b i : ℂ))
      (fun i ↦ (((0 : Fin r → ℤ) i : ℤ) : ℂ)) = 0 := by
    rw [show (fun i ↦ (((0 : Fin r → ℤ) i : ℤ) : ℂ)) = 0 by funext i; simp]
    simp [bilinFormC]
  rw [hQ0, hB0]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  have hE : cexp (2 * π * I * (F.Q a : ℂ) * τ + 2 * π * I * ((F.B a b + F.B a μ : ℝ) : ℂ)) =
      cexp (2 * π * I * (F.B a μ : ℂ)) *
        cexp (2 * π * I * (F.Q a : ℂ) * τ + 2 * π * I * (F.B a b : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hE]; ring_nf; rw [Complex.exp_zero, mul_one]

/-- **Corollary 4.5.1(3)**. `ϑ_{-a,-b} = -ϑ_{a,b}`. -/
theorem indefTheta_ab_neg (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    indefTheta F.A c₁ c₂ (-a) (-b) τ = -indefTheta F.A c₁ c₂ a b τ := by
  have hD : ((fun i ↦ (a i : ℂ) * τ + (b i : ℂ)), τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂ :=
    ⟨⟨hτ, by rw [charA_mk a b hτ]; exact ha.1⟩, ⟨hτ, by rw [charA_mk a b hτ]; exact ha.2⟩⟩
  have e : (fun i ↦ (((-a) i : ℝ) : ℂ) * τ + (((-b) i : ℝ) : ℂ)) =
      -fun i ↦ (a i : ℂ) * τ + (b i : ℂ) := by
    funext i; simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
  rw [theta_ab_eq F c₁ c₂ (-a) (-b) hτ, theta_ab_eq F c₁ c₂ a b hτ, e,
    indefThetaZ_neg F hc₀ hc₁ hc₂ hD, Q_neg, B_neg_neg, mul_neg]

/-- **Corollary 4.5.1(4)**. `ϑ_{a,b}(τ + 1) = e^{-2πi Q(a) - πi B(A⁻¹A*, a)}
ϑ_{a, a + b + ½ A⁻¹A*}(τ)`, `A* = (A₁₁, …, A_rr)ᵀ`. -/
theorem indefTheta_ab_T (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    let v : Fin r → ℝ := (F.A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ diagVec F.A
    indefTheta F.A c₁ c₂ a b (τ + 1) =
      cexp (-2 * π * I * (F.Q a : ℂ) - π * I * (F.B v a : ℂ)) *
        indefTheta F.A c₁ c₂ a (a + b + (1 / 2 : ℝ) • v) τ := by
  intro v
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  have e1 : (fun i ↦ (a i : ℂ) * (τ + 1) + (b i : ℂ)) =
      fun i ↦ (a i : ℂ) * τ + (((a + b) i : ℝ) : ℂ) := by
    funext i; simp only [Pi.add_apply, Complex.ofReal_add]; ring
  have hD : ((fun i ↦ (a i : ℂ) * τ + (((a + b) i : ℝ) : ℂ)), τ) ∈
      domainD F.A c₁ ∩ domainD F.A c₂ :=
    ⟨⟨hτ, by rw [charA_mk _ _ hτ]; exact ha.1⟩, ⟨hτ, by rw [charA_mk _ _ hτ]; exact ha.2⟩⟩
  have hT := (indefThetaZ_T F hc₀ hc₁ hc₂ hD).1
  have e2 : (fun i ↦ (fun i ↦ (a i : ℂ) * τ + (((a + b) i : ℝ) : ℂ)) i + ((v i / 2 : ℝ) : ℂ)) =
      fun i ↦ (a i : ℂ) * τ + (((a + b + (1 / 2 : ℝ) • v) i : ℝ) : ℂ) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div]; push_cast; ring
  have e3 : (fun i ↦ (a i : ℂ) * (τ + 1) + (b i : ℂ)) = fun i ↦ (a i : ℂ) * (τ + 1) + (b i : ℂ) :=
    rfl
  rw [theta_ab_eq F c₁ c₂ a b hτ1, e1, hT, e2, theta_ab_eq F c₁ c₂ a _ hτ, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  have hB : F.B a (a + b + (1 / 2 : ℝ) • v) = 2 * F.Q a + F.B a b + (1 / 2) * F.B v a := by
    rw [B_add_right, B_add_right, B_smul_right, B_self, B_comm F a v]
  rw [hB]; push_cast; ring

/-- **Corollary 4.5.1(5)**. If `a, b ∈ R(c₁) ∩ R(c₂)` then, for every set `P` of
representatives of `A⁻¹ℤ^r / ℤ^r`,
`ϑ_{a,b}(-1/τ) = i/√(-det A) · (-iτ)^{r/2} e^{2πi B(a, b)} ∑_{p ∈ P} ϑ_{b+p,-a}(τ)`. -/
theorem indefTheta_ab_S (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a b : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂)
    (hb : b ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) {τ : ℂ} (hτ : 0 < τ.im)
    {P : Finset (Fin r → ℝ)} (hP : IsDualReps F.A P) :
    indefTheta F.A c₁ c₂ a b (-1 / τ) =
      I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
        cexp (2 * π * I * (F.B a b : ℂ)) *
        ∑ p ∈ P, indefTheta F.A c₁ c₂ (b + p) (-a) τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [Complex.div_im]; ring]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hS := (indefTheta_Slaw F hc₀ hc₁ hc₂ hτ (a := b) (b := -a) hb
    ⟨admissibleR_neg F hc₁ ha.1, admissibleR_neg F hc₂ ha.2⟩).2 P hP
  simp only at hS
  have hpt : (fun i ↦ (a i : ℂ) * (-1 / τ) + (b i : ℂ)) =
      fun i ↦ ((b i : ℂ) * τ + (((-a) i : ℝ) : ℂ)) / τ := by
    funext i; simp only [Pi.neg_apply, Complex.ofReal_neg]; field_simp; ring
  rw [theta_ab_eq F c₁ c₂ a b hτ', hpt, hS]
  have hterm : ∀ p ∈ P, cexp (2 * π * I * quadFormC F.A
      (fun i ↦ ((b i : ℂ) * τ + (((-a) i : ℝ) : ℂ)) + (p i : ℂ) * τ) / τ) *
      indefThetaZ F.A c₁ c₂ (fun i ↦ ((b i : ℂ) * τ + (((-a) i : ℝ) : ℂ)) + (p i : ℂ) * τ) τ =
      cexp (2 * π * I * (F.Q a : ℂ) / τ) * indefTheta F.A c₁ c₂ (b + p) (-a) τ := by
    intro p _
    have e : (fun i ↦ ((b i : ℂ) * τ + (((-a) i : ℝ) : ℂ)) + (p i : ℂ) * τ) =
        fun i ↦ (((b + p) i : ℝ) : ℂ) * τ + (((-a) i : ℝ) : ℂ) := by
      funext i; simp only [Pi.add_apply, Complex.ofReal_add]; ring
    rw [e, theta_ab_eq F c₁ c₂ (b + p) (-a) hτ, QC_affine, Q_neg, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hE : cexp (2 * π * I * (F.Q a : ℂ) * (-1 / τ) + 2 * π * I * (F.B a b : ℂ)) *
      cexp (2 * π * I * (F.Q a : ℂ) / τ) = cexp (2 * π * I * (F.B a b : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  linear_combination (I / (Real.sqrt (-(F.A.det : ℝ)) : ℂ) * sqrtBranch (-I * τ) ^ r *
    ∑ p ∈ P, indefTheta F.A c₁ c₂ (b + p) (-a) τ) * hE

end MockTheta.IndefiniteTheta
