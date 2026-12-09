import Mathlib
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Setup

/-!
# Transformations under `O_A^+(ℤ)`

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.6 Transformations under `O_A^+(ℤ)`.

The orthogonal groups `O_A(ℝ)`, `O_A^+(ℝ)` (preserving the cone `C_Q`) and `O_A^+(ℤ)`, and the
invariance of the indefinite theta functions under `O_A^+(ℤ)` (Zwegers 2.13, 2.15).

## Main declarations
* `MockTheta.IndefiniteTheta.orthA`, `MockTheta.IndefiniteTheta.OAplus`, `MockTheta.IndefiniteTheta.OAplusZ` — Definition `p3:def:OA`
  (Zwegers Def. 2.10).
* `MockTheta.IndefiniteTheta.orthA_det`, `MockTheta.IndefiniteTheta.OAplusZ_iff` — the claims of that definition.
* `MockTheta.IndefiniteTheta.indefTheta_OA` — Proposition `p3:prop:OA` (Zwegers 2.13).
* `MockTheta.IndefiniteTheta.indefTheta_ab_OA` — Corollary `p3:cor:OA` (Zwegers 2.15).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.6.1`, `4.6.2`, `4.6.3`.

`O_A^+(ℝ)` depends on the chosen cone `C_Q = coneCQ A c₀`, so it takes `c₀`. Integer matrices act on
`ℝ^r` and `ℂ^r` through their casts.
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix

variable {r : ℕ}

/-! ### Basic algebra (private copies) -/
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



private lemma det_map_int (C : Matrix (Fin r) (Fin r) ℤ) :
    (C.map (Int.cast : ℤ → ℝ)).det = ((C.det : ℤ) : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) C).symm

/-! ## Row 4.6.1 (`p3:def:OA`) -/

/-- `O_A(ℝ) = {C ∈ GL_r(ℝ) : Cᵀ A C = A}` (`p3:def:OA`). -/
def orthA (A : Matrix (Fin r) (Fin r) ℤ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {C | IsUnit C.det ∧ Cᵀ * A.map (Int.cast : ℤ → ℝ) * C = A.map (Int.cast : ℤ → ℝ)}

/-- **Definition 4.6.1** (`p3:def:OA`, Zwegers Def. 2.10).
`O_A^+(ℝ) = {C ∈ O_A(ℝ) : B(Cc, c) < 0 for all c ∈ C_Q}`. -/
def OAplus (A : Matrix (Fin r) (Fin r) ℤ) (c₀ : Fin r → ℝ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {C | C ∈ orthA A ∧ ∀ c ∈ coneCQ A c₀, bilinForm A (C *ᵥ c) c < 0}

/-- `O_A^+(ℤ) = O_A^+(ℝ) ∩ GL_r(ℤ)` (`p3:def:OA`). -/
def OAplusZ (A : Matrix (Fin r) (Fin r) ℤ) (c₀ : Fin r → ℝ) : Set (Matrix (Fin r) (Fin r) ℤ) :=
  {C | IsUnit C.det ∧ C.map (Int.cast : ℤ → ℝ) ∈ OAplus A c₀}

/-- Definition 4.6.1: `Cᵀ A C = A` forces `det C = ±1`. -/
theorem orthA_det (F : IndefForm r) {C : Matrix (Fin r) (Fin r) ℝ} (hC : C ∈ orthA F.A) :
    C.det = 1 ∨ C.det = -1 := by
  obtain ⟨-, hCA⟩ := hC
  have hA : (F.A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int]; exact_mod_cast F.det_ne_zero
  have h := congrArg Matrix.det hCA
  rw [det_mul, det_mul, det_transpose] at h
  have h2 : (C.det ^ 2 - 1) * (F.A.map (Int.cast : ℤ → ℝ)).det = 0 := by linear_combination h
  have h3 : C.det ^ 2 = 1 := by
    have := (mul_eq_zero.1 h2).resolve_right hA; linarith
  have h4 : (C.det - 1) * (C.det + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · left; linarith
  · right; linarith

/-- Definition 4.6.1: `O_A^+(ℤ)` consists exactly of the integral elements of `O_A^+(ℝ)`. -/
theorem OAplusZ_iff (F : IndefForm r) (c₀ : Fin r → ℝ) (C : Matrix (Fin r) (Fin r) ℤ) :
    C ∈ OAplusZ F.A c₀ ↔ C.map (Int.cast : ℤ → ℝ) ∈ OAplus F.A c₀ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases orthA_det F h.1 with h1 | h1
  · rw [det_map_int] at h1
    have : C.det = 1 := by exact_mod_cast h1
    rw [this]; exact isUnit_one
  · rw [det_map_int] at h1
    have : C.det = -1 := by exact_mod_cast h1
    rw [this]; exact isUnit_one.neg

/-! ## Row 4.6.2 (`p3:prop:OA`) -/

/-- `Cᵀ A C = A` over `ℤ` gives `B(Cx, Cy) = B(x, y)` over any commutative ring. -/
private lemma bilin_invariant {R : Type*} [CommRing R] (A C : Matrix (Fin r) (Fin r) ℤ)
    (hCA : Cᵀ * A * C = A) (x y : Fin r → R) :
    (C.map (Int.cast : ℤ → R) *ᵥ x) ⬝ᵥ (A.map (Int.cast : ℤ → R) *ᵥ (C.map (Int.cast : ℤ → R) *ᵥ y)) =
      x ⬝ᵥ (A.map (Int.cast : ℤ → R) *ᵥ y) := by
  have h : (C.map (Int.cast : ℤ → R))ᵀ * A.map (Int.cast : ℤ → R) * C.map (Int.cast : ℤ → R) =
      A.map (Int.cast : ℤ → R) := by
    have : (Cᵀ * A * C).map (Int.castRingHom R) = A.map (Int.castRingHom R) := by rw [hCA]
    rw [Matrix.map_mul, Matrix.map_mul] at this
    rw [← Matrix.transpose_map]
    exact this
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
    mulVec_mulVec, h]

private lemma intCast_mulVec {R : Type*} [CommRing R] (C : Matrix (Fin r) (Fin r) ℤ)
    (v : Fin r → ℤ) : (C.map (Int.cast : ℤ → R) *ᵥ fun i ↦ (v i : R)) = fun i ↦ ((C *ᵥ v) i : R) := by
  funext i; simp [mulVec, dotProduct]

/-- `GL_r(ℤ)` preserves primitivity. -/
private lemma isPrimitive_mulVec {C D : Matrix (Fin r) (Fin r) ℤ} (hDC : D * C = 1) {v : Fin r → ℤ}
    (hv : IsPrimitive v) : IsPrimitive (C *ᵥ v) := by
  unfold IsPrimitive at hv ⊢
  set d := Finset.univ.gcd fun i ↦ (C *ᵥ v) i |>.natAbs
  have hd : ∀ i, (d : ℤ) ∣ (C *ᵥ v) i := fun i ↦
    Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i))
  have hdv : ∀ i, (d : ℤ) ∣ v i := by
    intro i
    have : v = D *ᵥ (C *ᵥ v) := by rw [mulVec_mulVec, hDC, one_mulVec]
    rw [this]
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hd j) (D i j)
  have : d ∣ Finset.univ.gcd fun i ↦ (v i).natAbs :=
    Finset.dvd_gcd fun i _ ↦ Int.natCast_dvd.1 (hdv i)
  rw [hv] at this
  exact Nat.dvd_one.1 this

/-- Two vectors of `C_Q` pair negatively. -/
private lemma coneCQ_pair_neg'' (F : IndefForm r) {c₀ x y : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hx : x ∈ coneCQ F.A c₀) (hy : y ∈ coneCQ F.A c₀) : F.B x y < 0 := by
  rw [coneCQ_eq_connectedComponentIn F hc₀] at hx hy
  rw [connectedComponentIn_eq hx] at hy
  have hx' : F.Q x < 0 := connectedComponentIn_subset _ _ hx
  exact ((negCone_twoComponents F).2.1 x hx' y (connectedComponentIn_subset _ _ hy)).1 hy

/-- An `A`-isometry `C` with `B(Cc, c) < 0` on `C_Q` maps `C_Q` into `C_Q`. -/
private lemma maps_cone (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {CR : Matrix (Fin r) (Fin r) ℝ} (hiso : ∀ x, F.Q (CR *ᵥ x) = F.Q x)
    (hpos : ∀ c ∈ coneCQ F.A c₀, bilinForm F.A (CR *ᵥ c) c < 0) :
    ∀ c ∈ coneCQ F.A c₀, CR *ᵥ c ∈ coneCQ F.A c₀ := by
  intro c hc
  have hQ : F.Q (CR *ᵥ c) < 0 := by rw [hiso]; exact hc.1
  have hc' := hc
  rw [coneCQ_eq_connectedComponentIn F hc₀] at hc' ⊢
  have h1 : CR *ᵥ c ∈ connectedComponentIn {c | F.Q c < 0} c :=
    ((negCone_twoComponents F).2.1 c hc.1 _ hQ).2 (by rw [B_comm]; exact hpos c hc)
  rw [← connectedComponentIn_eq hc'] at h1
  exact h1

/-- If `C` maps `C_Q` into `C_Q` and `D` is its inverse isometry, then `D` maps `C_Q` into
`C_Q`. -/
private lemma inv_maps_cone (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {CR DR : Matrix (Fin r) (Fin r) ℝ} (hCD : CR * DR = 1) (hisoD : ∀ x, F.Q (DR *ᵥ x) = F.Q x)
    (hmap : ∀ c ∈ coneCQ F.A c₀, CR *ᵥ c ∈ coneCQ F.A c₀)
    (hlin : ∀ x, CR *ᵥ (-x) = -(CR *ᵥ x)) :
    ∀ c ∈ coneCQ F.A c₀, DR *ᵥ c ∈ coneCQ F.A c₀ := by
  intro c hc
  set x := DR *ᵥ c
  have hx : F.Q x < 0 := by rw [hisoD]; exact hc.1
  have hCx : CR *ᵥ x = c := by simp only [x]; rw [mulVec_mulVec, hCD, one_mulVec]
  refine ⟨hx, ?_⟩
  change F.B x c₀ < 0
  have hne := (negCone_twoComponents F).1 x hx c₀ hc₀
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  · exfalso
    have hnx : -x ∈ coneCQ F.A c₀ := by
      refine ⟨?_, ?_⟩
      · change F.Q (-x) < 0
        rw [show -x = (-1 : ℝ) • x by simp, Q_smul]; linarith
      · change F.B (-x) c₀ < 0
        rw [show -x = (-1 : ℝ) • x by simp, B_smul_left]; linarith
    have h1 := hmap _ hnx
    rw [hlin, hCx] at h1
    have h2 := coneCQ_pair_neg'' F hc₀ hc h1
    rw [show -c = (-1 : ℝ) • c by simp, B_smul_right, B_self] at h2
    have := hc.1
    change F.Q c < 0 at this
    linarith


/-- The data attached to `C ∈ O_A^+(ℤ)`: the integer inverse `D`, the isometry identities, and the
action on `C_Q`. -/
private lemma OA_data (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {C : Matrix (Fin r) (Fin r) ℤ} (hC : C ∈ OAplusZ F.A c₀) :
    ∃ D : Matrix (Fin r) (Fin r) ℤ, C * D = 1 ∧ D * C = 1 ∧ Cᵀ * F.A * C = F.A ∧
      Dᵀ * F.A * D = F.A ∧
      (∀ c ∈ coneCQ F.A c₀, C.map (Int.cast : ℤ → ℝ) *ᵥ c ∈ coneCQ F.A c₀) ∧
      (∀ c ∈ coneCQ F.A c₀, D.map (Int.cast : ℤ → ℝ) *ᵥ c ∈ coneCQ F.A c₀) := by
  obtain ⟨hdetZ, ⟨⟨-, hCAR⟩, hpos⟩⟩ := hC
  set CR := C.map (Int.cast : ℤ → ℝ)
  set D := C⁻¹
  have hCD : C * D = 1 := Matrix.mul_nonsing_inv C hdetZ
  have hDC : D * C = 1 := Matrix.nonsing_inv_mul C hdetZ
  have hCA : Cᵀ * F.A * C = F.A := by
    apply Matrix.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective
    have : (Cᵀ * F.A * C).map (Int.castRingHom ℝ) = Cᵀ.map (Int.castRingHom ℝ) *
        F.A.map (Int.castRingHom ℝ) * C.map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    change (Cᵀ * F.A * C).map (Int.castRingHom ℝ) = F.A.map (Int.castRingHom ℝ)
    rw [this, Matrix.transpose_map]; exact hCAR
  have hDA : Dᵀ * F.A * D = F.A := by
    calc Dᵀ * F.A * D = Dᵀ * (Cᵀ * F.A * C) * D := by rw [hCA]
      _ = (C * D)ᵀ * F.A * (C * D) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = F.A := by rw [hCD]; simp
  set DR := D.map (Int.cast : ℤ → ℝ)
  have hCDR : CR * DR = 1 := by
    have h1 : (C * D).map (Int.castRingHom ℝ) = 1 := by
      rw [hCD]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul] at h1; exact h1
  have hiso : ∀ x, F.Q (CR *ᵥ x) = F.Q x := by
    intro x
    simp only [IndefForm.Q, quadForm]
    rw [bilin_invariant F.A C hCA x x]
  have hisoD : ∀ x, F.Q (DR *ᵥ x) = F.Q x := by
    intro x
    simp only [IndefForm.Q, quadForm]
    rw [bilin_invariant F.A D hDA x x]
  have hmapC := maps_cone F hc₀ hiso hpos
  exact ⟨D, hCD, hDC, hCA, hDA, hmapC,
    inv_maps_cone F hc₀ hCDR hisoD hmapC (fun x ↦ mulVec_neg _ _)⟩

private lemma B_iso (F : IndefForm r) {C : Matrix (Fin r) (Fin r) ℤ} (hCA : Cᵀ * F.A * C = F.A)
    (x y : Fin r → ℝ) :
    F.B (C.map (Int.cast : ℤ → ℝ) *ᵥ x) (C.map (Int.cast : ℤ → ℝ) *ᵥ y) = F.B x y :=
  bilin_invariant F.A C hCA x y

private lemma Q_iso (F : IndefForm r) {C : Matrix (Fin r) (Fin r) ℤ} (hCA : Cᵀ * F.A * C = F.A)
    (x : Fin r → ℝ) : F.Q (C.map (Int.cast : ℤ → ℝ) *ᵥ x) = F.Q x := by
  simp only [IndefForm.Q, quadForm]
  rw [bilin_invariant F.A C hCA x x]

private lemma weightSingle_iso (F : IndefForm r) {C : Matrix (Fin r) (Fin r) ℤ}
    (hCA : Cᵀ * F.A * C = F.A) (c ν : Fin r → ℝ) (τ : ℂ) :
    indefWeightSingle F.A (C.map (Int.cast : ℤ → ℝ) *ᵥ c) (C.map (Int.cast : ℤ → ℝ) *ᵥ ν) τ =
      indefWeightSingle F.A c ν τ := by
  have h1 : quadForm F.A (C.map (Int.cast : ℤ → ℝ) *ᵥ c) = quadForm F.A c := Q_iso F hCA c
  have h2 : bilinForm F.A (C.map (Int.cast : ℤ → ℝ) *ᵥ c) (C.map (Int.cast : ℤ → ℝ) *ᵥ ν) =
      bilinForm F.A c ν := B_iso F hCA c ν
  simp only [indefWeightSingle, h1, h2]

private lemma weight_iso (F : IndefForm r) {C : Matrix (Fin r) (Fin r) ℤ}
    (hCA : Cᵀ * F.A * C = F.A) (c₁ c₂ ν : Fin r → ℝ) (τ : ℂ) :
    indefWeight F.A (C.map (Int.cast : ℤ → ℝ) *ᵥ c₁) (C.map (Int.cast : ℤ → ℝ) *ᵥ c₂)
      (C.map (Int.cast : ℤ → ℝ) *ᵥ ν) τ = indefWeight F.A c₁ c₂ ν τ := by
  rw [indefWeight, indefWeight, weightSingle_iso F hCA, weightSingle_iso F hCA]

private def mulVecEquiv {C D : Matrix (Fin r) (Fin r) ℤ} (hCD : C * D = 1) (hDC : D * C = 1) :
    (Fin r → ℤ) ≃ (Fin r → ℤ) where
  toFun n := C *ᵥ n
  invFun n := D *ᵥ n
  left_inv n := by simp only [mulVec_mulVec, hDC, one_mulVec]
  right_inv n := by simp only [mulVec_mulVec, hCD, one_mulVec]

/-- **Proposition 4.6.2** (`p3:prop:OA`, Zwegers 2.13). Let `C ∈ O_A^+(ℤ)`, `c₁, c₂ ∈ C̄_Q` and
`(z, τ) ∈ D(c₁) ∩ D(c₂)`. Then `C · C_Q = C_Q`, `C · S_Q = S_Q`, and
`ϑ^{Cc₁, Cc₂}_A(Cz; τ) = ϑ^{c₁, c₂}_A(z; τ)`. -/
theorem indefTheta_OA (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {C : Matrix (Fin r) (Fin r) ℤ} (hC : C ∈ OAplusZ F.A c₀)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {z : Fin r → ℂ} {τ : ℂ}
    (hz : (z, τ) ∈ domainD F.A c₁ ∩ domainD F.A c₂) :
    let CR : Matrix (Fin r) (Fin r) ℝ := C.map (Int.cast : ℤ → ℝ)
    let CC : Matrix (Fin r) (Fin r) ℂ := C.map (Int.cast : ℤ → ℂ)
    (fun c ↦ CR *ᵥ c) '' coneCQ F.A c₀ = coneCQ F.A c₀ ∧
    (fun c ↦ CR *ᵥ c) '' cuspSQ F.A c₀ = cuspSQ F.A c₀ ∧
    indefThetaZ F.A (CR *ᵥ c₁) (CR *ᵥ c₂) (CC *ᵥ z) τ = indefThetaZ F.A c₁ c₂ z τ := by
  intro CR CC
  have hτ : 0 < τ.im := hz.1.1
  obtain ⟨D, hCD, hDC, hCA, hDA, hmapC, hmapD⟩ := OA_data F hc₀ hC
  set DR := D.map (Int.cast : ℤ → ℝ)
  have hCDR : CR * DR = 1 := by
    have h1 : (C * D).map (Int.castRingHom ℝ) = 1 := by
      rw [hCD]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul] at h1; exact h1
  have hDCR : DR * CR = 1 := by
    have h1 : (D * C).map (Int.castRingHom ℝ) = 1 := by
      rw [hDC]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul] at h1; exact h1
  have hc₀C : c₀ ∈ coneCQ F.A c₀ := ⟨hc₀, by change F.B c₀ c₀ < 0; rw [B_self]; linarith⟩
  -- cusps
  have hcusp : ∀ {E E' : Matrix (Fin r) (Fin r) ℤ}, E' * E = 1 → E * E' = 1 →
      Eᵀ * F.A * E = F.A →
      (∀ c ∈ coneCQ F.A c₀, E'.map (Int.cast : ℤ → ℝ) *ᵥ c ∈ coneCQ F.A c₀) →
      ∀ c ∈ cuspSQ F.A c₀, E.map (Int.cast : ℤ → ℝ) *ᵥ c ∈ cuspSQ F.A c₀ := by
    intro E E' hE'E hEE' hEA hmapE' c hc
    obtain ⟨v, hv, hprim, hQc, hBc⟩ := hc
    have hcv : c = fun i ↦ (v i : ℝ) := funext hv
    refine ⟨E *ᵥ v, fun i ↦ ?_, isPrimitive_mulVec hE'E hprim, ?_, ?_⟩
    · rw [hcv, intCast_mulVec]
    · change F.Q _ = 0; rw [Q_iso F hEA]; exact hQc
    · change F.B _ c₀ < 0
      have hc0 : c₀ = E.map (Int.cast : ℤ → ℝ) *ᵥ (E'.map (Int.cast : ℤ → ℝ) *ᵥ c₀) := by
        rw [mulVec_mulVec]
        have h1 : (E * E').map (Int.castRingHom ℝ) = 1 := by
          rw [hEE']; exact Matrix.map_one _ (map_zero _) (map_one _)
        rw [Matrix.map_mul] at h1
        rw [show E.map (Int.cast : ℤ → ℝ) * E'.map (Int.cast : ℤ → ℝ) = 1 from h1, one_mulVec]
      rw [hc0, B_iso F hEA]
      exact cusp_pairing_neg F hc₀ ⟨v, hv, hprim, hQc, hBc⟩ (hmapE' c₀ hc₀C)
  refine ⟨?_, ?_, ?_⟩
  · ext c
    refine ⟨fun ⟨x, hx, hxc⟩ ↦ hxc ▸ hmapC x hx, fun hc ↦ ⟨DR *ᵥ c, hmapD c hc, ?_⟩⟩
    simp only [CR]; rw [mulVec_mulVec, hCDR, one_mulVec]
  · ext c
    refine ⟨fun ⟨x, hx, hxc⟩ ↦ hxc ▸ hcusp hDC hCD hCA hmapD x hx, fun hc ↦
      ⟨DR *ᵥ c, hcusp hCD hDC hDA hmapC c hc, ?_⟩⟩
    simp only [CR]; rw [mulVec_mulVec, hCDR, one_mulVec]
  · -- reindex `n ↦ C n`
    rw [indefThetaZ, ← (mulVecEquiv hCD hDC).tsum_eq, indefThetaZ]
    refine tsum_congr fun n ↦ ?_
    have hcA : charA (CC *ᵥ z) τ = CR *ᵥ charA z τ := by
      funext i
      simp only [charA, CC, CR, mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero]
      ring
    have hν : (fun i ↦ (((mulVecEquiv hCD hDC) n) i : ℝ)) + charA (CC *ᵥ z) τ =
        CR *ᵥ ((fun i ↦ (n i : ℝ)) + charA z τ) := by
      rw [hcA, mulVec_add, intCast_mulVec]; rfl
    have hnC : (fun i ↦ ((((mulVecEquiv hCD hDC) n) i : ℤ) : ℂ)) = CC *ᵥ fun i ↦ (n i : ℂ) := by
      rw [intCast_mulVec]; rfl
    simp only [indefThetaZTerm]
    rw [hν, weight_iso F hCA, hnC]
    congr 3
    · simp only [quadFormC, bilinFormC]; rw [bilin_invariant F.A C hCA]
    · simp only [bilinFormC]; rw [bilin_invariant F.A C hCA]

/-! ## Row 4.6.3 (`p3:cor:OA`) -/

/-- **Corollary 4.6.3** (`p3:cor:OA`, Zwegers 2.15). Let `C ∈ O_A^+(ℤ)`, `c₁, c₂ ∈ C̄_Q`,
`a ∈ R(c₁) ∩ R(c₂)`, `b ∈ ℝ^r`. Then `Ca ∈ R(Cc₁) ∩ R(Cc₂)` and
`ϑ^{Cc₁, Cc₂}_{Ca, Cb}(τ) = ϑ^{c₁, c₂}_{a, b}(τ)`. -/
theorem indefTheta_ab_OA (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {C : Matrix (Fin r) (Fin r) ℤ} (hC : C ∈ OAplusZ F.A c₀)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {a : Fin r → ℝ}
    (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    let CR : Matrix (Fin r) (Fin r) ℝ := C.map (Int.cast : ℤ → ℝ)
    CR *ᵥ a ∈ admissibleR F.A (CR *ᵥ c₁) ∩ admissibleR F.A (CR *ᵥ c₂) ∧
    indefTheta F.A (CR *ᵥ c₁) (CR *ᵥ c₂) (CR *ᵥ a) (CR *ᵥ b) τ =
      indefTheta F.A c₁ c₂ a b τ := by
  intro CR
  obtain ⟨D, hCD, hDC, hCA, -, -, -⟩ := OA_data F hc₀ hC
  have hR : ∀ c, a ∈ admissibleR F.A c → CR *ᵥ a ∈ admissibleR F.A (CR *ᵥ c) := by
    intro c hac
    have h1 : quadForm F.A (CR *ᵥ c) = quadForm F.A c := Q_iso F hCA c
    have h2 : bilinForm F.A (CR *ᵥ c) (CR *ᵥ a) = bilinForm F.A c a := B_iso F hCA c a
    by_cases hq : quadForm F.A c < 0
    · simp [admissibleR, h1, hq]
    · simp only [admissibleR, h1, hq, ↓reduceIte, Set.mem_ofPred_eq] at hac ⊢
      intro n; rw [h2]; exact hac n
  refine ⟨⟨hR c₁ ha.1, hR c₂ ha.2⟩, ?_⟩
  rw [indefTheta, ← (mulVecEquiv hCD hDC).tsum_eq, indefTheta]
  refine tsum_congr fun n ↦ ?_
  have hν : CR *ᵥ a + (fun i ↦ (((mulVecEquiv hCD hDC) n) i : ℝ)) =
      CR *ᵥ (a + fun i ↦ (n i : ℝ)) := by
    rw [mulVec_add, intCast_mulVec]; rfl
  rw [hν, weight_iso F hCA, show quadForm F.A (CR *ᵥ (a + fun i ↦ (n i : ℝ))) =
    quadForm F.A (a + fun i ↦ (n i : ℝ)) from Q_iso F hCA _,
    show bilinForm F.A (CR *ᵥ (a + fun i ↦ (n i : ℝ))) (CR *ᵥ b) =
      bilinForm F.A (a + fun i ↦ (n i : ℝ)) b from B_iso F hCA _ _]

end MockTheta.IndefiniteTheta
