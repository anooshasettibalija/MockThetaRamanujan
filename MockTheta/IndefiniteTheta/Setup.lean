import Mathlib
import MockTheta.IndefiniteTheta.Defs

/-!
# Indefinite forms of type `(r - 1, 1)`

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.1 Setup: indefinite forms of type `(r-1,1)`.

Basic linear algebra of a form `Q` of type `(r - 1, 1)`: `Q` is positive definite on `c^⊥` for
`Q(c) < 0`, `det A < 0`, the reverse Cauchy–Schwarz (Gram) inequalities, the two components of
`{Q < 0}`, the cone `C_Q` as the component containing `c₀`, and the sign of `B` between cusp vectors
and the cone.

## Main declarations
* `MockTheta.IndefiniteTheta.perp_posdef` — Lemma `p3:lem:perp`(a) (with `perp_decomp`, `perp_decomp_forms`).
* `MockTheta.IndefiniteTheta.det_neg` — Lemma `p3:lem:perp`(b).
* `MockTheta.IndefiniteTheta.gram_ineq`, `MockTheta.IndefiniteTheta.gram_ineq_plane` — Lemma `p3:lem:perp`(c), (d).
* `MockTheta.IndefiniteTheta.negCone_twoComponents` — Lemma `p3:lem:twocomp`.
* `MockTheta.IndefiniteTheta.coneCQ_eq_connectedComponentIn` — the claim of Definition `p3:def:cone` that `C_Q`
  is the component of `{Q < 0}` containing `c₀`.
* `MockTheta.IndefiniteTheta.cusp_pairing_neg` — Lemma `p3:lem:cuspside` (with `cuspSQ_indep`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.1.2`, `4.1.3`, `4.1.5`.

The definitions of this section (`IndefForm`, `coneCQ`, `cuspSQ`, `coneCQbar`, `admissibleR`,
`domainD`, `quadFormC`, `bilinFormC`) are in `MockTheta.IndefiniteTheta.Defs`. Throughout,
`F : IndefForm r` carries `A`; `F.Q = quadForm F.A`, `F.B = bilinForm F.A` on `ℝ^r`. A reference vector
`c₀` with `Q(c₀) < 0` fixes the component `C_Q = coneCQ F.A c₀`.
-/

namespace MockTheta.IndefiniteTheta

open Matrix Set

variable {r : ℕ}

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

/-- Step 1 of 4.1.2(a): `Q ≥ 0` on `c^⊥`. -/
private lemma perp_nonneg (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) {w : Fin r → ℝ}
    (hw : F.B c w = 0) : 0 ≤ F.Q w := by
  by_contra hneg
  push_neg at hneg
  have hli : LinearIndependent ℝ ![c, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : F.Q (s • c + t • w) = s ^ 2 * F.Q c + t ^ 2 * F.Q w := by
      rw [Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right, hw]; ring
    rw [hst, Q_zero] at h1
    have hs : s ^ 2 * F.Q c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hc.le
    have ht : t ^ 2 * F.Q w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hneg.le
    have hs0 : s ^ 2 * F.Q c = 0 := by linarith
    have ht0 : t ^ 2 * F.Q w = 0 := by linarith
    exact ⟨by simpa [hc.ne] using hs0, by simpa [hneg.ne] using ht0⟩
  have hdim := F.max_neg_dim (Submodule.span ℝ (Set.range ![c, w])) (by
    intro v hv hv0
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hv0 ⊢
    change F.Q _ < 0
    have h1 : F.Q (f 0 • c + f 1 • w) = f 0 ^ 2 * F.Q c + f 1 ^ 2 * F.Q w := by
      rw [Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right, hw]; ring
    rw [h1]
    by_cases h0 : f 0 = 0
    · have h1' : f 1 ≠ 0 := by rintro h; apply hv0; simp [h0, h]
      have := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < f 1 ^ 2) hneg
      nlinarith [sq_nonneg (f 0)]
    · have := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < f 0 ^ 2) hc
      nlinarith [sq_nonneg (f 1), mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f 1)) hneg.le])
  rw [finrank_span_eq_card hli] at hdim
  simp at hdim

/-- A vector of negative norm in a plane with negative Gram determinant. -/
private lemma exists_neg_in_plane (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 < 0) :
    ∃ a b : ℝ, F.Q (a • p₁ + b • p₂) < 0 := by
  have hQ : ∀ a b : ℝ, F.Q (a • p₁ + b • p₂) = a ^ 2 * F.Q p₁ + a * b * F.B p₁ p₂ + b ^ 2 * F.Q p₂ := by
    intro a b; rw [Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right]; ring
  set β := F.B p₁ p₂
  rcases lt_trichotomy (F.Q p₁) 0 with h1 | h1 | h1
  · exact ⟨1, 0, by rw [hQ]; nlinarith⟩
  · rcases lt_trichotomy (F.Q p₂) 0 with h2 | h2 | h2
    · exact ⟨0, 1, by rw [hQ]; nlinarith⟩
    · refine ⟨1, -β, ?_⟩; rw [hQ, h1, h2]; nlinarith
    · refine ⟨2 * F.Q p₂, -β, ?_⟩; rw [hQ]
      have : (2 * F.Q p₂) ^ 2 * F.Q p₁ + 2 * F.Q p₂ * -β * β + (-β) ^ 2 * F.Q p₂ =
          F.Q p₂ * (4 * F.Q p₁ * F.Q p₂ - β ^ 2) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg h2 hΔ
  · refine ⟨β, -(2 * F.Q p₁), ?_⟩; rw [hQ]
    have : β ^ 2 * F.Q p₁ + β * -(2 * F.Q p₁) * β + (-(2 * F.Q p₁)) ^ 2 * F.Q p₂ =
        F.Q p₁ * (4 * F.Q p₁ * F.Q p₂ - β ^ 2) := by ring
    rw [this]; exact mul_neg_of_pos_of_neg h1 hΔ

private lemma cramer2 {b₁₁ b₁₂ b₂₂ y₁ y₂ : ℝ} (h : b₁₁ * b₂₂ - b₁₂ ^ 2 ≠ 0) :
    (y₁ * b₂₂ - y₂ * b₁₂) / (b₁₁ * b₂₂ - b₁₂ ^ 2) * b₁₁ +
        (b₁₁ * y₂ - b₁₂ * y₁) / (b₁₁ * b₂₂ - b₁₂ ^ 2) * b₁₂ = y₁ ∧
      (y₁ * b₂₂ - y₂ * b₁₂) / (b₁₁ * b₂₂ - b₁₂ ^ 2) * b₁₂ +
        (b₁₁ * y₂ - b₁₂ * y₁) / (b₁₁ * b₂₂ - b₁₂ ^ 2) * b₂₂ = y₂ := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring

/-! ## Row 4.1.2 (`p3:lem:perp`) -/

/-- **Lemma 4.1.2(a)** (`p3:lem:perp`), decomposition: for `Q(c) < 0`,
`ℝ^r = ℝ c ⊕ c^⊥` with `c^⊥ = {w : B(c, w) = 0}`. -/
theorem perp_decomp (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) (ν : Fin r → ℝ) :
    ∃! p : ℝ × (Fin r → ℝ), F.B c p.2 = 0 ∧ ν = p.1 • c + p.2 := by
  have hc0 : F.Q c ≠ 0 := hc.ne
  refine ⟨(F.B c ν / (2 * F.Q c), ν - (F.B c ν / (2 * F.Q c)) • c), ⟨?_, by simp⟩, ?_⟩
  · simp only
    rw [B_sub_right, B_smul_right, B_self]; field_simp; ring
  · rintro ⟨t, w⟩ ⟨hw, hν⟩
    simp only at hw hν
    have ht : t = F.B c ν / (2 * F.Q c) := by
      rw [hν, B_add_right, B_smul_right, B_self, hw]; field_simp; ring
    rw [Prod.mk.injEq]
    refine ⟨ht, ?_⟩
    rw [← ht]
    exact eq_sub_of_add_eq' hν.symm

/-- **Lemma 4.1.2(a)**: `Q(w) > 0` for every `0 ≠ w ∈ c^⊥` (when `Q(c) < 0`). -/
theorem perp_posdef (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) {w : Fin r → ℝ}
    (hw : F.B c w = 0) (hw0 : w ≠ 0) : 0 < F.Q w := by
  rcases (perp_nonneg F hc hw).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨y, hy⟩ := B_nondeg F hw0
  -- project `y` to `c^⊥`
  set w' := y - (F.B c y / (2 * F.Q c)) • c with hw'
  have hw'c : F.B c w' = 0 := by
    rw [hw', B_sub_right, B_smul_right, B_self]; field_simp [hc.ne]; ring
  have hww' : F.B w w' = F.B w y := by
    rw [hw', B_sub_right, B_smul_right, B_comm F w c, hw, mul_zero, sub_zero]
  set β := F.B w y
  set s : ℝ := 1 / (|F.Q w'| + 1)
  have hs : 0 < s := by positivity
  have hsQ : s * F.Q w' < 1 := by
    have : s * (|F.Q w'| + 1) = 1 := by
      simp only [s]; rw [one_div, inv_mul_cancel₀ (by positivity)]
    nlinarith [le_abs_self (F.Q w'), abs_nonneg (F.Q w')]
  have hv : F.B c (w + (-s * β) • w') = 0 := by rw [B_add_right, B_smul_right, hw, hw'c]; ring
  have hQ : F.Q (w + (-s * β) • w') = s * β ^ 2 * (s * F.Q w' - 1) := by
    rw [Q_add, Q_smul, B_smul_right, hww', ← h]; ring
  have hneg : F.Q (w + (-s * β) • w') < 0 := by
    rw [hQ]
    have : 0 < s * β ^ 2 := by positivity
    nlinarith
  exact absurd (perp_nonneg F hc hv) (not_le.2 hneg)

/-- **Lemma 4.1.2(a)**: for `ν = λ c + w` with `w ∈ c^⊥`, `B(c, ν) = 2 λ Q(c)` and
`Q(ν) = λ² Q(c) + Q(w)`. -/
theorem perp_decomp_forms (F : IndefForm r) (c w : Fin r → ℝ) (hw : F.B c w = 0) (t : ℝ) :
    F.B c (t • c + w) = 2 * t * F.Q c ∧ F.Q (t • c + w) = t ^ 2 * F.Q c + F.Q w := by
  constructor
  · rw [B_add_right, B_smul_right, B_self, hw]; ring
  · rw [Q_add, Q_smul, B_smul_left, hw]; ring

/-- **Lemma 4.1.2(b)**: `det A < 0`. -/
theorem det_neg (F : IndefForm r) : F.A.det < 0 := by
  obtain ⟨c, hc⟩ := F.exists_neg
  have hc' : F.Q c < 0 := hc
  set M := F.A.map (Int.cast : ℤ → ℝ) with hMdef
  have hdetM : M.det = ((F.A.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) F.A).symm
  set α : ℝ := 2 * F.Q c
  have hα : α < 0 := by simp only [α]; linarith
  set u := M *ᵥ c
  have hB : ∀ x y, F.B x y = x ⬝ᵥ M *ᵥ y := fun x y ↦ rfl
  have hBu : ∀ x, F.B c x = u ⬝ᵥ x := by
    intro x; rw [B_comm, hB, dotProduct_comm]
  have hMs : ∀ i j, M j i = M i j := by
    intro i j; simp only [hMdef, Matrix.map_apply]; rw [F.isSymm.apply i j]
  set c' : Fin r → ℝ := (-2 / α) • c
  set R : Matrix (Fin r) (Fin r) ℝ := 1 + replicateCol (Fin 1) c' * replicateRow (Fin 1) u with hRdef
  have hR : R.det = -1 := by
    rw [hRdef]
    refine (det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) c' u).trans ?_
    have : u ⬝ᵥ c' = -2 := by
      simp only [c']
      rw [dotProduct_smul, ← hBu, B_self]; simp only [smul_eq_mul, α]; field_simp [hc'.ne]
    rw [this]; norm_num
  set N : Matrix (Fin r) (Fin r) ℝ := M + (-2 / α) • (replicateCol (Fin 1) u * replicateRow (Fin 1) u)
  have hNR : M * R = N := by
    rw [hRdef, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec]
    simp only [c', N, mulVec_smul, replicateCol_smul, Matrix.smul_mul]
    rfl
  have hcr : ∀ x, (replicateCol (Fin 1) u * replicateRow (Fin 1) u) *ᵥ x = (u ⬝ᵥ x) • u := by
    intro x; ext i
    simp only [mulVec, dotProduct, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpos : N.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      simp only [N, star_trivial, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        replicateCol_apply, replicateRow_apply, smul_eq_mul, hMs]
      simp [mul_comm]
    · rw [star_trivial]
      have hq : x ⬝ᵥ N *ᵥ x = F.B x x - (2 / α) * F.B c x ^ 2 := by
        simp only [N, add_mulVec, smul_mulVec, hcr, dotProduct_add, dotProduct_smul,
          smul_eq_mul, ← hB, hBu]
        rw [dotProduct_comm x u]; ring
      rw [hq]
      obtain ⟨⟨t, w⟩, ⟨hw, hx'⟩, -⟩ := perp_decomp F hc' x
      simp only at hw hx'
      obtain ⟨h1, h2⟩ := perp_decomp_forms F c w hw t
      rw [hx', h1, B_self, h2]
      have hQw := perp_nonneg F hc' hw
      have hval : 2 * (t ^ 2 * F.Q c + F.Q w) - 2 / α * (2 * t * F.Q c) ^ 2 =
          -(t ^ 2 * α) + 2 * F.Q w := by simp only [α]; field_simp [hc'.ne]; ring
      rw [hval]
      by_cases hw0 : w = 0
      · have ht : t ≠ 0 := by rintro rfl; apply hx; rw [hx', hw0]; simp
        have : 0 < t ^ 2 * -α := mul_pos (by positivity : (0:ℝ) < t ^ 2) (by linarith)
        nlinarith
      · have := perp_posdef F hc' hw hw0
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hα.le]
  have hpos' : (M * R).PosDef := hNR ▸ hpos
  have := hpos'.det_pos
  rw [det_mul, hR, hdetM] at this
  exact_mod_cast (by linarith : ((F.A.det : ℤ) : ℝ) < 0)

/-- **Lemma 4.1.2(c)** (Gram inequality, `p3:eq:gram2`). For `Q(c) < 0` and
`ν = λ c + w` with `w ∈ c^⊥`, `4 Q(c) Q(ν) - B(c, ν)² = 4 Q(c) Q(w)`, and this is `< 0` when
`ν` is not proportional to `c`. -/
theorem gram_ineq (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) (ν : Fin r → ℝ) :
    (∀ (t : ℝ) (w : Fin r → ℝ), F.B c w = 0 → ν = t • c + w →
      4 * F.Q c * F.Q ν - F.B c ν ^ 2 = 4 * F.Q c * F.Q w) ∧
    ((¬ ∃ t : ℝ, ν = t • c) → 4 * F.Q c * F.Q ν - F.B c ν ^ 2 < 0) := by
  have key : ∀ (t : ℝ) (w : Fin r → ℝ), F.B c w = 0 → ν = t • c + w →
      4 * F.Q c * F.Q ν - F.B c ν ^ 2 = 4 * F.Q c * F.Q w := by
    intro t w hw hν
    obtain ⟨h1, h2⟩ := perp_decomp_forms F c w hw t
    rw [hν, h1, h2]; ring
  refine ⟨key, fun hnp ↦ ?_⟩
  obtain ⟨⟨t, w⟩, ⟨hw, hν⟩, -⟩ := perp_decomp F hc ν
  simp only at hw hν
  have hw0 : w ≠ 0 := by rintro rfl; exact hnp ⟨t, by simpa using hν⟩
  rw [key t w hw hν]
  have := perp_posdef F hc hw hw0
  nlinarith

/-- **Lemma 4.1.2(d)**. Let `p₁, p₂` be linearly independent with
`Δ = 4 Q(p₁) Q(p₂) - B(p₁, p₂)² < 0`, `P = span{p₁, p₂}`, `P^⊥ = {w : B(w, p₁) = B(w, p₂) = 0}`.
Then `ℝ^r = P ⊕ P^⊥`, `Q > 0` on `P^⊥ \ {0}`, and for `ν = ν_P + w ∉ P` the Gram determinant
`det (B(vᵢ, vⱼ))` of `(p₁, p₂, ν)` equals `2 Δ Q(w) < 0`. -/
theorem gram_ineq_plane (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hlin : LinearIndependent ℝ ![p₁, p₂])
    (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 < 0) :
    (∀ ν : Fin r → ℝ, ∃! x : (Fin r → ℝ) × (Fin r → ℝ),
      x.1 ∈ Submodule.span ℝ {p₁, p₂} ∧ F.B x.2 p₁ = 0 ∧ F.B x.2 p₂ = 0 ∧ ν = x.1 + x.2) ∧
    (∀ w : Fin r → ℝ, F.B w p₁ = 0 → F.B w p₂ = 0 → w ≠ 0 → 0 < F.Q w) ∧
    (∀ ν νP w : Fin r → ℝ, νP ∈ Submodule.span ℝ {p₁, p₂} → F.B w p₁ = 0 → F.B w p₂ = 0 →
      ν = νP + w → ν ∉ Submodule.span ℝ {p₁, p₂} →
      (Matrix.of fun i j : Fin 3 ↦ F.B (![p₁, p₂, ν] i) (![p₁, p₂, ν] j)).det =
          2 * (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) * F.Q w ∧
        (Matrix.of fun i j : Fin 3 ↦ F.B (![p₁, p₂, ν] i) (![p₁, p₂, ν] j)).det < 0) := by
  clear hlin
  set b₁₁ := F.B p₁ p₁ with hb11
  set b₁₂ := F.B p₁ p₂ with hb12
  set b₂₂ := F.B p₂ p₂ with hb22
  set Δ := 4 * F.Q p₁ * F.Q p₂ - b₁₂ ^ 2
  have hD : b₁₁ * b₂₂ - b₁₂ ^ 2 = Δ := by simp only [b₁₁, b₂₂, B_self, Δ]; ring
  have hD0 : b₁₁ * b₂₂ - b₁₂ ^ 2 ≠ 0 := by rw [hD]; exact hΔ.ne
  have h21 : F.B p₂ p₁ = b₁₂ := B_comm F _ _
  -- `P ∩ P^⊥ = 0`
  have hPP : ∀ a b : ℝ, F.B (a • p₁ + b • p₂) p₁ = 0 → F.B (a • p₁ + b • p₂) p₂ = 0 →
      a • p₁ + b • p₂ = 0 := by
    intro a b h1 h2
    rw [B_add_left, B_smul_left, B_smul_left, h21] at h1
    rw [B_add_left, B_smul_left, B_smul_left] at h2
    have ha : a * (b₁₁ * b₂₂ - b₁₂ ^ 2) = 0 := by linear_combination b₂₂ * h1 - b₁₂ * h2
    have hb : b * (b₁₁ * b₂₂ - b₁₂ ^ 2) = 0 := by linear_combination b₁₁ * h2 - b₁₂ * h1
    rw [(mul_eq_zero.1 ha).resolve_right hD0, (mul_eq_zero.1 hb).resolve_right hD0]; simp
  -- positivity on `P^⊥`
  have hpos : ∀ w : Fin r → ℝ, F.B w p₁ = 0 → F.B w p₂ = 0 → w ≠ 0 → 0 < F.Q w := by
    intro w h1 h2 hw0
    obtain ⟨a, b, hab⟩ := exists_neg_in_plane F hΔ
    refine perp_posdef F hab ?_ hw0
    rw [B_comm, B_add_right, B_smul_right, B_smul_right, h1, h2]; ring
  refine ⟨fun ν ↦ ?_, hpos, fun ν νP w hνP h1 h2 hν hνn ↦ ?_⟩
  · set y₁ := F.B ν p₁
    set y₂ := F.B ν p₂
    set a := (y₁ * b₂₂ - y₂ * b₁₂) / (b₁₁ * b₂₂ - b₁₂ ^ 2)
    set b := (b₁₁ * y₂ - b₁₂ * y₁) / (b₁₁ * b₂₂ - b₁₂ ^ 2)
    refine ⟨(a • p₁ + b • p₂, ν - (a • p₁ + b • p₂)), ⟨?_, ?_, ?_, by simp⟩, ?_⟩
    · exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    · simp only
      rw [B_sub_left, B_add_left, B_smul_left, B_smul_left, h21, ← hb11]
      exact sub_eq_zero.2 (cramer2 hD0).1.symm
    · simp only
      rw [B_sub_left, B_add_left, B_smul_left, B_smul_left, ← hb12, ← hb22]
      exact sub_eq_zero.2 (cramer2 hD0).2.symm
    · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hx₃, hxν⟩
      simp only at hx₁ hx₂ hx₃ hxν
      obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.1 hx₁
      -- the difference lies in `P ∩ P^⊥`
      have hdiff := hPP (a' - a) (b' - b)
      have e : (a' - a) • p₁ + (b' - b) • p₂ = (a' • p₁ + b' • p₂) - (a • p₁ + b • p₂) := by
        simp only [sub_smul]; abel
      rw [e] at hdiff
      have hx₂' : x₂ = ν - (a' • p₁ + b' • p₂) := eq_sub_of_add_eq' hxν.symm
      have k1 : F.B ((a' • p₁ + b' • p₂) - (a • p₁ + b • p₂)) p₁ = 0 := by
        have : (a' • p₁ + b' • p₂) - (a • p₁ + b • p₂) =
            (ν - (a • p₁ + b • p₂)) - x₂ := by rw [hx₂']; abel
        rw [this, B_sub_left, hx₂, sub_zero, B_sub_left, B_add_left, B_smul_left, B_smul_left, h21,
          ← hb11]
        exact sub_eq_zero.2 (cramer2 hD0).1.symm
      have k2 : F.B ((a' • p₁ + b' • p₂) - (a • p₁ + b • p₂)) p₂ = 0 := by
        have : (a' • p₁ + b' • p₂) - (a • p₁ + b • p₂) =
            (ν - (a • p₁ + b • p₂)) - x₂ := by rw [hx₂']; abel
        rw [this, B_sub_left, hx₃, sub_zero, B_sub_left, B_add_left, B_smul_left, B_smul_left,
          ← hb12, ← hb22]
        exact sub_eq_zero.2 (cramer2 hD0).2.symm
      have h0 := sub_eq_zero.1 (hdiff k1 k2)
      rw [Prod.mk.injEq]
      exact ⟨h0, by rw [hx₂', h0]⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hνP
    have hw0 : w ≠ 0 := by
      rintro rfl; apply hνn; rw [hν, add_zero]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    have hw1 : F.B p₁ w = 0 := by rw [B_comm]; exact h1
    have hw2 : F.B p₂ w = 0 := by rw [B_comm]; exact h2
    have hBν1 : F.B p₁ ν = a * b₁₁ + b * b₁₂ := by
      rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hw1]; ring
    have hBν2 : F.B p₂ ν = a * b₁₂ + b * b₂₂ := by
      rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hw2, h21]; ring
    have hBνν : F.B ν ν = a ^ 2 * b₁₁ + 2 * a * b * b₁₂ + b ^ 2 * b₂₂ + 2 * F.Q w := by
      rw [hν, B_self, Q_add, Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right, B_add_left,
        B_smul_left, B_smul_left, hw1, hw2, hb11, hb22, B_self, B_self]
      ring
    have hdet : (Matrix.of fun i j : Fin 3 ↦ F.B (![p₁, p₂, ν] i) (![p₁, p₂, ν] j)).det =
        2 * Δ * F.Q w := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [B_comm F ν p₁, B_comm F ν p₂, h21, hBν1, hBν2, hBνν, ← hD]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have := hpos w h1 h2 hw0
    have : 2 * Δ * F.Q w = 2 * (Δ * F.Q w) := by ring
    nlinarith

/-! ## Row 4.1.3 (`p3:lem:twocomp`) -/

private lemma Q_neg (F : IndefForm r) (x : Fin r → ℝ) : F.Q (-x) = F.Q x := by
  rw [show -x = (-1 : ℝ) • x by simp, Q_smul]; ring

private lemma continuous_B_left (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B c x := by
  change Continuous fun x ↦ c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x
  exact continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- `B(c₁, c₂) ≠ 0` for `Q(c₁), Q(c₂) < 0`. -/
private lemma B_ne_zero_negCone (F : IndefForm r) {c₁ c₂ : Fin r → ℝ} (hc₁ : F.Q c₁ < 0)
    (hc₂ : F.Q c₂ < 0) : F.B c₁ c₂ ≠ 0 := by
  by_cases hp : ∃ t : ℝ, c₂ = t • c₁
  · obtain ⟨t, rfl⟩ := hp
    have ht : t ≠ 0 := by rintro rfl; rw [zero_smul, Q_zero] at hc₂; exact lt_irrefl _ hc₂
    rw [B_smul_right, B_self]
    exact mul_ne_zero ht (by linarith)
  · have h := (gram_ineq F hc₁ c₂).2 hp
    intro h0; rw [h0] at h; nlinarith

/-- The connected component of `c₁` in `N = {Q < 0}` is `{x ∈ N : B(c₁, x) < 0}`. -/
private lemma connectedComponentIn_negCone (F : IndefForm r) {c₁ : Fin r → ℝ} (hc₁ : F.Q c₁ < 0) :
    connectedComponentIn {c | F.Q c < 0} c₁ = {x | F.Q x < 0 ∧ F.B c₁ x < 0} := by
  set N : Set (Fin r → ℝ) := {c | F.Q c < 0}
  set S : Set (Fin r → ℝ) := {x | F.Q x < 0 ∧ F.B c₁ x < 0}
  have hc₁S : c₁ ∈ S := ⟨hc₁, by rw [B_self]; linarith⟩
  have hne : ∀ x ∈ N, F.B c₁ x ≠ 0 := fun x hx ↦ B_ne_zero_negCone F hc₁ hx
  apply Subset.antisymm
  · have hu : IsOpen {x | F.B c₁ x < 0} := isOpen_lt (continuous_B_left F c₁) continuous_const
    have hv : IsOpen {x | 0 < F.B c₁ x} := isOpen_lt continuous_const (continuous_B_left F c₁)
    have hsub := (isPreconnected_connectedComponentIn (F := N) (x := c₁)).subset_left_of_subset_union
      hu hv (Set.disjoint_left.2 fun x h1 h2 ↦ lt_asymm (show F.B c₁ x < 0 from h1) (show 0 < F.B c₁ x from h2))
      (fun x hx ↦ (lt_or_gt_of_ne (hne x (connectedComponentIn_subset _ _ hx))))
      ⟨c₁, mem_connectedComponentIn hc₁, hc₁S.2⟩
    exact fun x hx ↦ ⟨connectedComponentIn_subset _ _ hx, hsub hx⟩
  · refine (StarConvex.isPathConnected ?_ hc₁S).isConnected.isPreconnected.subset_connectedComponentIn
      hc₁S fun x hx ↦ hx.1
    intro y hy a b ha hb hab
    have hQ : F.Q (a • c₁ + b • y) = a ^ 2 * F.Q c₁ + a * b * F.B c₁ y + b ^ 2 * F.Q y := by
      rw [Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right]; ring
    have hB : F.B c₁ (a • c₁ + b • y) = a * (2 * F.Q c₁) + b * F.B c₁ y := by
      rw [B_add_right, B_smul_right, B_smul_right, B_self]
    have h1 := hy.1
    have h2 := hy.2
    rcases ha.lt_or_eq with ha' | ha'
    · refine ⟨?_, ?_⟩
      · rw [hQ]
        have : 0 < a ^ 2 := by positivity
        nlinarith [mul_nonneg ha hb, sq_nonneg b, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h1.le,
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) h2.le]
      · rw [hB]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hb h2.le]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy


/-- **Lemma 4.1.3** (`p3:lem:twocomp`). On `N = {c : Q(c) < 0}`: `B(c₁, c₂) ≠ 0` for
`c₁, c₂ ∈ N`; `c₁, c₂` lie in the same connected component of `N` iff `B(c₁, c₂) < 0`; and
`N` has exactly two components, interchanged by `c ↦ -c`. -/
theorem negCone_twoComponents (F : IndefForm r) :
    let N : Set (Fin r → ℝ) := {c | F.Q c < 0}
    (∀ c₁ ∈ N, ∀ c₂ ∈ N, F.B c₁ c₂ ≠ 0) ∧
    (∀ c₁ ∈ N, ∀ c₂ ∈ N, c₂ ∈ connectedComponentIn N c₁ ↔ F.B c₁ c₂ < 0) ∧
    (∀ c ∈ N, -c ∈ N ∧ -c ∉ connectedComponentIn N c ∧
      ∀ c' ∈ N, c' ∈ connectedComponentIn N c ∨ c' ∈ connectedComponentIn N (-c)) ∧
    (∀ c ∈ N, (fun x ↦ -x) '' connectedComponentIn N c = connectedComponentIn N (-c)) := by
  intro N
  have hN : ∀ c ∈ N, connectedComponentIn N c = {x | F.Q x < 0 ∧ F.B c x < 0} :=
    fun c hc ↦ connectedComponentIn_negCone F hc
  have hne : ∀ c₁ ∈ N, ∀ c₂ ∈ N, F.B c₁ c₂ ≠ 0 := fun c₁ hc₁ c₂ hc₂ ↦ B_ne_zero_negCone F hc₁ hc₂
  refine ⟨hne, fun c₁ hc₁ c₂ hc₂ ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hN c₁ hc₁]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc₂, h⟩⟩
  · have hc' : F.Q c < 0 := hc
    have hnc : -c ∈ N := by show F.Q (-c) < 0; rw [Q_neg]; exact hc'
    refine ⟨hnc, ?_, fun c' hc' ↦ ?_⟩
    · rw [hN c hc]; rintro ⟨-, h⟩
      rw [show -c = (-1 : ℝ) • c by simp, B_smul_right, B_self] at h; linarith
    · rw [hN c hc, hN (-c) hnc]
      rcases lt_or_gt_of_ne (hne c hc c' hc') with h | h
      · exact Or.inl ⟨hc', h⟩
      · refine Or.inr ⟨hc', ?_⟩
        rw [show -c = (-1 : ℝ) • c by simp, B_smul_left]; linarith
  · have hnc : -c ∈ N := by show F.Q (-c) < 0; rw [Q_neg]; exact hc
    rw [hN c hc, hN (-c) hnc]
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨by rw [Q_neg]; exact hy1, ?_⟩
      rw [show -c = (-1 : ℝ) • c by simp, show -y = (-1 : ℝ) • y by simp, B_smul_left,
        B_smul_right]; linarith
    · rintro ⟨hx1, hx2⟩
      refine ⟨-x, ⟨by rw [Q_neg]; exact hx1, ?_⟩, neg_neg x⟩
      rw [show -c = (-1 : ℝ) • c by simp] at hx2
      rw [show -x = (-1 : ℝ) • x by simp, B_smul_right]; rw [B_smul_left] at hx2; linarith

/-! ## Row 4.1.4 (`p3:def:cone`) -/

/-- **Definition 4.1.4** (`p3:def:cone`): for `Q(c₀) < 0`, `coneCQ A c₀` is the connected
component of `{Q < 0}` containing `c₀`. -/
theorem coneCQ_eq_connectedComponentIn (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0) :
    coneCQ F.A c₀ = connectedComponentIn {c | F.Q c < 0} c₀ := by
  rw [connectedComponentIn_negCone F hc₀]
  ext x
  simp only [coneCQ, mem_ofPred_eq]
  change F.Q x < 0 ∧ F.B x c₀ < 0 ↔ F.Q x < 0 ∧ F.B c₀ x < 0
  rw [B_comm F x c₀]

/-! ## Row 4.1.5 (`p3:lem:cuspside`) -/

/-- Two vectors of `C_Q` pair negatively. -/
private lemma coneCQ_pair_neg (F : IndefForm r) {c₀ x y : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hx : x ∈ coneCQ F.A c₀) (hy : y ∈ coneCQ F.A c₀) : F.B x y < 0 := by
  rw [coneCQ_eq_connectedComponentIn F hc₀] at hx hy
  rw [connectedComponentIn_eq hx] at hy
  have hx' : F.Q x < 0 := connectedComponentIn_subset _ _ hx
  rw [connectedComponentIn_negCone F hx'] at hy
  exact hy.2

/-- **Lemma 4.1.5** (`p3:lem:cuspside`). If `c ∈ S_Q` and `c' ∈ C_Q` is arbitrary, then
`B(c, c') < 0`. -/
theorem cusp_pairing_neg (F : IndefForm r) {c₀ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    {c c' : Fin r → ℝ} (hc : c ∈ cuspSQ F.A c₀) (hc' : c' ∈ coneCQ F.A c₀) :
    F.B c c' < 0 := by
  obtain ⟨v, -, -, hQc, hBc⟩ := hc
  change F.Q c = 0 at hQc
  change F.B c c₀ < 0 at hBc
  have hc'Q : F.Q c' < 0 := hc'.1
  -- `c + t c₀ ∈ C_Q` for `t > 0`
  have hmem : ∀ t : ℝ, 0 < t → c + t • c₀ ∈ coneCQ F.A c₀ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · change F.Q (c + t • c₀) < 0
      rw [Q_add, Q_smul, B_smul_right, hQc]
      nlinarith [mul_pos ht ht]
    · change F.B (c + t • c₀) c₀ < 0
      rw [B_add_left, B_smul_left, B_self]
      nlinarith
  have hlt : ∀ t : ℝ, 0 < t → F.B c c' + t * F.B c₀ c' < 0 := by
    intro t ht
    have := coneCQ_pair_neg F hc₀ (hmem t ht) hc'
    rwa [B_add_left, B_smul_left] at this
  have hle : F.B c c' ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set k := |F.B c₀ c'| + 1
    have hk : 0 < k := by positivity
    have h := hlt (F.B c c' / (2 * k)) (by positivity)
    have h1 : -(F.B c c' / (2 * k)) * k ≤ F.B c c' / (2 * k) * F.B c₀ c' := by
      have := neg_abs_le (F.B c₀ c')
      have h2 : 0 ≤ F.B c c' / (2 * k) := by positivity
      nlinarith
    have h3 : F.B c c' / (2 * k) * k = F.B c c' / 2 := by field_simp
    nlinarith
  rcases hle.lt_or_eq with h | h
  · exact h
  exfalso
  have hc0 : c ≠ 0 := by rintro rfl; rw [B_zero_left] at hBc; exact lt_irrefl _ hBc
  have := perp_posdef F hc'Q (by rw [B_comm]; exact h) hc0
  linarith

/-- Lemma 4.1.5, consequence: `S_Q` does not depend on the reference vector `c₀ ∈ C_Q`. -/
theorem cuspSQ_indep (F : IndefForm r) {c₀ c₀' : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₀' : c₀' ∈ coneCQ F.A c₀) : cuspSQ F.A c₀' = cuspSQ F.A c₀ := by
  have hQ' : F.Q c₀' < 0 := hc₀'.1
  have hc₀mem : c₀ ∈ coneCQ F.A c₀' := by
    refine ⟨hc₀, ?_⟩
    change F.B c₀ c₀' < 0
    rw [B_comm]; exact hc₀'.2
  ext c
  constructor
  · intro hc
    obtain ⟨v, hv, hp, hQc, -⟩ := id hc
    exact ⟨v, hv, hp, hQc, cusp_pairing_neg F hQ' hc hc₀mem⟩
  · intro hc
    obtain ⟨v, hv, hp, hQc, -⟩ := id hc
    exact ⟨v, hv, hp, hQc, cusp_pairing_neg F hc₀ hc hc₀'⟩

end MockTheta.IndefiniteTheta
