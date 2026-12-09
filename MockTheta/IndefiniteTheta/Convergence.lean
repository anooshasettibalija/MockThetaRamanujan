import Mathlib
import MockTheta.LerchSums.CorrectionR
import MockTheta.IndefiniteTheta.Defs
import MockTheta.IndefiniteTheta.Setup
import MockTheta.IndefiniteTheta.Theta

/-!
# Convergence of indefinite theta series

Chapter 4 of the TeX: Indefinite Theta Series.
TeX sections: §4.3 Convergence.

The positive definite majorants `Q_c` and `Q^+`, the closure lemma for pairs of cone vectors, lattice
sums of exponentials, the bound on the weight `ρ`, and Zwegers' Proposition 2.4: absolute and
(locally) uniform convergence of `ϑ_{a,b}` and of `ϑ(z; τ)`.

## Main declarations
* `MockTheta.IndefiniteTheta.quadFormQc`, `MockTheta.IndefiniteTheta.Qc_posdef` — Lemma `p3:lem:Qc` (Zwegers 2.5), with
  `Qc_eq_on_perp`, `Qc_ge`.
* `MockTheta.IndefiniteTheta.quadFormPlus`, `MockTheta.IndefiniteTheta.Qplus_posdef` — Lemma `p3:lem:Qplus` (Zwegers 2.6).
* `MockTheta.IndefiniteTheta.closure_pair` — Lemma `p3:lem:closurepair`.
* `MockTheta.IndefiniteTheta.lattice_sum_exp_linear` — Lemma `p3:lem:latticesum` (with `latticeShellCount`,
  `summable_exp_neg_norm`).
* `MockTheta.IndefiniteTheta.indefWeight_bound` — Lemma `p3:lem:intbound`.
* `MockTheta.IndefiniteTheta.indefTheta_summable` — Proposition `p3:prop:conv` (the bound `p3:eq:Mn`), with
  `indefTheta_summable_interior` (`Y = ∞` for `c₁, c₂ ∈ C_Q`), `indefTheta_tendstoUniformlyOn`,
  `indefTheta_tendstoLocallyUniformlyOn` (consequence (a)) and `indefThetaZ_tendstoUniformlyOn`
  (consequence (b)).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `4.3.1`, `4.3.2`, `4.3.3`,
`4.3.4`, `4.3.5`, `4.3.6`.

Norms on `ℝ^r = Fin r → ℝ` are Mathlib's sup norm. The TeX allows "some norm"; all norms on `ℝ^r` are
equivalent, so every statement here with the sup norm is equivalent to the one with any other norm
(constants change).
-/

namespace MockTheta.IndefiniteTheta

open Complex Real Matrix Filter Topology Set
open MockTheta.LerchSums (betaFn)

variable {r : ℕ}

/-! ### Basic algebra of `Q` and `B` (private copies; the Setup versions are private) -/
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



private lemma Q_neg (F : IndefForm r) (x : Fin r → ℝ) : F.Q (-x) = F.Q x := by
  rw [show -x = (-1 : ℝ) • x by simp, Q_smul]; ring

/-- `Q(ν)` for `ν = ν_P + w`, `ν_P ∈ span{p₁, p₂}`, `w ⊥ p₁, p₂` (`p3:lem:closurepair`(c)). -/
private lemma plane_formula (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 ≠ 0) {ν νP w : Fin r → ℝ}
    (hνP : νP ∈ Submodule.span ℝ ({p₁, p₂} : Set (Fin r → ℝ))) (h1 : F.B w p₁ = 0)
    (h2 : F.B w p₂ = 0) (hν : ν = νP + w) :
    F.Q ν = F.Q w + (F.Q p₂ * F.B p₁ ν ^ 2 + F.Q p₁ * F.B p₂ ν ^ 2 -
      F.B p₁ p₂ * F.B p₁ ν * F.B p₂ ν) / (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hνP
  have hw1 : F.B p₁ w = 0 := by rw [B_comm]; exact h1
  have hw2 : F.B p₂ w = 0 := by rw [B_comm]; exact h2
  have hx1 : F.B p₁ ν = α * (2 * F.Q p₁) + β * F.B p₁ p₂ := by
    rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hw1, B_self]; ring
  have hx2 : F.B p₂ ν = α * F.B p₁ p₂ + β * (2 * F.Q p₂) := by
    rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hw2, B_self, B_comm F p₂ p₁]; ring
  have hQ : F.Q ν = α ^ 2 * F.Q p₁ + β ^ 2 * F.Q p₂ + α * β * F.B p₁ p₂ + F.Q w := by
    rw [hν, Q_add, Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right, B_add_left, B_smul_left,
      B_smul_left, hw1, hw2]; ring
  have hN : F.Q p₂ * F.B p₁ ν ^ 2 + F.Q p₁ * F.B p₂ ν ^ 2 - F.B p₁ p₂ * F.B p₁ ν * F.B p₂ ν =
      (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) *
        (α ^ 2 * F.Q p₁ + β ^ 2 * F.Q p₂ + α * β * F.B p₁ p₂) := by
    rw [hx1, hx2]; ring
  rw [hQ, hN, mul_div_cancel_left₀ _ hΔ]; ring

/-- Decomposition along a plane of negative Gram determinant: `Q(ν) = Q(w) + q(x₁, x₂)` with
`Q(w) ≥ 0`, and `ν = 0` if `w = 0`, `x₁ = x₂ = 0`. -/
private lemma plane_decomp (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
    (hlin : LinearIndependent ℝ ![p₁, p₂]) (hΔ : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 < 0)
    (ν : Fin r → ℝ) :
    ∃ w : Fin r → ℝ, F.B w p₁ = 0 ∧ F.B w p₂ = 0 ∧ 0 ≤ F.Q w ∧ (w ≠ 0 → 0 < F.Q w) ∧
      F.Q ν = F.Q w + (F.Q p₂ * F.B p₁ ν ^ 2 + F.Q p₁ * F.B p₂ ν ^ 2 -
        F.B p₁ p₂ * F.B p₁ ν * F.B p₂ ν) / (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) ∧
      (w = 0 → F.B p₁ ν = 0 → F.B p₂ ν = 0 → ν = 0) := by
  obtain ⟨hdec, hpos, -⟩ := gram_ineq_plane F hlin hΔ
  obtain ⟨⟨νP, w⟩, ⟨hP, h1, h2, hν⟩, -⟩ := hdec ν
  simp only at hP h1 h2 hν
  have hw : 0 ≤ F.Q w := by
    by_cases hw0 : w = 0
    · rw [hw0, Q_zero]
    · exact (hpos w h1 h2 hw0).le
  refine ⟨w, h1, h2, hw, hpos w h1 h2, plane_formula F hΔ.ne hP h1 h2 hν, fun hw0 hx1 hx2 ↦ ?_⟩
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hP
  rw [hw0, add_zero] at hν
  subst hν
  rw [B_add_right, B_smul_right, B_smul_right, B_self] at hx1
  rw [B_add_right, B_smul_right, B_smul_right, B_self, B_comm F p₂ p₁] at hx2
  have hD : 4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2 ≠ 0 := hΔ.ne
  have ha : α * (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) = 0 := by
    linear_combination (2 * F.Q p₂) * hx1 - F.B p₁ p₂ * hx2
  have hb : β * (4 * F.Q p₁ * F.Q p₂ - F.B p₁ p₂ ^ 2) = 0 := by
    linear_combination (2 * F.Q p₁) * hx2 - F.B p₁ p₂ * hx1
  rw [(mul_eq_zero.1 ha).resolve_right hD, (mul_eq_zero.1 hb).resolve_right hD]; simp

/-- The algebra of `p3:lem:Qc`: with `L` a root of `q q₀ L² - (β² - 2 q q₀) L + q q₀`, the
quadratic form in `(x, x₀)` below is a square divided by `4a`. -/
private lemma Qc_ge_algebra {q q₀ β L x x₀ : ℝ} (hq : q ≠ 0) (hq₀ : q₀ ≠ 0)
    (hΔ : 4 * q * q₀ - β ^ 2 ≠ 0) (ha : (1 - L) * q₀ / (4 * q * q₀ - β ^ 2) - 1 / (2 * q) ≠ 0)
    (hroot : q * q₀ * L ^ 2 - (β ^ 2 - 2 * (q * q₀)) * L + q * q₀ = 0) :
    (1 - L) * ((q₀ * x ^ 2 + q * x₀ ^ 2 - β * x * x₀) / (4 * q * q₀ - β ^ 2)) - x ^ 2 / (2 * q) +
        L * (x₀ ^ 2 / (2 * q₀)) =
      (2 * ((1 - L) * q₀ / (4 * q * q₀ - β ^ 2) - 1 / (2 * q)) * x +
          (-(1 - L) * β / (4 * q * q₀ - β ^ 2)) * x₀) ^ 2 /
        (4 * ((1 - L) * q₀ / (4 * q * q₀ - β ^ 2) - 1 / (2 * q))) := by
  set Δ := 4 * q * q₀ - β ^ 2 with hΔdef
  set a := (1 - L) * q₀ / Δ - 1 / (2 * q) with hadef
  have key : (1 - L) * ((q₀ * x ^ 2 + q * x₀ ^ 2 - β * x * x₀) / Δ) - x ^ 2 / (2 * q) +
        L * (x₀ ^ 2 / (2 * q₀)) - (2 * a * x + (-(1 - L) * β / Δ) * x₀) ^ 2 / (4 * a) =
      -x₀ ^ 2 * (q * q₀ * L ^ 2 - (β ^ 2 - 2 * (q * q₀)) * L + q * q₀) / (4 * a * Δ * (q * q₀)) := by
    have ha2 : a * (2 * q * Δ) = (1 - L) * q₀ * (2 * q) - Δ := by
      rw [hadef]; field_simp
    field_simp
    rw [hadef]
    field_simp
    rw [hΔdef]
    ring
  rw [hroot, mul_zero, zero_div, sub_eq_zero] at key
  exact key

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

/-! ## Row 4.3.1 (`p3:lem:Qc`) -/

/-- `Q_c(ν) = Q(ν) - B(c, ν)² / (2 Q(c))` (`p3:lem:Qc`). -/
noncomputable def quadFormQc (A : Matrix (Fin r) (Fin r) ℤ) (c ν : Fin r → ℝ) : ℝ :=
  quadForm A ν - bilinForm A c ν ^ 2 / (2 * quadForm A c)

/-- **Lemma 4.3.1** (`p3:lem:Qc`, Zwegers 2.5): for `c ∈ C_Q`, `Q_c` is positive definite. -/
theorem Qc_posdef (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀)
    {ν : Fin r → ℝ} (hν : ν ≠ 0) : 0 < quadFormQc F.A c ν := by
  clear hc₀
  have hcQ : F.Q c < 0 := hc.1
  obtain ⟨⟨t, w⟩, ⟨hw, hνd⟩, -⟩ := perp_decomp F hcQ ν
  simp only at hw hνd
  obtain ⟨h1, h2⟩ := perp_decomp_forms F c w hw t
  change 0 < F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
  rw [hνd, h1, h2]
  have e : t ^ 2 * F.Q c + F.Q w - (2 * t * F.Q c) ^ 2 / (2 * F.Q c) = F.Q w + t ^ 2 * -F.Q c := by
    field_simp [hcQ.ne]; ring
  rw [e]
  by_cases hw0 : w = 0
  · have ht : t ≠ 0 := by rintro rfl; apply hν; rw [hνd, hw0]; simp
    rw [hw0, Q_zero, zero_add]
    exact mul_pos (by positivity) (by linarith)
  · have := perp_posdef F hcQ hw hw0
    nlinarith [sq_nonneg t]

/-- Lemma 4.3.1: `Q_c = Q` on `c^⊥`. -/
theorem Qc_eq_on_perp (A : Matrix (Fin r) (Fin r) ℤ) (c w : Fin r → ℝ) (hw : bilinForm A c w = 0) :
    quadFormQc A c w = quadForm A w := by
  simp [quadFormQc, hw]

/-- Lemma 4.3.1: for `c, c₀ ∈ C_Q`, `Q_c(ν) ≥ λ_{c,c₀} Q_{c₀}(ν)` for all `ν`, with
`λ_{c,c₀} = (B(c,c₀)² - 2Q(c)Q(c₀) - |B(c,c₀)| √(B(c,c₀)² - 4Q(c)Q(c₀))) / (2Q(c)Q(c₀)) > 0`. -/
theorem Qc_ge (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQ F.A c₀) :
    let lam : ℝ := (F.B c c₀ ^ 2 - 2 * F.Q c * F.Q c₀ -
        |F.B c c₀| * Real.sqrt (F.B c c₀ ^ 2 - 4 * F.Q c * F.Q c₀)) / (2 * F.Q c * F.Q c₀)
    0 < lam ∧ ∀ ν : Fin r → ℝ, lam * quadFormQc F.A c₀ ν ≤ quadFormQc F.A c ν := by
  intro lam
  have hq : F.Q c < 0 := hc.1
  set q := F.Q c with hqdef
  set q₀ := F.Q c₀ with hq₀def
  set β := F.B c c₀ with hβdef
  set P := q * q₀ with hPdef
  have hP : 0 < P := mul_pos_of_neg_of_neg hq hc₀
  have hc0 : c ≠ 0 := by rintro rfl; rw [hqdef, Q_zero] at hq; exact lt_irrefl _ hq
  -- `β² ≥ 4 q q₀`, strictly unless `c₀ ∥ c`
  have hdisc : 4 * P ≤ β ^ 2 := by
    by_cases hp : ∃ t : ℝ, c₀ = t • c
    · obtain ⟨t, ht⟩ := hp
      have e1 : β = 2 * t * q := by rw [hβdef, ht, B_smul_right, B_self]; ring
      have e2 : q₀ = t ^ 2 * q := by rw [hq₀def, ht, Q_smul]
      rw [hPdef, e1, e2]; nlinarith
    · have := (gram_ineq F hq c₀).2 hp
      rw [hPdef]; nlinarith
  set s := Real.sqrt (β ^ 2 - 4 * q * q₀) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = β ^ 2 - 4 * P := by rw [hsdef, Real.sq_sqrt (by rw [hPdef] at hdisc; linarith)]; ring
  have hsβ : s ≤ |β| := by
    rw [hsdef, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [hPdef] at hdisc; nlinarith)
  have hlam0 : lam = (β ^ 2 - 2 * q * q₀ - |β| * s) / (2 * q * q₀) := rfl
  have hlam : lam = (β ^ 2 - 2 * P - |β| * s) / (2 * P) := by rw [hlam0, hPdef]; ring
  have hβ2 : |β| ^ 2 = β ^ 2 := sq_abs β
  -- `0 < λ ≤ 1` and `P λ² - (β² - 2P) λ + P = 0`
  have hlam_pos : 0 < lam := by
    rw [hlam]
    apply div_pos _ (by linarith)
    have h1 : 0 < β ^ 2 - 2 * P := by linarith
    have h2 : (|β| * s) ^ 2 < (β ^ 2 - 2 * P) ^ 2 := by
      rw [mul_pow, hβ2, hs2]; nlinarith
    have h3 : 0 ≤ |β| * s := mul_nonneg (abs_nonneg _) hs0
    by_contra hcon
    push Not at hcon
    nlinarith
  have hlam_le : lam ≤ 1 := by
    rw [hlam, div_le_one (by linarith)]
    have : s ^ 2 ≤ |β| * s := by nlinarith
    nlinarith
  have hroot : P * lam ^ 2 - (β ^ 2 - 2 * P) * lam + P = 0 := by
    rw [hlam]; field_simp
    have : β ^ 2 * s ^ 2 = |β| ^ 2 * s ^ 2 := by rw [hβ2]
    nlinarith [hs2]
  refine ⟨hlam_pos, fun ν ↦ ?_⟩
  change lam * (F.Q ν - F.B c₀ ν ^ 2 / (2 * q₀)) ≤ F.Q ν - F.B c ν ^ 2 / (2 * q)
  by_cases hp : ∃ t : ℝ, c₀ = t • c
  · -- `c₀ = t c`: `λ = 1` and `Q_{c₀} = Q_c`
    obtain ⟨t, ht⟩ := hp
    have htne : t ≠ 0 := by
      rintro rfl; rw [zero_smul] at ht; rw [hq₀def, ht, Q_zero] at hc₀; exact lt_irrefl _ hc₀
    have e1 : β = 2 * t * q := by rw [hβdef, ht, B_smul_right, B_self]; ring
    have e2 : q₀ = t ^ 2 * q := by rw [hq₀def, ht, Q_smul]
    have hs : s = 0 := by
      rw [hsdef, e1, e2]
      rw [show (2 * t * q) ^ 2 - 4 * q * (t ^ 2 * q) = 0 by ring, Real.sqrt_zero]
    have hl1 : lam = 1 := by
      rw [hlam, hs, mul_zero, sub_zero, hPdef, e1, e2]
      have hne : 2 * (q * (t ^ 2 * q)) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero hq.ne (mul_ne_zero (pow_ne_zero 2 htne) hq.ne))
      rw [div_eq_one_iff_eq hne]; ring
    have e3 : F.B c₀ ν = t * F.B c ν := by rw [ht, B_smul_left]
    rw [hl1, one_mul, e3, e2]
    apply le_of_eq; field_simp
  · -- independent case: `ν = ν_P + w`
    have hlin := linIndep_of_not_prop hc0 hp
    have hΔ : 4 * q * q₀ - β ^ 2 < 0 := (gram_ineq F hq c₀).2 hp
    obtain ⟨w, -, -, hw, -, hQν, -⟩ := plane_decomp F hlin hΔ ν
    rw [hQν]
    set x := F.B c ν
    set x₀ := F.B c₀ ν
    set Δ := 4 * q * q₀ - β ^ 2
    -- the quadratic form in `(x, x₀)`
    set a := (1 - lam) * q₀ / Δ - 1 / (2 * q)
    set b := -(1 - lam) * β / Δ
    have hq0 : q ≠ 0 := hq.ne
    have hq₀0 : q₀ ≠ 0 := hc₀.ne
    have hΔ0 : Δ ≠ 0 := hΔ.ne
    have ha : 0 < a := by
      have h1 : 0 ≤ (1 - lam) * q₀ / Δ := div_nonneg_of_nonpos (by nlinarith) hΔ.le
      have h2 : 0 < -(1 / (2 * q)) := by
        rw [neg_pos, one_div]; exact inv_lt_zero.2 (by linarith)
      simp only [a]; linarith
    have hkey : (1 - lam) * ((q₀ * x ^ 2 + q * x₀ ^ 2 - β * x * x₀) / Δ) - x ^ 2 / (2 * q) +
        lam * (x₀ ^ 2 / (2 * q₀)) = (2 * a * x + b * x₀) ^ 2 / (4 * a) :=
      Qc_ge_algebra hq0 hq₀0 hΔ0 ha.ne' (by rw [← hPdef]; exact hroot)
    have hsq : 0 ≤ (2 * a * x + b * x₀) ^ 2 / (4 * a) := by positivity
    have : 0 ≤ (1 - lam) * F.Q w := mul_nonneg (by linarith) hw
    nlinarith [hkey]

/-! ## Row 4.3.2 (`p3:lem:Qplus`) -/

/-- `Q⁺(ν) = Q(ν) + B(c₁, c₂) / (4 Q(c₁) Q(c₂) - B(c₁, c₂)²) · B(c₁, ν) B(c₂, ν)`
(`p3:lem:Qplus`). -/
noncomputable def quadFormPlus (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ ν : Fin r → ℝ) : ℝ :=
  quadForm A ν +
    bilinForm A c₁ c₂ / (4 * quadForm A c₁ * quadForm A c₂ - bilinForm A c₁ c₂ ^ 2) *
      (bilinForm A c₁ ν * bilinForm A c₂ ν)

/-- **Lemma 4.3.2** (`p3:lem:Qplus`, Zwegers 2.6): for linearly independent `c₁, c₂ ∈ C_Q`,
`Q⁺` is positive definite. -/
theorem Qplus_posdef (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀)
    (hlin : LinearIndependent ℝ ![c₁, c₂]) {ν : Fin r → ℝ} (hν : ν ≠ 0) :
    0 < quadFormPlus F.A c₁ c₂ ν := by
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  have hc0 : c₁ ≠ 0 := by rintro rfl; rw [Q_zero] at hq₁; exact lt_irrefl _ hq₁
  have hp : ¬ ∃ t : ℝ, c₂ = t • c₁ := by
    rintro ⟨t, ht⟩
    rw [LinearIndependent.pair_iff] at hlin
    have := hlin t (-1) (by rw [ht]; simp)
    norm_num at this
  have hΔ := (gram_ineq F hq₁ c₂).2 hp
  obtain ⟨w, -, -, hw, hwpos, hQν, hzero⟩ := plane_decomp F hlin hΔ ν
  change 0 < F.Q ν + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) * (F.B c₁ ν * F.B c₂ ν)
  rw [hQν]
  set x₁ := F.B c₁ ν
  set x₂ := F.B c₂ ν
  set Δ := 4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2
  have e : F.Q w + (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2 - F.B c₁ c₂ * x₁ * x₂) / Δ +
      F.B c₁ c₂ / Δ * (x₁ * x₂) = F.Q w + (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2) / Δ := by
    field_simp [hΔ.ne]; ring
  rw [e]
  have hnum : F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₁) hq₂.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₂) hq₁.le]
  have h1 : 0 ≤ (F.Q c₂ * x₁ ^ 2 + F.Q c₁ * x₂ ^ 2) / Δ := div_nonneg_of_nonpos hnum hΔ.le
  by_cases hw0 : w = 0
  · rw [hw0, Q_zero, zero_add]
    -- then `x₁ ≠ 0` or `x₂ ≠ 0`
    have hx : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h; push Not at h; exact hν (hzero hw0 h.1 h.2)
    apply div_pos_of_neg_of_neg _ hΔ
    rcases hx with hx | hx
    · have : 0 < x₁ ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₂) hq₁.le]
    · have : 0 < x₂ ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₁) hq₂.le]
  · linarith [hwpos hw0]

/-! ## Row 4.3.3 (`p3:lem:closurepair`) -/

/-- Two vectors of `C_Q` pair negatively (from 4.1.3, 4.1.4). -/
private lemma coneCQ_pair_neg' (F : IndefForm r) {c₀ x y : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hx : x ∈ coneCQ F.A c₀) (hy : y ∈ coneCQ F.A c₀) : F.B x y < 0 := by
  rw [coneCQ_eq_connectedComponentIn F hc₀] at hx hy
  rw [connectedComponentIn_eq hx] at hy
  have hx' : F.Q x < 0 := connectedComponentIn_subset _ _ hx
  exact ((negCone_twoComponents F).2.1 x hx' y (connectedComponentIn_subset _ _ hy)).1 hy

private lemma continuous_Q (F : IndefForm r) : Continuous fun x ↦ F.Q x := by
  change Continuous fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x)
  exact continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))

private lemma continuous_B_right (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B x c := by
  change Continuous fun x ↦ x ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ c
  exact continuous_id.dotProduct continuous_const

/-- `B(c₁, c₂) < 0` for two linearly independent vectors of `C̄_Q`. -/
private lemma coneCQbar_pair_neg (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀)
    (hlin : LinearIndependent ℝ ![c₁, c₂]) : F.B c₁ c₂ < 0 := by
  rcases hc₁ with h₁ | h₁ <;> rcases hc₂ with h₂ | h₂
  · exact coneCQ_pair_neg' F hc₀ h₁ h₂
  · rw [B_comm]; exact cusp_pairing_neg F hc₀ h₂ h₁
  · exact cusp_pairing_neg F hc₀ h₁ h₂
  · -- both cusps
    obtain ⟨v₁, -, -, hQ₁, hB₁⟩ := id h₁
    obtain ⟨v₂, -, -, hQ₂, hB₂⟩ := id h₂
    change F.Q c₁ = 0 at hQ₁
    change F.Q c₂ = 0 at hQ₂
    change F.B c₁ c₀ < 0 at hB₁
    change F.B c₂ c₀ < 0 at hB₂
    have hmem : ∀ t : ℝ, 0 < t → c₁ + t • c₀ ∈ coneCQ F.A c₀ := by
      intro t ht
      refine ⟨?_, ?_⟩
      · change F.Q (c₁ + t • c₀) < 0
        rw [Q_add, Q_smul, B_smul_right, hQ₁]; nlinarith [mul_pos ht ht]
      · change F.B (c₁ + t • c₀) c₀ < 0
        rw [B_add_left, B_smul_left, B_self]; nlinarith
    have hlt : ∀ t : ℝ, 0 < t → F.B c₂ c₁ + t * F.B c₂ c₀ < 0 := by
      intro t ht
      have := cusp_pairing_neg F hc₀ h₂ (hmem t ht)
      rwa [B_add_right, B_smul_right] at this
    have hle : F.B c₁ c₂ ≤ 0 := by
      rw [B_comm]
      by_contra hpos
      push Not at hpos
      set k := |F.B c₂ c₀| + 1
      have hk : 0 < k := by positivity
      have h := hlt (F.B c₂ c₁ / (2 * k)) (by positivity)
      have h1 : -(F.B c₂ c₁ / (2 * k)) * k ≤ F.B c₂ c₁ / (2 * k) * F.B c₂ c₀ := by
        have := neg_abs_le (F.B c₂ c₀)
        have h2 : 0 ≤ F.B c₂ c₁ / (2 * k) := by positivity
        nlinarith
      have h3 : F.B c₂ c₁ / (2 * k) * k = F.B c₂ c₁ / 2 := by field_simp
      nlinarith
    rcases hle.lt_or_eq with h | h
    · exact h
    exfalso
    -- `v = B(c₂, c₀) c₁ - B(c₁, c₀) c₂ ∈ P ∩ c₀^⊥` has `Q(v) = 0`
    set v := F.B c₂ c₀ • c₁ - F.B c₁ c₀ • c₂
    have hv0 : v ≠ 0 := by
      intro hv
      rw [LinearIndependent.pair_iff] at hlin
      have := (hlin (F.B c₂ c₀) (-F.B c₁ c₀) (by rw [← hv]; simp [v, sub_eq_add_neg])).1
      exact hB₂.ne this
    have hvc : F.B c₀ v = 0 := by
      simp only [v]; rw [B_sub_right, B_smul_right, B_smul_right, B_comm F c₀ c₁, B_comm F c₀ c₂]; ring
    have hQv : F.Q v = 0 := by
      have e : v = F.B c₂ c₀ • c₁ + (-F.B c₁ c₀) • c₂ := by simp [v, sub_eq_add_neg]
      rw [e, Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right, hQ₁, hQ₂, h]; ring
    have := perp_posdef F hc₀ hvc hv0
    linarith

/-- A vector of negative norm in a plane with negative Gram determinant. -/
private lemma exists_neg_in_plane' (F : IndefForm r) {p₁ p₂ : Fin r → ℝ}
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

/-- `Q(w) ≥ κ ‖w‖²` on a subspace where `Q` is positive definite. -/
private lemma exists_coercive (F : IndefForm r) (W : Set (Fin r → ℝ)) (hW : IsClosed W)
    (hsmul : ∀ w ∈ W, ∀ t : ℝ, t • w ∈ W) (hpos : ∀ w ∈ W, w ≠ 0 → 0 < F.Q w) :
    ∃ κ > 0, ∀ w ∈ W, κ * ‖w‖ ^ 2 ≤ F.Q w := by
  set S := W ∩ Metric.sphere (0 : Fin r → ℝ) 1
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hW
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, Q_zero]; simp
    · exfalso
      have : ‖w‖⁻¹ • w ∈ S := ⟨hsmul w hw _, by simp [norm_smul, hw0]⟩
      rw [he] at this; exact this
  obtain ⟨w₀, hw₀S, hmin⟩ := hS.exists_isMinOn hne (continuous_Q F).continuousOn
  have hw₀0 : w₀ ≠ 0 := by
    intro h; have := hw₀S.2; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this
    exact zero_ne_one this
  refine ⟨F.Q w₀, hpos w₀ hw₀S.1 hw₀0, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, Q_zero]; simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hmem : ‖w‖⁻¹ • w ∈ S := ⟨hsmul w hw _, by simp [norm_smul, hw0]⟩
    have h1 := hmin hmem
    simp only [mem_ofPred_eq] at h1
    rw [Q_smul] at h1
    have e : F.Q w = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * F.Q w) := by field_simp
    rw [e]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)]


/-- **Lemma 4.3.3** (`p3:lem:closurepair`). Let `c₁, c₂ ∈ C̄_Q` be linearly independent,
`Qᵢ = Q(cᵢ) ≤ 0`, `B₁₂ = B(c₁, c₂)`, `Δ = 4 Q₁ Q₂ - B₁₂²`. Then
(a) `B₁₂ < 0`, `Δ < 0`;
(b) `P = span{c₁, c₂}` has type `(1, 1)` (it contains vectors with `Q < 0` and with `Q > 0`),
`ℝ^r = P ⊕ P^⊥`, and `Q(w) ≥ κ ‖w‖²` on `P^⊥` for some `κ > 0`;
(c) for `ν = ν_P + w`, `xᵢ = B(cᵢ, ν)`: `Q(ν) = Q(w) + q(x₁, x₂)` with
`q(x₁, x₂) = (Q₂ x₁² + Q₁ x₂² - B₁₂ x₁ x₂) / Δ`;
(d) if `x₁ x₂ ≤ 0` then `q(x₁, x₂) = (|Q₂| x₁² + |Q₁| x₂² + |B₁₂| |x₁| |x₂|) / |Δ| ≥ 0`. -/
theorem closure_pair (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀)
    (hlin : LinearIndependent ℝ ![c₁, c₂]) :
    let Q₁ := F.Q c₁
    let Q₂ := F.Q c₂
    let B₁₂ := F.B c₁ c₂
    let Δ := 4 * Q₁ * Q₂ - B₁₂ ^ 2
    let q : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ (Q₂ * x₁ ^ 2 + Q₁ * x₂ ^ 2 - B₁₂ * x₁ * x₂) / Δ
    let P := Submodule.span ℝ ({c₁, c₂} : Set (Fin r → ℝ))
    Q₁ ≤ 0 ∧ Q₂ ≤ 0 ∧
    (B₁₂ < 0 ∧ Δ < 0) ∧
    ((∃ p ∈ P, F.Q p < 0) ∧ (∃ p ∈ P, 0 < F.Q p) ∧
      (∀ ν : Fin r → ℝ, ∃! x : (Fin r → ℝ) × (Fin r → ℝ),
        x.1 ∈ P ∧ F.B x.2 c₁ = 0 ∧ F.B x.2 c₂ = 0 ∧ ν = x.1 + x.2) ∧
      ∃ κ > 0, ∀ w : Fin r → ℝ, F.B w c₁ = 0 → F.B w c₂ = 0 → κ * ‖w‖ ^ 2 ≤ F.Q w) ∧
    (∀ ν νP w : Fin r → ℝ, νP ∈ P → F.B w c₁ = 0 → F.B w c₂ = 0 → ν = νP + w →
      F.Q ν = F.Q w + q (F.B c₁ ν) (F.B c₂ ν)) ∧
    (∀ x₁ x₂ : ℝ, x₁ * x₂ ≤ 0 →
      q x₁ x₂ = (|Q₂| * x₁ ^ 2 + |Q₁| * x₂ ^ 2 + |B₁₂| * |x₁| * |x₂|) / |Δ| ∧
        0 ≤ q x₁ x₂) := by
  intro Q₁ Q₂ B₁₂ Δ q P
  have hQle : ∀ c ∈ coneCQbar F.A c₀, F.Q c ≤ 0 := by
    rintro c (h | ⟨v, -, -, h, -⟩)
    · exact h.1.le
    · exact h.le
  have hQ₁ : Q₁ ≤ 0 := hQle c₁ hc₁
  have hQ₂ : Q₂ ≤ 0 := hQle c₂ hc₂
  have hB : B₁₂ < 0 := coneCQbar_pair_neg F hc₀ hc₁ hc₂ hlin
  have hp : ¬ ∃ t : ℝ, c₂ = t • c₁ := by
    rintro ⟨t, ht⟩
    rw [LinearIndependent.pair_iff] at hlin
    have := hlin t (-1) (by rw [ht]; simp)
    norm_num at this
  have hΔ : Δ < 0 := by
    rcases hQ₁.lt_or_eq with h1 | h1
    · rcases hQ₂.lt_or_eq with h2 | h2
      · exact (gram_ineq F h1 c₂).2 hp
      · simp only [Δ, Q₂] at h2 ⊢; rw [h2]; nlinarith
    · simp only [Δ, Q₁] at h1 ⊢; rw [h1]; nlinarith
  obtain ⟨hdec, hpos, -⟩ := gram_ineq_plane F hlin hΔ
  refine ⟨hQ₁, hQ₂, ⟨hB, hΔ⟩, ⟨?_, ?_, hdec, ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_neg_in_plane' F hΔ
    exact ⟨a • c₁ + b • c₂, Submodule.mem_span_pair.2 ⟨a, b, rfl⟩, hab⟩
  · have hQ : ∀ a b : ℝ, F.Q (a • c₁ + b • c₂) = a ^ 2 * Q₁ + a * b * B₁₂ + b ^ 2 * Q₂ := by
      intro a b; rw [Q_add, Q_smul, Q_smul, B_smul_left, B_smul_right]; ring
    rcases hQ₁.lt_or_eq with h1 | h1
    · refine ⟨B₁₂ • c₁ + (-(2 * Q₁)) • c₂, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
      rw [hQ]
      have : B₁₂ ^ 2 * Q₁ + B₁₂ * -(2 * Q₁) * B₁₂ + (-(2 * Q₁)) ^ 2 * Q₂ = Q₁ * Δ := by
        simp only [Δ]; ring
      rw [this]; exact mul_pos_of_neg_of_neg h1 hΔ
    · rcases hQ₂.lt_or_eq with h2 | h2
      · refine ⟨(2 * Q₂) • c₁ + (-B₁₂) • c₂, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
        rw [hQ]
        have : (2 * Q₂) ^ 2 * Q₁ + 2 * Q₂ * -B₁₂ * B₁₂ + (-B₁₂) ^ 2 * Q₂ = Q₂ * Δ := by
          simp only [Δ]; ring
        rw [this]; exact mul_pos_of_neg_of_neg h2 hΔ
      · refine ⟨(1 : ℝ) • c₁ + (-1 : ℝ) • c₂, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, ?_⟩
        rw [hQ, h1, h2]; linarith
  · set W : Set (Fin r → ℝ) := {w | F.B w c₁ = 0 ∧ F.B w c₂ = 0}
    have hWc : IsClosed W :=
      (isClosed_eq (continuous_B_right F c₁) continuous_const).inter
        (isClosed_eq (continuous_B_right F c₂) continuous_const)
    obtain ⟨κ, hκ, hκW⟩ := exists_coercive F W hWc
      (fun w hw t ↦ ⟨by rw [B_smul_left, hw.1, mul_zero], by rw [B_smul_left, hw.2, mul_zero]⟩)
      (fun w hw hw0 ↦ hpos w hw.1 hw.2 hw0)
    exact ⟨κ, hκ, fun w h1 h2 ↦ hκW w ⟨h1, h2⟩⟩
  · intro ν νP w hνP h1 h2 hν
    exact plane_formula F hΔ.ne hνP h1 h2 hν
  · intro x₁ x₂ hx
    have hnum : q x₁ x₂ = (|Q₂| * x₁ ^ 2 + |Q₁| * x₂ ^ 2 + |B₁₂| * |x₁| * |x₂|) / |Δ| := by
      rw [abs_of_nonpos hQ₁, abs_of_nonpos hQ₂, abs_of_neg hB, abs_of_neg hΔ, mul_assoc _ |x₁|,
        ← abs_mul, abs_of_nonpos hx]
      simp only [q]
      rw [div_eq_div_iff hΔ.ne (by linarith)]; ring
    refine ⟨hnum, ?_⟩
    rw [hnum]
    apply div_nonneg _ (abs_nonneg _)
    positivity

/-! ## Row 4.3.4 (`p3:lem:latticesum`) -/

/-- The ball `‖a + n‖ < k + 1` of the shifted lattice lies in an integer box with
`2k + 3` points per coordinate. -/
private lemma shell_subset_box (a : Fin r → ℝ) (k : ℕ) :
    {n : Fin r → ℤ | ‖a + fun i ↦ (n i : ℝ)‖ < k + 1} ⊆
      (Finset.Icc (fun i ↦ ⌊-a i⌋ - (k + 1 : ℤ)) (fun i ↦ ⌊-a i⌋ + (k + 1 : ℤ)) :
        Finset (Fin r → ℤ)) := by
  intro n hn
  simp only [mem_ofPred_eq] at hn
  rw [pi_norm_lt_iff (by positivity)] at hn
  simp only [Finset.coe_Icc, mem_Icc]
  constructor <;> intro i <;> have h := hn i <;>
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_lt] at h
  · have h1 : (⌊-a i⌋ : ℝ) - (k + 1) < n i := by
      have := Int.floor_le (-a i); linarith
    have : ⌊-a i⌋ - (k + 1 : ℤ) < n i := by exact_mod_cast h1
    exact this.le
  · have h1 : (n i : ℝ) < ⌊-a i⌋ + 1 + (k + 1) := by
      have := Int.lt_floor_add_one (-a i); linarith
    have : n i < ⌊-a i⌋ + 1 + (k + 1 : ℤ) := by exact_mod_cast h1
    show n i ≤ ⌊-a i⌋ + (k + 1 : ℤ)
    omega

private lemma box_card (a : Fin r → ℝ) (k : ℕ) :
    ((Finset.Icc (fun i ↦ ⌊-a i⌋ - (k + 1 : ℤ)) (fun i ↦ ⌊-a i⌋ + (k + 1 : ℤ)) :
        Finset (Fin r → ℤ)).card : ℝ) ≤ 3 ^ r * ((k : ℝ) + 1) ^ r := by
  rw [Pi.card_Icc]
  push_cast
  rw [← mul_pow]
  have hc : ∀ i : Fin r, ((Finset.Icc (⌊-a i⌋ - (k + 1 : ℤ)) (⌊-a i⌋ + (k + 1 : ℤ))).card : ℝ) ≤
      3 * ((k : ℝ) + 1) := by
    intro i
    rw [Int.card_Icc]
    have : (⌊-a i⌋ + (k + 1 : ℤ) + 1 - (⌊-a i⌋ - (k + 1 : ℤ))).toNat = 2 * k + 3 := by omega
    rw [this]; push_cast; linarith
  calc ∏ i : Fin r, ((Finset.Icc (⌊-a i⌋ - (k + 1 : ℤ)) (⌊-a i⌋ + (k + 1 : ℤ))).card : ℝ)
      ≤ ∏ _i : Fin r, (3 * ((k : ℝ) + 1)) := by
        gcongr with i; exact hc i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]


/-- `N_k(a) = #{ν ∈ a + ℤ^r : k ≤ ‖ν‖ < k + 1}` (`p3:lem:latticesum`). -/
noncomputable def latticeShellCount (a : Fin r → ℝ) (k : ℕ) : ℕ :=
  Set.ncard {n : Fin r → ℤ | (k : ℝ) ≤ ‖a + fun i ↦ (n i : ℝ)‖ ∧
    ‖a + fun i ↦ (n i : ℝ)‖ < k + 1}

/-- Lemma 4.3.4: the shells are finite and `N_k(a) = O((k + 1)^r)` uniformly in `a`. -/
theorem latticeShellCount_le :
    (∀ (a : Fin r → ℝ) (k : ℕ), {n : Fin r → ℤ | (k : ℝ) ≤ ‖a + fun i ↦ (n i : ℝ)‖ ∧
      ‖a + fun i ↦ (n i : ℝ)‖ < k + 1}.Finite) ∧
    ∃ K : ℝ, ∀ (a : Fin r → ℝ) (k : ℕ), (latticeShellCount a k : ℝ) ≤ K * ((k : ℝ) + 1) ^ r := by
  have hsub : ∀ (a : Fin r → ℝ) (k : ℕ), {n : Fin r → ℤ | (k : ℝ) ≤ ‖a + fun i ↦ (n i : ℝ)‖ ∧
      ‖a + fun i ↦ (n i : ℝ)‖ < k + 1} ⊆
        (Finset.Icc (fun i ↦ ⌊-a i⌋ - (k + 1 : ℤ)) (fun i ↦ ⌊-a i⌋ + (k + 1 : ℤ)) :
          Finset (Fin r → ℤ)) :=
    fun a k n hn ↦ shell_subset_box a k hn.2
  refine ⟨fun a k ↦ (Finset.finite_toSet _).subset (hsub a k), 3 ^ r, fun a k ↦ ?_⟩
  refine le_trans ?_ (box_card a k)
  have h : latticeShellCount a k ≤ _ :=
    (Set.ncard_le_ncard (hsub a k) (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
  exact_mod_cast h

private lemma summable_shell (a : Fin r → ℝ) {m : ℝ} (hm : 0 < m) :
    Summable (fun k : ℕ ↦ (latticeShellCount a k : ℝ) * Real.exp (-m * k)) := by
  obtain ⟨-, K, hK⟩ := latticeShellCount_le (r := r)
  have h0 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-m * (k + 1 : ℕ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul r hm)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (h0.mul_left (|K| * Real.exp m))
  have h1 := hK a k
  have e : Real.exp (-m * k) = Real.exp m * Real.exp (-m * (k + 1 : ℕ)) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  rw [e]
  push_cast
  calc (latticeShellCount a k : ℝ) * (Real.exp m * Real.exp (-m * (k + 1)))
      ≤ K * ((k : ℝ) + 1) ^ r * (Real.exp m * Real.exp (-m * (k + 1))) := by gcongr
    _ ≤ |K| * ((k : ℝ) + 1) ^ r * (Real.exp m * Real.exp (-m * (k + 1))) := by
        gcongr; exact le_abs_self K
    _ = _ := by ring

/-- Finite partial sums of `e^{-m ‖a + n‖}` are bounded by `∑_k N_k e^{-mk}`. -/
private lemma shell_sum_le (a : Fin r → ℝ) {m : ℝ} (hm : 0 < m) (u : Finset (Fin r → ℤ)) :
    ∑ n ∈ u, Real.exp (-m * ‖a + fun i ↦ (n i : ℝ)‖) ≤
      ∑' k : ℕ, (latticeShellCount a k : ℝ) * Real.exp (-m * k) := by
  obtain ⟨hfin, -⟩ := latticeShellCount_le (r := r)
  set g : (Fin r → ℤ) → ℕ := fun n ↦ ⌊‖a + fun i ↦ (n i : ℝ)‖⌋₊
  set M := (u.sup g) + 1
  have hmaps : ∀ n ∈ u, g n ∈ Finset.range M := fun n hn ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hn))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (Summable.sum_le_tsum _ (fun k _ ↦ by positivity)
    (summable_shell a hm))
  -- one shell
  have hle : ∀ n ∈ u.filter (fun n ↦ g n = k),
      Real.exp (-m * ‖a + fun i ↦ (n i : ℝ)‖) ≤ Real.exp (-m * k) := by
    intro n hn
    have hk : g n = k := (Finset.mem_filter.1 hn).2
    apply Real.exp_le_exp.2
    have : (k : ℝ) ≤ ‖a + fun i ↦ (n i : ℝ)‖ := by rw [← hk]; exact Nat.floor_le (norm_nonneg _)
    nlinarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  have hsub : (↑(u.filter (fun n ↦ g n = k)) : Set (Fin r → ℤ)) ⊆
      {n : Fin r → ℤ | (k : ℝ) ≤ ‖a + fun i ↦ (n i : ℝ)‖ ∧ ‖a + fun i ↦ (n i : ℝ)‖ < k + 1} := by
    intro n hn
    have hk : g n = k := (Finset.mem_filter.1 hn).2
    refine ⟨by rw [← hk]; exact Nat.floor_le (norm_nonneg _), ?_⟩
    have := Nat.lt_floor_add_one ‖a + fun i ↦ (n i : ℝ)‖
    rw [show ⌊‖a + fun i ↦ (n i : ℝ)‖⌋₊ = k from hk] at this
    exact this
  have h0 := Set.ncard_le_ncard hsub (hfin a k)
  rw [Set.ncard_coe_finset] at h0
  have h : (u.filter (fun n ↦ g n = k)).card ≤ latticeShellCount a k := h0
  exact_mod_cast h

/-- **Lemma 4.3.4** (`p3:lem:latticesum`). Let `S ⊆ a + ℤ^r` be any subset (indexed by
`n ∈ S ⊆ ℤ^r`, `ν = a + n`) and `L(ν) ≥ m ‖ν‖ - C` on `S` with `m > 0`, `C ≥ 0`. Then
`∑_{ν ∈ S} e^{-L(ν)} ≤ e^C ∑_{k ≥ 0} N_k e^{-mk} < ∞`. -/
theorem lattice_sum_exp_linear (a : Fin r → ℝ) (S : Set (Fin r → ℤ)) (L : (Fin r → ℝ) → ℝ)
    {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hL : ∀ n ∈ S, m * ‖a + fun i ↦ (n i : ℝ)‖ - C ≤ L (a + fun i ↦ (n i : ℝ))) :
    Summable (fun k : ℕ ↦ (latticeShellCount a k : ℝ) * Real.exp (-m * k)) ∧
    Summable (fun n : S ↦ Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ)))) ∧
    ∑' n : S, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * ∑' k : ℕ, (latticeShellCount a k : ℝ) * Real.exp (-m * k) := by
  clear hC
  set T := ∑' k : ℕ, (latticeShellCount a k : ℝ) * Real.exp (-m * k)
  have hb : ∀ n : S, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * Real.exp (-m * ‖a + fun i ↦ ((n : Fin r → ℤ) i : ℝ)‖) := by
    intro n
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := hL n n.2; linarith
  have hu : ∀ u : Finset S, ∑ n ∈ u, Real.exp (-L (a + fun i ↦ ((n : Fin r → ℤ) i : ℝ))) ≤
      Real.exp C * T := by
    intro u
    refine (Finset.sum_le_sum fun n _ ↦ hb n).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    have := shell_sum_le a hm (u.map (Function.Embedding.subtype _))
    rwa [Finset.sum_map] at this
  exact ⟨summable_shell a hm, summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hu,
    Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hu⟩

/-- Lemma 4.3.4, special case `a = 0`, `S = ℤ^r`, `C = 0`: `∑_{n ∈ ℤ^r} e^{-m ‖n‖} < ∞`. -/
theorem summable_exp_neg_norm {m : ℝ} (hm : 0 < m) :
    Summable (fun n : Fin r → ℤ ↦ Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)) := by
  refine summable_of_sum_le (c := ∑' k : ℕ, (latticeShellCount (0 : Fin r → ℝ) k : ℝ) * Real.exp (-m * k))
    (fun _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  have := shell_sum_le 0 hm u
  simpa only [zero_add] using this

/-! ## Row 4.3.5 (`p3:lem:intbound`) -/

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- A continuous, `2`-homogeneous, positive function on `ℝ^r \ {0}` is `≥ κ ‖v‖²`. -/
private lemma exists_coercive_fun (f : (Fin r → ℝ) → ℝ) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) v, f (t • v) = t ^ 2 * f v) (hpos : ∀ v, v ≠ 0 → 0 < f v) :
    ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤ f v := by
  have hf0 : f 0 = 0 := by have := hhom 0 0; simpa using this
  set S := Metric.sphere (0 : Fin r → ℝ) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, hf0]; simp
    · exfalso
      have : ‖w‖⁻¹ • w ∈ S := by simp [S, norm_smul, hw0]
      rw [he] at this; exact this
  obtain ⟨w₀, hw₀S, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
  have hw₀0 : w₀ ≠ 0 := by
    intro h; have := hw₀S; simp [S, h] at this
  refine ⟨f w₀, hpos w₀ hw₀0, fun w ↦ ?_⟩
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, hf0]; simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hmem : ‖w‖⁻¹ • w ∈ S := by simp [S, norm_smul, hw0]
    have h1 := hmin hmem
    simp only [mem_ofPred_eq] at h1
    rw [hhom] at h1
    have e : f w = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * f w) := by field_simp
    rw [e]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)]

private lemma continuous_B_left' (F : IndefForm r) (c : Fin r → ℝ) : Continuous fun x ↦ F.B c x := by
  change Continuous fun x ↦ c ⬝ᵥ (F.A.map (Int.cast : ℤ → ℝ)) *ᵥ x
  exact continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- `ρ_{λc} = ρ_c` for `λ > 0` (`p3:rem:scale`). -/
private lemma indefWeightSingle_smul (F : IndefForm r) {c : Fin r → ℝ} (hc : F.Q c < 0) {t : ℝ}
    (ht : 0 < t) (ν : Fin r → ℝ) (τ : ℂ) :
    indefWeightSingle F.A (t • c) ν τ = indefWeightSingle F.A c ν τ := by
  have hQ' : F.Q (t • c) < 0 := by rw [Q_smul]; exact mul_neg_of_pos_of_neg (by positivity) hc
  have hc' : quadForm F.A c < 0 := hc
  have hQ'' : quadForm F.A (t • c) < 0 := hQ'
  simp only [indefWeightSingle, hc', hQ'', ↓reduceIte]
  congr 2
  have e1 : bilinForm F.A (t • c) ν = t * bilinForm F.A c ν := B_smul_left F t c ν
  have e2 : quadForm F.A (t • c) = t ^ 2 * quadForm F.A c := Q_smul F t c
  rw [e1, e2, show -(t ^ 2 * quadForm F.A c) = t ^ 2 * -quadForm F.A c by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  have : 0 < Real.sqrt (-quadForm F.A c) := Real.sqrt_pos.2 (by linarith)
  field_simp


/-- **Lemma 4.3.5** (`p3:lem:intbound`). Let `c₁, c₂ ∈ C_Q`, `τ ∈ ℍ`, `y = Im τ`. For all
`ν ∈ ℝ^r`:
(i) for `c ∈ {c₁, c₂}`, `|sgn B(c, ν) β(-B(c, ν)² y / Q(c))| e^{-2π Q(ν) y} ≤ e^{-2π Q_c(ν) y}`;
(ii) if `c₁, c₂` are linearly independent,
`|sgn B(c₁, ν) - sgn B(c₂, ν)| e^{-2π Q(ν) y} ≤ 2 e^{-2π Q⁺(ν) y}`; if they are linearly
dependent, `ρ = 0`;
(iii) there is `ε₀ > 0`, depending only on `A, c₁, c₂`, with
`|ρ(ν; τ)| e^{-2π Q(ν) y} ≤ 4 e^{-2π ε₀ y ‖ν‖²}`. -/
theorem indefWeight_bound (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) :
    (∀ c ∈ ({c₁, c₂} : Set (Fin r → ℝ)), ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
      |Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)| *
          Real.exp (-2 * π * F.Q ν * τ.im) ≤
        Real.exp (-2 * π * quadFormQc F.A c ν * τ.im)) ∧
    (LinearIndependent ℝ ![c₁, c₂] →
      ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
        |Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)| * Real.exp (-2 * π * F.Q ν * τ.im) ≤
          2 * Real.exp (-2 * π * quadFormPlus F.A c₁ c₂ ν * τ.im)) ∧
    (¬ LinearIndependent ℝ ![c₁, c₂] →
      ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im → indefWeight F.A c₁ c₂ ν τ = 0) ∧
    ∃ ε₀ > 0, ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
      ‖indefWeight F.A c₁ c₂ ν τ‖ * Real.exp (-2 * π * F.Q ν * τ.im) ≤
        4 * Real.exp (-2 * π * ε₀ * τ.im * ‖ν‖ ^ 2) := by
  have hq₁ : F.Q c₁ < 0 := hc₁.1
  have hq₂ : F.Q c₂ < 0 := hc₂.1
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; rw [Q_zero] at hq₁; exact lt_irrefl _ hq₁
  -- (i)
  have hI : ∀ c ∈ ({c₁, c₂} : Set (Fin r → ℝ)), ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
      |Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)| *
          Real.exp (-2 * π * F.Q ν * τ.im) ≤
        Real.exp (-2 * π * quadFormQc F.A c ν * τ.im) := by
    intro c hc ν τ hτ
    have hcC : c ∈ coneCQ F.A c₀ := by
      rcases hc with rfl | hc
      · exact hc₁
      · rw [Set.mem_singleton_iff] at hc; rw [hc]; exact hc₂
    have hQ : F.Q c < 0 := hcC.1
    have hx : 0 ≤ -(F.B c ν ^ 2 / F.Q c) * τ.im := by
      apply mul_nonneg _ hτ.le
      rw [neg_nonneg]; exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ.le
    have hβ0 := MockTheta.LerchSums.betaFn_nonneg hx
    calc |Real.sign (F.B c ν) * betaFn (-(F.B c ν ^ 2 / F.Q c) * τ.im)| *
          Real.exp (-2 * π * F.Q ν * τ.im)
        ≤ Real.exp (-π * (-(F.B c ν ^ 2 / F.Q c) * τ.im)) * Real.exp (-2 * π * F.Q ν * τ.im) := by
          gcongr
          rw [abs_mul, abs_of_nonneg hβ0]
          calc |Real.sign (F.B c ν)| * betaFn _ ≤ 1 * betaFn _ := by
                gcongr; exact abs_sign_le_one _
            _ ≤ _ := by rw [one_mul]; exact MockTheta.LerchSums.betaFn_le_exp hx
      _ = Real.exp (-2 * π * quadFormQc F.A c ν * τ.im) := by
          rw [← Real.exp_add]; congr 1
          change _ = -2 * π * (F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)) * τ.im
          field_simp; ring
  -- linear dependence: `c₂ = t c₁`, `t > 0`
  have hdep : ¬ LinearIndependent ℝ ![c₁, c₂] →
      ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im → indefWeight F.A c₁ c₂ ν τ = 0 := by
    intro hnl ν τ hτ
    have hp : ∃ t : ℝ, c₂ = t • c₁ := by
      by_contra h; exact hnl (linIndep_of_not_prop hc₁0 h)
    obtain ⟨t, ht⟩ := hp
    have hB := coneCQ_pair_neg' F hc₀ hc₁ hc₂
    rw [ht, B_smul_right, B_self] at hB
    have htpos : 0 < t := by nlinarith
    rw [indefWeight, ht, indefWeightSingle_smul F hq₁ htpos, sub_self]
  -- (ii)
  have hII : LinearIndependent ℝ ![c₁, c₂] →
      ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
        |Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)| * Real.exp (-2 * π * F.Q ν * τ.im) ≤
          2 * Real.exp (-2 * π * quadFormPlus F.A c₁ c₂ ν * τ.im) := by
    intro hlin ν τ hτ
    have hp : ¬ ∃ t : ℝ, c₂ = t • c₁ := by
      rintro ⟨t, ht⟩
      rw [LinearIndependent.pair_iff] at hlin
      have := hlin t (-1) (by rw [ht]; simp)
      norm_num at this
    have hΔ := (gram_ineq F hq₁ c₂).2 hp
    have hB := coneCQ_pair_neg' F hc₀ hc₁ hc₂
    set x₁ := F.B c₁ ν
    set x₂ := F.B c₂ ν
    by_cases hs : Real.sign x₁ = Real.sign x₂
    · rw [hs, sub_self, abs_zero, zero_mul]; positivity
    have hx : x₁ * x₂ ≤ 0 := by
      by_contra h
      push Not at h
      rcases lt_trichotomy x₁ 0 with h1 | h1 | h1
      · have h2 : x₂ < 0 := by nlinarith
        exact hs (by rw [Real.sign_of_neg h1, Real.sign_of_neg h2])
      · rw [h1, zero_mul] at h; exact lt_irrefl _ h
      · have h2 : 0 < x₂ := by nlinarith
        exact hs (by rw [Real.sign_of_pos h1, Real.sign_of_pos h2])
    have habs : |Real.sign x₁ - Real.sign x₂| ≤ 2 := by
      have := abs_sign_le_one x₁; have := abs_sign_le_one x₂
      calc |Real.sign x₁ - Real.sign x₂| ≤ |Real.sign x₁| + |Real.sign x₂| := abs_sub _ _
        _ ≤ 2 := by linarith
    have hQp : quadFormPlus F.A c₁ c₂ ν ≤ F.Q ν := by
      change F.Q ν + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) * (x₁ * x₂) ≤ F.Q ν
      have : 0 < F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) := div_pos_of_neg_of_neg hB hΔ
      nlinarith
    have he : Real.exp (-2 * π * F.Q ν * τ.im) ≤
        Real.exp (-2 * π * quadFormPlus F.A c₁ c₂ ν * τ.im) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hQp (mul_nonneg Real.pi_pos.le hτ.le)
      nlinarith
    exact mul_le_mul habs he (Real.exp_pos _).le (by norm_num)
  refine ⟨hI, hII, hdep, ?_⟩
  -- (iii)
  have hcont_Qc : ∀ c : Fin r → ℝ, Continuous fun ν ↦ quadFormQc F.A c ν := by
    intro c
    change Continuous fun ν ↦ F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
    exact (continuous_Q F).sub (((continuous_B_left' F c).pow 2).div_const _)
  have hhom_Qc : ∀ c : Fin r → ℝ, ∀ (t : ℝ) (ν : Fin r → ℝ),
      quadFormQc F.A c (t • ν) = t ^ 2 * quadFormQc F.A c ν := by
    intro c t ν
    change F.Q (t • ν) - F.B c (t • ν) ^ 2 / (2 * F.Q c) =
      t ^ 2 * (F.Q ν - F.B c ν ^ 2 / (2 * F.Q c))
    rw [Q_smul, B_smul_right]; ring
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_coercive_fun _ (hcont_Qc c₁) (hhom_Qc c₁)
    (fun ν hν ↦ Qc_posdef F hc₀ hc₁ hν)
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_coercive_fun _ (hcont_Qc c₂) (hhom_Qc c₂)
    (fun ν hν ↦ Qc_posdef F hc₀ hc₂ hν)
  by_cases hlin : LinearIndependent ℝ ![c₁, c₂]
  · obtain ⟨κ₃, hκ₃, h₃⟩ := exists_coercive_fun (fun ν ↦ quadFormPlus F.A c₁ c₂ ν)
      (by
        change Continuous fun ν ↦ F.Q ν + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) *
          (F.B c₁ ν * F.B c₂ ν)
        exact (continuous_Q F).add (continuous_const.mul
          ((continuous_B_left' F c₁).mul (continuous_B_left' F c₂))))
      (by
        intro t ν
        change F.Q (t • ν) + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) *
            (F.B c₁ (t • ν) * F.B c₂ (t • ν)) =
          t ^ 2 * (F.Q ν + F.B c₁ c₂ / (4 * F.Q c₁ * F.Q c₂ - F.B c₁ c₂ ^ 2) *
            (F.B c₁ ν * F.B c₂ ν))
        rw [Q_smul, B_smul_right, B_smul_right]; ring)
      (fun ν hν ↦ Qplus_posdef F hc₀ hc₁ hc₂ hlin hν)
    set ε₀ := min (min κ₁ κ₂) κ₃
    have hε₀ : 0 < ε₀ := lt_min (lt_min hκ₁ hκ₂) hκ₃
    refine ⟨ε₀, hε₀, fun ν τ hτ ↦ ?_⟩
    have hy := hτ.le
    -- each exponential is `≤ e^{-2π ε₀ y ‖ν‖²}`
    have hcmp : ∀ g : ℝ, ε₀ * ‖ν‖ ^ 2 ≤ g →
        Real.exp (-2 * π * g * τ.im) ≤ Real.exp (-2 * π * ε₀ * τ.im * ‖ν‖ ^ 2) := by
      intro g hg
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hg (mul_nonneg Real.pi_pos.le hy)
      nlinarith
    have hg₁ : ε₀ * ‖ν‖ ^ 2 ≤ quadFormQc F.A c₁ ν :=
      le_trans (by gcongr; exact (min_le_left _ _).trans (min_le_left _ _)) (h₁ ν)
    have hg₂ : ε₀ * ‖ν‖ ^ 2 ≤ quadFormQc F.A c₂ ν :=
      le_trans (by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)) (h₂ ν)
    have hg₃ : ε₀ * ‖ν‖ ^ 2 ≤ quadFormPlus F.A c₁ c₂ ν :=
      le_trans (by gcongr; exact min_le_right _ _) (h₃ ν)
    rw [indefWeight_decomp F hc₀ hc₁ hc₂ ν hτ, Complex.norm_real, Real.norm_eq_abs]
    have hb1 := hI c₁ (Set.mem_insert _ _) ν τ hτ
    have hb2 := hI c₂ (Set.mem_insert_of_mem _ rfl) ν τ hτ
    have hb3 := hII hlin ν τ hτ
    set E := Real.exp (-2 * π * F.Q ν * τ.im)
    have hE : 0 < E := Real.exp_pos _
    set u := Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)
    set v := Real.sign (F.B c₁ ν) * betaFn (-(F.B c₁ ν ^ 2 / F.Q c₁) * τ.im)
    set w := Real.sign (F.B c₂ ν) * betaFn (-(F.B c₂ ν ^ 2 / F.Q c₂) * τ.im)
    have habs : |u - v + w| ≤ |u| + |v| + |w| := by
      have h1 := abs_add_le (u - v) w
      have h2 := abs_sub u v
      linarith
    have h4 : |u - v + w| * E ≤ (|u| + |v| + |w|) * E := mul_le_mul_of_nonneg_right habs hE.le
    have e3 := hcmp _ hg₁
    have e4 := hcmp _ hg₂
    have e5 := hcmp _ hg₃
    rw [add_mul, add_mul] at h4
    linarith
  · refine ⟨1, one_pos, fun ν τ hτ ↦ ?_⟩
    rw [hdep hlin ν τ hτ, norm_zero, zero_mul]; positivity

/-! ## Row 4.3.6 (`p3:prop:conv`) -/

private lemma bilinForm_eq_sum' (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℝ) :
    bilinForm A x y = ∑ i, ∑ j, x i * (A i j : ℝ) * y j := by
  simp only [bilinForm, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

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

private lemma continuous_Qc (F : IndefForm r) (c : Fin r → ℝ) :
    Continuous fun ν ↦ quadFormQc F.A c ν := by
  change Continuous fun ν ↦ F.Q ν - F.B c ν ^ 2 / (2 * F.Q c)
  exact (continuous_Q F).sub (((continuous_B_left' F c).pow 2).div_const _)

private lemma Qc_smul (F : IndefForm r) (c : Fin r → ℝ) (t : ℝ) (ν : Fin r → ℝ) :
    quadFormQc F.A c (t • ν) = t ^ 2 * quadFormQc F.A c ν := by
  change F.Q (t • ν) - F.B c (t • ν) ^ 2 / (2 * F.Q c) = t ^ 2 * (F.Q ν - F.B c ν ^ 2 / (2 * F.Q c))
  rw [Q_smul, B_smul_right]; ring

/-- `ρ_c = sgn B(c, ν) - E` with `|E| e^{-2π Q(ν) y} ≤ e^{-2π κ y ‖ν‖²}`, for `c ∈ C̄_Q`. -/
private lemma weight_split (F : IndefForm r) {c₀ c : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc : c ∈ coneCQbar F.A c₀) :
    ∃ κ > 0, ∀ (ν : Fin r → ℝ) (τ : ℂ), 0 < τ.im → ∃ E : ℝ,
      indefWeightSingle F.A c ν τ = ((Real.sign (F.B c ν) - E : ℝ) : ℂ) ∧
        |E| * Real.exp (-2 * π * F.Q ν * τ.im) ≤ Real.exp (-2 * π * κ * τ.im * ‖ν‖ ^ 2) := by
  rcases hc with hc | hc
  · have hQ : F.Q c < 0 := hc.1
    obtain ⟨κ, hκ, hco⟩ := exists_coercive_fun _ (continuous_Qc F c) (Qc_smul F c)
      (fun ν hν ↦ Qc_posdef F hc₀ hc hν)
    obtain ⟨hI, -⟩ := indefWeight_bound F hc₀ hc hc
    refine ⟨κ, hκ, fun ν τ hτ ↦ ⟨_, weightSingle_cone F hQ ν hτ, ?_⟩⟩
    refine (hI c (Set.mem_insert _ _) ν τ hτ).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (hco ν) (mul_nonneg Real.pi_pos.le hτ.le)
    nlinarith
  · refine ⟨1, one_pos, fun ν τ hτ ↦ ⟨0, ?_, ?_⟩⟩
    · have hQ : ¬ quadForm F.A c < 0 := by
        obtain ⟨v, -, -, h, -⟩ := hc; rw [h]; exact lt_irrefl 0
      simp only [indefWeightSingle, hQ, ↓reduceIte, sub_zero]; rfl
    · rw [abs_zero, zero_mul]; positivity

/-- The sign term: for linearly independent `c₁, c₂ ∈ C̄_Q` and `|B(cᵢ, ν)| ≥ δ` at cusps,
`x₁ x₂ ≤ 0` forces `Q(ν) ≥ μ ‖ν‖ - κ`. -/
private lemma sign_term_bound (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀)
    (hlin : LinearIndependent ℝ ![c₁, c₂]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ > 0, ∃ κ ≥ 0, ∀ ν : Fin r → ℝ, (c₁ ∈ cuspSQ F.A c₀ → δ ≤ |F.B c₁ ν|) →
      (c₂ ∈ cuspSQ F.A c₀ → δ ≤ |F.B c₂ ν|) → F.B c₁ ν * F.B c₂ ν ≤ 0 →
        μ * ‖ν‖ - κ ≤ F.Q ν := by
  obtain ⟨hQ₁, hQ₂, ⟨hB, hΔ⟩, ⟨-, -, hdec, κ₀, hκ₀, hcoer⟩, hform, hd⟩ :=
    closure_pair F hc₀ hc₁ hc₂ hlin
  set Q₁ := F.Q c₁
  set Q₂ := F.Q c₂
  set B₁₂ := F.B c₁ c₂
  set Δ := 4 * Q₁ * Q₂ - B₁₂ ^ 2
  have hΔa : 0 < |Δ| := abs_pos.2 hΔ.ne
  have hBa : 0 < |B₁₂| := abs_pos.2 hB.ne
  -- the two "brackets"
  have hm₁ : ∃ m > 0, ∀ ν : Fin r → ℝ, (c₂ ∈ cuspSQ F.A c₀ → δ ≤ |F.B c₂ ν|) →
      m * |F.B c₁ ν| - |Q₂| ≤ |Q₂| * F.B c₁ ν ^ 2 + |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| / 2 := by
    rcases hc₂ with h | h
    · have hq : 0 < |Q₂| := abs_pos.2 h.1.ne
      refine ⟨|Q₂|, hq, fun ν _ ↦ ?_⟩
      have h1 : |F.B c₁ ν| - 1 ≤ F.B c₁ ν ^ 2 := by
        nlinarith [sq_abs (F.B c₁ ν), abs_nonneg (F.B c₁ ν)]
      have h2 : 0 ≤ |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| / 2 := by positivity
      nlinarith
    · refine ⟨|B₁₂| * δ / 2, by positivity, fun ν hν ↦ ?_⟩
      have h0 := hν h
      have h1 : 0 ≤ |Q₂| * F.B c₁ ν ^ 2 := by positivity
      have h2 : |B₁₂| * |F.B c₁ ν| * δ ≤ |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| := by gcongr
      nlinarith [abs_nonneg Q₂]
  have hm₂ : ∃ m > 0, ∀ ν : Fin r → ℝ, (c₁ ∈ cuspSQ F.A c₀ → δ ≤ |F.B c₁ ν|) →
      m * |F.B c₂ ν| - |Q₁| ≤ |Q₁| * F.B c₂ ν ^ 2 + |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| / 2 := by
    rcases hc₁ with h | h
    · have hq : 0 < |Q₁| := abs_pos.2 h.1.ne
      refine ⟨|Q₁|, hq, fun ν _ ↦ ?_⟩
      have h1 : |F.B c₂ ν| - 1 ≤ F.B c₂ ν ^ 2 := by
        nlinarith [sq_abs (F.B c₂ ν), abs_nonneg (F.B c₂ ν)]
      have h2 : 0 ≤ |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| / 2 := by positivity
      nlinarith
    · refine ⟨|B₁₂| * δ / 2, by positivity, fun ν hν ↦ ?_⟩
      have h0 := hν h
      have h1 : 0 ≤ |Q₁| * F.B c₂ ν ^ 2 := by positivity
      have h2 : |B₁₂| * δ * |F.B c₂ ν| ≤ |B₁₂| * |F.B c₁ ν| * |F.B c₂ ν| := by gcongr
      nlinarith [abs_nonneg Q₁]
  obtain ⟨m₁, hm₁p, hm₁⟩ := hm₁
  obtain ⟨m₂, hm₂p, hm₂⟩ := hm₂
  set S := 2 * |Q₁| + 2 * |Q₂| + |B₁₂|
  set L := S * (‖c₁‖ + ‖c₂‖) / |Δ|
  have hL : 0 ≤ L := by positivity
  set M := min κ₀ (min (m₁ / |Δ|) (m₂ / |Δ|))
  have hM : 0 < M := lt_min hκ₀ (lt_min (by positivity) (by positivity))
  refine ⟨M / (1 + L), by positivity, κ₀ + (|Q₁| + |Q₂|) / |Δ|, by positivity,
    fun ν h₁ h₂ hx ↦ ?_⟩
  obtain ⟨⟨νP, w⟩, ⟨hP, hw1, hw2, hν⟩, -⟩ := hdec ν
  simp only at hP hw1 hw2 hν
  set x₁ := F.B c₁ ν
  set x₂ := F.B c₂ ν
  -- `Q(ν) ≥ κ₀ ‖w‖ - κ₀ + (m₁|x₁| + m₂|x₂| - |Q₁| - |Q₂|)/|Δ|`
  have hQν : F.Q ν = F.Q w + (|Q₂| * x₁ ^ 2 + |Q₁| * x₂ ^ 2 + |B₁₂| * |x₁| * |x₂|) / |Δ| := by
    rw [hform ν νP w hP hw1 hw2 hν, (hd x₁ x₂ hx).1]
  have hw : κ₀ * ‖w‖ - κ₀ ≤ F.Q w := by
    have := hcoer w hw1 hw2
    nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
  have hq : (m₁ * |x₁| + m₂ * |x₂| - |Q₁| - |Q₂|) / |Δ| ≤
      (|Q₂| * x₁ ^ 2 + |Q₁| * x₂ ^ 2 + |B₁₂| * |x₁| * |x₂|) / |Δ| := by
    gcongr
    have := hm₁ ν h₂
    have := hm₂ ν h₁
    linarith
  -- `‖ν‖ ≤ ‖w‖ + L (|x₁| + |x₂|)`
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hP
  have hc1w : F.B c₁ w = 0 := by rw [B_comm]; exact hw1
  have hc2w : F.B c₂ w = 0 := by rw [B_comm]; exact hw2
  have hx1 : x₁ = α * (2 * Q₁) + β * B₁₂ := by
    simp only [x₁]; rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hc1w, B_self]; ring
  have hx2 : x₂ = α * B₁₂ + β * (2 * Q₂) := by
    simp only [x₂]
    rw [hν, B_add_right, B_add_right, B_smul_right, B_smul_right, hc2w, B_self, B_comm F c₂ c₁]; ring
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
  have hνn : ‖ν‖ ≤ ‖w‖ + L * (|x₁| + |x₂|) := by
    have h1 : ‖α • c₁ + β • c₂‖ ≤ |α| * ‖c₁‖ + |β| * ‖c₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |α| * ‖c₁‖ + |β| * ‖c₂‖ ≤ L * (|x₁| + |x₂|) := by
      have e : L * (|x₁| + |x₂|) = S * (|x₁| + |x₂|) / |Δ| * (‖c₁‖ + ‖c₂‖) := by
        simp only [L]; ring
      rw [e]
      have k1 := mul_le_mul_of_nonneg_right hαb (norm_nonneg c₁)
      have k2 := mul_le_mul_of_nonneg_right hβb (norm_nonneg c₂)
      rw [mul_add]; linarith
    rw [hν]
    calc ‖α • c₁ + β • c₂ + w‖ ≤ ‖α • c₁ + β • c₂‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + L * (|x₁| + |x₂|) := by linarith
  -- combine
  have hMk : M ≤ κ₀ := min_le_left _ _
  have hM1 : M ≤ m₁ / |Δ| := (min_le_right _ _).trans (min_le_left _ _)
  have hM2 : M ≤ m₂ / |Δ| := (min_le_right _ _).trans (min_le_right _ _)
  have hlow : M * (‖w‖ + |x₁| + |x₂|) - (κ₀ + (|Q₁| + |Q₂|) / |Δ|) ≤ F.Q ν := by
    rw [hQν]
    have e : (m₁ * |x₁| + m₂ * |x₂| - |Q₁| - |Q₂|) / |Δ| =
        m₁ / |Δ| * |x₁| + m₂ / |Δ| * |x₂| - (|Q₁| + |Q₂|) / |Δ| := by ring
    rw [e] at hq
    have k1 : M * ‖w‖ ≤ κ₀ * ‖w‖ := mul_le_mul_of_nonneg_right hMk (norm_nonneg _)
    have k2 : M * |x₁| ≤ m₁ / |Δ| * |x₁| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg _)
    have k3 : M * |x₂| ≤ m₂ / |Δ| * |x₂| := mul_le_mul_of_nonneg_right hM2 (abs_nonneg _)
    rw [mul_add, mul_add]
    linarith
  have hfin : M / (1 + L) * ‖ν‖ ≤ M * (‖w‖ + |x₁| + |x₂|) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ L * ‖w‖ + (|x₁| + |x₂|) := by positivity
    have h3 : (1 + L) * (‖w‖ + |x₁| + |x₂|) =
        ‖w‖ + L * (|x₁| + |x₂|) + (L * ‖w‖ + (|x₁| + |x₂|)) := by ring
    have : ‖ν‖ ≤ (1 + L) * (‖w‖ + |x₁| + |x₂|) := by rw [h3]; linarith
    calc M * ‖ν‖ ≤ M * ((1 + L) * (‖w‖ + |x₁| + |x₂|)) := mul_le_mul_of_nonneg_left this hM.le
      _ = M * (‖w‖ + |x₁| + |x₂|) * (1 + L) := by ring
  linarith


private lemma sign_mul_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : Real.sign (t * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg ht h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos ht h)]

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

/-- **Proposition 4.3.6** (`p3:prop:conv`, Zwegers 2.4), the bound `p3:eq:Mn`. Let
`c₁, c₂ ∈ C̄_Q`, `K ⊆ R(c₁) ∩ R(c₂)` compact and `0 < ε < Y`. There are `C, m > 0` with
`|ρ(n + a; τ)| e^{-2π Q(n + a) Im τ} ≤ C e^{-m ‖n‖}` for all `a ∈ K`, all `τ` with
`ε ≤ Im τ ≤ Y` and all `n ∈ ℤ^r`. -/
theorem indefTheta_summable (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ} (hc₀ : F.Q c₀ < 0)
    (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) {K : Set (Fin r → ℝ)}
    (hK : IsCompact K) (hKR : K ⊆ admissibleR F.A c₁ ∩ admissibleR F.A c₂) {ε Y : ℝ}
    (hε : 0 < ε) (hεY : ε < Y) :
    ∃ C > 0, ∃ m > 0, ∀ a ∈ K, ∀ τ : ℂ, ε ≤ τ.im → τ.im ≤ Y → ∀ n : Fin r → ℤ,
      ‖indefWeight F.A c₁ c₂ ((fun i ↦ (n i : ℝ)) + a) τ‖ *
          Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + a) * τ.im) ≤
        C * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖) := by
  have hε' : 0 < Y := hε.trans hεY
  -- the cusp distance `δ`
  have d₁ : ∃ δ > 0, ∀ a ∈ K, ∀ n : Fin r → ℤ, c₁ ∈ cuspSQ F.A c₀ →
      δ ≤ |F.B c₁ ((fun i ↦ (n i : ℝ)) + a)| := by
    by_cases h : c₁ ∈ cuspSQ F.A c₀
    · obtain ⟨δ, hδ, hb⟩ := cusp_delta F h hK (hKR.trans inter_subset_left)
      exact ⟨δ, hδ, fun a ha n _ ↦ hb a ha n⟩
    · exact ⟨1, one_pos, fun a _ n h' ↦ absurd h' h⟩
  have d₂ : ∃ δ > 0, ∀ a ∈ K, ∀ n : Fin r → ℤ, c₂ ∈ cuspSQ F.A c₀ →
      δ ≤ |F.B c₂ ((fun i ↦ (n i : ℝ)) + a)| := by
    by_cases h : c₂ ∈ cuspSQ F.A c₀
    · obtain ⟨δ, hδ, hb⟩ := cusp_delta F h hK (hKR.trans inter_subset_right)
      exact ⟨δ, hδ, fun a ha n _ ↦ hb a ha n⟩
    · exact ⟨1, one_pos, fun a _ n h' ↦ absurd h' h⟩
  obtain ⟨δ₁, hδ₁, hd₁⟩ := d₁
  obtain ⟨δ₂, hδ₂, hd₂⟩ := d₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- the sign term
  have hsgn : ∃ μ > 0, ∃ κ ≥ 0, ∀ a ∈ K, ∀ n : Fin r → ℤ, ∀ τ : ℂ, 0 < τ.im →
      |Real.sign (F.B c₁ ((fun i ↦ (n i : ℝ)) + a)) - Real.sign (F.B c₂ ((fun i ↦ (n i : ℝ)) + a))| *
          Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + a) * τ.im) ≤
        2 * (Real.exp (2 * π * κ * τ.im) *
          Real.exp (-(2 * π * μ * τ.im) * ‖(fun i ↦ (n i : ℝ)) + a‖)) := by
    by_cases hlin : LinearIndependent ℝ ![c₁, c₂]
    · obtain ⟨μ, hμ, κ, hκ, hb⟩ := sign_term_bound F hc₀ hc₁ hc₂ hlin hδ
      refine ⟨μ, hμ, κ, hκ, fun a ha n τ hτ ↦ ?_⟩
      set ν := (fun i ↦ (n i : ℝ)) + a
      by_cases hs : Real.sign (F.B c₁ ν) = Real.sign (F.B c₂ ν)
      · rw [hs, sub_self, abs_zero, zero_mul]; positivity
      have hx : F.B c₁ ν * F.B c₂ ν ≤ 0 := by
        by_contra h
        push Not at h
        rcases lt_trichotomy (F.B c₁ ν) 0 with h1 | h1 | h1
        · have h2 : F.B c₂ ν < 0 := by nlinarith
          exact hs (by rw [Real.sign_of_neg h1, Real.sign_of_neg h2])
        · rw [h1, zero_mul] at h; exact lt_irrefl _ h
        · have h2 : 0 < F.B c₂ ν := by nlinarith
          exact hs (by rw [Real.sign_of_pos h1, Real.sign_of_pos h2])
      have hQ := hb ν (fun h ↦ (min_le_left _ _).trans (hd₁ a ha n h))
        (fun h ↦ (min_le_right _ _).trans (hd₂ a ha n h)) hx
      have habs : |Real.sign (F.B c₁ ν) - Real.sign (F.B c₂ ν)| ≤ 2 := by
        have := abs_sign_le_one (F.B c₁ ν); have := abs_sign_le_one (F.B c₂ ν)
        calc _ ≤ |Real.sign (F.B c₁ ν)| + |Real.sign (F.B c₂ ν)| := abs_sub _ _
          _ ≤ 2 := by linarith
      have he : Real.exp (-2 * π * F.Q ν * τ.im) ≤
          Real.exp (2 * π * κ * τ.im) * Real.exp (-(2 * π * μ * τ.im) * ‖ν‖) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hQ (mul_nonneg Real.pi_pos.le hτ.le)
        nlinarith
      exact mul_le_mul habs he (Real.exp_pos _).le (by norm_num)
    · refine ⟨1, one_pos, 0, le_rfl, fun a ha n τ hτ ↦ ?_⟩
      have hc₁0 : c₁ ≠ 0 := by
        rintro rfl
        rcases hc₁ with h | ⟨v, -, -, -, h⟩
        · exact absurd h.2 (by change ¬ F.B 0 c₀ < 0; rw [B_zero_left]; exact lt_irrefl 0)
        · exact absurd h (by change ¬ F.B 0 c₀ < 0; rw [B_zero_left]; exact lt_irrefl 0)
      have hp : ∃ t : ℝ, c₂ = t • c₁ := by
        by_contra h; exact hlin (linIndep_of_not_prop hc₁0 h)
      obtain ⟨t, ht⟩ := hp
      have hneg : ∀ c ∈ coneCQbar F.A c₀, F.B c c₀ < 0 := by
        rintro c (h | ⟨v, -, -, -, h⟩)
        · exact h.2
        · exact h
      have h1 := hneg c₁ hc₁
      have h2 := hneg c₂ hc₂
      rw [ht, B_smul_left] at h2
      have htpos : 0 < t := by nlinarith
      rw [ht, B_smul_left, sign_mul_pos htpos, sub_self, abs_zero, zero_mul]
      positivity
  obtain ⟨μ, hμ, κ, hκ, hsg⟩ := hsgn
  obtain ⟨κ₁, hκ₁, hw₁⟩ := weight_split F hc₀ hc₁
  obtain ⟨κ₂, hκ₂, hw₂⟩ := weight_split F hc₀ hc₂
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' := max R 0
  set m := min (2 * π * μ * ε) (min (2 * π * κ₁ * ε) (2 * π * κ₂ * ε))
  have hm : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set C₁ := 2 * Real.exp (2 * π * κ * Y) + Real.exp (2 * π * κ₁ * ε) + Real.exp (2 * π * κ₂ * ε)
  refine ⟨C₁ * Real.exp (m * R'), by positivity, m, hm, fun a ha τ hτ1 hτ2 n ↦ ?_⟩
  have hτ : 0 < τ.im := hε.trans_le hτ1
  set ν := (fun i ↦ (n i : ℝ)) + a
  obtain ⟨E₁, hE₁, hb₁⟩ := hw₁ ν τ hτ
  obtain ⟨E₂, hE₂, hb₂⟩ := hw₂ ν τ hτ
  have hI := hsg a ha n τ hτ
  set Ex := Real.exp (-2 * π * F.Q ν * τ.im)
  have hEx : 0 < Ex := Real.exp_pos _
  rw [indefWeight, hE₁, hE₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set s₁ := Real.sign (F.B c₁ ν)
  set s₂ := Real.sign (F.B c₂ ν)
  have habs : |s₁ - E₁ - (s₂ - E₂)| ≤ |s₁ - s₂| + |E₁| + |E₂| := by
    have h1 := abs_add_le (s₁ - s₂ - E₁) E₂
    have h2 := abs_sub (s₁ - s₂) E₁
    have e : s₁ - E₁ - (s₂ - E₂) = s₁ - s₂ - E₁ + E₂ := by ring
    rw [e]; linarith
  have h4 : |s₁ - E₁ - (s₂ - E₂)| * Ex ≤ (|s₁ - s₂| + |E₁| + |E₂|) * Ex :=
    mul_le_mul_of_nonneg_right habs hEx.le
  rw [add_mul, add_mul] at h4
  -- each piece is `≤ (const) e^{-m ‖ν‖}`
  have hνn := norm_nonneg ν
  have hexp : ∀ k : ℝ, m ≤ k → Real.exp (-k * ‖ν‖) ≤ Real.exp (-m * ‖ν‖) := by
    intro k hk; apply Real.exp_le_exp.2; nlinarith
  have p1 : 2 * (Real.exp (2 * π * κ * τ.im) * Real.exp (-(2 * π * μ * τ.im) * ‖ν‖)) ≤
      2 * Real.exp (2 * π * κ * Y) * Real.exp (-m * ‖ν‖) := by
    have a1 : Real.exp (2 * π * κ * τ.im) ≤ Real.exp (2 * π * κ * Y) := by
      apply Real.exp_le_exp.2; have := mul_le_mul_of_nonneg_left hτ2 (by positivity : 0 ≤ 2 * π * κ)
      linarith
    have a2 : Real.exp (-(2 * π * μ * τ.im) * ‖ν‖) ≤ Real.exp (-m * ‖ν‖) := by
      have : m ≤ 2 * π * μ * τ.im :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hτ1 (by positivity))
      have := hexp _ this; simpa [neg_mul] using this
    have := mul_le_mul a1 a2 (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith
  have p2 : |E₁| * Ex ≤ Real.exp (2 * π * κ₁ * ε) * Real.exp (-m * ‖ν‖) := by
    refine hb₁.trans ((exp_quad_le hκ₁ hε hτ1 _ hνn).trans ?_)
    gcongr
    exact (min_le_right _ _).trans (min_le_left _ _)
  have p3 : |E₂| * Ex ≤ Real.exp (2 * π * κ₂ * ε) * Real.exp (-m * ‖ν‖) := by
    refine hb₂.trans ((exp_quad_le hκ₂ hε hτ1 _ hνn).trans ?_)
    gcongr
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsh := exp_shift_le hm.le (fun i ↦ (n i : ℝ)) a ((hR a ha).trans (le_max_left R 0))
  have hfin : |s₁ - E₁ - (s₂ - E₂)| * Ex ≤ C₁ * Real.exp (-m * ‖ν‖) := by
    simp only [C₁]; nlinarith
  calc |s₁ - E₁ - (s₂ - E₂)| * Ex ≤ C₁ * Real.exp (-m * ‖ν‖) := hfin
    _ ≤ C₁ * (Real.exp (m * R') * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)) := by gcongr
    _ = _ := by ring

/-- Proposition 4.3.6: if `c₁, c₂ ∈ C_Q`, the bound `p3:eq:Mn` holds for all `Im τ ≥ ε`
(`Y = ∞`). -/
theorem indefTheta_summable_interior (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hc₁ : c₁ ∈ coneCQ F.A c₀) (hc₂ : c₂ ∈ coneCQ F.A c₀) {K : Set (Fin r → ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ m > 0, ∀ a ∈ K, ∀ τ : ℂ, ε ≤ τ.im → ∀ n : Fin r → ℤ,
      ‖indefWeight F.A c₁ c₂ ((fun i ↦ (n i : ℝ)) + a) τ‖ *
          Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + a) * τ.im) ≤
        C * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖) := by
  obtain ⟨-, -, -, ε₀, hε₀, hb⟩ := indefWeight_bound F hc₀ hc₁ hc₂
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' := max R 0
  set m := 2 * π * ε₀ * ε
  have hm : 0 < m := by positivity
  refine ⟨4 * Real.exp (2 * π * ε₀ * ε) * Real.exp (m * R'), by positivity, m, hm,
    fun a ha τ hτ1 n ↦ ?_⟩
  have hτ : 0 < τ.im := hε.trans_le hτ1
  set ν := (fun i ↦ (n i : ℝ)) + a
  have h1 := hb ν τ hτ
  have h2 : Real.exp (-2 * π * ε₀ * τ.im * ‖ν‖ ^ 2) ≤
      Real.exp (2 * π * ε₀ * ε) * Real.exp (-m * ‖ν‖) := by
    have := exp_quad_le hε₀ hε hτ1 _ (norm_nonneg ν)
    simpa [m, neg_mul] using this
  have hsh := exp_shift_le hm.le (fun i ↦ (n i : ℝ)) a ((hR a ha).trans (le_max_left R 0))
  calc _ ≤ 4 * Real.exp (-2 * π * ε₀ * τ.im * ‖ν‖ ^ 2) := h1
    _ ≤ 4 * (Real.exp (2 * π * ε₀ * ε) * Real.exp (-m * ‖ν‖)) := by gcongr
    _ ≤ 4 * (Real.exp (2 * π * ε₀ * ε) *
          (Real.exp (m * R') * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖))) := by gcongr
    _ = _ := by ring

private lemma norm_indefThetaTerm (A : Matrix (Fin r) (Fin r) ℤ) (c₁ c₂ a b : Fin r → ℝ) (τ : ℂ)
    (n : Fin r → ℤ) :
    ‖indefThetaTerm A c₁ c₂ a b τ n‖ =
      ‖indefWeight A c₁ c₂ (a + fun i ↦ (n i : ℝ)) τ‖ *
        Real.exp (-2 * π * quadForm A (a + fun i ↦ (n i : ℝ)) * τ.im) := by
  rw [indefThetaTerm, norm_mul, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, re_ofNat, ofReal_re, ofReal_im, I_re, I_im, mul_im, im_ofNat]
  ring

private lemma bilinFormC_eq_sum' (A : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℂ) :
    bilinFormC A x y = ∑ i, ∑ j, x i * (A i j : ℂ) * y j := by
  simp only [bilinFormC, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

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

/-- Proposition 4.3.6(a): for `a ∈ R(c₁) ∩ R(c₂)`, `b ∈ ℝ^r`, `τ ∈ ℍ`, the series of
`ϑ_{a,b}(τ)` converges absolutely; and it converges uniformly on
`{(a, b, τ) : a ∈ K, b ∈ ℝ^r, ε ≤ Im τ ≤ Y}`. -/
theorem indefTheta_tendstoUniformlyOn (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) :
    (∀ a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂, ∀ (b : Fin r → ℝ) (τ : ℂ), 0 < τ.im →
      Summable (fun n : Fin r → ℤ ↦ ‖indefThetaTerm F.A c₁ c₂ a b τ n‖)) ∧
    ∀ {K : Set (Fin r → ℝ)}, IsCompact K → K ⊆ admissibleR F.A c₁ ∩ admissibleR F.A c₂ →
      ∀ {ε Y : ℝ}, 0 < ε → ε < Y →
        TendstoUniformlyOn
          (fun (s : Finset (Fin r → ℤ)) (p : (Fin r → ℝ) × (Fin r → ℝ) × ℂ) ↦
            ∑ n ∈ s, indefThetaTerm F.A c₁ c₂ p.1 p.2.1 p.2.2 n)
          (fun p ↦ indefTheta F.A c₁ c₂ p.1 p.2.1 p.2.2) atTop
          {p | p.1 ∈ K ∧ ε ≤ p.2.2.im ∧ p.2.2.im ≤ Y} := by
  refine ⟨fun a ha b τ hτ ↦ ?_, fun {K} hK hKR {ε Y} hε hεY ↦ ?_⟩
  · obtain ⟨C, -, m, hm, hb⟩ := indefTheta_summable F hc₀ hc₁ hc₂ isCompact_singleton
      (Set.singleton_subset_iff.2 ha) (half_pos hτ) (by linarith : τ.im / 2 < 2 * τ.im)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_norm hm).mul_left C)
    rw [norm_indefThetaTerm, add_comm a]
    exact hb a rfl τ (by linarith) (by linarith) n
  · obtain ⟨C, -, m, hm, hb⟩ := indefTheta_summable F hc₀ hc₁ hc₂ hK hKR hε hεY
    have h := tendstoUniformlyOn_tsum (f := fun n p ↦ indefThetaTerm F.A c₁ c₂ p.1 p.2.1 p.2.2 n)
      ((summable_exp_neg_norm hm).mul_left C)
      (s := {p : (Fin r → ℝ) × (Fin r → ℝ) × ℂ | p.1 ∈ K ∧ ε ≤ p.2.2.im ∧ p.2.2.im ≤ Y})
      (fun n p hp ↦ by
        rw [norm_indefThetaTerm, add_comm p.1]
        exact hb p.1 hp.1 p.2.2 hp.2.1 hp.2.2 n)
    have e : (fun p : (Fin r → ℝ) × (Fin r → ℝ) × ℂ ↦ indefTheta F.A c₁ c₂ p.1 p.2.1 p.2.2) =
        fun p ↦ ∑' n, indefThetaTerm F.A c₁ c₂ p.1 p.2.1 p.2.2 n := rfl
    rw [e]; exact h

/-- Proposition 4.3.6(a): in particular the series of `ϑ_{a,b}` converges locally uniformly in
`τ ∈ ℍ`. -/
theorem indefTheta_tendstoLocallyUniformlyOn (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀)
    {a : Fin r → ℝ} (ha : a ∈ admissibleR F.A c₁ ∩ admissibleR F.A c₂) (b : Fin r → ℝ) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset (Fin r → ℤ)) (τ : ℂ) ↦ ∑ n ∈ s, indefThetaTerm F.A c₁ c₂ a b τ n)
      (indefTheta F.A c₁ c₂ a b) atTop {τ : ℂ | 0 < τ.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun τ₀ hτ₀ ↦ ?_
  have hy : 0 < τ₀.im := hτ₀
  set t : Set ℂ := {τ | τ₀.im / 2 < τ.im ∧ τ.im < 2 * τ₀.im}
  have ht : IsOpen t := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  refine ⟨t, mem_nhdsWithin_of_mem_nhds (ht.mem_nhds ⟨by linarith, by linarith⟩), ?_⟩
  obtain ⟨C, -, m, hm, hb⟩ := indefTheta_summable F hc₀ hc₁ hc₂ isCompact_singleton
    (Set.singleton_subset_iff.2 ha) (half_pos hy) (by linarith : τ₀.im / 2 < 2 * τ₀.im)
  have h := tendstoUniformlyOn_tsum (f := fun n τ ↦ indefThetaTerm F.A c₁ c₂ a b τ n)
    ((summable_exp_neg_norm hm).mul_left C) (s := t)
    (fun n τ hτ ↦ by
      rw [norm_indefThetaTerm, add_comm a]
      exact hb a rfl τ hτ.1.le hτ.2.le n)
  have e : indefTheta F.A c₁ c₂ a b = fun τ ↦ ∑' n, indefThetaTerm F.A c₁ c₂ a b τ n := rfl
  rw [e]; exact h

/-- Proposition 4.3.6(b): the series of `ϑ(z; τ)` converges absolutely on `D(c₁) ∩ D(c₂)` and
uniformly on every compact subset of it. -/
theorem indefThetaZ_tendstoUniformlyOn (F : IndefForm r) {c₀ c₁ c₂ : Fin r → ℝ}
    (hc₀ : F.Q c₀ < 0) (hc₁ : c₁ ∈ coneCQbar F.A c₀) (hc₂ : c₂ ∈ coneCQbar F.A c₀) :
    (∀ p ∈ domainD F.A c₁ ∩ domainD F.A c₂,
      Summable (fun n : Fin r → ℤ ↦ ‖indefThetaZTerm F.A c₁ c₂ p.1 p.2 n‖)) ∧
    ∀ {K : Set ((Fin r → ℂ) × ℂ)}, IsCompact K → K ⊆ domainD F.A c₁ ∩ domainD F.A c₂ →
      TendstoUniformlyOn
        (fun (s : Finset (Fin r → ℤ)) (p : (Fin r → ℂ) × ℂ) ↦
          ∑ n ∈ s, indefThetaZTerm F.A c₁ c₂ p.1 p.2 n)
        (fun p ↦ indefThetaZ F.A c₁ c₂ p.1 p.2) atTop K := by
  have key : ∀ {K' : Set ((Fin r → ℂ) × ℂ)}, IsCompact K' → K' ⊆ domainD F.A c₁ ∩ domainD F.A c₂ →
      ∃ u : (Fin r → ℤ) → ℝ, Summable u ∧
        ∀ n, ∀ p ∈ K', ‖indefThetaZTerm F.A c₁ c₂ p.1 p.2 n‖ ≤ u n := by
    intro K' hK' hK'D
    rcases K'.eq_empty_or_nonempty with he | hne
    · exact ⟨0, summable_zero, fun n p hp ↦ by rw [he] at hp; exact absurd hp (Set.notMem_empty p)⟩
    have hpos : ∀ p ∈ K', 0 < p.2.im := fun p hp ↦ (hK'D hp).1.1
    have him : Continuous fun p : (Fin r → ℂ) × ℂ ↦ p.2.im := Complex.continuous_im.comp continuous_snd
    obtain ⟨p₀, hp₀, hmin⟩ := hK'.exists_isMinOn hne him.continuousOn
    obtain ⟨p₁, hp₁, hmax⟩ := hK'.exists_isMaxOn hne him.continuousOn
    set ε := p₀.2.im
    set Y := p₁.2.im + 1
    have hε : 0 < ε := hpos p₀ hp₀
    have hεY : ε < Y := by have := hmin hp₁; simp only [mem_ofPred_eq] at this; simp only [Y]; linarith
    set g : (Fin r → ℂ) × ℂ → Fin r → ℝ := fun p ↦ charA p.1 p.2
    have hg : ContinuousOn g K' := by
      refine continuousOn_pi.2 fun i ↦ ?_
      exact ((Complex.continuous_im.comp ((continuous_apply i).comp continuous_fst)).continuousOn).div
        him.continuousOn fun p hp ↦ (hpos p hp).ne'
    set K := g '' K'
    have hK : IsCompact K := hK'.image_of_continuousOn hg
    have hKR : K ⊆ admissibleR F.A c₁ ∩ admissibleR F.A c₂ := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(hK'D hp).1.2, (hK'D hp).2.2⟩
    obtain ⟨MQ, hMQ⟩ := hK.exists_bound_of_continuousOn (continuous_Q F).continuousOn
    have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hMQ _ ⟨p₀, hp₀, rfl⟩)
    obtain ⟨C, -, m, hm, hb⟩ := indefTheta_summable F hc₀ hc₁ hc₂ hK hKR hε hεY
    refine ⟨fun n ↦ Real.exp (2 * π * Y * MQ) * (C * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)),
      ((summable_exp_neg_norm hm).mul_left C).mul_left _, fun n p hp ↦ ?_⟩
    have hy := hpos p hp
    have hy1 : ε ≤ p.2.im := hmin hp
    have hy2 : p.2.im ≤ Y := by have := hmax hp; simp only [mem_ofPred_eq] at this; simp only [Y]; linarith
    have haK : charA p.1 p.2 ∈ K := ⟨p, hp, rfl⟩
    rw [norm_indefThetaZTerm F c₁ c₂ p.1 hy n]
    have h1 := hb _ haK p.2 hy1 hy2 n
    have h2 : Real.exp (2 * π * p.2.im * F.Q (charA p.1 p.2)) ≤ Real.exp (2 * π * Y * MQ) := by
      apply Real.exp_le_exp.2
      have hq := hMQ _ haK
      rw [Real.norm_eq_abs] at hq
      have h3 : F.Q (charA p.1 p.2) ≤ MQ := (le_abs_self _).trans hq
      have h4 : p.2.im * F.Q (charA p.1 p.2) ≤ Y * MQ := by
        calc p.2.im * F.Q (charA p.1 p.2) ≤ p.2.im * MQ := mul_le_mul_of_nonneg_left h3 hy.le
          _ ≤ Y * MQ := mul_le_mul_of_nonneg_right hy2 hMQ0
      nlinarith [Real.pi_pos]
    set W := ‖indefWeight F.A c₁ c₂ ((fun i ↦ (n i : ℝ)) + charA p.1 p.2) p.2‖
    set E := Real.exp (-2 * π * F.Q ((fun i ↦ (n i : ℝ)) + charA p.1 p.2) * p.2.im)
    calc W * (Real.exp (2 * π * p.2.im * F.Q (charA p.1 p.2)) * E)
        = Real.exp (2 * π * p.2.im * F.Q (charA p.1 p.2)) * (W * E) := by ring
      _ ≤ Real.exp (2 * π * Y * MQ) * (C * Real.exp (-m * ‖fun i ↦ (n i : ℝ)‖)) :=
          mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
  refine ⟨fun p hp ↦ ?_, fun {K} hK hKD ↦ ?_⟩
  · obtain ⟨u, hu, hb⟩ := key isCompact_singleton (Set.singleton_subset_iff.2 hp)
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb n p rfl) hu
  · obtain ⟨u, hu, hb⟩ := key hK hKD
    have hfu : ∀ n, ∀ p, p ∈ K → ‖indefThetaZTerm F.A c₁ c₂ p.1 p.2 n‖ ≤ u n :=
      fun n p hp ↦ hb n p hp
    have e : (fun p : (Fin r → ℂ) × ℂ ↦ indefThetaZ F.A c₁ c₂ p.1 p.2) =
        fun p ↦ ∑' n, indefThetaZTerm F.A c₁ c₂ p.1 p.2 n := rfl
    rw [e]
    exact tendstoUniformlyOn_tsum hu hfu

end MockTheta.IndefiniteTheta
