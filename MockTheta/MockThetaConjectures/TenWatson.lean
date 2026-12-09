import MockTheta.MockThetaConjectures.MockThetaConj
import MockTheta.BaileyChain.ChiRelations

/-!
# The ten fifth order expressions and Watson's relations

Chapter 10 of the TeX: Hickerson's Proof of the Fifth Order Mock Theta Conjectures.
TeX sections: §10.8 The other eight identities (`p9:def:Mten`, `p9:lem:R`, `p9:lem:W1`,
`p9:lem:W2`, `p9:prop:watson6`, `p9:cor:C23`).

Defines the ten fifth order mock theta expressions `M1`..`M10`, the Rogers–Ramanujan series
`rrG`, `rrH`, and the theta functions `theta4`, `psiTheta`, and proves Watson's six relations
`(W1)`–`(W6)` and their corollaries.

## Main declarations
* `MockTheta.MockThetaConjectures.Hickerson.M1` … `MockTheta.MockThetaConjectures.Hickerson.M10` — the ten expressions (`p9:def:Mten`).
* `MockTheta.MockThetaConjectures.Hickerson.rrG`, `rrH`, `theta4`, `psiTheta` — Rogers–Ramanujan series and theta functions.
* `MockTheta.MockThetaConjectures.Hickerson.R_watson`, `Psi_watson` — Watson's auxiliary series.
* `MockTheta.MockThetaConjectures.Hickerson.watson_six` — Watson's six relations (`p9:prop:watson6`).
* `MockTheta.MockThetaConjectures.Hickerson.watson_corollaries` — corollaries (`p9:cor:C23`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `10.8.1`, `10.8.4`,
`10.8.5`, `10.8.6`, `10.8.7`, `10.8.8`.
-/

open Complex Real Filter Topology BigOperators
open MockTheta.BaileyChain
open MockTheta.SeventeenFunctions.Fifth (f0 f1 F0 F1 psi0 psi1 phi0 phi1 chi0 chi1)

namespace MockTheta.MockThetaConjectures.Hickerson

/-! ### Row 10.8.1: The ten fifth-order mock theta expressions (`p9:def:Mten`) -/

/-- Rogers–Ramanujan series `G(q) = ∑_{n ≥ 0} q^{n²} / (q; q)_n`. -/
noncomputable def rrG (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPochhammer q q n

/-- Rogers–Ramanujan series `H(q) = ∑_{n ≥ 0} q^{n² + n} / (q; q)_n`. -/
noncomputable def rrH (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / qPochhammer q q n

/-- Product `A(q) = J₅ G(q)² / H(q)` of Section 10.8. -/
noncomputable def rrA (q : ℂ) : ℂ :=
  Jprod 5 q * rrG q ^ 2 / rrH q

/-- Product `D(q) = J₅ H(q)² / G(q)` of Section 10.8. -/
noncomputable def rrD (q : ℂ) : ℂ :=
  Jprod 5 q * rrH q ^ 2 / rrG q

/-- Product `X(q) = J₁₀ G(q⁴) H(q²) / H(q⁴)` of Section 10.8. -/
noncomputable def rrX (q : ℂ) : ℂ :=
  Jprod 10 q * rrG (q ^ 4) * rrH (q ^ 2) / rrH (q ^ 4)

/-- Product `Y(q) = J₁₀ G(q²) H(q⁴) / G(q⁴)` of Section 10.8. -/
noncomputable def rrY (q : ℂ) : ℂ :=
  Jprod 10 q * rrG (q ^ 2) * rrH (q ^ 4) / rrG (q ^ 4)

/-- Classical theta function `ϑ₄(q) = ∑_{n ∈ ℤ} (-1)^n q^{n²}`. -/
noncomputable def theta4 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)

/-- Classical theta function `ψ(q) = ∑_{n ≥ 0} q^{n(n+1)/2}` (not `ψ₀`, `ψ₁`). -/
noncomputable def psiTheta (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-- **Definition 10.8.1 (`M₁`)** (`p9:def:Mten`). -/
noncomputable def M1 (q : ℂ) : ℂ :=
  chi0 q - 2 - 3 * Phi q + rrA q

/-- **Definition 10.8.1 (`M₂`)** (`p9:def:Mten`). -/
noncomputable def M2 (q : ℂ) : ℂ :=
  F0 q - 1 - Phi q + q * psiTheta (q ^ 5) * rrH (q ^ 2)

/-- **Definition 10.8.1 (`M₃`)** (`p9:def:Mten`). -/
noncomputable def M3 (q : ℂ) : ℂ :=
  phi0 (-q) + Phi q - Jprod 5 q * rrG (q ^ 2) * rrH q / rrH (q ^ 2)

/-- **Definition 10.8.1 (`M₄`)** (`p9:def:Mten`). -/
noncomputable def M4 (q : ℂ) : ℂ :=
  psi0 q - Phi (q ^ 2) - q * rrH q * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (5 * n ^ 2 + 4 * n)

/-- **Definition 10.8.1 (`M₅`)** (`p9:def:Mten`). -/
noncomputable def M5 (q : ℂ) : ℂ :=
  f0 q + 2 * Phi (q ^ 2) - theta4 (q ^ 5) * rrG q

/-- **Definition 10.8.1 (`M₆`)** (`p9:def:Mten`). -/
noncomputable def M6 (q : ℂ) : ℂ :=
  q * chi1 q - 3 * Psi q - q * rrD q

/-- **Definition 10.8.1 (`M₇`)** (`p9:def:Mten`). -/
noncomputable def M7 (q : ℂ) : ℂ :=
  q * F1 q - Psi q - q * psiTheta (q ^ 5) * rrG (q ^ 2)

/-- **Definition 10.8.1 (`M₈`)** (`p9:def:Mten`). -/
noncomputable def M8 (q : ℂ) : ℂ :=
  phi1 (-q) - Psi q + q * (Jprod 5 q * rrG q * rrH (q ^ 2) / rrG (q ^ 2))

/-- **Definition 10.8.1 (`M₉`)** (`p9:def:Mten`). -/
noncomputable def M9 (q : ℂ) : ℂ :=
  psi1 q - q⁻¹ * Psi (q ^ 2) - rrG q * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (5 * n ^ 2 + 2 * n)

/-- **Definition 10.8.1 (`M₁₀`)** (`p9:def:Mten`). -/
noncomputable def M10 (q : ℂ) : ℂ :=
  f1 q + 2 * q⁻¹ * Psi (q ^ 2) - theta4 (q ^ 5) * rrH q

lemma M3_sq (q : ℂ) : M3 (q ^ 2) = phi0 (-q ^ 2) + Phi (q ^ 2) - rrX q := by
  simp only [M3, rrX, Jprod, show (q ^ 2) ^ 5 = q ^ 10 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring]

lemma M8_sq (q : ℂ) : M8 (q ^ 2) = phi1 (-q ^ 2) - Psi (q ^ 2) + q ^ 2 * rrY q := by
  simp only [M8, rrY, Jprod, show (q ^ 2) ^ 5 = q ^ 10 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring]

lemma rrG_prod {q : ℂ} (hq : ‖q‖ < 1) :
    rrG q = 1 / (qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5)) :=
  (rogersRamanujan hq).1

lemma rrH_prod {q : ℂ} (hq : ‖q‖ < 1) :
    rrH q = 1 / (qPochhammerInf (q ^ 2) (q ^ 5) * qPochhammerInf (q ^ 3) (q ^ 5)) :=
  (rogersRamanujan hq).2

lemma theta4_eq_j {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 q = j q (q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  rw [j_jtp hq20 hq21 hqne]
  refine tsum_congr fun n ↦ ?_
  have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h2 := Int.mul_ediv_cancel' hdvd
  rw [mul_assoc, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hqne, Nat.cast_ofNat]
  congr 2; linarith

lemma theta4_eq_J {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 q = Jprod 1 q ^ 2 / Jprod 2 q := by
  rw [theta4_eq_j hq0 hq1, (j_base_neg_q hq0 hq1).2.2.2]

lemma theta4_q5 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 (q ^ 5) = qPochhammerInf (q ^ 5) (q ^ 10) ^ 2 * Jprod 10 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq50 : 0 < ‖q ^ 5‖ := by rw [norm_pow]; exact pow_pos hq0 5
  have hq51 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  rw [theta4_eq_j hq50 hq51]
  simp only [j, Jprod, show (q ^ 5) ^ 2 = q ^ 10 by ring]
  have hdiv : q ^ 10 / q ^ 5 = q ^ 5 := by field_simp [hqne]
  rw [hdiv]; ring

lemma two_mul_psiTheta_eq_j {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    2 * psiTheta q = j (-q) q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  rw [j_jtp hq0 hq1 (neg_ne_zero.mpr hqne)]
  have hs : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (-q) ^ n) :=
    (summable_norm_j_jtp hq0 hq1 (neg_ne_zero.mpr hqne)).of_norm
  have hsimp : ∀ n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (-q) ^ n =
      q ^ (n * (n + 1) / 2) := fun n ↦ by
    have h1 : (-1 : ℂ) ^ n * (-q) ^ n = q ^ n := by rw [← mul_zpow]; ring_nf
    have hdvd : (2 : ℤ) ∣ n * (n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
    have hdvd' : (2 : ℤ) ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have h2 := Int.mul_ediv_cancel' hdvd
    have h3 := Int.mul_ediv_cancel' hdvd'
    calc (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (-q) ^ n
        = q ^ (n * (n - 1) / 2) * ((-1 : ℂ) ^ n * (-q) ^ n) := by ring
      _ = q ^ (n * (n - 1) / 2) * q ^ n := by rw [h1]
      _ = q ^ (n * (n - 1) / 2 + n) := (zpow_add₀ hqne _ _).symm
      _ = q ^ (n * (n + 1) / 2) := by congr 1; linarith
  have hs' : Summable (fun n : ℤ ↦ q ^ (n * (n + 1) / 2)) :=
    hs.congr hsimp
  rw [tsum_congr hsimp]
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun m ↦ (m : ℤ)) (fun m ↦ -(m + 1 : ℤ))
      invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
      left_inv := fun s ↦ by
        rcases s with m | m
        · simp
        · simp; omega
      right_inv := fun n ↦ by
        by_cases hn : 0 ≤ n
        · simp [hn]
        · simp only [hn, ↓reduceIte, Sum.elim_inr]; omega }
  rw [← e.tsum_eq]
  have hs_sum : Summable (fun s : ℕ ⊕ ℕ ↦ q ^ (e s * (e s + 1) / 2)) :=
    hs'.comp_injective e.injective
  rw [(hs_sum.comp_injective Sum.inl_injective).tsum_sum
    (hs_sum.comp_injective Sum.inr_injective)]
  have hneg : ∀ m : ℕ, (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    have h1 : (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) = ((m * (m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.natCast_ediv]; rfl
  have hpos : ∀ m : ℕ, ((m : ℤ) * ((m : ℤ) + 1) / 2) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    have h1 : (m : ℤ) * ((m : ℤ) + 1) = ((m * (m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.natCast_ediv]; rfl
  simp only [psiTheta, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hA : (∑' m : ℕ, q ^ ((m : ℤ) * ((m : ℤ) + 1) / 2)) = ∑' m : ℕ, q ^ (m * (m + 1) / 2) :=
    tsum_congr fun m ↦ by rw [hpos m, zpow_natCast]
  have hB : (∑' m : ℕ, q ^ (-(m + 1 : ℤ) * (-(m + 1 : ℤ) + 1) / 2)) =
      ∑' m : ℕ, q ^ (m * (m + 1) / 2) :=
    tsum_congr fun m ↦ by rw [hneg m, zpow_natCast]
  rw [hA, hB]; ring

lemma psiTheta_eq_J {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psiTheta q = Jprod 2 q ^ 2 / Jprod 1 q := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have h2 := two_mul_psiTheta_eq_j hq0 hq1
  have hsym : j (-q) q = j (-1) q := by
    have hdiv : q / (-q) = -1 := by field_simp [hqne]
    rw [← j_symm hq0 (neg_ne_zero.mpr hqne), hdiv]
  rw [hsym, j_neg_one hq0 hq1] at h2
  linear_combination (1 / 2 : ℂ) * h2

lemma psiTheta_q2 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psiTheta (q ^ 2) = Jprod 4 q ^ 2 / Jprod 2 q ∧
    psiTheta (q ^ 2) = Jprod 4 q / qPochhammerInf (q ^ 2) (q ^ 4) := by
  have hq20 : 0 < ‖q ^ 2‖ := by rw [norm_pow]; exact pow_pos hq0 2
  have hq21 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have h1 : psiTheta (q ^ 2) = Jprod 4 q ^ 2 / Jprod 2 q := by
    rw [psiTheta_eq_J hq20 hq21]
    simp only [Jprod, show (q ^ 2) ^ 2 = q ^ 4 by ring, pow_one]
  refine ⟨h1, ?_⟩
  have hsplit : Jprod 2 q = qPochhammerInf (q ^ 2) (q ^ 4) * Jprod 4 q := by
    have h := qPochhammerInf_even_odd (a := q ^ 2) hq21
    simpa only [Jprod, show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] using h
  have hJ4_ne : Jprod 4 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 4 (by omega)
  have h24_ne : qPochhammerInf (q ^ 2) (q ^ 4) ≠ 0 := qPochhammerInf_pow_ne_zero hq1 (by omega) (by omega)
  rw [h1, hsplit]
  field_simp [hJ4_ne, h24_ne]

/-! ### Row 10.8.4: Parity evaluation of `R_n` (`p9:lem:R`) -/

/-- Finite even/odd splitting: `(x; q)_{2m} = (x; q²)_m (xq; q²)_m`. -/
lemma qPochhammer_even_odd_two (x q : ℂ) (m : ℕ) :
    qPochhammer x q (2 * m) = qPochhammer x (q ^ 2) m * qPochhammer (x * q) (q ^ 2) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, qPochhammer_succ_right, qPochhammer_succ_right,
      ih, qPochhammer_succ_right, qPochhammer_succ_right]
    have h1 : x * q ^ (2 * m) = x * (q ^ 2) ^ m := by rw [pow_mul]
    have h2 : x * q ^ (2 * m + 1) = x * q * (q ^ 2) ^ m := by rw [pow_succ, pow_mul]; ring
    rw [h1, h2]; ring

/-- Finite odd splitting: `(x; q)_{2m+1} = (x; q²)_{m+1} (xq; q²)_m`. -/
lemma qPochhammer_even_odd_two_succ (x q : ℂ) (m : ℕ) :
    qPochhammer x q (2 * m + 1) =
      qPochhammer x (q ^ 2) (m + 1) * qPochhammer (x * q) (q ^ 2) m := by
  rw [qPochhammer_succ_right, qPochhammer_even_odd_two, qPochhammer_succ_right]
  have h1 : x * q ^ (2 * m) = x * (q ^ 2) ^ m := by rw [pow_mul]
  rw [h1]; ring

/-- Finite sign pairing: `(x; q)_n (-x; q)_n = (x²; q²)_n`. -/
lemma qPochhammer_mul_neg (x q : ℂ) (n : ℕ) :
    qPochhammer x q n * qPochhammer (-x) q n = qPochhammer (x ^ 2) (q ^ 2) n := by
  simp only [qPochhammer, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

/-- Non-vanishing of finite `q`-Pochhammer symbols `(q^a; q^m)_n` for `a ≥ 1`, `‖q‖ < 1`. -/
lemma qPochhammer_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    qPochhammer (q ^ a) (q ^ m) n ≠ 0 := by
  refine qPochhammer_ne_zero fun k _ h ↦ ?_
  have h1 : ‖q ^ a * (q ^ m) ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + m * k) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  linarith

/-- Non-vanishing of `(-q^a; q^m)_n` for `a ≥ 1`, `‖q‖ < 1`. -/
lemma qPochhammer_neg_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    qPochhammer (-(q ^ a)) (q ^ m) n ≠ 0 := by
  refine qPochhammer_ne_zero fun k _ h ↦ ?_
  have h1 : ‖-(q ^ a) * (q ^ m) ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_neg, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + m * k) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  linarith

/-- Non-vanishing of `(-q^a; q^m)_∞` for `a ≥ 1`, `m ≥ 1`, `‖q‖ < 1`. -/
lemma qPochhammerInf_neg_pow_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    qPochhammerInf (-(q ^ a)) (q ^ m) ≠ 0 := by
  have hqm1 : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  refine qPochhammerInf_ne_zero hqm1 fun k h ↦ ?_
  have h1 : ‖-(q ^ a) * (q ^ m) ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_neg, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + m * k) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  linarith

/-- Auxiliary Watson sequence `R_n = J₄ / ((q²; q²)_n (q^{2n+2}; q⁴)_∞)`. -/
noncomputable def R_watson (q : ℂ) (n : ℕ) : ℂ :=
  Jprod 4 q / (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammerInf (q ^ (2 * n + 2)) (q ^ 4))

/-- **Lemma 10.8.4** (`p9:lem:R`). Parity evaluation of `R_n`:
`R_{2m} = ψ(q²) / (q⁴; q⁴)_m` and `R_{2m+1} = 1 / (q²; q⁴)_{m+1}`. -/
theorem R_parity {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℕ) :
    R_watson q (2 * m) = psiTheta (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) m ∧
    R_watson q (2 * m + 1) = 1 / qPochhammer (q ^ 2) (q ^ 4) (m + 1) := by
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have h44_ne : qPochhammer (q ^ 4) (q ^ 4) m ≠ 0 := qPochhammer_self_ne_zero hq41 m
  have h24_ne : qPochhammer (q ^ 2) (q ^ 4) m ≠ 0 := qPochhammer_pow_ne_zero hq1 (by omega) m
  have h24s_ne : qPochhammer (q ^ 2) (q ^ 4) (m + 1) ≠ 0 :=
    qPochhammer_pow_ne_zero hq1 (by omega) (m + 1)
  have hinf4m2_ne : qPochhammerInf (q ^ (4 * m + 2)) (q ^ 4) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by omega) (by omega)
  have hinf4m4_ne : qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by omega) (by omega)
  have hq2sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hq2mul : q ^ 2 * q ^ 2 = q ^ 4 := by ring
  constructor
  · unfold R_watson
    rw [show 2 * (2 * m) + 2 = 4 * m + 2 by omega]
    have heven : qPochhammer (q ^ 2) (q ^ 2) (2 * m) =
        qPochhammer (q ^ 2) (q ^ 4) m * qPochhammer (q ^ 4) (q ^ 4) m := by
      have h := qPochhammer_even_odd_two (q ^ 2) (q ^ 2) m
      rwa [hq2sq, hq2mul] at h
    have hsplit : qPochhammerInf (q ^ 2) (q ^ 4) =
        qPochhammer (q ^ 2) (q ^ 4) m * qPochhammerInf (q ^ (4 * m + 2)) (q ^ 4) := by
      have h := qPochhammerInf_split (q ^ 2) hq41 m
      have hp : q ^ 2 * (q ^ 4) ^ m = q ^ (4 * m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rwa [hp] at h
    rw [heven, (psiTheta_q2 hq0 hq1).2, hsplit]
    have halg : ∀ a b c d : ℂ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
        a / (b * c * d) = a / (b * d) / c := fun a b c d hb hc hd ↦ by field_simp [hb, hc, hd]
    exact halg _ _ _ _ h24_ne h44_ne hinf4m2_ne
  · unfold R_watson
    rw [show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega]
    have hodd : qPochhammer (q ^ 2) (q ^ 2) (2 * m + 1) =
        qPochhammer (q ^ 2) (q ^ 4) (m + 1) * qPochhammer (q ^ 4) (q ^ 4) m := by
      have h := qPochhammer_even_odd_two_succ (q ^ 2) (q ^ 2) m
      rwa [hq2sq, hq2mul] at h
    have hsplit : Jprod 4 q =
        qPochhammer (q ^ 4) (q ^ 4) m * qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) := by
      have h := qPochhammerInf_split (q ^ 4) hq41 m
      have hp : q ^ 4 * (q ^ 4) ^ m = q ^ (4 * m + 4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rwa [hp] at h
    rw [hodd, hsplit]
    have halg : ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (b * c) / (a * b * c) = 1 / a := fun a b c ha hb hc ↦ by field_simp [ha, hb, hc]
    exact halg _ _ _ h24s_ne h44_ne hinf4m4_ne

/-! ### Row 10.8.5: Reduction of `ψ₀`, `ψ₁` to sums over `R_n` (`p9:lem:W1`) -/

/-- Euler's expansion `(E1)` written with `k * (k - 1) / 2`. -/
lemma euler_E1 {p z : ℂ} (hp : ‖p‖ < 1) :
    (∑' k : ℕ, p ^ (k * (k - 1) / 2) * z ^ k / qPochhammer p p k) = qPochhammerInf (-z) p := by
  rw [← euler_two hp z]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.choose_two_right]; ring

/-- Euler's expansion `(E1')` with alternating signs: `∑ (-1)^k p^{k(k-1)/2} z^k / (p;p)_k = (z;p)_∞`. -/
lemma euler_E1' {p z : ℂ} (hp : ‖p‖ < 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * p ^ (k * (k - 1) / 2) * z ^ k / qPochhammer p p k) =
      qPochhammerInf z p := by
  have h := euler_E1 (z := -z) hp
  rw [neg_neg] at h
  rw [← h]
  refine tsum_congr fun k ↦ ?_
  rw [neg_pow]; ring

/-- Fubini interchange on `ℕ × ℕ` when `‖f a b‖ ≤ C * r ^ (a + b)` with `0 ≤ r < 1`. -/
lemma tsum_comm_of_norm_le_geom {f : ℕ → ℕ → ℂ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hb : ∀ a b : ℕ, ‖f a b‖ ≤ C * r ^ (a + b)) :
    (∑' a : ℕ, ∑' b : ℕ, f a b) = ∑' b : ℕ, ∑' a : ℕ, f a b := by
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hprod : Summable (fun p : ℕ × ℕ ↦ C * (r ^ p.1 * r ^ p.2)) :=
    (hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).mul_left C
  have hunc : Summable (Function.uncurry f) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
    simpa only [Function.uncurry, pow_add] using hb p.1 p.2
  have hrow : ∀ a : ℕ, Summable (f a) := fun a ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun b ↦ by simpa only [pow_add, ← mul_assoc] using hb a b) (hgeom.mul_left (C * r ^ a)))
  have hcol : ∀ b : ℕ, Summable (fun a ↦ f a b) := fun b ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun a ↦ by simpa only [pow_add, mul_comm (r ^ a), ← mul_assoc] using hb a b)
      (hgeom.mul_left (C * r ^ b)))
  exact (hunc.tsum_comm' hrow hcol).symm

/-- Splitting a `ℕ`-indexed `tsum` into even and odd indices. -/
lemma tsum_nat_even_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s ↦ by
        rcases s with m | m <;> simp [Nat.mul_mod_right]
        omega
      right_inv := fun n ↦ by
        by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
  rw [← e.tsum_eq]
  have hs : Summable (fun s : ℕ ⊕ ℕ ↦ f (e s)) := hf.comp_injective e.injective
  rw [(hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)]
  rfl

/-- Uniform norm bound on `R_watson q n` for `0 < ‖q‖ < 1`, obtained directly from `R_parity`. -/
lemma R_watson_norm_bdd {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖R_watson q n‖ ≤ M := by
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨M1, hM1, hb1⟩ := qPochhammer_self_inv_norm_bdd hq41
  obtain ⟨M2, hM2, hb2⟩ := qPochhammer_inv_norm_bdd hq41 (x := q ^ 2) (fun k h ↦
    qPochhammerInf_pow_ne_zero hq1 (a := 2) (m := 4) (by omega) (by omega)
      ((qPochhammerInf_eq_zero_iff (q ^ 2) hq41).mpr ⟨k, h⟩))
  refine ⟨max (‖psiTheta (q ^ 2)‖ * M1) M2, le_trans hM2.le (le_max_right _ _), fun n ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, (R_parity hq0 hq1 m).1, div_eq_mul_inv, norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (hb1 m) (norm_nonneg _)) (le_max_left _ _)
  · rw [(R_parity hq0 hq1 m).2, one_div]
    exact le_trans (hb2 (m + 1)) (le_max_right _ _)

/-- Unified series `Ψ_δ(q) = ∑_{n ≥ 0} q^{n(n+1)/2 + δ(n+1)} (-q; q)_n` (`p9:lem:W1`). -/
noncomputable def Psi_watson (δ : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2 + δ * (n + 1)) * qPochhammer (-q) q n

/-- Even-index subsum `E_δ(q)` of `∑ q^{n² + 2δn} R_n` (`p9:eq:EO`). -/
noncomputable def E_watson (δ : ℕ) (q : ℂ) : ℂ :=
  ∑' m : ℕ, q ^ (4 * m ^ 2 + 4 * δ * m) * psiTheta (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) m

/-- Odd-index subsum `O_δ(q)` of `∑ q^{n² + 2δn} R_n` (`p9:eq:EO`). -/
noncomputable def O_watson (δ : ℕ) (q : ℂ) : ℂ :=
  ∑' m : ℕ, q ^ ((2 * m + 1) ^ 2 + 2 * δ * (2 * m + 1)) / qPochhammer (q ^ 2) (q ^ 4) (m + 1)

lemma Psi_watson_zero (q : ℂ) : Psi_watson 0 q = psi1 q := by
  simp [Psi_watson, psi1]

lemma Psi_watson_one (q : ℂ) : Psi_watson 1 q = psi0 q := by
  refine tsum_congr fun n ↦ ?_
  have hexp : n * (n + 1) / 2 + 1 * (n + 1) = (n + 1) * (n + 2) / 2 := by
    have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ two_pos]; ring
  rw [hexp]

/-- Core reduction `Ψ_δ(q) = q^δ ∑_{n ≥ 0} q^{n² + 2δn} R_n` for `δ ∈ {0, 1}` (`p9:lem:W1`). -/
lemma Psi_watson_eq_sum_R {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {δ : ℕ} (hδ : δ ≤ 1) :
    Psi_watson δ q = q ^ δ * ∑' n : ℕ, q ^ (n ^ 2 + 2 * δ * n) * R_watson q n := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨M1, hM1, hb1⟩ := qPochhammer_self_inv_norm_bdd hq1
  obtain ⟨M2, hM2, hb2⟩ := qPochhammer_self_inv_norm_bdd hq21
  obtain ⟨M4, hM4, hb4⟩ := qPochhammer_self_inv_norm_bdd hq41
  -- Step A: expand `(-q; q)_n = J₂ / ((q; q)_n (q^{2n+2}; q²)_∞)` via `(E2)` and swap `n ↔ k`
  have hstepA : Psi_watson δ q =
      q ^ δ * Jprod 4 q *
        ∑' k : ℕ, q ^ (2 * k) * qPochhammerInf (-(q ^ (2 * k + 1 + 2 * δ))) (q ^ 2) /
          qPochhammer (q ^ 4) (q ^ 4) k := by
    have hterm_n : ∀ n : ℕ,
        q ^ (n * (n + 1) / 2 + δ * (n + 1)) * qPochhammer (-q) q n =
        ∑' k : ℕ, Jprod 2 q *
          (q ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) /
            (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) k)) := by
      intro n
      have hqn_ne : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
      have hinf_ne : qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_pow_ne_zero hq1 (by omega) (by omega)
      have hpair : qPochhammer q q n * qPochhammer (-q) q n = qPochhammer (q ^ 2) (q ^ 2) n :=
        qPochhammer_mul_neg q q n
      have hsplit : Jprod 2 q =
          qPochhammer (q ^ 2) (q ^ 2) n * qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) := by
        have h := qPochhammerInf_split (q ^ 2) hq21 n
        have hp : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * n + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rwa [hp] at h
      have hE2 : (1 : ℂ) / qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) =
          ∑' k : ℕ, (q ^ (2 * n + 2)) ^ k / qPochhammer (q ^ 2) (q ^ 2) k := by
        have hz : ‖q ^ (2 * n + 2)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
        exact (euler_one hq21 hz).symm
      have hneg : qPochhammer (-q) q n =
          Jprod 2 q / qPochhammer q q n * (1 / qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2)) := by
        have halg : ∀ a b c d e : ℂ, a ≠ 0 → e ≠ 0 → a * b = c → d = c * e →
            b = d / a * (1 / e) := fun a b c d e ha he h1 h2 ↦ by
          rw [h2, ← h1]; field_simp [ha, he]
        exact halg _ _ _ _ _ hqn_ne hinf_ne hpair hsplit
      rw [hneg, hE2, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [← pow_mul, pow_add]; ring
    have hswapA :
        (∑' n : ℕ, ∑' k : ℕ, Jprod 2 q *
          (q ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) /
            (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) k))) =
        ∑' k : ℕ, ∑' n : ℕ, Jprod 2 q *
          (q ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) /
            (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) k)) := by
      refine tsum_comm_of_norm_le_geom (norm_nonneg q) hq1
        (mul_nonneg (mul_nonneg (norm_nonneg (Jprod 2 q)) hM1.le) hM2.le) fun n k ↦ ?_
      have hexp_ge : n + k ≤ n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k := by
        have hn : n ≤ n * (n + 1) / 2 := by
          rcases n with _ | m
          · omega
          · have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
            omega
        have hk : k ≤ (2 * n + 2) * k := by nlinarith
        omega
      rw [norm_mul, norm_div, norm_pow, norm_mul, div_eq_mul_inv, mul_inv]
      have h1 : ‖q‖ ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) ≤ ‖q‖ ^ (n + k) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
      have h2 : ‖qPochhammer q q n‖⁻¹ ≤ M1 := by simpa only [norm_inv] using hb1 n
      have h3 : ‖qPochhammer (q ^ 2) (q ^ 2) k‖⁻¹ ≤ M2 := by simpa only [norm_inv] using hb2 k
      have h23 : ‖qPochhammer q q n‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) k‖⁻¹ ≤ M1 * M2 :=
        mul_le_mul h2 h3 (inv_nonneg.mpr (norm_nonneg _)) hM1.le
      calc ‖Jprod 2 q‖ *
              (‖q‖ ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) *
                (‖qPochhammer q q n‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) k‖⁻¹))
          ≤ ‖Jprod 2 q‖ * (‖q‖ ^ (n + k) * (M1 * M2)) := by
            gcongr
        _ = ‖Jprod 2 q‖ * M1 * M2 * ‖q‖ ^ (n + k) := by ring
    unfold Psi_watson
    rw [tsum_congr hterm_n, hswapA, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hinner :
        (∑' n : ℕ, Jprod 2 q *
          (q ^ (n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k) /
            (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) k))) =
        Jprod 2 q / qPochhammer (q ^ 2) (q ^ 2) k * q ^ (δ + 2 * k) *
          qPochhammerInf (-(q ^ (1 + δ + 2 * k))) q := by
      rw [← euler_E1 (p := q) (z := q ^ (1 + δ + 2 * k)) hq1, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hexp : n * (n + 1) / 2 + δ * (n + 1) + (2 * n + 2) * k =
          (δ + 2 * k) + (n * (n - 1) / 2 + (1 + δ + 2 * k) * n) := by
        have htri : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
          rcases n with _ | m
          · simp
          · have h1 : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
            have h2 : (m + 1) * (m + 1 + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
              rw [show (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) by ring,
                Nat.add_mul_div_left _ _ two_pos]
            simpa only [Nat.add_sub_cancel] using h2
        rw [htri]; ring
      rw [hexp, pow_add, pow_add, ← pow_mul]; ring
    rw [hinner]
    have hsplit_eo : qPochhammerInf (-(q ^ (1 + δ + 2 * k))) q =
        qPochhammerInf (-(q ^ (2 * k + 2))) (q ^ 2) *
          qPochhammerInf (-(q ^ (2 * k + 1 + 2 * δ))) (q ^ 2) := by
      have h := qPochhammerInf_even_odd (a := -(q ^ (1 + δ + 2 * k))) hq1
      have hmul : q * -(q ^ (1 + δ + 2 * k)) = -(q ^ (2 + δ + 2 * k)) := by
        rw [mul_neg, ← pow_succ']; congr 2; omega
      rw [hmul] at h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hδ with rfl | rfl
      · rw [h, mul_comm,
          show 2 + 0 + 2 * k = 2 * k + 2 by omega,
          show 1 + 0 + 2 * k = 2 * k + 1 + 2 * 0 by omega]
      · rw [h,
          show 1 + 1 + 2 * k = 2 * k + 2 by omega,
          show 2 + 1 + 2 * k = 2 * k + 1 + 2 * 1 by omega]
    have hsplit_k : qPochhammerInf (-(q ^ 2)) (q ^ 2) =
        qPochhammer (-(q ^ 2)) (q ^ 2) k * qPochhammerInf (-(q ^ (2 * k + 2))) (q ^ 2) := by
      have h := qPochhammerInf_split (-(q ^ 2)) hq21 k
      have hp : -(q ^ 2) * (q ^ 2) ^ k = -(q ^ (2 * k + 2)) := by
        rw [neg_mul, ← pow_mul, ← pow_add]; congr 2; omega
      rwa [hp] at h
    have hpair_k : qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (q ^ 2) k =
        qPochhammer (q ^ 4) (q ^ 4) k := by
      have h := qPochhammer_mul_neg (q ^ 2) (q ^ 2) k
      have hsq : (q ^ 2) ^ 2 = q ^ 4 := by ring
      rwa [hsq] at h
    have hJ4 : Jprod 2 q * qPochhammerInf (-(q ^ 2)) (q ^ 2) = Jprod 4 q := by
      have h := qPochhammerInf_mul_neg (a := q ^ 2) hq21
      have hsq : (q ^ 2) ^ 2 = q ^ 4 := by ring
      rw [hsq] at h; exact h
    have h2k_ne : qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 := qPochhammer_self_ne_zero hq21 k
    have hn2k_ne : qPochhammer (-(q ^ 2)) (q ^ 2) k ≠ 0 :=
      qPochhammer_neg_pow_ne_zero hq1 (by omega) k
    have h4k_ne : qPochhammer (q ^ 4) (q ^ 4) k ≠ 0 := qPochhammer_self_ne_zero hq41 k
    rw [hsplit_eo, pow_add]
    have halg : ∀ (qd q2k J2 J4 P2 P2n P4 Inf2 Inf2k B : ℂ),
        P2 ≠ 0 → P2n ≠ 0 → P4 ≠ 0 →
        Inf2 = P2n * Inf2k → P2 * P2n = P4 → J2 * Inf2 = J4 →
        J2 / P2 * (qd * q2k) * (Inf2k * B) = qd * J4 * (q2k * B / P4) := by
      intro qd q2k J2 J4 P2 P2n P4 Inf2 Inf2k B h1 h2 h3 hs hp hj
      rw [← hj, hs, ← hp]; field_simp [h1, h2]
    exact halg _ _ _ _ _ _ _ _ _ _ h2k_ne hn2k_ne h4k_ne hsplit_k hpair_k hJ4
  -- Step B: expand `(-q^{2k+1+2δ}; q²)_∞` by `(E1)`, swap `k ↔ n`, evaluate `k`-sum by `(E2)`
  rw [hstepA, mul_assoc]
  refine congrArg (q ^ δ * ·) ?_
  have hterm_k : ∀ k : ℕ,
      q ^ (2 * k) * qPochhammerInf (-(q ^ (2 * k + 1 + 2 * δ))) (q ^ 2) /
        qPochhammer (q ^ 4) (q ^ 4) k =
      ∑' n : ℕ, q ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) /
        (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (q ^ 2) (q ^ 2) n) := by
    intro k
    rw [← euler_E1 (p := q ^ 2) (z := q ^ (2 * k + 1 + 2 * δ)) hq21, ← tsum_mul_left,
      ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    have hexp : 2 * k + n ^ 2 + 2 * δ * n + 2 * k * n =
        2 * k + (2 * (n * (n - 1) / 2) + (2 * k + 1 + 2 * δ) * n) := by
      have h2tri : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have hdvd : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' hdvd
      rw [h2tri]
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel]; ring
    rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring
  have hswapB :
      (∑' k : ℕ, ∑' n : ℕ, q ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) /
        (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (q ^ 2) (q ^ 2) n)) =
      ∑' n : ℕ, ∑' k : ℕ, q ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) /
        (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (q ^ 2) (q ^ 2) n) := by
    refine tsum_comm_of_norm_le_geom (norm_nonneg q) hq1 (mul_nonneg hM4.le hM2.le) fun k n ↦ ?_
    have hexp_ge : k + n ≤ 2 * k + n ^ 2 + 2 * δ * n + 2 * k * n := by nlinarith
    rw [norm_div, norm_pow, norm_mul, div_eq_mul_inv, mul_inv]
    have h1 : ‖q‖ ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) ≤ ‖q‖ ^ (k + n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
    have h2 : ‖qPochhammer (q ^ 4) (q ^ 4) k‖⁻¹ ≤ M4 := by simpa only [norm_inv] using hb4 k
    have h3 : ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹ ≤ M2 := by simpa only [norm_inv] using hb2 n
    have h23 : ‖qPochhammer (q ^ 4) (q ^ 4) k‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹ ≤ M4 * M2 :=
      mul_le_mul h2 h3 (inv_nonneg.mpr (norm_nonneg _)) hM4.le
    calc ‖q‖ ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) *
            (‖qPochhammer (q ^ 4) (q ^ 4) k‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹)
        ≤ ‖q‖ ^ (k + n) * (M4 * M2) := mul_le_mul h1 h23
            (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
            (pow_nonneg (norm_nonneg q) _)
      _ = M4 * M2 * ‖q‖ ^ (k + n) := by ring
  rw [tsum_congr hterm_k, hswapB, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hinner_k :
      (∑' k : ℕ, q ^ (2 * k + n ^ 2 + 2 * δ * n + 2 * k * n) /
        (qPochhammer (q ^ 4) (q ^ 4) k * qPochhammer (q ^ 2) (q ^ 2) n)) =
      q ^ (n ^ 2 + 2 * δ * n) / qPochhammer (q ^ 2) (q ^ 2) n *
        (1 / qPochhammerInf (q ^ (2 * n + 2)) (q ^ 4)) := by
    have hz : ‖q ^ (2 * n + 2)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [← euler_one hq41 hz, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : 2 * k + n ^ 2 + 2 * δ * n + 2 * k * n =
        (n ^ 2 + 2 * δ * n) + (2 * n + 2) * k := by ring
    rw [hexp, pow_add, pow_mul]; ring
  rw [hinner_k]; unfold R_watson; ring

/-- **Lemma 10.8.5** (`p9:lem:W1`). Reduction of `ψ₀`, `ψ₁` to sums over `R_n`, Watson's
formulas `(W4)` and `(W1)`, and the even/odd evaluations `E_δ`, `O_δ` (`p9:eq:EO`). -/
theorem psi_reduction {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (∀ δ ≤ 1, Psi_watson δ q = q ^ δ * (E_watson δ q + O_watson δ q)) ∧
    E_watson 0 q = psiTheta (q ^ 2) * rrG (q ^ 4) ∧
    O_watson 0 q = q * F1 (q ^ 2) ∧
    E_watson 1 q = psiTheta (q ^ 2) * rrH (q ^ 4) ∧
    O_watson 1 q = q⁻¹ * (F0 (q ^ 2) - 1) ∧
    psi1 q = psiTheta (q ^ 2) * rrG (q ^ 4) + q * F1 (q ^ 2) ∧
    psi0 q = q * psiTheta (q ^ 2) * rrH (q ^ 4) + F0 (q ^ 2) - 1 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨MR, hMR, hbR⟩ := R_watson_norm_bdd hq0 hq1
  have hEO_split : ∀ δ ≤ 1, Psi_watson δ q = q ^ δ * (E_watson δ q + O_watson δ q) := by
    intro δ hδ
    rw [Psi_watson_eq_sum_R hq0 hq1 hδ]
    refine congrArg (q ^ δ * ·) ?_
    have hsumR : Summable (fun n : ℕ ↦ q ^ (n ^ 2 + 2 * δ * n) * R_watson q n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right MR)
      rw [norm_mul, norm_pow]
      have h1 : ‖q‖ ^ (n ^ 2 + 2 * δ * n) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
      exact mul_le_mul h1 (hbR n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    rw [tsum_nat_even_odd hsumR]
    unfold E_watson O_watson
    refine congrArg₂ (· + ·) (tsum_congr fun m ↦ ?_) (tsum_congr fun m ↦ ?_)
    · rw [(R_parity hq0 hq1 m).1, show (2 * m) ^ 2 + 2 * δ * (2 * m) = 4 * m ^ 2 + 4 * δ * m by ring]
      ring
    · rw [(R_parity hq0 hq1 m).2]; ring
  have hE0 : E_watson 0 q = psiTheta (q ^ 2) * rrG (q ^ 4) := by
    unfold E_watson rrG
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show 4 * m ^ 2 + 4 * 0 * m = 4 * m ^ 2 by ring, ← pow_mul]; ring
  have hE1 : E_watson 1 q = psiTheta (q ^ 2) * rrH (q ^ 4) := by
    unfold E_watson rrH
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show 4 * m ^ 2 + 4 * 1 * m = 4 * (m ^ 2 + m) by ring, ← pow_mul]; ring
  have hO0 : O_watson 0 q = q * F1 (q ^ 2) := by
    unfold O_watson F1
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h1 : q ^ ((2 * m + 1) ^ 2 + 2 * 0 * (2 * m + 1)) = q * (q ^ 2) ^ (2 * m ^ 2 + 2 * m) := by
      rw [← pow_mul, ← pow_succ']; congr 1; ring
    have h2 : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [h1, h2]; ring
  have hO1 : O_watson 1 q = q⁻¹ * (F0 (q ^ 2) - 1) := by
    obtain ⟨M24, hM24, hb24⟩ := qPochhammer_inv_norm_bdd hq41 (x := q ^ 2) (fun k h ↦
      qPochhammerInf_pow_ne_zero hq1 (a := 2) (m := 4) (by omega) (by omega)
        ((qPochhammerInf_eq_zero_iff (q ^ 2) hq41).mpr ⟨k, h⟩))
    have hsumF0 : Summable (fun n : ℕ ↦ (q ^ 2) ^ (2 * n ^ 2) / qPochhammer (q ^ 2) ((q ^ 2) ^ 2) n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right M24)
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, div_eq_mul_inv, norm_mul, norm_pow, norm_pow, ← pow_mul]
      have h1 : ‖q‖ ^ (2 * (2 * n ^ 2)) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
      exact mul_le_mul h1 (hb24 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    have hF0_sub : F0 (q ^ 2) - 1 =
        ∑' m : ℕ, q ^ (4 * (m + 1) ^ 2) / qPochhammer (q ^ 2) (q ^ 4) (m + 1) := by
      unfold F0
      rw [hsumF0.tsum_eq_zero_add]
      simp only [Nat.zero_pow two_pos, mul_zero, pow_zero, qPochhammer_zero, div_one,
        add_sub_cancel_left]
      refine tsum_congr fun m ↦ ?_
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, ← pow_mul, show 2 * (2 * (m + 1) ^ 2) = 4 * (m + 1) ^ 2 by ring]
    rw [hF0_sub, ← tsum_mul_left]
    unfold O_watson
    refine tsum_congr fun m ↦ ?_
    have hexp : (2 * m + 1) ^ 2 + 2 * 1 * (2 * m + 1) + 1 = 4 * (m + 1) ^ 2 := by ring
    have hqpow : q ^ ((2 * m + 1) ^ 2 + 2 * 1 * (2 * m + 1)) = q⁻¹ * q ^ (4 * (m + 1) ^ 2) := by
      rw [← hexp, pow_succ q, mul_comm _ q, ← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
    rw [hqpow]; ring
  have hW4 : psi1 q = psiTheta (q ^ 2) * rrG (q ^ 4) + q * F1 (q ^ 2) := by
    have h := hEO_split 0 (by omega)
    rw [Psi_watson_zero, pow_zero, one_mul, hE0, hO0] at h
    exact h
  have hW1 : psi0 q = q * psiTheta (q ^ 2) * rrH (q ^ 4) + F0 (q ^ 2) - 1 := by
    have h := hEO_split 1 le_rfl
    rw [Psi_watson_one, pow_one, hE1, hO1] at h
    rw [h, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hqne, one_mul]; ring
  exact ⟨hEO_split, hE0, hO0, hE1, hO1, hW4, hW1⟩

/-! ### Row 10.8.6: Single-sum representation of `f_ε ± ϑ₄ G_ε` (`p9:lem:W2`) -/

lemma theta4_eq_J1_div_neg {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    theta4 q = Jprod 1 q / qPochhammerInf (-q) q := by
  rw [theta4_eq_J hq0 hq1]
  have hmul : Jprod 1 q * qPochhammerInf (-q) q = Jprod 2 q := by
    have h := qPochhammerInf_mul_neg (a := q) hq1
    simpa only [Jprod, pow_one] using h
  have hJ1_ne : Jprod 1 q ≠ 0 := (j_zeros hq0 hq1).2.2.2 1 le_rfl
  have hneg_ne : qPochhammerInf (-q) q ≠ 0 := by
    simpa only [pow_one] using qPochhammerInf_neg_pow_ne_zero hq1 (a := 1) (m := 1) le_rfl le_rfl
  rw [← hmul]
  have halg : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ^ 2 / (a * b) = a / b :=
    fun a b ha hb ↦ by field_simp [ha, hb]
  exact halg _ _ hJ1_ne hneg_ne

private lemma f_plus_minus_theta_aux {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ε : ℕ) (σ : ℂ) :
    (∑' n : ℕ, q ^ (n ^ 2 + ε * n) / qPochhammer (-q) q n) +
      σ * theta4 q * (∑' n : ℕ, q ^ (n ^ 2 + ε * n) / qPochhammer q q n) =
    ∑' p : ℕ, (1 + σ * (-1 : ℂ) ^ p) * q ^ p *
      qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 1 + ε))) (q ^ 2) := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  obtain ⟨M1, hM1, hb1⟩ := qPochhammer_self_inv_norm_bdd hq1
  obtain ⟨M2, hM2, hb2⟩ := qPochhammer_self_inv_norm_bdd hq21
  obtain ⟨Mn1, hMn1, hbn1⟩ := qPochhammer_inv_norm_bdd hq1 (x := -q) (fun k h ↦ by
    have hne : qPochhammerInf (-q) q ≠ 0 := by
      have h0 := qPochhammerInf_neg_pow_ne_zero hq1 (a := 1) (m := 1) le_rfl le_rfl
      rwa [pow_one] at h0
    exact hne ((qPochhammerInf_eq_zero_iff (-q) hq1).mpr ⟨k, h⟩))
  have hterm_p : ∀ p : ℕ,
      (1 + σ * (-1 : ℂ) ^ p) * q ^ p *
        qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 1 + ε))) (q ^ 2) =
      ∑' n : ℕ, Jprod 1 q * (1 + σ * (-1 : ℂ) ^ p) *
        (q ^ (p + n ^ 2 + (p + ε) * n) /
          (qPochhammer q q p * qPochhammer (q ^ 2) (q ^ 2) n)) := by
    intro p
    have hqp_ne : qPochhammer q q p ≠ 0 := qPochhammer_self_ne_zero hq1 p
    have hsplit : Jprod 1 q = qPochhammer q q p * qPochhammerInf (q ^ (p + 1)) q := by
      unfold Jprod
      rw [pow_one]
      have h := qPochhammerInf_split q hq1 p
      have hp : q * q ^ p = q ^ (p + 1) := by rw [← pow_succ']
      rwa [hp] at h
    have hinf_eq : qPochhammerInf (q ^ (p + 1)) q = Jprod 1 q / qPochhammer q q p :=
      eq_div_of_mul_eq hqp_ne (by rw [mul_comm, ← hsplit])
    rw [hinf_eq, ← euler_E1 (p := q ^ 2) (z := q ^ (p + 1 + ε)) hq21, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : p + n ^ 2 + (p + ε) * n = p + (2 * (n * (n - 1) / 2) + (p + 1 + ε) * n) := by
      have h2tri : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have hdvd : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' hdvd
      rw [h2tri]
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel]; ring
    have hqpow : q ^ (p + n ^ 2 + (p + ε) * n) =
        q ^ p * (q ^ 2) ^ (n * (n - 1) / 2) * (q ^ (p + 1 + ε)) ^ n := by
      rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring
    rw [hqpow]; ring
  have hswap :
      (∑' p : ℕ, ∑' n : ℕ, Jprod 1 q * (1 + σ * (-1 : ℂ) ^ p) *
        (q ^ (p + n ^ 2 + (p + ε) * n) /
          (qPochhammer q q p * qPochhammer (q ^ 2) (q ^ 2) n))) =
      ∑' n : ℕ, ∑' p : ℕ, Jprod 1 q * (1 + σ * (-1 : ℂ) ^ p) *
        (q ^ (p + n ^ 2 + (p + ε) * n) /
          (qPochhammer q q p * qPochhammer (q ^ 2) (q ^ 2) n)) := by
    have hC0 : 0 ≤ ‖Jprod 1 q‖ * (1 + ‖σ‖) * M1 * M2 := by
      positivity
    refine tsum_comm_of_norm_le_geom (norm_nonneg q) hq1 hC0 fun p n ↦ ?_
    have hsig : ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖ ≤ 1 + ‖σ‖ := by
      calc ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖
          ≤ ‖(1 : ℂ)‖ + ‖σ * (-1 : ℂ) ^ p‖ := norm_add_le _ _
        _ = 1 + ‖σ‖ := by simp [norm_mul, norm_pow]
    have hexp_ge : p + n ≤ p + n ^ 2 + (p + ε) * n := by nlinarith
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, div_eq_mul_inv, mul_inv]
    have h1 : ‖q‖ ^ (p + n ^ 2 + (p + ε) * n) ≤ ‖q‖ ^ (p + n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
    have h2 : ‖qPochhammer q q p‖⁻¹ ≤ M1 := by simpa only [norm_inv] using hb1 p
    have h3 : ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹ ≤ M2 := by simpa only [norm_inv] using hb2 n
    have h23 : ‖qPochhammer q q p‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹ ≤ M1 * M2 :=
      mul_le_mul h2 h3 (inv_nonneg.mpr (norm_nonneg _)) hM1.le
    calc ‖Jprod 1 q‖ * ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖ *
            (‖q‖ ^ (p + n ^ 2 + (p + ε) * n) *
              (‖qPochhammer q q p‖⁻¹ * ‖qPochhammer (q ^ 2) (q ^ 2) n‖⁻¹))
        ≤ ‖Jprod 1 q‖ * (1 + ‖σ‖) * (‖q‖ ^ (p + n) * (M1 * M2)) := by
          gcongr
      _ = ‖Jprod 1 q‖ * (1 + ‖σ‖) * M1 * M2 * ‖q‖ ^ (p + n) := by ring
  rw [tsum_congr hterm_p, hswap]
  have hinner_n : ∀ n : ℕ,
      (∑' p : ℕ, Jprod 1 q * (1 + σ * (-1 : ℂ) ^ p) *
        (q ^ (p + n ^ 2 + (p + ε) * n) /
          (qPochhammer q q p * qPochhammer (q ^ 2) (q ^ 2) n))) =
      q ^ (n ^ 2 + ε * n) / qPochhammer (-q) q n +
        σ * theta4 q * (q ^ (n ^ 2 + ε * n) / qPochhammer q q n) := by
    intro n
    have hz1 : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hz2 : ‖-(q ^ (n + 1))‖ < 1 := by rwa [norm_neg]
    have hs1 : Summable (fun p : ℕ ↦ (q ^ (n + 1)) ^ p / qPochhammer q q p) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (q ^ (n + 1))) hz1).mul_right M1)
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hb1 p) (pow_nonneg (norm_nonneg _) _)
    have hs2 : Summable (fun p : ℕ ↦ σ * ((-(q ^ (n + 1))) ^ p / qPochhammer q q p)) := by
      refine Summable.mul_left σ (Summable.of_norm ?_)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (-(q ^ (n + 1)))) hz2).mul_right M1)
      rw [div_eq_mul_inv, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hb1 p) (pow_nonneg (norm_nonneg _) _)
    have hfac :
        (∑' p : ℕ, Jprod 1 q * (1 + σ * (-1 : ℂ) ^ p) *
          (q ^ (p + n ^ 2 + (p + ε) * n) /
            (qPochhammer q q p * qPochhammer (q ^ 2) (q ^ 2) n))) =
        Jprod 1 q * (q ^ (n ^ 2 + ε * n) / qPochhammer (q ^ 2) (q ^ 2) n) *
          (∑' p : ℕ, ((q ^ (n + 1)) ^ p / qPochhammer q q p +
            σ * ((-(q ^ (n + 1))) ^ p / qPochhammer q q p))) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      have hexp : p + n ^ 2 + (p + ε) * n = (n ^ 2 + ε * n) + (n + 1) * p := by ring
      rw [hexp, pow_add, pow_mul, neg_pow]; ring
    rw [hfac, hs1.tsum_add hs2, tsum_mul_left, euler_one hq1 hz1, euler_one hq1 hz2]
    have hsplit1 : Jprod 1 q = qPochhammer q q n * qPochhammerInf (q ^ (n + 1)) q := by
      unfold Jprod
      rw [pow_one]
      have h := qPochhammerInf_split q hq1 n
      have hp : q * q ^ n = q ^ (n + 1) := by rw [← pow_succ']
      rwa [hp] at h
    have hsplit2 : qPochhammerInf (-q) q =
        qPochhammer (-q) q n * qPochhammerInf (-(q ^ (n + 1))) q := by
      have h := qPochhammerInf_split (-q) hq1 n
      have hp : -q * q ^ n = -(q ^ (n + 1)) := by rw [neg_mul, ← pow_succ']
      rwa [hp] at h
    have hpair : qPochhammer q q n * qPochhammer (-q) q n = qPochhammer (q ^ 2) (q ^ 2) n :=
      qPochhammer_mul_neg q q n
    have hth4 := theta4_eq_J1_div_neg hq0 hq1
    have hqn_ne : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq1 n
    have hnqn_ne : qPochhammer (-q) q n ≠ 0 := by
      have h0 := qPochhammer_neg_pow_ne_zero hq1 (a := 1) (m := 1) le_rfl n
      rwa [pow_one] at h0
    have hinf1_ne : qPochhammerInf (q ^ (n + 1)) q ≠ 0 := by
      have h0 := qPochhammerInf_pow_ne_zero hq1 (a := n + 1) (m := 1) (by omega) le_rfl
      rwa [pow_one] at h0
    have hinf2_ne : qPochhammerInf (-(q ^ (n + 1))) q ≠ 0 := by
      have h0 := qPochhammerInf_neg_pow_ne_zero hq1 (a := n + 1) (m := 1) (by omega) le_rfl
      rwa [pow_one] at h0
    have halg : ∀ (J1 th4 qE P1 Pn1 P2 I1 In1 In0 : ℂ),
        P1 ≠ 0 → Pn1 ≠ 0 → I1 ≠ 0 → In1 ≠ 0 →
        J1 = P1 * I1 → In0 = Pn1 * In1 → P1 * Pn1 = P2 → th4 = J1 / In0 →
        J1 * (qE / P2) * (1 / I1 + σ * (1 / In1)) = qE / Pn1 + σ * th4 * (qE / P1) := by
      intro J1 th4 qE P1 Pn1 P2 I1 In1 In0 h1 h2 h3 h4 hs1 hs2 hp ht
      rw [ht, hs1, hs2, ← hp]; field_simp [h1, h2, h3, h4]
    exact halg _ _ _ _ _ _ _ _ _ hqn_ne hnqn_ne hinf1_ne hinf2_ne hsplit1 hsplit2 hpair hth4
  rw [tsum_congr hinner_n]
  have hsumA : Summable (fun n : ℕ ↦ q ^ (n ^ 2 + ε * n) / qPochhammer (-q) q n) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right Mn1)
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : ‖q‖ ^ (n ^ 2 + ε * n) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
    exact mul_le_mul h1 (hbn1 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
  have hsumB : Summable (fun n : ℕ ↦ σ * theta4 q * (q ^ (n ^ 2 + ε * n) / qPochhammer q q n)) := by
    refine Summable.mul_left (σ * theta4 q) (Summable.of_norm ?_)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right M1)
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : ‖q‖ ^ (n ^ 2 + ε * n) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
    exact mul_le_mul h1 (hb1 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
  rw [hsumA.tsum_add hsumB, tsum_mul_left]

/-- **Lemma 10.8.6** (`p9:lem:W2`). Single-sum representation of `f_ε(q) + σ ϑ₄(q) G_ε(q)`. -/
theorem f_plus_minus_theta {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (σ : ℂ) :
    f0 q + σ * theta4 q * rrG q =
      ∑' p : ℕ, (1 + σ * (-1 : ℂ) ^ p) * q ^ p *
        qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 1))) (q ^ 2) ∧
    f1 q + σ * theta4 q * rrH q =
      ∑' p : ℕ, (1 + σ * (-1 : ℂ) ^ p) * q ^ p *
        qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 2))) (q ^ 2) := by
  constructor
  · have h := f_plus_minus_theta_aux hq0 hq1 0 σ
    simp only [zero_mul, add_zero] at h
    unfold f0 rrG; exact h
  · have h := f_plus_minus_theta_aux hq0 hq1 1 σ
    simp only [one_mul] at h
    unfold f1 rrH; exact h

lemma f_plus_minus_theta_summand_0 {q : ℂ} (hq1 : ‖q‖ < 1) (p : ℕ) :
    qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 1))) (q ^ 2) =
      qPochhammerInf (q ^ (p + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * p + 2)) (q ^ 4) := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have heo := qPochhammerInf_even_odd (a := q ^ (p + 1)) hq1
  have h1 : q * q ^ (p + 1) = q ^ (p + 2) := by rw [← pow_succ']
  rw [h1] at heo
  have hneg := qPochhammerInf_mul_neg (a := q ^ (p + 1)) hq21
  have h2 : (q ^ (p + 1)) ^ 2 = q ^ (2 * p + 2) := by rw [← pow_mul]; congr 1; ring
  have h3 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [h2, h3] at hneg
  rw [heo]
  calc qPochhammerInf (q ^ (p + 1)) (q ^ 2) * qPochhammerInf (q ^ (p + 2)) (q ^ 2) *
          qPochhammerInf (-(q ^ (p + 1))) (q ^ 2)
      = qPochhammerInf (q ^ (p + 2)) (q ^ 2) *
          (qPochhammerInf (q ^ (p + 1)) (q ^ 2) * qPochhammerInf (-(q ^ (p + 1))) (q ^ 2)) := by ring
    _ = qPochhammerInf (q ^ (p + 2)) (q ^ 2) * qPochhammerInf (q ^ (2 * p + 2)) (q ^ 4) := by rw [hneg]

lemma f_plus_minus_theta_summand_1 {q : ℂ} (hq1 : ‖q‖ < 1) (p : ℕ) :
    qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 2))) (q ^ 2) =
      qPochhammerInf (q ^ (p + 1)) (q ^ 2) * qPochhammerInf (q ^ (2 * p + 4)) (q ^ 4) := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have heo := qPochhammerInf_even_odd (a := q ^ (p + 1)) hq1
  have h1 : q * q ^ (p + 1) = q ^ (p + 2) := by rw [← pow_succ']
  rw [h1] at heo
  have hneg := qPochhammerInf_mul_neg (a := q ^ (p + 2)) hq21
  have h2 : (q ^ (p + 2)) ^ 2 = q ^ (2 * p + 4) := by rw [← pow_mul]; congr 1; ring
  have h3 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [h2, h3] at hneg
  rw [heo, mul_assoc, hneg]

/-! ### Row 10.8.7: Watson's six formulas (`p9:prop:watson6`) -/

lemma neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
  · rw [h.neg_one_pow, (h.pow (n := 2)).neg_one_pow]

/-- Uniform bound on `‖(q^{a + m k}; q^m)_∞‖` over `k : ℕ`. -/
lemma qPochhammerInf_shift_norm_bdd {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖qPochhammerInf (q ^ (a + m * k)) (q ^ m)‖ ≤ M := by
  have hqm1 : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  obtain ⟨Mi, hMi, hbi⟩ := qPochhammer_inv_norm_bdd hqm1 (x := q ^ a) (fun k h ↦
    qPochhammerInf_pow_ne_zero hq1 ha hm ((qPochhammerInf_eq_zero_iff (q ^ a) hqm1).mpr ⟨k, h⟩))
  refine ⟨‖qPochhammerInf (q ^ a) (q ^ m)‖ * Mi, mul_nonneg (norm_nonneg _) hMi.le, fun k ↦ ?_⟩
  have hne : qPochhammer (q ^ a) (q ^ m) k ≠ 0 := qPochhammer_pow_ne_zero hq1 ha k
  have hsplit : qPochhammerInf (q ^ a) (q ^ m) =
      qPochhammer (q ^ a) (q ^ m) k * qPochhammerInf (q ^ (a + m * k)) (q ^ m) := by
    have h := qPochhammerInf_split (q ^ a) hqm1 k
    have hp : q ^ a * (q ^ m) ^ k = q ^ (a + m * k) := by rw [← pow_mul, ← pow_add]
    rwa [hp] at h
  have heq : qPochhammerInf (q ^ (a + m * k)) (q ^ m) =
      qPochhammerInf (q ^ a) (q ^ m) * (qPochhammer (q ^ a) (q ^ m) k)⁻¹ := by
    rw [hsplit, mul_comm (qPochhammer _ _ _), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hbi k) (norm_nonneg _)

/-- Uniform bound on `‖(-q^{a + m k}; q^m)_∞‖` over `k : ℕ`. -/
lemma qPochhammerInf_neg_shift_norm_bdd {q : ℂ} (hq1 : ‖q‖ < 1) {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖qPochhammerInf (-(q ^ (a + m * k))) (q ^ m)‖ ≤ M := by
  have hqm1 : ‖q ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  obtain ⟨Mi, hMi, hbi⟩ := qPochhammer_inv_norm_bdd hqm1 (x := -(q ^ a)) (fun k h ↦
    qPochhammerInf_neg_pow_ne_zero hq1 ha hm
      ((qPochhammerInf_eq_zero_iff (-(q ^ a)) hqm1).mpr ⟨k, h⟩))
  refine ⟨‖qPochhammerInf (-(q ^ a)) (q ^ m)‖ * Mi, mul_nonneg (norm_nonneg _) hMi.le, fun k ↦ ?_⟩
  have hne : qPochhammer (-(q ^ a)) (q ^ m) k ≠ 0 := qPochhammer_neg_pow_ne_zero hq1 ha k
  have hsplit : qPochhammerInf (-(q ^ a)) (q ^ m) =
      qPochhammer (-(q ^ a)) (q ^ m) k * qPochhammerInf (-(q ^ (a + m * k))) (q ^ m) := by
    have h := qPochhammerInf_split (-(q ^ a)) hqm1 k
    have hp : -(q ^ a) * (q ^ m) ^ k = -(q ^ (a + m * k)) := by
      rw [neg_mul, ← pow_mul, ← pow_add]
    rwa [hp] at h
  have heq : qPochhammerInf (-(q ^ (a + m * k))) (q ^ m) =
      qPochhammerInf (-(q ^ a)) (q ^ m) * (qPochhammer (-(q ^ a)) (q ^ m) k)⁻¹ := by
    rw [hsplit, mul_comm (qPochhammer _ _ _), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hbi k) (norm_nonneg _)

/-- Summability of the RHS of `f_plus_minus_theta` for parity extraction. -/
private lemma summable_f_plus_minus_rhs {q : ℂ} (hq1 : ‖q‖ < 1) (ε : ℕ) (σ : ℂ) :
    Summable (fun p : ℕ ↦ (1 + σ * (-1 : ℂ) ^ p) * q ^ p *
      qPochhammerInf (q ^ (p + 1)) q * qPochhammerInf (-(q ^ (p + 1 + ε))) (q ^ 2)) := by
  obtain ⟨M1, hM1, hb1⟩ := qPochhammerInf_shift_norm_bdd hq1 (a := 1) (m := 1) le_rfl le_rfl
  obtain ⟨M2e, hM2e, hb2e⟩ :=
    qPochhammerInf_neg_shift_norm_bdd hq1 (a := 1 + ε) (m := 2) (by omega) (by omega)
  obtain ⟨M2o, hM2o, hb2o⟩ :=
    qPochhammerInf_neg_shift_norm_bdd hq1 (a := 2 + ε) (m := 2) (by omega) (by omega)
  let M2 := max M2e M2o
  have hM2 : 0 ≤ M2 := le_trans hM2e (le_max_left _ _)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left ((1 + ‖σ‖) * M1 * M2))
  have hsig : ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖ ≤ 1 + ‖σ‖ := by
    calc ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖
        ≤ ‖(1 : ℂ)‖ + ‖σ * (-1 : ℂ) ^ p‖ := norm_add_le _ _
      _ = 1 + ‖σ‖ := by simp [norm_pow]
  have h1 : ‖qPochhammerInf (q ^ (p + 1)) q‖ ≤ M1 := by
    have h := hb1 p
    have hp : 1 + 1 * p = p + 1 := by omega
    rw [hp, pow_one] at h; exact h
  have h2 : ‖qPochhammerInf (-(q ^ (p + 1 + ε))) (q ^ 2)‖ ≤ M2 := by
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h := hb2e m
      rw [show 1 + ε + 2 * m = m + m + 1 + ε by omega] at h
      exact le_trans h (le_max_left _ _)
    · have h := hb2o m
      rw [show 2 + ε + 2 * m = 2 * m + 1 + 1 + ε by omega] at h
      exact le_trans h (le_max_right _ _)
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  calc ‖(1 : ℂ) + σ * (-1 : ℂ) ^ p‖ * ‖q‖ ^ p * ‖qPochhammerInf (q ^ (p + 1)) q‖ *
          ‖qPochhammerInf (-(q ^ (p + 1 + ε))) (q ^ 2)‖
      ≤ (1 + ‖σ‖) * ‖q‖ ^ p * M1 * M2 := by gcongr
    _ = (1 + ‖σ‖) * M1 * M2 * ‖q‖ ^ p := by ring

/-- Auxiliary sum identity `∑_{m ≥ 0} q^{2m + 4mn} (q^{2m+2}; q²)_∞ = (q²; q²)_{2n}` (`p9:eq:S2n`). -/
lemma watson_S2n {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    (∑' m : ℕ, q ^ (2 * m + 4 * m * n) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2)) =
      qPochhammer (q ^ 2) (q ^ 2) (2 * n) := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hterm : ∀ m : ℕ,
      q ^ (2 * m + 4 * m * n) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) =
      Jprod 2 q * ((q ^ (4 * n + 2)) ^ m / qPochhammer (q ^ 2) (q ^ 2) m) := by
    intro m
    have hqm_ne : qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := qPochhammer_self_ne_zero hq21 m
    have hsplit : Jprod 2 q =
        qPochhammer (q ^ 2) (q ^ 2) m * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) := by
      have h := qPochhammerInf_split (q ^ 2) hq21 m
      have hp : q ^ 2 * (q ^ 2) ^ m = q ^ (2 * m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rwa [hp] at h
    have hinf : qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) =
        Jprod 2 q / qPochhammer (q ^ 2) (q ^ 2) m :=
      eq_div_of_mul_eq hqm_ne (by rw [mul_comm, ← hsplit])
    rw [hinf, ← pow_mul, show (4 * n + 2) * m = 2 * m + 4 * m * n by ring]; ring
  have hz : ‖q ^ (4 * n + 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  rw [tsum_congr hterm, tsum_mul_left, euler_one hq21 hz]
  have hsplit2n : Jprod 2 q =
      qPochhammer (q ^ 2) (q ^ 2) (2 * n) * qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) := by
    have h := qPochhammerInf_split (q ^ 2) hq21 (2 * n)
    have hp : q ^ 2 * (q ^ 2) ^ (2 * n) = q ^ (4 * n + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rwa [hp] at h
  have hinf_ne : qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by omega) (by omega)
  rw [hsplit2n]
  have halg : ∀ a b : ℂ, b ≠ 0 → a * b * (1 / b) = a := fun a b hb ↦ by field_simp [hb]
  exact halg _ _ hinf_ne

/-- Unified core of `(W2)` (`δ = 0`) and `(W5)` (`δ = 1`). -/
private lemma watson_W25_aux {q : ℂ} (hq1 : ‖q‖ < 1) (δ : ℕ) :
    (∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) *
      qPochhammerInf (q ^ (4 * m + 2 + 4 * δ)) (q ^ 4)) =
    ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 4 * δ * n) * qPochhammer (q ^ 2) (q ^ 4) n := by
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨M2, hM2, hb2⟩ :=
    qPochhammerInf_shift_norm_bdd hq1 (a := 2) (m := 2) (by omega) (by omega)
  obtain ⟨M4, hM4, hb4⟩ := qPochhammer_self_inv_norm_bdd hq41
  have hterm_m : ∀ m : ℕ,
      q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) *
        qPochhammerInf (q ^ (4 * m + 2 + 4 * δ)) (q ^ 4) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) *
        qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) n := by
    intro m
    rw [← euler_E1' (p := q ^ 4) (z := q ^ (4 * m + 2 + 4 * δ)) hq41, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : 2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n =
        2 * m + (4 * (n * (n - 1) / 2) + (4 * m + 2 + 4 * δ) * n) := by
      have h2tri : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have hdvd : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k - 1), by ring⟩
          · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' hdvd
      have h4tri : 4 * (n * (n - 1) / 2) = 2 * (n * (n - 1)) := by omega
      rw [h4tri]
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; ring
    have hqpow : q ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) =
        q ^ (2 * m) * (q ^ 4) ^ (n * (n - 1) / 2) * (q ^ (4 * m + 2 + 4 * δ)) ^ n := by
      rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring
    rw [hqpow]; ring
  have hswap :
      (∑' m : ℕ, ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) *
        qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) n) =
      ∑' n : ℕ, ∑' m : ℕ, (-1 : ℂ) ^ n * q ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) *
        qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) n := by
    refine tsum_comm_of_norm_le_geom (norm_nonneg q) hq1 (mul_nonneg hM2 hM4.le) fun m n ↦ ?_
    have hexp_ge : m + n ≤ 2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n := by nlinarith
    have hinf : ‖qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2)‖ ≤ M2 := by
      have h := hb2 m; rwa [show 2 + 2 * m = 2 * m + 2 by omega] at h
    have hinv : ‖(qPochhammer (q ^ 4) (q ^ 4) n)⁻¹‖ ≤ M4 := hb4 n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    have h1 : ‖q‖ ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) ≤ ‖q‖ ^ (m + n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
    calc ‖q‖ ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) *
            ‖qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2)‖ * ‖(qPochhammer (q ^ 4) (q ^ 4) n)⁻¹‖
        ≤ ‖q‖ ^ (m + n) * M2 * M4 := by gcongr
      _ = M2 * M4 * ‖q‖ ^ (m + n) := by ring
  rw [tsum_congr hterm_m, hswap]
  refine tsum_congr fun n ↦ ?_
  have hfac :
      (∑' m : ℕ, (-1 : ℂ) ^ n * q ^ (2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n) *
        qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) / qPochhammer (q ^ 4) (q ^ 4) n) =
      ((-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 4 * δ * n) / qPochhammer (q ^ 4) (q ^ 4) n) *
        (∑' m : ℕ, q ^ (2 * m + 4 * m * n) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hexp : 2 * m + 4 * m * n + 2 * n ^ 2 + 4 * δ * n =
        (2 * n ^ 2 + 4 * δ * n) + (2 * m + 4 * m * n) := by ring
    rw [hexp, pow_add]; ring
  rw [hfac, watson_S2n hq1 n]
  have heven : qPochhammer (q ^ 2) (q ^ 2) (2 * n) =
      qPochhammer (q ^ 2) (q ^ 4) n * qPochhammer (q ^ 4) (q ^ 4) n := by
    have h := qPochhammer_even_odd_two (q ^ 2) (q ^ 2) n
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h
  have h4n_ne : qPochhammer (q ^ 4) (q ^ 4) n ≠ 0 := qPochhammer_self_ne_zero hq41 n
  rw [heven]
  have halg : ∀ a b c : ℂ, c ≠ 0 → a / c * (b * c) = a * b := fun a b c hc ↦ by field_simp [hc]
  exact halg _ _ _ h4n_ne

/-- Unified core of `(W3)` (`δ = 1`) and `(W6)` (`δ = 0`). -/
private lemma watson_W36_aux {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (δ : ℕ) :
    (∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 1 + 2 * δ)) (q ^ 2) *
      qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4)) =
    E_watson δ q - O_watson δ q := by
  have hq21 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have hq41 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  obtain ⟨M2, hM2, hb2⟩ := qPochhammer_self_inv_norm_bdd hq21
  obtain ⟨M4, hM4, hb4⟩ := qPochhammer_self_inv_norm_bdd hq41
  obtain ⟨MR, hMR, hbR⟩ := R_watson_norm_bdd hq0 hq1
  have hterm_m : ∀ m : ℕ,
      q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 1 + 2 * δ)) (q ^ 2) *
        qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) =
      ∑' n : ℕ, Jprod 4 q * (-1 : ℂ) ^ n * q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 4) (q ^ 4) m) := by
    intro m
    have h4m_ne : qPochhammer (q ^ 4) (q ^ 4) m ≠ 0 := qPochhammer_self_ne_zero hq41 m
    have hsplit : Jprod 4 q =
        qPochhammer (q ^ 4) (q ^ 4) m * qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) := by
      have h := qPochhammerInf_split (q ^ 4) hq41 m
      have hp : q ^ 4 * (q ^ 4) ^ m = q ^ (4 * m + 4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rwa [hp] at h
    have hinf : qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) =
        Jprod 4 q / qPochhammer (q ^ 4) (q ^ 4) m :=
      eq_div_of_mul_eq h4m_ne (by rw [mul_comm, ← hsplit])
    rw [hinf, ← euler_E1' (p := q ^ 2) (z := q ^ (2 * m + 1 + 2 * δ)) hq21, ← tsum_mul_left,
      ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hexp : 2 * m + n ^ 2 + 2 * δ * n + 2 * m * n =
        2 * m + (2 * (n * (n - 1) / 2) + (2 * m + 1 + 2 * δ) * n) := by
      have h2tri : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have hdvd : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k - 1), by ring⟩
          · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' hdvd
      rw [h2tri]
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; ring
    have hqpow : q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) =
        q ^ (2 * m) * (q ^ 2) ^ (n * (n - 1) / 2) * (q ^ (2 * m + 1 + 2 * δ)) ^ n := by
      rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring
    rw [hqpow]; ring
  have hswap :
      (∑' m : ℕ, ∑' n : ℕ, Jprod 4 q * (-1 : ℂ) ^ n * q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 4) (q ^ 4) m)) =
      ∑' n : ℕ, ∑' m : ℕ, Jprod 4 q * (-1 : ℂ) ^ n * q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 4) (q ^ 4) m) := by
    refine tsum_comm_of_norm_le_geom (norm_nonneg q) hq1
      (mul_nonneg (mul_nonneg (norm_nonneg (Jprod 4 q)) hM2.le) hM4.le) fun m n ↦ ?_
    have hexp_ge : m + n ≤ 2 * m + n ^ 2 + 2 * δ * n + 2 * m * n := by nlinarith
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, mul_one]
    have h1 : ‖q‖ ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) ≤ ‖q‖ ^ (m + n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
    have h2 : ‖(qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ M2 := hb2 n
    have h3 : ‖(qPochhammer (q ^ 4) (q ^ 4) m)⁻¹‖ ≤ M4 := hb4 m
    calc ‖Jprod 4 q‖ * ‖q‖ ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) *
            (‖(qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ * ‖(qPochhammer (q ^ 4) (q ^ 4) m)⁻¹‖)
        ≤ ‖Jprod 4 q‖ * ‖q‖ ^ (m + n) * (M2 * M4) := by gcongr
      _ = ‖Jprod 4 q‖ * M2 * M4 * ‖q‖ ^ (m + n) := by ring
  rw [tsum_congr hterm_m, hswap]
  have hinner : ∀ n : ℕ,
      (∑' m : ℕ, Jprod 4 q * (-1 : ℂ) ^ n * q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 4) (q ^ 4) m)) =
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * δ * n) * R_watson q n := by
    intro n
    have hz : ‖q ^ (2 * n + 2)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    have hfac :
        (∑' m : ℕ, Jprod 4 q * (-1 : ℂ) ^ n * q ^ (2 * m + n ^ 2 + 2 * δ * n + 2 * m * n) /
          (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 4) (q ^ 4) m)) =
        (Jprod 4 q * (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * δ * n) / qPochhammer (q ^ 2) (q ^ 2) n) *
          (∑' m : ℕ, (q ^ (2 * n + 2)) ^ m / qPochhammer (q ^ 4) (q ^ 4) m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hexp : 2 * m + n ^ 2 + 2 * δ * n + 2 * m * n =
          (n ^ 2 + 2 * δ * n) + (2 * n + 2) * m := by ring
      rw [hexp, pow_add, pow_mul]; ring
    rw [hfac, euler_one hq41 hz]; unfold R_watson; ring
  rw [tsum_congr hinner]
  have hsumR : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * δ * n) * R_watson q n) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right MR)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 : ‖q‖ ^ (n ^ 2 + 2 * δ * n) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
    exact mul_le_mul h1 (hbR n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
  rw [tsum_nat_even_odd hsumR, sub_eq_add_neg]
  unfold E_watson O_watson
  rw [← tsum_neg]
  refine congrArg₂ (· + ·) (tsum_congr fun m ↦ ?_) (tsum_congr fun m ↦ ?_)
  · rw [pow_mul, neg_one_sq, one_pow, one_mul, (R_parity hq0 hq1 m).1,
      show (2 * m) ^ 2 + 2 * δ * (2 * m) = 4 * m ^ 2 + 4 * δ * m by ring]
    ring
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, (R_parity hq0 hq1 m).2]; ring

/-- **Proposition 10.8.7 (Watson's six formulas)** (`p9:prop:watson6`). -/
theorem watson_six {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psi0 q = q * psiTheta (q ^ 2) * rrH (q ^ 4) + F0 (q ^ 2) - 1 ∧
    psi1 q = psiTheta (q ^ 2) * rrG (q ^ 4) + q * F1 (q ^ 2) ∧
    f0 q + theta4 q * rrG q = 2 * phi0 (-(q ^ 2)) ∧
    f1 q - theta4 q * rrH q = -2 * q⁻¹ * phi1 (-(q ^ 2)) ∧
    f0 q - theta4 q * rrG q = 2 * q * psiTheta (q ^ 2) * rrH (q ^ 4) - 2 * (F0 (q ^ 2) - 1) ∧
    f1 q + theta4 q * rrH q = 2 * psiTheta (q ^ 2) * rrG (q ^ 4) - 2 * q * F1 (q ^ 2) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨_, hE0, hO0, hE1, hO1, hW4, hW1⟩ := psi_reduction hq0 hq1
  refine ⟨hW1, hW4, ?_, ?_, ?_, ?_⟩
  · -- (W2): ε = 0, σ = 1
    have h := (f_plus_minus_theta hq0 hq1 1).1
    rw [one_mul, tsum_nat_even_odd (summable_f_plus_minus_rhs hq1 0 1)] at h
    have hodd : (∑' m : ℕ, (1 + 1 * (-1 : ℂ) ^ (2 * m + 1)) * q ^ (2 * m + 1) *
        qPochhammerInf (q ^ (2 * m + 1 + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1 + 1))) (q ^ 2)) = 0 := by
      rw [tsum_congr (g := fun _ ↦ 0) fun m ↦ by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring,
        tsum_zero]
    rw [hodd, add_zero] at h
    have heven : (∑' m : ℕ, (1 + 1 * (-1 : ℂ) ^ (2 * m)) * q ^ (2 * m) *
        qPochhammerInf (q ^ (2 * m + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1))) (q ^ 2)) =
        2 * ∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) *
          qPochhammerInf (q ^ (4 * m + 2)) (q ^ 4) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_mul, neg_one_sq, one_pow, mul_assoc (_ * _), f_plus_minus_theta_summand_0 hq1 (2 * m),
        show 2 * (2 * m) + 2 = 4 * m + 2 by omega]
      ring
    rw [heven] at h
    have hW25 := watson_W25_aux hq1 0
    simp only [mul_zero, zero_mul, add_zero] at hW25
    rw [h, hW25]; unfold phi0
    refine congrArg (2 * ·) (tsum_congr fun n ↦ ?_)
    rw [neg_pow (q ^ 2), neg_one_pow_sq, neg_neg, show (-(q ^ 2)) ^ 2 = q ^ 4 by ring, ← pow_mul]
  · -- (W5): ε = 1, σ = -1
    have h := (f_plus_minus_theta hq0 hq1 (-1)).2
    rw [tsum_nat_even_odd (summable_f_plus_minus_rhs hq1 1 (-1))] at h
    have heven : (∑' m : ℕ, (1 + (-1 : ℂ) * (-1 : ℂ) ^ (2 * m)) * q ^ (2 * m) *
        qPochhammerInf (q ^ (2 * m + 1)) q * qPochhammerInf (-(q ^ (2 * m + 2))) (q ^ 2)) = 0 := by
      rw [tsum_congr (g := fun _ ↦ 0) fun m ↦ by rw [pow_mul, neg_one_sq, one_pow]; ring, tsum_zero]
    rw [heven, zero_add] at h
    have hodd : (∑' m : ℕ, (1 + (-1 : ℂ) * (-1 : ℂ) ^ (2 * m + 1)) * q ^ (2 * m + 1) *
        qPochhammerInf (q ^ (2 * m + 1 + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1 + 2))) (q ^ 2)) =
        2 * q * ∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) *
          qPochhammerInf (q ^ (4 * m + 6)) (q ^ 4) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_succ (-1 : ℂ), pow_mul, neg_one_sq, one_pow, mul_assoc (_ * _),
        f_plus_minus_theta_summand_1 hq1 (2 * m + 1),
        show 2 * (2 * m + 1) + 4 = 4 * m + 6 by omega, pow_succ q]
      ring
    rw [hodd] at h
    have hW25 := watson_W25_aux hq1 1
    simp only [mul_one, show ∀ m : ℕ, 4 * m + 2 + 4 = 4 * m + 6 by omega] at hW25
    have hphi1 : phi1 (-(q ^ 2)) =
        -(q ^ 2) * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 4 * n) *
          qPochhammer (q ^ 2) (q ^ 4) n := by
      unfold phi1
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [neg_pow (q ^ 2), neg_one_pow_sq, pow_succ (-1 : ℂ), neg_neg,
        show (-(q ^ 2)) ^ 2 = q ^ 4 by ring, ← pow_mul,
        show 2 * (n + 1) ^ 2 = 2 + (2 * n ^ 2 + 4 * n) by ring, pow_add]
      ring
    rw [show f1 q - theta4 q * rrH q = f1 q + -1 * theta4 q * rrH q by ring, h, hW25, hphi1]
    have halg : ∀ s : ℂ, 2 * q * s = -2 * q⁻¹ * (-(q ^ 2) * s) := fun s ↦ by field_simp [hqne]
    exact halg _
  · -- (W3): ε = 0, σ = -1
    have h := (f_plus_minus_theta hq0 hq1 (-1)).1
    rw [tsum_nat_even_odd (summable_f_plus_minus_rhs hq1 0 (-1))] at h
    have heven : (∑' m : ℕ, (1 + (-1 : ℂ) * (-1 : ℂ) ^ (2 * m)) * q ^ (2 * m) *
        qPochhammerInf (q ^ (2 * m + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1))) (q ^ 2)) = 0 := by
      rw [tsum_congr (g := fun _ ↦ 0) fun m ↦ by rw [pow_mul, neg_one_sq, one_pow]; ring, tsum_zero]
    rw [heven, zero_add] at h
    have hodd : (∑' m : ℕ, (1 + (-1 : ℂ) * (-1 : ℂ) ^ (2 * m + 1)) * q ^ (2 * m + 1) *
        qPochhammerInf (q ^ (2 * m + 1 + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1 + 1))) (q ^ 2)) =
        2 * q * ∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 3)) (q ^ 2) *
          qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_succ (-1 : ℂ), pow_mul, neg_one_sq, one_pow, mul_assoc (_ * _),
        f_plus_minus_theta_summand_0 hq1 (2 * m + 1),
        show 2 * m + 1 + 2 = 2 * m + 3 by omega, show 2 * (2 * m + 1) + 2 = 4 * m + 4 by omega,
        pow_succ q]
      ring
    rw [hodd] at h
    have hW36 := watson_W36_aux hq0 hq1 1
    simp only [mul_one, show ∀ m : ℕ, 2 * m + 1 + 2 = 2 * m + 3 by omega] at hW36
    rw [show f0 q - theta4 q * rrG q = f0 q + -1 * theta4 q * rrG q by ring, h, hW36, hE1, hO1]
    have halg : ∀ a b : ℂ, 2 * q * (a - q⁻¹ * b) = 2 * q * a - 2 * b :=
      fun a b ↦ by field_simp [hqne]
    simpa only [mul_assoc] using halg (psiTheta (q ^ 2) * rrH (q ^ 4)) (F0 (q ^ 2) - 1)
  · -- (W6): ε = 1, σ = 1
    have h := (f_plus_minus_theta hq0 hq1 1).2
    rw [one_mul, tsum_nat_even_odd (summable_f_plus_minus_rhs hq1 1 1)] at h
    have hodd : (∑' m : ℕ, (1 + 1 * (-1 : ℂ) ^ (2 * m + 1)) * q ^ (2 * m + 1) *
        qPochhammerInf (q ^ (2 * m + 1 + 1)) q * qPochhammerInf (-(q ^ (2 * m + 1 + 2))) (q ^ 2)) = 0 := by
      rw [tsum_congr (g := fun _ ↦ 0) fun m ↦ by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring,
        tsum_zero]
    rw [hodd, add_zero] at h
    have heven : (∑' m : ℕ, (1 + 1 * (-1 : ℂ) ^ (2 * m)) * q ^ (2 * m) *
        qPochhammerInf (q ^ (2 * m + 1)) q * qPochhammerInf (-(q ^ (2 * m + 2))) (q ^ 2)) =
        2 * ∑' m : ℕ, q ^ (2 * m) * qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) *
          qPochhammerInf (q ^ (4 * m + 4)) (q ^ 4) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_mul, neg_one_sq, one_pow, mul_assoc (_ * _), f_plus_minus_theta_summand_1 hq1 (2 * m),
        show 2 * (2 * m) + 4 = 4 * m + 4 by omega]
      ring
    rw [heven] at h
    have hW36 := watson_W36_aux hq0 hq1 0
    simp only [mul_zero, add_zero] at hW36
    rw [h, hW36, hE0, hO0]; ring

/-! ### Row 10.8.8: Watson corollaries (`p9:cor:C23`) -/

/-- **Corollary 10.8.8** (`p9:cor:C23`). Consequences of Watson's six formulas:
`ψ₀(-q) + φ₀(-q²) = ϑ₄(q) G(q)` and `ψ₁(-q) + q⁻¹ φ₁(-q²) = ϑ₄(q) H(q)`. -/
theorem watson_corollaries {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    psi0 (-q) + phi0 (-(q ^ 2)) = theta4 q * rrG q ∧
    psi1 (-q) + q⁻¹ * phi1 (-(q ^ 2)) = theta4 q * rrH q := by
  have hnq0 : 0 < ‖-q‖ := by rwa [norm_neg]
  have hnq1 : ‖-q‖ < 1 := by rwa [norm_neg]
  obtain ⟨hW1n, hW4n, _, _, _, _⟩ := watson_six hnq0 hnq1
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring] at hW1n hW4n
  obtain ⟨_, _, hW2, hW5, hW3, hW6⟩ := watson_six hq0 hq1
  constructor
  · linear_combination hW1n + (1 / 2 : ℂ) * (hW3 - hW2)
  · linear_combination hW4n + (1 / 2 : ℂ) * (hW5 - hW6)

end MockTheta.MockThetaConjectures.Hickerson
