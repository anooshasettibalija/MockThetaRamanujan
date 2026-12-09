import Mathlib
import MockTheta.Kernel.SqrtUHP
import MockTheta.LerchSums.All
import MockTheta.ThirdOrder.Defs

/-!
# The unary theta vector `𝐠`

Chapter 3 of the TeX: The Third Order Mock Theta Functions.
TeX sections: §3.5 The unary theta vector and its transformations.

The weight-`3/2` unary theta vector `𝐠 = (G₀, G₁, G₂)ᵀ` (Zwegers (3.9)), its identification with
`LerchSums`'s `g_{a,b}` via the functions `Θ_{a,b}`, level lowering `g_{c,d}(w/3)`, the elementary `Θ_{a,b}`
symmetries, and the `T`- and `S`-laws of `𝐠` (Zwegers (3.10), (3.11)), with decay and holomorphy.

## Main declarations
* `MockTheta.ThirdOrder.thirdOrderTheta` — Definition `p2:def:Gtheta`.
* `MockTheta.ThirdOrder.Theta`, `MockTheta.ThirdOrder.thirdOrderTheta_eq_unaryTheta` — Lemma `p2:lem:ident`.
* `MockTheta.ThirdOrder.unaryTheta_div_three` — Lemma `p2:lem:levellower`.
* `MockTheta.ThirdOrder.Theta_symmetries` — Lemma `p2:lem:thetasym`.
* `MockTheta.ThirdOrder.thirdOrderThetaT`, `MockTheta.ThirdOrder.thirdOrderS` — the `T`- and `S`-matrices.
* `MockTheta.ThirdOrder.thirdOrderTheta_transform` — Proposition `p2:prop:gmod`.
* `MockTheta.ThirdOrder.thirdOrderTheta_differentiableOn` — holomorphy of the components on `ℍ`.

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `3.5.1`, `3.5.2`, `3.5.3`,
`3.5.4`, `3.5.5`.
-/

namespace MockTheta.ThirdOrder

open Complex Real Set Matrix
open MockTheta.LerchSums (unaryTheta sqrtBranch)

/-! ### Row 3.5.1: The theta vector (`p2:def:Gtheta`) -/

/-- **Definition 3.5.1** (`p2:def:Gtheta`, Zwegers (3.9)). For `z ∈ ℍ`,
`G₀(z) = ∑_{n ∈ ℤ} (-1)^n (n + 1/3) e^{3πi(n+1/3)² z}`,
`G₁(z) = -∑_{n ∈ ℤ} (n + 1/6) e^{3πi(n+1/6)² z}`,
`G₂(z) = ∑_{n ∈ ℤ} (n + 1/3) e^{3πi(n+1/3)² z}`, and `𝐠 = (G₀, G₁, G₂)ᵀ`. -/
noncomputable def thirdOrderTheta (z : ℂ) : Fin 3 → ℂ :=
  ![∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z),
    -∑' n : ℤ, ((n : ℂ) + 1 / 6) * cexp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z),
    ∑' n : ℤ, ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)]

/-! ### Row 3.5.2: Identification with `LerchSums`'s `g_{a,b}` (`p2:lem:ident`) -/

/-- `Θ_{a,b}(z) = g_{a,b}(3z) = ∑_{ν ∈ a + ℤ} ν e^{3πiν²z + 2πiνb}` (`p2:lem:ident`). -/
noncomputable def Theta (a b : ℝ) (z : ℂ) : ℂ :=
  unaryTheta a b (3 * z)

private lemma cexp_pi_int (n : ℤ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show π * I * (n : ℂ) = n * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Lemma 3.5.2** (`p2:lem:ident`). For `z ∈ ℍ`:
`G₀ = e^{-πi/3} Θ_{1/3,1/2}`, `G₁ = -Θ_{1/6,0}`, `G₂ = Θ_{1/3,0}`. -/
theorem thirdOrderTheta_eq_unaryTheta {z : ℂ} (hz : 0 < z.im) :
    thirdOrderTheta z 0 = cexp (-π * I / 3) * Theta (1 / 3) (1 / 2) z ∧
    thirdOrderTheta z 1 = -Theta (1 / 6) 0 z ∧
    thirdOrderTheta z 2 = Theta (1 / 3) 0 z := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [thirdOrderTheta, Theta, unaryTheta, LerchSums.unaryThetaTerm, Matrix.cons_val_zero]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← cexp_pi_int]
    push_cast
    rw [mul_comm (cexp _) _, mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  · simp only [thirdOrderTheta, Theta, unaryTheta, LerchSums.unaryThetaTerm, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    congr 1
    refine tsum_congr fun n ↦ ?_
    push_cast
    congr 2
    ring
  · simp only [thirdOrderTheta, Theta, unaryTheta, LerchSums.unaryThetaTerm]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine tsum_congr fun n ↦ ?_
    push_cast
    congr 2
    ring

/-! ### Row 3.5.3: Level-lowering (`p2:lem:levellower`) -/

/-- `(r, m) ↦ 3m + r` as an equivalence `Fin 3 × ℤ ≃ ℤ`. -/
private def mod3Equiv : Fin 3 × ℤ ≃ ℤ where
  toFun p := 3 * p.2 + p.1
  invFun n := (⟨(n % 3).toNat, by omega⟩, n / 3)
  left_inv p := by
    obtain ⟨⟨r, hr⟩, m⟩ := p
    ext
    · simp only; omega
    · simp only; omega
  right_inv n := by simp only; omega

/-- **Lemma 3.5.3** (`p2:lem:levellower`). For all `c, d ∈ ℝ` and `w ∈ ℍ`,
`g_{c,d}(w/3) = 3 ∑_{r=0}^{2} Θ_{(c+r)/3, 3d}(w) = 3 ∑_{r=0}^{2} g_{(c+r)/3, 3d}(3w)`. -/
theorem unaryTheta_div_three (c d : ℝ) {w : ℂ} (hw : 0 < w.im) :
    unaryTheta c d (w / 3) = 3 * ∑ r ∈ Finset.range 3, Theta ((c + r) / 3) (3 * d) w ∧
    unaryTheta c d (w / 3) = 3 * ∑ r ∈ Finset.range 3, unaryTheta ((c + r) / 3) (3 * d) (3 * w) := by
  have hw3 : 0 < (w / 3).im := by simp; linarith
  have key : unaryTheta c d (w / 3) =
      3 * ∑ r ∈ Finset.range 3, unaryTheta ((c + r) / 3) (3 * d) (3 * w) := by
    have hs := LerchSums.unaryTheta_summable c d hw3
    have hs' : Summable (fun p : Fin 3 × ℤ ↦ LerchSums.unaryThetaTerm c d (mod3Equiv p) (w / 3)) :=
      (mod3Equiv.summable_iff.2 hs.of_norm)
    unfold unaryTheta
    rw [← mod3Equiv.tsum_eq, hs'.tsum_prod' (fun r ↦ ?_), tsum_fintype,
      ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ∑' m : ℤ,
        LerchSums.unaryThetaTerm ((c + r) / 3) (3 * d) m (3 * w)), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      simp only [mod3Equiv, Equiv.coe_fn_mk, LerchSums.unaryThetaTerm]
      have e : (((3 * m + (r : ℕ) : ℤ) : ℝ) + c) = 3 * ((m : ℝ) + (c + (r : ℕ)) / 3) := by
        push_cast; ring
      rw [e]
      push_cast
      rw [show (π : ℂ) * I * (3 * ((m : ℂ) + (c + (r : ℕ)) / 3)) ^ 2 * (w / 3) +
            2 * π * I * (3 * ((m : ℂ) + (c + (r : ℕ)) / 3)) * d =
          π * I * ((m : ℂ) + (c + (r : ℕ)) / 3) ^ 2 * (3 * w) +
            2 * π * I * ((m : ℂ) + (c + (r : ℕ)) / 3) * (3 * d) by ring]
      ring
    · exact (hs'.comp_injective (Prod.mk_right_injective r))
  exact ⟨key, key⟩

/-! ### Row 3.5.4: Elementary `Θ` symmetries (`p2:lem:thetasym`) -/

/-- **Lemma 3.5.4** (`p2:lem:thetasym`). For all `z ∈ ℍ`:
(1) `Θ_{a,b+1} = e^{2πia} Θ_{a,b}` and `Θ_{a+1,b} = Θ_{a,b}`;
(2) `Θ_{-a,-b} = -Θ_{a,b}`;
(3) `Θ_{0,0} = 0`, `Θ_{1/2,0} = 0`, `Θ_{0,-1/2} = 0`;
(4) `Θ_{2/3,0} = -Θ_{1/3,0} = -G₂` and `Θ_{5/6,0} = -Θ_{1/6,0} = G₁`;
(5) `Θ_{1/3,-1/2} = e^{-πi/3} G₀` and `Θ_{2/3,-1/2} = -e^{πi/3} G₀`. -/
theorem Theta_symmetries {z : ℂ} (hz : 0 < z.im) :
    (∀ a b : ℝ, Theta a (b + 1) z = cexp (2 * π * I * a) * Theta a b z ∧
      Theta (a + 1) b z = Theta a b z) ∧
    (∀ a b : ℝ, Theta (-a) (-b) z = -Theta a b z) ∧
    (Theta 0 0 z = 0 ∧ Theta (1 / 2) 0 z = 0 ∧ Theta 0 (-1 / 2) z = 0) ∧
    (Theta (2 / 3) 0 z = -Theta (1 / 3) 0 z ∧ -Theta (1 / 3) 0 z = -thirdOrderTheta z 2 ∧
      Theta (5 / 6) 0 z = -Theta (1 / 6) 0 z ∧ -Theta (1 / 6) 0 z = thirdOrderTheta z 1) ∧
    (Theta (1 / 3) (-1 / 2) z = cexp (-π * I / 3) * thirdOrderTheta z 0 ∧
      Theta (2 / 3) (-1 / 2) z = -cexp (π * I / 3) * thirdOrderTheta z 0) := by
  have h3 : 0 < (3 * z).im := by simp; linarith
  have hR : ∀ a b : ℝ, Theta a (b + 1) z = cexp (2 * π * I * a) * Theta a b z :=
    fun a b ↦ LerchSums.unaryTheta_add_one_right a b h3
  have hL : ∀ a b : ℝ, Theta (a + 1) b z = Theta a b z :=
    fun a b ↦ LerchSums.unaryTheta_add_one_left a b h3
  have hN : ∀ a b : ℝ, Theta (-a) (-b) z = -Theta a b z :=
    fun a b ↦ LerchSums.unaryTheta_neg_neg a b h3
  obtain ⟨hG0, hG1, hG2⟩ := thirdOrderTheta_eq_unaryTheta hz
  have hneg_eq : ∀ a : ℝ, Theta (-a + 1) 0 z = -Theta a 0 z := by
    intro a; rw [hL]; simpa using hN a 0
  refine ⟨fun a b ↦ ⟨hR a b, hL a b⟩, hN, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := hN 0 0; simp only [neg_zero] at this
    linear_combination this / 2
  · have := hneg_eq (1 / 2)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    linear_combination this / 2
  · have h1 := hR 0 (-1 / 2)
    have h2 := hN 0 (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, neg_zero] at h2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1
    linear_combination (h2 - h1) / 2
  · have := hneg_eq (1 / 3); rwa [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num] at this
  · rw [hG2]
  · have := hneg_eq (1 / 6); rwa [show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at this
  · rw [hG1]
  · have h1 := hR (1 / 3) (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
    rw [hG0, h1, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have : -↑π * I / 3 + -↑π * I / 3 + 2 * ↑π * I * ((1 / 3 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  · have h1 := hR (1 / 3) (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
    have h2 := hneg_eq (1 / 3)
    have h3' : Theta (2 / 3) (-1 / 2) z = -Theta (1 / 3) (1 / 2) z := by
      rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, hL]
      have := hN (1 / 3) (1 / 2)
      rwa [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at this
    rw [h3', hG0, ← mul_assoc, neg_mul, ← Complex.exp_add,
      show π * I / 3 + -↑π * I / 3 = 0 by ring, Complex.exp_zero]
    ring

/-! ### Row 3.5.5: Transformation of the theta vector (`p2:prop:gmod`) -/

/-- The `T`-matrix of `𝐠` (`p2:eq:gT`): `[[0, 0, ζ₆], [0, ζ₂₄, 0], [ζ₆, 0, 0]]`. -/
noncomputable def thirdOrderThetaT : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, zeta 6; 0, zeta 24, 0; zeta 6, 0, 0]

/-- The `S`-matrix `[[0, 1, 0], [1, 0, 0], [0, 0, -1]]` shared by the `S`-laws of `𝐠`, `𝐅`, `𝐆`
(`p2:eq:gS`, `p2:eq:FS`, `p2:lem:Gmod`). -/
def thirdOrderS : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, -1]

private lemma Theta_add_one_z (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Theta a b (z + 1) = cexp (-π * I * a * (a + 1)) ^ 3 * Theta a (b + 3 * a + 3 / 2) z := by
  have h0 : 0 < (3 * z).im := by simp; linarith
  have h1 : 0 < (3 * z + 1).im := by simp; linarith
  have h2 : 0 < (3 * z + 1 + 1).im := by simp; linarith
  unfold Theta
  rw [show 3 * (z + 1) = 3 * z + 1 + 1 + 1 by ring, LerchSums.unaryTheta_tau_add_one a b h2,
    LerchSums.unaryTheta_tau_add_one _ _ h1, LerchSums.unaryTheta_tau_add_one _ _ h0]
  rw [show a + (a + (a + b + 1 / 2) + 1 / 2) + 1 / 2 = b + 3 * a + 3 / 2 by ring]
  ring

private lemma Theta_b_add_nat (a b : ℝ) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    Theta a (b + k) z = cexp (2 * π * I * a) ^ k * Theta a b z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show b + ((k + 1 : ℕ) : ℝ) = (b + k) + 1 by push_cast; ring,
      ((Theta_symmetries hz).1 a (b + k)).1, ih, pow_succ]
    ring

/-- `T`-law of the theta vector. -/
private lemma thirdOrderTheta_T {z : ℂ} (hz : 0 < z.im) :
    thirdOrderTheta (z + 1) = thirdOrderThetaT *ᵥ thirdOrderTheta z := by
  have hz1 : 0 < (z + 1).im := by simp; linarith
  obtain ⟨g0, g1, g2⟩ := thirdOrderTheta_eq_unaryTheta hz
  obtain ⟨g0', g1', g2'⟩ := thirdOrderTheta_eq_unaryTheta hz1
  funext j
  fin_cases j
  · -- `G₀(z+1) = ζ₆ G₂(z)`
    simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, thirdOrderThetaT, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    rw [g0', g2, Theta_add_one_z _ _ hz,
      show (1 / 2 : ℝ) + 3 * (1 / 3) + 3 / 2 = 0 + ((3 : ℕ) : ℝ) by norm_num,
      Theta_b_add_nat _ _ hz, zeta]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2; push_cast; ring_nf
  · -- `G₁(z+1) = ζ₂₄ G₁(z)`
    simp only [Fin.mk_one, Fin.isValue, thirdOrderThetaT, mulVec, dotProduct, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one, head_cons, tail_cons, zero_mul, zero_add, add_zero]
    rw [g1', g1, Theta_add_one_z _ _ hz,
      show (0 : ℝ) + 3 * (1 / 6) + 3 / 2 = 0 + ((2 : ℕ) : ℝ) by norm_num,
      Theta_b_add_nat _ _ hz, zeta]
    rw [← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have : cexp (((3 : ℕ) : ℂ) * (-↑π * I * ((1 / 6 : ℝ) : ℂ) * (((1 / 6 : ℝ) : ℂ) + 1)) +
        ((2 : ℕ) : ℂ) * (2 * ↑π * I * ((1 / 6 : ℝ) : ℂ))) = cexp (2 * π * I / ((24 : ℕ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [this]; ring
  · -- `G₂(z+1) = ζ₆ G₀(z)`
    simp only [Fin.reduceFinMk, Fin.isValue, thirdOrderThetaT, mulVec, dotProduct,
      Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
      empty_val', cons_val_fin_one, head_cons, tail_cons, zero_mul, add_zero]
    have hΘ : Theta (1 / 3) (1 / 2) z = cexp (π * I / 3) * thirdOrderTheta z 0 := by
      rw [g0, ← mul_assoc, ← Complex.exp_add, show π * I / 3 + -π * I / 3 = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [g2', Theta_add_one_z _ _ hz,
      show (0 : ℝ) + 3 * (1 / 3) + 3 / 2 = 1 / 2 + ((2 : ℕ) : ℝ) by norm_num,
      Theta_b_add_nat _ _ hz, hΘ, zeta]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring_nf
    simp [vecHead]
    ring

private lemma norm_unaryThetaTerm_eq (a b : ℝ) (n : ℤ) (w : ℂ) :
    ‖LerchSums.unaryThetaTerm a b n w‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) := by
  rw [LerchSums.unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sq, re_ofNat, im_ofNat]
  ring

/-- Decay of `Θ_{a,b}` at `i∞` at the rate `e^{-π Im z / 12}` when `(n + a)² ≥ 1/36`. -/
private lemma Theta_decay (a b : ℝ) (ha : ∀ n : ℤ, 1 / 36 ≤ ((n : ℝ) + a) ^ 2) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖Theta a b z‖ ≤ C * Real.exp (-π * z.im / 12) := by
  have hsum : Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3) := by
    have := LerchSums.unaryTheta_summable a 0 (τ := 3 * I) (by simp)
    refine this.congr fun n ↦ ?_
    rw [norm_unaryThetaTerm_eq]; simp
  refine ⟨Real.exp (π / 12) * ∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3),
    fun z hz ↦ ?_⟩
  have hw : 0 < (3 * z).im := by simp; linarith
  have hb : ∀ n : ℤ, ‖LerchSums.unaryThetaTerm a b n (3 * z)‖ ≤
      Real.exp (π / 12) * Real.exp (-π * z.im / 12) *
        (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3)) := by
    intro n
    rw [norm_unaryThetaTerm_eq]
    have him : (3 * z).im = 3 * z.im := by simp
    rw [him]
    have hν := ha n
    have : Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * z.im)) ≤
        Real.exp (π / 12) * Real.exp (-π * z.im / 12) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hν (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ z.im - 1))
      nlinarith
    calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * z.im))
        ≤ |(n : ℝ) + a| * (Real.exp (π / 12) * Real.exp (-π * z.im / 12) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3)) := by gcongr
      _ = _ := by ring
  calc ‖Theta a b z‖ ≤ ∑' n : ℤ, ‖LerchSums.unaryThetaTerm a b n (3 * z)‖ :=
        norm_tsum_le_tsum_norm (LerchSums.unaryTheta_summable a b hw)
    _ ≤ ∑' n : ℤ, Real.exp (π / 12) * Real.exp (-π * z.im / 12) *
          (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * 3)) :=
        (LerchSums.unaryTheta_summable a b hw).tsum_le_tsum hb (hsum.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- Cusp bound for `Θ_{a,b}` at rationals, from `p1:lem:g-cusp` at `3ξ`. -/
private lemma Theta_cusp (a b : ℝ) (ξ : ℚ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ Ioc (0 : ℝ) (1 / 3),
      ‖Theta a b ((ξ : ℂ) + v * I)‖ ≤ C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v) := by
  obtain ⟨C, c, hC, hc, hb⟩ := LerchSums.unaryTheta_cusp_bound a b (3 * ξ)
  refine ⟨C * (3 : ℝ) ^ (-(3 / 2 : ℝ)), c / 3, by positivity, by positivity, fun v hv ↦ ?_⟩
  have hv3 : 3 * v ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h := hb (3 * v) hv3
  have he : (((3 * ξ : ℚ) : ℂ) + ((3 * v : ℝ) : ℂ) * I) = 3 * ((ξ : ℂ) + v * I) := by
    push_cast; ring
  rw [he] at h
  unfold Theta
  calc ‖unaryTheta a b (3 * ((ξ : ℂ) + v * I))‖
      ≤ C * (3 * v) ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (3 * v)) := h
    _ = C * (3 : ℝ) ^ (-(3 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / 3) / v) := by
      rw [Real.mul_rpow (by norm_num) hv.1.le,
        show -c / (3 * v) = -(c / 3) / v by field_simp]
      ring

private lemma sq_ge_of_frac (a : ℝ) (ha0 : 1 / 6 ≤ a) (ha1 : a ≤ 1 / 2) (n : ℤ) :
    1 / 36 ≤ ((n : ℝ) + a) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

private lemma sqrtBranch_div_three {z : ℂ} (hz : 0 < z.im) :
    sqrtBranch (-I * (z / 3)) = sqrtBranch (-I * z) / (Real.sqrt 3 : ℂ) := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h30 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h3; norm_num at h3
  apply LerchSums.sqrtBranch_eq_of_sq
  · have hre : 0 < (sqrtBranch (-I * z)).re := by
      rw [LerchSums.sqrtBranch, Complex.sqrt, cpow_inv_two_re]
      apply Real.sqrt_pos.mpr
      have h1 : (-I * z).re = z.im := by simp
      have h2 : 0 ≤ ‖-I * z‖ := norm_nonneg _
      rw [h1]; linarith
    have : (sqrtBranch (-I * z) / ((Real.sqrt 3 : ℝ) : ℂ)).re =
        (sqrtBranch (-I * z)).re / Real.sqrt 3 := by
      rw [div_ofReal_re]
    rw [this]; exact div_pos hre (Real.sqrt_pos.2 (by norm_num))
  · rw [div_pow, LerchSums.sqrtBranch_sq, h3]; ring

/-- `Θ_{a,b}(-1/z)` through `g(-1/τ)` and level lowering. -/
private lemma Theta_S (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Theta a b (-1 / z) = I * cexp (2 * π * I * a * b) *
      ((-I * z) * sqrtBranch (-I * z) / (3 * Real.sqrt 3)) *
        (3 * ∑ r ∈ Finset.range 3, Theta ((b + r) / 3) (3 * -a) z) := by
  have hz3 : 0 < (z / 3).im := by simp; linarith
  unfold Theta
  rw [show 3 * (-1 / z) = -1 / (z / 3) by field_simp, LerchSums.unaryTheta_S a b hz3,
    (unaryTheta_div_three b (-a) hz).2, sqrtBranch_div_three hz]
  ring

private lemma Theta_b_neg_one (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Theta a (-1) z = (cexp (2 * π * I * a))⁻¹ * Theta a 0 z := by
  have h := ((Theta_symmetries hz).1 a (-1)).1
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- `S`-law of the theta vector. -/
private lemma thirdOrderTheta_S {z : ℂ} (hz : 0 < z.im) :
    thirdOrderTheta (-1 / z) = (-((-I * z) * sqrtBranch (-I * z))) •
      (thirdOrderS *ᵥ thirdOrderTheta z) := by
  have hzS : 0 < (-1 / z).im := by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.2 hz0)
  obtain ⟨g0, g1, g2⟩ := thirdOrderTheta_eq_unaryTheta hz
  obtain ⟨g0', g1', g2'⟩ := thirdOrderTheta_eq_unaryTheta hzS
  obtain ⟨-, -, ⟨t00, th0, t0h⟩, ⟨t23, -, t56, -⟩, t13, t23h⟩ := Theta_symmetries hz
  set P := (-I * z) * sqrtBranch (-I * z) with hP
  set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = 3 := by rw [hs, ← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
  -- `e^{πi/3} = 1/2 + (√3/2) i`
  set E := cexp (π * I / 3) with hE
  have hEv : E = 1 / 2 + s / 2 * I := by
    rw [hE, show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three, hs]
    push_cast; ring
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEk : ∀ (k : ℕ) (x : ℝ), (x : ℂ) = k / 6 → cexp (2 * π * I * x) = E ^ k := by
    intro k x hx
    rw [hE, ← Complex.exp_nat_mul, hx]; congr 1; ring
  -- scalar facts: `E⁶ = 1`, `i(E⁻¹ - E) = √3`
  have hE6 : E ^ 6 = 1 := by
    rw [hE, ← Complex.exp_nat_mul, show ((6 : ℕ) : ℂ) * (π * I / 3) = 2 * π * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hEinv : E⁻¹ = 1 / 2 - s / 2 * I := by
    apply inv_eq_of_mul_eq_one_right
    rw [hEv]; linear_combination (1 / 4) * hs2 - (s ^ 2 / 4) * I_sq
  have hsE : I * (E⁻¹ - E) = s := by
    rw [hEinv, hEv]; linear_combination (-s) * I_sq
  have hE5 : (E ^ 5)⁻¹ = E := by
    apply inv_eq_of_mul_eq_one_right; rw [← pow_succ, hE6]
  have hE2 : (E ^ 2)⁻¹ = E ^ 4 := by
    apply inv_eq_of_mul_eq_one_right; rw [← pow_add, hE6]
  have hE4 : (E ^ 4)⁻¹ = E ^ 2 := by
    apply inv_eq_of_mul_eq_one_right; rw [← pow_add, hE6]
  have hE3 : E ^ 3 = -1 := by
    rw [hE, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (π * I / 3) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hEm : cexp (-π * I / 3) = E⁻¹ := by rw [hE, ← Complex.exp_neg]; ring_nf
  funext j
  fin_cases j
  · -- `G₀(-1/z) = -P G₁(z)`
    simp only [Fin.zero_eta, Fin.isValue, thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one, head_cons, tail_cons, Pi.smul_apply, smul_eq_mul]
    rw [g0', Theta_S _ _ hz, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show ((1 / 2 : ℝ) + ((0 : ℕ) : ℝ)) / 3 = 1 / 6 by norm_num,
      show ((1 / 2 : ℝ) + ((1 : ℕ) : ℝ)) / 3 = 1 / 2 by norm_num,
      show ((1 / 2 : ℝ) + ((2 : ℕ) : ℝ)) / 3 = 5 / 6 by norm_num,
      show (3 : ℝ) * -(1 / 3) = -1 by norm_num,
      Theta_b_neg_one _ hz, Theta_b_neg_one _ hz, Theta_b_neg_one _ hz, th0, t56,
      hEk 1 (1 / 6) (by push_cast; ring), hEk 5 (5 / 6) (by push_cast; ring),
      show (2 : ℂ) * π * I * ((1 / 3 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 2 * π * I * ((1 / 6 : ℝ) : ℂ) by
        push_cast; ring, hEk 1 (1 / 6) (by push_cast; ring), g1, hEm, hE5, pow_one]
    have hc : E⁻¹ * (I * E) / s * (E⁻¹ - E) = 1 := by
      rw [show E⁻¹ * (I * E) / s * (E⁻¹ - E) = (E⁻¹ * E) * (I * (E⁻¹ - E)) / s by ring,
        inv_mul_cancel₀ hE0, hsE, one_mul, div_self hs0]
    linear_combination (P * Theta (1 / 6) 0 z) * hc
  · -- `G₁(-1/z) = -P G₀(z)`
    simp only [Fin.mk_one, Fin.isValue, thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one, head_cons, tail_cons, Pi.smul_apply, smul_eq_mul]
    rw [g1', Theta_S _ _ hz, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 3 = 0 by norm_num,
      show ((0 : ℝ) + ((1 : ℕ) : ℝ)) / 3 = 1 / 3 by norm_num,
      show ((0 : ℝ) + ((2 : ℕ) : ℝ)) / 3 = 2 / 3 by norm_num,
      show (3 : ℝ) * -(1 / 6) = -1 / 2 by norm_num, t0h, t13, t23h, hEm]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hc : I / s * (E⁻¹ - E) = 1 := by
      rw [show I / s * (E⁻¹ - E) = (I * (E⁻¹ - E)) / s by ring, hsE, div_self hs0]
    linear_combination (-(P * thirdOrderTheta z 0)) * hc
  · -- `G₂(-1/z) = P G₂(z)`
    simp only [Fin.reduceFinMk, Fin.isValue, thirdOrderS, mulVec, dotProduct, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one, head_cons, tail_cons, Pi.smul_apply, smul_eq_mul]
    rw [g2', Theta_S _ _ hz, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 3 = 0 by norm_num,
      show ((0 : ℝ) + ((1 : ℕ) : ℝ)) / 3 = 1 / 3 by norm_num,
      show ((0 : ℝ) + ((2 : ℕ) : ℝ)) / 3 = 2 / 3 by norm_num,
      show (3 : ℝ) * -(1 / 3) = -1 by norm_num,
      Theta_b_neg_one _ hz, Theta_b_neg_one _ hz, Theta_b_neg_one _ hz, t00, t23, ← g2,
      hEk 2 (1 / 3) (by push_cast; ring), hEk 4 (2 / 3) (by push_cast; ring), hE2, hE4]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hE42 : E ^ 4 - E ^ 2 = E⁻¹ - E := by
      have : E ^ 4 = -E := by rw [show E ^ 4 = E ^ 3 * E by ring, hE3]; ring
      have h2 : E ^ 2 = -E⁻¹ := by
        rw [← hE4, show E ^ 4 = E ^ 3 * E by ring, hE3, neg_one_mul, inv_neg]
      rw [this, h2]; ring
    have hc : I / s * (E ^ 4 - E ^ 2) = 1 := by
      rw [hE42, show I / s * (E⁻¹ - E) = (I * (E⁻¹ - E)) / s by ring, hsE, div_self hs0]
    simp only [vecHead]
    linear_combination (P * thirdOrderTheta z 2) * hc

/-- **Proposition 3.5.5** (`p2:prop:gmod`, Zwegers (3.10), (3.11)). For `z ∈ ℍ`,
`𝐠(z + 1) = [[0,0,ζ₆],[0,ζ₂₄,0],[ζ₆,0,0]] 𝐠(z)` and
`𝐠(-1/z) = -(-iz)^{3/2} [[0,1,0],[1,0,0],[0,0,-1]] 𝐠(z)` (principal branch,
`(-iz)^{3/2} = (-iz) √(-iz)`). Cusp behaviour: each `G_j(z) = O(e^{-π Im z / 12})` as `Im z → ∞`
(uniformly on `Im z ≥ 1`), and for every `ξ ∈ ℚ` there are `C, c > 0` with
`|G_j(ξ + iv)| ≤ C v^{-3/2} e^{-c/v}` for `0 < v ≤ 1/3`. -/
theorem thirdOrderTheta_transform :
    (∀ z : ℂ, 0 < z.im → thirdOrderTheta (z + 1) = thirdOrderThetaT *ᵥ thirdOrderTheta z) ∧
    (∀ z : ℂ, 0 < z.im → thirdOrderTheta (-1 / z) =
      (-((-I * z) * sqrtBranch (-I * z))) • (thirdOrderS *ᵥ thirdOrderTheta z)) ∧
    (∀ j : Fin 3, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
      ‖thirdOrderTheta z j‖ ≤ C * Real.exp (-π * z.im / 12)) ∧
    (∀ (j : Fin 3) (ξ : ℚ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ Ioc (0 : ℝ) (1 / 3),
      ‖thirdOrderTheta ((ξ : ℂ) + v * I) j‖ ≤ C * v ^ (-(3 / 2 : ℝ)) * Real.exp (-c / v)) := by
  have hn3 : ‖cexp (-π * I / 3)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  -- `‖G_j‖ = ‖Θ_{a_j, b_j}‖`
  have hG : ∀ (j : Fin 3), ∃ a b : ℝ, 1 / 6 ≤ a ∧ a ≤ 1 / 2 ∧
      ∀ z : ℂ, 0 < z.im → ‖thirdOrderTheta z j‖ = ‖Theta a b z‖ := by
    intro j
    fin_cases j
    · exact ⟨1 / 3, 1 / 2, by norm_num, by norm_num, fun z hz ↦ by
        show ‖thirdOrderTheta z 0‖ = _
        rw [(thirdOrderTheta_eq_unaryTheta hz).1, norm_mul, hn3, one_mul]⟩
    · exact ⟨1 / 6, 0, by norm_num, by norm_num, fun z hz ↦ by
        show ‖thirdOrderTheta z 1‖ = _
        rw [(thirdOrderTheta_eq_unaryTheta hz).2.1, norm_neg]⟩
    · exact ⟨1 / 3, 0, by norm_num, by norm_num, fun z hz ↦ by
        show ‖thirdOrderTheta z 2‖ = _
        rw [(thirdOrderTheta_eq_unaryTheta hz).2.2]⟩
  refine ⟨fun z hz ↦ thirdOrderTheta_T hz, fun z hz ↦ thirdOrderTheta_S hz, fun j ↦ ?_,
    fun j ξ ↦ ?_⟩
  · obtain ⟨a, b, ha0, ha1, hab⟩ := hG j
    obtain ⟨C, hC⟩ := Theta_decay a b (sq_ge_of_frac a ha0 ha1)
    exact ⟨C, fun z hz ↦ by rw [hab z (by linarith)]; exact hC z hz⟩
  · obtain ⟨a, b, -, -, hab⟩ := hG j
    obtain ⟨C, c, hC, hc, hb⟩ := Theta_cusp a b ξ
    refine ⟨C, c, hC, hc, fun v hv ↦ ?_⟩
    rw [hab _ (by simpa using hv.1)]
    exact hb v hv

/-! ### Helpers for the Eichler integral (rows 3.7.x, 3.8.x) -/

private lemma norm_unaryThetaTerm_eq' (a b : ℝ) (n : ℤ) (w : ℂ) :
    ‖LerchSums.unaryThetaTerm a b n w‖ = |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * w.im) := by
  rw [LerchSums.unaryThetaTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sq, re_ofNat, im_ofNat]
  ring

private lemma Theta_decay_from (a b : ℝ) (ha : ∀ n : ℤ, 1 / 36 ≤ ((n : ℝ) + a) ^ 2) {y0 : ℝ}
    (hy0 : 0 < y0) :
    ∃ C : ℝ, ∀ z : ℂ, y0 ≤ z.im → ‖Theta a b z‖ ≤ C * Real.exp (-π * z.im / 12) := by
  have hsum : Summable fun n : ℤ ↦ |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0)) := by
    have := LerchSums.unaryTheta_summable a 0 (τ := ((3 * y0 : ℝ) : ℂ) * I) (by simp; linarith)
    refine this.congr fun n ↦ ?_
    rw [norm_unaryThetaTerm_eq']; simp
  refine ⟨Real.exp (π * y0 / 12) *
    ∑' n : ℤ, |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0)), fun z hz ↦ ?_⟩
  have hw : 0 < (3 * z).im := by simp; linarith
  have hb : ∀ n : ℤ, ‖LerchSums.unaryThetaTerm a b n (3 * z)‖ ≤
      Real.exp (π * y0 / 12) * Real.exp (-π * z.im / 12) *
        (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0))) := by
    intro n
    rw [norm_unaryThetaTerm_eq', show (3 * z).im = 3 * z.im by simp]
    have hν := ha n
    have : Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * z.im)) ≤
        Real.exp (π * y0 / 12) * Real.exp (-π * z.im / 12) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0)) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hν
        (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ z.im - y0))
      nlinarith
    calc |(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * z.im))
        ≤ |(n : ℝ) + a| * (Real.exp (π * y0 / 12) * Real.exp (-π * z.im / 12) *
          Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0))) := by gcongr
      _ = _ := by ring
  calc ‖Theta a b z‖ ≤ ∑' n : ℤ, ‖LerchSums.unaryThetaTerm a b n (3 * z)‖ :=
        norm_tsum_le_tsum_norm (LerchSums.unaryTheta_summable a b hw)
    _ ≤ ∑' n : ℤ, Real.exp (π * y0 / 12) * Real.exp (-π * z.im / 12) *
          (|(n : ℝ) + a| * Real.exp (-π * ((n : ℝ) + a) ^ 2 * (3 * y0))) :=
        (LerchSums.unaryTheta_summable a b hw).tsum_le_tsum hb (hsum.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

private lemma sq_ge_of_frac' (a : ℝ) (ha0 : 1 / 6 ≤ a) (ha1 : a ≤ 1 / 2) (n : ℤ) :
    1 / 36 ≤ ((n : ℝ) + a) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

/-- Each component of `𝐠` is `c Θ_{a,b}` with `‖c‖ = 1`, `a ∈ {1/3, 1/6}`. -/
private lemma thirdOrderTheta_component (j : Fin 3) : ∃ (c : ℂ) (a b : ℝ), ‖c‖ = 1 ∧
    1 / 6 ≤ a ∧ a ≤ 1 / 2 ∧ ∀ z : ℂ, 0 < z.im → thirdOrderTheta z j = c * Theta a b z := by
  have hn3 : ‖cexp (-π * I / 3)‖ = 1 := by rw [Complex.norm_exp]; simp
  fin_cases j
  · exact ⟨_, 1 / 3, 1 / 2, hn3, by norm_num, by norm_num, fun z hz ↦
      (thirdOrderTheta_eq_unaryTheta hz).1⟩
  · exact ⟨-1, 1 / 6, 0, by simp, by norm_num, by norm_num, fun z hz ↦ by
      show thirdOrderTheta z 1 = _
      rw [(thirdOrderTheta_eq_unaryTheta hz).2.1]; ring⟩
  · exact ⟨1, 1 / 3, 0, by simp, by norm_num, by norm_num, fun z hz ↦ by
      show thirdOrderTheta z 2 = _
      rw [(thirdOrderTheta_eq_unaryTheta hz).2.2, one_mul]⟩

/-- Exponential decay of `G_j` above any height `y₀ > 0` (used for the Eichler integral). -/
theorem thirdOrderTheta_decay_from (j : Fin 3) {y0 : ℝ} (hy0 : 0 < y0) :
    ∃ C : ℝ, ∀ z : ℂ, y0 ≤ z.im → ‖thirdOrderTheta z j‖ ≤ C * Real.exp (-π * z.im / 12) := by
  obtain ⟨c, a, b, hc, ha0, ha1, h⟩ := thirdOrderTheta_component j
  obtain ⟨C, hC⟩ := Theta_decay_from a b (sq_ge_of_frac' a ha0 ha1) hy0
  exact ⟨C, fun z hz ↦ by rw [h z (by linarith), norm_mul, hc, one_mul]; exact hC z hz⟩

/-- Each `G_j` is continuous on `ℍ`. -/
theorem thirdOrderTheta_continuousOn (j : Fin 3) :
    ContinuousOn (fun z ↦ thirdOrderTheta z j) {z : ℂ | 0 < z.im} := by
  obtain ⟨c, a, b, -, -, -, h⟩ := thirdOrderTheta_component j
  have hc : ContinuousOn (fun z : ℂ ↦ c * Theta a b z) {z : ℂ | 0 < z.im} := by
    refine continuousOn_const.mul ?_
    unfold Theta
    exact (LerchSums.unaryTheta_differentiableOn a b).continuousOn.comp (by fun_prop)
      fun z hz ↦ by simp only [mem_setOf_eq] at hz ⊢; simp; linarith
  exact hc.congr fun z hz ↦ h z hz

/-- Each `G_j` is holomorphic on `ℍ`. -/
theorem thirdOrderTheta_differentiableOn (j : Fin 3) :
    DifferentiableOn ℂ (fun z ↦ thirdOrderTheta z j) {z : ℂ | 0 < z.im} := by
  obtain ⟨c, a, b, -, -, -, h⟩ := thirdOrderTheta_component j
  have hc : DifferentiableOn ℂ (fun z : ℂ ↦ c * Theta a b z) {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.const_mul ?_ c
    unfold Theta
    exact (LerchSums.unaryTheta_differentiableOn a b).comp (by fun_prop)
      fun z hz ↦ by simp only [mem_setOf_eq] at hz ⊢; simp; linarith
  exact hc.congr fun z hz ↦ h z hz

end MockTheta.ThirdOrder
