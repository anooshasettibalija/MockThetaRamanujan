import Mathlib
import MockTheta.Kernel.QPoch
import MockTheta.Kernel.FifthOrder
import MockTheta.BaileyChain.Hypergeom
import MockTheta.BaileyChain.FifthHecke

/-!
# Watson's χ-relations

Chapter 8 of the TeX: Bailey Pairs, Bailey's Lemma and the Bailey Chain.
TeX sections: §8.12 Watson's χ-relations.

Proves reflection of negative-index `q`-Pochhammer symbols (`p7:lem:refl`), bilateral identities
for `F₀` and `F₁` (`p7:prop:bilat`), the reduction of Watson's `χ`-relations to bilateral form
(`p7:cor:chired`), Euler's odd/distinct product identity (`p7:lem:eulerprod`), Ramanujan's dual
form of `χ₀` (`p7:lem:chidual`), the even and odd parts of Euler's series (`p7:lem:evenodd`), the
two closing evaluations (`p7:lem:closing`), and Watson's `χ`-relations themselves
(`p7:prop:chi`).

## Main declarations
* `MockTheta.BaileyChain.qPochhammerInt`, `qPochhammer_neg_index` — negative-index symbols.
* `MockTheta.BaileyChain.Fifth.bilateral_F0`, `bilateral_F1` — bilateral identities.
* `MockTheta.BaileyChain.Fifth.chi_iff_bilateral` — reduction to bilateral form.
* `MockTheta.BaileyChain.Fifth.euler_product_odd`, `chi0_dual` — Euler's product and the dual form.
* `MockTheta.BaileyChain.Fifth.evenPart_oddPart_eq`, `evenPart_oddPart_sq` — even and odd parts.
* `MockTheta.BaileyChain.Fifth.phi0_closing`, `phi1_closing` — closing evaluations.
* `MockTheta.FifthOrder.Fifth.chi0_rel`, `chi1_rel` — Watson's `χ`-relations (`p7:prop:chi`,
  restating `FifthOrder`'s `p5:prop:chi-relations`).

## Numbered statements
Closed rows of `docs/STATEMENTS.md` whose Lean names are declared in this file: `6.9.2`, `7.6.1`,
`8.12.1`, `8.12.2`, `8.12.3`, `8.12.4`, `8.12.6`, `8.12.7`, `8.12.8`, `8.12.9`.

The `FifthOrder` theorems `chi0_rel` and `chi1_rel` are declared in this file because their proofs
belong to this chapter.
-/

namespace MockTheta.BaileyChain

/-! ### Row 8.12.2: Reflection for negative-index `q`-Pochhammer (`p7:lem:refl`) -/

/-- Integer-indexed `q`-Pochhammer symbol: `(a; q)_n` for `n ≥ 0`, and
`(a; q)_{-n} := 1 / (a q^{-n}; q)_n` for `n ≥ 1` (`p7:lem:refl`). -/
noncomputable def qPochhammerInt (a q : ℂ) : ℤ → ℂ
  | Int.ofNat n => qPochhammer a q n
  | Int.negSucc m => 1 / qPochhammer (a * q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1)

/-- **Lemma 8.12.2** (`p7:lem:refl`). Reflection identity in base `q^2`:
`(q; q^2)_{-n} = (-1)^n q^{n^2} / (q; q^2)_n`, equivalently
`1 / (q; q^2)_{-n} = (-1)^n q^{-n^2} (q; q^2)_n`. -/
theorem qPochhammer_neg_index {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInt q (q ^ 2) (-(n : ℤ)) =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) / qPochhammer q (q ^ 2) n ∧
    1 / qPochhammerInt q (q ^ 2) (-(n : ℤ)) =
      (-1 : ℂ) ^ n * q ^ (-((n ^ 2 : ℕ) : ℤ)) * qPochhammer q (q ^ 2) n := by
  have hQne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hpoch_ne : ∀ k : ℕ, qPochhammer q (q ^ 2) k ≠ 0 := by
    intro k
    apply qPochhammer_ne_zero
    intro j _ hj
    have h1 : ‖q * (q ^ 2) ^ j‖ = 1 := by rw [hj, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_mul, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (2 * j + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero _)
    linarith
  have hprod : ∀ k : ℕ,
      qPochhammer (q * (q ^ 2) ^ (-(k : ℤ))) (q ^ 2) k =
        (-1 : ℂ) ^ k * q ^ (-((k ^ 2 : ℕ) : ℤ)) * qPochhammer q (q ^ 2) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [qPochhammer_succ_left, qPochhammer_succ_right]
      have harg : q * (q ^ 2) ^ (-((k + 1 : ℕ) : ℤ)) * q ^ 2 =
          q * (q ^ 2) ^ (-(k : ℤ)) := by
        rw [mul_assoc, ← zpow_add_one₀ hQne]
        congr 2; push_cast; ring
      rw [harg, ih]
      have hfac : 1 - q * (q ^ 2) ^ (-((k + 1 : ℕ) : ℤ)) =
          (-1 : ℂ) * q ^ (-((2 * k + 1 : ℕ) : ℤ)) * (1 - q * (q ^ 2) ^ k) := by
        have h1 : q * (q ^ 2) ^ (-((k + 1 : ℕ) : ℤ)) = q ^ (-((2 * k + 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_one_add₀ hq0]
          exact congrArg (q ^ ·) (by push_cast; ring)
        have h2 : q ^ (-((2 * k + 1 : ℕ) : ℤ)) * (q * (q ^ 2) ^ k) = 1 := by
          rw [← pow_mul, ← pow_succ', ← zpow_natCast q (2 * k + 1), ← zpow_add₀ hq0,
            neg_add_cancel, zpow_zero]
        rw [h1, mul_sub, mul_one, mul_assoc, h2]
        ring
      have hexp : q ^ (-((2 * k + 1 : ℕ) : ℤ)) * q ^ (-((k ^ 2 : ℕ) : ℤ)) =
          q ^ (-(((k + 1) ^ 2 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hq0]
        congr 1; push_cast; ring
      rw [hfac]
      calc
        (-1 : ℂ) * q ^ (-((2 * k + 1 : ℕ) : ℤ)) * (1 - q * (q ^ 2) ^ k) *
            ((-1 : ℂ) ^ k * q ^ (-((k ^ 2 : ℕ) : ℤ)) * qPochhammer q (q ^ 2) k)
          = ((-1 : ℂ) * (-1 : ℂ) ^ k) *
              (q ^ (-((2 * k + 1 : ℕ) : ℤ)) * q ^ (-((k ^ 2 : ℕ) : ℤ))) *
              (qPochhammer q (q ^ 2) k * (1 - q * (q ^ 2) ^ k)) := by ring
        _ = (-1 : ℂ) ^ (k + 1) * q ^ (-(((k + 1) ^ 2 : ℕ) : ℤ)) *
              (qPochhammer q (q ^ 2) k * (1 - q * (q ^ 2) ^ k)) := by
            rw [← pow_succ', hexp]
  cases n with
  | zero => simp [qPochhammerInt]
  | succ m =>
    have hneg : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
    rw [hneg, qPochhammerInt, hprod (m + 1)]
    have hsign : ((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ (m + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hqinv : q ^ ((m + 1) ^ 2) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast q ((m + 1) ^ 2), ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    have hPne : (-1 : ℂ) ^ (m + 1) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) *
        qPochhammer q (q ^ 2) (m + 1) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (hpoch_ne (m + 1))
      · exact pow_ne_zero _ (by norm_num)
      · exact zpow_ne_zero _ hq0
    refine ⟨?_, by rw [one_div_one_div]⟩
    rw [div_eq_div_iff hPne (hpoch_ne (m + 1)), one_mul]
    calc
      qPochhammer q (q ^ 2) (m + 1)
        = (((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ (m + 1))) *
            (q ^ ((m + 1) ^ 2) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ))) *
            qPochhammer q (q ^ 2) (m + 1) := by rw [hsign, hqinv, one_mul, one_mul]
      _ = (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) *
            ((-1 : ℂ) ^ (m + 1) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) *
              qPochhammer q (q ^ 2) (m + 1)) := by ring

namespace Fifth

open MockTheta.SeventeenFunctions.Fifth (F0 F1 phi0 phi1 chi0 chi1)

/-! ### Row 8.12.3: The two bilateral identities (`p7:prop:bilat`) -/

/-- Bilateral extension `B₀(q) = ∑_{n ∈ ℤ} q^{2n^2} / (q; q^2)_n` (`p7:prop:bilat`). -/
noncomputable def bilateralB0 (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ ((2 * n ^ 2).toNat) / qPochhammerInt q (q ^ 2) n

/-- Bilateral extension `B₁(q) = ∑_{n ∈ ℤ} q^{2n^2 + 2n} / (q; q^2)_{n+1}` (`p7:prop:bilat`). -/
noncomputable def bilateralB1 (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ ((2 * n ^ 2 + 2 * n).toNat) / qPochhammerInt q (q ^ 2) (n + 1)

private theorem neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    have h2 : k + k = 2 * k := by ring
    rw [h1, h2, pow_mul, pow_mul]; norm_num
  · have h1 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [h1, pow_add, pow_add, pow_mul, pow_mul]; norm_num

/-- **Proposition 8.12.3 (first identity)** (`p7:prop:bilat`, eq. `p7:eq:B0`).
For `0 < ‖q‖ < 1`, `B₀(q)` converges absolutely and `B₀(q) = F₀(q) + φ₀(-q) - 1`. -/
theorem bilateral_F0 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ q ^ ((2 * n ^ 2).toNat) / qPochhammerInt q (q ^ 2) n) ∧
      bilateralB0 q = F0 q + phi0 (-q) - 1 := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hQ1 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  have hodd_ne : ∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1 := by
    intro k h
    have h1 : ‖q * (q ^ 2) ^ k‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_mul, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (2 * k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero _)
    linarith
  obtain ⟨M1, hM1pos, hM1⟩ := qPochhammer_inv_norm_bdd hQ1 hodd_ne
  obtain ⟨M2, hM2pos, hM2⟩ := qPochhammer_norm_bdd q hQ1
  let f : ℤ → ℂ := fun n ↦ q ^ ((2 * n ^ 2).toNat) / qPochhammerInt q (q ^ 2) n
  have hf_nat : ∀ n : ℕ, f (n : ℤ) = q ^ (2 * n ^ 2) / qPochhammer q (q ^ 2) n := by
    intro n
    simp only [f]
    have hto : (2 * (n : ℤ) ^ 2).toNat = 2 * n ^ 2 := by
      have : (2 * (n : ℤ) ^ 2) = ((2 * n ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hto]
    rfl
  have hf_neg : ∀ m : ℕ,
      f (-((m + 1 : ℕ) : ℤ)) =
        (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) * qPochhammer q (q ^ 2) (m + 1) := by
    intro m
    simp only [f]
    have hto : (2 * (-((m + 1 : ℕ) : ℤ)) ^ 2).toNat = 2 * (m + 1) ^ 2 := by
      have : 2 * (-((m + 1 : ℕ) : ℤ)) ^ 2 = ((2 * (m + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hto, div_eq_mul_one_div, (qPochhammer_neg_index hqne hq1 (m + 1)).2]
    have hqpow : q ^ (2 * (m + 1) ^ 2) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) = q ^ ((m + 1) ^ 2) := by
      rw [← zpow_natCast q (2 * (m + 1) ^ 2), ← zpow_natCast q ((m + 1) ^ 2), ← zpow_add₀ hqne]
      exact congrArg (q ^ ·) (by push_cast; ring)
    calc
      q ^ (2 * (m + 1) ^ 2) *
          ((-1 : ℂ) ^ (m + 1) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ)) * qPochhammer q (q ^ 2) (m + 1))
        = (-1 : ℂ) ^ (m + 1) *
            (q ^ (2 * (m + 1) ^ 2) * q ^ (-(((m + 1) ^ 2 : ℕ) : ℤ))) *
            qPochhammer q (q ^ 2) (m + 1) := by ring
      _ = (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) ^ 2) * qPochhammer q (q ^ 2) (m + 1) := by rw [hqpow]
  have hsum_nat : Summable (fun n : ℕ ↦ f (n : ℤ)) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left M1))
    rw [hf_nat, div_eq_mul_inv, norm_mul, norm_pow]
    have hle : n ≤ 2 * n ^ 2 := by nlinarith
    calc
      ‖q‖ ^ (2 * n ^ 2) * ‖(qPochhammer q (q ^ 2) n)⁻¹‖
        ≤ ‖q‖ ^ n * M1 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle)
            (hM1 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = M1 * ‖q‖ ^ n := mul_comm _ _
  have hsum_phi : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left M2))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    calc
      ‖q‖ ^ (n ^ 2) * ‖qPochhammer q (q ^ 2) n‖
        ≤ ‖q‖ ^ n * M2 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle)
            (hM2 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = M2 * ‖q‖ ^ n := mul_comm _ _
  have hsum_neg_succ : Summable (fun m : ℕ ↦ f (-((m + 1 : ℕ) : ℤ))) := by
    simp_rw [hf_neg]
    exact (summable_nat_add_iff 1).mpr hsum_phi
  have hsum_neg : Summable (fun n : ℕ ↦ f (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_neg_succ
  have hsum_Z : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_nat, hsum_neg⟩
  refine ⟨hsum_Z, ?_⟩
  unfold bilateralB0
  change ∑' n : ℤ, f n = F0 q + phi0 (-q) - 1
  have hneg_rew : (fun m : ℕ ↦ f (-((m : ℤ) + 1))) = (fun m : ℕ ↦ f (-((m + 1 : ℕ) : ℤ))) := by
    funext m; simp only [Nat.cast_add, Nat.cast_one]
  have hsum_neg' : Summable (fun m : ℕ ↦ f (-((m : ℤ) + 1))) := by
    rw [hneg_rew]; exact hsum_neg_succ
  have hsplit := tsum_of_nat_of_neg_add_one hsum_nat hsum_neg'
  rw [hsplit, hneg_rew]
  have hpos_eq : (∑' n : ℕ, f (n : ℤ)) = F0 q := by
    unfold F0; exact tsum_congr hf_nat
  have hphi_eq : phi0 (-q) = ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n := by
    unfold phi0
    refine tsum_congr fun n ↦ ?_
    rw [neg_neg, neg_sq, neg_pow q (n ^ 2), neg_one_pow_sq]
  have hneg_eq : (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))) = phi0 (-q) - 1 := by
    rw [hphi_eq, hsum_phi.tsum_eq_zero_add]
    simp only [zero_pow (by norm_num : 2 ≠ 0), pow_zero, qPochhammer_zero, mul_one,
      add_sub_cancel_left]
    exact tsum_congr hf_neg
  rw [hpos_eq, hneg_eq]
  ring

/-- **Proposition 8.12.3 (second identity)** (`p7:prop:bilat`, eq. `p7:eq:B1`).
For `0 < ‖q‖ < 1`, `B₁(q)` converges absolutely and `B₁(q) = F₁(q) - q^{-1} φ₁(-q)`. -/
theorem bilateral_F1 {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ ↦ q ^ ((2 * n ^ 2 + 2 * n).toNat) / qPochhammerInt q (q ^ 2) (n + 1)) ∧
      bilateralB1 q = F1 q - q⁻¹ * phi1 (-q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hQ1 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  have hodd_ne : ∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1 := by
    intro k h
    have h1 : ‖q * (q ^ 2) ^ k‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_mul, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (2 * k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero _)
    linarith
  obtain ⟨M1, hM1pos, hM1⟩ := qPochhammer_inv_norm_bdd hQ1 hodd_ne
  obtain ⟨M2, hM2pos, hM2⟩ := qPochhammer_norm_bdd q hQ1
  let g : ℤ → ℂ := fun n ↦ q ^ ((2 * n ^ 2 + 2 * n).toNat) / qPochhammerInt q (q ^ 2) (n + 1)
  have hg_nat : ∀ n : ℕ, g (n : ℤ) = q ^ (2 * n ^ 2 + 2 * n) / qPochhammer q (q ^ 2) (n + 1) := by
    intro n
    simp only [g]
    have hto : (2 * (n : ℤ) ^ 2 + 2 * (n : ℤ)).toNat = 2 * n ^ 2 + 2 * n := by
      have : 2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) = ((2 * n ^ 2 + 2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hidx : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hto, hidx]
    rfl
  have hg_neg : ∀ m : ℕ,
      g (-((m + 1 : ℕ) : ℤ)) =
        (-1 : ℂ) ^ m * q ^ (m ^ 2 + 2 * m) * qPochhammer q (q ^ 2) m := by
    intro m
    simp only [g]
    have hto : (2 * (-((m + 1 : ℕ) : ℤ)) ^ 2 + 2 * (-((m + 1 : ℕ) : ℤ))).toNat =
        2 * m ^ 2 + 2 * m := by
      have : 2 * (-((m + 1 : ℕ) : ℤ)) ^ 2 + 2 * (-((m + 1 : ℕ) : ℤ)) =
          ((2 * m ^ 2 + 2 * m : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hidx : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    rw [hto, hidx, div_eq_mul_one_div, (qPochhammer_neg_index hqne hq1 m).2]
    have hqpow : q ^ (2 * m ^ 2 + 2 * m) * q ^ (-((m ^ 2 : ℕ) : ℤ)) = q ^ (m ^ 2 + 2 * m) := by
      rw [← zpow_natCast q (2 * m ^ 2 + 2 * m), ← zpow_natCast q (m ^ 2 + 2 * m), ← zpow_add₀ hqne]
      exact congrArg (q ^ ·) (by push_cast; ring)
    calc
      q ^ (2 * m ^ 2 + 2 * m) *
          ((-1 : ℂ) ^ m * q ^ (-((m ^ 2 : ℕ) : ℤ)) * qPochhammer q (q ^ 2) m)
        = (-1 : ℂ) ^ m * (q ^ (2 * m ^ 2 + 2 * m) * q ^ (-((m ^ 2 : ℕ) : ℤ))) *
            qPochhammer q (q ^ 2) m := by ring
      _ = (-1 : ℂ) ^ m * q ^ (m ^ 2 + 2 * m) * qPochhammer q (q ^ 2) m := by rw [hqpow]
  have hsum_nat : Summable (fun n : ℕ ↦ g (n : ℤ)) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left M1))
    rw [hg_nat, div_eq_mul_inv, norm_mul, norm_pow]
    have hle : n ≤ 2 * n ^ 2 + 2 * n := by nlinarith
    calc
      ‖q‖ ^ (2 * n ^ 2 + 2 * n) * ‖(qPochhammer q (q ^ 2) (n + 1))⁻¹‖
        ≤ ‖q‖ ^ n * M1 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle)
            (hM1 (n + 1)) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = M1 * ‖q‖ ^ n := mul_comm _ _
  have hsum_neg_succ : Summable (fun m : ℕ ↦ g (-((m + 1 : ℕ) : ℤ))) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left M2))
    rw [hg_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hle : m ≤ m ^ 2 + 2 * m := by nlinarith
    calc
      ‖q‖ ^ (m ^ 2 + 2 * m) * ‖qPochhammer q (q ^ 2) m‖
        ≤ ‖q‖ ^ m * M2 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle)
            (hM2 m) (norm_nonneg _) (pow_nonneg (norm_nonneg q) m)
      _ = M2 * ‖q‖ ^ m := mul_comm _ _
  have hsum_neg : Summable (fun n : ℕ ↦ g (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_neg_succ
  have hsum_Z : Summable g := summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_nat, hsum_neg⟩
  refine ⟨hsum_Z, ?_⟩
  unfold bilateralB1
  change ∑' n : ℤ, g n = F1 q - q⁻¹ * phi1 (-q)
  have hneg_rew : (fun m : ℕ ↦ g (-((m : ℤ) + 1))) = (fun m : ℕ ↦ g (-((m + 1 : ℕ) : ℤ))) := by
    funext m; simp only [Nat.cast_add, Nat.cast_one]
  have hsum_neg' : Summable (fun m : ℕ ↦ g (-((m : ℤ) + 1))) := by
    rw [hneg_rew]; exact hsum_neg_succ
  have hsplit := tsum_of_nat_of_neg_add_one hsum_nat hsum_neg'
  rw [hsplit, hneg_rew]
  have hpos_eq : (∑' n : ℕ, g (n : ℤ)) = F1 q := by
    unfold F1; exact tsum_congr hg_nat
  have hneg_eq : (∑' m : ℕ, g (-((m + 1 : ℕ) : ℤ))) = -(q⁻¹ * phi1 (-q)) := by
    unfold phi1
    rw [← neg_mul, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [hg_neg m, neg_neg, neg_sq, neg_pow q ((m + 1) ^ 2), neg_one_pow_sq]
    have hpow : q ^ ((m + 1) ^ 2) = q * q ^ (m ^ 2 + 2 * m) := by
      rw [← pow_succ']; congr 1; ring
    rw [hpow]
    have hsgn : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
    rw [hsgn]
    field_simp [hqne]
  rw [hpos_eq, hneg_eq]
  ring

/-! ### Row 8.12.4: The `χ`-relations without `φ` (`p7:cor:chired`) -/

/-- **Corollary 8.12.4** (`p7:cor:chired`). Watson's `χ`-relations are equivalent to
`χ₀(q) + B₀(q) = 3 F₀(q) - 1` and `χ₁(q) + B₁(q) = 3 F₁(q)`. -/
theorem chi_iff_bilateral {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (chi0 q = 2 * F0 q - phi0 (-q) ↔ chi0 q + bilateralB0 q = 3 * F0 q - 1) ∧
    (chi1 q = 2 * F1 q + q⁻¹ * phi1 (-q) ↔ chi1 q + bilateralB1 q = 3 * F1 q) := by
  have h0 := (bilateral_F0 hq0 hq1).2
  have h1 := (bilateral_F1 hq0 hq1).2
  refine ⟨⟨fun h ↦ by linear_combination h + h0, fun h ↦ by linear_combination h - h0⟩,
          ⟨fun h ↦ by linear_combination h + h1, fun h ↦ by linear_combination h - h1⟩⟩

/-! ### Row 8.12.6: Euler's product identity (`p7:lem:eulerprod`) -/

private theorem qPochhammer_even_odd (q : ℂ) (K : ℕ) :
    qPochhammer q q (2 * K) = qPochhammer q (q ^ 2) K * qPochhammer (q ^ 2) (q ^ 2) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    rw [h2, qPochhammer_succ_right, qPochhammer_succ_right, ih,
      qPochhammer_succ_right, qPochhammer_succ_right, ← pow_mul]
    have hp1 : q * q ^ (2 * K + 1) = q ^ 2 * q ^ (2 * K) := by
      rw [pow_succ', sq, mul_assoc]
    rw [hp1]
    ring

private theorem qPochhammer_neg_mul_self (q : ℂ) (K : ℕ) :
    qPochhammer (-q) q K * qPochhammer q q K = qPochhammer (q ^ 2) (q ^ 2) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [qPochhammer_succ_right, qPochhammer_succ_right, qPochhammer_succ_right, ← ih]
    have h1 : (1 - -q * q ^ K) * (1 - q * q ^ K) = 1 - q ^ 2 * (q ^ 2) ^ K := by
      rw [← pow_mul]; ring
    calc
      qPochhammer (-q) q K * (1 - -q * q ^ K) * (qPochhammer q q K * (1 - q * q ^ K))
        = (qPochhammer (-q) q K * qPochhammer q q K) * ((1 - -q * q ^ K) * (1 - q * q ^ K)) := by
            ring
      _ = qPochhammer (-q) q K * qPochhammer q q K * (1 - q ^ 2 * (q ^ 2) ^ K) := by rw [h1]

/-- **Lemma 8.12.6** (`p7:lem:eulerprod`). For `‖q‖ < 1`, `(-q; q)_∞ (q; q^2)_∞ = 1`. -/
theorem euler_product_odd {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 := by
  have hQ1 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  have hfin : ∀ K : ℕ,
      qPochhammer (-q) q K * qPochhammer q (q ^ 2) K * qPochhammer q q K =
        qPochhammer q q (2 * K) := by
    intro K
    rw [mul_right_comm, qPochhammer_neg_mul_self, mul_comm, ← qPochhammer_even_odd]
  have hL : Filter.Tendsto
      (fun K ↦ qPochhammer (-q) q K * qPochhammer q (q ^ 2) K * qPochhammer q q K)
      Filter.atTop (nhds (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) * qPochhammerInf q q)) :=
    ((tendsto_qPochhammer_qPochhammerInf (-q) hq).mul
      (tendsto_qPochhammer_qPochhammerInf q hQ1)).mul
      (tendsto_qPochhammer_qPochhammerInf q hq)
  have h2K : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hR : Filter.Tendsto (fun K ↦ qPochhammer q q (2 * K))
      Filter.atTop (nhds (qPochhammerInf q q)) :=
    (tendsto_qPochhammer_qPochhammerInf q hq).comp h2K
  have heq : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) * qPochhammerInf q q =
      1 * qPochhammerInf q q := by
    rw [one_mul]
    exact tendsto_nhds_unique hL (by simpa only [← hfin] using hR)
  exact mul_right_cancel₀ (qPochhammerInf_self_ne_zero hq) heq

/-! ### Row 8.12.7: Ramanujan's dual form of `χ₀` (`p7:lem:chidual`) -/

/-- **Lemma 8.12.7** (`p7:lem:chidual`). Ramanujan's dual form of `χ₀` and the quotient
rewritings for `χ₀`, `χ₀ - 1`, and `χ₁`. -/
theorem chi0_dual {q : ℂ} (hq : ‖q‖ < 1) :
    (chi0 q = 1 + ∑' m : ℕ, q ^ (2 * m + 1) / qPochhammer (q ^ (m + 1)) q (m + 1)) ∧
    (chi0 q = ∑' n : ℕ, q ^ n * qPochhammer q q n / qPochhammer q q (2 * n)) ∧
    (chi0 q - 1 = ∑' m : ℕ, q ^ (2 * m + 1) * qPochhammer q q m / qPochhammer q q (2 * m + 1)) ∧
    (chi1 q = ∑' n : ℕ, q ^ n * qPochhammer q q n / qPochhammer q q (2 * n + 1)) := by
  have hq_pow_ne : ∀ (a : ℕ), 1 ≤ a → qPochhammerInf (q ^ a) q ≠ 0 := by
    intro a ha
    apply qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖q ^ a * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_pow, norm_pow, ← pow_add] at h1
    have hlt : ‖q‖ ^ (a + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hquot_even : ∀ n : ℕ,
      1 / qPochhammer (q ^ (n + 1)) q n = qPochhammer q q n / qPochhammer q q (2 * n) := by
    intro n
    have hsp : qPochhammer q q (2 * n) = qPochhammer q q n * qPochhammer (q ^ (n + 1)) q n := by
      have h := qPochhammer_add q q n n
      rw [show n + n = 2 * n by omega, ← pow_succ'] at h
      exact h
    have hne1 : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq n
    have hne2 : qPochhammer q q (2 * n) ≠ 0 := qPochhammer_self_ne_zero hq (2 * n)
    have hne3 : qPochhammer (q ^ (n + 1)) q n ≠ 0 := by
      intro h0; apply hne2; rw [hsp, h0, mul_zero]
    rw [div_eq_div_iff hne3 hne2, one_mul, hsp, mul_comm]
  have hquot_odd : ∀ n : ℕ,
      1 / qPochhammer (q ^ (n + 1)) q (n + 1) =
        qPochhammer q q n / qPochhammer q q (2 * n + 1) := by
    intro n
    have hsp : qPochhammer q q (2 * n + 1) =
        qPochhammer q q n * qPochhammer (q ^ (n + 1)) q (n + 1) := by
      have h := qPochhammer_add q q n (n + 1)
      rw [show n + (n + 1) = 2 * n + 1 by omega, ← pow_succ'] at h
      exact h
    have hne1 : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq n
    have hne2 : qPochhammer q q (2 * n + 1) ≠ 0 := qPochhammer_self_ne_zero hq (2 * n + 1)
    have hne3 : qPochhammer (q ^ (n + 1)) q (n + 1) ≠ 0 := by
      intro h0; apply hne2; rw [hsp, h0, mul_zero]
    rw [div_eq_div_iff hne3 hne2, one_mul, hsp, mul_comm]
  obtain ⟨M1, hM1pos, hM1⟩ := qPochhammer_norm_bdd q hq
  obtain ⟨M2, hM2pos, hM2⟩ := qPochhammer_self_inv_norm_bdd hq
  let D : ℕ → ℕ → ℂ := fun j m ↦
    q ^ (m * (j + 1) + m + (j + 1)) * qPochhammer q q (m + j) /
      (qPochhammer q q j * qPochhammer q q m)
  have hsumD : Summable (fun p : ℕ × ℕ ↦ D p.1 p.2) := by
    have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hprod : Summable (fun p : ℕ × ℕ ↦ (M1 * M2 * M2) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)) :=
      (hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg q) _)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _)).mul_left (M1 * M2 * M2)
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod)
    simp only [D, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hle : p.1 + p.2 ≤ p.2 * (p.1 + 1) + p.2 + (p.1 + 1) := by nlinarith
    have hqp : ‖q‖ ^ (p.2 * (p.1 + 1) + p.2 + (p.1 + 1)) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    have h1 : ‖qPochhammer q q (p.2 + p.1)‖ ≤ M1 := hM1 (p.2 + p.1)
    have h2 : ‖(qPochhammer q q p.1)⁻¹‖ ≤ M2 := hM2 p.1
    have h3 : ‖(qPochhammer q q p.2)⁻¹‖ ≤ M2 := hM2 p.2
    have hnn1 : 0 ≤ ‖q‖ ^ (p.2 * (p.1 + 1) + p.2 + (p.1 + 1)) := pow_nonneg (norm_nonneg q) _
    have hnn2 : 0 ≤ ‖qPochhammer q q (p.2 + p.1)‖ := norm_nonneg _
    have hnn3 : 0 ≤ ‖(qPochhammer q q p.1)⁻¹‖ := norm_nonneg _
    have hnn4 : 0 ≤ ‖(qPochhammer q q p.2)⁻¹‖ := norm_nonneg _
    have hbound1 : ‖q‖ ^ (p.2 * (p.1 + 1) + p.2 + (p.1 + 1)) * ‖qPochhammer q q (p.2 + p.1)‖ ≤
        (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * M1 :=
      mul_le_mul hqp h1 hnn2 (by positivity)
    have hbound2 : ‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖ ≤ M2 * M2 :=
      mul_le_mul h2 h3 hnn4 hM2pos.le
    calc
      ‖q‖ ^ (p.2 * (p.1 + 1) + p.2 + (p.1 + 1)) * ‖qPochhammer q q (p.2 + p.1)‖ *
          (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖)
        ≤ ((‖q‖ ^ p.1 * ‖q‖ ^ p.2) * M1) * (M2 * M2) :=
            mul_le_mul hbound1 hbound2 (by positivity) (by positivity)
      _ = (M1 * M2 * M2) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
  have hsum_m : ∀ j : ℕ,
      ∑' m : ℕ, D j m = q ^ (j + 1) / qPochhammer (q ^ (j + 2)) q (j + 1) := by
    intro j
    have hterm : ∀ m : ℕ,
        D j m = q ^ (j + 1) *
          (qPochhammer (q ^ (j + 1)) q m / qPochhammer q q m * (q ^ (j + 2)) ^ m) := by
      intro m
      simp only [D]
      have hsp : qPochhammer q q (m + j) = qPochhammer q q j * qPochhammer (q ^ (j + 1)) q m := by
        have h := qPochhammer_add q q j m
        rw [add_comm j m, ← pow_succ'] at h
        exact h
      have hpow : q ^ (m * (j + 1) + m + (j + 1)) = q ^ (j + 1) * (q ^ (j + 2)) ^ m := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have hne_j : qPochhammer q q j ≠ 0 := qPochhammer_self_ne_zero hq j
      have hne_m : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq m
      rw [hsp, hpow]
      field_simp [hne_j, hne_m]
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hz : ‖q ^ (j + 2)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqb := qBinomialTheorem (a := q ^ (j + 1)) (q := q) (z := q ^ (j + 2)) hq hz
    rw [basicHypergeom_one_zero] at hqb
    rw [hqb]
    have hsp := qPochhammerInf_split (q ^ (j + 2)) hq (j + 1)
    have hmul_eq : q ^ (j + 2) * q ^ (j + 1) = q ^ (j + 1) * q ^ (j + 2) := mul_comm _ _
    have hne_inf : qPochhammerInf (q ^ (j + 1) * q ^ (j + 2)) q ≠ 0 := by
      rw [← pow_add]; exact hq_pow_ne _ (by omega)
    have hne_fin : qPochhammer (q ^ (j + 2)) q (j + 1) ≠ 0 := by
      intro h0
      have hne0 := hq_pow_ne (j + 2) (by omega)
      apply hne0; rw [hsp, h0, zero_mul]
    rw [hsp, hmul_eq]
    field_simp [hne_inf, hne_fin]
  have hsum_j : ∀ m : ℕ,
      ∑' j : ℕ, D j m = q ^ (2 * m + 1) / qPochhammer (q ^ (m + 1)) q (m + 1) := by
    intro m
    have hterm : ∀ j : ℕ,
        D j m = q ^ (2 * m + 1) *
          (qPochhammer (q ^ (m + 1)) q j / qPochhammer q q j * (q ^ (m + 1)) ^ j) := by
      intro j
      simp only [D]
      have hsp : qPochhammer q q (m + j) = qPochhammer q q m * qPochhammer (q ^ (m + 1)) q j := by
        have h := qPochhammer_add q q m j
        rw [← pow_succ'] at h
        exact h
      have hpow : q ^ (m * (j + 1) + m + (j + 1)) = q ^ (2 * m + 1) * (q ^ (m + 1)) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have hne_j : qPochhammer q q j ≠ 0 := qPochhammer_self_ne_zero hq j
      have hne_m : qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero hq m
      rw [hsp, hpow]
      field_simp [hne_j, hne_m]
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hz : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqb := qBinomialTheorem (a := q ^ (m + 1)) (q := q) (z := q ^ (m + 1)) hq hz
    rw [basicHypergeom_one_zero] at hqb
    rw [hqb]
    have hsp := qPochhammerInf_split (q ^ (m + 1)) hq (m + 1)
    have hne_inf : qPochhammerInf (q ^ (m + 1) * q ^ (m + 1)) q ≠ 0 := by
      rw [← pow_add]; exact hq_pow_ne _ (by omega)
    rw [hsp, mul_comm (qPochhammer (q ^ (m + 1)) q (m + 1)), div_mul_eq_div_div,
      div_self hne_inf, mul_one_div]
  have hsum_chi0 : Summable (fun n : ℕ ↦ q ^ n / qPochhammer (q ^ (n + 1)) q n) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (M1 * M2)))
    rw [div_eq_mul_one_div, hquot_even, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have h1 : ‖qPochhammer q q n‖ ≤ M1 := hM1 n
    have h2 : ‖(qPochhammer q q (2 * n))⁻¹‖ ≤ M2 := hM2 (2 * n)
    calc
      ‖q‖ ^ n * (‖qPochhammer q q n‖ * ‖(qPochhammer q q (2 * n))⁻¹‖)
        ≤ ‖q‖ ^ n * (M1 * M2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hM1pos.le)
            (pow_nonneg (norm_nonneg q) n)
      _ = (M1 * M2) * ‖q‖ ^ n := mul_comm _ _
  have h1 : chi0 q = 1 + ∑' m : ℕ, q ^ (2 * m + 1) / qPochhammer (q ^ (m + 1)) q (m + 1) := by
    unfold chi0
    rw [hsum_chi0.tsum_eq_zero_add]
    simp only [pow_zero, qPochhammer_zero, div_one]
    refine congrArg (1 + ·) ?_
    have hcomm := tsum_comm_of_summable_prod hsumD
    have hL : (∑' j : ℕ, ∑' m : ℕ, D j m) =
        ∑' j : ℕ, q ^ (j + 1) / qPochhammer (q ^ (j + 2)) q (j + 1) :=
      tsum_congr hsum_m
    have hR : (∑' m : ℕ, ∑' j : ℕ, D j m) =
        ∑' m : ℕ, q ^ (2 * m + 1) / qPochhammer (q ^ (m + 1)) q (m + 1) :=
      tsum_congr hsum_j
    rw [← hL, hcomm, hR]
  have h2 : chi0 q = ∑' n : ℕ, q ^ n * qPochhammer q q n / qPochhammer q q (2 * n) := by
    unfold chi0
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_mul_one_div, hquot_even, mul_div_assoc]
  have h3 : chi0 q - 1 =
      ∑' m : ℕ, q ^ (2 * m + 1) * qPochhammer q q m / qPochhammer q q (2 * m + 1) := by
    rw [h1, add_sub_cancel_left]
    refine tsum_congr fun m ↦ ?_
    rw [div_eq_mul_one_div, hquot_odd, mul_div_assoc]
  have h4 : chi1 q = ∑' n : ℕ, q ^ n * qPochhammer q q n / qPochhammer q q (2 * n + 1) := by
    unfold chi1
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_mul_one_div, hquot_odd, mul_div_assoc]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Row 8.12.8: Even and odd parts of Euler's series (`p7:lem:evenodd`) -/

/-- **Definition / Lemma 8.12.8** (`p7:lem:evenodd`). Even part of Euler's series:
`E(x) = ∑_{n ≥ 0} x^n / (q)_{2n}`. -/
noncomputable def evenPart (q x : ℂ) : ℂ :=
  ∑' n : ℕ, x ^ n / qPochhammer q q (2 * n)

/-- **Definition / Lemma 8.12.8** (`p7:lem:evenodd`). Odd part of Euler's series:
`O(x) = ∑_{n ≥ 0} x^n / (q)_{2n+1}`. -/
noncomputable def oddPart (q x : ℂ) : ℂ :=
  ∑' n : ℕ, x ^ n / qPochhammer q q (2 * n + 1)

private theorem evenPart_oddPart_sq_aux {q y : ℂ} (hq : ‖q‖ < 1) (hy : ‖y‖ < 1) :
    evenPart q (y ^ 2) =
      (1 / 2) * (1 / qPochhammerInf y q + 1 / qPochhammerInf (-y) q) ∧
    y * oddPart q (y ^ 2) =
      (1 / 2) * (1 / qPochhammerInf y q - 1 / qPochhammerInf (-y) q) := by
  obtain ⟨M, hMpos, hM⟩ := qPochhammer_self_inv_norm_bdd hq
  have hsum_pos : Summable (fun p : ℕ ↦ y ^ p / qPochhammer q q p) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left M))
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM p) (pow_nonneg (norm_nonneg y) p)
  have hsum_neg : Summable (fun p : ℕ ↦ (-y) ^ p / qPochhammer q q p) := by
    have hny : ‖-y‖ < 1 := by rwa [norm_neg]
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (-y)) hny).mul_left M))
    rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM p) (pow_nonneg (norm_nonneg (-y)) p)
  have he1 : ∑' p : ℕ, y ^ p / qPochhammer q q p = 1 / qPochhammerInf y q :=
    euler_one hq hy
  have he2 : ∑' p : ℕ, (-y) ^ p / qPochhammer q q p = 1 / qPochhammerInf (-y) q :=
    euler_one hq (by rwa [norm_neg])
  have hsp1 := tsum_even_add_odd (f := fun p : ℕ ↦ y ^ p / qPochhammer q q p)
    (hsum_pos.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
    (hsum_pos.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
  have hsp2 := tsum_even_add_odd (f := fun p : ℕ ↦ (-y) ^ p / qPochhammer q q p)
    (hsum_neg.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
    (hsum_neg.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
  have hev1 : (∑' n : ℕ, y ^ (2 * n) / qPochhammer q q (2 * n)) = evenPart q (y ^ 2) := by
    unfold evenPart; refine tsum_congr fun n ↦ ?_; rw [pow_mul]
  have hod1 : (∑' n : ℕ, y ^ (2 * n + 1) / qPochhammer q q (2 * n + 1)) =
      y * oddPart q (y ^ 2) := by
    unfold oddPart; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [pow_succ', pow_mul, mul_div_assoc]
  have hev2 : (∑' n : ℕ, (-y) ^ (2 * n) / qPochhammer q q (2 * n)) = evenPart q (y ^ 2) := by
    unfold evenPart; refine tsum_congr fun n ↦ ?_; rw [pow_mul, neg_sq]
  have hod2 : (∑' n : ℕ, (-y) ^ (2 * n + 1) / qPochhammer q q (2 * n + 1)) =
      -(y * oddPart q (y ^ 2)) := by
    unfold oddPart; rw [← neg_mul, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [pow_succ', pow_mul, neg_sq, mul_div_assoc]
  rw [hev1, hod1, he1] at hsp1
  rw [hev2, hod2, he2] at hsp2
  refine ⟨by linear_combination (hsp1 + hsp2) / 2, by linear_combination (hsp1 - hsp2) / 2⟩

/-- **Lemma 8.12.8 (eq. `p7:eq:evenodd`)**. Transformations of `E(x)` and `O(x)` for
`‖q‖ < 1`, `‖x‖ < 1`. -/
theorem evenPart_oddPart_eq {q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    evenPart q x =
      (1 / qPochhammerInf x (q ^ 2)) *
        ∑' i : ℕ, q ^ (i * (2 * i - 1)) * x ^ i / qPochhammer q q (2 * i) ∧
    oddPart q x =
      (1 / qPochhammerInf x (q ^ 2)) *
        ∑' i : ℕ, q ^ (i * (2 * i + 1)) * x ^ i / qPochhammer q q (2 * i + 1) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hq0 : qPochhammerInf 0 (q ^ 2) = 1 := by simp [qPochhammerInf]
    rw [hq0, div_one, one_mul]
    refine ⟨?_, ?_⟩
    · unfold evenPart
      rw [tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, zero_div]),
        tsum_eq_single 0 (fun i hi ↦ by rw [zero_pow hi, mul_zero, zero_div])]
      simp
    · unfold oddPart
      rw [tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, zero_div]),
        tsum_eq_single 0 (fun i hi ↦ by rw [zero_pow hi, mul_zero, zero_div])]
      simp
  · let y : ℂ := Complex.exp (Complex.log x / 2)
    have hy2 : y ^ 2 = x := by
      simp only [y, sq, ← Complex.exp_add, add_halves, Complex.exp_log hx0]
    have hyne : y ≠ 0 := Complex.exp_ne_zero _
    have hy1 : ‖y‖ < 1 := by
      have hsq : ‖y‖ ^ 2 < 1 := by rw [← norm_pow, hy2]; exact hx
      nlinarith [norm_nonneg y]
    have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hprod_inf : qPochhammerInf y q * qPochhammerInf (-y) q = qPochhammerInf x (q ^ 2) := by
      have hfin : ∀ K : ℕ, qPochhammer y q K * qPochhammer (-y) q K = qPochhammer x (q ^ 2) K := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [qPochhammer_succ_right, qPochhammer_succ_right, qPochhammer_succ_right, ← ih]
          have h1 : (1 - y * q ^ K) * (1 - -y * q ^ K) = 1 - x * (q ^ 2) ^ K := by
            rw [← hy2, ← pow_mul]; ring
          calc
            qPochhammer y q K * (1 - y * q ^ K) * (qPochhammer (-y) q K * (1 - -y * q ^ K))
              = (qPochhammer y q K * qPochhammer (-y) q K) *
                  ((1 - y * q ^ K) * (1 - -y * q ^ K)) := by ring
            _ = qPochhammer y q K * qPochhammer (-y) q K * (1 - x * (q ^ 2) ^ K) := by rw [h1]
      have hL := (tendsto_qPochhammer_qPochhammerInf y hq).mul
        (tendsto_qPochhammer_qPochhammerInf (-y) hq)
      have hR := tendsto_qPochhammer_qPochhammerInf x hQ1
      exact tendsto_nhds_unique hL (by simpa only [← hfin] using hR)
    have hpy_ne : qPochhammerInf y q ≠ 0 := by
      apply qPochhammerInf_ne_zero hq
      intro k hk
      have h1 : ‖y * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_pow] at h1
      have hlt : ‖y‖ * ‖q‖ ^ k < 1 :=
        calc
          ‖y‖ * ‖q‖ ^ k ≤ ‖y‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = ‖y‖ := mul_one _
          _ < 1 := hy1
      linarith
    have hpny_ne : qPochhammerInf (-y) q ≠ 0 := by
      apply qPochhammerInf_ne_zero hq
      intro k hk
      have h1 : ‖-y * q ^ k‖ = 1 := by rw [hk, norm_one]
      rw [norm_mul, norm_neg, norm_pow] at h1
      have hlt : ‖y‖ * ‖q‖ ^ k < 1 :=
        calc
          ‖y‖ * ‖q‖ ^ k ≤ ‖y‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = ‖y‖ := mul_one _
          _ < 1 := hy1
      linarith
    have hpx_ne : qPochhammerInf x (q ^ 2) ≠ 0 := by
      rw [← hprod_inf]; exact mul_ne_zero hpy_ne hpny_ne
    have hsq := evenPart_oddPart_sq_aux hq hy1
    rw [hy2] at hsq
    have hsum1 : Summable (fun j : ℕ ↦ (q ^ (j.choose 2) / qPochhammer q q j) * y ^ j) :=
      Summable.of_norm (euler_two_summable_norm hq y)
    have hsum2 : Summable (fun j : ℕ ↦ (q ^ (j.choose 2) / qPochhammer q q j) * (-y) ^ j) :=
      Summable.of_norm (euler_two_summable_norm hq (-y))
    have he2_pos : qPochhammerInf (-y) q =
        ∑' j : ℕ, (q ^ (j.choose 2) / qPochhammer q q j) * y ^ j := (euler_two hq y).symm
    have he2_neg : qPochhammerInf y q =
        ∑' j : ℕ, (q ^ (j.choose 2) / qPochhammer q q j) * (-y) ^ j := by
      have := (euler_two hq (-y)).symm
      rwa [neg_neg] at this
    have hsp1 := tsum_even_add_odd
      (f := fun j : ℕ ↦ (q ^ (j.choose 2) / qPochhammer q q j) * y ^ j)
      (hsum1.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
      (hsum1.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
    have hsp2 := tsum_even_add_odd
      (f := fun j : ℕ ↦ (q ^ (j.choose 2) / qPochhammer q q j) * (-y) ^ j)
      (hsum2.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
      (hsum2.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
    have hch_ev : ∀ i : ℕ, (2 * i).choose 2 = i * (2 * i - 1) := by
      intro i
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have hch_od : ∀ i : ℕ, (2 * i + 1).choose 2 = i * (2 * i + 1) := by
      intro i
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (2 * i + 1) (2 * i), mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have h1_ev : (∑' i : ℕ, (q ^ ((2 * i).choose 2) / qPochhammer q q (2 * i)) * y ^ (2 * i)) =
        ∑' i : ℕ, q ^ (i * (2 * i - 1)) * x ^ i / qPochhammer q q (2 * i) := by
      refine tsum_congr fun i ↦ ?_; rw [hch_ev, pow_mul y 2 i, hy2, div_mul_eq_mul_div]
    have h2_ev : (∑' i : ℕ, (q ^ ((2 * i).choose 2) / qPochhammer q q (2 * i)) * (-y) ^ (2 * i)) =
        ∑' i : ℕ, q ^ (i * (2 * i - 1)) * x ^ i / qPochhammer q q (2 * i) := by
      refine tsum_congr fun i ↦ ?_; rw [hch_ev, pow_mul (-y) 2 i, neg_sq, hy2, div_mul_eq_mul_div]
    have h1_od :
        (∑' i : ℕ, (q ^ ((2 * i + 1).choose 2) / qPochhammer q q (2 * i + 1)) * y ^ (2 * i + 1)) =
        y * ∑' i : ℕ, q ^ (i * (2 * i + 1)) * x ^ i / qPochhammer q q (2 * i + 1) := by
      rw [← tsum_mul_left]; refine tsum_congr fun i ↦ ?_
      rw [hch_od, pow_succ', pow_mul y 2 i, hy2]; ring
    have h2_od :
        (∑' i : ℕ,
          (q ^ ((2 * i + 1).choose 2) / qPochhammer q q (2 * i + 1)) * (-y) ^ (2 * i + 1)) =
        -(y * ∑' i : ℕ, q ^ (i * (2 * i + 1)) * x ^ i / qPochhammer q q (2 * i + 1)) := by
      rw [← neg_mul, ← tsum_mul_left]; refine tsum_congr fun i ↦ ?_
      rw [hch_od, pow_succ', pow_mul (-y) 2 i, neg_sq, hy2]; ring
    rw [h1_ev, h1_od, ← he2_pos] at hsp1
    rw [h2_ev, h2_od, ← he2_neg] at hsp2
    have hadd : qPochhammerInf (-y) q + qPochhammerInf y q =
        2 * ∑' i : ℕ, q ^ (i * (2 * i - 1)) * x ^ i / qPochhammer q q (2 * i) := by
      linear_combination -(hsp1 + hsp2)
    have hsub : qPochhammerInf (-y) q - qPochhammerInf y q =
        2 * y * ∑' i : ℕ, q ^ (i * (2 * i + 1)) * x ^ i / qPochhammer q q (2 * i + 1) := by
      linear_combination -(hsp1 - hsp2)
    refine ⟨?_, ?_⟩
    · rw [hsq.1]
      have hcomb : (1 / 2 : ℂ) * (1 / qPochhammerInf y q + 1 / qPochhammerInf (-y) q) =
          (qPochhammerInf (-y) q + qPochhammerInf y q) / (2 * qPochhammerInf x (q ^ 2)) := by
        rw [← hprod_inf]; field_simp [hpy_ne, hpny_ne]
      rw [hcomb, hadd]
      field_simp [hpx_ne]
    · have hy_odd := hsq.2
      have hcomb : (1 / 2 : ℂ) * (1 / qPochhammerInf y q - 1 / qPochhammerInf (-y) q) =
          (qPochhammerInf (-y) q - qPochhammerInf y q) / (2 * qPochhammerInf x (q ^ 2)) := by
        rw [← hprod_inf]; field_simp [hpy_ne, hpny_ne]
      rw [hcomb, hsub] at hy_odd
      have hy_eq : y * oddPart q x =
          y * ((1 / qPochhammerInf x (q ^ 2)) *
            ∑' i : ℕ, q ^ (i * (2 * i + 1)) * x ^ i / qPochhammer q q (2 * i + 1)) := by
        rw [hy_odd]; field_simp [hpx_ne]
      exact mul_left_cancel₀ hyne hy_eq

/-- **Lemma 8.12.8 (eq. `p7:eq:evenodd2`)**. Half-sum and half-difference formulas for
`E(y^2)` and `y O(y^2)` when `‖q‖ < 1`, `‖y‖ < 1`. -/
theorem evenPart_oddPart_sq {q y : ℂ} (hq : ‖q‖ < 1) (hy : ‖y‖ < 1) :
    evenPart q (y ^ 2) =
      (1 / 2) * (1 / qPochhammerInf y q + 1 / qPochhammerInf (-y) q) ∧
    y * oddPart q (y ^ 2) =
      (1 / 2) * (1 / qPochhammerInf y q - 1 / qPochhammerInf (-y) q) :=
  evenPart_oddPart_sq_aux hq hy

/-! ### Row 8.12.9: The two closing evaluations (`p7:lem:closing`) -/

/-- **Lemma 8.12.9 (first identity)** (`p7:lem:closing`).
`∑_{m ≥ 0} (-1)^m q^{(m+1)^2} (q; q^2)_{m+1} = 1 - φ₀(-q)`. -/
theorem phi0_closing {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ ((m + 1) ^ 2) * qPochhammer q (q ^ 2) (m + 1) =
      1 - phi0 (-q) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  obtain ⟨M, _, hM⟩ := qPochhammer_norm_bdd q hQ1
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hle : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    calc
      ‖q‖ ^ (n ^ 2) * ‖qPochhammer q (q ^ 2) n‖
        ≤ ‖q‖ ^ n * M := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle)
            (hM n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      _ = M * ‖q‖ ^ n := mul_comm _ _
  have hphi : phi0 (-q) = ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n ^ 2) * qPochhammer q (q ^ 2) n := by
    unfold phi0
    refine tsum_congr fun n ↦ ?_
    rw [neg_neg, neg_sq, neg_pow q (n ^ 2), neg_one_pow_sq]
  rw [hphi, hsum.tsum_eq_zero_add]
  simp only [zero_pow (by norm_num : 2 ≠ 0), pow_zero, qPochhammer_zero, mul_one,
    sub_add_cancel_left]
  rw [← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  have hsgn : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
  rw [hsgn]; ring

/-- **Lemma 8.12.9 (second identity)** (`p7:lem:closing`).
`-∑_{m ≥ 0} (-1)^m q^{m(m+2)} (q; q^2)_m = q^{-1} φ₁(-q)`. -/
theorem phi1_closing {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    -(∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m + 2)) * qPochhammer q (q ^ 2) m) =
      q⁻¹ * phi1 (-q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  unfold phi1
  rw [← tsum_neg, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [neg_neg, neg_sq, neg_pow q ((m + 1) ^ 2), neg_one_pow_sq]
  have hpow : q ^ ((m + 1) ^ 2) = q * q ^ (m * (m + 2)) := by
    rw [← pow_succ']; congr 1; ring
  have hsgn : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
  rw [hpow, hsgn]
  field_simp [hqne]

private theorem qPochhammerInf_even_odd {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q q = qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have h2K : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hL : Filter.Tendsto (fun K ↦ qPochhammer q q (2 * K))
      Filter.atTop (nhds (qPochhammerInf q q)) :=
    (tendsto_qPochhammer_qPochhammerInf q hq).comp h2K
  have hR : Filter.Tendsto
      (fun K ↦ qPochhammer q (q ^ 2) K * qPochhammer (q ^ 2) (q ^ 2) K)
      Filter.atTop (nhds (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2))) :=
    (tendsto_qPochhammer_qPochhammerInf q hQ1).mul
      (tendsto_qPochhammer_qPochhammerInf (q ^ 2) hQ1)
  exact tendsto_nhds_unique hL (by simpa only [← qPochhammer_even_odd] using hR)

private theorem qPochhammer_odd_split (q : ℂ) (n : ℕ) :
    qPochhammer q q (2 * n + 1) =
      qPochhammer q (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [qPochhammer_succ_right, qPochhammer_even_odd, qPochhammer_succ_right, ← pow_mul]
  ring

private theorem qPochhammer_even_inf_odd {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q q (2 * n) * qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) =
      qPochhammer (q ^ 2) (q ^ 2) n * qPochhammerInf q (q ^ 2) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hsp := qPochhammerInf_split q hQ1 n
  have hpow : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by rw [← pow_mul, ← pow_succ']
  rw [hpow] at hsp
  rw [qPochhammer_even_odd, hsp]; ring

private theorem qPochhammer_even_inf_even {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ) :
    qPochhammer q q (2 * i) * qPochhammerInf (q ^ (2 * i + 2)) (q ^ 2) =
      qPochhammer q (q ^ 2) i * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hsp := qPochhammerInf_split (q ^ 2) hQ1 i
  have hpow : q ^ 2 * (q ^ 2) ^ i = q ^ (2 * i + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow] at hsp
  rw [qPochhammer_even_odd, hsp]; ring

private theorem qPochhammer_odd_inf_even {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ) :
    qPochhammer q q (2 * i + 1) * qPochhammerInf (q ^ (2 * i + 2)) (q ^ 2) =
      qPochhammer q (q ^ 2) (i + 1) * qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hsp := qPochhammerInf_split (q ^ 2) hQ1 i
  have hpow : q ^ 2 * (q ^ 2) ^ i = q ^ (2 * i + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow] at hsp
  rw [qPochhammer_odd_split, hsp]; ring

private theorem qPochhammer_neg_over_odd {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer (-q) q n / (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1)) =
      qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) / qPochhammer q q n := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hmq_ne : qPochhammerInf (-q) q ≠ 0 := by
    apply qPochhammerInf_ne_zero hq
    intro k hk
    have h1 : ‖-q * q ^ k‖ = 1 := by rw [hk, norm_one]
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    linarith
  have hne1 : qPochhammer q q (2 * n + 1) ≠ 0 := qPochhammer_self_ne_zero hq (2 * n + 1)
  have hne2 : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq n
  rw [div_eq_div_iff (mul_ne_zero hmq_ne hne1) hne2]
  have hsp := qPochhammerInf_split q hQ1 (n + 1)
  have hpow : q * (q ^ 2) ^ (n + 1) = q ^ (2 * n + 3) := by
    rw [← pow_mul, ← pow_succ']
    exact congrArg (q ^ ·) (by omega)
  rw [hpow] at hsp
  have heu := euler_product_odd hq
  rw [qPochhammer_neg_mul_self, qPochhammer_odd_split]
  calc
    qPochhammer (q ^ 2) (q ^ 2) n
      = 1 * qPochhammer (q ^ 2) (q ^ 2) n := (one_mul _).symm
    _ = (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) *
          qPochhammer (q ^ 2) (q ^ 2) n := by rw [heu]
    _ = qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) *
          (qPochhammerInf (-q) q *
            (qPochhammer q (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) n)) := by
          rw [hsp]; ring

private theorem two_mul_choose_two_add_self (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega

private theorem qPochhammerInf_odd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q (q ^ 2) ≠ 0 := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  apply qPochhammerInf_ne_zero hQ1
  intro k hk
  have h1 : ‖q * (q ^ 2) ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_pow, norm_pow, ← pow_mul, ← pow_succ'] at h1
  have hlt : ‖q‖ ^ (2 * k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  linarith

private theorem qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    qPochhammerInf (q ^ a) q ≠ 0 := by
  apply qPochhammerInf_ne_zero hq
  intro k hk
  have h1 : ‖q ^ a * q ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_pow, norm_pow, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private theorem qPochhammerInf_pow_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    qPochhammerInf (q ^ a) (q ^ 2) ≠ 0 := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  apply qPochhammerInf_ne_zero hQ1
  intro k hk
  have h1 : ‖q ^ a * (q ^ 2) ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + 2 * k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private theorem qPochhammerInf_neg_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q ≠ 0 := by
  apply qPochhammerInf_ne_zero hq
  intro k hk
  have h1 : ‖-q * q ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_neg, norm_pow, ← pow_succ'] at h1
  have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  linarith

private theorem qPochhammerInf_neg_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    qPochhammerInf (-(q ^ a)) q ≠ 0 := by
  apply qPochhammerInf_ne_zero hq
  intro k hk
  have h1 : ‖-(q ^ a) * q ^ k‖ = 1 := by rw [hk, norm_one]
  rw [norm_mul, norm_neg, norm_pow, norm_pow, ← pow_add] at h1
  have hlt : ‖q‖ ^ (a + k) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

private theorem chi0_rel_aux {q : ℂ} (hq : ‖q‖ < 1) :
    chi0 q = 2 * F0 q - phi0 (-q) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hq_inf : qPochhammerInf q q ≠ 0 := qPochhammerInf_self_ne_zero hq
  have hodd_inf : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_odd_ne_zero hq
  have hev_inf : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ1
  have hmq_inf : qPochhammerInf (-q) q ≠ 0 := qPochhammerInf_neg_ne_zero hq
  obtain ⟨M1, hM1pos, hM1⟩ := qPochhammer_self_inv_norm_bdd hq
  obtain ⟨M2, hM2pos, hM2⟩ := qPochhammer_self_inv_norm_bdd hQ1
  obtain ⟨M3, hM3pos, hM3⟩ := qPochhammer_norm_bdd q hq
  obtain ⟨M4, hM4pos, hM4⟩ := qPochhammer_norm_bdd (-q) hq
  have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hgeom_prod : Summable (fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg q) _)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _)
  -- Step 1: χ₀(q) / (q)_∞ = ∑_m (q^m / (q)_m) * E(q^{m+1})
  let f1 : ℕ → ℕ → ℂ := fun n m ↦
    q ^ (n + (n + 1) * m) / (qPochhammer q q (2 * n) * qPochhammer q q m)
  have hsum_f1 : Summable (fun p : ℕ × ℕ ↦ f1 p.1 p.2) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        (hgeom_prod.mul_left (M1 * M1)))
    simp only [f1, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hle : p.1 + p.2 ≤ p.1 + (p.1 + 1) * p.2 := by nlinarith
    have hqp : ‖q‖ ^ (p.1 + (p.1 + 1) * p.2) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    have hb : ‖(qPochhammer q q (2 * p.1))⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖ ≤ M1 * M1 :=
      mul_le_mul (hM1 (2 * p.1)) (hM1 p.2) (norm_nonneg _) hM1pos.le
    calc
      ‖q‖ ^ (p.1 + (p.1 + 1) * p.2) *
          (‖(qPochhammer q q (2 * p.1))⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖)
        ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M1 * M1) :=
            mul_le_mul hqp hb (by positivity) (by positivity)
      _ = (M1 * M1) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
  have hf1_m : ∀ n : ℕ,
      ∑' m : ℕ, f1 n m = q ^ n * qPochhammer q q n / (qPochhammer q q (2 * n) * qPochhammerInf q q) := by
    intro n
    have hterm : ∀ m : ℕ,
        f1 n m = (q ^ n / qPochhammer q q (2 * n)) * ((q ^ (n + 1)) ^ m / qPochhammer q q m) := by
      intro m
      simp only [f1]
      rw [← pow_mul, pow_add]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, euler_one hq (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]
    have hsp := qPochhammerInf_split q hq n
    rw [← pow_succ'] at hsp
    have hne1 := qPochhammer_self_ne_zero hq (2 * n)
    have hne2 := qPochhammerInf_pow_ne_zero hq (a := n + 1) (by omega)
    have hne3 := qPochhammer_self_ne_zero hq n
    rw [hsp]
    field_simp [hne1, hne2, hne3]
  have hf1_n : ∀ m : ℕ,
      ∑' n : ℕ, f1 n m = q ^ m / qPochhammer q q m * evenPart q (q ^ (m + 1)) := by
    intro m
    unfold evenPart
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [f1]
    have hpow : q ^ (n + (n + 1) * m) = q ^ m * (q ^ (m + 1)) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow]
    ring
  have hstar : chi0 q / qPochhammerInf q q =
      ∑' m : ℕ, q ^ m / qPochhammer q q m * evenPart q (q ^ (m + 1)) := by
    have hcomm := tsum_comm_of_summable_prod hsum_f1
    have hL : (∑' n : ℕ, ∑' m : ℕ, f1 n m) = chi0 q / qPochhammerInf q q := by
      rw [tsum_congr hf1_m, (chi0_dual hq).2.1, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      ring
    have hR : (∑' m : ℕ, ∑' n : ℕ, f1 n m) =
        ∑' m : ℕ, q ^ m / qPochhammer q q m * evenPart q (q ^ (m + 1)) :=
      tsum_congr hf1_n
    rw [← hL, hcomm, hR]
  -- Summability of m-series to split into even and odd m
  have hsum_m : Summable (fun m : ℕ ↦ q ^ m / qPochhammer q q m * evenPart q (q ^ (m + 1))) := by
    have hE_bdd : ∀ m : ℕ, ‖evenPart q (q ^ (m + 1))‖ ≤ M1 / (1 - ‖q‖) := by
      intro m
      have hterm_s : Summable (fun n : ℕ ↦ M1 * ‖q‖ ^ n) := hgeom.mul_left M1
      have hle_n : ∀ n : ℕ, ‖(q ^ (m + 1)) ^ n / qPochhammer q q (2 * n)‖ ≤ M1 * ‖q‖ ^ n := by
        intro n
        rw [div_eq_mul_inv, norm_mul, norm_pow, norm_pow, ← pow_mul]
        have hqp : ‖q‖ ^ ((m + 1) * n) ≤ ‖q‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
        calc
          ‖q‖ ^ ((m + 1) * n) * ‖(qPochhammer q q (2 * n))⁻¹‖
            ≤ ‖q‖ ^ n * M1 := mul_le_mul hqp (hM1 (2 * n)) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
          _ = M1 * ‖q‖ ^ n := mul_comm _ _
      have hs : Summable (fun n : ℕ ↦ (q ^ (m + 1)) ^ n / qPochhammer q q (2 * n)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n hterm_s)
      calc
        ‖evenPart q (q ^ (m + 1))‖
          ≤ ∑' n : ℕ, ‖(q ^ (m + 1)) ^ n / qPochhammer q q (2 * n)‖ := norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' n : ℕ, M1 * ‖q‖ ^ n := hs.norm.tsum_le_tsum hle_n hterm_s
        _ = M1 * (1 - ‖q‖)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
        _ = M1 / (1 - ‖q‖) := by rw [div_eq_mul_inv]
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hgeom.mul_left (M1 * (M1 / (1 - ‖q‖)))))
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : 0 < 1 - ‖q‖ := by linarith
    have hb : ‖(qPochhammer q q m)⁻¹‖ * ‖evenPart q (q ^ (m + 1))‖ ≤ M1 * (M1 / (1 - ‖q‖)) :=
      mul_le_mul (hM1 m) (hE_bdd m) (norm_nonneg _) hM1pos.le
    calc
      ‖q‖ ^ m * ‖(qPochhammer q q m)⁻¹‖ * ‖evenPart q (q ^ (m + 1))‖
        = ‖q‖ ^ m * (‖(qPochhammer q q m)⁻¹‖ * ‖evenPart q (q ^ (m + 1))‖) := by ring
      _ ≤ ‖q‖ ^ m * (M1 * (M1 / (1 - ‖q‖))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg q) m)
      _ = M1 * (M1 / (1 - ‖q‖)) * ‖q‖ ^ m := mul_comm _ _
  have hsplit := tsum_even_add_odd
    (f := fun m : ℕ ↦ q ^ m / qPochhammer q q m * evenPart q (q ^ (m + 1)))
    (hsum_m.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
    (hsum_m.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
  -- Step 2: Even part = F₀(q) / (q)_∞
  have heven_part :
      ∑' n : ℕ, q ^ (2 * n) / qPochhammer q q (2 * n) * evenPart q (q ^ (2 * n + 1)) =
        F0 q / qPochhammerInf q q := by
    let g : ℕ → ℕ → ℂ := fun n i ↦
      q ^ (2 * i ^ 2 + 2 * n * (i + 1)) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i))
    have hsum_g : Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
          (hgeom_prod.mul_left (M2 * M1)))
      simp only [g, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
      have hle : p.1 + p.2 ≤ 2 * p.2 ^ 2 + 2 * p.1 * (p.2 + 1) := by nlinarith
      have hqp : ‖q‖ ^ (2 * p.2 ^ 2 + 2 * p.1 * (p.2 + 1)) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
      have hb : ‖(qPochhammer (q ^ 2) (q ^ 2) p.1)⁻¹‖ * ‖(qPochhammer q q (2 * p.2))⁻¹‖ ≤ M2 * M1 :=
        mul_le_mul (hM2 p.1) (hM1 (2 * p.2)) (norm_nonneg _) hM2pos.le
      calc
        ‖q‖ ^ (2 * p.2 ^ 2 + 2 * p.1 * (p.2 + 1)) *
            (‖(qPochhammer (q ^ 2) (q ^ 2) p.1)⁻¹‖ * ‖(qPochhammer q q (2 * p.2))⁻¹‖)
          ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M2 * M1) :=
              mul_le_mul hqp hb (by positivity) (by positivity)
        _ = (M2 * M1) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
    have hg_i : ∀ n : ℕ,
        q ^ (2 * n) / qPochhammer q q (2 * n) * evenPart q (q ^ (2 * n + 1)) =
          (1 / qPochhammerInf q (q ^ 2)) * ∑' i : ℕ, g n i := by
      intro n
      have hx : ‖q ^ (2 * n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [(evenPart_oddPart_eq hq hx).1, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      simp only [g]
      have hpow : q ^ (2 * n) * (q ^ (i * (2 * i - 1)) * (q ^ (2 * n + 1)) ^ i) =
          q ^ (2 * i ^ 2 + 2 * n * (i + 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        cases i with
        | zero => simp
        | succ k =>
          have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [hsub]; ring
      have hrel := qPochhammer_even_inf_odd hq n
      have hne1 := qPochhammer_self_ne_zero hq (2 * n)
      have hne3 := qPochhammer_self_ne_zero hQ1 n
      have hne4 := qPochhammerInf_pow_sq_ne_zero hq (a := 2 * n + 1) (by omega)
      have hquot : q ^ (2 * n) / qPochhammer q q (2 * n) * (1 / qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2)) =
          (1 / qPochhammerInf q (q ^ 2)) * (q ^ (2 * n) / qPochhammer (q ^ 2) (q ^ 2) n) := by
        field_simp [hne1, hne3, hne4, hodd_inf]
        linear_combination -q ^ (2 * n) * hrel
      rw [hquot]
      calc
        1 / qPochhammerInf q (q ^ 2) * (q ^ (2 * n) / qPochhammer (q ^ 2) (q ^ 2) n) *
            (q ^ (i * (2 * i - 1)) * (q ^ (2 * n + 1)) ^ i / qPochhammer q q (2 * i))
          = 1 / qPochhammerInf q (q ^ 2) *
              (q ^ (2 * n) * (q ^ (i * (2 * i - 1)) * (q ^ (2 * n + 1)) ^ i) /
                (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i))) := by ring
        _ = 1 / qPochhammerInf q (q ^ 2) *
              (q ^ (2 * i ^ 2 + 2 * n * (i + 1)) /
                (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i))) := by rw [hpow]
    have hg_n : ∀ i : ℕ,
        ∑' n : ℕ, g n i =
          q ^ (2 * i ^ 2) / (qPochhammer q (q ^ 2) i * qPochhammerInf (q ^ 2) (q ^ 2)) := by
      intro i
      have hterm : ∀ n : ℕ,
          g n i = (q ^ (2 * i ^ 2) / qPochhammer q q (2 * i)) *
            ((q ^ (2 * i + 2)) ^ n / qPochhammer (q ^ 2) (q ^ 2) n) := by
        intro n
        simp only [g]
        have hpow : q ^ (2 * i ^ 2 + 2 * n * (i + 1)) = q ^ (2 * i ^ 2) * (q ^ (2 * i + 2)) ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [hpow]
        ring
      simp_rw [hterm]
      rw [tsum_mul_left,
        euler_one hQ1 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]
      have hrel := qPochhammer_even_inf_even hq i
      have hne1 := qPochhammer_self_ne_zero hq (2 * i)
      have hne2 := qPochhammerInf_pow_sq_ne_zero hq (a := 2 * i + 2) (by omega)
      have hne3 : qPochhammer q (q ^ 2) i ≠ 0 := by
        intro h0; apply hodd_inf; rw [qPochhammerInf_split q hQ1 i, h0, zero_mul]
      field_simp [hne1, hne2, hne3, hev_inf]
      rw [mul_assoc (q ^ (2 * i ^ 2)), mul_assoc (q ^ (2 * i ^ 2)), hrel]
    rw [tsum_congr hg_i, tsum_mul_left, tsum_comm_of_summable_prod hsum_g, tsum_congr hg_n]
    unfold F0
    rw [qPochhammerInf_even_odd hq, ← tsum_mul_left,
      div_eq_mul_inv (∑' i : ℕ, q ^ (2 * i ^ 2) / qPochhammer q (q ^ 2) i), ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    rw [mul_inv]; ring
  -- Step 3: Odd part = (1/2) * ((χ₀(q) - 1) / (q)_∞) + (1/2) * ((1 - φ₀(-q)) / (q)_∞)
  have hodd_part :
      ∑' n : ℕ, q ^ (2 * n + 1) / qPochhammer q q (2 * n + 1) * evenPart q (q ^ (2 * n + 2)) =
        (1 / 2) * ((chi0 q - 1) / qPochhammerInf q q) +
          (1 / 2) * ((1 - phi0 (-q)) / qPochhammerInf q q) := by
    have hterm_odd : ∀ n : ℕ,
        q ^ (2 * n + 1) / qPochhammer q q (2 * n + 1) * evenPart q (q ^ (2 * n + 2)) =
          (1 / 2) * (q ^ (2 * n + 1) * qPochhammer q q n /
            (qPochhammer q q (2 * n + 1) * qPochhammerInf q q)) +
          (1 / 2) * (q ^ (2 * n + 1) * qPochhammer (-q) q n /
            (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1))) := by
      intro n
      have hy : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      have hsq := (evenPart_oddPart_sq hq hy).1
      have hp2 : (q ^ (n + 1)) ^ 2 = q ^ (2 * n + 2) := by
        rw [← pow_mul]; congr 1; omega
      rw [hp2] at hsq
      rw [hsq]
      have hsp1 := qPochhammerInf_split q hq n
      rw [← pow_succ'] at hsp1
      have hsp2 := qPochhammerInf_split (-q) hq n
      have hnegp : (-q) * q ^ n = -(q ^ (n + 1)) := by rw [neg_mul, ← pow_succ']
      rw [hnegp] at hsp2
      have hne1 := qPochhammerInf_pow_ne_zero hq (a := n + 1) (by omega)
      have hne2 := qPochhammerInf_neg_pow_ne_zero hq (a := n + 1) (by omega)
      have hne3 := qPochhammer_self_ne_zero hq (2 * n + 1)
      have h1 : 1 / qPochhammerInf (q ^ (n + 1)) q = qPochhammer q q n / qPochhammerInf q q := by
        have hne_n := qPochhammer_self_ne_zero hq n
        rw [hsp1]; field_simp [hne1, hne_n]
      have h2 : 1 / qPochhammerInf (-(q ^ (n + 1))) q =
          qPochhammer (-q) q n / qPochhammerInf (-q) q := by
        have hne_mn : qPochhammer (-q) q n ≠ 0 := by
          intro h0; apply hmq_inf; rw [hsp2, h0, zero_mul]
        rw [hsp2]; field_simp [hne2, hne_mn]
      rw [h1, h2]
      field_simp [hne3, hq_inf, hmq_inf]
    have hsum_A : Summable (fun n : ℕ ↦
        (1 / 2 : ℂ) * (q ^ (2 * n + 1) * qPochhammer q q n /
          (qPochhammer q q (2 * n + 1) * qPochhammerInf q q))) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hgeom.mul_left ((1 / 2) * (M3 * (M1 * ‖(qPochhammerInf q q)⁻¹‖)))))
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, h12, mul_assoc (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hb1 : ‖q‖ ^ (2 * n + 1) * ‖qPochhammer q q n‖ ≤ ‖q‖ ^ n * M3 :=
        mul_le_mul hqp (hM3 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      have hb2 : ‖(qPochhammer q q (2 * n + 1))⁻¹‖ * ‖(qPochhammerInf q q)⁻¹‖ ≤
          M1 * ‖(qPochhammerInf q q)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (hM1 (2 * n + 1)) (norm_nonneg _)
      have hb := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      linarith
    have hsum_B : Summable (fun n : ℕ ↦
        (1 / 2 : ℂ) * (q ^ (2 * n + 1) * qPochhammer (-q) q n /
          (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1)))) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hgeom.mul_left ((1 / 2) * (M4 * (‖(qPochhammerInf (-q) q)⁻¹‖ * M1)))))
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, h12, mul_assoc (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have hqp : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hb1 : ‖q‖ ^ (2 * n + 1) * ‖qPochhammer (-q) q n‖ ≤ ‖q‖ ^ n * M4 :=
        mul_le_mul hqp (hM4 n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
      have hb2 : ‖(qPochhammerInf (-q) q)⁻¹‖ * ‖(qPochhammer q q (2 * n + 1))⁻¹‖ ≤
          ‖(qPochhammerInf (-q) q)⁻¹‖ * M1 :=
        mul_le_mul_of_nonneg_left (hM1 (2 * n + 1)) (norm_nonneg _)
      have hb := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      linarith
    rw [tsum_congr hterm_odd, hsum_A.tsum_add hsum_B]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [tsum_mul_left, (chi0_dual hq).2.2.1]
      refine congrArg ((1 / 2 : ℂ) * ·) ?_
      rw [div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_; ring
    · -- Second odd term via euler_two in base q^2 and Fubini
      rw [tsum_mul_left]
      refine congrArg ((1 / 2 : ℂ) * ·) ?_
      let h : ℕ → ℕ → ℂ := fun n m ↦
        (-1 : ℂ) ^ m * q ^ ((m + 1) ^ 2 + n * (2 * m + 2)) /
          (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m)
      have hsum_h : Summable (fun p : ℕ × ℕ ↦ h p.1 p.2) := by
        refine Summable.of_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
            (hgeom_prod.mul_left (M1 * M2)))
        simp only [h, div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul]
        have hle : p.1 + p.2 ≤ (p.2 + 1) ^ 2 + p.1 * (2 * p.2 + 2) := by nlinarith
        have hqp : ‖q‖ ^ ((p.2 + 1) ^ 2 + p.1 * (2 * p.2 + 2)) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
          rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
        have hb : ‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer (q ^ 2) (q ^ 2) p.2)⁻¹‖ ≤ M1 * M2 :=
          mul_le_mul (hM1 p.1) (hM2 p.2) (norm_nonneg _) hM1pos.le
        calc
          ‖q‖ ^ ((p.2 + 1) ^ 2 + p.1 * (2 * p.2 + 2)) *
              (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer (q ^ 2) (q ^ 2) p.2)⁻¹‖)
            ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M1 * M2) :=
                mul_le_mul hqp hb (by positivity) (by positivity)
          _ = (M1 * M2) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
      have hh_m : ∀ n : ℕ,
          q ^ (2 * n + 1) * qPochhammer (-q) q n /
            (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1)) = ∑' m : ℕ, h n m := by
        intro n
        rw [mul_div_assoc, qPochhammer_neg_over_odd hq n]
        have he2 := (euler_two hQ1 (-(q ^ (2 * n + 3)))).symm
        rw [neg_neg] at he2
        rw [he2, div_eq_mul_inv (∑' _, _), ← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        simp only [h]
        rw [neg_pow (q ^ (2 * n + 3)) m, ← pow_mul, ← pow_mul]
        have hexp : q ^ (2 * n + 1) * (q ^ (2 * m.choose 2) * q ^ ((2 * n + 3) * m)) =
            q ^ ((m + 1) ^ 2 + n * (2 * m + 2)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          have hch := two_mul_choose_two_add_self m
          have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          have hm1 : (2 * n + 3) * m = 2 * n * m + 3 * m := by ring
          have hm2 : n * (2 * m + 2) = 2 * n * m + 2 * n := by ring
          omega
        calc
          q ^ (2 * n + 1) *
              (q ^ (2 * m.choose 2) / qPochhammer (q ^ 2) (q ^ 2) m *
                ((-1 : ℂ) ^ m * q ^ ((2 * n + 3) * m)) * (qPochhammer q q n)⁻¹)
            = (-1 : ℂ) ^ m * (q ^ (2 * n + 1) * (q ^ (2 * m.choose 2) * q ^ ((2 * n + 3) * m))) /
                (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m) := by
                rw [← div_eq_mul_inv]; ring
          _ = (-1 : ℂ) ^ m * q ^ ((m + 1) ^ 2 + n * (2 * m + 2)) /
                (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m) := by rw [hexp]
      have hh_n : ∀ m : ℕ,
          ∑' n : ℕ, h n m =
            (-1 : ℂ) ^ m * q ^ ((m + 1) ^ 2) * qPochhammer q (q ^ 2) (m + 1) /
              qPochhammerInf q q := by
        intro m
        have hterm : ∀ n : ℕ,
            h n m = ((-1 : ℂ) ^ m * q ^ ((m + 1) ^ 2) / qPochhammer (q ^ 2) (q ^ 2) m) *
              ((q ^ (2 * m + 2)) ^ n / qPochhammer q q n) := by
          intro n
          simp only [h]
          rw [← pow_mul, mul_comm (2 * m + 2) n, pow_add]
          ring
        simp_rw [hterm]
        rw [tsum_mul_left,
          euler_one hq (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]
        have hsp := qPochhammerInf_split q hq (2 * m + 1)
        have hp : q * q ^ (2 * m + 1) = q ^ (2 * m + 2) := by rw [← pow_succ']
        rw [hp, qPochhammer_odd_split] at hsp
        have hne1 := qPochhammer_self_ne_zero hQ1 m
        have hne2 := qPochhammerInf_pow_ne_zero hq (a := 2 * m + 2) (by omega)
        field_simp [hne1, hne2, hq_inf]
        rw [hsp]; ring
      rw [tsum_congr hh_m, tsum_comm_of_summable_prod hsum_h, tsum_congr hh_n,
        ← phi0_closing hq, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_; rw [div_eq_mul_inv]
  rw [← hstar, heven_part, hodd_part] at hsplit
  have hclr : chi0 q = F0 q + (1 / 2) * (chi0 q - 1) + (1 / 2) * (1 - phi0 (-q)) := by
    apply mul_right_cancel₀ (inv_ne_zero hq_inf)
    calc
      chi0 q * (qPochhammerInf q q)⁻¹
        = chi0 q / qPochhammerInf q q := (div_eq_mul_inv _ _).symm
      _ = F0 q / qPochhammerInf q q +
            (1 / 2 * ((chi0 q - 1) / qPochhammerInf q q) +
              1 / 2 * ((1 - phi0 (-q)) / qPochhammerInf q q)) := hsplit.symm
      _ = (F0 q + 1 / 2 * (chi0 q - 1) + 1 / 2 * (1 - phi0 (-q))) * (qPochhammerInf q q)⁻¹ := by
            field_simp [hq_inf]; ring
  linear_combination 2 * hclr

private theorem chi1_rel_aux {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    chi1 q = 2 * F1 q + q⁻¹ * phi1 (-q) := by
  have hQ1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hq_inf : qPochhammerInf q q ≠ 0 := qPochhammerInf_self_ne_zero hq1
  have hodd_inf : qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_odd_ne_zero hq1
  have hev_inf : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ1
  have hmq_inf : qPochhammerInf (-q) q ≠ 0 := qPochhammerInf_neg_ne_zero hq1
  obtain ⟨M1, hM1pos, hM1⟩ := qPochhammer_self_inv_norm_bdd hq1
  obtain ⟨M2, hM2pos, hM2⟩ := qPochhammer_self_inv_norm_bdd hQ1
  obtain ⟨M3, hM3pos, hM3⟩ := qPochhammer_norm_bdd q hq1
  obtain ⟨M4, hM4pos, hM4⟩ := qPochhammer_norm_bdd (-q) hq1
  have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq1
  have hgeom_prod : Summable (fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg q) _)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _)
  -- Step 1: χ₁(q) / (q)_∞ = ∑_m (q^m / (q)_m) * O(q^{m+1})
  let f1 : ℕ → ℕ → ℂ := fun n m ↦
    q ^ (n + (n + 1) * m) / (qPochhammer q q (2 * n + 1) * qPochhammer q q m)
  have hsum_f1 : Summable (fun p : ℕ × ℕ ↦ f1 p.1 p.2) := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        (hgeom_prod.mul_left (M1 * M1)))
    simp only [f1, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    have hle : p.1 + p.2 ≤ p.1 + (p.1 + 1) * p.2 := by nlinarith
    have hqp : ‖q‖ ^ (p.1 + (p.1 + 1) * p.2) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle
    have hb : ‖(qPochhammer q q (2 * p.1 + 1))⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖ ≤ M1 * M1 :=
      mul_le_mul (hM1 (2 * p.1 + 1)) (hM1 p.2) (norm_nonneg _) hM1pos.le
    calc
      ‖q‖ ^ (p.1 + (p.1 + 1) * p.2) *
          (‖(qPochhammer q q (2 * p.1 + 1))⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖)
        ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M1 * M1) :=
            mul_le_mul hqp hb (by positivity) (by positivity)
      _ = (M1 * M1) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
  have hf1_m : ∀ n : ℕ,
      ∑' m : ℕ, f1 n m =
        q ^ n * qPochhammer q q n / (qPochhammer q q (2 * n + 1) * qPochhammerInf q q) := by
    intro n
    have hterm : ∀ m : ℕ,
        f1 n m = (q ^ n / qPochhammer q q (2 * n + 1)) * ((q ^ (n + 1)) ^ m / qPochhammer q q m) := by
      intro m
      simp only [f1]
      rw [← pow_mul, pow_add]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, euler_one hq1 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega))]
    have hsp := qPochhammerInf_split q hq1 n
    rw [← pow_succ'] at hsp
    have hne1 := qPochhammer_self_ne_zero hq1 (2 * n + 1)
    have hne2 := qPochhammerInf_pow_ne_zero hq1 (a := n + 1) (by omega)
    have hne3 := qPochhammer_self_ne_zero hq1 n
    rw [hsp]
    field_simp [hne1, hne2, hne3]
  have hf1_n : ∀ m : ℕ,
      ∑' n : ℕ, f1 n m = q ^ m / qPochhammer q q m * oddPart q (q ^ (m + 1)) := by
    intro m
    unfold oddPart
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [f1]
    have hpow : q ^ (n + (n + 1) * m) = q ^ m * (q ^ (m + 1)) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow]
    ring
  have hstar : chi1 q / qPochhammerInf q q =
      ∑' m : ℕ, q ^ m / qPochhammer q q m * oddPart q (q ^ (m + 1)) := by
    have hcomm := tsum_comm_of_summable_prod hsum_f1
    have hL : (∑' n : ℕ, ∑' m : ℕ, f1 n m) = chi1 q / qPochhammerInf q q := by
      rw [tsum_congr hf1_m, (chi0_dual hq1).2.2.2, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      ring
    have hR : (∑' m : ℕ, ∑' n : ℕ, f1 n m) =
        ∑' m : ℕ, q ^ m / qPochhammer q q m * oddPart q (q ^ (m + 1)) :=
      tsum_congr hf1_n
    rw [← hL, hcomm, hR]
  have hsum_m : Summable (fun m : ℕ ↦ q ^ m / qPochhammer q q m * oddPart q (q ^ (m + 1))) := by
    have hO_bdd : ∀ m : ℕ, ‖oddPart q (q ^ (m + 1))‖ ≤ M1 / (1 - ‖q‖) := by
      intro m
      have hterm_s : Summable (fun n : ℕ ↦ M1 * ‖q‖ ^ n) := hgeom.mul_left M1
      have hle_n : ∀ n : ℕ, ‖(q ^ (m + 1)) ^ n / qPochhammer q q (2 * n + 1)‖ ≤ M1 * ‖q‖ ^ n := by
        intro n
        rw [div_eq_mul_inv, norm_mul, norm_pow, norm_pow, ← pow_mul]
        have hqp : ‖q‖ ^ ((m + 1) * n) ≤ ‖q‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)
        calc
          ‖q‖ ^ ((m + 1) * n) * ‖(qPochhammer q q (2 * n + 1))⁻¹‖
            ≤ ‖q‖ ^ n * M1 :=
              mul_le_mul hqp (hM1 (2 * n + 1)) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
          _ = M1 * ‖q‖ ^ n := mul_comm _ _
      have hs : Summable (fun n : ℕ ↦ (q ^ (m + 1)) ^ n / qPochhammer q q (2 * n + 1)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n hterm_s)
      calc
        ‖oddPart q (q ^ (m + 1))‖
          ≤ ∑' n : ℕ, ‖(q ^ (m + 1)) ^ n / qPochhammer q q (2 * n + 1)‖ :=
            norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' n : ℕ, M1 * ‖q‖ ^ n := hs.norm.tsum_le_tsum hle_n hterm_s
        _ = M1 * (1 - ‖q‖)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq1]
        _ = M1 / (1 - ‖q‖) := by rw [div_eq_mul_inv]
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hgeom.mul_left (M1 * (M1 / (1 - ‖q‖)))))
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
    have hb : ‖(qPochhammer q q m)⁻¹‖ * ‖oddPart q (q ^ (m + 1))‖ ≤ M1 * (M1 / (1 - ‖q‖)) :=
      mul_le_mul (hM1 m) (hO_bdd m) (norm_nonneg _) hM1pos.le
    calc
      ‖q‖ ^ m * ‖(qPochhammer q q m)⁻¹‖ * ‖oddPart q (q ^ (m + 1))‖
        = ‖q‖ ^ m * (‖(qPochhammer q q m)⁻¹‖ * ‖oddPart q (q ^ (m + 1))‖) := by ring
      _ ≤ ‖q‖ ^ m * (M1 * (M1 / (1 - ‖q‖))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg q) m)
      _ = M1 * (M1 / (1 - ‖q‖)) * ‖q‖ ^ m := mul_comm _ _
  have hsplit := tsum_even_add_odd
    (f := fun m : ℕ ↦ q ^ m / qPochhammer q q m * oddPart q (q ^ (m + 1)))
    (hsum_m.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega))
    (hsum_m.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
  -- Step 2: Even part = F₁(q) / (q)_∞
  have heven_part :
      ∑' n : ℕ, q ^ (2 * n) / qPochhammer q q (2 * n) * oddPart q (q ^ (2 * n + 1)) =
        F1 q / qPochhammerInf q q := by
    let g : ℕ → ℕ → ℂ := fun n i ↦
      q ^ (2 * i ^ 2 + 2 * i + 2 * n * (i + 1)) /
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i + 1))
    have hsum_g : Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
          (hgeom_prod.mul_left (M2 * M1)))
      simp only [g, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
      have hle : p.1 + p.2 ≤ 2 * p.2 ^ 2 + 2 * p.2 + 2 * p.1 * (p.2 + 1) := by nlinarith
      have hqp : ‖q‖ ^ (2 * p.2 ^ 2 + 2 * p.2 + 2 * p.1 * (p.2 + 1)) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle
      have hb : ‖(qPochhammer (q ^ 2) (q ^ 2) p.1)⁻¹‖ *
          ‖(qPochhammer q q (2 * p.2 + 1))⁻¹‖ ≤ M2 * M1 :=
        mul_le_mul (hM2 p.1) (hM1 (2 * p.2 + 1)) (norm_nonneg _) hM2pos.le
      calc
        ‖q‖ ^ (2 * p.2 ^ 2 + 2 * p.2 + 2 * p.1 * (p.2 + 1)) *
            (‖(qPochhammer (q ^ 2) (q ^ 2) p.1)⁻¹‖ * ‖(qPochhammer q q (2 * p.2 + 1))⁻¹‖)
          ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M2 * M1) :=
              mul_le_mul hqp hb (by positivity) (by positivity)
        _ = (M2 * M1) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
    have hg_i : ∀ n : ℕ,
        q ^ (2 * n) / qPochhammer q q (2 * n) * oddPart q (q ^ (2 * n + 1)) =
          (1 / qPochhammerInf q (q ^ 2)) * ∑' i : ℕ, g n i := by
      intro n
      have hx : ‖q ^ (2 * n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
      rw [(evenPart_oddPart_eq hq1 hx).2, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      simp only [g]
      have hpow : q ^ (2 * n) * (q ^ (i * (2 * i + 1)) * (q ^ (2 * n + 1)) ^ i) =
          q ^ (2 * i ^ 2 + 2 * i + 2 * n * (i + 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have hrel := qPochhammer_even_inf_odd hq1 n
      have hne1 := qPochhammer_self_ne_zero hq1 (2 * n)
      have hne3 := qPochhammer_self_ne_zero hQ1 n
      have hne4 := qPochhammerInf_pow_sq_ne_zero hq1 (a := 2 * n + 1) (by omega)
      have hquot : q ^ (2 * n) / qPochhammer q q (2 * n) *
            (1 / qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2)) =
          (1 / qPochhammerInf q (q ^ 2)) * (q ^ (2 * n) / qPochhammer (q ^ 2) (q ^ 2) n) := by
        field_simp [hne1, hne3, hne4, hodd_inf]
        linear_combination -q ^ (2 * n) * hrel
      rw [hquot]
      calc
        1 / qPochhammerInf q (q ^ 2) * (q ^ (2 * n) / qPochhammer (q ^ 2) (q ^ 2) n) *
            (q ^ (i * (2 * i + 1)) * (q ^ (2 * n + 1)) ^ i / qPochhammer q q (2 * i + 1))
          = 1 / qPochhammerInf q (q ^ 2) *
              (q ^ (2 * n) * (q ^ (i * (2 * i + 1)) * (q ^ (2 * n + 1)) ^ i) /
                (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i + 1))) := by ring
        _ = 1 / qPochhammerInf q (q ^ 2) *
              (q ^ (2 * i ^ 2 + 2 * i + 2 * n * (i + 1)) /
                (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer q q (2 * i + 1))) := by rw [hpow]
    have hg_n : ∀ i : ℕ,
        ∑' n : ℕ, g n i =
          q ^ (2 * i ^ 2 + 2 * i) /
            (qPochhammer q (q ^ 2) (i + 1) * qPochhammerInf (q ^ 2) (q ^ 2)) := by
      intro i
      have hterm : ∀ n : ℕ,
          g n i = (q ^ (2 * i ^ 2 + 2 * i) / qPochhammer q q (2 * i + 1)) *
            ((q ^ (2 * i + 2)) ^ n / qPochhammer (q ^ 2) (q ^ 2) n) := by
        intro n
        simp only [g]
        have hpow : q ^ (2 * i ^ 2 + 2 * i + 2 * n * (i + 1)) =
            q ^ (2 * i ^ 2 + 2 * i) * (q ^ (2 * i + 2)) ^ n := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [hpow]
        ring
      simp_rw [hterm]
      rw [tsum_mul_left,
        euler_one hQ1 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega))]
      have hrel := qPochhammer_odd_inf_even hq1 i
      have hne1 := qPochhammer_self_ne_zero hq1 (2 * i + 1)
      have hne2 := qPochhammerInf_pow_sq_ne_zero hq1 (a := 2 * i + 2) (by omega)
      have hne3 : qPochhammer q (q ^ 2) (i + 1) ≠ 0 := by
        intro h0; apply hodd_inf; rw [qPochhammerInf_split q hQ1 (i + 1), h0, zero_mul]
      field_simp [hne1, hne2, hne3, hev_inf]
      rw [mul_assoc (q ^ (2 * i ^ 2 + 2 * i)), mul_assoc (q ^ (2 * i ^ 2 + 2 * i)), hrel]
    rw [tsum_congr hg_i, tsum_mul_left, tsum_comm_of_summable_prod hsum_g, tsum_congr hg_n]
    unfold F1
    rw [qPochhammerInf_even_odd hq1, ← tsum_mul_left,
      div_eq_mul_inv (∑' i : ℕ, q ^ (2 * i ^ 2 + 2 * i) / qPochhammer q (q ^ 2) (i + 1)),
      ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    rw [mul_inv]; ring
  -- Step 3: Odd part = (1/2) * (χ₁(q) / (q)_∞) + (1/2) * (q⁻¹ φ₁(-q) / (q)_∞)
  have hodd_part :
      ∑' n : ℕ, q ^ (2 * n + 1) / qPochhammer q q (2 * n + 1) * oddPart q (q ^ (2 * n + 2)) =
        (1 / 2) * (chi1 q / qPochhammerInf q q) +
          (1 / 2) * (q⁻¹ * phi1 (-q) / qPochhammerInf q q) := by
    have hterm_odd : ∀ n : ℕ,
        q ^ (2 * n + 1) / qPochhammer q q (2 * n + 1) * oddPart q (q ^ (2 * n + 2)) =
          (1 / 2) * (q ^ n * qPochhammer q q n /
            (qPochhammer q q (2 * n + 1) * qPochhammerInf q q)) -
          (1 / 2) * (q ^ n * qPochhammer (-q) q n /
            (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1))) := by
      intro n
      have hy : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
      have hsq := (evenPart_oddPart_sq hq1 hy).2
      have hp2 : (q ^ (n + 1)) ^ 2 = q ^ (2 * n + 2) := by
        rw [← pow_mul]; congr 1; omega
      rw [hp2] at hsq
      have hpow : q ^ (2 * n + 1) = q ^ n * q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hsp1 := qPochhammerInf_split q hq1 n
      rw [← pow_succ'] at hsp1
      have hsp2 := qPochhammerInf_split (-q) hq1 n
      have hnegp : (-q) * q ^ n = -(q ^ (n + 1)) := by rw [neg_mul, ← pow_succ']
      rw [hnegp] at hsp2
      have hne1 := qPochhammerInf_pow_ne_zero hq1 (a := n + 1) (by omega)
      have hne2 := qPochhammerInf_neg_pow_ne_zero hq1 (a := n + 1) (by omega)
      have hne3 := qPochhammer_self_ne_zero hq1 (2 * n + 1)
      have h1 : 1 / qPochhammerInf (q ^ (n + 1)) q = qPochhammer q q n / qPochhammerInf q q := by
        have hne_n := qPochhammer_self_ne_zero hq1 n
        rw [hsp1]; field_simp [hne1, hne_n]
      have h2 : 1 / qPochhammerInf (-(q ^ (n + 1))) q =
          qPochhammer (-q) q n / qPochhammerInf (-q) q := by
        have hne_mn : qPochhammer (-q) q n ≠ 0 := by
          intro h0; apply hmq_inf; rw [hsp2, h0, zero_mul]
        rw [hsp2]; field_simp [hne2, hne_mn]
      calc
        q ^ (2 * n + 1) / qPochhammer q q (2 * n + 1) * oddPart q (q ^ (2 * n + 2))
          = q ^ n / qPochhammer q q (2 * n + 1) * (q ^ (n + 1) * oddPart q (q ^ (2 * n + 2))) := by
              rw [hpow]; ring
        _ = q ^ n / qPochhammer q q (2 * n + 1) *
              ((1 / 2) * (qPochhammer q q n / qPochhammerInf q q -
                qPochhammer (-q) q n / qPochhammerInf (-q) q)) := by rw [hsq, h1, h2]
        _ = (1 / 2) * (q ^ n * qPochhammer q q n /
              (qPochhammer q q (2 * n + 1) * qPochhammerInf q q)) -
            (1 / 2) * (q ^ n * qPochhammer (-q) q n /
              (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1))) := by
              field_simp [hne3, hq_inf, hmq_inf]
    have hsum_A : Summable (fun n : ℕ ↦
        (1 / 2 : ℂ) * (q ^ n * qPochhammer q q n /
          (qPochhammer q q (2 * n + 1) * qPochhammerInf q q))) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hgeom.mul_left ((1 / 2) * (M3 * (M1 * ‖(qPochhammerInf q q)⁻¹‖)))))
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, h12, mul_assoc (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have hb1 : ‖q‖ ^ n * ‖qPochhammer q q n‖ ≤ ‖q‖ ^ n * M3 :=
        mul_le_mul_of_nonneg_left (hM3 n) (pow_nonneg (norm_nonneg q) n)
      have hb2 : ‖(qPochhammer q q (2 * n + 1))⁻¹‖ * ‖(qPochhammerInf q q)⁻¹‖ ≤
          M1 * ‖(qPochhammerInf q q)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (hM1 (2 * n + 1)) (norm_nonneg _)
      have hb := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      linarith
    have hsum_B : Summable (fun n : ℕ ↦
        (1 / 2 : ℂ) * (q ^ n * qPochhammer (-q) q n /
          (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1)))) := by
      refine Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hgeom.mul_left ((1 / 2) * (M4 * (‖(qPochhammerInf (-q) q)⁻¹‖ * M1)))))
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [norm_mul, h12, mul_assoc (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have hb1 : ‖q‖ ^ n * ‖qPochhammer (-q) q n‖ ≤ ‖q‖ ^ n * M4 :=
        mul_le_mul_of_nonneg_left (hM4 n) (pow_nonneg (norm_nonneg q) n)
      have hb2 : ‖(qPochhammerInf (-q) q)⁻¹‖ * ‖(qPochhammer q q (2 * n + 1))⁻¹‖ ≤
          ‖(qPochhammerInf (-q) q)⁻¹‖ * M1 :=
        mul_le_mul_of_nonneg_left (hM1 (2 * n + 1)) (norm_nonneg _)
      have hb := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      linarith
    rw [tsum_congr hterm_odd, hsum_A.tsum_sub hsum_B, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [tsum_mul_left, (chi0_dual hq1).2.2.2]
      refine congrArg ((1 / 2 : ℂ) * ·) ?_
      rw [div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_; ring
    · rw [tsum_mul_left, ← mul_neg]
      refine congrArg ((1 / 2 : ℂ) * ·) ?_
      let h : ℕ → ℕ → ℂ := fun n m ↦
        (-1 : ℂ) ^ m * q ^ (m * (m + 2) + n * (2 * m + 1)) /
          (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m)
      have hsum_h : Summable (fun p : ℕ × ℕ ↦ h p.1 p.2) := by
        refine Summable.of_norm
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
            (hgeom_prod.mul_left (M1 * M2)))
        simp only [h, div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul]
        have hle : p.1 + p.2 ≤ p.2 * (p.2 + 2) + p.1 * (2 * p.2 + 1) := by nlinarith
        have hqp : ‖q‖ ^ (p.2 * (p.2 + 2) + p.1 * (2 * p.2 + 1)) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
          rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le hle
        have hb : ‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer (q ^ 2) (q ^ 2) p.2)⁻¹‖ ≤ M1 * M2 :=
          mul_le_mul (hM1 p.1) (hM2 p.2) (norm_nonneg _) hM1pos.le
        calc
          ‖q‖ ^ (p.2 * (p.2 + 2) + p.1 * (2 * p.2 + 1)) *
              (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer (q ^ 2) (q ^ 2) p.2)⁻¹‖)
            ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * (M1 * M2) :=
                mul_le_mul hqp hb (by positivity) (by positivity)
          _ = (M1 * M2) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
      have hh_m : ∀ n : ℕ,
          q ^ n * qPochhammer (-q) q n /
            (qPochhammerInf (-q) q * qPochhammer q q (2 * n + 1)) = ∑' m : ℕ, h n m := by
        intro n
        rw [mul_div_assoc, qPochhammer_neg_over_odd hq1 n]
        have he2 := (euler_two hQ1 (-(q ^ (2 * n + 3)))).symm
        rw [neg_neg] at he2
        rw [he2, div_eq_mul_inv (∑' _, _), ← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        simp only [h]
        rw [neg_pow (q ^ (2 * n + 3)) m, ← pow_mul, ← pow_mul]
        have hexp : q ^ n * (q ^ (2 * m.choose 2) * q ^ ((2 * n + 3) * m)) =
            q ^ (m * (m + 2) + n * (2 * m + 1)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          have hch := two_mul_choose_two_add_self m
          have hsq : m * (m + 2) = m ^ 2 + 2 * m := by ring
          have hm1 : (2 * n + 3) * m = 2 * n * m + 3 * m := by ring
          have hm2 : n * (2 * m + 1) = 2 * n * m + n := by ring
          omega
        calc
          q ^ n *
              (q ^ (2 * m.choose 2) / qPochhammer (q ^ 2) (q ^ 2) m *
                ((-1 : ℂ) ^ m * q ^ ((2 * n + 3) * m)) * (qPochhammer q q n)⁻¹)
            = (-1 : ℂ) ^ m * (q ^ n * (q ^ (2 * m.choose 2) * q ^ ((2 * n + 3) * m))) /
                (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m) := by
                rw [← div_eq_mul_inv]; ring
          _ = (-1 : ℂ) ^ m * q ^ (m * (m + 2) + n * (2 * m + 1)) /
                (qPochhammer q q n * qPochhammer (q ^ 2) (q ^ 2) m) := by rw [hexp]
      have hh_n : ∀ m : ℕ,
          ∑' n : ℕ, h n m =
            (-1 : ℂ) ^ m * q ^ (m * (m + 2)) * qPochhammer q (q ^ 2) m /
              qPochhammerInf q q := by
        intro m
        have hterm : ∀ n : ℕ,
            h n m = ((-1 : ℂ) ^ m * q ^ (m * (m + 2)) / qPochhammer (q ^ 2) (q ^ 2) m) *
              ((q ^ (2 * m + 1)) ^ n / qPochhammer q q n) := by
          intro n
          simp only [h]
          rw [← pow_mul, mul_comm (2 * m + 1) n, pow_add]
          ring
        simp_rw [hterm]
        rw [tsum_mul_left,
          euler_one hq1 (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega))]
        have hsp := qPochhammerInf_split q hq1 (2 * m)
        have hp : q * q ^ (2 * m) = q ^ (2 * m + 1) := by rw [← pow_succ']
        rw [hp, qPochhammer_even_odd] at hsp
        have hne1 := qPochhammer_self_ne_zero hQ1 m
        have hne2 := qPochhammerInf_pow_ne_zero hq1 (a := 2 * m + 1) (by omega)
        field_simp [hne1, hne2, hq_inf]
        rw [hsp]; ring
      rw [tsum_congr hh_m, tsum_comm_of_summable_prod hsum_h, tsum_congr hh_n,
        ← phi1_closing hq0 hq1, neg_div]
      refine congrArg (- ·) ?_
      rw [div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_; rw [div_eq_mul_inv]
  rw [← hstar, heven_part, hodd_part] at hsplit
  have hclr : chi1 q = F1 q + (1 / 2) * chi1 q + (1 / 2) * (q⁻¹ * phi1 (-q)) := by
    apply mul_right_cancel₀ (inv_ne_zero hq_inf)
    calc
      chi1 q * (qPochhammerInf q q)⁻¹
        = chi1 q / qPochhammerInf q q := (div_eq_mul_inv _ _).symm
      _ = F1 q / qPochhammerInf q q +
            (1 / 2 * (chi1 q / qPochhammerInf q q) +
              1 / 2 * (q⁻¹ * phi1 (-q) / qPochhammerInf q q)) := hsplit.symm
      _ = (F1 q + 1 / 2 * chi1 q + 1 / 2 * (q⁻¹ * phi1 (-q))) * (qPochhammerInf q q)⁻¹ := by
            field_simp [hq_inf]; ring
  linear_combination 2 * hclr

end Fifth

end MockTheta.BaileyChain

namespace MockTheta.FifthOrder.Fifth

open MockTheta.SeventeenFunctions.Fifth (F0 F1 phi0 phi1 chi0 chi1)

/-! ### Row 8.12.1: Watson's `χ`-relations (`p7:prop:chi`, `p5:prop:chi-relations`) -/

/-- **Proposition 8.12.1 / 6.9.2 (first identity)** (`p7:prop:chi`, `p5:prop:chi-relations`,
eq. `p7:eq:chi0`). For `‖q‖ < 1`, `χ₀(q) = 2 F₀(q) - φ₀(-q)`. -/
theorem chi0_rel {q : ℂ} (hq : ‖q‖ < 1) :
    chi0 q = 2 * F0 q - phi0 (-q) :=
  MockTheta.BaileyChain.Fifth.chi0_rel_aux hq

/-- **Proposition 8.12.1 / 6.9.2 (second identity)** (`p7:prop:chi`, `p5:prop:chi-relations`,
eq. `p7:eq:chi1`). For `0 < ‖q‖ < 1`, `χ₁(q) = 2 F₁(q) + q⁻¹ φ₁(-q)`. -/
theorem chi1_rel {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    chi1 q = 2 * F1 q + q⁻¹ * phi1 (-q) :=
  MockTheta.BaileyChain.Fifth.chi1_rel_aux hq0 hq1

end MockTheta.FifthOrder.Fifth
